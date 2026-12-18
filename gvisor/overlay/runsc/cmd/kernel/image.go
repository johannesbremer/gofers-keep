// Copyright 2026 The gofers-keep authors.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//go:build linux && arm64

package main

import (
	"archive/tar"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path"
	"strconv"
	"strings"
	"time"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/fspath"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/imagefs"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// config is what an image says of the container's first process.
type config struct {
	Env        []string
	Cmd        []string
	Entrypoint []string
	WorkingDir string
	User       string
	StopSignal string
}

// stopSignal is the signal by which the image asks to be stopped: the one
// it names, by name (SIGQUIT) or by number, or else the one that asks a
// process to end.
func (c *config) stopSignal() linux.Signal {
	if n, err := strconv.Atoi(c.StopSignal); err == nil && n >= 1 && n <= 64 {
		return linux.Signal(n)
	}
	name := strings.ToUpper(c.StopSignal)
	if !strings.HasPrefix(name, "SIG") {
		name = "SIG" + name
	}
	if n := unix.SignalNum(name); n != 0 {
		return linux.Signal(n)
	}
	return linux.SIGTERM
}

// layers reads what an image says of itself. The image is a Docker image
// as `docker save` writes it: a tar archive with a file manifest.json,
// which names the configuration and the layers, each of them a tar archive
// of files, later ones over earlier ones. The result is the configuration
// and the layers in the manifest's order, whatever their order in the
// archive, and whether any of them is compressed.
func layers(image *os.File) (*config, []*io.SectionReader, bool, error) {
	// Where each file of the archive lies.
	type span struct{ at, size int64 }
	spans := map[string]span{}
	archive := tar.NewReader(image)
	for {
		h, err := archive.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			return nil, nil, false, err
		}
		if h.Typeflag != tar.TypeReg {
			continue
		}
		at, err := image.Seek(0, io.SeekCurrent)
		if err != nil {
			return nil, nil, false, err
		}
		spans[path.Clean(h.Name)] = span{at, h.Size}
	}
	open := func(name string) (*io.SectionReader, error) {
		s, ok := spans[path.Clean(name)]
		if !ok {
			return nil, fmt.Errorf("no %s in it", name)
		}
		return io.NewSectionReader(image, s.at, s.size), nil
	}
	parse := func(name string, to any) error {
		r, err := open(name)
		if err != nil {
			return err
		}
		if err := json.NewDecoder(r).Decode(to); err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
		return nil
	}

	var manifest []struct {
		Config string
		Layers []string
	}
	if err := parse("manifest.json", &manifest); err != nil {
		return nil, nil, false, err
	}
	if len(manifest) != 1 {
		return nil, nil, false, fmt.Errorf("%d images in it, not one", len(manifest))
	}
	var described struct {
		Config config `json:"config"`
	}
	if err := parse(manifest[0].Config, &described); err != nil {
		return nil, nil, false, err
	}
	var all []*io.SectionReader
	compressed := false
	for _, name := range manifest[0].Layers {
		layer, err := open(name)
		if err != nil {
			return nil, nil, false, err
		}
		var magic [2]byte
		if n, _ := layer.ReadAt(magic[:], 0); n == 2 && magic[0] == 0x1f && magic[1] == 0x8b {
			compressed = true
		}
		all = append(all, layer)
	}
	return &described.Config, all, compressed, nil
}

// buffered reads a layer some kilobytes at a time, and seeks in it. The
// reader of a tar archive reads a header of 512 bytes for each file and
// then seeks past the file's bytes: without this, three small reads of
// the image for every file of it, each a call to outside the sandbox.
type buffered struct {
	r *io.SectionReader
	// Where the next read begins.
	pos int64
	// The layer's bytes from at on.
	buf []byte
	at  int64
}

// Read implements io.Reader.Read.
func (b *buffered) Read(p []byte) (int, error) {
	if b.pos < b.at || b.pos >= b.at+int64(len(b.buf)) {
		if len(p) >= cap(b.buf) {
			n, err := b.r.ReadAt(p, b.pos)
			b.pos += int64(n)
			return n, err
		}
		n, err := b.r.ReadAt(b.buf[:cap(b.buf)], b.pos)
		b.buf, b.at = b.buf[:n], b.pos
		if n == 0 {
			if err == nil {
				err = io.EOF
			}
			return 0, err
		}
	}
	n := copy(p, b.buf[b.pos-b.at:])
	b.pos += int64(n)
	return n, nil
}

// Seek implements io.Seeker.Seek.
func (b *buffered) Seek(offset int64, whence int) (int64, error) {
	switch whence {
	case io.SeekCurrent:
		offset += b.pos
	case io.SeekEnd:
		offset += b.r.Size()
	}
	if offset < 0 {
		return 0, fmt.Errorf("a seek to before the layer's start")
	}
	b.pos = offset
	return offset, nil
}

// unpack puts the files of the layers into fs: all of their bytes, in
// memory. For an image whose layers are compressed.
func unpack(all []*io.SectionReader, fs *files) error {
	for i, layer := range all {
		var r io.Reader = layer
		var magic [2]byte
		if n, _ := layer.ReadAt(magic[:], 0); n == 2 && magic[0] == 0x1f && magic[1] == 0x8b {
			var err error
			if r, err = gzip.NewReader(layer); err != nil {
				return fmt.Errorf("layer %d: %w", i, err)
			}
		}
		if err := fs.layer(tar.NewReader(r)); err != nil {
			return fmt.Errorf("layer %d: %w", i, err)
		}
	}
	// The directories' times, now that nothing more is put into them. One
	// that a later layer took away is not there.
	for name, ns := range fs.dirs {
		if err := fs.setTime(name, ns); err != nil && !linuxerr.Equals(linuxerr.ENOENT, err) && !linuxerr.Equals(linuxerr.ENOTDIR, err) {
			return fmt.Errorf("%s: %w", name, err)
		}
	}
	return nil
}

// index makes the tree of the files of the layers, as Docker's overlay of
// them shows it, without reading their bytes: each regular file is where
// it lies in the image. The layers are not compressed. Devices and pipes
// are left out, as unpack leaves them out.
func index(all []*io.SectionReader) (*imagefs.Node, error) {
	root := imagefs.NewDir(0755, 0, 0, 0)
	now := time.Now().UnixNano()
	// Which layer put each file there: a directory that a layer makes
	// opaque keeps what that layer itself put into it.
	from := map[*imagefs.Node]int{root: -1}
	// put makes n the file name in parent, in place of what was there.
	put := func(parent *imagefs.Node, name string, n *imagefs.Node, layer int) {
		if old, ok := parent.Children[name]; ok && old.Links > 0 {
			old.Links--
		}
		if n == nil {
			delete(parent.Children, name)
			return
		}
		parent.Children[name] = n
		from[n] = layer
	}
	// dir gives the directory name, made where it is missing. A file or a
	// link in the way makes way for it, as a directory of a layer above
	// hides what a layer below has under the same name.
	var dir func(name string, layer int) *imagefs.Node
	dir = func(name string, layer int) *imagefs.Node {
		if name == "/" {
			return root
		}
		parent := dir(path.Dir(name), layer)
		base := path.Base(name)
		if n, ok := parent.Children[base]; ok && n.Mode.IsDir() {
			return n
		}
		n := imagefs.NewDir(0755, 0, 0, now)
		put(parent, base, n, layer)
		return n
	}
	for i, section := range all {
		layer := &buffered{r: section, buf: make([]byte, 0, 16<<10)}
		archive := tar.NewReader(layer)
		for {
			h, err := archive.Next()
			if err == io.EOF {
				break
			}
			if err != nil {
				return nil, fmt.Errorf("layer %d: %w", i, err)
			}
			name := path.Clean("/" + h.Name)
			if name == "/" {
				continue
			}
			parent := dir(path.Dir(name), i)
			base := path.Base(name)
			// A layer says with files of special names what it takes away
			// from the layers below: one file, or all that is in a
			// directory.
			if base == ".wh..wh..opq" {
				for child, n := range parent.Children {
					if from[n] < i {
						put(parent, child, nil, i)
					}
				}
				continue
			}
			if strings.HasPrefix(base, ".wh.") {
				put(parent, base[len(".wh."):], nil, i)
				continue
			}
			mode := linux.FileMode(h.Mode & 07777)
			mtime := h.ModTime.UnixNano()
			switch h.Typeflag {
			case tar.TypeDir:
				if n, ok := parent.Children[base]; ok && n.Mode.IsDir() {
					// A directory of a layer below stays, with what is
					// in it.
					n.Mode = linux.ModeDirectory | mode
					n.UID, n.GID, n.Mtime = uint32(h.Uid), uint32(h.Gid), mtime
					continue
				}
				put(parent, base, imagefs.NewDir(mode, uint32(h.Uid), uint32(h.Gid), mtime), i)
			case tar.TypeReg:
				at, err := layer.Seek(0, io.SeekCurrent)
				if err != nil {
					return nil, err
				}
				// Where the layer lies in the image, and so the file.
				_, start, _ := section.Outer()
				put(parent, base, &imagefs.Node{
					Mode: linux.ModeRegular | mode, UID: uint32(h.Uid), GID: uint32(h.Gid), Mtime: mtime,
					Size: h.Size, At: start + at, Links: 1,
				}, i)
			case tar.TypeSymlink:
				put(parent, base, &imagefs.Node{
					Mode: linux.ModeSymlink | 0777, UID: uint32(h.Uid), GID: uint32(h.Gid), Mtime: mtime,
					Target: h.Linkname,
				}, i)
			case tar.TypeLink:
				target := path.Clean("/" + h.Linkname)
				n, ok := dir(path.Dir(target), i).Children[path.Base(target)]
				if !ok || n.Mode.FileType() != linux.ModeRegular {
					return nil, fmt.Errorf("layer %d: %s: a link to %s, which is no file", i, name, target)
				}
				if parent.Children[base] != n {
					put(parent, base, n, i)
					n.Links++
				}
			default:
				// Devices and pipes, and files of the GNU's sparse kind,
				// whose bytes do not lie in one piece.
				put(parent, base, nil, i)
			}
		}
	}
	return root, nil
}

// inNamespace is a context of the kernel that also says which mount
// namespace it is in. The file system asks for that when a file is taken
// away, which a later layer of an image does to a file of an earlier one.
type inNamespace struct {
	context.Context
	mntns *vfs.MountNamespace
}

// Value gives the mount namespace with a reference, as whoever asks for
// it gives one back, and everything else as the context has it.
func (c inNamespace) Value(key any) any {
	if key == vfs.CtxMountNamespace {
		c.mntns.IncRef()
		return c.mntns
	}
	return c.Context.Value(key)
}

// files is the container's file system while it is filled.
type files struct {
	ctx   context.Context
	vfs   *vfs.VirtualFilesystem
	creds *auth.Credentials
	root  vfs.VirtualDentry
	// How many files of kinds that are not unpacked there were: devices
	// and pipes.
	skipped int
	// The directories the layers name, with the times they are to have.
	dirs map[string]int64
}

func (f *files) at(name string) *vfs.PathOperation {
	return &vfs.PathOperation{Root: f.root, Start: f.root, Path: fspath.Parse(name)}
}

func (f *files) open(name string, flags uint32, mode linux.FileMode) *vfs.FileDescription {
	fd, err := f.vfs.OpenAt(f.ctx, f.creds, f.at(name), &vfs.OpenOptions{Flags: flags, Mode: mode})
	check(name, err)
	return fd
}

// names collects the names in a directory.
type names []string

// Handle implements vfs.IterDirentsCallback.Handle.
func (n *names) Handle(d vfs.Dirent) error {
	if d.Name != "." && d.Name != ".." {
		*n = append(*n, d.Name)
	}
	return nil
}

// setTime makes ns, in nanoseconds since 1970, the time at which name was
// last changed and last read. A link is not followed.
func (f *files) setTime(name string, ns int64) error {
	at := linux.StatxTimestamp{Sec: ns / 1e9, Nsec: uint32(ns % 1e9)}
	if ns < 0 {
		at = linux.StatxTimestamp{}
	}
	return f.vfs.SetStatAt(f.ctx, f.creds, f.at(name), &vfs.SetStatOptions{
		Stat: linux.Statx{Mask: linux.STATX_MTIME | linux.STATX_ATIME, Mtime: at, Atime: at},
	})
}

// clear removes what is in the directory name.
func (f *files) clear(name string) error {
	dir, err := f.vfs.OpenAt(f.ctx, f.creds, f.at(name), &vfs.OpenOptions{Flags: linux.O_RDONLY | linux.O_DIRECTORY})
	if err != nil {
		return err
	}
	var in names
	err = dir.IterDirents(f.ctx, &in)
	dir.DecRef(f.ctx)
	if err != nil {
		return err
	}
	for _, child := range in {
		if err := f.remove(path.Join(name, child)); err != nil {
			return err
		}
	}
	return nil
}

// remove removes the file or directory name, with what is in it. Nothing
// there is not an error.
func (f *files) remove(name string) error {
	stat, err := f.vfs.StatAt(f.ctx, f.creds, f.at(name), &vfs.StatOptions{Mask: linux.STATX_TYPE})
	if linuxerr.Equals(linuxerr.ENOENT, err) {
		return nil
	}
	if err != nil {
		return err
	}
	if stat.Mode&linux.S_IFMT != linux.S_IFDIR {
		return f.vfs.UnlinkAt(f.ctx, f.creds, f.at(name))
	}
	if err := f.clear(name); err != nil {
		return err
	}
	return f.vfs.RmdirAt(f.ctx, f.creds, f.at(name))
}

// mkdirAll makes the directory name and those above it that are missing.
func (f *files) mkdirAll(name string) error {
	if name == "/" || name == "." {
		return nil
	}
	if err := f.mkdirAll(path.Dir(name)); err != nil {
		return err
	}
	err := f.vfs.MkdirAt(f.ctx, f.creds, f.at(name), &vfs.MkdirOptions{Mode: 0755})
	if linuxerr.Equals(linuxerr.EEXIST, err) {
		return nil
	}
	return err
}

// layer puts the files of one layer over what is there.
func (f *files) layer(layer *tar.Reader) error {
	buf := make([]byte, 1<<16)
	for {
		h, err := layer.Next()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		name := path.Clean("/" + h.Name)
		if name == "/" {
			continue
		}
		dir, base := path.Split(name)
		// A layer says with files of special names what it takes away
		// from the layers below: one file, or all that is in a directory.
		if base == ".wh..wh..opq" {
			if err := f.clear(dir); err != nil {
				return fmt.Errorf("%s: %w", name, err)
			}
			continue
		}
		if strings.HasPrefix(base, ".wh.") {
			if err := f.remove(path.Join(dir, base[len(".wh."):])); err != nil {
				return fmt.Errorf("%s: %w", name, err)
			}
			continue
		}
		if err := f.mkdirAll(path.Dir(name)); err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
		mode := linux.FileMode(h.Mode & 07777)
		owned := true
		switch h.Typeflag {
		case tar.TypeDir:
			err = f.vfs.MkdirAt(f.ctx, f.creds, f.at(name), &vfs.MkdirOptions{Mode: mode})
			if linuxerr.Equals(linuxerr.EEXIST, err) {
				// A directory of a layer below stays, with what is in
				// it. Anything else there makes way: a file, or a link,
				// which is not followed.
				var stat linux.Statx
				stat, err = f.vfs.StatAt(f.ctx, f.creds, f.at(name), &vfs.StatOptions{Mask: linux.STATX_TYPE})
				if err == nil && stat.Mode&linux.S_IFMT != linux.S_IFDIR {
					if err = f.remove(name); err == nil {
						err = f.vfs.MkdirAt(f.ctx, f.creds, f.at(name), &vfs.MkdirOptions{Mode: mode})
					}
				} else if err == nil {
					err = f.vfs.SetStatAt(f.ctx, f.creds, f.at(name), &vfs.SetStatOptions{
						Stat: linux.Statx{Mask: linux.STATX_MODE, Mode: uint16(mode)},
					})
				}
			}
			if err == nil {
				// Its time is set when all is unpacked: what is put
				// into it changes it.
				f.dirs[name] = h.ModTime.UnixNano()
			}
		case tar.TypeReg:
			if err = f.remove(name); err != nil {
				break
			}
			var fd *vfs.FileDescription
			fd, err = f.vfs.OpenAt(f.ctx, f.creds, f.at(name), &vfs.OpenOptions{
				Flags: linux.O_CREAT | linux.O_WRONLY | linux.O_EXCL,
				Mode:  mode,
			})
			if err != nil {
				break
			}
			for err == nil {
				var n int
				n, err = layer.Read(buf)
				if n > 0 {
					if _, werr := fd.Write(f.ctx, usermem.BytesIOSequence(buf[:n]), vfs.WriteOptions{}); werr != nil {
						err = werr
					}
				}
			}
			fd.DecRef(f.ctx)
			if err == io.EOF {
				err = nil
			}
		case tar.TypeSymlink:
			owned = false
			if err = f.remove(name); err == nil {
				err = f.vfs.SymlinkAt(f.ctx, f.creds, f.at(name), h.Linkname)
			}
		case tar.TypeLink:
			owned = false
			if err = f.remove(name); err == nil {
				err = f.vfs.LinkAt(f.ctx, f.creds, f.at(path.Clean("/"+h.Linkname)), f.at(name))
			}
		default:
			owned = false
			f.skipped++
		}
		if err == nil && owned && (h.Uid != 0 || h.Gid != 0) {
			err = f.vfs.SetStatAt(f.ctx, f.creds, f.at(name), &vfs.SetStatOptions{
				Stat: linux.Statx{Mask: linux.STATX_UID | linux.STATX_GID, UID: uint32(h.Uid), GID: uint32(h.Gid)},
			})
		}
		// A file is as old as the image says: programs compare the
		// times of files, of a source and what was made from it.
		if err == nil && (h.Typeflag == tar.TypeReg || h.Typeflag == tar.TypeSymlink) {
			err = f.setTime(name, h.ModTime.UnixNano())
		}
		if err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
	}
}
