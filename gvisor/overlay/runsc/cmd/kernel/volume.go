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
	"bytes"
	"encoding/binary"
	"fmt"
	"os"
	"path"
	"unsafe"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// The container's directory of the host.
//
// A container can be given one directory of the host. Its files are
// copied into the container's file system, which is in memory, when the
// container starts, and what the container made of them is written back
// when its first process is over: files that changed, files and
// directories that are new, and the removal of those that are gone. In
// between, the host's directory and the container's are two.
//
// The host is reached with one call (keep/src/files.rs): a file is named
// by a handle for an open directory and one name in it, never by a path.
// Symbolic links and files that are neither files nor directories are left
// alone, on both sides.

// The call, and what it can be asked to do.
const (
	sysFile = 0x4B10

	fileOpen     = 1
	fileRead     = 2
	fileWrite    = 3
	fileStat     = 4
	fileList     = 5
	fileRemove   = 6
	fileClose    = 7
	fileTruncate = 8

	// How to open.
	fileToWrite   = 1
	fileCreate    = 2
	fileDirectory = 8
)

// What a file of the host is.
const (
	hostFile      = 1
	hostDirectory = 2
)

func fileCall(op, handle uintptr, memory []byte, arg uintptr) (uintptr, error) {
	var p unsafe.Pointer
	if len(memory) > 0 {
		p = unsafe.Pointer(&memory[0])
	}
	r, _, errno := unix.Syscall6(sysFile, op, handle, uintptr(p), uintptr(len(memory)), arg, 0)
	if errno != 0 {
		return 0, errno
	}
	return r, nil
}

// hostStat says what the open handle is, and its size and permission bits.
func hostStat(handle uintptr) (kind, size uint64, mode linux.FileMode, err error) {
	var st [32]byte
	if _, err := fileCall(fileStat, handle, st[:], 0); err != nil {
		return 0, 0, 0, err
	}
	return binary.LittleEndian.Uint64(st[0:]), binary.LittleEndian.Uint64(st[8:]),
		linux.FileMode(binary.LittleEndian.Uint64(st[16:])), nil
}

// hostNames gives the names in the open directory handle.
func hostNames(handle uintptr) ([]string, error) {
	var names []string
	buf := make([]byte, 1<<16)
	for {
		n, err := fileCall(fileList, handle, buf, uintptr(len(names)))
		if err != nil {
			return nil, err
		}
		if n == 0 {
			return names, nil
		}
		for at := uintptr(0); at < n; {
			size := uintptr(binary.LittleEndian.Uint16(buf[at:]))
			names = append(names, string(buf[at+2:at+2+size]))
			at += 2 + size
		}
	}
}

// volume is the container's directory of the host, between its start and
// its end.
type volume struct {
	fs *files
	// Where it is in the container.
	at string
	// What was copied from the host, by its path in the container: for a
	// file true, for a directory false. Only these are removed on the host
	// when the container has removed them.
	loaded map[string]bool
	// How many files were left alone: symbolic links and the like.
	left int
}

// load copies the host's directory handle into the container at dir.
func (v *volume) load(handle uintptr, dir string) error {
	names, err := hostNames(handle)
	if err != nil {
		return err
	}
	buf := make([]byte, 1<<20)
	for _, name := range names {
		h, err := fileCall(fileOpen, handle, []byte(name), 0)
		if err != nil {
			// A symbolic link, or something that is no file.
			v.left++
			continue
		}
		to := path.Join(dir, name)
		kind, size, mode, err := hostStat(h)
		if err == nil && kind == hostDirectory {
			err = v.fs.vfs.MkdirAt(v.fs.ctx, v.fs.creds, v.fs.at(to), &vfs.MkdirOptions{Mode: mode})
			if linuxerr.Equals(linuxerr.EEXIST, err) {
				err = nil
			}
			if err == nil {
				v.loaded[to] = false
				err = v.load(h, to)
			}
		} else if err == nil {
			err = v.fs.remove(to)
			var fd *vfs.FileDescription
			if err == nil {
				fd, err = v.fs.vfs.OpenAt(v.fs.ctx, v.fs.creds, v.fs.at(to), &vfs.OpenOptions{
					Flags: linux.O_CREAT | linux.O_WRONLY | linux.O_EXCL,
					Mode:  mode,
				})
			}
			for at := uint64(0); err == nil && at < size; {
				var n uintptr
				n, err = fileCall(fileRead, h, buf, uintptr(at))
				if err != nil || n == 0 {
					break
				}
				_, err = fd.Write(v.fs.ctx, usermem.BytesIOSequence(buf[:n]), vfs.WriteOptions{})
				at += uint64(n)
			}
			if fd != nil {
				fd.DecRef(v.fs.ctx)
			}
			if err == nil {
				v.loaded[to] = true
			}
		}
		fileCall(fileClose, h, nil, 0)
		if err != nil {
			return fmt.Errorf("%s: %w", to, err)
		}
	}
	return nil
}

// removeHost removes name from the host's directory handle, with what is
// in it if it is a directory.
func removeHost(handle uintptr, name string) error {
	if h, err := fileCall(fileOpen, handle, []byte(name), fileDirectory); err == nil {
		names, err := hostNames(h)
		for _, inner := range names {
			if err == nil {
				err = removeHost(h, inner)
			}
		}
		fileCall(fileClose, h, nil, 0)
		if err != nil {
			return err
		}
	}
	_, err := fileCall(fileRemove, handle, []byte(name), 0)
	return err
}

// store writes the container's directory dir back to the host's directory
// handle.
func (v *volume) store(handle uintptr, dir string) error {
	fs := v.fs
	d, err := fs.vfs.OpenAt(fs.ctx, fs.creds, fs.at(dir), &vfs.OpenOptions{Flags: linux.O_RDONLY | linux.O_DIRECTORY})
	if err != nil {
		return err
	}
	var in names
	err = d.IterDirents(fs.ctx, &in)
	d.DecRef(fs.ctx)
	if err != nil {
		return err
	}
	there := map[string]bool{}
	mine, theirs := make([]byte, 1<<20), make([]byte, 1<<20)
	for _, name := range in {
		from := path.Join(dir, name)
		stat, err := fs.vfs.StatAt(fs.ctx, fs.creds, fs.at(from), &vfs.StatOptions{Mask: linux.STATX_TYPE | linux.STATX_MODE | linux.STATX_SIZE})
		if err != nil {
			return fmt.Errorf("%s: %w", from, err)
		}
		mode := uintptr(stat.Mode&0777) << 16
		kind := stat.Mode & linux.S_IFMT
		if kind != linux.S_IFDIR && kind != linux.S_IFREG {
			v.left++
			continue
		}
		there[name] = true
		// Something of the other kind in its place goes first, if it
		// came from the host.
		if was, ok := v.loaded[from]; ok && was != (kind == linux.S_IFREG) {
			if err := removeHost(handle, name); err != nil {
				return fmt.Errorf("%s: %w", from, err)
			}
		}
		// What the host does not open is left as it is on the host: a
		// symbolic link of that name, or a file where a directory is to
		// be. The rest is still written.
		if kind == linux.S_IFDIR {
			h, err := fileCall(fileOpen, handle, []byte(name), fileDirectory|fileCreate|mode)
			if err != nil {
				v.left++
				continue
			}
			err = v.store(h, from)
			fileCall(fileClose, h, nil, 0)
			if err != nil {
				return err
			}
			continue
		}
		// A file: only the pieces that are not the same are written.
		h, err := fileCall(fileOpen, handle, []byte(name), fileToWrite|fileCreate|mode)
		if err != nil {
			v.left++
			continue
		}
		_, size, _, err := hostStat(h)
		var fd *vfs.FileDescription
		if err == nil {
			fd, err = fs.vfs.OpenAt(fs.ctx, fs.creds, fs.at(from), &vfs.OpenOptions{Flags: linux.O_RDONLY})
		}
		for at := int64(0); err == nil; {
			var n int64
			n, err = fd.PRead(fs.ctx, usermem.BytesIOSequence(mine), at, vfs.ReadOptions{})
			if n == 0 {
				// The end of the file, which is not an error.
				err = nil
				break
			}
			same := false
			if uint64(at+n) <= size {
				got, rerr := fileCall(fileRead, h, theirs[:n], uintptr(at))
				same = rerr == nil && int64(got) == n && bytes.Equal(mine[:n], theirs[:n])
			}
			for done := int64(0); !same && done < n && err == nil; {
				var w uintptr
				w, err = fileCall(fileWrite, h, mine[done:n], uintptr(at+done))
				done += int64(w)
			}
			at += n
		}
		if fd != nil {
			fd.DecRef(fs.ctx)
		}
		if err == nil && size > stat.Size {
			_, err = fileCall(fileTruncate, h, nil, uintptr(stat.Size))
		}
		fileCall(fileClose, h, nil, 0)
		if err != nil {
			return fmt.Errorf("%s: %w", from, err)
		}
	}
	// What came from the host and is gone in the container goes on the
	// host too.
	names, err := hostNames(handle)
	if err != nil {
		return err
	}
	for _, name := range names {
		if _, came := v.loaded[path.Join(dir, name)]; came && !there[name] {
			// Not removed, for whatever reason: left as it is.
			if removeHost(handle, name) != nil {
				v.left++
			}
		}
	}
	return nil
}

// note says on standard error how many files were left alone.
func (v *volume) note(what string) {
	if v.left > 0 {
		fmt.Fprintf(os.Stderr, "kernel: %s: %d %s%s", v.at, v.left, what, lineEnd())
		v.left = 0
	}
}
