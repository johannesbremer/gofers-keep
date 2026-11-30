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

// Package imagefs is a file system that reads a container's image where it
// lies: the files of its layers, as one tree, with the bytes of each file
// read from the image when they are asked for. Nothing can be changed in
// it. It is the lower layer of the container's root; what the container
// writes goes into memory above it.
//
// This package is not gVisor's.
package imagefs

import (
	"io"
	"sort"
	"sync"

	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/hostarch"
	"gvisor.dev/gvisor/pkg/safemem"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/kernfs"
	"gvisor.dev/gvisor/pkg/sentry/fsutil"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/memmap"
	"gvisor.dev/gvisor/pkg/sentry/pgalloc"
	"gvisor.dev/gvisor/pkg/sentry/usage"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// Name is the name of the file system type.
const Name = "imagefs"

// Node is a file of the tree, as the image's layers together have it. The
// caller builds the tree and does not change it once it is mounted.
type Node struct {
	// Mode is the file's type and permissions, as in stat(2).
	Mode linux.FileMode
	UID  uint32
	GID  uint32
	// Mtime is the time of the last change, in nanoseconds since 1970.
	Mtime int64
	// A regular file: how long it is, and where its bytes begin in the
	// image.
	Size int64
	At   int64
	// A symbolic link: where it points.
	Target string
	// A directory: what is in it.
	Children map[string]*Node
	// Links is the number of names a regular file has.
	Links uint32

	// The names of Children in order, made when they are first listed.
	names []string
}

// NewDir is a directory with nothing in it yet.
func NewDir(mode linux.FileMode, uid, gid uint32, mtime int64) *Node {
	return &Node{Mode: linux.ModeDirectory | mode&07777, UID: uid, GID: gid, Mtime: mtime, Children: map[string]*Node{}}
}

type filesystemType struct{}

// Name implements vfs.FilesystemType.Name.
func (filesystemType) Name() string { return Name }

// Release implements vfs.FilesystemType.Release.
func (filesystemType) Release(context.Context) {}

// GetFilesystem implements vfs.FilesystemType.GetFilesystem. The file
// system is made by New only.
func (filesystemType) GetFilesystem(context.Context, *vfs.VirtualFilesystem, *auth.Credentials, string, vfs.GetFilesystemOptions) (*vfs.Filesystem, *vfs.Dentry, error) {
	return nil, nil, linuxerr.ENODEV
}

type filesystem struct {
	kernfs.Filesystem

	devMinor uint32
	image    io.ReaderAt
	mf       *pgalloc.MemoryFile

	// The inode of each node that was looked up: one for all the names of
	// a file.
	mu     sync.Mutex
	inodes map[*Node]kernfs.Inode
}

// New mounts the tree under root, whose files' bytes are those of image,
// and gives its root, with a reference.
func New(ctx context.Context, vfsObj *vfs.VirtualFilesystem, root *Node, image io.ReaderAt) (vfs.VirtualDentry, error) {
	devMinor, err := vfsObj.GetAnonBlockDevMinor()
	if err != nil {
		return vfs.VirtualDentry{}, err
	}
	fs := &filesystem{
		devMinor: devMinor,
		image:    image,
		mf:       pgalloc.MemoryFileFromContext(ctx),
		inodes:   map[*Node]kernfs.Inode{},
	}
	fs.MaxCachedDentries = 1000
	fs.VFSFilesystem().Init(vfsObj, filesystemType{}, fs)
	var rootD kernfs.Dentry
	rootD.InitRoot(&fs.Filesystem, fs.inode(ctx, root))
	mnt := vfsObj.NewDisconnectedMount(fs.VFSFilesystem(), rootD.VFSDentry(), &vfs.MountOptions{})
	// The mount holds the file system and its root; the result holds one
	// more of each.
	fs.VFSFilesystem().DecRef(ctx)
	vd := vfs.MakeVirtualDentry(mnt, rootD.VFSDentry())
	return vd, nil
}

// Release implements vfs.FilesystemImpl.Release.
func (fs *filesystem) Release(ctx context.Context) {
	fs.Filesystem.VFSFilesystem().VirtualFilesystem().PutAnonBlockDevMinor(fs.devMinor)
	fs.Filesystem.Release(ctx)
}

// MountOptions implements vfs.FilesystemImpl.MountOptions.
func (fs *filesystem) MountOptions() string { return "" }

// inode is the inode of n, made the first time it is asked for.
func (fs *filesystem) inode(ctx context.Context, n *Node) kernfs.Inode {
	fs.mu.Lock()
	defer fs.mu.Unlock()
	if i, ok := fs.inodes[n]; ok {
		return i
	}
	var i kernfs.Inode
	uid, gid := auth.KUID(n.UID), auth.KGID(n.GID)
	ino := fs.NextIno()
	switch n.Mode.FileType() {
	case linux.ModeDirectory:
		d := &dirInode{fs: fs, node: n}
		d.InitWithIDs(ctx, uid, gid, linux.UNNAMED_MAJOR, fs.devMinor, ino, n.Mode)
		d.OrderedChildren.Init(kernfs.OrderedChildrenOptions{})
		i = d
	case linux.ModeSymlink:
		s := &symlinkInode{node: n}
		s.InitWithIDs(ctx, uid, gid, linux.UNNAMED_MAJOR, fs.devMinor, ino, n.Mode)
		i = s
	default:
		f := &fileInode{fs: fs, node: n}
		f.InitWithIDs(ctx, uid, gid, linux.UNNAMED_MAJOR, fs.devMinor, ino, linux.ModeRegular|n.Mode&07777)
		i = f
	}
	fs.inodes[n] = i
	return i
}

// times puts the node's time into a stat: it is as old as the image says,
// and was read and changed then.
func times(stat *linux.Statx, n *Node) {
	t := linux.NsecToStatxTimestamp(n.Mtime)
	stat.Atime, stat.Mtime, stat.Ctime = t, t, t
}

// common is what every inode of the file system has.
type common struct {
	kernfs.InodeAttrs
	kernfs.InodeNoopRefCount
	kernfs.InodeNotAnonymous
	kernfs.InodeWatches
	kernfs.InodeFSOwned
}

// Keep implements kernfs.Inode.Keep.
func (*common) Keep() bool { return false }

// Valid implements kernfs.Inode.Valid: nothing changes.
func (*common) Valid(context.Context, *kernfs.Dentry, string) bool { return true }

// SetStat implements kernfs.Inode.SetStat: nothing changes.
func (*common) SetStat(context.Context, *vfs.Filesystem, *auth.Credentials, vfs.SetStatOptions) error {
	return linuxerr.EROFS
}

// StatFS implements kernfs.Inode.StatFS.
func (*common) StatFS(context.Context, *vfs.Filesystem) (linux.Statfs, error) {
	return vfs.GenericStatFS(linux.OVERLAYFS_SUPER_MAGIC), nil
}

// dirInode is a directory. Its children are looked up when they are asked
// for, so that a tree of many files costs little before it is used.
type dirInode struct {
	common
	kernfs.InodeNotSymlink
	kernfs.InodeDirectoryNoNewChildren
	// Empty: kernfs's directory descriptors want one.
	kernfs.OrderedChildren

	fs    *filesystem
	node  *Node
	locks vfs.FileLocks
	once  sync.Once
}

// Stat implements kernfs.Inode.Stat.
func (d *dirInode) Stat(ctx context.Context, fs *vfs.Filesystem, opts vfs.StatOptions) (linux.Statx, error) {
	stat, err := d.InodeAttrs.Stat(ctx, fs, opts)
	times(&stat, d.node)
	return stat, err
}

// HasChildren implements kernfs.Inode.HasChildren.
func (d *dirInode) HasChildren() bool { return len(d.node.Children) > 0 }

// Lookup implements kernfs.Inode.Lookup.
func (d *dirInode) Lookup(ctx context.Context, name string) (kernfs.Inode, error) {
	n, ok := d.node.Children[name]
	if !ok {
		return nil, linuxerr.ENOENT
	}
	return d.fs.inode(ctx, n), nil
}

// names gives the names of the children in order.
func (d *dirInode) names() []string {
	d.once.Do(func() {
		names := make([]string, 0, len(d.node.Children))
		for name := range d.node.Children {
			names = append(names, name)
		}
		sort.Strings(names)
		d.node.names = names
	})
	return d.node.names
}

// IterDirents implements kernfs.Inode.IterDirents. relOffset counts the
// children that were listed before.
func (d *dirInode) IterDirents(ctx context.Context, mnt *vfs.Mount, cb vfs.IterDirentsCallback, offset, relOffset int64) (int64, error) {
	names := d.names()
	for i := relOffset; i >= 0 && i < int64(len(names)); i++ {
		child := d.fs.inode(ctx, d.node.Children[names[i]])
		stat, err := child.Stat(ctx, d.fs.VFSFilesystem(), vfs.StatOptions{Mask: linux.STATX_INO})
		if err != nil {
			return offset, err
		}
		dirent := vfs.Dirent{
			Name:    names[i],
			Type:    linux.FileMode(stat.Mode).DirentType(),
			Ino:     stat.Ino,
			NextOff: offset + 1,
		}
		if err := cb.Handle(dirent); err != nil {
			return offset, err
		}
		offset++
	}
	return offset, nil
}

// Unlink implements kernfs.Inode.Unlink.
func (*dirInode) Unlink(context.Context, string, kernfs.Inode) error { return linuxerr.EROFS }

// RmDir implements kernfs.Inode.RmDir.
func (*dirInode) RmDir(context.Context, string, kernfs.Inode) error { return linuxerr.EROFS }

// Rename implements kernfs.Inode.Rename.
func (*dirInode) Rename(context.Context, string, string, kernfs.Inode, kernfs.Inode) error {
	return linuxerr.EROFS
}

// Open implements kernfs.Inode.Open.
func (d *dirInode) Open(ctx context.Context, rp *vfs.ResolvingPath, kd *kernfs.Dentry, opts vfs.OpenOptions) (*vfs.FileDescription, error) {
	fd, err := kernfs.NewGenericDirectoryFD(rp.Mount(), kd, rp.Credentials(), &d.OrderedChildren, &d.locks, &opts, kernfs.GenericDirectoryFDOptions{
		SeekEnd: kernfs.SeekEndZero,
	})
	if err != nil {
		return nil, err
	}
	return fd.VFSFileDescription(), nil
}

// symlinkInode is a symbolic link.
type symlinkInode struct {
	common
	kernfs.InodeSymlink
	node *Node
}

// Stat implements kernfs.Inode.Stat.
func (s *symlinkInode) Stat(ctx context.Context, fs *vfs.Filesystem, opts vfs.StatOptions) (linux.Statx, error) {
	stat, err := s.InodeAttrs.Stat(ctx, fs, opts)
	times(&stat, s.node)
	stat.Mask |= linux.STATX_SIZE
	stat.Size = uint64(len(s.node.Target))
	return stat, err
}

// Valid implements kernfs.Inode.Valid.
func (*symlinkInode) Valid(context.Context, *kernfs.Dentry, string) bool { return true }

// Readlink implements kernfs.Inode.Readlink.
func (s *symlinkInode) Readlink(context.Context, *vfs.Mount) (string, error) {
	return s.node.Target, nil
}

// Getlink implements kernfs.Inode.Getlink.
func (s *symlinkInode) Getlink(context.Context, *vfs.Mount) (vfs.VirtualDentry, string, error) {
	return vfs.VirtualDentry{}, s.node.Target, nil
}

// fileInode is a regular file. Its bytes are read from the image. The
// parts of it that are mapped into memory and touched are copied into the
// kernel's memory once, a megabyte or so at a time, and every mapping maps
// those copies.
type fileInode struct {
	common
	kernfs.InodeNotDirectory
	kernfs.InodeNotSymlink
	memmap.MappableNoHugepages

	fs    *filesystem
	node  *Node
	locks vfs.FileLocks

	mu       sync.Mutex
	cache    fsutil.FileRangeSet
	mappings memmap.MappingSet
}

// Stat implements kernfs.Inode.Stat.
func (f *fileInode) Stat(ctx context.Context, fs *vfs.Filesystem, opts vfs.StatOptions) (linux.Statx, error) {
	stat, err := f.InodeAttrs.Stat(ctx, fs, opts)
	times(&stat, f.node)
	stat.Mask |= linux.STATX_SIZE | linux.STATX_BLOCKS
	stat.Size = uint64(f.node.Size)
	stat.Blocks = (stat.Size + 511) / 512
	if f.node.Links > 1 {
		stat.Nlink = f.node.Links
	}
	return stat, err
}

// Valid implements kernfs.Inode.Valid.
func (*fileInode) Valid(context.Context, *kernfs.Dentry, string) bool { return true }

// Open implements kernfs.Inode.Open.
func (f *fileInode) Open(ctx context.Context, rp *vfs.ResolvingPath, d *kernfs.Dentry, opts vfs.OpenOptions) (*vfs.FileDescription, error) {
	if opts.Flags&linux.O_ACCMODE != linux.O_RDONLY || opts.Flags&linux.O_TRUNC != 0 {
		return nil, linuxerr.EROFS
	}
	fd := &fileFD{inode: f}
	fd.LockFD.Init(&f.locks)
	if err := fd.vfsfd.Init(fd, opts.Flags, rp.Credentials(), rp.Mount(), d.VFSDentry(), &vfs.FileDescriptionOptions{}); err != nil {
		return nil, err
	}
	return &fd.vfsfd, nil
}

// reader reads the file from off on, and gives zeros past its end until
// end. As gVisor's files do, it says io.EOF only when it is asked to read
// at end or beyond.
type reader struct {
	f        *fileInode
	off, end int64
}

// ReadToBlocks implements safemem.Reader.ReadToBlocks.
func (r *reader) ReadToBlocks(dsts safemem.BlockSeq) (uint64, error) {
	if r.off >= r.end {
		return 0, io.EOF
	}
	var done uint64
	buf := make([]byte, 1<<16)
	for !dsts.IsEmpty() && r.off < r.end {
		if r.off >= r.f.node.Size {
			n, err := safemem.ZeroSeq(dsts.TakeFirst64(uint64(r.end - r.off)))
			r.off += int64(n)
			done += n
			return done, err
		}
		want := min(int64(len(buf)), r.f.node.Size-r.off, int64(dsts.NumBytes()))
		if want <= 0 {
			break
		}
		n, err := r.f.fs.image.ReadAt(buf[:want], r.f.node.At+r.off)
		if n > 0 {
			c, cerr := safemem.CopySeq(dsts, safemem.BlockSeqOf(safemem.BlockFromSafeSlice(buf[:n])))
			r.off += int64(c)
			done += c
			dsts = dsts.DropFirst64(c)
			if cerr != nil {
				return done, cerr
			}
		}
		if n < int(want) {
			// The image is shorter than its index says.
			if err == nil || err == io.EOF {
				err = io.ErrUnexpectedEOF
			}
			return done, err
		}
	}
	return done, nil
}

// AddMapping implements memmap.Mappable.AddMapping.
func (f *fileInode) AddMapping(ctx context.Context, ms memmap.MappingSpace, ar hostarch.AddrRange, offset uint64, writable bool) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.mappings.AddMapping(ms, ar, offset, writable)
	return nil
}

// RemoveMapping implements memmap.Mappable.RemoveMapping.
func (f *fileInode) RemoveMapping(ctx context.Context, ms memmap.MappingSpace, ar hostarch.AddrRange, offset uint64, writable bool) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.mappings.RemoveMapping(ms, ar, offset, writable)
}

// CopyMapping implements memmap.Mappable.CopyMapping.
func (f *fileInode) CopyMapping(ctx context.Context, ms memmap.MappingSpace, srcAR, dstAR hostarch.AddrRange, offset uint64, writable bool) error {
	return f.AddMapping(ctx, ms, dstAR, offset, writable)
}

// readahead is how much of a file is copied into memory around a page
// that is touched. A fault costs the application a trip to its kernel;
// the file's bytes are in this machine's memory already, most of the time.
const readahead = 1 << 20

// fillRange is what to copy for a fault on required: no more than
// optional, and no more than readahead if required is less.
func fillRange(required, optional memmap.MappableRange) memmap.MappableRange {
	if required.Length() >= readahead {
		return required
	}
	if optional.Length() <= readahead {
		return optional
	}
	start := max(required.Start&^(readahead-1), optional.Start)
	end := min(max(start+readahead, required.End), optional.End)
	return memmap.MappableRange{Start: start, End: end}
}

// Translate implements memmap.Mappable.Translate.
func (f *fileInode) Translate(ctx context.Context, required, optional memmap.MappableRange, at hostarch.AccessType) ([]memmap.Translation, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	size := uint64(f.node.Size)
	pgend, ok := hostarch.PageRoundUp(size)
	if !ok {
		return nil, &memmap.BusError{Err: linuxerr.EFBIG}
	}
	if required.Start >= pgend {
		return nil, &memmap.BusError{Err: io.EOF}
	}
	beyond := required.End > pgend
	if beyond {
		required.End = pgend
	}
	if optional.End > pgend {
		optional.End = pgend
	}
	_, cerr := f.cache.Fill(ctx, required, fillRange(required, optional), size, f.fs.mf, pgalloc.AllocOpts{
		Kind: usage.PageCache,
		Mode: pgalloc.AllocateAndWritePopulate,
	}, func(ctx context.Context, dsts safemem.BlockSeq, offset uint64) (uint64, error) {
		r := &reader{f: f, off: int64(offset), end: int64(size)}
		return r.ReadToBlocks(dsts)
	})
	var ts []memmap.Translation
	var done uint64
	for seg := f.cache.FindSegment(required.Start); seg.Ok() && seg.Start() < required.End; seg, _ = seg.NextNonEmpty() {
		mr := seg.Range().Intersect(optional)
		ts = append(ts, memmap.Translation{
			Source: mr,
			File:   f.fs.mf,
			Offset: seg.FileRangeOf(mr).Start,
			Perms:  hostarch.AnyAccess,
		})
		done = mr.End
	}
	// An error of the copying counts only if it is in what was asked for.
	if done < required.End && cerr != nil {
		return ts, &memmap.BusError{Err: cerr}
	}
	if beyond {
		return ts, &memmap.BusError{Err: io.EOF}
	}
	return ts, nil
}

// InvalidateUnsavable implements memmap.Mappable.InvalidateUnsavable.
func (*fileInode) InvalidateUnsavable(context.Context) error { return nil }

// fileFD is an open regular file.
type fileFD struct {
	vfs.FileDescriptionDefaultImpl
	vfs.LockFD

	vfsfd vfs.FileDescription
	inode *fileInode

	offMu sync.Mutex
	off   int64
}

// Release implements vfs.FileDescriptionImpl.Release.
func (*fileFD) Release(context.Context) {}

// Stat implements vfs.FileDescriptionImpl.Stat.
func (fd *fileFD) Stat(ctx context.Context, opts vfs.StatOptions) (linux.Statx, error) {
	return fd.inode.Stat(ctx, fd.vfsfd.Mount().Filesystem(), opts)
}

// SetStat implements vfs.FileDescriptionImpl.SetStat.
func (*fileFD) SetStat(context.Context, vfs.SetStatOptions) error { return linuxerr.EROFS }

// PRead implements vfs.FileDescriptionImpl.PRead.
func (fd *fileFD) PRead(ctx context.Context, dst usermem.IOSequence, offset int64, opts vfs.ReadOptions) (int64, error) {
	if offset < 0 {
		return 0, linuxerr.EINVAL
	}
	if dst.NumBytes() == 0 {
		return 0, nil
	}
	r := &reader{f: fd.inode, off: offset, end: fd.inode.node.Size}
	return dst.CopyOutFrom(ctx, r)
}

// Read implements vfs.FileDescriptionImpl.Read.
func (fd *fileFD) Read(ctx context.Context, dst usermem.IOSequence, opts vfs.ReadOptions) (int64, error) {
	fd.offMu.Lock()
	defer fd.offMu.Unlock()
	n, err := fd.PRead(ctx, dst, fd.off, opts)
	fd.off += n
	return n, err
}

// Seek implements vfs.FileDescriptionImpl.Seek.
func (fd *fileFD) Seek(ctx context.Context, offset int64, whence int32) (int64, error) {
	fd.offMu.Lock()
	defer fd.offMu.Unlock()
	switch whence {
	case linux.SEEK_SET:
	case linux.SEEK_CUR:
		offset += fd.off
	case linux.SEEK_END:
		offset += fd.inode.node.Size
	default:
		return 0, linuxerr.EINVAL
	}
	if offset < 0 {
		return 0, linuxerr.EINVAL
	}
	fd.off = offset
	return offset, nil
}

// ConfigureMMap implements vfs.FileDescriptionImpl.ConfigureMMap.
func (fd *fileFD) ConfigureMMap(ctx context.Context, opts *memmap.MMapOpts) error {
	return vfs.GenericConfigureMMap(&fd.vfsfd, fd.inode, opts)
}
