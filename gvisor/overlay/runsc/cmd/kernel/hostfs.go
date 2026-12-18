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
	"encoding/binary"
	"io"
	"math"
	"path"
	"strconv"
	"unsafe"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/hostarch"
	"gvisor.dev/gvisor/pkg/safemem"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/kernfs"
	"gvisor.dev/gvisor/pkg/sentry/fsutil"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/ktime"
	"gvisor.dev/gvisor/pkg/sentry/memmap"
	"gvisor.dev/gvisor/pkg/sentry/pgalloc"
	"gvisor.dev/gvisor/pkg/sentry/usage"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/sync"
	"gvisor.dev/gvisor/pkg/usermem"
)

// The container's directory of the host.
//
// A container can be given one directory of the host. It is a file system
// of the container's kernel that keeps nothing itself: a file that is
// read is read from the host, a file that is written is written on the
// host at once, and what a name is, the host is asked each time. So the
// container and the programs of the host see each other's changes.
//
// The exception is a file that is mapped into memory. Its mapped pages
// are copies in the container's memory. All processes of the container
// see the same copies, and what they change there is written to the host
// when a program asks for it (msync, fsync), when a program closes the
// file, when the last mapping of a page goes, and when the container ends.
// A program of the host that changes the file meanwhile is not seen in
// pages that are mapped already.
//
// The host is reached with one call (keep/src/files.rs): a file is named
// by a handle for an open directory and one name in it, never by a path,
// and the host follows no symbolic link. A link's text is given to the
// container's kernel, which resolves it among the container's files.
//
// Whoever looks at a file is its owner: the host's files belong to one
// user of the host, and the container's users are not the host's.
// Changing the owner does nothing. Sockets, pipes and devices of the host
// are not there, and none can be made; nor can a file get a second name.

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
	fileLook     = 9
	fileRename   = 10
	fileReadLink = 11
	fileMakeLink = 12
	fileSetMode  = 13
	fileSetTimes = 14
	fileSync     = 15

	// How to open.
	fileToWrite   = 1
	fileCreate    = 2
	fileExclusive = 4
	fileDirectory = 8
)

// What something of the host is.
const (
	hostFile      = 1
	hostDirectory = 2
	hostLink      = 3
)

// At most this many directories are kept open on the host beside those
// in use. The others are opened again when they are needed.
const hostDirectories = 128

// At most this much is read or written with one call.
const hostPiece = 1 << 20

func fileCall(op, handle uintptr, memory []byte, arg uintptr) (uintptr, error) {
	var p unsafe.Pointer
	if len(memory) > 0 {
		p = unsafe.Pointer(&memory[0])
	}
	r, _, errno := unix.Syscall6(sysFile, op, handle, uintptr(p), uintptr(len(memory)), arg, 0)
	if errno != 0 {
		return 0, linuxerr.ErrorFromUnix(errno)
	}
	return r, nil
}

// hostIs is what the host says something is.
type hostIs struct {
	kind    uint64
	size    uint64
	mode    uint64
	changed uint64
	number  uint64
	links   uint64
}

func hostIsFrom(b []byte) hostIs {
	n := func(i int) uint64 { return binary.LittleEndian.Uint64(b[8*i:]) }
	return hostIs{n(0), n(1), n(2), n(3), n(4), n(5)}
}

// hostStat says what the open handle is.
func hostStat(handle uintptr) (hostIs, error) {
	var b [48]byte
	if _, err := fileCall(fileStat, handle, b[:], 0); err != nil {
		return hostIs{}, err
	}
	return hostIsFrom(b[:]), nil
}

// hostLook says what name is in the open directory handle.
func hostLook(handle uintptr, name string) (hostIs, error) {
	if len(name) > linux.NAME_MAX {
		return hostIs{}, linuxerr.ENAMETOOLONG
	}
	var b [linux.NAME_MAX + 1]byte
	copy(b[:], name)
	if _, err := fileCall(fileLook, handle, b[:], uintptr(len(name))); err != nil {
		return hostIs{}, err
	}
	return hostIsFrom(b[:]), nil
}

// hostFSType is the kind of file system that a directory of the host is.
type hostFSType struct {
	mf *pgalloc.MemoryFile
	// made are the file systems of this kind: one for each directory
	// that was mounted.
	made []*hostFS
}

const hostFSName = "keep"

// Name implements vfs.FilesystemType.Name.
func (*hostFSType) Name() string { return hostFSName }

// Release implements vfs.FilesystemType.Release.
func (*hostFSType) Release(context.Context) {}

// GetFilesystem implements vfs.FilesystemType.GetFilesystem.
func (t *hostFSType) GetFilesystem(ctx context.Context, vfsObj *vfs.VirtualFilesystem, creds *auth.Credentials, source string, opts vfs.GetFilesystemOptions) (*vfs.Filesystem, *vfs.Dentry, error) {
	// Which directory: the host opened them before this program started,
	// and their handles are the numbers from 0 on. Each is mounted once.
	handle, err := strconv.ParseUint(source, 10, 16)
	if err != nil {
		return nil, nil, linuxerr.EINVAL
	}
	for _, other := range t.made {
		if other.handle == uintptr(handle) {
			return nil, nil, linuxerr.EBUSY
		}
	}
	minor, err := vfsObj.GetAnonBlockDevMinor()
	if err != nil {
		return nil, nil, err
	}
	fs := &hostFS{mf: t.mf, minor: minor, handle: uintptr(handle), clock: ktime.RealtimeClockFromContext(ctx), mapped: map[*hostInode]struct{}{}}
	fs.VFSFilesystem().Init(vfsObj, t, fs)
	is, err := hostStat(fs.handle)
	if err != nil {
		return nil, nil, err
	}
	var root *hostInode
	switch is.kind {
	case hostDirectory:
		root = &hostInode{fs: fs, kind: hostDirectory, number: is.number, handle: fs.handle, open: true}
	case hostFile:
		// One file and nothing beside it. The host opened it, to read and
		// to write if it may be written, and its handle stays: every
		// description of the file uses it.
		root = &hostInode{fs: fs, kind: hostFile, number: is.number, given: true,
			reads: fs.handle, hasReads: true, writes: fs.handle, hasWrites: true}
	default:
		return nil, nil, linuxerr.EINVAL
	}
	root.set(is)
	var d kernfs.Dentry
	d.InitRoot(&fs.Filesystem, root)
	t.made = append(t.made, fs)
	return fs.VFSFilesystem(), d.VFSDentry(), nil
}

// hostFS is the directory of the host as a file system.
type hostFS struct {
	kernfs.Filesystem

	mf    *pgalloc.MemoryFile
	minor uint32
	// handle is the handle of the directory itself, or of the one file,
	// which the host opened.
	handle uintptr
	clock  ktime.Clock

	// host is held for whatever uses the handle of a directory, and for
	// what an inode knows about its place and its handles. Nothing else
	// is locked while it is held.
	host sync.Mutex
	// dirs are the directories with an open handle, the one used last at
	// the end. The directory itself is not among them.
	dirs []*hostInode

	// mappedMu protects mapped. Nothing else is locked while it is held.
	mappedMu sync.Mutex
	// mapped are the files with pages in memory.
	mapped map[*hostInode]struct{}
}

// Release implements vfs.FilesystemImpl.Release.
func (fs *hostFS) Release(ctx context.Context) {
	fs.Filesystem.VFSFilesystem().VirtualFilesystem().PutAnonBlockDevMinor(fs.minor)
	fs.Filesystem.Release(ctx)
}

// MountOptions implements vfs.FilesystemImpl.MountOptions.
func (fs *hostFS) MountOptions() string { return "" }

// RenameAt implements vfs.FilesystemImpl.RenameAt. The host is not asked
// whether the new name is free, so a rename that must not replace
// anything is refused, as Linux refuses it on a file system that cannot
// do it.
func (fs *hostFS) RenameAt(ctx context.Context, rp *vfs.ResolvingPath, oldParentVD vfs.VirtualDentry, oldName string, opts vfs.RenameOptions) error {
	if opts.Flags != 0 {
		return linuxerr.EINVAL
	}
	return fs.Filesystem.RenameAt(ctx, rp, oldParentVD, oldName, opts)
}

// handleLocked gives the handle of the directory d, which is opened if it
// is not open.
//
// Precondition: fs.host is locked.
func (fs *hostFS) handleLocked(d *hostInode) (uintptr, error) {
	if d.open {
		for at, other := range fs.dirs {
			if other == d {
				copy(fs.dirs[at:], fs.dirs[at+1:])
				fs.dirs[len(fs.dirs)-1] = d
				break
			}
		}
		return d.handle, nil
	}
	if d.gone || d.parent == nil {
		return 0, linuxerr.ENOENT
	}
	up, err := fs.handleLocked(d.parent)
	if err != nil {
		return 0, err
	}
	h, err := fileCall(fileOpen, up, []byte(d.name), fileDirectory)
	if err != nil {
		return 0, err
	}
	// The name may be another directory's by now.
	if is, err := hostStat(h); err != nil || is.number != d.number {
		fileCall(fileClose, h, nil, 0)
		return 0, linuxerr.ESTALE
	}
	d.handle, d.open = h, true
	fs.dirs = append(fs.dirs, d)
	return h, nil
}

// trimLocked closes directories that were not used for longest, if there
// are too many open.
//
// Precondition: fs.host is locked, and no handle of a directory is in use.
func (fs *hostFS) trimLocked() {
	for len(fs.dirs) > hostDirectories {
		d := fs.dirs[0]
		fs.dirs = fs.dirs[1:]
		fileCall(fileClose, d.handle, nil, 0)
		d.open = false
	}
}

// forgetLocked closes the handle of the directory d, if it is open.
//
// Precondition: fs.host is locked.
func (fs *hostFS) forgetLocked(d *hostInode) {
	if !d.open || d.parent == nil {
		return
	}
	for at, other := range fs.dirs {
		if other == d {
			fs.dirs = append(fs.dirs[:at], fs.dirs[at+1:]...)
			break
		}
	}
	fileCall(fileClose, d.handle, nil, 0)
	d.open = false
}

// in runs f with the handle of the directory d.
func (fs *hostFS) in(d *hostInode, f func(handle uintptr) error) error {
	fs.host.Lock()
	defer fs.host.Unlock()
	defer fs.trimLocked()
	h, err := fs.handleLocked(d)
	if err != nil {
		return err
	}
	return f(h)
}

// look says what name is in the directory d.
func (fs *hostFS) look(d *hostInode, name string) (is hostIs, err error) {
	err = fs.in(d, func(h uintptr) error {
		is, err = hostLook(h, name)
		return err
	})
	return is, err
}

// flush writes to the host what was changed in mapped memory and is not
// written yet, for all files.
func (fs *hostFS) flush(ctx context.Context) {
	fs.mappedMu.Lock()
	var all []*hostInode
	for i := range fs.mapped {
		all = append(all, i)
	}
	fs.mappedMu.Unlock()
	for _, i := range all {
		i.writeBack(ctx)
	}
}

// hostInode is a file, a directory or a symbolic link of the host.
type hostInode struct {
	kernfs.InodeNoopRefCount
	kernfs.InodeNotAnonymous
	kernfs.InodeWatches
	kernfs.InodeFSOwned

	fs *hostFS
	// What it is, the host's number for it, and for a link what it says.
	// These do not change: a name that is something else is another
	// inode.
	kind   uint64
	number uint64
	link   string

	// Its place, and its handles on the host. Protected by fs.host.
	//
	// parent and name are where it is; the directory itself has no
	// parent. gone says that it has no name any more.
	parent *hostInode
	name   string
	gone   bool
	// given says that it is the one file that the host gave by itself:
	// its handles are the host's, and are not closed.
	given bool
	// handle is the handle of a directory, if open.
	handle uintptr
	open   bool
	// descriptions counts the open file descriptions of a file. While
	// there are any, the file has a handle to read with (reads, or
	// writes if it has none to read only), and one to write with if a
	// description writes.
	descriptions int
	reads        uintptr
	hasReads     bool
	writes       uintptr
	hasWrites    bool

	// What the host last said about it. Protected by attrMu.
	attrMu sync.Mutex
	is     hostIs

	locks vfs.FileLocks

	// appendMu makes finding the end of a file and writing there one step.
	appendMu sync.Mutex

	// mapsMu protects mappings. It is locked before dataMu.
	mapsMu   sync.Mutex
	mappings memmap.MappingSet
	// dataMu protects cache and dirty.
	dataMu sync.RWMutex
	// cache holds the pages of the file that are mapped, in the memory
	// file. dirty says which of them may have been changed there.
	cache fsutil.FileRangeSet
	dirty fsutil.DirtySet
}

// set notes what the host said.
func (i *hostInode) set(is hostIs) {
	i.attrMu.Lock()
	i.is = is
	i.attrMu.Unlock()
}

// newInode makes the inode for name in the directory i, which the host
// says is is.
func (i *hostInode) newInode(name string, is hostIs, handle uintptr) (*hostInode, error) {
	child := &hostInode{fs: i.fs, kind: is.kind, number: is.number, parent: i, name: name, is: is}
	switch is.kind {
	case hostFile, hostDirectory:
	case hostLink:
		b := make([]byte, linux.PATH_MAX)
		copy(b, name)
		n, err := fileCall(fileReadLink, handle, b, uintptr(len(name)))
		if err != nil {
			return nil, err
		}
		child.link = string(b[:n])
	default:
		// A socket, a pipe or a device of the host: not there.
		return nil, linuxerr.ENOENT
	}
	return child, nil
}

// fileType is the kind as Linux says it.
func (i *hostInode) fileType() linux.FileMode {
	switch i.kind {
	case hostDirectory:
		return linux.ModeDirectory
	case hostLink:
		return linux.ModeSymlink
	}
	return linux.ModeRegular
}

// handleOf gives a handle for the inode itself, if it has one open.
//
// Precondition: fs.host is locked.
func (i *hostInode) handleLocked() (uintptr, bool) {
	switch {
	case i.hasWrites:
		return i.writes, true
	case i.hasReads:
		return i.reads, true
	case i.open:
		return i.handle, true
	}
	return 0, false
}

// ask asks the host what the inode is now. If the host does not say, it
// is what it was.
func (i *hostInode) ask() hostIs {
	fs := i.fs
	fs.host.Lock()
	var is hostIs
	var err error
	if h, ok := i.handleLocked(); ok {
		// By its handle: it may have no name any more.
		is, err = hostStat(h)
	} else if i.gone || i.parent == nil {
		err = linuxerr.ENOENT
	} else {
		var up uintptr
		if up, err = fs.handleLocked(i.parent); err == nil {
			is, err = hostLook(up, i.name)
		}
		fs.trimLocked()
		if err == nil && (is.number != i.number || is.kind != i.kind) {
			// The name is something else's now.
			i.gone = true
			err = linuxerr.ENOENT
		}
	}
	fs.host.Unlock()
	i.attrMu.Lock()
	defer i.attrMu.Unlock()
	if err == nil {
		i.is = is
	}
	return i.is
}

// change makes a call that changes the inode: by its handle if it has
// one, and by its name otherwise.
func (i *hostInode) change(op, arg uintptr) error {
	fs := i.fs
	fs.host.Lock()
	defer fs.host.Unlock()
	if h, ok := i.handleLocked(); ok {
		_, err := fileCall(op, h, nil, arg)
		return err
	}
	if i.gone || i.parent == nil {
		return nil
	}
	defer fs.trimLocked()
	up, err := fs.handleLocked(i.parent)
	if err != nil {
		return err
	}
	_, err = fileCall(op, up, []byte(i.name), arg)
	return err
}

// use opens the file on the host for one more file description.
func (i *hostInode) use(toWrite bool) error {
	fs := i.fs
	fs.host.Lock()
	defer fs.host.Unlock()
	defer fs.trimLocked()
	need := func(how uintptr) (uintptr, error) {
		if i.gone || i.parent == nil {
			return 0, linuxerr.ENOENT
		}
		up, err := fs.handleLocked(i.parent)
		if err != nil {
			return 0, err
		}
		return fileCall(fileOpen, up, []byte(i.name), how)
	}
	if toWrite && !i.hasWrites {
		h, err := need(fileToWrite)
		if err != nil {
			return err
		}
		i.writes, i.hasWrites = h, true
	}
	if !toWrite && !i.hasReads && !i.hasWrites {
		h, err := need(0)
		if err != nil {
			return err
		}
		i.reads, i.hasReads = h, true
	}
	i.descriptions++
	return nil
}

// unuse is the end of a file description. With the last one, the file is
// closed on the host.
func (i *hostInode) unuse(ctx context.Context, counted bool) {
	fs := i.fs
	fs.host.Lock()
	if counted {
		i.descriptions--
	}
	last := i.descriptions == 0
	fs.host.Unlock()
	if !last {
		return
	}
	// Nothing is mapped any more, or the mapping would hold a
	// description. What is left to write is written with the handles
	// that are about to go.
	i.writeBack(ctx)
	fs.host.Lock()
	defer fs.host.Unlock()
	if i.descriptions != 0 || i.given {
		return
	}
	if i.hasReads {
		fileCall(fileClose, i.reads, nil, 0)
		i.hasReads = false
	}
	if i.hasWrites {
		fileCall(fileClose, i.writes, nil, 0)
		i.hasWrites = false
	}
}

// reading gives the handle to read the file with.
func (i *hostInode) reading() (uintptr, error) {
	i.fs.host.Lock()
	defer i.fs.host.Unlock()
	switch {
	case i.hasReads:
		return i.reads, nil
	case i.hasWrites:
		return i.writes, nil
	}
	return 0, linuxerr.EBADF
}

// writing gives the handle to write the file with.
func (i *hostInode) writing() (uintptr, error) {
	i.fs.host.Lock()
	defer i.fs.host.Unlock()
	if i.hasWrites {
		return i.writes, nil
	}
	return 0, linuxerr.EBADF
}

// CheckPermissions implements kernfs.Inode.CheckPermissions. Whoever asks
// is the owner.
func (i *hostInode) CheckPermissions(ctx context.Context, creds *auth.Credentials, ats vfs.AccessTypes) error {
	return vfs.GenericCheckPermissions(creds, ats, i.Mode(), nil, creds.EffectiveKUID, creds.EffectiveKGID)
}

// Mode implements kernfs.Inode.Mode.
func (i *hostInode) Mode() linux.FileMode {
	if i.kind == hostLink {
		return linux.ModeSymlink | 0777
	}
	i.attrMu.Lock()
	defer i.attrMu.Unlock()
	return i.fileType() | linux.FileMode(i.is.mode&0777)
}

// UID implements kernfs.Inode.UID.
func (i *hostInode) UID() auth.KUID { return auth.RootKUID }

// GID implements kernfs.Inode.GID.
func (i *hostInode) GID() auth.KGID { return auth.RootKGID }

// Stat implements kernfs.Inode.Stat.
func (i *hostInode) Stat(ctx context.Context, _ *vfs.Filesystem, opts vfs.StatOptions) (linux.Statx, error) {
	is := i.ask()
	creds := auth.CredentialsFromContext(ctx)
	when := linux.NsecToStatxTimestamp(int64(is.changed))
	stat := linux.Statx{
		Mask:     linux.STATX_BASIC_STATS,
		Blksize:  4096,
		Nlink:    uint32(is.links),
		UID:      uint32(creds.EffectiveKUID),
		GID:      uint32(creds.EffectiveKGID),
		Mode:     uint16(i.fileType()) | uint16(is.mode&0777),
		Ino:      i.number,
		Size:     is.size,
		Blocks:   (is.size + 511) / 512,
		Atime:    when,
		Mtime:    when,
		Ctime:    when,
		DevMajor: linux.UNNAMED_MAJOR,
		DevMinor: i.fs.minor,
	}
	if i.kind == hostLink {
		stat.Mode = uint16(linux.ModeSymlink) | 0777
		stat.Size = uint64(len(i.link))
	}
	return stat, nil
}

// SetStat implements kernfs.Inode.SetStat.
func (i *hostInode) SetStat(ctx context.Context, _ *vfs.Filesystem, creds *auth.Credentials, opts vfs.SetStatOptions) error {
	if err := vfs.CheckSetStat(ctx, creds, &opts, i.Mode(), nil, creds.EffectiveKUID, creds.EffectiveKGID); err != nil {
		return err
	}
	stat := &opts.Stat
	if stat.Mask&linux.STATX_SIZE != 0 {
		switch i.kind {
		case hostFile:
			if err := i.resize(stat.Size); err != nil {
				return err
			}
		case hostDirectory:
			return linuxerr.EISDIR
		default:
			return linuxerr.EINVAL
		}
	}
	if stat.Mask&linux.STATX_MODE != 0 {
		if err := i.change(fileSetMode, uintptr(stat.Mode&0777)); err != nil {
			return err
		}
	}
	// The owner is whoever looks: a new one changes nothing. The time of
	// the last read is not kept.
	if stat.Mask&linux.STATX_MTIME != 0 {
		when := stat.Mtime.ToNsec()
		if stat.Mtime.Nsec == linux.UTIME_NOW {
			when = i.fs.clock.Now().Nanoseconds()
		}
		if when < 0 {
			when = 0
		}
		if err := i.change(fileSetTimes, uintptr(when)); err != nil {
			return err
		}
	}
	return nil
}

// resize makes the file size bytes long.
func (i *hostInode) resize(size uint64) error {
	if err := i.use(true); err != nil {
		return err
	}
	h, err := i.writing()
	if err == nil {
		_, err = fileCall(fileTruncate, h, nil, uintptr(size))
	}
	if err == nil {
		// No page behind the new end stays mapped, whoever mapped it,
		// and none stays in memory.
		end := hostarch.PageRoundDown(uint64(math.MaxUint64))
		if from, ok := hostarch.PageRoundUp(size); ok && from < end {
			i.mapsMu.Lock()
			i.mappings.Invalidate(memmap.MappableRange{Start: from, End: end}, memmap.InvalidateOpts{InvalidatePrivate: true})
			i.mapsMu.Unlock()
			i.dataMu.Lock()
			i.cache.Truncate(size, i.fs.mf)
			i.dirty.KeepClean(memmap.MappableRange{Start: from, End: end})
			i.dataMu.Unlock()
		}
	}
	i.unuse(context.Background(), true)
	return err
}

// Readlink implements kernfs.Inode.Readlink.
func (i *hostInode) Readlink(context.Context, *vfs.Mount) (string, error) {
	if i.kind != hostLink {
		return "", linuxerr.EINVAL
	}
	return i.link, nil
}

// Getlink implements kernfs.Inode.Getlink.
func (i *hostInode) Getlink(context.Context, *vfs.Mount) (vfs.VirtualDentry, string, error) {
	if i.kind != hostLink {
		return vfs.VirtualDentry{}, "", linuxerr.EINVAL
	}
	return vfs.VirtualDentry{}, i.link, nil
}

// HasChildren implements kernfs.Inode.HasChildren. The host says whether
// a directory is empty when it is asked to remove it.
func (i *hostInode) HasChildren() bool { return false }

// Lookup implements kernfs.Inode.Lookup.
func (i *hostInode) Lookup(ctx context.Context, name string) (kernfs.Inode, error) {
	var child *hostInode
	err := i.fs.in(i, func(h uintptr) error {
		is, err := hostLook(h, name)
		if err != nil {
			return err
		}
		child, err = i.newInode(name, is, h)
		return err
	})
	if err != nil {
		return nil, err
	}
	return child, nil
}

// Valid implements kernfs.Inode.Valid: the name is still this, if the
// host says so.
func (i *hostInode) Valid(ctx context.Context, parent *kernfs.Dentry, name string) bool {
	in, ok := parent.Inode().(*hostInode)
	if !ok {
		return false
	}
	is, err := i.fs.look(in, name)
	if err != nil || is.kind != i.kind || is.number != i.number {
		return false
	}
	i.set(is)
	return true
}

// Keep implements kernfs.Inode.Keep.
func (i *hostInode) Keep() bool { return true }

// IterDirents implements kernfs.Inode.IterDirents. A directory's
// description lists it itself.
func (i *hostInode) IterDirents(ctx context.Context, mnt *vfs.Mount, cb vfs.IterDirentsCallback, offset, relOffset int64) (int64, error) {
	return offset, nil
}

// NewFile implements kernfs.Inode.NewFile.
func (i *hostInode) NewFile(ctx context.Context, name string, opts vfs.OpenOptions) (kernfs.Inode, error) {
	var child *hostInode
	err := i.fs.in(i, func(h uintptr) error {
		how := fileToWrite | fileCreate | fileExclusive | uintptr(opts.Mode&0777)<<16
		made, err := fileCall(fileOpen, h, []byte(name), how)
		if err != nil {
			return err
		}
		is, err := hostStat(made)
		if err == nil {
			child, err = i.newInode(name, is, h)
		}
		if err != nil {
			fileCall(fileClose, made, nil, 0)
			return err
		}
		// The handle stays for the description that is opened next: the
		// file may be one that cannot be opened to write again.
		child.writes, child.hasWrites = made, true
		return nil
	})
	if err != nil {
		return nil, err
	}
	return child, nil
}

// NewDir implements kernfs.Inode.NewDir.
func (i *hostInode) NewDir(ctx context.Context, name string, opts vfs.MkdirOptions) (kernfs.Inode, error) {
	var child *hostInode
	err := i.fs.in(i, func(h uintptr) error {
		how := fileDirectory | fileCreate | fileExclusive | uintptr(opts.Mode&0777)<<16
		made, err := fileCall(fileOpen, h, []byte(name), how)
		if err != nil {
			return err
		}
		is, err := hostStat(made)
		if err == nil {
			child, err = i.newInode(name, is, h)
		}
		if err != nil {
			fileCall(fileClose, made, nil, 0)
			return err
		}
		child.handle, child.open = made, true
		i.fs.dirs = append(i.fs.dirs, child)
		return nil
	})
	if err != nil {
		return nil, err
	}
	return child, nil
}

// NewLink implements kernfs.Inode.NewLink.
func (i *hostInode) NewLink(context.Context, string, kernfs.Inode) (kernfs.Inode, error) {
	return nil, linuxerr.EPERM
}

// NewSymlink implements kernfs.Inode.NewSymlink.
func (i *hostInode) NewSymlink(ctx context.Context, name, target string) (kernfs.Inode, error) {
	var child *hostInode
	err := i.fs.in(i, func(h uintptr) error {
		if _, err := fileCall(fileMakeLink, h, []byte(name+"/"+target), 0); err != nil {
			return err
		}
		is, err := hostLook(h, name)
		if err != nil {
			return err
		}
		child, err = i.newInode(name, is, h)
		return err
	})
	if err != nil {
		return nil, err
	}
	return child, nil
}

// NewNode implements kernfs.Inode.NewNode.
func (i *hostInode) NewNode(context.Context, string, vfs.MknodOptions) (kernfs.Inode, error) {
	return nil, linuxerr.EPERM
}

// remove removes name, which is child, from the directory i.
func (i *hostInode) remove(name string, child kernfs.Inode) error {
	return i.fs.in(i, func(h uintptr) error {
		if _, err := fileCall(fileRemove, h, []byte(name), 0); err != nil {
			return err
		}
		if c, ok := child.(*hostInode); ok {
			c.gone = true
			i.fs.forgetLocked(c)
		}
		return nil
	})
}

// Unlink implements kernfs.Inode.Unlink.
func (i *hostInode) Unlink(ctx context.Context, name string, child kernfs.Inode) error {
	return i.remove(name, child)
}

// RmDir implements kernfs.Inode.RmDir.
func (i *hostInode) RmDir(ctx context.Context, name string, child kernfs.Inode) error {
	return i.remove(name, child)
}

// Rename implements kernfs.Inode.Rename.
func (i *hostInode) Rename(ctx context.Context, oldname, newname string, child, dstDir kernfs.Inode) error {
	to, ok := dstDir.(*hostInode)
	if !ok {
		return linuxerr.EXDEV
	}
	fs := i.fs
	fs.host.Lock()
	defer fs.host.Unlock()
	defer fs.trimLocked()
	from, err := fs.handleLocked(i)
	if err != nil {
		return err
	}
	into, err := fs.handleLocked(to)
	if err != nil {
		return err
	}
	if _, err := fileCall(fileRename, from, []byte(oldname+"/"+newname), into); err != nil {
		return err
	}
	if c, ok := child.(*hostInode); ok {
		c.parent, c.name = to, newname
	}
	return nil
}

// StatFS implements kernfs.Inode.StatFS. How much room the host has is
// not asked: there is said to be a lot.
func (i *hostInode) StatFS(context.Context, *vfs.Filesystem) (linux.Statfs, error) {
	stat := vfs.GenericStatFS(linux.V9FS_MAGIC)
	stat.BlockSize = 4096
	stat.Blocks = 1 << 28
	stat.BlocksFree = 1 << 27
	stat.BlocksAvailable = 1 << 27
	stat.Files = 1 << 24
	stat.FilesFree = 1 << 23
	return stat, nil
}

// Open implements kernfs.Inode.Open.
func (i *hostInode) Open(ctx context.Context, rp *vfs.ResolvingPath, d *kernfs.Dentry, opts vfs.OpenOptions) (*vfs.FileDescription, error) {
	switch i.kind {
	case hostDirectory:
		fd := &hostDirFD{inode: i}
		fd.LockFD.Init(&i.locks)
		if err := fd.vfsfd.Init(fd, opts.Flags, rp.Credentials(), rp.Mount(), d.VFSDentry(), &vfs.FileDescriptionOptions{}); err != nil {
			return nil, err
		}
		return &fd.vfsfd, nil
	case hostLink:
		return nil, linuxerr.ELOOP
	}
	toWrite := vfs.AccessTypesForOpenFlags(&opts).MayWrite()
	if err := i.use(toWrite); err != nil {
		// A handle that was kept for this goes.
		i.unuse(ctx, false)
		return nil, err
	}
	if opts.Flags&linux.O_TRUNC != 0 {
		if err := i.resize(0); err != nil {
			i.unuse(ctx, true)
			return nil, err
		}
	}
	fd := &hostFileFD{inode: i}
	fd.LockFD.Init(&i.locks)
	if err := fd.vfsfd.Init(fd, opts.Flags, rp.Credentials(), rp.Mount(), d.VFSDentry(), &vfs.FileDescriptionOptions{}); err != nil {
		i.unuse(ctx, true)
		return nil, err
	}
	return &fd.vfsfd, nil
}

// hostDefaults is what a description does if nothing else says: one step
// further in than what a directory says about reading and writing.
type hostDefaults struct {
	vfs.FileDescriptionDefaultImpl
}

// hostDirFD is an open directory of the host.
type hostDirFD struct {
	vfsfd vfs.FileDescription
	hostDefaults
	vfs.DirectoryFileDescriptionDefaultImpl
	vfs.LockFD

	inode *hostInode

	mu sync.Mutex
	// off is where the next entry is: 0 is the directory itself, 1 the
	// one above, and from 2 on the entries of names.
	off int64
	// names is what the directory held when it was last read from its
	// start.
	names []vfs.Dirent
}

// Release implements vfs.FileDescriptionImpl.Release.
func (fd *hostDirFD) Release(context.Context) {}

// Stat implements vfs.FileDescriptionImpl.Stat.
func (fd *hostDirFD) Stat(ctx context.Context, opts vfs.StatOptions) (linux.Statx, error) {
	return fd.inode.Stat(ctx, fd.vfsfd.Mount().Filesystem(), opts)
}

// SetStat implements vfs.FileDescriptionImpl.SetStat.
func (fd *hostDirFD) SetStat(ctx context.Context, opts vfs.SetStatOptions) error {
	return fd.inode.SetStat(ctx, fd.vfsfd.Mount().Filesystem(), auth.CredentialsFromContext(ctx), opts)
}

// StatFS implements vfs.FileDescriptionImpl.StatFS.
func (fd *hostDirFD) StatFS(ctx context.Context) (linux.Statfs, error) {
	return fd.inode.StatFS(ctx, fd.vfsfd.Mount().Filesystem())
}

// list reads the names of the directory from the host.
func (fd *hostDirFD) list() ([]vfs.Dirent, error) {
	var all []vfs.Dirent
	buf := make([]byte, 1<<16)
	err := fd.inode.fs.in(fd.inode, func(h uintptr) error {
		for seen := uintptr(0); ; {
			n, err := fileCall(fileList, h, buf, seen)
			if err != nil {
				return err
			}
			if n == 0 {
				return nil
			}
			for at := uintptr(0); at < n; seen++ {
				size := uintptr(binary.LittleEndian.Uint16(buf[at:]))
				kind := uint64(buf[at+2])
				number := binary.LittleEndian.Uint64(buf[at+3:])
				name := string(buf[at+11 : at+11+size])
				at += 11 + size
				if kind == 0 {
					// The directory did not say what it is.
					is, err := hostLook(h, name)
					if err != nil {
						continue
					}
					kind = is.kind
				}
				var as uint8
				switch kind {
				case hostFile:
					as = linux.DT_REG
				case hostDirectory:
					as = linux.DT_DIR
				case hostLink:
					as = linux.DT_LNK
				default:
					// A socket, a pipe or a device of the host.
					continue
				}
				all = append(all, vfs.Dirent{Name: name, Type: as, Ino: number})
			}
		}
	})
	return all, err
}

// IterDirents implements vfs.FileDescriptionImpl.IterDirents.
func (fd *hostDirFD) IterDirents(ctx context.Context, cb vfs.IterDirentsCallback) error {
	fd.mu.Lock()
	defer fd.mu.Unlock()
	if fd.off == 0 {
		if err := cb.Handle(vfs.Dirent{Name: ".", Type: linux.DT_DIR, Ino: fd.inode.number, NextOff: 1}); err != nil {
			return err
		}
		fd.off = 1
	}
	if fd.off == 1 {
		above := fd.inode.number
		if d := fd.vfsfd.Dentry().Impl().(*kernfs.Dentry).Parent(); d != nil {
			if in, ok := d.Inode().(*hostInode); ok {
				above = in.number
			}
		}
		if err := cb.Handle(vfs.Dirent{Name: "..", Type: linux.DT_DIR, Ino: above, NextOff: 2}); err != nil {
			return err
		}
		fd.off = 2
	}
	if fd.off == 2 || fd.names == nil {
		names, err := fd.list()
		if err != nil {
			return err
		}
		fd.names = names
		if fd.names == nil {
			fd.names = []vfs.Dirent{}
		}
	}
	for fd.off-2 < int64(len(fd.names)) {
		entry := fd.names[fd.off-2]
		entry.NextOff = fd.off + 1
		if err := cb.Handle(entry); err != nil {
			return err
		}
		fd.off++
	}
	return nil
}

// Seek implements vfs.FileDescriptionImpl.Seek.
func (fd *hostDirFD) Seek(ctx context.Context, offset int64, whence int32) (int64, error) {
	fd.mu.Lock()
	defer fd.mu.Unlock()
	switch whence {
	case linux.SEEK_SET:
	case linux.SEEK_CUR:
		offset += fd.off
	default:
		return 0, linuxerr.EINVAL
	}
	if offset < 0 {
		return 0, linuxerr.EINVAL
	}
	fd.off = offset
	return offset, nil
}

// hostFileFD is an open file of the host.
type hostFileFD struct {
	vfsfd vfs.FileDescription
	vfs.FileDescriptionDefaultImpl
	vfs.LockFD

	inode *hostInode

	// offMu protects off, where the description is in the file.
	offMu sync.Mutex
	off   int64
}

// Release implements vfs.FileDescriptionImpl.Release.
func (fd *hostFileFD) Release(ctx context.Context) {
	fd.inode.unuse(ctx, true)
}

// OnClose implements vfs.FileDescriptionImpl.OnClose: what a program
// changed in mapped memory is on the host when it has closed the file.
func (fd *hostFileFD) OnClose(ctx context.Context) error {
	return fd.inode.writeBack(ctx)
}

// Stat implements vfs.FileDescriptionImpl.Stat.
func (fd *hostFileFD) Stat(ctx context.Context, opts vfs.StatOptions) (linux.Statx, error) {
	return fd.inode.Stat(ctx, fd.vfsfd.Mount().Filesystem(), opts)
}

// SetStat implements vfs.FileDescriptionImpl.SetStat.
func (fd *hostFileFD) SetStat(ctx context.Context, opts vfs.SetStatOptions) error {
	return fd.inode.SetStat(ctx, fd.vfsfd.Mount().Filesystem(), auth.CredentialsFromContext(ctx), opts)
}

// StatFS implements vfs.FileDescriptionImpl.StatFS.
func (fd *hostFileFD) StatFS(ctx context.Context) (linux.Statfs, error) {
	return fd.inode.StatFS(ctx, fd.vfsfd.Mount().Filesystem())
}

// Allocate implements vfs.FileDescriptionImpl.Allocate: the file is made
// long enough. The host is not asked to set room aside.
func (fd *hostFileFD) Allocate(ctx context.Context, mode, offset, length uint64) error {
	if mode != 0 {
		return linuxerr.EOPNOTSUPP
	}
	i := fd.inode
	i.appendMu.Lock()
	defer i.appendMu.Unlock()
	h, err := i.writing()
	if err != nil {
		return err
	}
	is, err := hostStat(h)
	if err != nil {
		return err
	}
	if end := offset + length; end > is.size {
		_, err = fileCall(fileTruncate, h, nil, uintptr(end))
	}
	return err
}

// PRead implements vfs.FileDescriptionImpl.PRead.
func (fd *hostFileFD) PRead(ctx context.Context, dst usermem.IOSequence, offset int64, opts vfs.ReadOptions) (int64, error) {
	if offset < 0 {
		return 0, linuxerr.EINVAL
	}
	if opts.Flags&^linux.RWF_HIPRI != 0 {
		return 0, linuxerr.EOPNOTSUPP
	}
	if dst.NumBytes() == 0 {
		return 0, nil
	}
	i := fd.inode
	h, err := i.reading()
	if err != nil {
		return 0, err
	}
	buf := make([]byte, min(dst.NumBytes(), hostPiece))
	var done int64
	for dst.NumBytes() > 0 {
		piece := buf[:min(int64(len(buf)), dst.NumBytes())]
		n, err := i.read(h, piece, uint64(offset+done))
		if err != nil {
			if done > 0 {
				return done, nil
			}
			return 0, err
		}
		if n == 0 {
			break
		}
		copied, err := dst.CopyOut(ctx, piece[:n])
		done += int64(copied)
		dst = dst.DropFirst(copied)
		if err != nil {
			return done, err
		}
		if n < len(piece) {
			break
		}
	}
	if done == 0 {
		return 0, io.EOF
	}
	return done, nil
}

// Read implements vfs.FileDescriptionImpl.Read.
func (fd *hostFileFD) Read(ctx context.Context, dst usermem.IOSequence, opts vfs.ReadOptions) (int64, error) {
	fd.offMu.Lock()
	n, err := fd.PRead(ctx, dst, fd.off, opts)
	fd.off += n
	fd.offMu.Unlock()
	return n, err
}

// PWrite implements vfs.FileDescriptionImpl.PWrite.
func (fd *hostFileFD) PWrite(ctx context.Context, src usermem.IOSequence, offset int64, opts vfs.WriteOptions) (int64, error) {
	n, _, err := fd.pwrite(ctx, src, offset, opts)
	return n, err
}

// Write implements vfs.FileDescriptionImpl.Write.
func (fd *hostFileFD) Write(ctx context.Context, src usermem.IOSequence, opts vfs.WriteOptions) (int64, error) {
	fd.offMu.Lock()
	n, off, err := fd.pwrite(ctx, src, fd.off, opts)
	fd.off = off
	fd.offMu.Unlock()
	return n, err
}

// pwrite writes at offset, or at the file's end if the description
// appends. It returns how much was written and where that ended.
func (fd *hostFileFD) pwrite(ctx context.Context, src usermem.IOSequence, offset int64, opts vfs.WriteOptions) (int64, int64, error) {
	if offset < 0 {
		return 0, offset, linuxerr.EINVAL
	}
	if opts.Flags&^linux.RWF_HIPRI != 0 {
		return 0, offset, linuxerr.EOPNOTSUPP
	}
	i := fd.inode
	h, err := i.writing()
	if err != nil {
		return 0, offset, err
	}
	i.appendMu.Lock()
	defer i.appendMu.Unlock()
	if fd.vfsfd.StatusFlags()&linux.O_APPEND != 0 {
		is, err := hostStat(h)
		if err != nil {
			return 0, offset, err
		}
		offset = int64(is.size)
	}
	if src.NumBytes() == 0 {
		return 0, offset, nil
	}
	limit, err := vfs.CheckLimit(ctx, offset, src.NumBytes())
	if err != nil {
		return 0, offset, err
	}
	src = src.TakeFirst64(limit)
	buf := make([]byte, min(src.NumBytes(), hostPiece))
	var done int64
	for src.NumBytes() > 0 {
		piece := buf[:min(int64(len(buf)), src.NumBytes())]
		copied, cerr := src.CopyIn(ctx, piece)
		if copied == 0 {
			err = cerr
			break
		}
		n, werr := i.write(h, piece[:copied], uint64(offset+done))
		done += int64(n)
		src = src.DropFirst(n)
		if werr != nil {
			err = werr
			break
		}
		if cerr != nil {
			err = cerr
			break
		}
	}
	if done > 0 {
		err = nil
	}
	return done, offset + done, err
}

// Seek implements vfs.FileDescriptionImpl.Seek.
func (fd *hostFileFD) Seek(ctx context.Context, offset int64, whence int32) (int64, error) {
	fd.offMu.Lock()
	defer fd.offMu.Unlock()
	switch whence {
	case linux.SEEK_SET:
	case linux.SEEK_CUR:
		offset += fd.off
	case linux.SEEK_END, linux.SEEK_DATA, linux.SEEK_HOLE:
		size := int64(fd.inode.ask().size)
		switch whence {
		case linux.SEEK_END:
			offset += size
		case linux.SEEK_DATA:
			if offset >= size {
				return 0, linuxerr.ENXIO
			}
		case linux.SEEK_HOLE:
			if offset >= size {
				return 0, linuxerr.ENXIO
			}
			offset = size
		}
	default:
		return 0, linuxerr.EINVAL
	}
	if offset < 0 {
		return 0, linuxerr.EINVAL
	}
	fd.off = offset
	return offset, nil
}

// Sync implements vfs.FileDescriptionImpl.Sync: what was changed in
// mapped memory goes to the host, and the host is asked to write the file
// to where it keeps files.
func (fd *hostFileFD) Sync(ctx context.Context, opts vfs.SyncOptions) error {
	i := fd.inode
	if err := i.writeBack(ctx); err != nil {
		return err
	}
	h, err := i.reading()
	if err != nil {
		return err
	}
	_, err = fileCall(fileSync, h, nil, 0)
	return err
}

// ConfigureMMap implements vfs.FileDescriptionImpl.ConfigureMMap.
func (fd *hostFileFD) ConfigureMMap(ctx context.Context, opts *memmap.MMapOpts) error {
	return vfs.GenericConfigureMMap(&fd.vfsfd, fd.inode, opts)
}

// read reads from the host into buf, from the file's byte off on, and
// says how many bytes. Where the file is mapped and may have been changed
// in memory, what is in memory is read: it is what the container's
// programs see there.
func (i *hostInode) read(h uintptr, buf []byte, off uint64) (int, error) {
	got, err := fileCall(fileRead, h, buf, uintptr(off))
	if err != nil {
		return 0, err
	}
	n := int(got)
	i.dataMu.RLock()
	defer i.dataMu.RUnlock()
	if n == 0 || i.dirty.IsEmpty() {
		return n, nil
	}
	mr := memmap.MappableRange{Start: off, End: off + uint64(n)}
	for dseg := i.dirty.LowerBoundSegment(mr.Start); dseg.Ok() && dseg.Start() < mr.End; dseg = dseg.NextSegment() {
		dr := dseg.Range().Intersect(mr)
		for cseg := i.cache.LowerBoundSegment(dr.Start); cseg.Ok() && cseg.Start() < dr.End; cseg = cseg.NextSegment() {
			cr := cseg.Range().Intersect(dr)
			from, err := i.fs.mf.MapInternal(cseg.FileRangeOf(cr), hostarch.Read)
			if err != nil {
				return 0, err
			}
			to := safemem.BlockSeqOf(safemem.BlockFromSafeSlice(buf[cr.Start-off : cr.End-off]))
			if _, err := safemem.CopySeq(to, from); err != nil {
				return 0, err
			}
		}
	}
	return n, nil
}

// write writes buf to the host, from the file's byte off on, and says
// how many bytes. Pages of the file that are mapped get the same bytes.
func (i *hostInode) write(h uintptr, buf []byte, off uint64) (int, error) {
	var done int
	var err error
	for done < len(buf) && err == nil {
		var n uintptr
		n, err = fileCall(fileWrite, h, buf[done:], uintptr(off)+uintptr(done))
		if n == 0 && err == nil {
			err = linuxerr.EIO
		}
		done += int(n)
	}
	if done == 0 {
		return 0, err
	}
	i.dataMu.Lock()
	defer i.dataMu.Unlock()
	mr := memmap.MappableRange{Start: off, End: off + uint64(done)}
	for cseg := i.cache.LowerBoundSegment(mr.Start); cseg.Ok() && cseg.Start() < mr.End; cseg = cseg.NextSegment() {
		cr := cseg.Range().Intersect(mr)
		to, merr := i.fs.mf.MapInternal(cseg.FileRangeOf(cr), hostarch.Write)
		if merr != nil {
			return done, merr
		}
		from := safemem.BlockSeqOf(safemem.BlockFromSafeSlice(buf[cr.Start-off : cr.End-off]))
		if _, merr := safemem.CopySeq(to, from); merr != nil {
			return done, merr
		}
	}
	return done, err
}

// fill reads from the host into pages of memory, for the cache.
func (i *hostInode) fill(ctx context.Context, dsts safemem.BlockSeq, offset uint64) (uint64, error) {
	h, err := i.reading()
	if err != nil {
		return 0, err
	}
	buf := make([]byte, min(dsts.NumBytes(), hostPiece))
	var done uint64
	for !dsts.IsEmpty() {
		piece := buf[:min(uint64(len(buf)), dsts.NumBytes())]
		n, err := fileCall(fileRead, h, piece, uintptr(offset+done))
		if err != nil {
			return done, err
		}
		if n == 0 {
			return done, io.EOF
		}
		copied, err := safemem.CopySeq(dsts, safemem.BlockSeqOf(safemem.BlockFromSafeSlice(piece[:n])))
		done += copied
		dsts = dsts.DropFirst64(copied)
		if err != nil {
			return done, err
		}
	}
	return done, nil
}

// store writes pages of memory to the host, from the cache.
func (i *hostInode) store(ctx context.Context, srcs safemem.BlockSeq, offset uint64) (uint64, error) {
	h, err := i.writing()
	if err != nil {
		return 0, err
	}
	buf := make([]byte, min(srcs.NumBytes(), hostPiece))
	var done uint64
	for !srcs.IsEmpty() {
		piece := buf[:min(uint64(len(buf)), srcs.NumBytes())]
		copied, err := safemem.CopySeq(safemem.BlockSeqOf(safemem.BlockFromSafeSlice(piece)), srcs)
		if err != nil {
			return done, err
		}
		for at := uint64(0); at < copied; {
			n, err := fileCall(fileWrite, h, piece[at:copied], uintptr(offset+done))
			if err != nil {
				return done, err
			}
			if n == 0 {
				return done, linuxerr.EIO
			}
			at += uint64(n)
			done += uint64(n)
		}
		srcs = srcs.DropFirst64(copied)
	}
	return done, nil
}

// sizeForPages asks the host how long the file is.
func (i *hostInode) sizeForPages() (uint64, error) {
	h, err := i.reading()
	if err != nil {
		return 0, err
	}
	is, err := hostStat(h)
	return is.size, err
}

// writeBack writes to the host what was changed in mapped memory and is
// not written yet.
func (i *hostInode) writeBack(ctx context.Context) error {
	i.dataMu.Lock()
	defer i.dataMu.Unlock()
	if i.dirty.IsEmpty() {
		return nil
	}
	size, err := i.sizeForPages()
	if err != nil {
		return err
	}
	return fsutil.SyncDirtyAll(ctx, &i.cache, &i.dirty, size, i.fs.mf, i.store)
}

// AddMapping implements memmap.Mappable.AddMapping.
func (i *hostInode) AddMapping(ctx context.Context, ms memmap.MappingSpace, ar hostarch.AddrRange, offset uint64, writable bool) error {
	i.mapsMu.Lock()
	i.mappings.AddMapping(ms, ar, offset, writable)
	i.mapsMu.Unlock()
	return nil
}

// RemoveMapping implements memmap.Mappable.RemoveMapping. Pages that
// nobody maps any more are written to the host if they were changed, and
// are not kept: whoever maps them next gets what the host has then.
func (i *hostInode) RemoveMapping(ctx context.Context, ms memmap.MappingSpace, ar hostarch.AddrRange, offset uint64, writable bool) {
	i.mapsMu.Lock()
	defer i.mapsMu.Unlock()
	unmapped := i.mappings.RemoveMapping(ms, ar, offset, writable)
	if len(unmapped) == 0 {
		return
	}
	i.dataMu.Lock()
	defer i.dataMu.Unlock()
	if i.cache.IsEmpty() {
		return
	}
	size, err := i.sizeForPages()
	for _, r := range unmapped {
		if err == nil {
			fsutil.SyncDirty(ctx, r, &i.cache, &i.dirty, size, i.fs.mf, i.store)
		}
		i.cache.Drop(r, i.fs.mf)
		i.dirty.KeepClean(r)
	}
	if i.cache.IsEmpty() {
		i.fs.mappedMu.Lock()
		delete(i.fs.mapped, i)
		i.fs.mappedMu.Unlock()
	}
}

// CopyMapping implements memmap.Mappable.CopyMapping.
func (i *hostInode) CopyMapping(ctx context.Context, ms memmap.MappingSpace, srcAR, dstAR hostarch.AddrRange, offset uint64, writable bool) error {
	return i.AddMapping(ctx, ms, dstAR, offset, writable)
}

// Translate implements memmap.Mappable.Translate: the pages are read from
// the host into memory, if they are not there.
func (i *hostInode) Translate(ctx context.Context, required, optional memmap.MappableRange, at hostarch.AccessType) ([]memmap.Translation, error) {
	i.dataMu.Lock()
	defer i.dataMu.Unlock()
	size, err := i.sizeForPages()
	if err != nil {
		return nil, &memmap.BusError{Err: err}
	}
	// Nothing behind the file's end.
	pgend, _ := hostarch.PageRoundUp(size)
	var beyond bool
	if required.End > pgend {
		if required.Start >= pgend {
			return nil, &memmap.BusError{Err: io.EOF}
		}
		beyond = true
		required.End = pgend
	}
	if optional.End > pgend {
		optional.End = pgend
	}
	// A little more than was asked for, if it may be.
	more := optional
	const ahead = 64 << 10
	if required.Length() >= ahead {
		more = required
	} else if more.Length() > ahead {
		more.Start = required.Start
		if more.Length() > ahead {
			more.End = more.Start + ahead
		}
	}
	mf := i.fs.mf
	_, cerr := i.cache.Fill(ctx, required, more, size, mf, pgalloc.AllocOpts{
		Kind:    usage.PageCache,
		MemCgID: pgalloc.MemoryCgroupIDFromContext(ctx),
	}, i.fill)
	i.fs.mappedMu.Lock()
	i.fs.mapped[i] = struct{}{}
	i.fs.mappedMu.Unlock()

	var ts []memmap.Translation
	var end uint64
	for seg := i.cache.FindSegment(required.Start); seg.Ok() && seg.Start() < required.End; seg, _ = seg.NextNonEmpty() {
		mr := seg.Range().Intersect(optional)
		perms := hostarch.ReadExecute
		if at.Write {
			// From here on, the pages can be changed through the mapping
			// at any time: those that were asked for, and no others, so
			// that no page counts as changed that nobody wrote.
			mr = seg.Range().Intersect(required)
			i.dirty.KeepDirty(mr)
			perms.Write = true
		}
		ts = append(ts, memmap.Translation{
			Source: mr,
			File:   mf,
			Offset: seg.FileRangeOf(mr).Start,
			Perms:  perms,
		})
		end = mr.End
	}
	if end < required.End && cerr != nil {
		return ts, &memmap.BusError{Err: cerr}
	}
	if beyond {
		return ts, &memmap.BusError{Err: io.EOF}
	}
	return ts, nil
}

// MayUseHugepages implements memmap.Mappable.MayUseHugepages.
func (i *hostInode) MayUseHugepages() bool { return false }

// InvalidateUnsavable implements memmap.Mappable.InvalidateUnsavable.
func (i *hostInode) InvalidateUnsavable(ctx context.Context) error {
	return nil
}

// mount makes the directory of the host with the handle handle be at place
// in the container, to read only if readOnly says so. The host holds that
// too: it writes nothing there, whatever this program asks for.
func (f *files) mount(handle int, place string, readOnly bool) error {
	is, err := hostStat(uintptr(handle))
	if err != nil {
		return err
	}
	if is.kind == hostFile {
		// A file lies over a file: one is made if there is none.
		if err := f.mkdirAll(path.Dir(place)); err != nil {
			return err
		}
		fd, err := f.vfs.OpenAt(f.ctx, f.creds, f.at(place), &vfs.OpenOptions{Flags: linux.O_CREAT | linux.O_RDONLY, Mode: 0644})
		if err != nil {
			return err
		}
		fd.DecRef(f.ctx)
	} else if err := f.mkdirAll(place); err != nil {
		return err
	}
	// A file over a file and a directory over a directory, as Linux has
	// it.
	there, err := f.vfs.StatAt(f.ctx, f.creds, f.at(place), &vfs.StatOptions{Mask: linux.STATX_TYPE})
	if err != nil {
		return err
	}
	if isDir := linux.FileMode(there.Mode).IsDir(); isDir && is.kind == hostFile {
		return linuxerr.EISDIR
	} else if !isDir && is.kind != hostFile {
		return linuxerr.ENOTDIR
	}
	_, err = f.vfs.MountAt(f.ctx, f.creds, strconv.Itoa(handle), f.at(place), hostFSName, &vfs.MountOptions{
		ReadOnly:             readOnly,
		GetFilesystemOptions: vfs.GetFilesystemOptions{InternalMount: true},
	})
	return err
}
