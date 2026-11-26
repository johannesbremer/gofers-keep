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
	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// stream is a file of the container that is one of the kernel's own
// standard streams: what the container writes to it, the kernel writes on,
// at once, and what the container reads from it, the kernel reads.
//
// A read waits in the kernel's own read until there is something. A signal
// for the process does not end that wait.
type stream struct {
	vfsfd vfs.FileDescription
	vfs.FileDescriptionDefaultImpl
	vfs.DentryMetadataFileDescriptionImpl
	vfs.NoLockFD

	// The kernel's descriptor: 0, 1 or 2.
	host int
}

var _ vfs.FileDescriptionImpl = (*stream)(nil)

// newStream makes a file for the kernel's descriptor host, to read or to
// write as flags say.
func newStream(ctx context.Context, vfsObj *vfs.VirtualFilesystem, host int, flags uint32) (*vfs.FileDescription, error) {
	vd := vfsObj.NewAnonVirtualDentry("[stream]")
	defer vd.DecRef(ctx)
	s := &stream{host: host}
	if err := s.vfsfd.Init(s, flags, auth.CredentialsFromContext(ctx), vd.Mount(), vd.Dentry(), &vfs.FileDescriptionOptions{
		UseDentryMetadata: true,
		DenyPRead:         true,
		DenyPWrite:        true,
		DenySpliceIn:      true,
	}); err != nil {
		return nil, err
	}
	return &s.vfsfd, nil
}

// How many bytes go through at a time.
const piece = 1 << 16

// Release implements vfs.FileDescriptionImpl.Release.
func (*stream) Release(context.Context) {}

// Read implements vfs.FileDescriptionImpl.Read.
func (s *stream) Read(ctx context.Context, dst usermem.IOSequence, opts vfs.ReadOptions) (int64, error) {
	buf := make([]byte, min(dst.NumBytes(), piece))
	if len(buf) == 0 {
		return 0, nil
	}
	n, err := unix.Read(s.host, buf)
	if err != nil {
		return 0, linuxerr.EIO
	}
	done, err := dst.CopyOut(ctx, buf[:n])
	return int64(done), err
}

// Write implements vfs.FileDescriptionImpl.Write.
func (s *stream) Write(ctx context.Context, src usermem.IOSequence, opts vfs.WriteOptions) (int64, error) {
	var total int64
	for src.NumBytes() > 0 {
		buf := make([]byte, min(src.NumBytes(), piece))
		n, err := src.CopyIn(ctx, buf)
		for at := 0; at < n; {
			w, werr := unix.Write(s.host, buf[at:n])
			if werr != nil {
				return total, linuxerr.EIO
			}
			at += w
			total += int64(w)
		}
		if err != nil || n == 0 {
			return total, err
		}
		src = src.DropFirst(n)
	}
	return total, nil
}
