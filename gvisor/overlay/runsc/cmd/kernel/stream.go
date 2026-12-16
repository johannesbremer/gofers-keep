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
	"sync"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/pipefs"
	"gvisor.dev/gvisor/pkg/sentry/kernel"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
)

// How many bytes go through at a time.
const piece = 1 << 16

// streams are the standard streams of the container's first process when
// it has no terminal: three pipes of the container's kernel, as Docker
// gives a container. The process has one end of each, and this program
// carries bytes between the other ends and its own standard streams.
//
// They are pipes and not this program's streams themselves because
// programs treat them as pipes: they ask what kind of file their output
// is, and they open /dev/stdout and /dev/stderr, which are these files
// under other names, to write their logs.
type streams struct {
	ctx context.Context
	// This program's ends: what it writes to input, the process reads;
	// what the process writes, it reads from output and errors.
	input, output, errors *vfs.FileDescription
	// Closed when the process is over.
	over chan struct{}
	// What the process wrote is still on its way out.
	written sync.WaitGroup
}

// theirOwn makes a pipe the process's user's, as Docker does. A pipe is
// its maker's, and that is the kernel here: a program that is not root
// could write to its standard output and error, but not open
// /dev/stdout or /dev/stderr, which are these pipes under other names.
func theirOwn(ctx context.Context, end *vfs.FileDescription, creds *auth.Credentials) error {
	return end.SetStat(ctx, vfs.SetStatOptions{Stat: linux.Statx{
		Mask: linux.STATX_UID | linux.STATX_GID,
		UID:  uint32(creds.EffectiveKUID),
		GID:  uint32(creds.EffectiveKGID),
	}})
}

// newStreams makes the pipes, the process's user's own, and gives the
// process its ends as the descriptors 0, 1 and 2 of fdTable.
func newStreams(ctx context.Context, k *kernel.Kernel, fdTable *kernel.FDTable, creds *auth.Credentials) (*streams, error) {
	s := &streams{ctx: ctx, over: make(chan struct{})}
	var theirs [3]*vfs.FileDescription
	var err error
	if theirs[0], s.input, err = pipefs.NewConnectedPipeFDs(ctx, k.PipeMount(), 0); err != nil {
		return nil, err
	}
	if s.output, theirs[1], err = pipefs.NewConnectedPipeFDs(ctx, k.PipeMount(), 0); err != nil {
		return nil, err
	}
	if s.errors, theirs[2], err = pipefs.NewConnectedPipeFDs(ctx, k.PipeMount(), 0); err != nil {
		return nil, err
	}
	for fd, end := range theirs {
		err := theirOwn(ctx, end, creds)
		if err == nil {
			_, err = fdTable.NewFDAt(ctx, int32(fd), end, kernel.FDFlags{})
		}
		end.DecRef(ctx)
		if err != nil {
			return nil, err
		}
	}
	return s, nil
}

// toHost writes b to this program's descriptor fd.
func toHost(fd int, b []byte) error {
	for at := 0; at < len(b); {
		w, err := unix.Write(fd, b[at:])
		if err == unix.EINTR {
			continue
		}
		if err != nil {
			return err
		}
		at += w
	}
	return nil
}

// carry starts carrying bytes: what the process writes goes out as it
// comes, and what comes in on this program's standard input goes to the
// process, until that input is at its end. Then the process reads the
// end too.
func (s *streams) carry() {
	for _, from := range []struct {
		end  *vfs.FileDescription
		host int
	}{{s.output, 1}, {s.errors, 2}} {
		s.written.Add(1)
		go func() {
			defer s.written.Done()
			readFrom(s.ctx, from.end, func(b []byte) error {
				return toHost(from.host, b)
			}, s.over)
		}()
	}
	go func() {
		defer s.input.DecRef(s.ctx)
		buf := make([]byte, piece)
		for {
			n, err := unix.Read(0, buf)
			if err == unix.EINTR {
				continue
			}
			if n <= 0 || err != nil {
				return
			}
			if !writeTo(s.ctx, s.input, buf[:n], s.over) {
				return
			}
		}
	}()
}

// finish is for when the process is over: what it wrote last still goes
// out.
func (s *streams) finish() {
	close(s.over)
	s.written.Wait()
}
