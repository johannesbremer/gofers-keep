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
	"fmt"
	"os"
	"os/signal"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/errors/linuxerr"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/devpts"
	"gvisor.dev/gvisor/pkg/sentry/kernel"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
	"gvisor.dev/gvisor/pkg/waiter"
)

// terminal is the container's terminal: a pseudo-terminal of the
// container's kernel. Its replica end is the standard input, output and
// error of the container's first process, and that process's controlling
// terminal. This program holds its master end: what the kernel reads on its
// own standard input it writes there, and what it reads there it writes to
// its own standard output.
//
// So what a terminal does (lines that can be edited, echo, the keys that
// interrupt and stop, the size of the window) is done by the container's
// kernel. The kernel's own standard streams only carry bytes.
type terminal struct {
	ctx    context.Context
	master *vfs.FileDescription
	// Closed when the container's first process is over.
	over chan struct{}
	// Closed when everything the container wrote has been written on.
	written chan struct{}
}

// hostTerminal says whether the kernel's own standard streams are a
// terminal, and its size if so.
func hostTerminal() (rows, cols uint16, ok bool) {
	size, err := unix.IoctlGetWinsize(0, unix.TIOCGWINSZ)
	if err != nil {
		return 0, 0, false
	}
	return size.Row, size.Col, true
}

// newTerminal makes a terminal of rows by cols for the process tg, which
// has not started yet and leads its session, and makes its replica end the
// process's descriptors 0, 1 and 2 in fdTable.
func newTerminal(fs *files, tg *kernel.ThreadGroup, fdTable *kernel.FDTable, rows, cols uint16) (*terminal, error) {
	// As the process would open them itself: a replica end becomes the
	// controlling terminal of the session leader that opens it.
	// The terminal is then the process's user's.
	ctx := tg.Leader().AsyncContext()
	creds := auth.CredentialsFromContext(ctx)
	master, err := fs.vfs.OpenAt(ctx, creds, fs.at("/dev/pts/ptmx"), &vfs.OpenOptions{
		Flags: linux.O_RDWR | linux.O_NONBLOCK,
	})
	if err != nil {
		return nil, err
	}
	n, ok := devpts.Index(master)
	if !ok {
		return nil, fmt.Errorf("/dev/pts/ptmx is not a pseudo-terminal")
	}
	devpts.SetWindowSize(master, rows, cols)
	replica, err := fs.vfs.OpenAt(ctx, creds, fs.at(fmt.Sprintf("/dev/pts/%d", n)), &vfs.OpenOptions{
		Flags: linux.O_RDWR,
	})
	if err != nil {
		return nil, err
	}
	defer replica.DecRef(ctx)
	for fd := int32(0); fd < 3; fd++ {
		if _, err := fdTable.NewFDAt(ctx, fd, replica, kernel.FDFlags{}); err != nil {
			return nil, err
		}
	}
	return &terminal{ctx: ctx, master: master, over: make(chan struct{}), written: make(chan struct{})}, nil
}

// carry starts carrying bytes between the kernel's own standard streams
// and the terminal.
func (t *terminal) carry() {
	go t.typed()
	go t.shown()
}

// typed carries what the kernel reads on its standard input to the
// terminal, until there is no more.
func (t *terminal) typed() {
	entry, ready := waiter.NewChannelEntry(waiter.WritableEvents | waiter.EventHUp | waiter.EventErr)
	if err := t.master.EventRegister(&entry); err != nil {
		return
	}
	defer t.master.EventUnregister(&entry)
	buf := make([]byte, 4096)
	for {
		n, err := unix.Read(0, buf)
		if err == unix.EINTR {
			continue
		}
		if err != nil || n == 0 {
			return
		}
		for at := 0; at < n; {
			w, err := t.master.Write(t.ctx, usermem.BytesIOSequence(buf[at:n]), vfs.WriteOptions{})
			at += int(w)
			if err == linuxerr.ErrWouldBlock {
				// The terminal takes no more until the container has
				// read some.
				select {
				case <-ready:
				case <-t.over:
					return
				}
			} else if err != nil {
				return
			}
		}
	}
}

// shown carries what the container wrote to the terminal to the kernel's
// standard output, until the container's first process is over and nothing
// is left.
func (t *terminal) shown() {
	defer close(t.written)
	entry, ready := waiter.NewChannelEntry(waiter.ReadableEvents | waiter.EventHUp | waiter.EventErr)
	if err := t.master.EventRegister(&entry); err != nil {
		return
	}
	defer t.master.EventUnregister(&entry)
	buf := make([]byte, piece)
	over := false
	for {
		n, err := t.master.Read(t.ctx, usermem.BytesIOSequence(buf), vfs.ReadOptions{})
		for at := 0; at < int(n); {
			w, werr := unix.Write(1, buf[at:n])
			if werr == unix.EINTR {
				continue
			}
			if werr != nil {
				return
			}
			at += w
		}
		if n > 0 {
			continue
		}
		if err != linuxerr.ErrWouldBlock || over {
			return
		}
		select {
		case <-ready:
		case <-t.over:
			// Once more, for what was written last.
			over = true
		}
	}
}

// finish waits until everything the container wrote has been written on.
// To be called when the container's first process is over.
func (t *terminal) finish() {
	close(t.over)
	<-t.written
}

// passOn passes the signals that are sent to the kernel on to the
// container, for as long as the kernel runs. A signal that asks to end is
// sent to the container's first process tg, as if a process had sent it. A
// change of the window's size is asked for and set on the terminal t, if
// there is one, which tells the processes in its foreground.
func passOn(tg *kernel.ThreadGroup, t *terminal) {
	came := make(chan os.Signal, 16)
	signal.Notify(came, unix.SIGHUP, unix.SIGINT, unix.SIGQUIT, unix.SIGTERM, unix.SIGWINCH)
	go func() {
		for s := range came {
			number, ok := s.(unix.Signal)
			if !ok {
				continue
			}
			if number != unix.SIGWINCH {
				tg.SendSignal(kernel.SignalInfoPriv(linux.Signal(number)))
			} else if t != nil {
				if rows, cols, ok := hostTerminal(); ok {
					devpts.SetWindowSize(t.master, rows, cols)
				}
			}
		}
	}()
}
