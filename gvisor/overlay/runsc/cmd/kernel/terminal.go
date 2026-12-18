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

// terminal is a terminal of the container: a pseudo-terminal of the
// container's kernel. Its replica end is the standard input, output and
// error of a process that leads a session, and that process's controlling
// terminal. This program holds its master end. For the container's first
// process, what the kernel reads on its own standard input it writes
// there, and what it reads there it writes to its own standard output;
// for a second command, the same with what `keep exec` sends and takes.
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
	// show takes what the container wrote to the terminal.
	show func([]byte) error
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
	return &terminal{ctx: ctx, master: master, over: make(chan struct{}), written: make(chan struct{}), show: hostShow}, nil
}

// hostShow writes b to the kernel's own standard output.
func hostShow(b []byte) error {
	for at := 0; at < len(b); {
		w, err := unix.Write(1, b[at:])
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

// writeTo writes b to the description fd of the container's kernel, and
// waits while that takes no more. It gives up when over is closed. It says
// whether all of b was written.
func writeTo(ctx context.Context, fd *vfs.FileDescription, b []byte, over <-chan struct{}) bool {
	entry, ready := waiter.NewChannelEntry(waiter.WritableEvents | waiter.EventHUp | waiter.EventErr)
	if err := fd.EventRegister(&entry); err != nil {
		return false
	}
	defer fd.EventUnregister(&entry)
	for at := 0; at < len(b); {
		w, err := fd.Write(ctx, usermem.BytesIOSequence(b[at:]), vfs.WriteOptions{})
		at += int(w)
		if err == linuxerr.ErrWouldBlock {
			select {
			case <-ready:
			case <-over:
				return false
			}
		} else if err != nil {
			return false
		}
	}
	return true
}

// readFrom hands what can be read from the description fd of the
// container's kernel to take, until there is no more to come, or take
// fails, or over is closed and nothing is left.
func readFrom(ctx context.Context, fd *vfs.FileDescription, take func([]byte) error, over <-chan struct{}) {
	entry, ready := waiter.NewChannelEntry(waiter.ReadableEvents | waiter.EventHUp | waiter.EventErr)
	if err := fd.EventRegister(&entry); err != nil {
		return
	}
	defer fd.EventUnregister(&entry)
	buf := make([]byte, piece)
	last := false
	for {
		n, err := fd.Read(ctx, usermem.BytesIOSequence(buf), vfs.ReadOptions{})
		if n > 0 {
			if take(buf[:n]) != nil {
				return
			}
			continue
		}
		if err != linuxerr.ErrWouldBlock || last {
			return
		}
		select {
		case <-ready:
		case <-over:
			// Once more, for what was written last.
			last = true
		}
	}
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
	buf := make([]byte, 4096)
	for {
		n, err := unix.Read(0, buf)
		if err == unix.EINTR {
			continue
		}
		if err != nil || n == 0 {
			return
		}
		// The terminal takes no more until the container has read some.
		if !writeTo(t.ctx, t.master, buf[:n], t.over) {
			return
		}
	}
}

// shown carries what the container wrote to the terminal on, until the
// process at the terminal is over and nothing is left.
func (t *terminal) shown() {
	defer close(t.written)
	readFrom(t.ctx, t.master, t.show, t.over)
}

// finish waits until everything the container wrote has been written on.
// To be called when the container's first process is over.
func (t *terminal) finish() {
	close(t.over)
	<-t.written
}

// deaf says whether this kernel was asked to do nothing with what it is
// told to send the container's first process (KERNEL_DEAF=1): it stands
// for a kernel that does not do as it is asked, for the tests of what
// keep does then.
func deaf() bool {
	return os.Getenv("KERNEL_DEAF") != ""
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
				if !deaf() {
					tg.SendSignal(kernel.SignalInfoPriv(linux.Signal(number)))
				}
			} else if t != nil {
				if rows, cols, ok := hostTerminal(); ok {
					devpts.SetWindowSize(t.master, rows, cols)
				}
			}
		}
	}()
}
