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
	"cmp"
	"encoding/binary"
	"fmt"
	"io"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/devpts"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/pipefs"
	fsuser "gvisor.dev/gvisor/pkg/sentry/fsimpl/user"
	"gvisor.dev/gvisor/pkg/sentry/kernel"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
)

// A second command in the running container (`keep exec`).
//
// The host has a socket that only the user who started the container gets
// to, and gives this program the connections that come in there, with the
// call it has for sockets. Each connection is one command. `keep exec`
// says what to run; this program starts it as a process of the container,
// beside the others, and carries its standard input, output and error over
// the connection, or the two ends of a terminal of its own if `keep exec`
// was started at one. When the process is over, `keep exec` gets its
// status.
//
// The messages, both ways: one byte that says what it is, four bytes of
// length, and that many bytes (keep/src/exec.rs).

const (
	// From keep exec.
	msgStart  = 'S' // what to run: words, each followed by a zero byte
	msgInput  = 'I' // bytes of standard input; the next after msgTaken
	msgEnd    = 'E' // standard input is over
	msgSignal = 'K' // a signal for the command: its number
	// From the keep of another container of this container's network.
	msgToPort = 'C' // a connection to a port: the port, and the network's name
	msgWindow = 'W' // the terminal's size: rows and columns, two bytes each

	// To keep exec.
	msgOutput = 'O' // bytes of standard output
	msgErrors = 'R' // bytes of standard error
	msgTaken  = 'A' // the input sent last was taken
	msgStatus = 'X' // the command is over: its status, four bytes
	msgFailed = 'F' // the command did not start: a status, and why

	// The most bytes a message has.
	msgMost = 1 << 20
)

// receive reads one message from conn.
func receive(conn *socket) (byte, []byte, error) {
	var head [5]byte
	if _, err := io.ReadFull(conn, head[:]); err != nil {
		return 0, nil, err
	}
	length := binary.LittleEndian.Uint32(head[1:])
	if length > msgMost {
		return 0, nil, fmt.Errorf("a message of %d bytes", length)
	}
	body := make([]byte, length)
	if _, err := io.ReadFull(conn, body); err != nil {
		return 0, nil, err
	}
	return head[0], body, nil
}

// sender sends messages to keep exec, one at a time. When keep exec is
// gone, they are dropped.
type sender struct {
	mu   sync.Mutex
	conn *socket
	gone atomic.Bool
}

func (s *sender) message(kind byte, body []byte) {
	if s.gone.Load() {
		return
	}
	m := make([]byte, 5, 5+len(body))
	m[0] = kind
	binary.LittleEndian.PutUint32(m[1:], uint32(len(body)))
	m = append(m, body...)
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, err := s.conn.Write(m); err != nil {
		s.gone.Store(true)
	}
}

// commands takes the connections that come in on the socket of the host
// with the handle handle, each a command for the container.
func (c *container) commands(poll *poller, handle uint32) {
	for {
		got, err := netCall(netAccept, uintptr(handle), nil, 0)
		if err == unix.EAGAIN {
			poll.wait(handle, netReadable)
			continue
		}
		// One connection that could not be taken is not the end of the
		// socket. A handle that is none is.
		if err == unix.EBADF {
			return
		}
		if err != nil {
			continue
		}
		go c.command(&socket{poll: poll, handle: uint32(got)})
	}
}

// command runs the command that comes in on conn, until it is over.
func (c *container) command(conn *socket) {
	// keep exec has the last word. A connection that is closed while
	// something it sent is unread is broken off on Windows, and what was
	// on its way to keep exec is lost with it: the command's status. So
	// this end says that it sends no more, and closes when keep exec has
	// closed its own, or has not for ten seconds.
	var received chan struct{}
	// handed says that the connection is no command's: whoever carries
	// its bytes ends it.
	handed := false
	defer func() {
		if handed {
			return
		}
		conn.CloseWrite()
		if received == nil {
			received = make(chan struct{})
			go func() {
				defer close(received)
				io.Copy(io.Discard, conn)
			}()
		}
		select {
		case <-received:
		case <-time.After(10 * time.Second):
		}
		conn.Close()
	}()
	// Whoever only looks whether the container is there says nothing.
	kind, body, err := receive(conn)
	if err != nil {
		return
	}
	// A connection from a container of this container's network, to one
	// of this container's ports. From any other network it is not taken.
	if kind == msgToPort {
		if len(body) < 2 || c.outside == nil || c.desc.peers == nil || string(body[2:]) != c.desc.peers.network {
			return
		}
		handed = true
		c.outside.toPort(conn, binary.LittleEndian.Uint16(body))
		return
	}
	to := &sender{conn: conn}
	// A signal for the container's first process, and nothing to run
	// (keep kill, keep stop): its number, or 0 for the signal by which
	// the image asks to be stopped.
	if kind == msgSignal && len(body) == 1 && body[0] <= 64 {
		number := linux.Signal(body[0])
		if number == 0 {
			number = cmp.Or(c.desc.stopSignal, c.config.stopSignal())
		}
		if !deaf() {
			c.first.SendSignal(kernel.SignalInfoPriv(number))
		}
		to.message(msgStatus, binary.LittleEndian.AppendUint32(nil, 0))
		return
	}
	if kind != msgStart {
		return
	}
	failed := func(status byte, err error) {
		to.message(msgFailed, append([]byte{status}, err.Error()...))
	}
	ask, err := describe(strings.Split(strings.TrimSuffix(string(body), "\x00"), "\x00"))
	if err != nil {
		failed(125, err)
		return
	}
	if len(ask.command) == 0 {
		failed(125, fmt.Errorf("no command"))
		return
	}
	args, err := c.process(ask, ask.command, ask.terminal != nil)
	if err != nil {
		failed(125, err)
		return
	}
	ctx := c.k.SupervisorContext()
	fdTable := c.k.NewFDTable()
	defer fdTable.DecRef(ctx)
	args.FDTable = fdTable

	// Without a terminal: three pipes of the container's kernel. The
	// process has one end of each, this program the other.
	var input, output, errors *vfs.FileDescription
	closeInput := sync.OnceFunc(func() {
		if input != nil {
			input.DecRef(ctx)
		}
	})
	defer closeInput()
	if ask.terminal == nil {
		var theirs [3]*vfs.FileDescription
		var made [3]error
		theirs[0], input, made[0] = pipefs.NewConnectedPipeFDs(ctx, c.k.PipeMount(), 0)
		output, theirs[1], made[1] = pipefs.NewConnectedPipeFDs(ctx, c.k.PipeMount(), 0)
		errors, theirs[2], made[2] = pipefs.NewConnectedPipeFDs(ctx, c.k.PipeMount(), 0)
		for fd, end := range theirs {
			if made[fd] == nil {
				made[fd] = theirOwn(ctx, end, args.Credentials)
			}
			if made[fd] == nil {
				_, made[fd] = fdTable.NewFDAt(ctx, int32(fd), end, kernel.FDFlags{})
				end.DecRef(ctx)
			}
		}
		for _, end := range []*vfs.FileDescription{output, errors} {
			if end != nil {
				defer end.DecRef(ctx)
			}
		}
		for _, err := range made {
			if err != nil {
				c.mntns.DecRef(ctx)
				failed(125, err)
				return
			}
		}
	}

	args.Filename, err = fsuser.ResolveExecutablePath(args.NewContext(c.k), &args)
	if err != nil {
		c.mntns.DecRef(ctx)
		failed(127, fmt.Errorf("%s: no such program in the container", ask.command[0]))
		return
	}
	tg, _, err := c.k.CreateProcess(args)
	if err != nil {
		failed(126, fmt.Errorf("%s: %v", ask.command[0], err))
		return
	}

	// What the process writes goes to keep exec, until the process is
	// over and nothing is left.
	over := make(chan struct{})
	var written sync.WaitGroup
	var term *terminal
	if ask.terminal != nil {
		term, err = newTerminal(c.fs, tg, fdTable, ask.terminal[0], ask.terminal[1])
		if err != nil {
			// The process never runs: nobody starts it.
			failed(125, fmt.Errorf("the terminal: %v", err))
			return
		}
		term.show = func(b []byte) error {
			to.message(msgOutput, b)
			return nil
		}
		go term.shown()
	} else {
		for _, from := range []struct {
			end  *vfs.FileDescription
			kind byte
		}{{output, msgOutput}, {errors, msgErrors}} {
			written.Add(1)
			go func() {
				defer written.Done()
				readFrom(ctx, from.end, func(b []byte) error {
					to.message(from.kind, b)
					return nil
				}, over)
			}()
		}
	}
	c.k.StartProcess(tg)

	// What keep exec sends: input, one piece at a time, which is written
	// while the process takes it; signals; and the terminal's size.
	inputs := make(chan []byte, 1)
	go func() {
		for b := range inputs {
			switch {
			case term != nil:
				writeTo(term.ctx, term.master, b, term.over)
			case b == nil:
				closeInput()
				continue
			default:
				writeTo(ctx, input, b, over)
			}
			to.message(msgTaken, nil)
		}
		// keep exec is gone, and the input with it.
		if term == nil {
			closeInput()
		}
	}()
	received = make(chan struct{})
	go func() {
		defer close(received)
		defer close(inputs)
		for {
			kind, body, err := receive(conn)
			if err != nil {
				// keep exec is gone. A terminal that goes away hangs
				// up; a process without one goes on, and what it writes
				// is dropped.
				to.gone.Store(true)
				if term != nil {
					tg.SendSignal(kernel.SignalInfoPriv(linux.SIGHUP))
				}
				return
			}
			switch {
			case kind == msgInput && len(body) > 0:
				inputs <- body
			case kind == msgEnd && term == nil:
				inputs <- nil
			case kind == msgSignal && len(body) == 1 && body[0] >= 1 && body[0] <= 64:
				tg.SendSignal(kernel.SignalInfoPriv(linux.Signal(body[0])))
			case kind == msgWindow && len(body) == 4 && term != nil:
				devpts.SetWindowSize(term.master, binary.LittleEndian.Uint16(body), binary.LittleEndian.Uint16(body[2:]))
			}
		}
	}()

	tg.WaitExited()
	if term != nil {
		term.finish()
	} else {
		close(over)
		written.Wait()
	}
	// As a shell says it: 128 and the signal's number for a signal.
	status := tg.ExitStatus()
	code := uint32(status.ExitStatus())
	if status.Signaled() {
		code = 128 + uint32(status.TerminationSignal())
	}
	to.message(msgStatus, binary.LittleEndian.AppendUint32(nil, code))
}
