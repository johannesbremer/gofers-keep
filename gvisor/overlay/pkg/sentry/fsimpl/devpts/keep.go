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

package devpts

import (
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/sentry/kernel"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
)

// This file is not gVisor's. It is for a program that holds the master end
// of a pseudo-terminal itself, in the kernel, and not as a process of the
// container: such a program has no memory of a process to pass to ioctl.

// Index returns the number of the pseudo-terminal whose master end fd is:
// its replica end is the file with that number as its name. The second
// result is false if fd is not a master end.
func Index(fd *vfs.FileDescription) (uint32, bool) {
	mfd, ok := fd.Impl().(*masterFileDescription)
	if !ok {
		return 0, false
	}
	return mfd.t.n, true
}

// SetWindowSize sets the size of the pseudo-terminal whose master end fd
// is, as ioctl(TIOCSWINSZ) does: if the size is another than before, the
// processes in the foreground are told.
//
// +checklocksexclude:l.sizeMu
func SetWindowSize(fd *vfs.FileDescription, rows, cols uint16) bool {
	mfd, ok := fd.Impl().(*masterFileDescription)
	if !ok {
		return false
	}
	l := mfd.t.ld
	l.sizeMu.Lock()
	defer l.sizeMu.Unlock()
	size := linux.Winsize{Row: rows, Col: cols}
	if l.size != size {
		l.size = size
		l.terminal.replicaKTTY.SignalForegroundProcessGroup(kernel.SignalInfoPriv(linux.SIGWINCH))
	}
	return true
}

// signalsNow is called with what has come for the queue q of l, before it
// waits there. If q takes what is typed, and the terminal turns keys into
// signals (ISIG), each such key in b sends its signal to the processes in
// the foreground now, and what was typed before it and is not read yet is
// dropped (unless NOFLSH): what Linux does when a key comes
// (n_tty_receive_signal_char). The result is b from behind the last such
// key, or all of b.
//
// gVisor looks at a key when it moves from the queue's waiting bytes to the
// ones that can be read, and moves none while a line waits to be read. So
// the interrupt key did nothing while a program that does not read, the one
// to be interrupted, had a line typed to it; nor when the key came in one
// piece with a line before it.
//
// +checklocksread:l.termiosMu
// +checklocks:q.mu
func (q *queue) signalsNow(l *lineDiscipline, b []byte) []byte {
	if q != &l.inQueue || !l.termios.LEnabled(linux.ISIG) {
		return b
	}
	keys := [...]struct {
		key    byte
		signal linux.Signal
	}{
		{l.termios.ControlCharacters[linux.VINTR], linux.SIGINT},
		{l.termios.ControlCharacters[linux.VQUIT], linux.SIGQUIT},
		{l.termios.ControlCharacters[linux.VSUSP], linux.SIGTSTP},
	}
	var kept []byte
	from := 0
	for i, c := range b {
		// 0 is a key that is turned off.
		if c == 0 {
			continue
		}
		for _, k := range keys {
			if c != k.key {
				continue
			}
			l.terminal.replicaKTTY.SignalForegroundProcessGroup(kernel.SignalInfoPriv(k.signal))
			if l.termios.LEnabled(linux.NOFLSH) {
				kept = append(kept, b[from:i]...)
			} else {
				kept = nil
				q.readBuf = nil
				q.readable = false
				q.waitBuf = nil
				q.waitBufLen = 0
			}
			from = i + 1
			break
		}
	}
	if from == 0 {
		return b
	}
	return append(kept, b[from:]...)
}
