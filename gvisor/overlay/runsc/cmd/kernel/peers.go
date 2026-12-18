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

package main

import (
	"encoding/binary"
	"strconv"
	"strings"
	"time"

	"gvisor.dev/gvisor/pkg/sync"
)

// A network of containers.
//
// Containers that were put into one network reach each other by their
// names. The host keeps a directory for the network, with one small file
// for each container in it: the file's name is a number, and it says the
// container's names. The container is given that directory to read. The
// address of a container of the network is three bytes that no machine
// has and that number.
//
// What is done here is the names: a question for the address of a name
// that is in the directory is answered here, whichever server it was sent
// to, and never leaves the container. A connection to such an address is
// asked of the host like any other. The host connects it to the other
// container, whose kernel takes it or does not (exec.go).

// peerAddress are the first three bytes of the address of a container of
// the network (keep/src/networks.rs).
var peerAddress = [3]byte{198, 18, 0}

// peers is the network of containers that the container is in.
type peers struct {
	// handle is the handle of the network's directory, which the host
	// opened.
	handle uintptr
	// network is the network's name.
	network string

	mu sync.Mutex
	// names are the numbers of the names, as the directory said when it
	// was last read, and read says when that was.
	names map[string]byte
	read  time.Time
}

// number gives the number of the container with the name name, in small
// letters, if the network has one.
func (p *peers) number(name string) (byte, bool) {
	p.mu.Lock()
	defer p.mu.Unlock()
	// Containers come and go: what the directory said a second ago may
	// not be so any more.
	if p.names == nil || time.Since(p.read) > time.Second {
		p.names = p.list()
		p.read = time.Now()
	}
	number, ok := p.names[name]
	return number, ok
}

// list reads the network's directory: the numbers of all the names.
func (p *peers) list() map[string]byte {
	names := map[string]byte{}
	buf := make([]byte, 1<<16)
	var files []string
	for seen := uintptr(0); ; {
		n, err := fileCall(fileList, p.handle, buf, seen)
		if err != nil || n == 0 {
			break
		}
		for at := uintptr(0); at < n; seen++ {
			size := uintptr(binary.LittleEndian.Uint16(buf[at:]))
			files = append(files, string(buf[at+11:at+11+size]))
			at += 11 + size
		}
	}
	text := make([]byte, 4096)
	for _, file := range files {
		number, err := strconv.ParseUint(file, 10, 8)
		if err != nil || number < 2 || number > 254 {
			continue
		}
		h, err := fileCall(fileOpen, p.handle, []byte(file), 0)
		if err != nil {
			continue
		}
		n, err := fileCall(fileRead, h, text, 0)
		fileCall(fileClose, h, nil, 0)
		if err != nil {
			continue
		}
		for _, name := range strings.Fields(string(text[:n])) {
			// The first container that has a name keeps it.
			if _, taken := names[strings.ToLower(name)]; !taken {
				names[strings.ToLower(name)] = byte(number)
			}
		}
	}
	return names
}

// answer gives the answer to question, a question of the domain name
// system, if it asks for the address of a container of the network. A
// question for anything else has no answer here: nil.
func (p *peers) answer(question []byte) []byte {
	// The header: a number for the exchange, flags, and how many
	// questions, answers and other records follow. One question, and a
	// question it is.
	if len(question) < 12 || question[2]&0xf8 != 0 || binary.BigEndian.Uint16(question[4:]) != 1 {
		return nil
	}
	// The name: its parts, each with its length before it, and a zero.
	var parts []string
	at := 12
	for {
		if at >= len(question) {
			return nil
		}
		size := int(question[at])
		at++
		if size == 0 {
			break
		}
		if size > 63 || at+size > len(question) {
			return nil
		}
		parts = append(parts, strings.ToLower(string(question[at:at+size])))
		at += size
	}
	if at+4 > len(question) {
		return nil
	}
	kind, class := binary.BigEndian.Uint16(question[at:]), binary.BigEndian.Uint16(question[at+2:])
	end := at + 4
	number, ok := p.number(strings.Join(parts, "."))
	if !ok || class != 1 {
		return nil
	}
	// The same header as an answer that may be relied on, the question
	// again, and the address if an address of four bytes was asked for.
	// Of another kind there is nothing to say about the name, which is
	// an answer too.
	answer := append([]byte{}, question[:end]...)
	answer[2] = 0x80 | question[2]&0x01
	answer[3] = 0x80
	binary.BigEndian.PutUint16(answer[6:], 0)
	binary.BigEndian.PutUint16(answer[8:], 0)
	binary.BigEndian.PutUint16(answer[10:], 0)
	if kind == 1 {
		binary.BigEndian.PutUint16(answer[6:], 1)
		// The name as in the question, an address of the Internet, good
		// for a second, four bytes.
		answer = append(answer, 0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 1, 0, 4)
		answer = append(answer, peerAddress[0], peerAddress[1], peerAddress[2], number)
	}
	return answer
}
