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
	"slices"
	"strconv"
	"strings"

	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// description is what a container is to be beyond its image, as whoever
// starts it says. What it leaves open, the image says.
type description struct {
	// env is the environment, NAME=VALUE each, over the image's.
	env []string
	// workdir is the directory the command starts in.
	workdir string
	// user is who the command runs as: USER or USER:GROUP, names of the
	// image or numbers.
	user string
	// hostname is the container's name for itself.
	hostname string
	// hosts are more lines for the container's list of names: an address
	// and a name.
	hosts []string
	// stopSignal is the signal that asks the command to end, if one was
	// named in place of the image's.
	stopSignal linux.Signal
	// entrypoint is the program that gets the command as its arguments,
	// in place of the image's. Empty for none at all.
	entrypoint *string
	// volumes are the places in the container of the directories of the
	// host that it was given, in the order of their handles, which are
	// the numbers from 0 on.
	volumes []volume
	// memory file systems are at these places.
	tmpfs []string
	// readOnly says that the container's own files are not to be
	// written: what the image has, and what was made of it here.
	readOnly bool
	// network says whether the container has a way out of itself.
	network bool
	// published are the container's ports that connections from outside
	// go to, in the order of the host's ports that were opened for it.
	published []uint16
	// dns are the servers that the container asks for names.
	dns []string
	// memory is how many bytes of the host's memory the container may
	// have, its kernel included. 0: nobody said.
	memory uint64
	// peers is the network of containers that the container is in, if
	// it is in one.
	peers *peers
	// control is the handle of the socket of the host on which commands
	// for the running container come in, if there is one.
	control *uint32
	// terminal is the size of the terminal a second command is to have,
	// rows and columns, if it is to have one.
	terminal *[2]uint16
	// command is the command, or the arguments of the entry point.
	command []string
}

// volume is a directory of the host in the container.
type volume struct {
	// place is where it is.
	place string
	// readOnly says that it is only to be read.
	readOnly bool
}

// describe reads a description from the arguments of this program.
func describe(args []string) (*description, error) {
	d := &description{hostname: "container"}
	for len(args) > 0 {
		option := args[0]
		if option == "--" {
			args = args[1:]
			break
		}
		if !strings.HasPrefix(option, "--") {
			break
		}
		if option == "--network" {
			d.network = true
			args = args[1:]
			continue
		}
		if option == "--read-only" {
			d.readOnly = true
			args = args[1:]
			continue
		}
		if len(args) < 2 {
			return nil, fmt.Errorf("%s: nothing follows", option)
		}
		value := args[1]
		args = args[2:]
		switch option {
		case "--env":
			if name, _, ok := strings.Cut(value, "="); !ok || name == "" {
				return nil, fmt.Errorf("--env %s: not NAME=VALUE", value)
			}
			d.env = append(d.env, value)
		case "--workdir":
			d.workdir = value
		case "--user":
			d.user = value
		case "--hostname":
			d.hostname = value
		case "--entrypoint":
			d.entrypoint = &value
		case "--volume", "--volume-ro":
			d.volumes = append(d.volumes, volume{place: value, readOnly: option == "--volume-ro"})
		case "--tmpfs":
			d.tmpfs = append(d.tmpfs, value)
		case "--publish":
			port, err := strconv.ParseUint(value, 10, 16)
			if err != nil || port == 0 {
				return nil, fmt.Errorf("--publish %s: not a port", value)
			}
			d.published = append(d.published, uint16(port))
		case "--dns":
			d.dns = append(d.dns, value)
		case "--add-host":
			d.hosts = append(d.hosts, value)
		case "--stop-signal":
			number, err := strconv.ParseUint(value, 10, 8)
			if err != nil || number < 1 || number > 64 {
				return nil, fmt.Errorf("--stop-signal %s: not a signal's number", value)
			}
			d.stopSignal = linux.Signal(number)
		case "--peers":
			// The handle of the network's directory, and the network's name.
			number, network, _ := strings.Cut(value, ":")
			handle, err := strconv.ParseUint(number, 10, 16)
			if err != nil || network == "" {
				return nil, fmt.Errorf("--peers %s: not a handle and a name", value)
			}
			d.peers = &peers{handle: uintptr(handle), network: network}
		case "--control":
			handle, err := strconv.ParseUint(value, 10, 32)
			if err != nil {
				return nil, fmt.Errorf("--control %s: not a handle", value)
			}
			h := uint32(handle)
			d.control = &h
		case "--terminal":
			rows, cols, _ := strings.Cut(value, ":")
			r, err1 := strconv.ParseUint(rows, 10, 16)
			c, err2 := strconv.ParseUint(cols, 10, 16)
			if err1 != nil || err2 != nil {
				return nil, fmt.Errorf("--terminal %s: not ROWS:COLUMNS", value)
			}
			d.terminal = &[2]uint16{uint16(r), uint16(c)}
		case "--memory":
			bytes, err := strconv.ParseUint(value, 10, 64)
			if err != nil || bytes == 0 {
				return nil, fmt.Errorf("--memory %s: not a number of bytes", value)
			}
			d.memory = bytes
		default:
			return nil, fmt.Errorf("%s: no such option", option)
		}
	}
	d.command = args
	return d, nil
}

// argv is the command of the container's first process, as Docker puts it
// together: the entry point, then the command. Each is the image's unless
// one was given, and an entry point that was given leaves nothing of the
// image's command.
func (d *description) argv(image *config) []string {
	entry, command := image.Entrypoint, image.Cmd
	if d.entrypoint != nil {
		entry, command = nil, nil
		if *d.entrypoint != "" {
			entry = []string{*d.entrypoint}
		}
	}
	if len(d.command) > 0 {
		command = d.command
	}
	return append(slices.Clone(entry), command...)
}

// environment is the image's environment with what was given over it, and
// with what every container has if neither says otherwise: where programs
// are looked for, the container's name, and at a terminal its kind.
// more is put over all of it: what a second command was given.
func (d *description) environment(image *config, atTerminal bool, more []string) []string {
	defaults := []string{
		"PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
		"HOSTNAME=" + d.hostname,
	}
	if atTerminal {
		// The kind nearly every terminal understands.
		defaults = append(defaults, "TERM=xterm")
	}
	var env []string
	for _, e := range slices.Concat(defaults, image.Env, d.env, more) {
		name, _, _ := strings.Cut(e, "=")
		same := func(other string) bool { return strings.HasPrefix(other, name+"=") }
		if i := slices.IndexFunc(env, same); i >= 0 {
			env[i] = e
		} else {
			env = append(env, e)
		}
	}
	return env
}

// read gives what is in the file name of the container, or nothing if
// there is no such file.
func (f *files) read(name string) []byte {
	fd, err := f.vfs.OpenAt(f.ctx, f.creds, f.at(name), &vfs.OpenOptions{Flags: linux.O_RDONLY})
	if err != nil {
		return nil
	}
	defer fd.DecRef(f.ctx)
	var all []byte
	buf := make([]byte, 1<<16)
	for len(all) < 1<<24 {
		n, err := fd.Read(f.ctx, usermem.BytesIOSequence(buf), vfs.ReadOptions{})
		all = append(all, buf[:n]...)
		if n == 0 || err != nil {
			break
		}
	}
	return all
}

// table gives the lines of the file name of the container, each as its
// fields between colons: the form of /etc/passwd and /etc/group.
func (f *files) table(name string) [][]string {
	var rows [][]string
	for _, line := range strings.Split(string(f.read(name)), "\n") {
		if line = strings.TrimSpace(line); line != "" && !strings.HasPrefix(line, "#") {
			rows = append(rows, strings.Split(line, ":"))
		}
	}
	return rows
}

func number(text string) (uint32, bool) {
	n, err := strconv.ParseUint(text, 10, 32)
	return uint32(n), err == nil
}

// who says who "USER" or "USER:GROUP" is in the container, as Docker
// reads it: USER is a name of the container's /etc/passwd, or a number;
// GROUP is a name of its /etc/group, or a number. Without GROUP, the group
// is the user's own, and the user is also in the groups that /etc/group
// lists it in. The groups the user is in are given in order, the user's
// group among them.
func (f *files) who(spec string) (uid, gid uint32, more []uint32, err error) {
	user, group, hasGroup := strings.Cut(spec, ":")
	passwd, groups := f.table("/etc/passwd"), f.table("/etc/group")
	name, known := "", false
	for _, row := range passwd {
		if len(row) >= 4 && row[0] == user {
			u, ok1 := number(row[2])
			g, ok2 := number(row[3])
			if ok1 && ok2 {
				uid, gid, name, known = u, g, row[0], true
				break
			}
		}
	}
	if !known {
		n, ok := number(user)
		if !ok {
			return 0, 0, nil, fmt.Errorf("%q: the image has no such user", user)
		}
		uid = n
		// A number that the image knows has that user's name and group.
		for _, row := range passwd {
			if len(row) >= 4 && row[2] == user {
				if g, ok := number(row[3]); ok {
					gid, name = g, row[0]
					break
				}
			}
		}
	}
	if hasGroup {
		for _, row := range groups {
			if len(row) >= 3 && row[0] == group {
				if g, ok := number(row[2]); ok {
					return uid, g, []uint32{g}, nil
				}
			}
		}
		g, ok := number(group)
		if !ok {
			return 0, 0, nil, fmt.Errorf("%q: the image has no such group", group)
		}
		return uid, g, []uint32{g}, nil
	}
	more = []uint32{gid}
	for _, row := range groups {
		if len(row) >= 4 && name != "" && slices.Contains(strings.Split(row[3], ","), name) {
			if g, ok := number(row[2]); ok {
				more = append(more, g)
			}
		}
	}
	slices.Sort(more)
	return uid, gid, slices.Compact(more), nil
}
