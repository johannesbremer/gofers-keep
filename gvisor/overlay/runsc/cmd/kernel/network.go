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
	"context"
	"fmt"
	"io"
	"net"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/sentry/socket/netfilter"
	"gvisor.dev/gvisor/pkg/sentry/socket/netstack"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/link/channel"
	"gvisor.dev/gvisor/pkg/tcpip/link/ethernet"
	"gvisor.dev/gvisor/pkg/tcpip/link/loopback"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv6"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/icmp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/raw"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
	"gvisor.dev/gvisor/pkg/usermem"
	"gvisor.dev/gvisor/pkg/waiter"
)

// The container's network.
//
// A container has gVisor's own network stack, in its kernel: sockets,
// TCP, UDP, routes, a loopback interface. That is all inside the sandbox.
// With a network, it also has an interface eth0, and everything that leaves
// through it arrives at a second stack in this program, the gateway. The
// gateway takes every connection and every exchange of datagrams, to
// whatever address, and makes for each one a connection of the host with
// the nucleus's call for sockets. Then it carries the bytes between the
// two. No packet of the container reaches the host: the host sees
// connections to addresses, and decides which it makes.
//
// The other way, a port of the host that the container was given is a
// socket that the host opened before the container started. The gateway
// takes the connections that come in there and connects each to the
// container's port.

// The nucleus's call for sockets, which is not one of Linux's:
// net(op, handle, addr, len, arg). See keep/src/net.rs.
const (
	sysNet = 0x4B11

	netConnect = 1
	netSend    = 2
	netReceive = 3
	netAccept  = 4
	netWait    = 5
	netState   = 6
	netFinish  = 7
	netClose   = 8
	// The supervisor's own: the call that waits comes back.
	netWake = 100

	netStream    = 1
	netDatagrams = 2

	netReadable = 1
	netWritable = 2
	netOver     = 4
)

// The container's addresses, as programs like QEMU give them to their
// guests: the container, and the gateway. The gateway's address stands for
// the host itself, which a container reaches only if it was allowed to.
var (
	containerAddress = tcpip.AddrFrom4([4]byte{10, 0, 2, 100})
	gatewayAddress   = tcpip.AddrFrom4([4]byte{10, 0, 2, 2})
	hostItself       = tcpip.AddrFrom4([4]byte{127, 0, 0, 1})
)

const (
	loopbackNIC = 1
	outsideNIC  = 2
	// As large as a packet of the Internet protocol gets: the packets
	// only pass from one stack to the other, in memory.
	mtu = 65535
	// Datagrams between two addresses are carried for this long after the
	// last one.
	quiet = 2 * time.Minute
)

func netCall(op, handle uintptr, memory []byte, arg uintptr) (uintptr, error) {
	var p unsafe.Pointer
	if len(memory) > 0 {
		p = unsafe.Pointer(&memory[0])
	}
	r, _, errno := unix.Syscall6(sysNet, op, handle, uintptr(p), uintptr(len(memory)), arg, 0)
	if errno != 0 {
		return 0, errno
	}
	return r, nil
}

// newStack makes the network stack of the container's kernel, as gVisor's
// own start does, with its loopback interface.
func newStack(clock tcpip.Clock) (*netstack.Stack, error) {
	s := netstack.NewStack(stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol, ipv6.NewProtocol, arp.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, udp.NewProtocol, icmp.NewProtocol4, icmp.NewProtocol6},
		Clock:              clock,
		HandleLocal:        true,
		RawFactory:         raw.EndpointFactory{},
		DefaultIPTables:    netfilter.DefaultLinuxTables,
	}), 1)
	sack := tcpip.TCPSACKEnabled(true)
	if err := s.Stack.SetTransportProtocolOption(tcp.ProtocolNumber, &sack); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	ttl := tcpip.DefaultTTLOption(netstack.DefaultTTL)
	if err := s.Stack.SetNetworkProtocolOption(ipv4.ProtocolNumber, &ttl); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := s.Stack.SetNetworkProtocolOption(ipv6.ProtocolNumber, &ttl); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	tune := tcpip.TCPModerateReceiveBufferOption(true)
	if err := s.Stack.SetTransportProtocolOption(tcp.ProtocolNumber, &tune); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := s.Stack.CreateNICWithOptions(loopbackNIC, ethernet.NewWithNetworkMTU(loopback.New()), stack.NICOptions{
		Name:               "lo",
		DeliverLinkPackets: true,
	}); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	for _, a := range []tcpip.ProtocolAddress{
		{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: tcpip.AddressWithPrefix{Address: hostItself, PrefixLen: 8}},
		{Protocol: ipv6.ProtocolNumber, AddressWithPrefix: tcpip.AddressWithPrefix{Address: header.IPv6Loopback, PrefixLen: 128}},
	} {
		if err := s.Stack.AddProtocolAddress(loopbackNIC, a, stack.AddressProperties{}); err != nil {
			return nil, fmt.Errorf("%s", err)
		}
	}
	s.Stack.SetRouteTable(loopbackRoutes())
	return s, nil
}

func loopbackRoutes() []tcpip.Route {
	local, _ := tcpip.NewSubnet(tcpip.AddrFrom4([4]byte{127, 0, 0, 0}), tcpip.MaskFrom("\xff\x00\x00\x00"))
	local6, _ := tcpip.NewSubnet(header.IPv6Loopback, tcpip.MaskFromBytes(make16(0xff)))
	return []tcpip.Route{
		{Destination: local, NIC: loopbackNIC},
		{Destination: local6, NIC: loopbackNIC},
	}
}

func make16(b byte) []byte {
	m := make([]byte, 16)
	for i := range m {
		m[i] = b
	}
	return m
}

// network is the container's way out: the gateway and its connections of
// the host.
type network struct {
	gateway *stack.Stack
	poll    *poller
	// The network of containers that the container is in, if it is in
	// one.
	peers *peers
	// The streams on which the container may still send something that
	// has not gone out.
	streams sync.WaitGroup
}

// link makes an interface for packets that only pass from one stack to
// another in memory: nothing on the way can damage them, so nobody has to
// compute or check their sums.
func link() *channel.Endpoint {
	ep := channel.New(1024, mtu, "")
	ep.LinkEPCapabilities = stack.CapabilityRXChecksumOffload | stack.CapabilityTXChecksumOffload
	return ep
}

// carry passes the packets that leave through from on to to, for ever.
// Echo requests are left out: the gateway would answer them itself, for
// any address, and so say that machines are there which are not.
func carry(from, to *channel.Endpoint) {
	for {
		pkt := from.ReadContext(context.Background())
		if pkt == nil {
			return
		}
		echo := false
		if pkt.NetworkProtocolNumber == ipv4.ProtocolNumber {
			h := header.IPv4(pkt.NetworkHeader().Slice())
			echo = len(h) >= header.IPv4MinimumSize && h.Protocol() == uint8(header.ICMPv4ProtocolNumber)
		}
		if !echo {
			copied := stack.NewPacketBuffer(stack.PacketBufferOptions{Payload: pkt.ToBuffer()})
			to.InjectInbound(pkt.NetworkProtocolNumber, copied)
			copied.DecRef()
		}
		pkt.DecRef()
	}
}

// connect gives the container's stack s its interface to the outside, and
// starts the gateway behind it.
func connect(s *stack.Stack, poll *poller) (*network, error) {
	inside, outside := link(), link()
	if err := s.CreateNICWithOptions(outsideNIC, inside, stack.NICOptions{Name: "eth0"}); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := s.AddProtocolAddress(outsideNIC, tcpip.ProtocolAddress{
		Protocol:          ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddressWithPrefix{Address: containerAddress, PrefixLen: 24},
	}, stack.AddressProperties{}); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	s.SetRouteTable(append(loopbackRoutes(), tcpip.Route{Destination: header.IPv4EmptySubnet, NIC: outsideNIC}))

	// The gateway: a stack that takes packets for any address as its own.
	g := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, udp.NewProtocol},
	})
	sack := tcpip.TCPSACKEnabled(true)
	g.SetTransportProtocolOption(tcp.ProtocolNumber, &sack)
	tune := tcpip.TCPModerateReceiveBufferOption(true)
	g.SetTransportProtocolOption(tcp.ProtocolNumber, &tune)
	if err := g.CreateNICWithOptions(1, outside, stack.NICOptions{Name: "gateway"}); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := g.AddProtocolAddress(1, tcpip.ProtocolAddress{
		Protocol:          ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddressWithPrefix{Address: gatewayAddress, PrefixLen: 24},
	}, stack.AddressProperties{}); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := g.SetPromiscuousMode(1, true); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	if err := g.SetSpoofing(1, true); err != nil {
		return nil, fmt.Errorf("%s", err)
	}
	g.SetRouteTable([]tcpip.Route{{Destination: header.IPv4EmptySubnet, NIC: 1}})

	n := &network{gateway: g, poll: poll}
	g.SetTransportProtocolHandler(tcp.ProtocolNumber, tcp.NewForwarder(g, 0, 1024, n.stream).HandlePacket)
	g.SetTransportProtocolHandler(udp.ProtocolNumber, udp.NewForwarder(g, n.datagrams).HandlePacket)
	go carry(inside, outside)
	go carry(outside, inside)
	return n, nil
}

// finish waits until everything the container sent on its streams has
// gone out, but not for longer than patience. What is still to come for
// the container is not waited for. To be called when the container's processes are over:
// their connections end then, and the streams with them.
func (n *network) finish(patience time.Duration) {
	done := make(chan struct{})
	go func() {
		n.streams.Wait()
		close(done)
	}()
	select {
	case <-done:
	case <-time.After(patience):
	}
}

// outsideOf is the address of the host's network that the container means
// by address: the gateway's address stands for the host itself.
func outsideOf(address tcpip.Address) tcpip.Address {
	if address == gatewayAddress {
		return hostItself
	}
	return address
}

// stream carries one connection that the container asked for.
func (n *network) stream(r *tcp.ForwarderRequest) {
	id := r.ID()
	// The host connects first: if it cannot, the container is told so.
	to, err := n.open(outsideOf(id.LocalAddress), id.LocalPort, netStream)
	if err != nil {
		r.Complete(true)
		return
	}
	var wq waiter.Queue
	ep, terr := r.CreateEndpoint(&wq)
	r.Complete(false)
	if terr != nil {
		to.Close()
		return
	}
	n.between(gonet.NewTCPConn(&wq, ep), to)
}

// between carries bytes both ways between a connection in the gateway and
// a connection of the host, until both ways are at their end.
func (n *network) between(inside *gonet.TCPConn, outside *socket) {
	var done sync.WaitGroup
	done.Add(2)
	n.streams.Add(1)
	go func() {
		defer done.Done()
		defer n.streams.Done()
		io.Copy(outside, inside)
		outside.CloseWrite()
	}()
	go func() {
		defer done.Done()
		io.Copy(inside, outside)
		inside.CloseWrite()
	}()
	done.Wait()
	inside.Close()
	outside.Close()
}

// datagrams carries the datagrams between one address of the container
// and one address outside, for as long as some come.
func (n *network) datagrams(r *udp.ForwarderRequest) bool {
	id := r.ID()
	var wq waiter.Queue
	ep, terr := r.CreateEndpoint(&wq)
	if terr != nil {
		return true
	}
	inside := gonet.NewUDPConn(&wq, ep)
	go func() {
		defer inside.Close()
		outside, err := n.open(outsideOf(id.LocalAddress), id.LocalPort, netDatagrams)
		if err != nil {
			return
		}
		defer outside.Close()
		var last atomic.Int64
		last.Store(time.Now().UnixNano())
		go func() {
			buf := make([]byte, mtu)
			for {
				got, err := outside.Read(buf)
				if err != nil {
					return
				}
				last.Store(time.Now().UnixNano())
				inside.Write(buf[:got])
			}
		}()
		buf := make([]byte, mtu)
		for {
			inside.SetReadDeadline(time.Now().Add(quiet))
			got, err := inside.Read(buf)
			if err != nil {
				if time.Since(time.Unix(0, last.Load())) < quiet {
					if timeout, ok := err.(net.Error); ok && timeout.Timeout() {
						continue
					}
				}
				return
			}
			last.Store(time.Now().UnixNano())
			// Whoever is asked for the address of a container of this
			// container's network: the answer is known here.
			if id.LocalPort == 53 && n.peers != nil {
				if answer := n.peers.answer(buf[:got]); answer != nil {
					inside.Write(answer)
					continue
				}
			}
			if _, err := outside.Write(buf[:got]); err != nil {
				return
			}
		}
	}()
	return true
}

// published takes the connections that come in on the port of the host
// with the handle handle, and connects each to the container's port.
func (n *network) published(handle uint32, port uint16) {
	for {
		got, err := netCall(netAccept, uintptr(handle), nil, 0)
		if err == unix.EAGAIN {
			n.poll.wait(handle, netReadable)
			continue
		}
		// One connection that could not be taken is not the end of the
		// port. A handle that is none is.
		if err == unix.EBADF {
			return
		}
		if err != nil {
			continue
		}
		outside := &socket{poll: n.poll, handle: uint32(got)}
		go func() {
			inside, err := gonet.DialTCP(n.gateway, tcpip.FullAddress{NIC: 1, Addr: containerAddress, Port: port}, ipv4.ProtocolNumber)
			if err != nil {
				outside.Close()
				return
			}
			n.between(inside, outside)
		}()
	}
}

// toPort connects outside, a connection that another container of this
// container's network asked for, to the container's port.
//
// The other container's kernel waits to hear how that went before it tells
// its program that it is connected: one byte, 0 if the port took the
// connection.
func (n *network) toPort(outside *socket, port uint16) {
	inside, err := gonet.DialTCP(n.gateway, tcpip.FullAddress{NIC: 1, Addr: containerAddress, Port: port}, ipv4.ProtocolNumber)
	if err != nil {
		outside.Write([]byte{1})
		outside.Close()
		return
	}
	if _, err := outside.Write([]byte{0}); err != nil {
		inside.Close()
		outside.Close()
		return
	}
	n.between(inside, outside)
}

// open makes a connection of the host to address and port: a stream, which
// is connected when this returns, or datagrams.
func (n *network) open(address tcpip.Address, port uint16, kind uintptr) (*socket, error) {
	a := address.As4()
	to := []byte{a[0], a[1], a[2], a[3], byte(port >> 8), byte(port)}
	handle, err := netCall(netConnect, 0, to, kind)
	if err != nil {
		return nil, err
	}
	s := &socket{poll: n.poll, handle: uint32(handle)}
	if kind == netStream {
		n.poll.wait(s.handle, netWritable)
		if _, err := netCall(netState, handle, nil, 0); err != nil {
			s.Close()
			return nil, err
		}
		// A container of this container's network says first whether its
		// port took the connection (toPort).
		if n.peers != nil && [3]byte{a[0], a[1], a[2]} == peerAddress {
			took := []byte{1}
			if got, err := s.Read(took); err != nil || got != 1 || took[0] != 0 {
				s.Close()
				return nil, unix.ECONNREFUSED
			}
		}
	}
	return s, nil
}

// socket is a connection of the host.
type socket struct {
	poll   *poller
	handle uint32
	closed atomic.Bool
}

// Read implements io.Reader.
func (s *socket) Read(b []byte) (int, error) {
	for {
		if s.closed.Load() {
			return 0, io.ErrClosedPipe
		}
		n, err := netCall(netReceive, uintptr(s.handle), b, 0)
		switch {
		case err == unix.EAGAIN:
			s.poll.wait(s.handle, netReadable)
		case err == unix.EINTR:
		case err != nil:
			return 0, err
		case n == 0 && len(b) > 0:
			return 0, io.EOF
		default:
			return int(n), nil
		}
	}
}

// Write implements io.Writer.
func (s *socket) Write(b []byte) (int, error) {
	done := 0
	for done < len(b) {
		if s.closed.Load() {
			return done, io.ErrClosedPipe
		}
		n, err := netCall(netSend, uintptr(s.handle), b[done:], 0)
		switch {
		case err == unix.EAGAIN:
			s.poll.wait(s.handle, netWritable)
		case err == unix.EINTR:
		case err != nil:
			return done, err
		default:
			done += int(n)
		}
	}
	return done, nil
}

// CloseWrite says that nothing more will be sent.
func (s *socket) CloseWrite() {
	if !s.closed.Load() {
		netCall(netFinish, uintptr(s.handle), nil, 0)
	}
}

// Close ends the connection. Whoever waits for it stops waiting.
func (s *socket) Close() {
	if s.closed.CompareAndSwap(false, true) {
		s.poll.forget(s.handle)
		netCall(netClose, uintptr(s.handle), nil, 0)
	}
}

// poller waits for the connections of the host, for all who wait for one:
// one thread makes the nucleus's call that waits, and the others sleep in
// Go until it wakes them.
type poller struct {
	mu      sync.Mutex
	waiting []*waiting
	// Something to wait for was added.
	more chan struct{}
}

type waiting struct {
	handle uint32
	wanted uint16
	is     chan uint16
}

func newPoller() *poller {
	p := &poller{more: make(chan struct{}, 1)}
	go p.run()
	return p
}

// wait returns when the connection handle is as wanted says, or over.
func (p *poller) wait(handle uint32, wanted uint16) uint16 {
	w := &waiting{handle: handle, wanted: wanted, is: make(chan uint16, 1)}
	p.mu.Lock()
	p.waiting = append(p.waiting, w)
	p.mu.Unlock()
	p.again()
	return <-w.is
}

// again has the poller look at whom it waits for.
func (p *poller) again() {
	select {
	case p.more <- struct{}{}:
	default:
	}
	netCall(netWake, 0, nil, 0)
}

// forget tells everyone who waits for handle that it is over.
func (p *poller) forget(handle uint32) {
	p.mu.Lock()
	kept := p.waiting[:0]
	for _, w := range p.waiting {
		if w.handle == handle {
			w.is <- netOver
		} else {
			kept = append(kept, w)
		}
	}
	p.waiting = kept
	p.mu.Unlock()
	p.again()
}

func (p *poller) run() {
	for {
		p.mu.Lock()
		asked := append([]*waiting(nil), p.waiting...)
		p.mu.Unlock()
		if len(asked) == 0 {
			<-p.more
			continue
		}
		list := make([]byte, 8*len(asked))
		for i, w := range asked {
			e := list[8*i:]
			e[0], e[1], e[2], e[3] = byte(w.handle), byte(w.handle>>8), byte(w.handle>>16), byte(w.handle>>24)
			e[4], e[5] = byte(w.wanted), byte(w.wanted>>8)
		}
		// Waits until one of them is ready, or until again is called.
		if some, err := netCall(netWait, 0, list, 1); err != nil || some == 0 {
			continue
		}
		p.mu.Lock()
		kept := p.waiting[:0]
		for _, w := range p.waiting {
			is := uint16(0)
			for i, a := range asked {
				if a == w {
					is = uint16(list[8*i+6]) | uint16(list[8*i+7])<<8
				}
			}
			if is != 0 {
				w.is <- is
			} else {
				kept = append(kept, w)
			}
		}
		p.waiting = kept
		p.mu.Unlock()
	}
}

// write puts text into the file name of the container, in place of what
// is there.
func (f *files) write(name, text string) error {
	if err := f.mkdirAll(pathDir(name)); err != nil {
		return err
	}
	fd, err := f.vfs.OpenAt(f.ctx, f.creds, f.at(name), &vfs.OpenOptions{
		Flags: linux.O_WRONLY | linux.O_CREAT | linux.O_TRUNC,
		Mode:  0644,
	})
	if err != nil {
		return err
	}
	defer fd.DecRef(f.ctx)
	_, err = fd.Write(f.ctx, usermem.BytesIOSequence([]byte(text)), vfs.WriteOptions{})
	return err
}

func pathDir(name string) string {
	if i := strings.LastIndex(name, "/"); i > 0 {
		return name[:i]
	}
	return "/"
}

// names writes the files that tell the container's programs its own name
// and where names are looked up, as Docker does.
func (f *files) names(hostname string, more, servers []string, connected bool) error {
	hosts := "127.0.0.1\tlocalhost\n::1\tlocalhost ip6-localhost ip6-loopback\n"
	if connected {
		hosts += fmt.Sprintf("%s\t%s\n", net.IP(containerAddress.AsSlice()), hostname)
	}
	for _, line := range more {
		hosts += line + "\n"
	}
	if err := f.write("/etc/hosts", hosts); err != nil {
		return err
	}
	if err := f.write("/etc/hostname", hostname+"\n"); err != nil {
		return err
	}
	if !connected {
		return nil
	}
	resolv := ""
	for _, s := range servers {
		resolv += "nameserver " + s + "\n"
	}
	return f.write("/etc/resolv.conf", resolv)
}
