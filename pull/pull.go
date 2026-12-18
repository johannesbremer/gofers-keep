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

// pull fetches a container image from a registry and writes it as one
// file, in the format `docker save` writes, with its layers unpacked.
//
//	pull HOST REPOSITORY TAG-OR-DIGEST OUT
//
// It runs in a container, as untrusted as any other program there: keep
// starts it for `keep pull`, gives it a network and one empty directory of
// the host, and takes the file it leaves. Nothing of what a registry
// sends is read outside the sandbox, and the code that speaks to
// registries, TLS and the unpacking with it, is not trusted with
// anything but the image it writes.
//
// What it fetches is what the registry names by the tag, or what the
// digest names. From there on everything is named by its digest: the
// manifest names the configuration and the packed layers, the
// configuration the unpacked layers, and each is hashed as it arrives.
// For an image of Docker's own registry, registries that keep copies of
// it are asked when Docker's does not answer.
//
// A registry on this machine (localhost, or the address a container has
// for this machine's own loopback) is asked without TLS, as Docker asks
// it. Every other one over TLS or not at all.
package main

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"os"
	"regexp"
	"strings"
	"time"
)

// The kinds of answer that are asked for: lists of images for several
// machines, and the manifest of one image.
var lists = []string{
	"application/vnd.oci.image.index.v1+json",
	"application/vnd.docker.distribution.manifest.list.v2+json",
}

var manifests = []string{
	"application/vnd.oci.image.manifest.v1+json",
	"application/vnd.docker.distribution.manifest.v2+json",
}

// small is the most bytes of a manifest or a configuration.
const small = 16 << 20

// hostLoopback is the address a container has for the loopback of the
// machine it runs on (keep run --host-loopback).
const hostLoopback = "10.0.2.2"

var digestForm = regexp.MustCompile(`^sha256:[0-9a-f]{64}$`)

// named gives the hexadecimal digits of a digest, if it is one of SHA-256.
func named(digest string) (string, error) {
	if !digestForm.MatchString(digest) {
		return "", fmt.Errorf("%q is no digest", digest)
	}
	return strings.TrimPrefix(digest, "sha256:"), nil
}

func hashOf(b []byte) string {
	sum := sha256.Sum256(b)
	return "sha256:" + hex.EncodeToString(sum[:])
}

// registry is one repository of one registry.
type registry struct {
	// said is the registry's name for what is written about it.
	said string
	base string
	// plain says that it is asked without TLS.
	plain  bool
	token  string
	client *http.Client
}

// local says whether host, a name or an address with or without a port,
// is this machine: for a container, the address of the machine's
// loopback.
func local(host string) bool {
	name := host
	if h, _, err := net.SplitHostPort(host); err == nil {
		name = h
	}
	if name == "localhost" || name == hostLoopback {
		return true
	}
	ip := net.ParseIP(name)
	return ip != nil && ip.IsLoopback()
}

// registries are the registries that may have repository of the registry
// host, in the order they are asked.
func registries(host, repository string) []*registry {
	client := &http.Client{
		Transport: &http.Transport{
			Proxy:                 nil,
			DialContext:           (&net.Dialer{Timeout: 30 * time.Second}).DialContext,
			TLSHandshakeTimeout:   30 * time.Second,
			ResponseHeaderTimeout: 60 * time.Second,
			ForceAttemptHTTP2:     true,
		},
	}
	at := func(host, repository string) *registry {
		r := &registry{said: host, client: client}
		scheme := "https"
		if local(host) {
			// In a container this machine is not at the container's own
			// loopback.
			_, port, err := net.SplitHostPort(host)
			if err != nil {
				port = "80"
			}
			host = net.JoinHostPort(hostLoopback, port)
			scheme, r.plain = "http", true
		}
		r.base = scheme + "://" + host + "/v2/" + repository + "/"
		return r
	}
	if host != "docker.io" {
		return []*registry{at(host, repository)}
	}
	all := []*registry{at("registry-1.docker.io", repository)}
	// Who keeps copies of Docker's images, and what they call them.
	if official, ok := strings.CutPrefix(repository, "library/"); ok {
		all = append(all, at("public.ecr.aws", "docker/library/"+official))
	}
	return append(all, at("mirror.gcr.io", repository))
}

// A registry sends whoever asks for a layer on to where it is stored. Go
// does not tell that place who asks, if it is another one. It is asked
// over TLS or not at all, unless the registry itself is asked without.
func (r *registry) redirect(req *http.Request, via []*http.Request) error {
	if len(via) >= 10 {
		return errors.New("sent on ten times")
	}
	if req.URL.Scheme != "https" && !r.plain {
		return fmt.Errorf("sent on to %s://%s", req.URL.Scheme, req.URL.Host)
	}
	return nil
}

var challenge = regexp.MustCompile(`(\w+)="([^"]*)"`)

// open gives the answer to a request for path of the repository.
func (r *registry) open(path string, accept []string) (*http.Response, error) {
	client := *r.client
	client.CheckRedirect = r.redirect
	for again := true; ; again = false {
		req, err := http.NewRequest("GET", r.base+path, nil)
		if err != nil {
			return nil, err
		}
		if len(accept) > 0 {
			req.Header.Set("Accept", strings.Join(accept, ", "))
		}
		if r.token != "" {
			req.Header.Set("Authorization", "Bearer "+r.token)
		}
		resp, err := client.Do(req)
		if err != nil {
			return nil, err
		}
		if resp.StatusCode == http.StatusOK {
			return resp, nil
		}
		resp.Body.Close()
		// Anyone may read these images, but only with a token, which the
		// registry says where to get.
		asked := resp.Header.Get("WWW-Authenticate")
		if resp.StatusCode != http.StatusUnauthorized || !again || !strings.HasPrefix(asked, "Bearer ") {
			return nil, fmt.Errorf("%s: %s", path, resp.Status)
		}
		said := map[string]string{}
		for _, m := range challenge.FindAllStringSubmatch(asked, -1) {
			said[m[1]] = m[2]
		}
		realm, err := url.Parse(said["realm"])
		if err != nil || (realm.Scheme != "https" && !r.plain) {
			return nil, fmt.Errorf("%s: %s", path, resp.Status)
		}
		query := url.Values{}
		for _, key := range []string{"service", "scope"} {
			if v, ok := said[key]; ok {
				query.Set(key, v)
			}
		}
		realm.RawQuery = query.Encode()
		answer, err := client.Get(realm.String())
		if err != nil {
			return nil, err
		}
		body, err := io.ReadAll(io.LimitReader(answer.Body, small))
		answer.Body.Close()
		if err != nil || answer.StatusCode != http.StatusOK {
			return nil, fmt.Errorf("the token: %s", answer.Status)
		}
		var got struct {
			Token       string `json:"token"`
			AccessToken string `json:"access_token"`
		}
		if err := json.Unmarshal(body, &got); err != nil {
			return nil, fmt.Errorf("the token: %v", err)
		}
		if r.token = got.Token; r.token == "" {
			r.token = got.AccessToken
		}
	}
}

// little gives what path has, if it is what digest names, or whatever it
// is if digest is empty, with its digest.
func (r *registry) little(path, digest string, accept []string) ([]byte, string, error) {
	resp, err := r.open(path, accept)
	if err != nil {
		return nil, "", err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, small+1))
	if err != nil {
		return nil, "", err
	}
	is := hashOf(body)
	if len(body) > small || (digest != "" && is != digest) {
		return nil, "", fmt.Errorf("%s is not what its digest names", path)
	}
	return body, is, nil
}

// entry is what a manifest says of a configuration or a layer, or a list
// of an image.
type entry struct {
	MediaType string `json:"mediaType"`
	Digest    string `json:"digest"`
	Size      int64  `json:"size"`
	Platform  struct {
		OS           string `json:"os"`
		Architecture string `json:"architecture"`
		Variant      string `json:"variant"`
	} `json:"platform"`
}

type manifest struct {
	Manifests []entry `json:"manifests"`
	Config    entry   `json:"config"`
	Layers    []entry `json:"layers"`
}

// manifest gives the manifest of the image for arm64 Linux that reference
// names, a tag or a digest, or that the list of images it names has, and
// the digest of what the reference named.
func (r *registry) manifest(reference string, listed bool) (*manifest, string, error) {
	digest := ""
	if digestForm.MatchString(reference) {
		digest = reference
	}
	body, is, err := r.little("manifests/"+reference, digest, append(append([]string{}, lists...), manifests...))
	if err != nil {
		return nil, "", err
	}
	var said manifest
	if err := json.Unmarshal(body, &said); err != nil {
		return nil, "", fmt.Errorf("the manifest: %v", err)
	}
	if len(said.Manifests) == 0 {
		return &said, is, nil
	}
	if listed {
		for _, e := range said.Manifests {
			p := e.Platform
			if p.OS == "linux" && p.Architecture == "arm64" && (p.Variant == "" || p.Variant == "v8") {
				if _, err := named(e.Digest); err != nil {
					return nil, "", err
				}
				one, _, err := r.manifest(e.Digest, false)
				return one, is, err
			}
		}
	}
	return nil, "", errors.New("no image for arm64 Linux in it")
}

// counted counts the bytes that are written to it, and says how many
// there are so far, now and then.
type counted struct {
	what  string
	of    int64
	n     int64
	shown time.Time
}

func (c *counted) Write(b []byte) (int, error) {
	c.n += int64(len(b))
	if now := time.Now(); now.Sub(c.shown) > 2*time.Second {
		c.shown = now
		fmt.Fprintf(os.Stderr, "%s: %d of %d MiB\n", c.what, c.n>>20, c.of>>20)
	}
	return len(b), nil
}

// layer writes the layer e of a manifest to out, unpacked, if it is what
// the manifest names and what the configuration names (unpacked): the
// number of bytes written.
func (r *registry) layer(e entry, unpacked, what string, out io.Writer) (int64, error) {
	packedName, err := named(e.Digest)
	if err != nil {
		return 0, err
	}
	unpackedName, err := named(unpacked)
	if err != nil {
		return 0, err
	}
	resp, err := r.open("blobs/"+e.Digest, nil)
	if err != nil {
		return 0, err
	}
	defer resp.Body.Close()
	packedHash, hash := sha256.New(), sha256.New()
	var from io.Reader = io.TeeReader(resp.Body, io.MultiWriter(packedHash, &counted{what: what, of: e.Size, shown: time.Now()}))
	switch {
	case strings.HasSuffix(e.MediaType, "gzip"):
		// One packed file may be several, one after another: the reader
		// goes on to the next by itself.
		unpack, err := gzip.NewReader(from)
		if err != nil {
			return 0, err
		}
		from = unpack
	case strings.HasSuffix(e.MediaType, ".tar"), strings.HasSuffix(e.MediaType, ".layer"):
	default:
		return 0, fmt.Errorf("a layer of the kind %s", e.MediaType)
	}
	size, err := io.Copy(io.MultiWriter(hash, out), from)
	if err != nil {
		return 0, err
	}
	// What is left of the packed layer when the unpacked one is over.
	if _, err := io.Copy(io.Discard, resp.Body); err != nil {
		return 0, err
	}
	if hex.EncodeToString(packedHash.Sum(nil)) != packedName || hex.EncodeToString(hash.Sum(nil)) != unpackedName {
		return 0, errors.New("a layer is not what its digest names")
	}
	return size, nil
}

// header gives the header of a file of size bytes with this name in a tar
// archive.
func header(name string, size int64) ([]byte, error) {
	var b bytes.Buffer
	w := tar.NewWriter(&b)
	if err := w.WriteHeader(&tar.Header{Name: name, Size: size, Mode: 0644, Format: tar.FormatGNU}); err != nil {
		return nil, err
	}
	if b.Len() != 512 {
		return nil, fmt.Errorf("%s: its size has no place in a header", name)
	}
	return b.Bytes(), nil
}

// image writes the image that reference names to the file out, and gives
// the digest of what the reference named.
func (r *registry) image(reference string, out *os.File) (string, error) {
	m, is, err := r.manifest(reference, true)
	if err != nil {
		return "", err
	}
	configName, err := named(m.Config.Digest)
	if err != nil {
		return "", err
	}
	config, _, err := r.little("blobs/"+m.Config.Digest, m.Config.Digest, nil)
	if err != nil {
		return "", err
	}
	var described struct {
		Rootfs struct {
			DiffIDs []string `json:"diff_ids"`
		} `json:"rootfs"`
	}
	if err := json.Unmarshal(config, &described); err != nil {
		return "", fmt.Errorf("the configuration: %v", err)
	}
	unpacked := described.Rootfs.DiffIDs
	if len(unpacked) != len(m.Layers) {
		return "", errors.New("the configuration names other layers than the manifest")
	}
	whole := func(name string, body []byte) error {
		h, err := header(name, int64(len(body)))
		if err != nil {
			return err
		}
		pad := make([]byte, -len(body)&511)
		_, err = out.Write(append(append(h, body...), pad...))
		return err
	}
	var names []string
	for i, e := range m.Layers {
		hexName, err := named(unpacked[i])
		if err != nil {
			return "", err
		}
		name := hexName + ".tar"
		names = append(names, name)
		// Its size is known when it is unpacked: the header after it.
		at, err := out.Seek(0, io.SeekCurrent)
		if err != nil {
			return "", err
		}
		if _, err := out.Write(make([]byte, 512)); err != nil {
			return "", err
		}
		what := fmt.Sprintf("layer %d of %d", i+1, len(m.Layers))
		size, err := r.layer(e, unpacked[i], what, out)
		if err != nil {
			return "", fmt.Errorf("%s: %w", what, err)
		}
		if _, err := out.Write(make([]byte, -size&511)); err != nil {
			return "", err
		}
		h, err := header(name, size)
		if err != nil {
			return "", err
		}
		if _, err := out.WriteAt(h, at); err != nil {
			return "", err
		}
		fmt.Fprintf(os.Stderr, "%s: %d MiB\n", what, size>>20)
	}
	if err := whole(configName+".json", config); err != nil {
		return "", err
	}
	list, err := json.Marshal([]map[string]any{{"Config": configName + ".json", "RepoTags": nil, "Layers": names}})
	if err != nil {
		return "", err
	}
	if err := whole("manifest.json", list); err != nil {
		return "", err
	}
	_, err = out.Write(make([]byte, 1024))
	return is, err
}

func main() {
	if len(os.Args) != 5 {
		fmt.Fprintln(os.Stderr, "usage: pull HOST REPOSITORY TAG-OR-DIGEST OUT")
		os.Exit(2)
	}
	host, repository, reference, out := os.Args[1], os.Args[2], os.Args[3], os.Args[4]
	var failed []string
	for _, r := range registries(host, repository) {
		file, err := os.OpenFile(out+".part", os.O_RDWR|os.O_CREATE|os.O_TRUNC, 0644)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pull: %v\n", err)
			os.Exit(1)
		}
		is, err := r.image(reference, file)
		if err == nil {
			err = file.Close()
		} else {
			file.Close()
		}
		if err == nil {
			err = os.Rename(out+".part", out)
		}
		if err == nil {
			// Standard output is not this program's to write to: who asked
			// for a container may be waiting for what the container says.
			fmt.Fprintf(os.Stderr, "%s\n", is)
			// A container is over when its connections are.
			r.client.CloseIdleConnections()
			return
		}
		failed = append(failed, fmt.Sprintf("%s: %v", r.said, err))
	}
	os.Remove(out + ".part")
	fmt.Fprintf(os.Stderr, "pull: %s\n", strings.Join(failed, "; "))
	os.Exit(1)
}
