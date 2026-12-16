#!/usr/bin/env python3
"""Fetch one of the images of tools/images.json from a registry, with
nothing but Python: for a machine without Nix, as in CI on Windows.

    tools/fetch_image.py NAME OUT
    tools/fetch_image.py --digest IMAGE:TAG

OUT is a file of the format `docker save` writes, as `nix build
.#image-NAME` gives it: the image's configuration as the registry has it,
and its layers unpacked, each a tar archive of files.

What is fetched is what the digest in tools/images.json names, or nothing.
The digest names a manifest, the manifest names the configuration and the
packed layers by their digests, and the configuration names the unpacked
layers by theirs: each of them is hashed as it arrives, and OUT is there
only if every one was what it was named. So it does not matter which
registry answers. Docker's own is asked first, then two that keep copies
of its images.

The second form prints the digest that a registry has for a tag today,
for a new line of tools/images.json: `ubuntu:24.04`, or with the name of
who publishes it, `grafana/grafana:11.3.0`.
"""
import hashlib
import json
import pathlib
import re
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zlib

ROOT = pathlib.Path(__file__).resolve().parent.parent

# A registry's host, and what it calls an official image NAME of Docker's
# and an image WHO/NAME of someone else's on Docker's registry: `None`
# where it has no copies of those.
REGISTRIES = [
    ("registry-1.docker.io", "library/{}", "{}"),
    ("public.ecr.aws", "docker/library/{}", None),
    ("mirror.gcr.io", "library/{}", "{}"),
]


def registries(name: str):
    """The registries that may have the image `name`, each ready to ask."""
    for host, official, other in REGISTRIES:
        form = other if "/" in name else official
        if form:
            yield host, Registry(host, form.format(name))

LISTS = ["application/vnd.oci.image.index.v1+json",
         "application/vnd.docker.distribution.manifest.list.v2+json"]
MANIFESTS = ["application/vnd.oci.image.manifest.v1+json",
             "application/vnd.docker.distribution.manifest.v2+json"]

# The most bytes of a manifest or a configuration.
SMALL = 16 << 20
PIECE = 1 << 20
SECONDS = 60


class Redirect(urllib.request.HTTPRedirectHandler):
    """A registry sends whoever asks for a layer on to where it is stored.
    That place is not told who asks, and is asked over TLS or not at all."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is None:
            return None
        to, was = urllib.parse.urlsplit(newurl), urllib.parse.urlsplit(req.full_url)
        if to.scheme != "https":
            raise urllib.error.URLError(f"sent on to {to.scheme}://{to.hostname}")
        if to.hostname != was.hostname:
            new.remove_header("Authorization")
        return new


OPENER = urllib.request.build_opener(Redirect)


def named(digest: str) -> str:
    """The hexadecimal digits of a digest, if it is one of SHA-256."""
    if not isinstance(digest, str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
        raise ValueError(f"{digest!r} is no digest")
    return digest[len("sha256:"):]


class Registry:
    def __init__(self, host: str, repository: str):
        self.base = f"https://{host}/v2/{repository}/"
        self.token = None

    def open(self, path: str, accept: list[str] = ()):
        """The answer to a request for `path` of the repository, open."""
        for again in (True, False):
            headers = {"Accept": ", ".join(accept)} if accept else {}
            if self.token:
                headers["Authorization"] = f"Bearer {self.token}"
            try:
                return OPENER.open(urllib.request.Request(self.base + path, headers=headers), timeout=SECONDS)
            except urllib.error.HTTPError as error:
                # Anyone may read these images, but only with a token,
                # which the registry says where to get.
                asked = error.headers.get("WWW-Authenticate", "")
                if error.code != 401 or not again or not asked.startswith("Bearer "):
                    raise
                said = dict(re.findall(r'(\w+)="([^"]*)"', asked))
                if urllib.parse.urlsplit(said.get("realm", "")).scheme != "https":
                    raise
                query = urllib.parse.urlencode({k: said[k] for k in ("service", "scope") if k in said})
                with OPENER.open(f"{said['realm']}?{query}", timeout=SECONDS) as answer:
                    got = json.loads(answer.read(SMALL))
                self.token = got.get("token") or got["access_token"]

    def small(self, path: str, digest: str, accept: list[str] = ()) -> bytes:
        """What `path` has, if it is what `digest` names."""
        with self.open(path, accept) as answer:
            body = answer.read(SMALL + 1)
        if len(body) > SMALL or hashlib.sha256(body).hexdigest() != named(digest):
            raise ValueError(f"{path} is not what its digest names")
        return body

    def manifest(self, digest: str, listed: bool = True) -> dict:
        """The manifest of the image for arm64 Linux that `digest` names, or
        that the list of images it names has."""
        said = json.loads(self.small(f"manifests/{digest}", digest, LISTS + MANIFESTS))
        if "manifests" not in said:
            return said
        for entry in said["manifests"] if listed else ():
            platform = entry.get("platform", {})
            if (platform.get("os"), platform.get("architecture")) == ("linux", "arm64") \
                    and platform.get("variant", "v8") == "v8":
                return self.manifest(entry["digest"], listed=False)
        raise ValueError("no image for arm64 Linux in it")

    def layer(self, entry: dict, unpacked: str, out) -> int:
        """Write the layer `entry` of a manifest to `out`, unpacked, if it
        is what the manifest names and what the configuration names
        (`unpacked`): the number of bytes written."""
        kind = entry["mediaType"]
        if kind.endswith("gzip"):
            unpack = zlib.decompressobj(16 + zlib.MAX_WBITS)
        elif kind.endswith(".tar") or kind.endswith(".layer"):
            unpack = None
        else:
            raise ValueError(f"a layer of the kind {kind}")
        packed_hash, hash, size = hashlib.sha256(), hashlib.sha256(), 0
        with self.open(f"blobs/{entry['digest']}") as answer:
            while piece := answer.read(PIECE):
                packed_hash.update(piece)
                while piece:
                    if unpack is None:
                        plain, piece = piece, b""
                    else:
                        plain = unpack.decompress(piece)
                        # One packed file may be several, one after another.
                        piece = unpack.unused_data
                        if unpack.eof and piece:
                            unpack = zlib.decompressobj(16 + zlib.MAX_WBITS)
                    hash.update(plain)
                    out.write(plain)
                    size += len(plain)
        if unpack is not None and not unpack.eof:
            raise ValueError("a layer ends in the middle")
        if packed_hash.hexdigest() != named(entry["digest"]) or hash.hexdigest() != named(unpacked):
            raise ValueError("a layer is not what its digest names")
        return size

    def image(self, digest: str, out) -> None:
        """Write the image that `digest` names to the open file `out`."""
        manifest = self.manifest(digest)
        config = self.small(f"blobs/{manifest['config']['digest']}", manifest["config"]["digest"])
        unpacked = json.loads(config)["rootfs"]["diff_ids"]
        if len(unpacked) != len(manifest["layers"]):
            raise ValueError("the configuration names other layers than the manifest")

        def header(name: str, size: int) -> bytes:
            info = tarfile.TarInfo(name)
            info.size, info.mode = size, 0o644
            return info.tobuf(format=tarfile.GNU_FORMAT)

        def whole(name: str, body: bytes) -> None:
            out.write(header(name, len(body)) + body + bytes(-len(body) % 512))

        names = []
        for entry, to in zip(manifest["layers"], unpacked):
            names.append(named(to) + ".tar")
            # Its size is known when it is unpacked: the header after it.
            at = out.tell()
            out.write(bytes(512))
            size = self.layer(entry, to, out)
            out.write(bytes(-size % 512))
            end = out.tell()
            out.seek(at)
            out.write(header(names[-1], size))
            out.seek(end)
        config_name = named(manifest["config"]["digest"]) + ".json"
        whole(config_name, config)
        whole("manifest.json", json.dumps([{"Config": config_name, "RepoTags": None, "Layers": names}]).encode())
        out.write(bytes(1024))


def fetch(name: str, out: pathlib.Path) -> None:
    """Make `out` the file of the image `name` of tools/images.json."""
    pin = json.loads((ROOT / "tools" / "images.json").read_text())[name]
    part = out.with_name(out.name + ".part")
    failed = []
    for host, registry in registries(pin["name"]):
        try:
            with open(part, "wb") as file:
                registry.image(pin["digest"], file)
            part.replace(out)
            return
        except (OSError, ValueError, KeyError, TypeError, zlib.error) as error:
            failed.append(f"{host}: {error}")
    part.unlink(missing_ok=True)
    raise RuntimeError("; ".join(failed))


def digest(image: str) -> str:
    """The digest a registry has for `image`, a name and a tag."""
    name, _, tag = image.partition(":")
    failed = []
    for host, registry in registries(name):
        try:
            with registry.open(f"manifests/{tag or 'latest'}", LISTS + MANIFESTS) as answer:
                body = answer.read(SMALL)
            return "sha256:" + hashlib.sha256(body).hexdigest()
        except (OSError, ValueError, KeyError) as error:
            failed.append(f"{host}: {error}")
    raise RuntimeError("; ".join(failed))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    if sys.argv[1] == "--digest":
        print(digest(sys.argv[2]))
    else:
        fetch(sys.argv[1], pathlib.Path(sys.argv[2]))
