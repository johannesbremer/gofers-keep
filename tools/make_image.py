#!/usr/bin/env python3
"""Make a container image from a directory: a Docker image as `docker save`
writes it, with one layer that holds the directory's files.

    tools/make_image.py OUT.tar DIRECTORY [--cmd ARG ...] [--env NAME=VALUE ...]
                        [--entrypoint ARG ...] [--workdir DIR] [--user USER]
                        [--over IMAGE.tar] [--layer DIRECTORY ...]

For the tests: an image with the guest programs in it. It is the format
of images from a registry, so what reads this reads those. The result
depends on nothing but the files: no user names, and one time for all.

With `--over`, the layers of that image come first, as a `FROM` line of a
Dockerfile puts them. Each `--layer` is one more layer over the first
directory's. A file named `.wh.NAME` in a layer takes `NAME` away from the
layers below, and `.wh..wh..opq` takes away all that a directory held, as
Docker writes it.
"""
import argparse
import hashlib
import io
import json
import pathlib
import tarfile


def add(tar: tarfile.TarFile, name: str, data: bytes, mode: int = 0o644) -> None:
    info = tarfile.TarInfo(name)
    info.size = len(data)
    info.mode = mode
    tar.addfile(info, io.BytesIO(data))


# When every file of a layer was last changed, in seconds since 1970.
TIME = 1_000_000_000


def layer_of(directory: pathlib.Path, programs: bool = False) -> bytes:
    """The directory's files as a layer: a tar archive, in sorted order. A
    file with several names is stored once, and its other names are hard
    links to the first. A file is a program if the system says so, or,
    with `programs`, in any case: Windows does not say."""
    out = io.BytesIO()
    first: dict[tuple[int, int], str] = {}
    with tarfile.open(fileobj=out, mode="w", format=tarfile.PAX_FORMAT) as tar:
        for path in sorted(directory.rglob("*")):
            name = path.relative_to(directory).as_posix()
            info = tarfile.TarInfo(name)
            info.mtime = TIME
            if path.is_symlink():
                info.type = tarfile.SYMTYPE
                info.linkname = str(path.readlink())
                info.mode = 0o777
                tar.addfile(info)
            elif path.is_dir():
                info.type = tarfile.DIRTYPE
                info.mode = 0o755
                tar.addfile(info)
            elif path.is_file() and path.stat().st_nlink > 1 and \
                    (path.stat().st_dev, path.stat().st_ino) in first:
                info.type = tarfile.LNKTYPE
                info.linkname = first[(path.stat().st_dev, path.stat().st_ino)]
                info.mode = 0o644
                tar.addfile(info)
            elif path.is_file():
                first[(path.stat().st_dev, path.stat().st_ino)] = name
                data = path.read_bytes()
                info.size = len(data)
                program = programs or path.stat().st_mode & 0o111
                info.mode = 0o755 if program else 0o644
                tar.addfile(info, io.BytesIO(data))
    return out.getvalue()


def layers_of(image: str) -> list[bytes]:
    """The layers of an image file, lowest first, each as its archive."""
    with tarfile.open(image) as tar:
        manifest = json.load(tar.extractfile("manifest.json"))
        return [tar.extractfile(name).read() for name in manifest[0]["Layers"]]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("out")
    parser.add_argument("directory", type=pathlib.Path)
    parser.add_argument("--cmd", nargs="*", default=[])
    parser.add_argument("--env", nargs="*", default=[])
    parser.add_argument("--entrypoint", nargs="*", default=[])
    parser.add_argument("--workdir", default="")
    parser.add_argument("--user", default="")
    parser.add_argument("--over", default="")
    parser.add_argument("--programs", action="store_true",
                        help="every file is a program, whatever the system says")
    parser.add_argument("--layer", action="append", default=[], type=pathlib.Path)
    args = parser.parse_args()

    layers = layers_of(args.over) if args.over else []
    layers += [layer_of(d, args.programs) for d in [args.directory, *args.layer]]
    digests = [hashlib.sha256(layer).hexdigest() for layer in layers]
    config = json.dumps({
        "architecture": "arm64",
        "os": "linux",
        "config": {
            "Env": args.env,
            "Cmd": args.cmd,
            "Entrypoint": args.entrypoint,
            "WorkingDir": args.workdir,
            "User": args.user,
        },
        "rootfs": {"type": "layers", "diff_ids": ["sha256:" + d for d in digests]},
    }, sort_keys=True).encode()
    config_name = hashlib.sha256(config).hexdigest() + ".json"
    manifest = json.dumps([{
        "Config": config_name,
        "RepoTags": None,
        "Layers": [d + "/layer.tar" for d in digests],
    }]).encode()
    with tarfile.open(args.out, mode="w", format=tarfile.PAX_FORMAT) as tar:
        for digest, layer in zip(digests, layers):
            add(tar, digest + "/layer.tar", layer)
        add(tar, config_name, config)
        add(tar, "manifest.json", manifest)


if __name__ == "__main__":
    main()
