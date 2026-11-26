#!/usr/bin/env python3
"""Make a container image from a directory: a Docker image as `docker save`
writes it, with one layer that holds the directory's files.

    tools/make_image.py OUT.tar DIRECTORY [--cmd ARG ...] [--env NAME=VALUE ...]
                        [--entrypoint ARG ...] [--workdir DIR] [--user USER]

For the tests: an image with the guest programs in it. It is the format
of images from a registry, so what reads this reads those. The result
depends on nothing but the files: no times, no user names.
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


def layer_of(directory: pathlib.Path) -> bytes:
    """The directory's files as a layer: a tar archive, in sorted order."""
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w", format=tarfile.PAX_FORMAT) as tar:
        for path in sorted(directory.rglob("*")):
            name = path.relative_to(directory).as_posix()
            info = tarfile.TarInfo(name)
            if path.is_symlink():
                info.type = tarfile.SYMTYPE
                info.linkname = str(path.readlink())
                info.mode = 0o777
                tar.addfile(info)
            elif path.is_dir():
                info.type = tarfile.DIRTYPE
                info.mode = 0o755
                tar.addfile(info)
            elif path.is_file():
                data = path.read_bytes()
                info.size = len(data)
                info.mode = 0o755 if path.stat().st_mode & 0o111 else 0o644
                tar.addfile(info, io.BytesIO(data))
    return out.getvalue()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("out")
    parser.add_argument("directory", type=pathlib.Path)
    parser.add_argument("--cmd", nargs="*", default=[])
    parser.add_argument("--env", nargs="*", default=[])
    parser.add_argument("--entrypoint", nargs="*", default=[])
    parser.add_argument("--workdir", default="")
    parser.add_argument("--user", default="")
    args = parser.parse_args()

    layer = layer_of(args.directory)
    digest = hashlib.sha256(layer).hexdigest()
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
        "rootfs": {"type": "layers", "diff_ids": ["sha256:" + digest]},
    }, sort_keys=True).encode()
    config_name = hashlib.sha256(config).hexdigest() + ".json"
    manifest = json.dumps([{
        "Config": config_name,
        "RepoTags": None,
        "Layers": [digest + "/layer.tar"],
    }]).encode()
    with tarfile.open(args.out, mode="w", format=tarfile.PAX_FORMAT) as tar:
        add(tar, digest + "/layer.tar", layer)
        add(tar, config_name, config)
        add(tar, "manifest.json", manifest)


if __name__ == "__main__":
    main()
