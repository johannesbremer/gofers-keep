#!/usr/bin/env python3
"""Write out the machine code of the programs in a container image: every
instruction word of every executable section of every arm64 ELF file in
it, as four bytes each, with how often it occurs.

    tools/image_code.py IMAGE.tar OUT.words

For `tools/coverage`, which says which of the words the translator and the
emulator do not know. The image is only read: nothing of it is unpacked
onto the disk and nothing of it runs. What is written is a list of
(word, count) pairs of four bytes each, little-endian, sorted by word.
"""
import collections
import io
import struct
import sys
import tarfile


def code_of(data: bytes):
    """The bytes of the executable sections of an arm64 ELF file."""
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return
    machine, = struct.unpack_from("<H", data, 18)
    if machine != 183:
        return
    shoff, = struct.unpack_from("<Q", data, 40)
    shentsize, shnum = struct.unpack_from("<HH", data, 58)
    if shentsize < 64:
        return
    for i in range(shnum):
        at = shoff + i * shentsize
        if at + 64 > len(data):
            return
        kind, = struct.unpack_from("<I", data, at + 4)
        flags, _, offset, size = struct.unpack_from("<QQQQ", data, at + 8)
        # SHT_PROGBITS with SHF_EXECINSTR
        if kind == 1 and flags & 4 and offset + size <= len(data):
            yield data[offset:offset + size]


def main() -> None:
    image, out = sys.argv[1], sys.argv[2]
    counts = collections.Counter()
    files = 0
    with tarfile.open(image) as outer:
        import json
        manifest = json.load(outer.extractfile("manifest.json"))
        for name in manifest[0]["Layers"]:
            layer = outer.extractfile(name)
            with tarfile.open(fileobj=layer, mode="r|*") as tar:
                for member in tar:
                    if not member.isfile() or member.size < 64:
                        continue
                    f = tar.extractfile(member)
                    head = f.read(20)
                    if head[:4] != b"\x7fELF":
                        continue
                    data = head + f.read()
                    found = False
                    for code in code_of(data):
                        found = True
                        n = len(code) // 4
                        counts.update(struct.unpack_from(f"<{n}I", code))
                    files += found
    with open(out, "wb") as f:
        for word in sorted(counts):
            f.write(struct.pack("<II", word, min(counts[word], 0xFFFFFFFF)))
    print(f"{files} programs and libraries, {sum(counts.values())} words, "
          f"{len(counts)} of them different")


if __name__ == "__main__":
    main()
