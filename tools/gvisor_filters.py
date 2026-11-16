#!/usr/bin/env python3
"""Extract gVisor's host seccomp allowlists from a gVisor source checkout.

Reads the Go source only; nothing from the checkout is built or run. Each
filter set is located by file and by the function or variable that builds
it (SOURCES below), and every `SYS_x: rule` map entry and every
`.Set(SYS_x, rule)` / `.Add(SYS_x, rule)` call in it becomes one row.

    tools/gvisor_filters.py ~/src/gvisor                    # all Sentry rows, arm64
    tools/gvisor_filters.py ~/src/gvisor --target           # target configuration only
    tools/gvisor_filters.py ~/src/gvisor --component stub   # systrap stub filters
    tools/gvisor_filters.py ~/src/gvisor --arch amd64 --format json

The script fails if a listed file or scope is missing, and warns about files
that build seccomp rules but are not listed, so that a gVisor update which
moves or adds filters is noticed. Rules built in loops (hostinet socket types
and options, nvproxy ioctls) are reported as `computed: ...`; see the source.
"""

import argparse
import json
import os
import re
import subprocess
import sys

# (path, scope, component, condition). scope is the func or var whose body is
# searched, or None for the whole file. A path ending in "_{arch}.go" is
# expanded for the selected architecture.
SOURCES = [
    # Sentry, runsc/boot/filter/config.
    ("runsc/boot/filter/config/config_main.go", "allowedSyscalls", "sentry", "always"),
    ("runsc/boot/filter/config/config_main.go", "controlServerFilters", "sentry", "always"),
    ("runsc/boot/filter/config/config_main.go", "selfPIDFilters", "sentry", "always"),
    ("runsc/boot/filter/config/config_{arch}.go", "init", "sentry", "always"),
    ("pkg/seccomp/seccomp_rules.go", "DenyNewExecMappings", "sentry", "deny"),
    ("runsc/boot/filter/config/config_main.go", "cpuProfilerFilters", "sentry", "profile"),
    ("runsc/boot/filter/config/config_profile.go", "profileFilters", "sentry", "profile"),
    ("runsc/boot/filter/config/config_main.go", "hostFilesystemFilters", "sentry", "directfs"),
    ("runsc/boot/filter/config/extra_filters_hostinet.go", "hostInetFilters", "sentry", "hostinet"),
    ("runsc/boot/filter/config/config_cgo.go", "cgoFilters", "sentry", "cgo"),
    ("runsc/boot/filter/config/extra_filters_race.go", None, "sentry", "race"),
    ("runsc/boot/filter/config/extra_filters_race_{arch}.go", None, "sentry", "race"),
    ("runsc/boot/filter/config/extra_filters_asan.go", None, "sentry", "asan"),
    ("runsc/boot/filter/config/extra_filters_msan.go", None, "sentry", "msan"),
    # Platforms.
    ("pkg/sentry/platform/systrap/filters.go", "SyscallFilters", "sentry", "systrap"),
    ("pkg/sentry/platform/systrap/filters_{arch}.go", "archSyscallFilters", "sentry", "systrap"),
    ("pkg/sentry/platform/ptrace/filters.go", "SyscallFilters", "sentry", "ptrace"),
    ("pkg/sentry/platform/kvm/filters.go", "SeccompInfo", "sentry", "kvm"),
    ("pkg/sentry/platform/kvm/filters_{arch}.go", "archSyscallFilters", "sentry", "kvm"),
    ("pkg/sentry/platform/slimvm/filters_amd64.go", None, "sentry", "slimvm"),
    # Device proxies and plugin networking.
    ("pkg/sentry/devices/nvproxy/seccomp_filters.go", None, "sentry", "nvproxy"),
    ("pkg/sentry/devices/tpuproxy/seccomp_filter.go", None, "sentry", "tpuproxy"),
    ("pkg/sentry/devices/rdmaproxy/seccomp_filter.go", None, "sentry", "rdmaproxy"),
    ("pkg/sentry/socket/plugin/config.go", None, "sentry", "plugin-net"),
    # Systrap stub processes (tenant address spaces). Filters stack: every
    # stub thread has the stub-process filter; sysmsg threads add theirs.
    ("pkg/sentry/platform/systrap/stubfilter/stubfilter.go", "StubProcess", "stub", "stub-process"),
    ("pkg/sentry/platform/systrap/stubfilter/stubfilter_{arch}.go", "stubProcessArchRules", "stub", "stub-process"),
    ("pkg/sentry/platform/systrap/stubfilter/stubfilter.go", "SysmsgThread", "stub", "sysmsg-thread"),
    ("pkg/sentry/platform/systrap/stubfilter/stubfilter_{arch}.go", "sysmsgThreadArchRules", "stub", "sysmsg-thread"),
    ("pkg/sentry/platform/systrap/stubfilter/stubfilter.go", "SyscallThread", "stub", "syscall-thread"),
    # Gofer processes (separate host processes, not the Sentry).
    ("runsc/gofer/filter/filter.go", "SelfPIDFilters", "gofer", "always"),
    ("runsc/gofer/fs/filter/config/config_main.go", "allowedSyscalls", "gofer", "fs"),
    ("runsc/gofer/fs/filter/config/config_main.go", "udsCommonSyscalls", "gofer", "fs-uds"),
    ("runsc/gofer/fs/filter/config/config_main.go", "udsOpenSyscalls", "gofer", "fs-uds"),
    ("runsc/gofer/fs/filter/config/config_main.go", "udsCreateSyscalls", "gofer", "fs-uds"),
    ("runsc/gofer/fs/filter/config/config_main.go", "lisafsFilters", "gofer", "fs"),
    ("runsc/gofer/net/filter/config/config_main.go", "allowedSyscalls", "gofer", "netgofer"),
]

# Files that build seccomp rules but are deliberately not listed above.
UNLISTED_OK = {
    "pkg/seccomp/precompiledseccomp/example/example.go": "example program",
    "pkg/seccomp/precompiledseccomp/syscalls.go": "vendor-syscall mechanism; the open-source vendor list is empty",
    "pkg/sentry/platform/platform.go": "StaticSeccompInfo type, no rules",
    "pkg/sentry/platform/kvm/mmapfilter/mmapfilter.go": "KVM trap-on-mmap program, not an allowlist",
    "pkg/sentry/platform/ptrace/stubfilter/stubfilter.go": "ptrace stub (ptrace platform only)",
    "pkg/sentry/platform/ptrace/stubfilter/stubfilter_amd64.go": "ptrace stub (ptrace platform only)",
    "runsc/specutils/seccomp/seccomp.go": "OCI seccomp profile for the application, enforced by the Sentry",
    "test/secbench/secbench.go": "benchmark",
    "runsc/gofer/fs/extension/extension.go": "gofer extension hook",
    "runsc/gofer/filter/config_cgo.go": "gofer cgo builds",
    "runsc/gofer/filter/config_profile.go": "gofer profiling",
    "runsc/gofer/filter/extra_filters.go": "gofer instrumentation",
    "runsc/gofer/filter/extra_filters_msan.go": "gofer instrumentation",
    "runsc/gofer/filter/extra_filters_race.go": "gofer instrumentation",
    "runsc/gofer/filter/extra_filters_race_amd64.go": "gofer instrumentation",
    "runsc/gofer/filter/extra_filters_race_arm64.go": "gofer instrumentation",
    "runsc/boot/filter/config/extra_filters.go": "empty instrumentation set",
    "runsc/boot/filter/config/config.go": "option plumbing, no rules",
    "runsc/boot/filter/config/extra_filters_race_amd64.go": "listed per arch",
    "runsc/boot/filter/config/extra_filters_race_arm64.go": "listed per arch",
    "runsc/gofer/fs/filter/config/config.go": "gofer option plumbing",
    "runsc/gofer/net/filter/config/config.go": "netgofer option plumbing",
    "pkg/seccomp/victim/seccomp_test_victim.go": "test program",
    "pkg/seccomp/victim/seccomp_test_victim_amd64.go": "test program",
    "pkg/seccomp/victim/seccomp_test_victim_arm64.go": "test program",
}

# The target configuration from docs/DESIGN.md, with systrap standing in for
# the nucleus platform: directfs off, netstack, image rootfs with an overlay,
# no proxies, no profiling, release build without cgo or sanitizers.
TARGET = {("sentry", "always"), ("sentry", "deny"), ("sentry", "systrap"),
          ("stub", "stub-process"), ("stub", "sysmsg-thread"), ("stub", "syscall-thread")}

# Arch-specific map keys that are not plain SYS_ constants.
SPECIAL_KEYS = {
    "archFstatAtSysNo()": "newfstatat",
    "_SYS_KVM_RETURN_TO_HOST": "kvm_return_to_host(-1)",
}

# Runtime values that appear in rules, as shown in the output. The per-scope
# entries rename function parameters.
ALIASES = {"$selfPIDVarName": "self_pid", "$sysmsgThreadPriorityVarName": "sysmsg_prio",
           "procSelfFD": "proc_self_fd", "^uintptr(0)": "-1", "stubStart": "stub_start",
           "$stubROMapLenVar": "stub_ro_len", "stubSysmsgStart": "sysmsg_start"}
SCOPE_ALIASES = {"controlServerFilters": {"fd": "control_fd"}, "selfPIDFilters": {"pid": "self_pid"}}

PURPOSE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gvisor_syscall_purposes.json")


def strip_comments(src):
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("//", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src.startswith("/*", i):
            j = src.find("*/", i + 2)
            i = n if j < 0 else j + 2
        elif c in "\"'`":
            j = i + 1
            while j < n and src[j] != c:
                j += 2 if (src[j] == "\\" and c != "`") else 1
            out.append(src[i:j + 1])
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def balanced(s, start):
    """Return the index just past the bracket that closes s[start]."""
    pairs = {"(": ")", "[": "]", "{": "}"}
    stack = []
    i = start
    while i < len(s):
        c = s[i]
        if c in "\"'`":
            j = s.find(c, i + 1)
            i = j + 1
            continue
        if c in pairs:
            stack.append(pairs[c])
        elif c in ")]}":
            if not stack or stack.pop() != c:
                raise ValueError(f"unbalanced at {i}")
            if not stack:
                return i + 1
        i += 1
    raise ValueError("unterminated bracket")


def split_top(s, sep=","):
    parts, depth, cur = [], 0, []
    for c in s:
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if c == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


def scope_text(src, name, path):
    if name is None:
        return src
    pat = re.compile(rf"^(?:func (?:\([^)]*\) )?{re.escape(name)}\b|var {re.escape(name)}\b)", re.M)
    m = pat.search(src)
    if not m:
        raise SystemExit(f"error: scope {name!r} not found in {path}")
    end = re.compile(r"^\}\)?\s*$", re.M).search(src, m.end())
    return src[m.start():end.end() if end else len(src)]


def norm_key(k):
    k = k.strip()
    if k in SPECIAL_KEYS:
        return SPECIAL_KEYS[k]
    m = re.fullmatch(r"(?:unix|linux|seccomp|syscall)\.SYS_([A-Z0-9_]+)", k)
    if m:
        return m.group(1).lower()
    return None


def short(x):
    x = re.sub(r"\s+", " ", x.strip())
    x = re.sub(r"\b(?:unix|linux|seccomp)\.", "", x)
    x = re.sub(r"\(\s+", "(", x)
    x = re.sub(r",?\s*\)", ")", x)
    x = re.sub(r"vars\.(?:GetUint64)?\(?\[?(\w+)\]?\)?", r"$\1", x)
    return x.replace(" | ", "|").strip().rstrip(",")


def render_arg(a, aliases):
    a = short(a)
    a = aliases.get(a, a)
    if a == "AnyValue{}":
        return "*"
    if a == "NonNegativeFD{}":
        return "fd>=0"
    m = re.fullmatch(r"(EqualTo|GreaterThan|BitsAllowlist|MaskedEqual)\((.*)\)", a)
    if not m:
        return a
    op, inner = m.group(1), m.group(2)
    if op == "EqualTo":
        return aliases.get(inner, inner)
    if op == "GreaterThan":
        return ">" + aliases.get(inner, inner)
    if op == "BitsAllowlist":
        return "only bits " + inner
    mask, val = split_top(inner)
    if mask == val:
        return "with " + mask
    if val == "0":
        return "without " + mask
    return f"&{mask}=={val}"


def render(rule, aliases=ALIASES):
    r = short(rule)
    if r in ("MatchAll{}", "PerArg{}"):
        return "any"
    m = re.fullmatch(r"Or\{(.*)\}", r, re.S)
    if m:
        return "; ".join(render(a, aliases) for a in split_top(m.group(1)))
    m = re.fullmatch(r"PerArg\{(.*)\}", r, re.S)
    if m:
        args = [render_arg(a, aliases) for a in split_top(m.group(1))]
        while args and args[-1] == "*":
            args.pop()
        return "(" + ", ".join(args) + ")" if args else "any"
    return "computed: " + r


def extract(text):
    """Yield (syscall, rule) pairs from one scope."""
    for m in re.finditer(r"map\[uintptr\](?:seccomp\.)?SyscallRule\{", text):
        body_end = balanced(text, m.end() - 1)
        for item in split_top(text[m.end():body_end - 1]):
            kv = split_top(item, ":")
            if len(kv) == 2 and norm_key(kv[0]):
                yield norm_key(kv[0]), kv[1]
    for m in re.finditer(r"\.(?:Set|Add)\(", text):
        end = balanced(text, m.end() - 1)
        args = split_top(text[m.end():end - 1])
        if len(args) == 2 and norm_key(args[0]):
            yield norm_key(args[0]), args[1]


def collect(root, arch):
    rows = {}  # (component, condition, syscall) -> {"rules": [...], "sources": set()}
    for path, scope, comp, cond in SOURCES:
        if "{arch}" not in path and re.search(r"_(amd64|arm64)\.go$", path) and not path.endswith(f"_{arch}.go"):
            continue
        p = path.replace("{arch}", arch)
        full = os.path.join(root, p)
        if not os.path.exists(full):
            raise SystemExit(f"error: {p} not found; update SOURCES")
        with open(full) as f:
            text = scope_text(strip_comments(f.read()), scope, p)
        found = False
        for sc, rule in extract(text):
            found = True
            row = rows.setdefault((comp, cond, sc), {"rules": [], "sources": set()})
            row["rules"].append(render(rule, {**ALIASES, **SCOPE_ALIASES.get(scope, {})}))
            row["sources"].add(p + (f":{scope}" if scope else ""))
        if not found and "{arch}" not in path:
            print(f"warning: no rules found in {p}:{scope}", file=sys.stderr)
    return rows


def unlisted(root):
    listed = {p.replace("{arch}", a) for p, *_ in SOURCES for a in ("amd64", "arm64")}
    out = subprocess.run(
        ["grep", "-rlE", r"seccomp\.(MakeSyscallRules|NewSyscallRules|SyscallRules)",
         "--include=*.go", "pkg", "runsc", "test"],
        cwd=root, capture_output=True, text=True).stdout.split()
    return sorted(p for p in out if not p.endswith("_test.go") and p not in listed and p not in UNLISTED_OK)


def load_purposes():
    try:
        with open(PURPOSE_FILE) as f:
            return json.load(f)
    except FileNotFoundError:
        return {}


def purpose(purposes, comp, cond, sc):
    for key in (f"{sc}@{comp}:{cond}", f"*@{comp}:{cond}", f"{sc}@{comp}", sc):
        if key in purposes:
            return purposes[key]
    return "(not annotated)"


def md_cell(s):
    return s.replace("|", "\\|")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("gvisor", help="path to a gVisor checkout")
    ap.add_argument("--arch", choices=("arm64", "amd64"), default="arm64")
    ap.add_argument("--component", choices=("sentry", "stub", "gofer"), default="sentry")
    ap.add_argument("--target", action="store_true", help="only the target configuration's rule sets")
    ap.add_argument("--format", choices=("md", "json", "names"), default="md")
    args = ap.parse_args()

    root = os.path.expanduser(args.gvisor)
    for p in unlisted(root):
        print(f"warning: {p} builds seccomp rules but is not in SOURCES", file=sys.stderr)
    rows = collect(root, args.arch)
    rows = {k: v for k, v in rows.items()
            if k[0] == args.component and (not args.target or (k[0], k[1]) in TARGET)}
    purposes = load_purposes()
    order = [c for _, _, comp, c in SOURCES if comp == args.component]
    keys = sorted(rows, key=lambda k: (k[2], order.index(k[1])))

    if args.format == "json":
        json.dump([{"syscall": sc, "component": comp, "condition": cond,
                    "args": "; ".join(rows[(comp, cond, sc)]["rules"]),
                    "sources": sorted(rows[(comp, cond, sc)]["sources"]),
                    "purpose": purpose(purposes, comp, cond, sc)}
                   for comp, cond, sc in keys], sys.stdout, indent=1)
        print()
        return
    if args.format == "names":
        for sc in sorted({k[2] for k in keys}):
            print(sc)
        return
    print("| Syscall | When | Allowed arguments | Used for |")
    print("|---|---|---|---|")
    for comp, cond, sc in keys:
        r = rows[(comp, cond, sc)]
        print(f"| `{sc}` | {cond} | {md_cell('; '.join(r['rules']))} | {md_cell(purpose(purposes, comp, cond, sc))} |")
    names = {k[2] for k in keys}
    print(f"\n{len(names)} distinct syscalls, {len(keys)} rows ({args.component}, {args.arch}"
          f"{', target' if args.target else ''}).")


if __name__ == "__main__":
    main()
