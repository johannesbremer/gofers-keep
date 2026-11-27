#!/usr/bin/env python3
"""Try containers from images that many people run: start each, have it do
what it is for, and say whether it did and how long it took.

    tools/images.py [NAME ...]

The images are Docker's own official images, unchanged, each by its digest
(`flake.nix`, the packages `image-NAME`); one is fetched from Docker's
registry when it is first asked for. Run inside `nix develop`, after
`cargo build --release` in keep/ and `gvisor/build.sh keep/target/tmp/gvisor`
(or with KEEP_KERNEL set to a container's kernel).

Nothing here reaches out: a container gets no network, or one port of this
machine's loopback, which is asked from here. What is printed is a table
for docs/IMAGES.md. The exit status is 0 if every check held.
"""
import contextlib
import hashlib
import os
import pathlib
import signal
import socket
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
KEEP = ROOT / "keep" / "target" / "release" / "keep"
KERNEL = os.environ.get("KEEP_KERNEL") or str(ROOT / "keep" / "target" / "tmp" / "gvisor" / "kernel")


def image(name: str) -> str:
    """The file of the image `name`, fetched if it is not there yet."""
    out = subprocess.run(
        ["nix", "build", f".#image-{name}", "--no-link", "--print-out-paths"],
        cwd=ROOT, capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(out.stderr.strip().splitlines()[-1])
    return out.stdout.strip()


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def run(name: str, command: list[str], options: tuple[str, ...] = (), limit: int = 180):
    """A container that runs one command: what it wrote, and the seconds."""
    file = image(name)
    start = time.monotonic()
    done = subprocess.run(
        [str(KEEP), "run", "--kernel", KERNEL, "--network", "none", *options, file, *command],
        capture_output=True, text=True, timeout=limit, stdin=subprocess.DEVNULL)
    seconds = time.monotonic() - start
    if done.returncode != 0:
        raise RuntimeError(f"status {done.returncode}: {(done.stderr or done.stdout).strip()[-200:]}")
    return done.stdout, seconds


class Serving:
    """A container that stays, to be asked things while it runs."""

    def __init__(self, name: str, options: tuple[str, ...] = (), command: tuple[str, ...] = ()):
        self.name = f"survey-{name}-{os.getpid()}"
        self.log = tempfile.TemporaryFile()
        file = image(name)
        self.start = time.monotonic()
        self.process = subprocess.Popen(
            [str(KEEP), "run", "--kernel", KERNEL, "--name", self.name, *options, file, *command],
            stdout=self.log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)

    def said(self) -> str:
        self.log.seek(0)
        return self.log.read().decode(errors="replace")

    def wait_for(self, ready, limit: int = 180) -> float:
        """Wait until `ready()` holds: the seconds since the start."""
        while time.monotonic() - self.start < limit:
            if self.process.poll() is not None:
                raise RuntimeError(f"ended with status {self.process.returncode}: {self.said().strip()[-300:]}")
            with contextlib.suppress(Exception):
                if ready():
                    return time.monotonic() - self.start
            time.sleep(0.1)
        raise RuntimeError(f"not ready after {limit} s: {self.said().strip()[-300:]}")

    def exec(self, *command: str, limit: int = 120) -> tuple[str, float]:
        """A second command in the container: what it wrote, and the seconds."""
        start = time.monotonic()
        done = subprocess.run([str(KEEP), "exec", self.name, *command],
                              capture_output=True, text=True, timeout=limit, stdin=subprocess.DEVNULL)
        if done.returncode != 0:
            raise RuntimeError(f"{command[0]}: status {done.returncode}: {(done.stderr or done.stdout).strip()[-200:]}")
        return done.stdout, time.monotonic() - start

    def __enter__(self):
        return self

    def __exit__(self, *_):
        if self.process.poll() is None:
            self.process.send_signal(signal.SIGTERM)
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
        self.log.close()


def expect(got: str, wanted: str) -> None:
    if wanted not in got:
        raise RuntimeError(f"no {wanted!r} in {got.strip()[-200:]!r}")


def fetch(port: int, path: str = "/") -> str:
    with urllib.request.urlopen(f"http://127.0.0.1:{port}{path}", timeout=5) as page:
        return page.read().decode(errors="replace")


# Each check gives rows of (what was done, seconds).

def ubuntu():
    out, s = run("ubuntu", ["bash", "-c", "echo $BASH_VERSION; . /etc/os-release; echo $NAME; ls /usr/bin | wc -l"])
    expect(out, "Ubuntu")
    yield "a shell script", s


def debian():
    out, s = run("debian", ["sh", "-c", "cat /etc/debian_version; dpkg -l | grep -c '^ii'"])
    expect(out, "12.")
    yield "a shell script that lists the packages", s


PYTHON = """
import hashlib, json, sqlite3, threading, zlib
db = sqlite3.connect(":memory:")
db.execute("create table t(i)")
db.executemany("insert into t values (?)", [(i,) for i in range(10000)])
total = db.execute("select sum(i) from t").fetchone()[0]
sums = []
threads = [threading.Thread(target=lambda n=n: sums.append(sum(range(n)))) for n in (1000, 2000)]
[t.start() for t in threads]; [t.join() for t in threads]
text = json.dumps({"total": total, "sums": sorted(sums)})
print(text, hashlib.sha256(text.encode()).hexdigest()[:16], zlib.crc32(text.encode()))
"""


def python():
    out, s = run("python", ["python", "-c", "print('hello')"])
    expect(out, "hello")
    yield "`print('hello')`", s
    out, s = run("python", ["python", "-c", PYTHON])
    expect(out, '{"total": 49995000, "sums": [499500, 1999000]} ')
    yield "sqlite, threads, json, sha256 and crc32 in one script", s
    out, s = run("python", ["python", "-c", "print(sum(i * i for i in range(1000000)))"])
    expect(out, "333332833333500000")
    yield "a loop of a million steps", s


NODE = """
const crypto = require('crypto');
let sum = 0;
for (let i = 0; i < 3000000; i++) sum += i % 7;
const text = JSON.stringify({sum, list: [3, 1, 2].sort(), root: Math.sqrt(2)});
console.log(text, crypto.createHash('sha256').update(text).digest('hex').slice(0, 16));
"""


def node():
    out, s = run("node", ["node", "-e", "console.log('hello')"])
    expect(out, "hello")
    yield "`console.log('hello')`", s
    out, s = run("node", ["node", "-e", NODE])
    expect(out, '{"sum":8999994,"list":[1,2,3],"root":1.4142135623730951} ')
    yield "a loop of three million steps, JSON and sha256", s


def web(name: str, wanted: str):
    port = free_port()
    with Serving(name, ("--publish", f"{port}:80")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: wanted in fetch(port))
        start = time.monotonic()
        for _ in range(100):
            expect(fetch(port), wanted)
        yield "100 requests for its page, one after another", time.monotonic() - start


def nginx():
    yield from web("nginx", "Welcome to nginx!")


def httpd():
    yield from web("httpd", "It works!")


def redis():
    with Serving("redis", ("--network", "none")) as server:
        yield "start, until it answers `redis-cli ping`", server.wait_for(lambda: "PONG" in server.exec("redis-cli", "ping")[0])
        expect(server.exec("redis-cli", "set", "greeting", "hello")[0], "OK")
        expect(server.exec("redis-cli", "get", "greeting")[0], "hello")
        out, s = server.exec("redis-cli", "eval",
                             "for i = 1, 100000 do redis.call('incr', 'n') end return redis.call('get', 'n')", "0")
        expect(out, "100000")
        yield "100000 increments in one script", s


def memcached():
    port = free_port()

    def ask(what: bytes) -> bytes:
        with socket.create_connection(("127.0.0.1", port), timeout=5) as s:
            s.sendall(what)
            return s.recv(4096)

    with Serving("memcached", ("--publish", f"{port}:11211")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: b"VERSION" in ask(b"version\r\n"))
        start = time.monotonic()
        for i in range(100):
            if ask(f"set k{i} 0 0 5\r\nhello\r\nget k{i}\r\n".encode()) != f"STORED\r\nVALUE k{i} 0 5\r\nhello\r\nEND\r\n".encode():
                raise RuntimeError("a value did not come back as it was stored")
        yield "100 values stored and read back", time.monotonic() - start


SQL = "create table t(i int); insert into t select {series}; select sum(i), count(*) from t"


def postgres():
    with Serving("postgres", ("--network", "none", "--env", "POSTGRES_PASSWORD=secret")) as server:
        # It starts twice: once to set the database up, and then for good.
        yield "start, with a new database set up", server.wait_for(
            lambda: server.said().count("database system is ready to accept connections") >= 2)
        out, s = server.exec("psql", "-U", "postgres", "-c",
                             SQL.format(series="generate_series(1, 100000)"))
        expect(out, "5000050000 | 100000")
        yield "a table of 100000 rows made and summed", s


def mariadb():
    # It reserves 128 GiB of address space for its buffer pool if it is not
    # told otherwise. A process here has 4 GiB.
    with Serving("mariadb", ("--network", "none", "--env", "MARIADB_ROOT_PASSWORD=secret"),
                 ("--innodb-buffer-pool-size-max=128m",)) as server:
        yield "start, with a new database set up", server.wait_for(
            lambda: server.said().count("ready for connections") >= 2)
        out, s = server.exec("mariadb", "-uroot", "-psecret", "-e",
                             "create database d; use d; " + SQL.format(series="seq from seq_1_to_100000"))
        expect(out, "5000050000\t100000")
        yield "a table of 100000 rows made and summed", s


def perl():
    out, s = run("perl", ["perl", "-e",
                          "my %h; $h{$_ % 97} += $_ for 1..200000; my $s = 0; $s += $h{$_} for keys %h; "
                          "printf qq(%d %.4f %s\\n), $s, sqrt(2), join(q(,), sort { $a <=> $b } (5, 3, 9, 1));"])
    expect(out, "20000100000 1.4142 1,3,5,9")
    yield "a hash of 200000 sums, sqrt and sort", s


def ruby():
    out, s = run("ruby", ["ruby", "-e",
                          "h = Hash.new(0); (1..200000).each { |i| h[i % 97] += i }; "
                          "puts [h.values.sum, Math.sqrt(2).round(4), [5, 3, 9, 1].sort].inspect"])
    expect(out, "[20000100000, 1.4142, [1, 3, 5, 9]]")
    yield "a hash of 200000 sums, sqrt and sort", s


def php():
    out, s = run("php", ["php", "-r",
                         "$a = []; for ($i = 0; $i < 200000; $i++) { $a[$i % 97] = ($a[$i % 97] ?? 0) + $i; } "
                         "echo array_sum($a), ' ', round(sqrt(2), 4), ' ', json_encode(['k' => [1, 2, 3]]), ' ', "
                         "substr(hash('sha256', 'x'), 0, 16), PHP_EOL;"])
    expect(out, '19999900000 1.4142 {"k":[1,2,3]} 2d711642b726b044')
    yield "an array of 200000 sums, json and sha256", s


def java():
    # The JVM puts the classes' data at addresses it can reach with 32-bit
    # offsets, and finds no room for it within the 4 GiB of a process:
    # without compressed class pointers it needs none.
    options = ("--env", "JAVA_TOOL_OPTIONS=-XX:-UseCompressedClassPointers")
    out, s = run("java", ["java", "-version"], options)
    yield "`java -version`", s
    out, s = run("java", ["sh", "-c",
                          "keytool -genkeypair -alias a -keyalg EC -groupname secp256r1 -dname CN=box "
                          "-validity 30 -keystore /tmp/k.p12 -storepass secret12 -keypass secret12 2>&1 && "
                          "keytool -list -keystore /tmp/k.p12 -storepass secret12 2>&1"], options)
    expect(out, "PrivateKeyEntry")
    yield "a key pair of elliptic curves and its certificate, made and listed", s


GO = 'package main\nimport ("crypto/sha256"; "fmt"; "sort")\nfunc main() { s := []int{5, 3, 9, 1}; ' \
     'sort.Ints(s); fmt.Println(6*7, s, fmt.Sprintf("%%x", sha256.Sum256([]byte("x")))[:16]) }\n'


def golang():
    out, s = run("golang", ["sh", "-c", f"cd /tmp && printf '{GO}' > m.go && go run m.go"])
    expect(out, "42 [1 3 5 9] 2d711642b726b044")
    yield "a program compiled with its libraries, from nothing, and run", s


def caddy():
    yield from web("caddy", "Caddy works!")


def registry():
    port = free_port()
    blob = bytes(range(256)) * 64
    digest = "sha256:" + hashlib.sha256(blob).hexdigest()

    def ask(method: str, path: str, body: bytes | None = None):
        # The registry wants a length for every body, and a type for a blob.
        headers = {"Content-Type": "application/octet-stream"} if body else {}
        request = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=body,
                                         method=method, headers=headers)
        with urllib.request.urlopen(request, timeout=5) as answer:
            return answer.status, answer.headers, answer.read()

    with Serving("registry", ("--publish", f"{port}:5000")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: ask("GET", "/v2/")[0] == 200)
        start = time.monotonic()
        status, headers, _ = ask("POST", "/v2/survey/blobs/uploads/", b"")
        location = urllib.parse.urlsplit(headers["Location"])
        upload = f"{location.path}?{location.query}&digest={digest}"
        if ask("PUT", upload, blob)[0] != 201 or ask("GET", f"/v2/survey/blobs/{digest}")[2] != blob:
            raise RuntimeError("the blob did not come back as it was stored")
        yield "a blob of 16 KiB stored and read back", time.monotonic() - start


def mongo():
    def shell(script: str):
        return server.exec("mongosh", "--quiet", "--eval", script)

    with Serving("mongo", ("--network", "none")) as server:
        yield "start, until it answers `mongosh`", server.wait_for(
            lambda: shell("db.runCommand({ping: 1}).ok")[0].strip() == "1")
        out, s = shell("db.t.insertMany(Array.from({length: 100000}, (_, i) => ({i: i + 1}))); "
                       "const r = db.t.aggregate([{$group: {_id: null, s: {$sum: '$i'}, n: {$sum: 1}}}])"
                       ".toArray()[0]; print(String(r.s), r.n)")
        expect(out, "5000050000 100000")
        yield "100000 documents stored and summed", s


HAPROXY = """defaults
  mode http
  timeout client 5s
  timeout connect 5s
  timeout server 5s
frontend web
  bind :8080
  http-request return status 200 content-type text/plain string "haproxy works"
"""


def haproxy():
    port = free_port()
    config = f"printf '{HAPROXY}' > /tmp/h.cfg && exec haproxy -f /tmp/h.cfg"
    with Serving("haproxy", ("--publish", f"{port}:8080"), ("sh", "-c", config)) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "haproxy works" in fetch(port))
        start = time.monotonic()
        for _ in range(100):
            expect(fetch(port), "haproxy works")
        yield "100 requests, one after another", time.monotonic() - start


def mosquitto():
    with Serving("mosquitto", ("--network", "none")) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: "mosquitto" in server.said())
        out, s = server.exec("sh", "-c", "mosquitto_sub -t t -C 1 -W 20 & sleep 1; "
                             "mosquitto_pub -t t -m 'a message'; wait")
        expect(out, "a message")
        yield "a message published and received", s


def nats():
    port = free_port()

    def talk() -> bytes:
        with socket.create_connection(("127.0.0.1", port), timeout=5) as s:
            got = b""
            s.sendall(b"CONNECT {}\r\nSUB t 1\r\nPUB t 9\r\na message\r\nPING\r\n")
            while b"PONG" not in got:
                more = s.recv(4096)
                if not more:
                    break
                got += more
            return got

    with Serving("nats", ("--publish", f"{port}:4222")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: b"MSG t 1 9" in talk())
        start = time.monotonic()
        for _ in range(100):
            if b"MSG t 1 9\r\na message" not in talk():
                raise RuntimeError("a message did not come back")
        yield "100 connections, each with a message to itself", time.monotonic() - start


def traefik():
    port = free_port()
    with Serving("traefik", ("--publish", f"{port}:8082"),
                 ("traefik", "--ping=true", "--entrypoints.ping.address=:8082",
                  "--ping.entrypoint=ping")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "OK" in fetch(port, "/ping"))


def tomcat():
    port = free_port()
    options = ("--publish", f"{port}:8080", "--env", "JAVA_TOOL_OPTIONS=-XX:-UseCompressedClassPointers")
    page = "mkdir -p webapps/ROOT && echo 'Tomcat works' > webapps/ROOT/index.html && exec catalina.sh run"
    with Serving("tomcat", options, ("sh", "-c", page)) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "Tomcat works" in fetch(port))
        start = time.monotonic()
        for _ in range(100):
            expect(fetch(port), "Tomcat works")
        yield "100 requests for its page, one after another", time.monotonic() - start


def rabbitmq():
    with Serving("rabbitmq", ("--network", "none")) as server:
        yield "start, until it answers `rabbitmq-diagnostics ping`", server.wait_for(
            lambda: "succeeded" in server.exec("rabbitmq-diagnostics", "ping")[0], limit=300)


CHECKS = [ubuntu, debian, nginx, httpd, redis, memcached, postgres, mariadb, python, node,
          perl, ruby, php, java, golang, caddy, registry, mongo, haproxy, mosquitto, nats, traefik,
          tomcat, rabbitmq]


def main() -> int:
    wanted = sys.argv[1:]
    failed = 0
    print("| Image | What it did | Seconds |")
    print("|---|---|---|")
    for check in CHECKS:
        name = check.__name__
        if wanted and name not in wanted:
            continue
        try:
            for what, seconds in check():
                print(f"| `{name}` | {what} | {seconds:.2f} |")
                sys.stdout.flush()
        except Exception as error:  # A check that fails is a row of the table.
            failed += 1
            print(f"| `{name}` | **failed**: {' '.join(str(error).split())[:300]} | |")
            sys.stdout.flush()
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
