#!/usr/bin/env python3
"""Try containers from images that many people run: start each, have it do
what it is for, and say whether it did and how long it took.

    tools/images.py [--fetch DIRECTORY] [NAME ...]

The images are Docker's own official images, unchanged, each by its digest
(`tools/images.json`); one is fetched from Docker's registry when it is
first asked for, by Nix (`nix build .#image-NAME`). Run inside `nix
develop`, after `cargo build --release` in keep/ and `gvisor/build.sh
keep/target/tmp/gvisor` (or with KEEP_KERNEL set to a container's kernel).

With `--fetch` nothing of Nix is needed, as in CI on the three systems:
`tools/fetch_image.py` fetches each image into DIRECTORY, a few ahead of
the checks, and each is taken away after its check. KEEP_SLOW=N gives
every check N times the time before it is given up, for a slow machine.

Nothing here reaches out: a container gets no network, or one port of this
machine's loopback, which is asked from here. What is printed is a table
for docs/IMAGES.md. The exit status is 0 if every check held.
"""
import contextlib
import hashlib
import json
import os
import pathlib
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
WINDOWS = os.name == "nt"
KEEP = ROOT / "keep" / "target" / "release" / ("keep.exe" if WINDOWS else "keep")
KERNEL = os.environ.get("KEEP_KERNEL") or str(ROOT / "keep" / "target" / "tmp" / "gvisor" / "kernel")
SLOW = float(os.environ.get("KEEP_SLOW", "1"))
# What a container writes is read as UTF-8 on every system.
TEXT = {"text": True, "encoding": "utf-8", "errors": "replace"}


class Fetched:
    """The images `names`, fetched without Nix into a directory: three at
    a time, in their order, and no more than four that are not taken away
    yet. The large ones are a gigabyte and more."""

    def __init__(self, directory: pathlib.Path, names: list[str]):
        import concurrent.futures
        directory.mkdir(parents=True, exist_ok=True)
        self.directory = directory
        self.files = {name: concurrent.futures.Future() for name in names}
        self.names = iter(names)
        self.next = threading.Lock()
        self.room = threading.Semaphore(4)
        for _ in range(3):
            threading.Thread(target=self.work, daemon=True).start()

    def work(self) -> None:
        import fetch_image
        while True:
            with self.next:
                name = next(self.names, None)
                if name is None:
                    return
                self.room.acquire()
            out = self.directory / f"{name}.tar"
            try:
                fetch_image.fetch(name, out)
                self.files[name].set_result(str(out))
            except Exception as error:
                self.files[name].set_exception(RuntimeError(f"not fetched: {error}"))

    def file(self, name: str) -> str:
        return self.files[name].result()

    def done(self, name: str) -> None:
        (self.directory / f"{name}.tar").unlink(missing_ok=True)
        self.room.release()


FETCHED: Fetched | None = None


def image(name: str) -> str:
    """The file of the image `name`, fetched if it is not there yet."""
    if FETCHED:
        return FETCHED.file(name)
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
        capture_output=True, **TEXT, timeout=limit * SLOW, stdin=subprocess.DEVNULL)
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
        # On Windows what asks `keep` to end is sent to a group of
        # processes: `keep` is one of its own, or this tool would end too.
        self.process = subprocess.Popen(
            [str(KEEP), "run", "--kernel", KERNEL, "--name", self.name, *options, file, *command],
            stdout=self.log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
            creationflags=subprocess.CREATE_NEW_PROCESS_GROUP if WINDOWS else 0)

    def said(self) -> str:
        self.log.seek(0)
        return self.log.read().decode(errors="replace")

    def wait_for(self, ready, limit: int = 180) -> float:
        """Wait until `ready()` holds: the seconds since the start."""
        limit *= SLOW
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
                              capture_output=True, **TEXT, timeout=limit * SLOW, stdin=subprocess.DEVNULL)
        if done.returncode != 0:
            raise RuntimeError(f"{command[0]}: status {done.returncode}: {(done.stderr or done.stdout).strip()[-200:]}")
        return done.stdout, time.monotonic() - start

    def __enter__(self):
        return self

    def __exit__(self, *_):
        if self.process.poll() is None:
            try:
                self.process.send_signal(signal.CTRL_BREAK_EVENT if WINDOWS else signal.SIGTERM)
                self.process.wait(timeout=30 * SLOW)
            except (OSError, subprocess.TimeoutExpired):
                self.process.kill()
                self.process.wait()
        self.log.close()


def expect(got: str, wanted: str) -> None:
    if wanted not in got:
        raise RuntimeError(f"no {wanted!r} in {got.strip()[-200:]!r}")


def fetch(port: int, path: str = "/") -> str:
    with urllib.request.urlopen(f"http://127.0.0.1:{port}{path}", timeout=5 * SLOW) as page:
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


def python(name: str = "python"):
    out, s = run(name, ["python", "-c", "print('hello')"])
    expect(out, "hello")
    yield "`print('hello')`", s
    out, s = run(name, ["python", "-c", PYTHON])
    expect(out, '{"total": 49995000, "sums": [499500, 1999000]} ')
    yield "sqlite, threads, json, sha256 and crc32 in one script", s
    out, s = run(name, ["python", "-c", "print(sum(i * i for i in range(1000000)))"])
    expect(out, "333332833333500000")
    yield "a loop of a million steps", s


NODE = """
const crypto = require('crypto');
let sum = 0;
for (let i = 0; i < 3000000; i++) sum += i % 7;
const text = JSON.stringify({sum, list: [3, 1, 2].sort(), root: Math.sqrt(2)});
console.log(text, crypto.createHash('sha256').update(text).digest('hex').slice(0, 16));
"""


def node(name: str = "node"):
    out, s = run(name, ["node", "-e", "console.log('hello')"])
    expect(out, "hello")
    yield "`console.log('hello')`", s
    out, s = run(name, ["node", "-e", NODE])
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


def redis(name: str = "redis"):
    with Serving(name, ("--network", "none")) as server:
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
        with socket.create_connection(("127.0.0.1", port), timeout=5 * SLOW) as s:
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


def postgres(name: str = "postgres"):
    with Serving(name, ("--network", "none", "--env", "POSTGRES_PASSWORD=secret")) as server:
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
        with urllib.request.urlopen(request, timeout=5 * SLOW) as answer:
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
        with socket.create_connection(("127.0.0.1", port), timeout=5 * SLOW) as s:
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


JAVA = ("--env", "JAVA_TOOL_OPTIONS=-XX:-UseCompressedClassPointers")
# The container's kernel has pages of 64 KiB, and the JVM wants room for
# five of them on each thread's stack: more than the 256 KiB some images
# ask for.
STACK = "-Xss1m"


def ask_json(port: int, path: str, method: str = "GET", body=None, headers=None, limit: int = 120):
    """A request with a body of JSON, if any: the answer, read as JSON."""
    import json
    data = None if body is None else json.dumps(body).encode()
    request = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data, method=method,
                                     headers={"Content-Type": "application/json", **(headers or {})})
    with urllib.request.urlopen(request, timeout=limit) as answer:
        return json.loads(answer.read() or b"null")


def influxdb():
    port = free_port()
    with Serving("influxdb", ("--publish", f"{port}:8086")) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: ask_json(port, "/health")["status"] == "pass")


def couchdb():
    port = free_port()
    auth = {"Authorization": "Basic " + __import__("base64").b64encode(b"admin:secret").decode()}
    with Serving("couchdb", ("--publish", f"{port}:5984", "--env", "COUCHDB_USER=admin",
                             "--env", "COUCHDB_PASSWORD=secret")) as server:
        # It answers before the admin can log in: it makes the hash of the
        # password (PBKDF2, 600000 rounds) after it has started.
        yield "start, until the admin can log in", server.wait_for(
            lambda: ask_json(port, "/_session", headers=auth)["userCtx"]["name"] == "admin")
        start = time.monotonic()
        ask_json(port, "/survey", "PUT", headers=auth)
        for i in range(100):
            ask_json(port, f"/survey/d{i}", "PUT", {"i": i}, auth)
        if ask_json(port, "/survey/d42", headers=auth)["i"] != 42:
            raise RuntimeError("a document did not come back as it was stored")
        yield "100 documents stored, one read back", time.monotonic() - start


def zookeeper():
    port = free_port()

    def ask(word: bytes) -> bytes:
        with socket.create_connection(("127.0.0.1", port), timeout=5 * SLOW) as s:
            s.sendall(word)
            return s.recv(4096)

    with Serving("zookeeper", ("--publish", f"{port}:2181", "--env", "ZOO_4LW_COMMANDS_WHITELIST=ruok,srvr",
                               *JAVA)) as server:
        yield "start, until it answers `ruok`", server.wait_for(lambda: ask(b"ruok") == b"imok")
        out, s = server.exec("zkCli.sh", "-server", "127.0.0.1:2181", "create", "/survey", "a value")
        out, s2 = server.exec("zkCli.sh", "-server", "127.0.0.1:2181", "get", "/survey")
        expect(out, "a value")
        yield "a node made and read with `zkCli.sh`, twice started", s + s2


def solr():
    port = free_port()
    with Serving("solr", ("--publish", f"{port}:8983", "--env", f"SOLR_JAVA_STACK_SIZE={STACK}", *JAVA)) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: "solr_home" in fetch(port, "/solr/admin/info/system?wt=json"), limit=300)


def neo4j():
    port = free_port()
    with Serving("neo4j", ("--publish", f"{port}:7474", "--env", "NEO4J_AUTH=none", *JAVA)) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: "neo4j_version" in fetch(port), limit=300)
        start = time.monotonic()
        query = {"statements": [{"statement": "UNWIND range(1, 1000) AS i CREATE (:N {i: i}) "
                                              "WITH count(*) AS made MATCH (n:N) RETURN sum(n.i)"}]}
        got = ask_json(port, "/db/neo4j/tx/commit", "POST", query)
        if got["results"][0]["data"][0]["row"][0] != 500500:
            raise RuntimeError(f"the query gave {got}")
        yield "1000 nodes made and summed in Cypher", time.monotonic() - start


VARNISH = 'vcl 4.1; backend default none; sub vcl_recv { return (synth(200)); } ' \
          'sub vcl_synth { set resp.body = "varnish works"; return (deliver); }'


def varnish():
    port = free_port()
    config = f"printf '{VARNISH}' > /tmp/v.vcl && exec varnishd -F -f /tmp/v.vcl -a :8080 -s malloc,32m"
    with Serving("varnish", ("--publish", f"{port}:8080"), ("sh", "-c", config)) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "varnish works" in fetch(port))
        start = time.monotonic()
        for _ in range(100):
            expect(fetch(port), "varnish works")
        yield "100 requests, one after another", time.monotonic() - start


def wordpress():
    # Without a configuration WordPress sends every page to its set-up: its
    # own code, through Apache and PHP.
    port = free_port()

    def page() -> str:
        try:
            return fetch(port)
        except urllib.error.HTTPError as answer:
            return answer.read().decode(errors="replace")

    with Serving("wordpress", ("--publish", f"{port}:80")) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: "Setup Configuration File" in page())


def cassandra():
    # Without a network it finds no address for its own name, as in
    # Docker: it gets one port of the loopback.
    port = free_port()
    with Serving("cassandra", ("--publish", f"{port}:9042", "--env", "MAX_HEAP_SIZE=512m",
                               "--env", "HEAP_NEWSIZE=128m", "--env", f"JVM_EXTRA_OPTS={STACK}",
                               *JAVA)) as server:
        yield "start, until it listens for CQL", server.wait_for(
            lambda: "Starting listening for CQL clients" in server.said(), limit=300)
        out, s = server.exec("cqlsh", "-e", "select release_version from system.local")
        expect(out, "5.0")
        yield "a query with `cqlsh`", s


def elasticsearch():
    port = free_port()
    options = ("--publish", f"{port}:9200", "--env", "discovery.type=single-node",
               "--env", "xpack.security.enabled=false", "--env", "ES_JAVA_OPTS=-Xms512m -Xmx512m", *JAVA)
    with Serving("elasticsearch", options) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: ask_json(port, "/_cluster/health")["status"] in ("green", "yellow"), limit=300)
        start = time.monotonic()
        for i in range(100):
            ask_json(port, f"/survey/_doc/{i}", "PUT", {"i": i})
        ask_json(port, "/survey/_refresh", "POST")
        got = ask_json(port, "/survey/_search", "POST", {"size": 0, "aggs": {"s": {"sum": {"field": "i"}}}})
        if got["aggregations"]["s"]["value"] != 4950:
            raise RuntimeError(f"the sum was {got}")
        yield "100 documents indexed and summed", time.monotonic() - start



def ghost():
    # In development it keeps its content in SQLite, without a database
    # server.
    port = free_port()
    with Serving("ghost", ("--publish", f"{port}:2368", "--env", "NODE_ENV=development")) as server:
        yield "start, until it answers on its port", server.wait_for(
            lambda: "Ghost" in fetch(port), limit=300)


def adminer():
    port = free_port()
    with Serving("adminer", ("--publish", f"{port}:8080")) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "Adminer" in fetch(port))


RUST = 'fn main() { let mut v = vec![5, 3, 9, 1]; v.sort(); let s: u64 = (1..=100000u64).sum(); ' \
       'println!("{} {:?} {}", 6 * 7, v, s); }\n'


def rust():
    out, s = run("rust", ["sh", "-c", f"cd /tmp && printf '{RUST}' > m.rs && rustc -O m.rs && ./m"])
    expect(out, "42 [1, 3, 5, 9] 5000050000")
    yield "a program compiled with optimisations and run", s


C = '#include <stdio.h>\n#include <math.h>\nint main(void) { double s = 0; for (int i = 1; i <= 100000; i++) ' \
    's += 1.0 / ((double)i * i); printf("%%d %%.6f\\\\n", 6 * 7, sqrt(6 * s)); return 0; }\n'


def gcc():
    out, s = run("gcc", ["sh", "-c", f"cd /tmp && printf '{C}' > m.c && gcc -O2 m.c -o m -lm && ./m"])
    expect(out, "42 3.141583")
    yield "a program compiled with optimisations and run", s


# More of them: other systems' files, other languages, programs that write
# their own machine code as they run, and the same servers built against
# another C library (Alpine's).

def system(name: str, wanted: str, packages: str):
    out, s = run(name, ["sh", "-c", f". /etc/os-release; echo $NAME; {packages} | wc -l"])
    expect(out, wanted)
    if int(out.split()[-1]) < 10:
        raise RuntimeError(f"no list of packages in {out!r}")
    yield "a shell script that lists the packages", s


def alpine():
    yield from system("alpine", "Alpine Linux", "apk info")


def amazonlinux():
    yield from system("amazonlinux", "Amazon Linux", "rpm -qa")


def fedora():
    yield from system("fedora", "Fedora Linux", "rpm -qa")


def rockylinux():
    yield from system("rockylinux", "Rocky Linux", "rpm -qa")


def almalinux():
    yield from system("almalinux", "AlmaLinux", "rpm -qa")


def busybox():
    out, s = run("busybox", ["sh", "-c", "busybox | head -1; seq 1 100000 | awk '{s += $1} END {print s}'"])
    expect(out, "BusyBox v1.37")
    expect(out, "5000050000")
    yield "a shell script with `seq` and `awk`", s


def bash():
    out, s = run("bash", ["bash", "-c", "a=(5 3 9 1); s=0; for ((i = 1; i <= 100000; i++)); do ((s += i)); done; "
                          "echo $s $(printf '%s\\n' \"${a[@]}\" | sort -n | tr '\\n' ' ') ${BASH_VERSINFO[0]}"])
    expect(out, "5000050000 1 3 5 9 5")
    yield "a loop of 100000 steps and an array", s


def mysql():
    with Serving("mysql", ("--network", "none", "--env", "MYSQL_ROOT_PASSWORD=secret")) as server:
        # It starts twice: once to set the database up, and then for good,
        # at its port.
        yield "start, with a new database set up", server.wait_for(
            lambda: "port: 3306" in server.said(), limit=300)
        out, s = server.exec(
            "mysql", "-uroot", "-psecret", "-e",
            "set session cte_max_recursion_depth = 200000; create database d; use d; create table t(i int); "
            "insert into t with recursive s(i) as (select 1 union all select i + 1 from s where i < 100000) "
            "select i from s; select sum(i), count(*) from t")
        expect(out, "5000050000\t100000")
        yield "a table of 100000 rows made and summed", s


def maven():
    out, s = run("maven", ["mvn", "-version"], JAVA)
    expect(out, "Apache Maven 3.9")
    yield "`mvn -version`", s


def gradle():
    out, s = run("gradle", ["gradle", "--version"], JAVA)
    expect(out, "Gradle 8")
    yield "`gradle --version`", s


def amazoncorretto():
    out, s = run("amazoncorretto", ["sh", "-c", "java -XshowSettings:properties -version 2>&1"], JAVA)
    expect(out, "java.vendor = Amazon.com Inc.")
    yield "`java -version`", s


def clojure():
    out, s = run("clojure", ["clojure", "-M", "-e", "(println (reduce + (range 1 100001)))"], JAVA)
    expect(out, "5000050000")
    yield "100000 numbers summed", s


def groovy():
    out, s = run("groovy", ["groovy", "-e", "println((1L..100000L).sum())"], JAVA)
    expect(out, "5000050000")
    yield "100000 numbers summed", s


def erlang():
    out, s = run("erlang", ["erl", "-noshell", "-eval",
                            'io:format("~p ~p~n", [lists:sum(lists:seq(1, 100000)), lists:sort([5, 3, 9, 1])]), halt().'])
    expect(out, "5000050000 [1,3,5,9]")
    yield "100000 numbers summed and a list sorted", s


def elixir():
    out, s = run("elixir", ["elixir", "-e", "IO.inspect({Enum.sum(1..100000), Enum.sort([5, 3, 9, 1])})"])
    expect(out, "{5000050000, [1, 3, 5, 9]}")
    yield "100000 numbers summed and a list sorted", s


def julia():
    out, s = run("julia", ["julia", "-e", "println(sum(i^2 for i in 1:1000), ' ', sort([5, 3, 9, 1]), ' ', sqrt(2))"])
    expect(out, "333833500 [1, 3, 5, 9] 1.4142135623730951")
    yield "a sum of squares, a sort and a root, compiled as it runs", s


def pypy():
    out, s = run("pypy", ["pypy3", "-c", "print(sum(i * i for i in range(3000000)))"])
    expect(out, "8999995500000500000")
    yield "a loop of three million steps, compiled as it runs", s


def dart():
    program = "void main() { var s = 0; for (var i = 1; i <= 3000000; i++) { s += i % 7; } print(s); }"
    out, s = run("dart", ["sh", "-c", f"cd /tmp && printf '%s' '{program}' > m.dart && dart run m.dart"])
    expect(out, "8999997")
    yield "a loop of three million steps, compiled as it runs", s


def r_base():
    out, s = run("r_base", ["Rscript", "-e",
                            "cat(format(sum(as.numeric(1:100000)), scientific = FALSE), sort(c(5, 3, 9, 1)), "
                            "round(sqrt(2), 4))"])
    expect(out, "5000050000 1 3 5 9 1.4142")
    yield "100000 numbers summed, a sort and a root", s


def composer():
    out, s = run("composer", ["composer", "--version"])
    expect(out, "Composer version 2")
    yield "`composer --version`", s


def telegraf():
    out, s = run("telegraf", ["telegraf", "--version"])
    expect(out, "Telegraf 1.32")
    yield "`telegraf --version`", s


def site(name: str, port_in: int, wanted: str, options: tuple[str, ...] = (), limit: int = 300):
    """A web application that answers with its own page, or with the page
    it sends everyone to before it is set up."""
    port = free_port()

    def page() -> str:
        try:
            return fetch(port)
        except urllib.error.HTTPError as answer:
            return answer.read().decode(errors="replace")

    with Serving(name, ("--publish", f"{port}:{port_in}", *options)) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: wanted in page(), limit=limit)


@contextlib.contextmanager
def exact_directory():
    """A new directory of this machine that tells apart names that differ
    in case only, as a file system of Linux does."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("KEEP_VOLUMES")) as made:
        if WINDOWS:
            subprocess.run(["fsutil.exe", "file", "setCaseSensitiveInfo", made, "enable"], check=True,
                           capture_output=True)
            yield made
        elif sys.platform == "darwin":
            # A Mac's own file system does not, as it comes: a disk image
            # with one that does, which takes no rights to make.
            image, at = os.path.join(made, "exact.sparseimage"), os.path.join(made, "at")
            os.mkdir(at)
            subprocess.run(["hdiutil", "create", "-quiet", "-size", "4g", "-fs", "Case-sensitive APFS",
                            "-volname", "keep-survey", "-type", "SPARSE", image], check=True)
            subprocess.run(["hdiutil", "attach", "-quiet", "-nobrowse", "-mountpoint", at, image], check=True)
            try:
                inside = os.path.join(at, "kept")
                os.mkdir(inside)
                yield inside
            finally:
                for _ in range(10):
                    if subprocess.run(["hdiutil", "detach", "-quiet", at]).returncode == 0:
                        break
                    time.sleep(1)
                else:
                    subprocess.run(["hdiutil", "detach", "-quiet", "-force", at])
        else:
            yield made


def nextcloud():
    # It copies itself to where its files are to be kept, some 25000
    # files. What a container writes is in memory, where every file takes
    # 64 KiB at least and the container's kernel has room for 2.6 GB; so
    # the place is a directory of this machine, as it is a volume in
    # Docker. It looks for its classes under names in small letters, and
    # is wrong about them where such a name finds the file with capitals.
    with exact_directory() as kept:
        yield from site("nextcloud", 80, "Nextcloud", ("--volume", f"{kept}:/var/www/html"), limit=600)


def drupal():
    yield from site("drupal", 80, "Drupal")


def redmine():
    yield from site("redmine", 3000, "Redmine")


def matomo():
    yield from site("matomo", 80, "Matomo")


def kong():
    # Without a database, and with no routes: it says so for every path.
    # It keeps its configuration in a file that it maps into memory, and
    # reserves 2 GiB of address space for it if it is not told otherwise.
    # A process here has 4 GiB in all.
    yield from site("kong", 8000, "no Route matched",
                    ("--env", "KONG_DATABASE=off", "--env", "KONG_LMDB_MAP_SIZE=128m"))


def nginx_alpine():
    yield from web("nginx_alpine", "Welcome to nginx!")


def redis_alpine():
    yield from redis("redis_alpine")


def postgres_alpine():
    yield from postgres("postgres_alpine")


def python_alpine():
    yield from python("python_alpine")


def node_alpine():
    yield from node("node_alpine")


def oraclelinux():
    yield from system("oraclelinux", "Oracle Linux", "rpm -qa")


def photon():
    # It has no `rpm`: its own tool reads the same list.
    yield from system("photon", "Photon", "tdnf list installed")


def php_apache():
    port = free_port()
    page = "echo '<?php echo \"php-\" . (6 * 7);' > /var/www/html/index.php && exec apache2-foreground"
    with Serving("php_apache", ("--publish", f"{port}:80"), ("sh", "-c", page)) as server:
        yield "start, until it answers on its port", server.wait_for(lambda: "php-42" in fetch(port))
        start = time.monotonic()
        for _ in range(100):
            expect(fetch(port), "php-42")
        yield "100 requests for a page that PHP makes, one after another", time.monotonic() - start


def phpmyadmin():
    yield from site("phpmyadmin", 80, "phpMyAdmin")


def mediawiki():
    yield from site("mediawiki", 80, "MediaWiki")


def jetty():
    # No application: it says so for every path, and who it is.
    yield from site("jetty", 8080, "Jetty", JAVA)


def tomee():
    yield from site("tomee", 8080, "TomEE", JAVA)


def sapmachine():
    out, s = run("sapmachine", ["sh", "-c", "java -XshowSettings:properties -version 2>&1"], JAVA)
    expect(out, "java.vendor = SAP SE")
    yield "`java -version`", s


def jruby():
    out, s = run("jruby", ["jruby", "-e", "puts (1..100000).sum; p [5, 3, 9, 1].sort"], JAVA)
    expect(out, "5000050000\n[1, 3, 5, 9]")
    yield "100000 numbers summed and a list sorted", s


def swipl():
    out, s = run("swipl", ["swipl", "-g", "numlist(1, 100000, L), sum_list(L, S), msort([5, 3, 9, 1], M), "
                           "print(S-M), nl", "-t", "halt"])
    expect(out, "5000050000-[1,3,5,9]")
    yield "100000 numbers summed and a list sorted", s


def rakudo():
    out, s = run("rakudo", ["raku", "-e", "say [+] 1..100000; say (5, 3, 9, 1).sort"])
    expect(out, "5000050000\n(1 3 5 9)")
    yield "100000 numbers summed and a list sorted", s


def hylang():
    out, s = run("hylang", ["hy", "-c", "(print (sum (range 100001)) (sorted [5 3 9 1]))"])
    expect(out, "5000050000 [1, 3, 5, 9]")
    yield "100000 numbers summed and a list sorted", s


def haxe():
    program = ("class Main { static function main() { var s = 0.0; for (i in 1...100001) s += i; "
               "Sys.println(Std.string(s)); } }")
    out, s = run("haxe", ["sh", "-c", f"cd /tmp && echo '{program}' > Main.hx && haxe --main Main --interp"])
    expect(out, "5000050000")
    yield "a program that sums 100000 numbers, compiled and run", s


def fluentd():
    out, s = run("fluentd", ["fluentd", "--dry-run", "-c", "/fluentd/etc/fluent.conf"])
    expect(out, "finished dry run mode")
    yield "its configuration read and checked", s


def mqtt(port: int) -> bool:
    """MQTT 3.1.1 by hand: connect, subscribe to a topic, publish to it,
    and get the message back."""
    with socket.create_connection(("127.0.0.1", port), timeout=5 * SLOW) as s:
        def answer(n: int) -> bytes:
            got = b""
            while len(got) < n:
                more = s.recv(n - len(got))
                if not more:
                    break
                got += more
            return got

        s.sendall(b"\x10\x0e\x00\x04MQTT\x04\x02\x00\x3c\x00\x02ks")
        if answer(4) != b"\x20\x02\x00\x00":
            return False
        s.sendall(b"\x82\x06\x00\x01\x00\x01t\x00")
        if answer(5) != b"\x90\x03\x00\x01\x00":
            return False
        s.sendall(b"\x30\x0c\x00\x01ta message")
        return answer(14) == b"\x30\x0c\x00\x01ta message"


def emqx():
    port = free_port()
    with Serving("emqx", ("--publish", f"{port}:1883")) as server:
        yield "start, until a message published to it comes back", server.wait_for(lambda: mqtt(port), limit=600)


def flink():
    port = free_port()
    with Serving("flink", ("--publish", f"{port}:8081", *JAVA), ("jobmanager",)) as server:
        yield "start of a job manager, until it answers on its port", server.wait_for(
            lambda: "flink-version" in ask_json(port, "/overview"), limit=600)


def spark():
    # Without a network the container's name has no address, and Spark
    # asks for it if it is not told one.
    options = (*JAVA, "--env", "SPARK_LOCAL_IP=127.0.0.1", "--env", "SPARK_LOCAL_HOSTNAME=localhost")
    out, s = run("spark", ["sh", "-c", "/opt/spark/bin/run-example SparkPi 2 2>/dev/null"], options, limit=600)
    expect(out, "Pi is roughly 3.1")
    yield "pi by darts, on this machine alone", s


def chronograf():
    yield from site("chronograf", 8888, "Chronograf")


def sonarqube():
    # Three Java machines and a search engine in one container, each with
    # a heap of 512 MB or more if it is not told otherwise. What a
    # container holds in memory has to fit into 2.6 GB: with those heaps
    # two of them end with a segmentation fault while the rules are
    # indexed. Each machine gets its options by a name of its own.
    port = free_port()
    small = "-XX:-UseCompressedClassPointers"
    options = ("--publish", f"{port}:9000", "--env", "SONAR_ES_BOOTSTRAP_CHECKS_DISABLE=true",
               "--env", f"SONAR_SEARCH_JAVAADDITIONALOPTS={small}",
               "--env", f"SONAR_WEB_JAVAADDITIONALOPTS={small}",
               "--env", f"SONAR_CE_JAVAADDITIONALOPTS={small}",
               "--env", "SONAR_SEARCH_JAVAOPTS=-Xmx256m -Xms256m -XX:MaxDirectMemorySize=128m",
               "--env", "SONAR_WEB_JAVAOPTS=-Xmx256m -Xms128m",
               "--env", "SONAR_CE_JAVAOPTS=-Xmx256m -Xms128m")
    with Serving("sonarqube", options) as server:
        yield "start, until it says that it is up", server.wait_for(
            lambda: ask_json(port, "/api/system/status")["status"] == "UP", limit=900)


CHECKS = [ubuntu, debian, nginx, httpd, redis, memcached, postgres, mariadb, python, node,
          perl, ruby, php, java, golang, caddy, registry, mongo, haproxy, mosquitto, nats, traefik,
          tomcat, rabbitmq, influxdb, couchdb, zookeeper, solr, neo4j, varnish, wordpress, cassandra,
          elasticsearch, ghost, adminer, rust, gcc,
          alpine, busybox, bash, amazonlinux, fedora, rockylinux, almalinux, mysql, maven, gradle,
          amazoncorretto, clojure, groovy, erlang, elixir, julia, pypy, dart, r_base, composer, telegraf,
          nextcloud, drupal, redmine, matomo, kong, nginx_alpine, redis_alpine, postgres_alpine,
          python_alpine, node_alpine,
          oraclelinux, photon, php_apache, phpmyadmin, mediawiki, jetty, tomee, sapmachine, jruby, swipl,
          rakudo, hylang, haxe, fluentd, emqx, flink, spark, chronograf, sonarqube]


def by_name(pins: dict):
    """What `keep` does with the name of an image, where the program that
    fetches is there (KEEP_PULL): it fetches three of the images from
    their registry, in a container, each by its digest, starts a
    container from one by its name, and takes them away."""
    with tempfile.TemporaryDirectory() as kept:
        # A directory of its own for what keep keeps, which keep makes.
        env = {**os.environ, "KEEP_DIR": str(pathlib.Path(kept) / "keep"), "KEEP_KERNEL": KERNEL}

        def keep(*words: str, limit: int = 600) -> tuple[str, float]:
            start = time.monotonic()
            done = subprocess.run([str(KEEP), *words], capture_output=True, **TEXT, env=env,
                                  timeout=limit * SLOW, stdin=subprocess.DEVNULL)
            if done.returncode != 0:
                raise RuntimeError(f"keep {words[0]}: status {done.returncode}: "
                                   f"{(done.stderr or done.stdout).strip()[-200:]}")
            return done.stdout, time.monotonic() - start

        names = [f"{pins[name]['name']}@{pins[name]['digest']}" for name in ("alpine", "busybox", "nginx")]
        out, seconds = keep("pull", *names)
        expect(out, "".join(f"{name}\n" for name in names))
        yield "`keep pull` fetched it, `busybox` and `nginx` by their digests", seconds
        out, seconds = keep("run", "--network", "none", names[0], "cat", "/etc/alpine-release")
        expect(out, pins["alpine"]["tag"])
        yield "a container from it by its name", seconds
        expect(keep("images")[0], "".join(f"{name}\n" for name in sorted(names)))
        keep("rmi", *names)
        expect(keep("images")[0] + ".", ".")


def main() -> int:
    global FETCHED
    wanted = sys.argv[1:]
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if wanted[:1] == ["--fetch"]:
        if len(wanted) < 2:
            sys.exit(__doc__)
        directory, wanted = pathlib.Path(wanted[1]), wanted[2:]
        sys.path.insert(0, str(ROOT / "tools"))
        FETCHED = Fetched(directory, [c.__name__ for c in CHECKS if not wanted or c.__name__ in wanted])
    failed = 0
    pins = json.loads((ROOT / "tools" / "images.json").read_text())
    print("| Image | What it did | Seconds |")
    print("|---|---|---|")
    if os.environ.get("KEEP_PULL") and not wanted:
        try:
            for what, seconds in by_name(pins):
                print(f"| `alpine` by its name | {what} | {seconds:.2f} |")
                sys.stdout.flush()
        except Exception as error:
            failed += 1
            print(f"| `alpine` by its name | **failed**: {' '.join(str(error).split())[:300]} | |")
            sys.stdout.flush()
    for check in CHECKS:
        name = check.__name__
        if wanted and name not in wanted:
            continue
        said = f"{pins[name]['name']}:{pins[name]['tag']}"
        try:
            for what, seconds in check():
                print(f"| `{said}` | {what} | {seconds:.2f} |")
                sys.stdout.flush()
        except Exception as error:  # A check that fails is a row of the table.
            failed += 1
            print(f"| `{said}` | **failed**: {' '.join(str(error).split())[:300]} | |")
            sys.stdout.flush()
        if FETCHED:
            FETCHED.done(name)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
