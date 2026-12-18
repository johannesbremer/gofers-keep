//! Images by name: `keep run NAME`, `keep pull`, `keep images`, `keep rmi`.
//!
//! The registry of these tests is here, on this machine's own loopback,
//! so that the tests need no other machine: it speaks what a registry
//! speaks, without TLS, as a registry on this machine is asked. The image
//! it has is made here too, of a guest program.

mod common;
use common::{guests, gvisor, make_image, puller, sum_of};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};

/// A new directory for what `keep` keeps in a test, the user's alone. On
/// Windows `keep` makes it so itself.
fn kept(test: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = std::fs::remove_dir_all(&dir);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    }
    dir
}

/// `keep` with these arguments, with `dir` as the directory it keeps
/// things in and `fetcher` as the program that fetches: its status, and
/// what it wrote to standard output and standard error.
fn keep_with(dir: &Path, fetcher: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_keep"))
        .env("KEEP_DIR", dir)
        .env("KEEP_KERNEL", gvisor().join("kernel"))
        .env("KEEP_PULL", fetcher)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn keep(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    keep_with(dir, puller(), args)
}

/// The files that are in `dir`, if it is there.
fn files_in(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// A tar archive with one file, a program.
fn archive(name: &str, bytes: &[u8]) -> Vec<u8> {
    let mut header = [0u8; 512];
    header[..name.len()].copy_from_slice(name.as_bytes());
    header[100..108].copy_from_slice(b"0000755\0");
    header[108..116].copy_from_slice(b"0000000\0");
    header[116..124].copy_from_slice(b"0000000\0");
    header[124..136].copy_from_slice(format!("{:011o}\0", bytes.len()).as_bytes());
    header[136..148].copy_from_slice(format!("{:011o}\0", 1_000_000_000).as_bytes());
    header[148..156].copy_from_slice(b"        ");
    header[156] = b'0';
    header[257..265].copy_from_slice(b"ustar\x0000");
    let sum: u32 = header.iter().map(|&b| b as u32).sum();
    header[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    let mut all = header.to_vec();
    all.extend_from_slice(bytes);
    all.resize(all.len().next_multiple_of(512) + 1024, 0);
    all
}

/// `bytes` as a gzip file that packs nothing: the bytes as they are, in
/// pieces, with their sum behind them.
fn gzip(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff];
    let mut pieces = bytes.chunks(0xffff).peekable();
    while let Some(piece) = pieces.next() {
        out.push(pieces.peek().is_none() as u8);
        out.extend_from_slice(&(piece.len() as u16).to_le_bytes());
        out.extend_from_slice(&(!(piece.len() as u16)).to_le_bytes());
        out.extend_from_slice(piece);
    }
    let mut crc = !0u32;
    for &b in bytes {
        crc ^= b as u32;
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xedb8_8320 & (crc & 1).wrapping_neg());
        }
    }
    out.extend_from_slice(&(!crc).to_le_bytes());
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out
}

/// What a registry has, by the path it is asked for.
type Has = HashMap<String, Vec<u8>>;

/// Put the image of the guest program `hello` into `has` as the
/// repository `repository` with the tag `v1`, as registries have images:
/// a list of images for two kinds of machine, the image for this kind
/// with one packed layer, and its configuration. With `wrong`, the layer
/// is not what the image names. Returns the digest of the list.
fn put(has: &mut Has, repository: &str, wrong: bool) -> String {
    let named = |bytes: &[u8]| format!("sha256:{}", sum_of(bytes));
    // The program for pages of 64 KiB, which a container's kernel loads.
    let layer = archive(
        "hello",
        &std::fs::read(guests().join("pages64/hello")).unwrap(),
    );
    let packed = gzip(&layer);
    let configuration = format!(
        r#"{{"architecture":"arm64","os":"linux","config":{{"Entrypoint":["/hello"]}},"rootfs":{{"type":"layers","diff_ids":["{}"]}}}}"#,
        named(&layer)
    );
    let image = format!(
        r#"{{"schemaVersion":2,"mediaType":"application/vnd.oci.image.manifest.v1+json","config":{{"mediaType":"application/vnd.oci.image.config.v1+json","digest":"{}","size":{}}},"layers":[{{"mediaType":"application/vnd.oci.image.layer.v1.tar+gzip","digest":"{}","size":{}}}]}}"#,
        named(configuration.as_bytes()),
        configuration.len(),
        named(&packed),
        packed.len()
    );
    // The image for the other kind of machine is not there to be asked
    // for.
    let list = format!(
        r#"{{"schemaVersion":2,"mediaType":"application/vnd.oci.image.index.v1+json","manifests":[{{"mediaType":"application/vnd.oci.image.manifest.v1+json","digest":"sha256:{}","size":7,"platform":{{"architecture":"amd64","os":"linux"}}}},{{"mediaType":"application/vnd.oci.image.manifest.v1+json","digest":"{}","size":{},"platform":{{"architecture":"arm64","os":"linux","variant":"v8"}}}}]}}"#,
        "0".repeat(64),
        named(image.as_bytes()),
        image.len()
    );
    let at = |what: &str| format!("/v2/{repository}/{what}");
    has.insert(at(&format!("blobs/{}", named(&packed))), {
        if wrong {
            // One letter of the greeting is another, in a layer that is
            // packed as it should be.
            let mut other = layer.clone();
            let at = other.windows(5).position(|w| w == b"Hello").unwrap();
            other[at] = b'J';
            gzip(&other)
        } else {
            packed.clone()
        }
    });
    has.insert(
        at(&format!("blobs/{}", named(configuration.as_bytes()))),
        configuration.into_bytes(),
    );
    has.insert(
        at(&format!("manifests/{}", named(image.as_bytes()))),
        image.into_bytes(),
    );
    let digest = named(list.as_bytes());
    has.insert(
        at(&format!("manifests/{digest}")),
        list.clone().into_bytes(),
    );
    has.insert(at("manifests/v1"), list.into_bytes());
    digest
}

/// A registry on this machine's loopback that has `has`. Like the public
/// ones it answers only who has a token, and says where anyone gets one.
/// Returns its port and what it was asked for, in order.
fn registry(has: Has) -> (u16, Arc<Mutex<Vec<String>>>) {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let asked = Arc::new(Mutex::new(Vec::new()));
    let (list, has) = (asked.clone(), Arc::new(has));
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            let (list, has) = (list.clone(), has.clone());
            std::thread::spawn(move || {
                let mut request = Vec::new();
                let mut byte = [0u8; 1];
                while !request.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap_or(0) == 1 {
                    request.push(byte[0]);
                }
                let request = String::from_utf8_lossy(&request).into_owned();
                let path = request.split(' ').nth(1).unwrap_or("").to_string();
                list.lock().unwrap().push(path.clone());
                let (status, more, body) = if path.starts_with("/token?") {
                    (
                        "200 OK",
                        String::new(),
                        br#"{"token":"for-anyone"}"#.to_vec(),
                    )
                } else if !request
                    .to_ascii_lowercase()
                    .contains("\r\nauthorization: bearer for-anyone\r\n")
                {
                    // The container reaches this machine's loopback at an
                    // address of its own.
                    let more = format!(
                        "WWW-Authenticate: Bearer realm=\"http://10.0.2.2:{port}/token\",\
                         service=\"here\",scope=\"repository:test:pull\"\r\n"
                    );
                    ("401 Unauthorized", more, Vec::new())
                } else if let Some(body) = has.get(&path) {
                    ("200 OK", String::new(), body.clone())
                } else {
                    ("404 Not Found", String::new(), Vec::new())
                };
                let head = format!(
                    "HTTP/1.1 {status}\r\n{more}Content-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                let _ = stream.write_all(head.as_bytes());
                let _ = stream.write_all(&body);
            });
        }
    });
    (port, asked)
}

/// A container is started from an image that is named and not there: the
/// image is fetched from its registry, by a program in a container that
/// gets a token, takes the image for this kind of machine and unpacks its
/// layer, and the container says what the image's program says and no
/// more. The second time nothing is asked of the registry. The image is
/// listed, fetched anew when that is asked, by its digest too, and taken
/// away.
#[test]
fn an_image_is_fetched_by_its_name() {
    let dir = kept("images-fetched");
    let mut has = Has::new();
    let digest = put(&mut has, "test/hello", false);
    let (port, asked) = registry(has);
    let name = format!("localhost:{port}/test/hello:v1");
    let asked_so_far = || asked.lock().unwrap().len();

    let (code, out, err) = keep(&dir, &["run", "--network", "none", &name]);
    assert_eq!((code, out.as_str()), (Some(0), "Hello, world!\n"), "{err}");
    assert!(err.contains("is not here yet"), "{err}");
    // What was asked: the list without a token and with one, the image
    // for this kind of machine, its configuration and its layer.
    let first = asked.lock().unwrap().clone();
    assert_eq!(first.len(), 6, "{first:?}");
    assert_eq!(first[0], "/v2/test/hello/manifests/v1");
    assert!(first[1].starts_with("/token?"), "{first:?}");
    assert!(!first.iter().any(|path| path.contains(&"0".repeat(64))));
    assert_eq!(keep(&dir, &["images"]).1, format!("{name}\n"));

    let (code, out, err) = keep(&dir, &["run", "--network", "none", &name]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (Some(0), "Hello, world!\n", "")
    );
    assert_eq!(asked_so_far(), 6);

    // Fetched anew, and by the digest, which names the same.
    let by_digest = format!("localhost:{port}/test/hello@{digest}");
    let (code, out, err) = keep(&dir, &["pull", &name, &by_digest]);
    assert_eq!(
        (code, out.as_str()),
        (Some(0), format!("{name}\n{by_digest}\n").as_str()),
        "{err}"
    );
    assert!(err.contains(&digest), "{err}");
    assert!(asked_so_far() > 6);
    assert_eq!(keep(&dir, &["images"]).1, format!("{name}\n{by_digest}\n"));
    let (code, out, err) = keep(&dir, &["run", &by_digest]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (Some(0), "Hello, world!\n", "")
    );

    // Taken away, one after the other.
    let (code, out, err) = keep(&dir, &["rmi", &name]);
    assert_eq!(
        (code, out, err),
        (Some(0), format!("{name}\n"), String::new())
    );
    assert_eq!(keep(&dir, &["images"]).1, format!("{by_digest}\n"));
    let (code, _, err) = keep(&dir, &["rmi", &name]);
    assert_eq!(code, Some(1), "{err}");
    assert!(err.contains("no image with the name"), "{err}");
    let (code, out, err) = keep(&dir, &["rmi", &by_digest]);
    assert_eq!(
        (code, out, err),
        (Some(0), format!("{by_digest}\n"), String::new())
    );
    // Nothing is left of the images, and nothing of the fetching.
    assert_eq!(files_in(&dir.join("images")), Vec::<String>::new());
}

/// An image whose layer is not what the image names is not kept, and no
/// container is started from it; nor is one that the registry does not
/// have, or a name that is none.
#[test]
fn what_is_not_the_image_is_not_kept() {
    let dir = kept("images-wrong");
    let mut has = Has::new();
    put(&mut has, "test/wrong", true);
    let (port, _) = registry(has);
    let wrong = format!("localhost:{port}/test/wrong:v1");
    let (code, out, err) = keep(&dir, &["pull", &wrong]);
    assert_eq!((code, out.as_str()), (Some(1), ""), "{err}");
    assert!(
        err.contains("a layer is not what its digest names"),
        "{err}"
    );
    assert!(err.contains("was not fetched"), "{err}");

    let (code, out, err) = keep(&dir, &["run", &wrong]);
    assert_eq!((code, out.as_str()), (Some(125), ""), "{err}");

    let absent = format!("localhost:{port}/test/absent");
    let (code, out, err) = keep(&dir, &["pull", &absent]);
    assert_eq!((code, out.as_str()), (Some(1), ""), "{err}");
    assert!(err.contains("404 Not Found"), "{err}");

    for no_name in ["Capital", "a//b", "a:b:c", "x@sha256:12", "-x/y", "a/../b"] {
        let (code, out, err) = keep(&dir, &["pull", no_name]);
        assert_eq!((code, out.as_str()), (Some(1), ""), "{no_name}: {err}");
        assert!(err.contains("not the name of an image"), "{no_name}: {err}");
    }
    assert_eq!(keep(&dir, &["images"]).1, "");
    assert_eq!(files_in(&dir.join("images")), Vec::<String>::new());
}

/// The program that fetches is not trusted with more than the image it
/// writes: what it leaves in place of the image's file is taken only if
/// it is a file. A link to a file of this machine is not, nor a
/// directory, nor nothing at all, also when the program says that all
/// went well.
#[test]
fn only_a_file_is_taken_from_the_program_that_fetches() {
    let dir = kept("images-hostile");
    let made = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("images-hostile-fetchers");
    let _ = std::fs::remove_dir_all(&made);
    std::fs::create_dir_all(&made).unwrap();
    let busybox = std::env::var("IMAGE_BUSYBOX")
        .expect("IMAGE_BUSYBOX is not set: run the tests inside `nix develop`");
    // The fourth word the program is given is where the image is to be.
    let scripts = [
        ("link", "ln -s /etc/passwd \"$4\""),
        ("directory", "mkdir \"$4\" && echo x > \"$4\"/inside"),
        ("nothing", "true"),
    ];
    for (what, script) in scripts {
        let files = made.join(what);
        std::fs::create_dir_all(&files).unwrap();
        std::fs::write(files.join("fetch"), format!("{script}\n")).unwrap();
        let fetcher = made.join(format!("{what}.tar"));
        let status = make_image()
            .arg(&fetcher)
            .arg(&files)
            .args(["--over", &busybox, "--env", "PATH=/bin"])
            .args(["--entrypoint", "/bin/sh", "/fetch"])
            .status()
            .unwrap();
        assert!(status.success(), "tools/make_image.py failed");
        let (code, out, err) = keep_with(&dir, &fetcher, &["pull", "registry.invalid/some/image"]);
        assert_eq!((code, out.as_str()), (Some(1), ""), "{what}: {err}");
        assert!(err.contains("nothing was fetched"), "{what}: {err}");
        assert_eq!(keep_with(&dir, &fetcher, &["images"]).1, "", "{what}");
        assert_eq!(
            files_in(&dir.join("images")),
            Vec::<String>::new(),
            "{what}"
        );
    }
}
