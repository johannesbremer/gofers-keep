//! Images by name: `keep pull NAME`, `keep run NAME`, `keep images` and
//! `keep rmi NAME`.
//!
//! An image is one file of the format `docker save` writes, and the
//! images that were fetched are files in a directory of `keep`'s own, in
//! the directory of the containers' sockets, which is the user's alone.
//! What is here is a name's file there, and how a file gets there.
//!
//! Nothing here speaks to a registry, and nothing here reads an image. An
//! image is fetched by a program in a container (`pull/pull.go`): `keep`
//! starts it as it starts any container, with a network and one new,
//! empty directory of the host, and takes the one file it leaves there.
//! So the code that speaks TLS and HTTP and unpacks what a registry sends
//! is as untrusted as what it fetches, and a fetch that goes wrong, or is
//! made to go wrong, changes no image but the one that was asked for.
//! That the file is the image of that name is the fetching program's to
//! say, and the registry's: a container that is started from it is in the
//! sandbox whatever it is.
//!
//! Runs outside the sandbox, with the user's rights, in a `keep` that has
//! no container.

use crate::{control, os};
use std::path::{Path, PathBuf};

/// A name of an image, as Docker reads one.
pub struct Reference {
    /// The registry: `docker.io`, or a host with or without a port.
    pub host: String,
    /// The repository there: `library/redis`.
    pub repository: String,
    /// The tag, or the digest if the name has one.
    pub version: String,
}

fn is_digest(text: &str) -> bool {
    text.strip_prefix("sha256:").is_some_and(|hex| {
        hex.len() == 64
            && hex
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })
}

impl Reference {
    /// Read `text` as Docker does: `redis`, `redis:7`, `grafana/grafana`,
    /// `ghcr.io/owner/name:tag`, `localhost:5000/name`, and any of them
    /// with `@sha256:...` behind it. Without a registry it is Docker's,
    /// where a name of one part is an official image; without a tag it is
    /// `latest`.
    pub fn parse(text: &str) -> Result<Reference, String> {
        let no = || format!("{text}: not the name of an image");
        let (name, digest) = match text.split_once('@') {
            Some((name, digest)) if is_digest(digest) => (name, Some(digest)),
            Some(_) => return Err(no()),
            None => (text, None),
        };
        // A colon behind the last `/` is a tag's; one before it, a port's.
        let last = name.rfind('/').map_or(0, |at| at + 1);
        let (name, tag) = match name[last..].split_once(':') {
            Some((_, tag)) => (&name[..name.len() - tag.len() - 1], Some(tag)),
            None => (name, None),
        };
        if let Some(tag) = tag {
            let first = tag.bytes().next();
            if tag.len() > 128
                || !first.is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_')
                || !tag
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
            {
                return Err(no());
            }
        }
        // The first part is a registry if it could not be anything else.
        let (host, repository) = match name.split_once('/') {
            Some((first, rest)) if first.contains(['.', ':']) || first == "localhost" => {
                (first.to_string(), rest.to_string())
            }
            Some(_) => ("docker.io".into(), name.to_string()),
            None => ("docker.io".into(), format!("library/{name}")),
        };
        let part = |part: &str| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"._-".contains(&b))
                && part
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphanumeric())
        };
        let host_is_one = !host.is_empty()
            && host
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b".-:".contains(&b));
        if !host_is_one || repository.len() > 255 || !repository.split('/').all(part) {
            return Err(no());
        }
        let version = digest.or(tag).unwrap_or("latest").to_string();
        Ok(Reference {
            host,
            repository,
            version,
        })
    }

    /// The name in full: `docker.io/library/redis:7`.
    fn full(&self) -> String {
        let between = if is_digest(&self.version) { '@' } else { ':' };
        format!("{}/{}{between}{}", self.host, self.repository, self.version)
    }

    /// The name as one writes it: `redis:7`.
    pub fn short(&self) -> String {
        let full = self.full();
        let full = full.strip_prefix("docker.io/").unwrap_or(&full);
        full.strip_prefix("library/").unwrap_or(full).to_string()
    }

    /// The name of the image's file: the full name, with every byte that
    /// is not a small letter, a digit, `.`, `_` or `-` as `=` and two
    /// hexadecimal digits. So no two names have one file, also where
    /// capital letters are small letters to the file system.
    fn file(&self) -> String {
        let mut file = String::new();
        for b in self.full().bytes() {
            if b.is_ascii_lowercase() || b.is_ascii_digit() || b"._-".contains(&b) {
                file.push(b as char);
            } else {
                file.push_str(&format!("={b:02x}"));
            }
        }
        file + ".tar"
    }

    /// The name whose file is `file`, if it is one's.
    fn of_file(file: &str) -> Option<Reference> {
        let mut bytes = Vec::new();
        let mut rest = file.strip_suffix(".tar")?.bytes();
        while let Some(b) = rest.next() {
            if b == b'=' {
                let hex = [rest.next()?, rest.next()?];
                bytes.push(u8::from_str_radix(core::str::from_utf8(&hex).ok()?, 16).ok()?);
            } else {
                bytes.push(b);
            }
        }
        let name = Reference::parse(&String::from_utf8(bytes).ok()?).ok()?;
        (name.file() == file).then_some(name)
    }

    /// Is the registry on this machine? Such a one is asked at this
    /// machine's own loopback, which a container reaches only if it was
    /// allowed to.
    fn local(&self) -> bool {
        let host = self.host.rsplit_once(':').map_or(&self.host[..], |h| h.0);
        host == "localhost" || host.starts_with("127.")
    }
}

/// The file of the image with the name `name`, if it was fetched.
pub fn file(name: &Reference) -> Result<Option<PathBuf>, String> {
    let at = control::images()?.join(name.file());
    // A file, and no link to one.
    Ok(std::fs::symlink_metadata(&at)
        .is_ok_and(|is| is.file_type().is_file())
        .then_some(at))
}

/// The names of the images that were fetched, as one writes them, sorted.
pub fn names() -> Result<Vec<String>, String> {
    let mut names: Vec<String> = std::fs::read_dir(control::images()?)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter_map(|file| Reference::of_file(&file))
        .map(|name| name.short())
        .collect();
    names.sort();
    Ok(names)
}

/// Take the image with the name `name` away.
pub fn remove(name: &Reference) -> Result<(), String> {
    match file(name)? {
        Some(at) => std::fs::remove_file(&at).map_err(|e| format!("{}: {e}", name.short())),
        None => Err(format!(
            "no image with the name {} was fetched",
            name.short()
        )),
    }
}

/// The program that fetches images, as an image to start a container
/// from: where `$KEEP_PULL` says, or beside `keep` itself.
fn fetcher() -> Result<PathBuf, String> {
    beside("KEEP_PULL", "pull.tar").ok_or_else(|| {
        "the program that fetches images is not there: set KEEP_PULL to pull.tar \
         (pull/build.sh builds it)"
            .into()
    })
}

/// The file that the variable `variable` names, or else the file `name`
/// in the directory `keep` itself is in, if it is there.
pub fn beside(variable: &str, name: &str) -> Option<PathBuf> {
    if let Some(said) = std::env::var_os(variable) {
        return Some(PathBuf::from(said));
    }
    let at = std::env::current_exe().ok()?.parent()?.join(name);
    at.is_file().then_some(at)
}

/// Fetch the image with the name `name` from its registry, with the
/// container's kernel `kernel`: its file, which is the name's from now
/// on. What the fetching program writes while it works goes to standard
/// error.
pub fn pull(name: &Reference, kernel: &Path) -> Result<PathBuf, String> {
    let fetcher = fetcher()?;
    let images = control::images()?;
    let failed = |what: &str, e: std::io::Error| format!("{what}: {e}");
    // One new, empty directory is all that the fetching program gets of
    // this machine.
    let incoming = images.join(format!("incoming-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&incoming);
    std::fs::create_dir_all(&incoming).map_err(|e| failed("a directory to fetch into", e))?;
    let done = fetch(name, kernel, &fetcher, &incoming).and_then(|()| {
        // The container is over: what is in the directory stays as it
        // is. One file, and no link to another.
        let fetched = incoming.join("image.tar");
        if !std::fs::symlink_metadata(&fetched).is_ok_and(|is| is.file_type().is_file()) {
            return Err(format!("{}: nothing was fetched", name.short()));
        }
        let at = images.join(name.file());
        std::fs::rename(&fetched, &at).map_err(|e| failed(&name.short(), e))?;
        Ok(at)
    });
    let _ = std::fs::remove_dir_all(&incoming);
    done
}

/// Run the fetching program in a container that has `incoming` as its
/// one directory of the host.
fn fetch(name: &Reference, kernel: &Path, fetcher: &Path, incoming: &Path) -> Result<(), String> {
    os::tell_case_apart(incoming).map_err(|e| format!("a directory to fetch into: {e}"))?;
    let keep = std::env::current_exe().map_err(|e| format!("keep itself: {e}"))?;
    let mut run = std::process::Command::new(keep);
    run.arg("run").arg("--kernel").arg(kernel);
    run.arg("--volume")
        .arg(format!("{}:/out", incoming.display()));
    if name.local() {
        run.arg("--host-loopback");
    }
    run.arg(fetcher).args([
        &name.host,
        &name.repository,
        &name.version,
        "/out/image.tar",
    ]);
    // What it writes goes to standard error, as what it is: lines of the
    // fetching program's. Standard output is the container's that was
    // asked for.
    let status = run
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .status()
        .map_err(|e| format!("keep itself: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{} was not fetched", name.short()))
    }
}

#[cfg(test)]
mod tests {
    use super::Reference;

    fn full(text: &str) -> Option<String> {
        Reference::parse(text).ok().map(|name| name.full())
    }

    /// Names are read as Docker reads them.
    #[test]
    fn names_are_dockers() {
        let digest = format!("sha256:{}", "0123456789abcdef".repeat(4));
        let cases = [
            ("redis", "docker.io/library/redis:latest"),
            ("redis:7", "docker.io/library/redis:7"),
            ("grafana/grafana", "docker.io/grafana/grafana:latest"),
            (
                "docker.io/library/redis:7.2-alpine",
                "docker.io/library/redis:7.2-alpine",
            ),
            ("ghcr.io/owner/name:v1", "ghcr.io/owner/name:v1"),
            ("localhost/name", "localhost/name:latest"),
            ("localhost:5000/a/b:t", "localhost:5000/a/b:t"),
            ("127.0.0.1:5000/a", "127.0.0.1:5000/a:latest"),
            // Without a `/`, a colon is a tag's.
            ("localhost:5000", "docker.io/library/localhost:5000"),
        ];
        for (text, is) in cases {
            assert_eq!(full(text).as_deref(), Some(is), "{text}");
        }
        assert_eq!(
            full(&format!("redis@{digest}")),
            Some(format!("docker.io/library/redis@{digest}"))
        );
        // The digest is what names the image, where there is one.
        assert_eq!(
            full(&format!("redis:7@{digest}")),
            Some(format!("docker.io/library/redis@{digest}"))
        );
        for none in [
            "",
            "Redis",
            "a//b",
            "a/",
            "/a",
            "a:b:c",
            "a:",
            "a:-b",
            "a@sha256:12",
            "a@md5:x",
            "-a",
            "a/../b",
            "a/./b",
            "a b",
            "a\\b",
            "ex.com/A",
            "a\u{e4}",
            "a/b:t/c",
        ] {
            assert_eq!(full(none), None, "{none:?}");
        }
    }

    /// The name of an image's file names the image and nothing else: it
    /// is one step of a path, with no capital letters in it, and the
    /// image's name is read back from it.
    #[test]
    fn a_name_has_a_file_of_its_own() {
        let digest = format!("sha256:{}", "f".repeat(64));
        for text in [
            "redis".to_string(),
            "localhost:5000/a/b:T_1.x".to_string(),
            "ghcr.io/owner/name:V1".to_string(),
            "ghcr.io/owner/name:v1".to_string(),
            format!("a/b@{digest}"),
        ] {
            let name = Reference::parse(&text).unwrap();
            let file = name.file();
            assert!(
                file.bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"._-=".contains(&b)),
                "{file}"
            );
            assert!(!file.starts_with('.'), "{file}");
            assert_eq!(
                Reference::of_file(&file).map(|name| name.full()),
                Some(name.full()),
                "{file}"
            );
        }
        // Tags that differ in case only have files that differ in more.
        let file = |text: &str| Reference::parse(text).unwrap().file();
        assert_ne!(file("a:V1").to_lowercase(), file("a:v1").to_lowercase());
        // And a file that was not written for a name is no image's.
        for other in [
            "incoming-12",
            "x.tar",
            "docker.io=2flibrary=2Fa=3Av.tar",
            "a=2",
            ".tar",
        ] {
            assert!(Reference::of_file(other).is_none(), "{other}");
        }
    }
}
