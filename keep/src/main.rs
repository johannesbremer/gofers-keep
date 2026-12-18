use keep::{Keep, Stop, exit};

/// The servers this machine asks for names, as the system lists them:
/// those that a container can reach.
fn name_servers() -> Vec<String> {
    keep::name_servers()
        .into_iter()
        .filter(|a| !a.is_loopback() && !a.is_unspecified())
        .map(|a| a.to_string())
        .collect()
}

/// A size as Docker writes it: a number of bytes, or one with `k`, `m` or
/// `g` behind it for multiples of 1024.
fn size(text: &str) -> Option<u64> {
    let text = text.to_ascii_lowercase();
    let (digits, times) = match text.strip_suffix(['b', 'k', 'm', 'g']) {
        Some(digits) if text.ends_with('k') => (digits, 1 << 10),
        Some(digits) if text.ends_with('m') => (digits, 1 << 20),
        Some(digits) if text.ends_with('g') => (digits, 1 << 30),
        Some(digits) => (digits, 1),
        None => (text.as_str(), 1),
    };
    digits.parse::<u64>().ok()?.checked_mul(times)
}

/// `--memory SIZE` and `--cpus NUMBER`, for a container and for a program
/// by itself: the limit is set, and the size in bytes is returned for
/// `--memory`. Ends `keep` if the value is not one.
fn limit(option: &str, value: &str) -> Option<u64> {
    match option {
        "--memory" => match size(value) {
            Some(bytes) if bytes > 0 => {
                keep::host::set_memory_limit(bytes);
                Some(bytes)
            }
            _ => {
                eprintln!("keep: --memory {value}: not a size like 512m or 2g");
                exit(2);
            }
        },
        _ => match value.parse::<f64>() {
            Ok(processors) if processors > 0.0 => {
                // A thousandth of a processor at least.
                keep::limits::set_processors((processors * 1000.0).clamp(1.0, 1e6) as u32);
                None
            }
            _ => {
                eprintln!("keep: --cpus {value}: not a number of processors like 0.5");
                exit(2);
            }
        },
    }
}

/// An option of a command: its name, the letter that stands for it, and
/// whether a value follows it.
type Known = (&'static str, Option<char>, bool);

/// The options of `keep run`. Those that Docker has are written as Docker
/// writes them.
const RUN: &[Known] = &[
    ("--detach", Some('d'), false),
    ("--interactive", Some('i'), false),
    ("--tty", Some('t'), false),
    ("--rm", None, false),
    ("--repeatable", None, false),
    ("--host-loopback", None, false),
    ("--env", Some('e'), true),
    ("--env-file", None, true),
    ("--add-host", None, true),
    ("--label", Some('l'), true),
    ("--expose", None, true),
    ("--pull", None, true),
    ("--platform", None, true),
    ("--stop-signal", None, true),
    ("--volume", Some('v'), true),
    ("--mount", None, true),
    ("--tmpfs", None, true),
    ("--read-only", None, false),
    ("--publish", Some('p'), true),
    ("--workdir", Some('w'), true),
    ("--user", Some('u'), true),
    ("--hostname", Some('h'), true),
    ("--memory", Some('m'), true),
    ("--name", None, true),
    ("--cpus", None, true),
    ("--network", None, true),
    ("--network-alias", None, true),
    ("--dns", None, true),
    ("--entrypoint", None, true),
    ("--kernel", None, true),
];

/// The options of `keep exec`.
const EXEC: &[Known] = &[
    ("--interactive", Some('i'), false),
    ("--tty", Some('t'), false),
    ("--env", Some('e'), true),
    ("--workdir", Some('w'), true),
    ("--user", Some('u'), true),
];

/// The options at the start of `args`, each with its value, and how many
/// words they are. An option is written as Docker's commands take it:
/// `--name VALUE` or `--name=VALUE`, `-e VALUE` or `-eVALUE`, and the
/// letters of options without a value in one word (`-it`). The options
/// end before the first word that is none.
fn options(
    args: &[String],
    known: &[Known],
) -> Result<(Vec<(&'static str, String)>, usize), String> {
    let none = |word: &str| format!("{word}: keep has no such option here");
    let mut found = Vec::new();
    let mut at = 0;
    while at < args.len() && args[at].starts_with('-') && args[at].len() > 1 {
        let word = &args[at];
        at += 1;
        // The value of `option`: what was written behind it in the same
        // word, or the next word.
        let mut value = |option: &str, behind: Option<&str>| match behind {
            Some(value) => Ok(value.to_string()),
            None => {
                at += 1;
                args.get(at - 1)
                    .cloned()
                    .ok_or_else(|| format!("{option} needs a value"))
            }
        };
        if let Some(long) = word.strip_prefix("--") {
            let (name, behind) = match long.split_once('=') {
                Some((name, value)) => (name, Some(value)),
                None => (long, None),
            };
            let name = if name == "net" { "network" } else { name };
            let Some(&(option, _, takes)) = known.iter().find(|k| &k.0[2..] == name) else {
                return Err(none(word));
            };
            match (takes, behind) {
                (false, None) => found.push((option, String::new())),
                (false, Some(_)) => return Err(format!("{option} takes no value")),
                (true, behind) => found.push((option, value(option, behind)?)),
            }
            continue;
        }
        let letters = &word[1..];
        for (i, letter) in letters.char_indices() {
            let Some(&(option, _, takes)) = known.iter().find(|k| k.1 == Some(letter)) else {
                return Err(none(word));
            };
            if !takes {
                found.push((option, String::new()));
                continue;
            }
            let behind = &letters[i + letter.len_utf8()..];
            let behind = behind.strip_prefix('=').unwrap_or(behind);
            found.push((
                option,
                value(option, (!behind.is_empty()).then_some(behind))?,
            ));
            break;
        }
    }
    Ok((found, at))
}

/// The container's kernel that is used when none is named: where
/// `$KEEP_KERNEL` says, or the file `kernel` beside `keep` itself.
fn the_kernel() -> Option<std::path::PathBuf> {
    keep::images::beside("KEEP_KERNEL", "kernel")
}

/// Does `word` say where a file is, and not what an image is called? What
/// could not be a name does: what starts at the root, at this directory
/// or at the one above, or ends as an image's file does, and a file that
/// is there under a name no image has. A word that could be either is
/// the name of an image, as it is to Docker: what it means does not
/// depend on what happens to be in this directory.
fn is_file(word: &str) -> bool {
    let drive =
        cfg!(windows) && matches!(word.as_bytes(), [d, b':', ..] if d.is_ascii_alphabetic());
    drive
        || word.starts_with(['/', '.', '~'])
        || word.contains('\\')
        || word.ends_with(".tar")
        || (keep::images::Reference::parse(word).is_err() && std::path::Path::new(word).is_file())
}

/// The file of the image that `word` names: the file itself, or the file
/// of the image with that name, which is fetched now if it was not
/// fetched before; with `pull` as `always` it is fetched anew in any
/// case, and with `never` not at all. Ends `keep` if there is none.
fn image_file(word: &str, kernel: &std::path::Path, pull: &str) -> String {
    if is_file(word) {
        return word.to_string();
    }
    let fetched = keep::images::Reference::parse(word).and_then(|name| {
        if pull != "always"
            && let Some(file) = keep::images::file(&name)?
        {
            return Ok(file);
        }
        if pull == "never" {
            return Err(format!("{} is not here, and --pull never", name.short()));
        }
        if pull != "always" {
            eprintln!("keep: {} is not here yet: fetching it", name.short());
        }
        keep::images::pull(&name, kernel)
    });
    match fetched {
        Ok(file) => file.to_string_lossy().into_owned(),
        Err(e) => {
            eprintln!("keep: {e}");
            if std::path::Path::new(word).is_file() {
                eprintln!("keep: for the file {word} in this directory, write ./{word}");
            }
            exit(125);
        }
    }
}

/// A variable for a container as `word` asks for it: `NAME=VALUE` as it
/// is, and `NAME` alone with the value it has here, if it has one.
fn variable(word: &str) -> Option<String> {
    if word.contains('=') {
        return Some(word.to_string());
    }
    std::env::var(word)
        .ok()
        .map(|value| format!("{word}={value}"))
}

/// What a container gets beside its image, somewhere among its files.
enum Mount {
    /// A directory of this machine, by its path or as the volume with
    /// that name: at this place of the container, and perhaps only to be
    /// read.
    Directory(String, String, bool),
    /// Files in memory at this place.
    Memory(String),
}

/// Is `source` the path of a directory, and not the name of a volume? As
/// Docker tells them apart: a path starts at the root, at this directory
/// or at the one above, or has more than one step.
fn is_path(source: &str) -> bool {
    let drive =
        cfg!(windows) && matches!(source.as_bytes(), [d, b':', ..] if d.is_ascii_alphabetic());
    drive || source.starts_with(['/', '.', '~']) || source.contains(['/', '\\'])
}

/// `--volume SOURCE:PLACE[:OPTIONS]`. Of the options, `ro` says that the
/// directory is only read; the others that Docker has change nothing
/// here.
fn volume(value: &str) -> Result<Mount, String> {
    // A path of Windows may start with a drive and a colon, which is not
    // one of the colons between the parts.
    let drive = cfg!(windows)
        && matches!(value.as_bytes(), [d, b':', b'\\' | b'/', ..] if d.is_ascii_alphabetic());
    let at = if drive { 2 } else { 0 };
    let parts: Vec<&str> = value[at..].split(':').collect();
    let (source, place, options) = match parts[..] {
        [source, place] => (source, place, ""),
        [source, place, options] => (source, place, options),
        _ => return Err("not SOURCE:PLACE or SOURCE:PLACE:ro".into()),
    };
    let mut read_only = false;
    for option in options.split(',').filter(|o| !o.is_empty()) {
        match option {
            "ro" => read_only = true,
            "rw" | "z" | "Z" | "cached" | "delegated" | "consistent" => {}
            _ => return Err(format!("{option}: no such option of a volume")),
        }
    }
    let source = &value[..at + source.len()];
    Ok(Mount::Directory(source.into(), place.into(), read_only))
}

/// `--mount type=bind,source=DIRECTORY,target=PLACE[,readonly]`, with
/// `type=volume` and the name of a volume, or `type=tmpfs` and no source.
fn mount(value: &str) -> Result<Mount, String> {
    let (mut kind, mut source, mut target, mut read_only) = ("volume", None, None, false);
    for part in value.split(',') {
        let (key, said) = part.split_once('=').unwrap_or((part, ""));
        match key {
            "type" => kind = said,
            "source" | "src" => source = Some(said),
            "target" | "dst" | "destination" => target = Some(said),
            "readonly" | "ro" => read_only = said != "false" && said != "0",
            _ => return Err(format!("{key}: keep does not know this of a mount")),
        }
    }
    let Some(target) = target else {
        return Err("no target".into());
    };
    match (kind, source) {
        ("tmpfs", None) => Ok(Mount::Memory(target.into())),
        ("bind", Some(source)) if is_path(source) => {
            Ok(Mount::Directory(source.into(), target.into(), read_only))
        }
        ("volume", Some(source)) if !is_path(source) => {
            Ok(Mount::Directory(source.into(), target.into(), read_only))
        }
        ("bind", _) => Err("type=bind needs the path of a directory as its source".into()),
        ("volume", _) => Err("type=volume needs the name of a volume as its source".into()),
        ("tmpfs", _) => Err("type=tmpfs has no source".into()),
        _ => Err(format!("{kind}: no such type of a mount")),
    }
}

/// Give the container that is about to start what `mount` asks for, and
/// add to `description` what its kernel is told of it.
fn given(mount: Mount, description: &mut Vec<String>) -> Result<(), String> {
    let absolute = |place: &str| {
        if place.starts_with('/') {
            Ok(())
        } else {
            Err(format!(
                "{place}: not a place in a container, which starts with /"
            ))
        }
    };
    match mount {
        Mount::Memory(place) => {
            absolute(&place)?;
            description.extend(["--tmpfs".into(), place]);
        }
        Mount::Directory(source, place, read_only) => {
            absolute(&place)?;
            let directory = if is_path(&source) {
                std::path::PathBuf::from(&source)
            } else {
                keep::volumes::directory(&source)?
            };
            // The directory is opened here, once. The container reaches
            // what is in it by calls that take a handle and one name,
            // never a path. A file is opened the same way, and is all
            // that the container gets of where it lies.
            let said = |e: std::io::Error| format!("{}: {e}", directory.display());
            let is = std::fs::metadata(&directory).map_err(said)?;
            let opened = if is.is_dir() {
                keep::files::open_directory(&directory)
            } else if is.is_file() {
                keep::files::open_file(&directory, read_only)
            } else {
                return Err(format!(
                    "{}: neither a directory nor a file",
                    directory.display()
                ));
            }
            .map_err(said)?;
            // What was opened is what was looked at.
            if !opened
                .metadata()
                .is_ok_and(|m| m.is_dir() == is.is_dir() && m.is_file() == is.is_file())
            {
                return Err(format!("{}: it changed meanwhile", directory.display()));
            }
            // The container's kernel knows the directories by the order
            // they are named in.
            keep::files::add_directory(opened, read_only);
            let option = if read_only { "--volume-ro" } else { "--volume" };
            description.extend([option.into(), place]);
        }
    }
    Ok(())
}

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    // `keep --scan PROGRAM` lists the instruction words in the program's
    // code that the translator does not know, one per line with its
    // address. Not all of them are instructions: code has data in between.
    if args.len() == 3 && args[1] == "--scan" {
        let file = std::fs::read(&args[2]).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[2]);
            exit(2);
        });
        let image = supervisor::elf::parse(&file, 0, u64::MAX).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[2]);
            exit(2);
        });
        for s in image.segments.iter().filter(|s| s.exec) {
            for (i, b) in s.data.chunks_exact(4).enumerate() {
                let w = u32::from_le_bytes(b.try_into().unwrap());
                if !translator::supported(w) {
                    println!("{:x} {w:08x}", s.addr + 4 * i as u64);
                }
            }
        }
        exit(0);
    }
    const USAGE: &str = "usage: keep run [OPTION]... IMAGE [COMMAND [ARGUMENT]...]\n       \
        keep exec [--env NAME=VALUE | --workdir DIRECTORY | --user USER[:GROUP]]... NAME COMMAND [ARGUMENT]...\n       \
        keep ps\n       \
        keep logs [--follow] NAME\n       \
        keep stop [--time SECONDS] NAME...\n       \
        keep kill [--signal SIGNAL] NAME...\n       \
        keep rm [--force] NAME...\n       \
        keep volume ls | keep volume create NAME... | keep volume rm NAME...\n       \
        keep network ls | keep network create NAME... | keep network rm NAME...\n       \
        keep pull IMAGE... | keep images | keep rmi IMAGE...\n       \
        keep [--env NAME=VALUE | --memory SIZE | --cpus NUMBER]... PROGRAM [ARGUMENT]...\n       \
        keep --scan PROGRAM\n\n\
        `keep run` starts a container from IMAGE and runs COMMAND in it, or the command the\n\
        image names. IMAGE is a file, a Docker image as `docker save` writes it, or the name\n\
        of an image as Docker takes it (alpine, redis:7, ghcr.io/OWNER/NAME:TAG), which is\n\
        fetched from its registry if it was not fetched before. `keep pull` fetches an image\n\
        anew, `keep images` lists those that were fetched, `keep rmi` takes one away.\n\
        What fetches is a program in a container: $KEEP_PULL, or the file `pull.tar` beside\n\
        keep itself (pull/build.sh builds it).\n\
        The options of `keep run`:\n\n  \
        --kernel KERNEL       the container's kernel (gvisor/build.sh builds it);\n                        \
        without it, $KEEP_KERNEL, or the file `kernel` beside keep itself\n  \
        --env NAME=VALUE      a variable of the environment, over the image's; NAME alone\n                        \
        for the value it has here. --env-file FILE for a file of such lines\n  \
        --add-host NAME:ADDRESS\n                        \
        a name for an address, among the names the container knows\n  \
        --pull always|never   fetch the image anew, or not at all\n  \
        --stop-signal SIGNAL  what keep stop sends, in place of the image's signal\n  \
        --workdir DIRECTORY   where the command starts, in place of the image's\n  \
        --user USER[:GROUP]   who the command runs as, in place of the image's user:\n                        \
        names of the image's /etc/passwd and /etc/group, or numbers\n  \
        --hostname NAME       the container's name for itself\n  \
        --name NAME           the name by which `keep exec` finds the container; without\n                        \
        it, the number of the keep process\n  \
        --detach              the container runs in the background: keep writes its name\n                        \
        and ends, and the container goes on, with no terminal and no\n                        \
        standard input. `keep logs` shows what it writes\n  \
        --entrypoint PROGRAM  the program that gets COMMAND as its arguments, in place\n                        \
        of the image's; none if PROGRAM is empty\n  \
        --network none        no network: the container reaches nothing but itself.\n                        \
        Without this it has one: its connections are made by keep, as this\n                        \
        user, to any address but this machine's own loopback\n  \
        --network NAME        with its network, a network of containers: it reaches the\n                        \
        containers that were put into the network NAME, by their names\n                        \
        (--name, and --network-alias NAME for more), and no others\n  \
        --host-loopback       the container may connect to this machine's own loopback:\n                        \
        in the container it is the address 10.0.2.2\n  \
        --publish [ADDRESS:]PORT:CONTAINER-PORT\n                        \
        connections to PORT of this machine (at ADDRESS, or else at\n                        \
        127.0.0.1, where only this machine reaches it) go to the\n                        \
        container's CONTAINER-PORT\n  \
        --dns ADDRESS         a server the container asks for names, in place of the\n                        \
        ones this machine asks\n  \
        --volume DIRECTORY:PLACE[:ro]\n                        \
        the container gets DIRECTORY of this machine at PLACE, as it is:\n                        \
        what the container writes there is written on this machine at once,\n                        \
        and what changes here, the container reads next. A file that is\n                        \
        mapped into memory is written back when it is synced, closed or\n                        \
        unmapped. With :ro the container only reads there. In place of\n                        \
        DIRECTORY, a name: the volume with that name, a directory that\n                        \
        keep keeps and makes when it is first named. More than once for\n                        \
        more than one\n  \
        --mount type=bind,source=DIRECTORY,target=PLACE[,readonly]\n                        \
        the same, as Docker also writes it; type=volume with a volume's\n                        \
        name as the source; type=tmpfs with no source\n  \
        --tmpfs PLACE         files in memory at PLACE, gone with the container\n  \
        --read-only           the container's own files are not written: only what is in\n                        \
        a volume or in memory\n  \
        --memory SIZE         the container, with its kernel, has at most SIZE of this\n                        \
        machine's memory (512m, 2g). A process that wants more than is\n                        \
        left for processes is ended. A container that takes more than\n                        \
        SIZE all the same is ended as a whole\n  \
        --cpus NUMBER         the container gets NUMBER of a processor (0.5). It never\n                        \
        has more than one\n  \
        --repeatable          the container's clock and random numbers are its own: the\n                        \
        clock starts at a fixed moment, a sleep takes no time, and the\n                        \
        random bytes are always the same, so that every run is the same.\n                        \
        Such a container has no network\n\n\
        If `keep run` is started at a terminal, the container has the terminal: its\n\
        command reads what is typed and can ask for the terminal's size.\n\
        An interrupt, or another signal that asks keep to end, is passed on to the\n\
        container's command the first time. The second one ends keep at once.\n\
        `keep exec` runs another command in the container with the name NAME, which a\n\
        `keep run` of the same user has started: with the container's environment,\n\
        directory and user unless told otherwise, and at a terminal if it is started\n\
        at one. `keep ps` lists the names of the containers that run.\n\
        `keep logs` writes what a container wrote in the background, and with --follow\n\
        what it goes on to write until it is over. `keep stop` sends a container's command\n\
        the signal by which its image asks to be stopped, and ends the container if it is\n\
        still there after SECONDS seconds (10). `keep kill` sends SIGNAL (a number or a\n\
        name like TERM), or without one ends the container at once. `keep rm` takes away\n\
        what a container wrote in the background, and with --force ends it first.\n\
        Options can be written as Docker writes them: --name=NAME, -e NAME=VALUE, -d, -it,\n\
        -v, -p, -w, -u, -h, -m. A container has a terminal if keep is started at one and\n\
        gets its standard input in any case, whether -i and -t are given or not, and\n\
        nothing is left of it when it is over, with --rm or without.\n\
        The form without a word runs a static arm64 Linux program in the sandbox by itself.";
    let usage = || -> ! {
        eprintln!("{USAGE}");
        exit(2);
    };
    // keep ps: the containers of this user that run.
    if args.len() == 2 && args[1] == "ps" {
        match keep::control::names() {
            Ok(names) => names.iter().for_each(|name| println!("{name}")),
            Err(e) => {
                eprintln!("keep: {e}");
                exit(125);
            }
        }
        exit(0);
    }
    // The options of a command, and the words behind them.
    let parsed = |known: &[Known]| {
        let (found, words) = options(&args[2..], known).unwrap_or_else(|e| {
            eprintln!("keep: {e}");
            exit(2);
        });
        (found, 2 + words)
    };
    // keep exec [OPTION]... NAME COMMAND [ARGUMENT]...
    if args.len() > 1 && args[1] == "exec" {
        let (found, at) = parsed(EXEC);
        let mut request: Vec<String> = Vec::new();
        for (option, value) in found {
            if !matches!(option, "--interactive" | "--tty") {
                request.extend([option.to_string(), value]);
            }
        }
        if at + 1 >= args.len() {
            usage();
        }
        request.push("--".into());
        request.extend(args[at + 1..].iter().cloned());
        keep::exec::run(&args[at], request);
    }
    // keep volume ls, keep volume create NAME..., keep volume rm NAME...
    if args.len() > 2 && args[1] == "volume" {
        let names = &args[3..];
        let mut status = 0;
        match (args[2].as_str(), names.is_empty()) {
            ("ls", true) => match keep::volumes::names() {
                Ok(names) => names.iter().for_each(|name| println!("{name}")),
                Err(e) => {
                    eprintln!("keep: {e}");
                    status = 1;
                }
            },
            (command @ ("create" | "rm"), false) => {
                for name in names {
                    let done = if command == "rm" {
                        keep::volumes::remove(name)
                    } else {
                        keep::volumes::directory(name).map(|_| ())
                    };
                    match done {
                        Ok(()) => println!("{name}"),
                        Err(e) => {
                            eprintln!("keep: {e}");
                            status = 1;
                        }
                    }
                }
            }
            _ => usage(),
        }
        exit(status);
    }
    // keep network ls, keep network create NAME..., keep network rm NAME...
    if args.len() > 2 && args[1] == "network" {
        let names = &args[3..];
        let mut status = 0;
        match (args[2].as_str(), names.is_empty()) {
            ("ls", true) => match keep::networks::names() {
                Ok(names) => names.iter().for_each(|name| println!("{name}")),
                Err(e) => {
                    eprintln!("keep: {e}");
                    status = 1;
                }
            },
            (command @ ("create" | "rm"), false) => {
                for name in names {
                    let done = if command == "rm" {
                        keep::networks::remove(name)
                    } else {
                        keep::networks::create(name)
                    };
                    match done {
                        Ok(()) => println!("{name}"),
                        Err(e) => {
                            eprintln!("keep: {e}");
                            status = 1;
                        }
                    }
                }
            }
            _ => usage(),
        }
        exit(status);
    }
    // keep pull IMAGE..., keep rmi IMAGE..., keep images
    if args.len() == 2 && args[1] == "images" {
        match keep::images::names() {
            Ok(names) => names.iter().for_each(|name| println!("{name}")),
            Err(e) => {
                eprintln!("keep: {e}");
                exit(1);
            }
        }
        exit(0);
    }
    if args.len() > 2 && matches!(args[1].as_str(), "pull" | "rmi") {
        let mut status = 0;
        for word in &args[2..] {
            let done = keep::images::Reference::parse(word).and_then(|name| {
                if args[1] == "rmi" {
                    return keep::images::remove(&name).map(|()| name.short());
                }
                let Some(kernel) = the_kernel() else {
                    return Err("no kernel for the container that fetches: set KEEP_KERNEL".into());
                };
                keep::images::pull(&name, &kernel).map(|_| name.short())
            });
            match done {
                Ok(name) => println!("{name}"),
                Err(e) => {
                    eprintln!("keep: {e}");
                    status = 1;
                }
            }
        }
        exit(status);
    }
    // keep logs [--follow] NAME
    if args.len() > 1 && args[1] == "logs" {
        let (found, at) = parsed(&[("--follow", Some('f'), false)]);
        if args.len() != at + 1 {
            usage();
        }
        keep::background::logs(&args[at], !found.is_empty());
    }
    // keep stop [--time SECONDS] NAME..., keep kill [--signal SIGNAL]
    // NAME..., keep rm [--force] NAME...: each name by itself, and the
    // name is written when it is done.
    if args.len() > 1 && matches!(args[1].as_str(), "stop" | "kill" | "rm") {
        let command = args[1].as_str();
        let (found, at) = parsed(match command {
            "stop" => &[("--time", Some('t'), true)],
            "kill" => &[("--signal", Some('s'), true)],
            _ => &[("--force", Some('f'), false)],
        });
        if at >= args.len() {
            usage();
        }
        let given = found.last().map(|(_, value)| value.as_str());
        let seconds = given.map_or(Some(10), |value| value.parse::<u64>().ok());
        let signal = given.map_or(Some(9), keep::background::signal_number);
        let mut status = 0;
        for name in &args[at..] {
            let done = match (command, seconds, signal) {
                ("stop", Some(seconds), _) => keep::background::stop(name, seconds),
                ("stop", None, _) => Err(format!(
                    "--time {}: not a number of seconds",
                    given.unwrap()
                )),
                ("kill", _, Some(signal)) => keep::background::kill(name, signal),
                ("kill", _, None) => Err(format!(
                    "--signal {}: not a signal like TERM or 15",
                    given.unwrap()
                )),
                _ => keep::background::remove(name, !found.is_empty()),
            };
            match done {
                Ok(()) => println!("{name}"),
                Err(e) => {
                    eprintln!("keep: {e}");
                    status = 1;
                }
            }
        }
        exit(status);
    }
    let mut env: Vec<String> = Vec::new();
    // A container has the host's time and random numbers, unless told
    // otherwise. A program by itself has its own.
    let mut real_time = false;
    let container = args.len() > 1 && args[1] == "run";
    // The network of containers that the container is in, if it is in
    // one: the network's directory, and the container's number and name
    // there.
    let mut joined: Option<(std::path::PathBuf, u8, String)> = None;
    keep::more_descriptors();
    keep::outside::tidy_on_panic();
    let args = if container {
        // keep run [OPTION]... IMAGE [COMMAND [ARGUMENT]...]
        let (found, at) = parsed(RUN);
        if at >= args.len() {
            usage();
        }
        // In the background: this program again, without the option, as a
        // process that goes on without this one. Nothing of the container
        // is made here.
        let detach = found.iter().any(|(option, _)| *option == "--detach");
        if detach && found.iter().any(|(option, _)| *option == "--repeatable") {
            eprintln!("keep: --detach: a container with --repeatable has no name to be found by");
            exit(2);
        }
        // The container's kernel: the one that was named, or the one
        // beside keep itself.
        let kernel = found
            .iter()
            .rev()
            .find(|(option, _)| *option == "--kernel")
            .map(|(_, value)| std::path::PathBuf::from(value))
            .or_else(the_kernel)
            .unwrap_or_else(|| {
                eprintln!("keep: no kernel for the container: give --kernel, or set KEEP_KERNEL");
                exit(2);
            });
        // The image: a file, or the name of one that is fetched now if it
        // was not before. The file is what the container is started from,
        // also in the background.
        let pull = found
            .iter()
            .rev()
            .find(|(option, _)| *option == "--pull")
            .map_or("missing", |(_, value)| value.as_str());
        if !matches!(pull, "missing" | "always" | "never") {
            eprintln!("keep: --pull {pull}: always, missing or never");
            exit(2);
        }
        args[at] = image_file(&args[at], &kernel, pull);
        if detach {
            let mut name = None;
            let mut words: Vec<String> = Vec::new();
            for (option, value) in found {
                match option {
                    "--detach" => {}
                    "--name" => name = Some(value),
                    _ if RUN.iter().any(|k| k.0 == option && !k.2) => words.push(option.into()),
                    _ => words.extend([option.to_string(), value]),
                }
            }
            words.extend(args[at..].iter().cloned());
            keep::background::start(name, words);
        }
        let kernel = kernel.to_string_lossy().into_owned();
        // What the container's kernel is told of the container.
        let mut description: Vec<String> = Vec::new();
        real_time = true;
        // A container has a network, unless told otherwise.
        let mut network = true;
        let mut host_loopback = false;
        let mut dns: Vec<String> = Vec::new();
        let mut published: Vec<String> = Vec::new();
        // The network of containers to put it into, and the names it has
        // there beside its own.
        let mut among: Option<String> = None;
        let mut also: Vec<String> = Vec::new();
        // The name `keep exec` finds the container by.
        let mut name = std::process::id().to_string();
        for (option, value) in &found {
            match *option {
                "--repeatable" => real_time = false,
                "--host-loopback" => host_loopback = true,
                "--kernel" => {}
                "--name" => name = value.clone(),
                option @ ("--memory" | "--cpus") => {
                    // The limit is `keep`'s to hold. The container's
                    // kernel is told of the memory, so that it can say no
                    // to a process before `keep` ends the container.
                    if let Some(bytes) = limit(option, value) {
                        // The container's kernel says the same when it is
                        // asked (`withMemory`), but with so little it does
                        // not get that far.
                        if bytes < 240 << 20 {
                            eprintln!(
                                "keep: --memory {value}: a container needs 240m at least, \
                                 192m of them for its kernel"
                            );
                            exit(2);
                        }
                        description.extend(["--memory".into(), bytes.to_string()]);
                    }
                }
                "--network" => match value.as_str() {
                    "none" => network = false,
                    // The network every container has: the way out.
                    "host" | "bridge" | "default" => network = true,
                    // And with it, one that it shares with the containers
                    // that were put into the network of the same name.
                    _ => {
                        network = true;
                        among = Some(value.clone());
                    }
                },
                "--network-alias" => also.push(value.clone()),
                "--dns" => {
                    if value.parse::<std::net::Ipv4Addr>().is_err() {
                        eprintln!("keep: --dns {value}: not an address like 192.0.2.1");
                        exit(2);
                    }
                    dns.push(value.clone());
                }
                "--publish" => {
                    // [ADDRESS:]PORT:PORT-OF-THE-CONTAINER. The port of
                    // this machine is opened here, once, before the
                    // container starts.
                    let parts: Vec<&str> = value.split(':').collect();
                    let (address, port, inside) = match parts[..] {
                        [port, inside] => ("127.0.0.1", port, inside),
                        [address, port, inside] => (address, port, inside),
                        _ => usage(),
                    };
                    let (Ok(address), Ok(port), Ok(inside)) = (
                        address.parse::<std::net::Ipv4Addr>(),
                        port.parse::<u16>(),
                        inside.parse::<u16>(),
                    ) else {
                        usage();
                    };
                    if port == 0 || inside == 0 {
                        eprintln!("keep: --publish {value}: 0 is no port");
                        exit(2);
                    }
                    if let Err(e) = keep::net::publish(address, port) {
                        eprintln!("keep: --publish {value}: {e}");
                        exit(2);
                    }
                    published.push(inside.to_string());
                }
                option @ ("--volume" | "--mount" | "--tmpfs") => {
                    let asked = match option {
                        "--volume" => volume(value),
                        "--mount" => mount(value),
                        // What Docker can be told of such files (their
                        // size, their mode) is not looked at.
                        _ => Ok(Mount::Memory(
                            value.split_once(':').map_or(value.as_str(), |v| v.0).into(),
                        )),
                    };
                    match asked.and_then(|mount| given(mount, &mut description)) {
                        Ok(()) => {}
                        Err(e) => {
                            eprintln!("keep: {option} {value}: {e}");
                            exit(2);
                        }
                    }
                }
                "--read-only" => description.push("--read-only".into()),
                // A variable with its value, or one of this program's
                // own by its name alone; one that is not set here is not
                // set there.
                "--env" => {
                    if let Some(variable) = variable(value) {
                        description.extend(["--env".into(), variable]);
                    }
                }
                // A file of such lines. An empty line and one that starts
                // with `#` say nothing.
                "--env-file" => {
                    let text = std::fs::read_to_string(value).unwrap_or_else(|e| {
                        eprintln!("keep: --env-file {value}: {e}");
                        exit(2);
                    });
                    for line in text.lines().map(str::trim_start) {
                        if !line.is_empty()
                            && !line.starts_with('#')
                            && let Some(variable) = variable(line)
                        {
                            description.extend(["--env".into(), variable]);
                        }
                    }
                }
                // A name for an address, in the container's own list of
                // names. `host-gateway` is this machine, which a container
                // reaches only if it was allowed to.
                "--add-host" => {
                    let (host, address) = value
                        .split_once('=')
                        .or_else(|| value.split_once(':'))
                        .unwrap_or((value, ""));
                    let address = if address == "host-gateway" {
                        "10.0.2.2"
                    } else {
                        address.trim_matches(['[', ']'])
                    };
                    let is_name = !host.is_empty()
                        && host
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b));
                    if !is_name || address.parse::<std::net::IpAddr>().is_err() {
                        eprintln!("keep: --add-host {value}: not NAME:ADDRESS");
                        exit(2);
                    }
                    description.extend(["--add-host".into(), format!("{address}\t{host}")]);
                }
                // The signal that asks the container's command to end, in
                // place of the image's.
                "--stop-signal" => match keep::background::signal_number(value) {
                    Some(number) => {
                        description.extend(["--stop-signal".into(), number.to_string()])
                    }
                    None => {
                        eprintln!("keep: --stop-signal {value}: not a signal");
                        exit(2);
                    }
                },
                // Images for one kind of machine are run here.
                "--platform" => {
                    if !matches!(value.as_str(), "linux/arm64" | "linux/arm64/v8" | "arm64") {
                        eprintln!("keep: --platform {value}: containers are arm64 Linux here");
                        exit(2);
                    }
                }
                // What the container is to be beyond its image: the
                // container's kernel reads these, and knows the image.
                option @ ("--workdir" | "--user" | "--hostname" | "--entrypoint") => {
                    description.extend([option.to_string(), value.clone()])
                }
                // A container has its standard input and, at a terminal,
                // the terminal, and nothing is left of it when it is over:
                // these ask for what is the case.
                _ => {}
            }
        }
        // The image is all of the host's files that the container gets,
        // and only to read: the host layer copies its bytes on request.
        let image = std::fs::File::open(&args[at]).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[at]);
            exit(2);
        });
        keep::host::set_image(image);
        // What comes from other machines is not the same on every run, and
        // takes time that a clock of the container's own does not have.
        if !real_time {
            if host_loopback || !published.is_empty() {
                eprintln!("keep: --repeatable leaves a container no network");
                exit(2);
            }
            network = false;
        }
        if network {
            keep::net::allow(host_loopback);
            description.push("--network".into());
            for port in published {
                description.extend(["--publish".into(), port]);
            }
            // Where the container asks for names: where it was told to,
            // or where this machine asks, or, if this machine asks itself,
            // at a server everyone can ask.
            if dns.is_empty() {
                dns = name_servers();
            }
            if dns.is_empty() {
                dns = vec!["8.8.8.8".into(), "8.8.4.4".into()];
            }
            for server in dns {
                description.extend(["--dns".into(), server]);
            }
        } else if !published.is_empty() {
            eprintln!("keep: --publish needs a network");
            exit(2);
        }
        // The way in for a second command (`keep exec`): a socket of this
        // user's, which the container takes connections on. What comes in
        // there is not the same on every run.
        if real_time {
            let made = keep::control::listen(&name)
                .and_then(|listener| keep::net::control(listener).map_err(|e| e.to_string()));
            match made {
                Ok(handle) => description.extend(["--control".into(), handle.to_string()]),
                Err(e) => {
                    eprintln!("keep: --name {name}: {e}");
                    exit(125);
                }
            }
        }
        // A network of containers: this one is a member from now on,
        // under the name whose socket was just made, and is given the
        // network's directory to read, as the last of its directories.
        if let Some(among) = among {
            if !network || !real_time {
                eprintln!("keep: --network {among}: the container has no network");
                exit(2);
            }
            let made = keep::networks::join(&among, &name, &also).and_then(|(dir, slot)| {
                let opened = keep::files::open_directory(&dir)
                    .map_err(|e| format!("{}: {e}", dir.display()))?;
                let handle = keep::files::add_directory(opened, true);
                Ok((dir, slot, handle))
            });
            match made {
                Ok((dir, slot, handle)) => {
                    description.extend(["--peers".into(), format!("{handle}:{among}")]);
                    keep::net::join(dir.clone(), among);
                    joined = Some((dir, slot, name.clone()));
                }
                Err(e) => {
                    eprintln!("keep: {e}");
                    exit(125);
                }
            }
        } else if !also.is_empty() {
            eprintln!("keep: --network-alias needs a network of containers (--network NAME)");
            exit(2);
        }
        // The kernel's own log, for whoever asks for it (`KERNEL_LOG=1`),
        // and in it the applications' system calls (`KERNEL_STRACE=1`);
        // the image unpacked into memory (`KERNEL_UNPACK=1`), where it
        // is otherwise read where it lies; and a kernel that hears a
        // request to stop and does nothing (`KERNEL_DEAF=1`), for the tests
        // of what `keep stop` does then.
        for name in [
            "KERNEL_LOG",
            "KERNEL_STRACE",
            "KERNEL_UNPACK",
            "KERNEL_DEAF",
        ] {
            if let Ok(value) = std::env::var(name) {
                env.push(format!("{name}={value}"));
            }
        }
        let mut all = vec![kernel];
        all.extend(description);
        all.push("--".into());
        all.extend(args.split_off(at + 1));
        all
    } else {
        // keep [--env NAME=VALUE | --memory SIZE | --cpus NUMBER]... PROGRAM
        // [ARGUMENT]...
        let mut at = 1;
        while at + 1 < args.len() {
            match args[at].as_str() {
                "--env" => env.push(args[at + 1].clone()),
                option @ ("--memory" | "--cpus") => {
                    limit(option, &args[at + 1]);
                }
                _ => break,
            }
            at += 2;
        }
        if at >= args.len() || args[at].starts_with("--") {
            usage();
        }
        args.split_off(at)
    };
    let file = std::fs::read(&args[0]).unwrap_or_else(|e| {
        eprintln!("keep: {}: {e}", args[0]);
        exit(2);
    });
    let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let env_refs: Vec<&str> = env.iter().map(String::as_str).collect();
    let mut keep = Keep::load(&file, &arg_refs, &env_refs).unwrap_or_else(|e| {
        eprintln!("keep: {}: {e}", args[0]);
        exit(2);
    });
    // The program is in its sandbox now: the copy that was read is not
    // needed any more, and a container's kernel is not small.
    drop(file);
    // `KEEP_TRACE=1` lists the program's system calls when it has stopped.
    if real_time {
        keep.real_time();
    }
    // `KEEP_TRACE=live` shows each one as it is made.
    let trace = std::env::var_os("KEEP_TRACE").is_some();
    if std::env::var("KEEP_TRACE").is_ok_and(|v| v == "live") {
        keep.trace_live();
    } else if trace {
        keep.trace();
    }
    // `KEEP_EMULATED=N` lists the N instruction words that were emulated
    // most often, when the program has stopped.
    let emulated: Option<usize> = std::env::var("KEEP_EMULATED")
        .ok()
        .and_then(|v| v.parse().ok());
    if emulated.is_some() {
        keep.count_emulated();
    }
    // A container that is started at a terminal has it for its own.
    if container {
        keep::outside::take_terminal();
    }
    let stop = keep.run();
    // The container is over: it is no member of its network any more.
    if let Some((dir, slot, name)) = &joined {
        keep::networks::leave(dir, *slot, name);
    }
    keep::outside::give_back_terminal();
    if trace {
        for (nr, a, result) in keep.traced() {
            eprintln!(
                "keep: syscall {nr}({:#x}, {:#x}, {:#x}, {:#x}) = {:#x}",
                a[0], a[1], a[2], a[3], result
            );
        }
        for path in keep.missing() {
            eprintln!("keep: no file {path}");
        }
    }
    // `KEEP_MEMORY=1` says how much memory the tenant had in the end.
    if trace || std::env::var_os("KEEP_MEMORY").is_some() {
        let (own, objects, code, kept) = keep::host::memory_used_as();
        eprintln!(
            "keep: {} bytes of memory at the end: {own} of the sandboxes' own, \
             {objects} in memory objects, {code} of translated code, {kept} of keep's own",
            keep::host::memory_used()
        );
    }
    // `KEEP_COUNTS=1` says how often the nucleus was entered, and what for:
    // by the program in the first sandbox, and by its applications.
    if std::env::var_os("KEEP_COUNTS").is_some() {
        let c = keep.counts();
        for (what, n) in [
            ("system calls", c.syscalls),
            ("turns that ran out", c.fuel),
            ("jumps to a block that was there", c.found),
            ("jumps to code with no block yet", c.new),
            ("instructions to emulate", c.emulated),
            ("faults", c.faults),
        ] {
            eprintln!("keep: entries for {what}: {} and {}", n[0], n[1]);
        }
        let [made, dropped, instructions, words] = keep.blocks();
        eprintln!(
            "keep: {made} blocks translated, {instructions} instructions into {words} words; \
             {dropped} blocks dropped because their code changed"
        );
    }
    if let Some(n) = emulated {
        for (w, count) in keep.emulated().into_iter().take(n) {
            eprintln!("keep: emulated {w:#010x} {count} times");
        }
    }
    for (pc, word) in keep.untranslated() {
        match word {
            Some(w) => eprintln!(
                "keep: an application came to instruction {w:#010x} at {pc:#x}, which is not translated yet"
            ),
            None => eprintln!("keep: an application came to {pc:#x}, where no instruction is"),
        }
    }
    // Exit statuses for a program that did not exit by itself follow what a
    // shell reports for a signal: 128 + the signal's number on Linux.
    match stop {
        Stop::Exit(code) => exit(code),
        Stop::Fault {
            signal,
            addr,
            in_region,
        } => {
            let what = match signal {
                keep::ILLEGAL_INSTRUCTION => "ran an undefined instruction in the code cache",
                _ if in_region => "touched memory it does not have",
                _ => "faulted outside its region",
            };
            eprintln!("keep: the program {what} (address {addr:#x}); stopped");
            exit(128 + 11);
        }
        Stop::Unsupported { pc, word: Some(w) } => {
            eprintln!("keep: instruction {w:#010x} at {pc:#x} is not translated yet; stopped");
            exit(128 + 4);
        }
        Stop::Unsupported { pc, word: None } => {
            eprintln!("keep: the program jumped to {pc:#x}, where it has no memory; stopped");
            exit(128 + 11);
        }
        Stop::BadJump { pc } => {
            eprintln!("keep: the program jumped to {pc:#x}, which is not a code address; stopped");
            exit(128 + 11);
        }
        Stop::Deadlock => {
            eprintln!("keep: every thread of the program waits for another; stopped");
            exit(70);
        }
        Stop::Denied => {
            eprintln!("keep: supervisor bug: the gate did not let the program go on; stopped");
            exit(70);
        }
        Stop::Refused { at, word } => {
            eprintln!(
                "keep: translator bug: the checker refused {word:#010x}, emitted for code-cache address {at:#x}; stopped"
            );
            exit(70);
        }
    }
}
