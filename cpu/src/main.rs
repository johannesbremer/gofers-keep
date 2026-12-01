//! `cpu [--seed N] [--each N]`: run words of every kind the checker's
//! decoder reads on this machine, and print what the machine did, a line
//! for each word. `cpu_oracle` (`sfi-arm64/CpuOracle.lean`) compares the
//! lines with the model.

fn main() {
    let mut seed = 1u64;
    let mut each = 200usize;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let value = args.next().and_then(|v| v.parse::<u64>().ok());
        match (arg.as_str(), value) {
            ("--seed", Some(v)) => seed = v,
            ("--each", Some(v)) => each = v as usize,
            _ => {
                eprintln!("usage: cpu [--seed N] [--each N]");
                std::process::exit(2);
            }
        }
    }
    let (lines, none) = cpu::lines(seed, each);
    println!(
        "# {} {}, seed {seed}, {each} words of each of {} patterns",
        std::env::consts::OS,
        std::env::consts::ARCH,
        cpu::patterns().len()
    );
    for line in &lines {
        println!("{line}");
    }
    for label in &none {
        eprintln!("cpu: no word of the pattern {label} could be made");
    }
    eprintln!("cpu: {} words run", lines.len());
}
