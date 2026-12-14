//! ct-front (TRUSTED, I/O only): reads the dump and manifest files, calls the verified
//! `ctmir::pipeline::pipeline` once, and writes its `Ok` report to the out-file, or its `Err` to
//! stderr with exit 1. It decides nothing.
//!
//! Usage: `ct-front <check | cost | costrel | selftest=<vectors>> <dump.json> <out-file> <manifest>...`, or
//! `ct-front e9=<manifest> <dump.json> <out-file> <dump.json>...` (E9 over one run's dumps, `ctmir::e9_run::e9_pipeline`:
//! exit 0 when E9 holds everywhere, 3 when the report holds a failure, 1 on no report), or
//! `ct-front taint=<taint-file>,<manifest>,... <dump.json> <out-file> <dump.json>...` (the secret-reach check over one
//! run's dumps, `ctmir::taint_vd::taint_pipeline`: exit 0 when it holds, 3 when the report holds a failure, 1 on no report), or
//! `ct-front asm=<elf> <dump.json> <out-file> <dump.json>.. -- <manifest>..` (CT-ASM over the executable's machine code,
//! `ctasm::pipeline::asm_pipeline`: exit 0 when the report holds no `reject` line, 3 when it does, 1 on no report), or
//! `ct-front reach=<paths-file> <dump.json> <out-file> <dump.json>..` (which listed paths no code of the shipped build can
//! run, `ctmir::reach::reach_pipeline`: one `reach <path> unreached` line each; exit 0, 1 on no report).
use ctmir::pipeline::{pipeline, Mode};
use std::process::exit;

fn die(msg: &str) -> ! {
    eprintln!("ct-front: {msg}");
    exit(1)
}

fn read(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| die(&format!("{path}: {e}")))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(elf) = args[0].strip_prefix("asm=") {
        let sep = args.iter().position(|a| a == "--").unwrap_or_else(|| die("asm= needs `-- <manifest>..`"));
        if sep < 3 { die("usage: ct-front asm=<elf> <dump.json> <out-file> <dump.json>.. -- <manifest>..") }
        let (elf, dumps) = (read(elf), std::iter::once(&args[1]).chain(&args[3..sep]).map(|p| read(p)).collect::<Vec<_>>());
        let manifests: Vec<Vec<u8>> = args[sep + 1..].iter().map(|p| read(p)).collect();
        match ctasm::pipeline::asm_pipeline(&elf, &dumps, &manifests) {
            Ok(report) => {
                std::fs::write(&args[2], &report).unwrap_or_else(|e| die(&format!("{}: {e}", args[2])));
                // a reject line carries no claim; the gate fails on any (the report's line grammar, ctasm::pipeline)
                if report.split(|&b| b == b'\n').any(|l| l.starts_with(b"reject ")) { exit(3) }
            }
            Err(e) => die(&String::from_utf8_lossy(&e)),
        }
        return;
    }
    if let Some(paths) = args[0].strip_prefix("reach=") {
        if args.len() < 3 { die("usage: ct-front reach=<paths-file> <dump.json> <out-file> <dump.json>..") }
        let (paths, dumps) = (read(paths), std::iter::once(&args[1]).chain(&args[3..]).map(|p| read(p)).collect::<Vec<_>>());
        match ctmir::reach::reach_pipeline(&dumps, &paths) {
            Ok(report) => std::fs::write(&args[2], report).unwrap_or_else(|e| die(&format!("{}: {e}", args[2]))),
            Err(e) => die(&String::from_utf8_lossy(&e)),
        }
        return;
    }
    if args.len() < 4 && !(args.len() == 3 && (args[0].starts_with("e9=") || args[0].starts_with("taint="))) {
        die("usage: ct-front <check | cost | costrel | selftest=<vectors>> <dump.json> <out-file> <manifest>... | e9=<manifest> <dump.json> <out-file> <dump.json>...");
    }
    if let Some(man) = args[0].strip_prefix("e9=") {
        let (man, dumps) = (read(man), std::iter::once(&args[1]).chain(&args[3..]).map(|p| read(p)).collect::<Vec<_>>());
        match ctmir::e9_run::e9_pipeline(&dumps, &man) {
            Ok((report, all)) => {
                std::fs::write(&args[2], report).unwrap_or_else(|e| die(&format!("{}: {e}", args[2])));
                // E9 incomplete (a failing root, static, entry stub or global asm): the report says which
                if !all { exit(3) }
            }
            Err(e) => die(&String::from_utf8_lossy(&e)),
        }
        return;
    }
    if let Some(files) = args[0].strip_prefix("taint=") {
        let mut files = files.split(',');
        let tfile = read(files.next().unwrap_or_else(|| die("taint= needs a taint file")));
        let manifests: Vec<Vec<u8>> = files.map(|p| read(p)).collect();
        let dumps = std::iter::once(&args[1]).chain(&args[3..]).map(|p| read(p)).collect::<Vec<_>>();
        match ctmir::taint_vd::taint_pipeline(&dumps, &tfile, &manifests) {
            Ok((report, ok)) => {
                std::fs::write(&args[2], report).unwrap_or_else(|e| die(&format!("{}: {e}", args[2])));
                if !ok { exit(3) }
            }
            Err(e) => die(&String::from_utf8_lossy(&e)),
        }
        return;
    }
    let mode = match args[0].as_str() {
        "check" => Mode::Check,
        "cost" => Mode::Cost,
        "costrel" => Mode::CostRel,
        m => match m.strip_prefix("selftest=") {
            Some(v) => Mode::Selftest(read(v)),
            None => die(&format!("unknown mode {m:?}")),
        },
    };
    let dump = read(&args[1]);
    let manifests: Vec<Vec<u8>> = args[3..].iter().map(|p| read(p)).collect();
    match pipeline(&dump, &manifests, &mode) {
        Ok(report) => std::fs::write(&args[2], report).unwrap_or_else(|e| die(&format!("{}: {e}", args[2]))),
        Err(e) => die(&String::from_utf8_lossy(&e)),
    }
}
