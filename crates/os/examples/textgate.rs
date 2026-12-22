//! The text gates' `main` (scripts/textgate.sh): `inputs` reads the arguments and the files they name, the verified
//! `textgate::gate::run` decides, and this prints its bytes. Exit 0 only on `Ok`, 255 on `Pins`, 1 on `Fail`.
use std::io::Write;
use textgate::gate::{run, Verdict};

fn main() {
    let (args, files) = inputs();
    let (code, text) = match run(&args, &files) {
        Verdict::Ok(t) => (0, t),
        Verdict::Pins(t) => (255, t),
        Verdict::Fail(t) => (1, t),
    };
    let wrote = std::io::stdout().write_all(&text).is_ok();
    std::process::exit(if wrote { code } else { 1 })
}

/// The inputs, forwarded as bytes: every argument, and for each one the contents of the regular file it
/// names (empty when it names none). The verified gate decides what they mean.
fn inputs() -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let files = args
        .iter()
        .map(|a| match std::fs::metadata(a) {
            Ok(m) if m.is_file() => std::fs::read(a).unwrap_or_default(),
            _ => Vec::new(),
        })
        .collect();
    (args.into_iter().map(|a| a.into_encoded_bytes()).collect(), files)
}
