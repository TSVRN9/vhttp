//! The text gates' `main` (scripts/textgate.sh): `os::inputs` reads the arguments and the files they name, the verified
//! `textgate::gate::run` decides, and this prints its bytes. Exit 0 only on `Ok`, 255 on `Pins`, 1 on `Fail`.
use std::io::Write;
use textgate::gate::{run, Verdict};

fn main() {
    let (args, files) = os::inputs();
    let (code, text) = match run(&args, &files) {
        Verdict::Ok(t) => (0, t),
        Verdict::Pins(t) => (255, t),
        Verdict::Fail(t) => (1, t),
    };
    let wrote = std::io::stdout().write_all(&text).is_ok();
    std::process::exit(if wrote { code } else { 1 })
}
