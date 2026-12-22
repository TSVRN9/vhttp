//! ct-front (TRUSTED, I/O only): the verified `ctmir::front` says which files a call reads (`reads`) and what its outcome
//! is (`run`: the files to write, the text to print, the exit code). This reads, writes, prints and exits as they say.
//! The usage is `ctmir::front`'s.
use std::ffi::OsString;
use std::io::Write;
use std::os::unix::ffi::OsStringExt;

fn or_die<T>(path: &[u8], r: std::io::Result<T>) -> T {
    r.unwrap_or_else(|e| {
        eprintln!("ct-front: {}: {e}", String::from_utf8_lossy(path));
        std::process::exit(1)
    })
}

fn os(path: &[u8]) -> OsString { OsString::from_vec(path.to_vec()) }

fn main() {
    let args: Vec<Vec<u8>> = std::env::args_os().skip(1).map(OsString::into_vec).collect();
    let files = ctmir::front::reads(&args).iter().map(|p| or_die(p, std::fs::read(os(p)))).collect();
    let o = ctmir::front::run(&args, files);
    for (p, b) in &o.writes {
        or_die(p, std::fs::write(os(p), b));
    }
    or_die(b"stdout", std::io::stdout().write_all(&o.out));
    or_die(b"stderr", std::io::stderr().write_all(&o.err));
    std::process::exit(i32::from(o.code))
}
