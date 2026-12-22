//! The shipped binary (CUTOVER, design §7.1): `start` boots the verified `Server` over the shipped units, then
//! `shell::run` turns it forever. Everything past `start` is verified code.
#![cfg_attr(feature = "nostd", no_std, no_main)]
use shell::units_g::qsg_needs::ShippedUnits;

#[cfg(not(feature = "nostd"))]
fn main() {
    let mut cfg = None;
    match os::start::<ShippedUnits<'_>>(os::inputs(), &mut cfg) {
        Ok((s, mut io)) => shell::run(s, &mut io),
        Err(e) => {
            eprintln!("server: {e}");
            std::process::exit(1)
        },
    }
}

/// What `rt`'s start-up code calls; the result is the exit code.
#[cfg(feature = "nostd")]
#[no_mangle]
fn rt_main(args: &[&'static [u8]], doitm: bool) -> u32 {
    // design D9: read back, not assumed
    rt::sys::log(if doitm {
        b"constant-time mode DOITM: on at start-up, read back with RDDOITM\n" as &[u8]
    } else {
        b"constant-time mode DOITM: not confirmed, P-CPU's condition covers it\n"
    });
    let mut cfg = None;
    match os::start::<ShippedUnits<'_>>(os::inputs(args), &mut cfg) {
        Ok((s, mut io)) => {
            shell::run(s, &mut io);
            0
        },
        Err(e) => {
            rt::sys::log(b"server: ");
            rt::sys::log(e.as_bytes());
            rt::sys::log(b"\n");
            1
        },
    }
}
