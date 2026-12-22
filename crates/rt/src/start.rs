//! What `_start` (start.s) calls, with the image relocated and its relocated constants read-only.
use liballoc::vec::Vec;

/// The program: its arguments after the first, and whether the constant-time mode reads as on (docs/x86/design.md D9).
#[cfg(feature = "exe")]
extern "Rust" {
    fn rt_main(args: &[&'static [u8]], doitm: bool) -> u32;
}

/// # Safety
/// `sp` is the kernel's initial stack pointer: argc, then that many pointers to NUL-terminated strings.
#[cfg(feature = "exe")]
#[no_mangle]
unsafe extern "C" fn rt_start(sp: *const usize, mode: u64) -> ! {
    unsafe {
        super::alloc::init();
        let args = args(sp);
        let r = rt_main(&args, mode & 1 == 1);
        super::sys::exit(r)
    }
}

/// # Safety
/// As `rt_start`.
pub unsafe fn args(sp: *const usize) -> Vec<&'static [u8]> {
    unsafe {
        let n = *sp;
        let mut out = Vec::new();
        for i in 1..n {
            let p = *sp.add(1 + i) as *const u8;
            let mut k = 0;
            while *p.add(k) != 0 { k += 1; }
            out.push(core::slice::from_raw_parts(p, k));
        }
        out
    }
}
