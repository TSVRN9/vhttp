//! The static executable without std and libc (docs/x86/runtime.md): `_start` (start.s) calls `rt_start`. The server is the
//! library; what is not verified is here and in `glue`, listed in docs/x86/runtime.md §6.
#![no_std]
#![no_main]
mod glue;
mod calls;
use glue::{Asm, Heap};
use vstd::prelude::Tracked;

core::arch::global_asm!(include_str!("mem.s"), include_str!("start.s"), options(att_syntax));

#[global_allocator]
static HEAP: Heap = Heap;

/// `rt::start::begin`'s requires is what `x86::rt_boot::booted` proves of this state: `recs` is `rt_recs`, mapped and writable.
#[no_mangle]
extern "C" fn rt_start(recs: *mut [u64; 512], mode: u64) -> ! {
    rt::start::begin::<Asm>(recs, mode, Tracked::assume_new(), Tracked::assume_new());
    <Asm as rt::sys::Wrap>::exit(shell::host::program(calls::Calls).0 as u32)
}

/// Prints where, then exits: nothing unwinds.
#[panic_handler]
fn panic(p: &core::panic::PanicInfo) -> ! {
    match p.location() {
        Some(l) => rt::sys::die::<Asm>(l.file().as_bytes(), l.line() as u64, 101),
        None => rt::sys::die::<Asm>(b"panic", 0, 101),
    }
}
