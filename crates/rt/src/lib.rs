//! What the static executable has instead of std and libc (docs/x86/design.md D8, docs/x86/runtime.md): start-up, the
//! system calls the server makes, the allocator and the panic handler. The instruction sequences are in the `.s` files; the
//! model checks their bytes in the linked image (`x86::mem`, `x86::alloc`, `x86::rt_sys`).
#![cfg_attr(not(test), no_std)]
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern crate alloc as liballoc;
pub mod alloc;
pub mod sockaddr;
pub mod start;
pub mod sys;

core::arch::global_asm!(include_str!("rt.s"), options(att_syntax));
#[cfg(feature = "exe")]
core::arch::global_asm!(include_str!("mem.s"), include_str!("start.s"), options(att_syntax));

/// Prints where, then exits: nothing unwinds.
#[cfg(feature = "exe")]
#[panic_handler]
fn panic(p: &core::panic::PanicInfo) -> ! {
    match p.location() {
        Some(l) => sys::die(l.file().as_bytes(), l.line() as u64, 101),
        None => sys::die(b"panic", 0, 101),
    }
}
