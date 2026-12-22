//! The calls into the assembly (rt.s), one line each: the runtime's boundary, and the allocator's entry points on the records
//! that `rt::alloc::init` set. docs/x86/runtime.md §6 lists each with what will take its place.
extern crate alloc;
use core::alloc::{GlobalAlloc, Layout};
use rt::sys::{Kern, Wrap, A};
use vstd::prelude::Tracked;

core::arch::global_asm!(include_str!("rt.s"), options(att_syntax));

extern "C" {
    static mut rt_recs: [u64; 512];
    fn rt_alloc(recs: *mut [u64; 512], size: usize, align: usize) -> *mut u8;
    fn rt_free(recs: *mut [u64; 512], p: *mut u8, size: usize, align: usize);
    pub(crate) fn rt_sys6(nr: u64, a0: *mut u8, a1: *mut u8, a2: *mut u8, a3: *mut u8, a4: *mut u8, a5: *mut u8) -> u64;
    fn rt_exit(code: u32) -> !;
}

pub struct Asm;

/// What goes into the register: a buffer's pointer, not its address, so that the call has the right to its bytes (`sem_eff_sys::named`).
fn reg(x: A<'_>) -> *mut u8 { match x { A::N(n) => core::ptr::without_provenance_mut(n as usize), A::R(b) => b.as_ptr() as *mut u8, A::W(b) => b.as_mut_ptr() } }

impl Wrap for Asm {
    fn sys6(nr: u64, a: A<'_>, b: A<'_>, c: A<'_>, d: A<'_>, e: A<'_>, f: A<'_>, _: Tracked<&mut Kern<Asm>>) -> u64 {
        // SAFETY: the trait's requires: the call's row of `x86::sys` holds, whatever the addresses are.
        unsafe { rt_sys6(nr, reg(a), reg(b), reg(c), reg(d), reg(e), reg(f)) }
    }

    fn exit(code: u32) -> ! {
        // SAFETY: takes no pointer and does not return.
        unsafe { rt_exit(code) }
    }
}

/// The arguments, read from /proc/self/cmdline.
pub fn args() -> alloc::vec::Vec<alloc::vec::Vec<u8>> { rt::start::args::<Asm>(Tracked::assume_new()) }

pub struct Heap;

// SAFETY: `x86::alloc::alloc_contract`: blocks are live-disjoint, aligned and long enough, and nothing writes to them. The
// process has one thread and no signal handler.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { rt_alloc(&raw mut rt_recs, l.size(), l.align()) } }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { rt_free(&raw mut rt_recs, p, l.size(), l.align()) } }
}
