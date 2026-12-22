//! What calls do, counted, never timed (C15, cat-C15-ratio): allocations, requested bytes, bytes copied, and instructions
//! executed. Two ways to see a copy, because the crates copy in two ways:
//! - `memcpy` and `memmove` (slice copies, `Vec` growth, moved values): this binary defines both symbols, so every call of
//!   the linked Rust code lands here and its length is added.
//! - byte loops (`byteq`'s buffers push one byte at a time): no hook sees one, so instructions stand for them. A probed
//!   call is single-stepped (x86-64's trap flag; each instruction raises SIGTRAP, whose handler adds one). The two symbols
//!   copy with `rep movsb`, which traps per byte, so a copy costs at least one step per byte either way.
//! Exact and deterministic: load never moves a count. Used by crates/quic/tests/{ratio,h3_server_g}.rs and
//! crates/h3/tests/ratio.rs.
use std::alloc::{GlobalAlloc, Layout, System};
use std::arch::asm;
use std::cell::Cell;
use std::ffi::c_void;
use std::sync::Once;

#[cfg(not(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu")))]
compile_error!("the step counter uses the x86-64 trap flag and glibc's sigaction");

thread_local! {
    static ALLOCS: Cell<usize> = const { Cell::new(0) };
    static BYTES: Cell<usize> = const { Cell::new(0) };
    static COPIED: Cell<usize> = const { Cell::new(0) };
    static STEPS: Cell<usize> = const { Cell::new(0) };
}

fn bump(c: &'static std::thread::LocalKey<Cell<usize>>, n: usize) {
    let _ = c.try_with(|x| x.set(x.get() + n));
}

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        bump(&ALLOCS, 1);
        bump(&BYTES, l.size());
        System.alloc(l)
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        bump(&ALLOCS, 1);
        bump(&BYTES, l.size());
        System.alloc_zeroed(l)
    }
    /// A growth may move the block: its new size is requested and the old bytes count as copied.
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        bump(&ALLOCS, 1);
        bump(&BYTES, n);
        bump(&COPIED, l.size().min(n));
        System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

#[no_mangle]
unsafe extern "C" fn memcpy(d: *mut c_void, s: *const c_void, n: usize) -> *mut c_void {
    bump(&COPIED, n);
    asm!("rep movsb", inout("rcx") n => _, inout("rdi") d => _, inout("rsi") s => _, options(nostack, preserves_flags));
    d
}

#[no_mangle]
unsafe extern "C" fn memmove(d: *mut c_void, s: *const c_void, n: usize) -> *mut c_void {
    let (a, b) = (d as usize, s as usize);
    if a <= b || a >= b.wrapping_add(n) {
        return memcpy(d, s, n);
    }
    bump(&COPIED, n);
    // overlapping with the destination above the source: last byte first
    asm!("std", "rep movsb", "cld", inout("rcx") n => _, inout("rdi") a.wrapping_add(n).wrapping_sub(1) => _,
        inout("rsi") b.wrapping_add(n).wrapping_sub(1) => _, options(nostack));
    d
}

/// glibc's x86-64 `struct sigaction`.
#[repr(C)]
struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

extern "C" {
    fn sigaction(sig: i32, new: *const SigAction, old: *mut SigAction) -> i32;
}

extern "C" fn on_trap(_: i32) {
    bump(&STEPS, 1);
}

fn install() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let a = SigAction { handler: on_trap as *const () as usize, mask: [0; 16], flags: 0, restorer: 0 };
        const SIGTRAP: i32 = 5;
        assert_eq!(unsafe { sigaction(SIGTRAP, &a, std::ptr::null_mut()) }, 0);
    });
}

/// Sets or clears this thread's trap flag (bit 8 of RFLAGS).
#[inline(always)]
fn trap(on: bool) {
    unsafe {
        if on {
            asm!("pushfq", "or dword ptr [rsp], 0x100", "popfq");
        } else {
            asm!("pushfq", "and dword ptr [rsp], 0xfffffeff", "popfq");
        }
    }
}

/// The work of the calls made through `run` and `probe`: allocations, requested bytes and copied bytes in all, and the
/// instructions of the probed call that executed the most.
#[derive(Default)]
pub struct Meter([usize; 4]);

const WHAT: [&str; 3] = ["allocations", "requested bytes", "copied bytes"];
/// Per counter, what a difference may exceed its bound by: a tree or buffer that crosses a size step between two n.
const SLACK: [usize; 3] = [32, 4096, 4096];
/// Instructions one more unit of history may add to a probed call. A loop over the history takes 9 per byte in a
/// test build (opt-level 1; `counters_catch_quadratic`), a deeper range tree under 1 (measured over the ratio tests).
const PER_UNIT: usize = 4;
/// Instructions a probed call may add whatever n is: a few tree levels, where a unit is a stream or a SETTINGS pair.
const LEVELS: usize = 4096;

fn now() -> [usize; 4] {
    [&ALLOCS, &BYTES, &COPIED, &STEPS].map(|c| c.with(|x| x.get()))
}

impl Meter {
    /// Runs `f` and adds its work; what the test does outside (inputs, assertions) is not counted.
    pub fn run<R>(&mut self, f: impl FnOnce() -> R) -> R {
        let a = now();
        let r = f();
        let b = now();
        for i in 0..3 {
            self.0[i] += b[i] - a[i];
        }
        r
    }

    /// `run`, single-stepped: for a call of fixed size made after n bytes of history.
    pub fn probe<R>(&mut self, f: impl FnOnce() -> R) -> R {
        install();
        let a = now()[3];
        let r = self.run(|| {
            trap(true);
            let r = f();
            trap(false);
            r
        });
        self.0[3] = self.0[3].max(now()[3] - a);
        r
    }

    /// `probe` if `p`, else `run`.
    pub fn call<R>(&mut self, p: bool, f: impl FnOnce() -> R) -> R {
        if p { self.probe(f) } else { self.run(f) }
    }
}

/// The work of `op` at n, 2n and 4n.
pub fn ratios(n: usize, op: impl Fn(usize, &mut Meter)) -> [[usize; 4]; 3] {
    [n, 2 * n, 4 * n].map(|m| {
        let mut w = Meter::default();
        op(m, &mut w);
        w.0
    })
}

/// What grows too fast in `r`, the work at n, 2n, 4n:
/// - a total that is more than linear: the work added from 2n to 4n is over 2.5 times the work added from n to 2n (linear:
///   2, quadratic: 4). Of differences, so a constant term hides nothing; the half above 2 is for the range trees' `log n`.
/// - a probed call that loops over its history: from n to 4n it executes `PER_UNIT` instructions more for each of the 3n
///   units of history added, and `LEVELS`; O(d + log n) with d fixed adds a few tree levels. (A `memcpy` of the history in every call is
///   the copied bytes' to catch.)
pub fn over(n: usize, r: &[[usize; 4]; 3]) -> Vec<String> {
    let mut f: Vec<String> = (0..3)
        .filter(|&i| 2 * r[2][i].saturating_sub(r[1][i]) > 5 * r[1][i].saturating_sub(r[0][i]) + 2 * SLACK[i])
        .map(|i| format!("{} {:?}", WHAT[i], r.map(|w| w[i])))
        .collect();
    if r[2][3] >= r[0][3] + PER_UNIT * 3 * n + LEVELS {
        f.push(format!("instructions of one call {:?}", r.map(|w| w[3])));
    }
    f
}

/// `op`'s totals are linear at n, 2n, 4n, and its probed calls, if any, do not grow with n.
pub fn linear(name: &str, n: usize, op: impl Fn(usize, &mut Meter)) {
    let r = ratios(n, &op);
    eprintln!("{name} n={n}: [allocations, requested, copied, instructions of a probed call] at n, 2n, 4n: {r:?}");
    assert!(over(n, &r).is_empty(), "{name}: grows too fast at n = {n}, 2n, 4n: {:?}", over(n, &r));
}
