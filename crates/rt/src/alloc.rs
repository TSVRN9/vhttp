//! The global allocator: `rt_alloc` and `rt_free` (rt.s, proved in `x86::alloc`) on the 64 records of `heap::setup`,
//! which `init` fills from one reserved region per size class. The server has one thread and no signal handler.
use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use heap::setup::{map_len_x, same_class, set_class};

extern "C" {
    fn rt_alloc(recs: *mut u64, size: usize, align: usize) -> *mut u8;
    fn rt_free(recs: *mut u64, p: *mut u8, size: usize, align: usize);
}

#[repr(C, align(64))]
struct Records(UnsafeCell<[u64; 512]>);
// SAFETY: the process has one thread.
unsafe impl Sync for Records {}

static RECS: Records = Records(UnsafeCell::new([0; 512]));

/// The largest area reserved per class, 2^36 bytes, and the least that start-up accepts for the classes up to 2^16.
const LG: u32 = 36;
const LG_MIN: u32 = 22;

/// Reserves each class's region. A class of blocks as large as its area can hold stays empty, and a request for it fails.
/// The kernel may refuse a large reservation (overcommit modes 0 and 2, RLIMIT_AS), so each halves until it is granted.
///
/// # Safety
/// Called once, before the first allocation.
pub unsafe fn init() {
    // SAFETY: nothing else refers to the records yet.
    let w = unsafe { &mut *RECS.0.get() };
    let mut lg = LG;
    for b in 3..LG as usize {
        while lg >= LG_MIN && lg as usize > b {
            let n = map_len_x(b, lg);
            if n != 0 {
                if let Ok(p) = super::sys::mmap(n) {
                    if set_class(w, b, lg, p) { break; }
                }
            }
            lg -= 1;
        }
        if b < 16 && lg < LG_MIN {
            super::sys::die(b"cannot reserve memory, class", b as u64, 1);
        }
    }
}

pub struct Heap;

// SAFETY: `x86::alloc::alloc_contract`: blocks are live-disjoint, aligned and long enough, and nothing writes to them.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { rt_alloc(RECS.0.get().cast(), l.size(), l.align()) } }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { rt_free(RECS.0.get().cast(), p, l.size(), l.align()) } }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        if same_class(l.size() as u64, n as u64, l.align() as u64) {
            return p;
        }
        // SAFETY: the caller's contract gives `n > 0` and that `n` rounded up to the alignment does not overflow.
        unsafe {
            let q = self.alloc(Layout::from_size_align_unchecked(n, l.align()));
            if !q.is_null() {
                core::ptr::copy_nonoverlapping(p, q, if n < l.size() { n } else { l.size() });
                self.dealloc(p, l);
            }
            q
        }
    }
}

#[cfg(feature = "exe")]
#[global_allocator]
static HEAP: Heap = Heap;

#[cfg(test)]
mod tests {
    use super::*;

    /// Random requests: live blocks are aligned and disjoint, keep their bytes, and `realloc` keeps the common prefix.
    #[test]
    fn blocks() {
        // SAFETY: once, before any allocation from `Heap`.
        unsafe { init() };
        let h = Heap;
        let mut x = 88172645463325252u64;
        let mut rnd = move |n: u64| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x % n
        };
        let mut live: Vec<(*mut u8, Layout, u8)> = Vec::new();
        for i in 0..200_000u64 {
            let tag = i as u8;
            if live.len() < 300 && rnd(5) < 3 {
                let top = 1 << rnd(14);
                let l = Layout::from_size_align(1 + rnd(top) as usize, 1 << rnd(8)).unwrap();
                let p = unsafe { h.alloc(l) };
                assert!(!p.is_null() && p as usize % l.align() == 0);
                for (q, m, _) in &live {
                    assert!(p as usize + l.size() <= *q as usize || *q as usize + m.size() <= p as usize);
                }
                unsafe { p.write_bytes(tag, l.size()) };
                live.push((p, l, tag));
            } else if !live.is_empty() {
                let k = rnd(live.len() as u64) as usize;
                let (p, l, t) = live.swap_remove(k);
                assert!(unsafe { core::slice::from_raw_parts(p, l.size()) }.iter().all(|b| *b == t));
                if rnd(3) == 0 {
                    let n = 1 + rnd(9000) as usize;
                    let q = unsafe { h.realloc(p, l, n) };
                    assert!(unsafe { core::slice::from_raw_parts(q, n.min(l.size())) }.iter().all(|b| *b == t));
                    unsafe { q.write_bytes(t, n) };
                    live.push((q, Layout::from_size_align(n, l.align()).unwrap(), t));
                } else {
                    unsafe { h.dealloc(p, l) };
                }
            }
        }
        assert!(unsafe { h.alloc(Layout::from_size_align(1 << 60, 1).unwrap()) }.is_null());
    }
}
