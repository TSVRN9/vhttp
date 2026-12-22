//! A header section and the index of its head give back every allocation when they are discarded
//! (docs/rca/2026-12-22-owned-slots-leak.md).
use h3::qpack::section_dec::SectionDec;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

thread_local! {
    static LIVE: Cell<isize> = const { Cell::new(0) };
}

fn add(n: isize) {
    let _ = LIVE.try_with(|x| x.set(x.get() + n));
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        add(l.size() as isize);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        add(-(l.size() as isize));
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

fn live() -> isize {
    LIVE.with(|c| c.get())
}

/// `n` literal lines (name of 8 bytes, value of 40).
fn section(n: usize) -> Vec<u8> {
    let mut p = vec![0x00, 0x00];
    for i in 0..n {
        p.extend_from_slice(&[0x27, 0x01]);
        p.extend_from_slice(format!("x-{i:06}").as_bytes());
        p.push(40);
        p.extend_from_slice(&[b'v'; 40]);
    }
    p
}

#[test]
fn sections_give_everything_back() {
    for n in [0, 1, 33, 200] {
        let p = section(n);
        // whole, then cut inside a line (`finish` refuses it), then dropped before its end
        for cut in [p.len(), p.len() - 1] {
            for finish in [true, false] {
                let l0 = live();
                let mut d = SectionDec::new();
                d.step_b(&p[..cut], vstd::prelude::Tracked::assume_new());
                assert!(n == 0 || live() > l0, "a section of {n} lines holds memory");
                if finish {
                    match d.finish(vstd::prelude::Tracked::assume_new()) {
                        Ok(s) => s.discard(vstd::prelude::Tracked::assume_new()),
                        Err(_) => {},
                    }
                } else {
                    d.discard(vstd::prelude::Tracked::assume_new());
                }
                assert_eq!(live() - l0, 0, "bytes left: {n} lines, {cut} bytes fed, finish {finish}");
            }
        }
    }
}
