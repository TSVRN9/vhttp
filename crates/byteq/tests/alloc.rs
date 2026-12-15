//! 9b2 D3: a `CapVec` allocates once, at `new`, with the capacity it was asked for, and never reallocates; a
//! `ByteQueue` allocates its fixed mirrored buffer once, at `new` (scaffold spec §6.6); 9b5: `into_bytes`, `Chunks`.
use vstd::prelude::Tracked;
use byteq::capvec::CapVec;
use byteq::chunks::Chunks;
use byteq::queue::ByteQueue;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

thread_local! {
    static ALLOCS: Cell<usize> = const { Cell::new(0) };
    static BYTES: Cell<usize> = const { Cell::new(0) };
    static REALLOCS: Cell<usize> = const { Cell::new(0) };
    static DEALLOCS: Cell<usize> = const { Cell::new(0) };
}

fn bump(c: &'static std::thread::LocalKey<Cell<usize>>, n: usize) {
    let _ = c.try_with(|x| x.set(x.get() + n));
}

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
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        bump(&REALLOCS, 1);
        bump(&BYTES, n);
        System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        bump(&DEALLOCS, 1);
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

/// (allocs, bytes, reallocs, deallocs) on this thread so far.
fn counts() -> [usize; 4] {
    [ALLOCS.with(|c| c.get()), BYTES.with(|c| c.get()), REALLOCS.with(|c| c.get()), DEALLOCS.with(|c| c.get())]
}

#[test]
fn capvec_allocs_exact() {
    let src: [u8; 64] = core::array::from_fn(|i| i as u8);
    let c0 = counts();
    let e = CapVec::<u8>::new(0);
    let mut a = CapVec::<u8>::new(5);
    let mut b = CapVec::<u8>::new(64);
    let mut f = CapVec::<bool>::new(3);
    for i in 0..5u8 {
        a.push(10 + i);
    }
    let _ = b.push_slice(&src[..40]);
    let _ = b.push_slice(&src[40..]);
    f.push(true);
    f.push(false);
    f.push(true);
    a.set(2, 99);
    f.set(1, true);
    let c1 = counts();
    assert_eq!(c1[0] - c0[0], 3, "one allocation per nonzero-capacity new");
    assert!(c1[1] - c0[1] >= 5 + 64 + 3, "each allocation at least its requested capacity");
    assert_eq!(c1[2] - c0[2], 0, "no realloc");
    assert_eq!(c1[3] - c0[3], 0, "no free while filling");
    assert!(a.capacity() >= 5 && b.capacity() >= 64 && f.capacity() >= 3);
    assert_eq!(e.len(), 0);
    assert_eq!(a.as_slice(), &[10, 11, 99, 13, 14]);
    assert_eq!(b.as_slice(), &src[..]);
    assert_eq!(f.as_slice(), &[true, true, true]);
    assert_eq!((*a.index(4), *f.index(0)), (14, true));
    let v = b.into_vec();
    assert_eq!(v.as_slice(), &src[..]);
    drop((e, a, f, v));
    let c2 = counts();
    assert_eq!(c2[0] - c0[0], 3, "into_vec and drop allocate nothing");
    assert_eq!(c2[3] - c0[3], 3, "each allocation freed once");
    assert_eq!(std::mem::size_of::<CapVec<u8>>(), std::mem::size_of::<Vec<u8>>() + std::mem::size_of::<usize>(), "a Vec and the fill count");
}

#[test]
fn queue_new_allocates_once() {
    let c0 = counts();
    let q = ByteQueue::new(100);
    let e = ByteQueue::new(0);
    let c1 = counts();
    assert_eq!(c1[0] - c0[0], 1, "new(c) is one allocation; new(0) none");
    assert_eq!(c1[1] - c0[1], 200, "of 2·c bytes, the mirrored buffer");
    assert_eq!((q.len(), q.as_slice(), q.capacity(), e.capacity()), (0, &[][..], 100, 0));
    assert!(q.allocated() >= 200);
}

#[test]
fn take_and_drop_zero() {
    let mut q = ByteQueue::new(8);
    let c0 = counts();
    let (t, _) = q.take_front_b(0, Tracked::assume_new());
    let _ = q.drop_front(0);
    let c1 = counts();
    assert_eq!(c1[0] - c0[0], 0, "take_front(0) and drop_front(0) allocate nothing");
    assert_eq!(c1[2] - c0[2], 0, "no realloc");
    assert_eq!((t.len(), q.len()), (0, 0));
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Push(usize),
    Take(usize),
    Drop(usize),
}

/// The queue under test beside its `VecDeque` model.
struct Run {
    q: ByteQueue,
    m: std::collections::VecDeque<u8>,
    cap: usize,
}

impl Run {
    fn new(cap: usize) -> Run {
        Run { q: ByteQueue::new(cap), m: std::collections::VecDeque::with_capacity(1 << 16), cap }
    }

    /// Runs `op` (a push takes `src[..d]`) and checks it: the view equals the model, the buffer never moves, nothing
    /// reallocates, the only allocation is `take_front`'s exact `n` bytes, and a push is refused exactly when it does
    /// not fit.
    fn op(&mut self, op: Op, src: &[u8]) -> bool {
        let new0 = self.q.newest();
        let c0 = counts();
        let mut refused = false;
        let got = match op {
            Op::Push(d) => {
                refused = !self.q.fits(d);
                assert_eq!(refused, self.m.len() + d > self.cap, "{op:?}: fits exactly when it fits");
                let _ = self.q.push_slice_b(&src[..d], Tracked::assume_new());
                None
            }
            Op::Take(n) => Some(self.q.take_front_b(n, Tracked::assume_new()).0),
            Op::Drop(n) => {
                let _ = self.q.drop_front(n);
                None
            }
        };
        let c1 = counts();
        let out = if let Op::Take(n) = op { n } else { 0 };
        assert_eq!(self.q.newest(), new0, "{op:?}: the buffer is never replaced");
        assert_eq!(c1[2] - c0[2], 0, "{op:?}: no realloc");
        assert_eq!(c1[0] - c0[0], (out > 0) as usize, "{op:?}: only take_front allocates");
        assert_eq!(c1[1] - c0[1], out, "{op:?}: allocated bytes");
        match op {
            Op::Push(d) => {
                if !refused {
                    self.m.extend(&src[..d]);
                }
            }
            Op::Take(n) => {
                let t: Vec<u8> = self.m.drain(..n).collect();
                assert_eq!(got.unwrap().as_slice(), &t[..], "{op:?}: take_front hands over the front");
            }
            Op::Drop(n) => {
                self.m.drain(..n);
            }
        }
        assert!(self.q.as_slice().iter().eq(self.m.iter()), "{op:?}: view equals the model");
        assert_eq!(self.q.len(), self.m.len());
        refused
    }
}

fn xorshift(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

#[test]
fn queue_model_random() {
    let (mut refusals, mut wraps) = (0, 0);
    for seed in 1..=8u64 {
        let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut r = Run::new(500 + 37 * seed as usize);
        let mut src = [0u8; 300];
        let mut pushed = 0usize;
        for _ in 0..20_000 {
            let v = xorshift(&mut x);
            let op = match v % 5 {
                0..=2 => {
                    for b in src.iter_mut() {
                        *b = xorshift(&mut x) as u8;
                    }
                    Op::Push((v >> 8) as usize % 301)
                }
                3 => Op::Take((v >> 8) as usize % (r.m.len() + 1)),
                _ => Op::Drop((v >> 8) as usize % (r.m.len() + 1)),
            };
            let before = pushed / r.cap;
            if r.op(op, &src) {
                refusals += 1;
            } else if let Op::Push(d) = op {
                pushed += d;
            }
            wraps += (pushed / r.cap != before) as usize;
        }
    }
    assert!(refusals > 100 && wraps > 100, "the runs refuse and wrap ({refusals}, {wraps})");
}

#[test]
fn push_empty_is_noop() {
    let mut q = ByteQueue::new(4);
    let _ = q.push_slice_b(&[], Tracked::assume_new());
    assert_eq!(q.len(), 0);
    let _ = q.push_slice_b(&[1, 2, 3, 4], Tracked::assume_new());
    assert!(!q.fits(1), "full");
    let _ = q.push_slice_b(&[5], Tracked::assume_new());
    assert_eq!(q.as_slice(), &[1, 2, 3, 4], "a refused push changes nothing");
    assert!(q.fits(0), "an empty push fits a full queue");
}

/// 9b5 D4: `into_bytes` hands over the buffer by move, cut to the bytes, with nothing allocated.
#[test]
fn into_bytes_moves() {
    let mut q = ByteQueue::new(16);
    let _ = q.push_slice_b(b"hello", Tracked::assume_new());
    let c0 = counts();
    let (v, _) = q.into_bytes();
    let c1 = counts();
    assert_eq!(v, b"hello");
    assert_eq!((c1[0] - c0[0], c1[2] - c0[2]), (0, 0), "no allocation, no realloc");
}

/// 9b5 O4: MAX_LINES pushes allocate the outer slots once and one chunk per CHUNK, never realloc; `get` and `replace_w` read
/// and write in place.
#[test]
fn chunks_push_get() {
    let n = byteq::chunks::MAX_LINES;
    let c0 = counts();
    let mut c = Chunks::<u64>::new();
    assert_eq!(counts()[0] - c0[0], 0, "new allocates nothing");
    for i in 0..n {
        let _ = c.push_w(7 * i as u64);
        assert_eq!(c.len(), i + 1);
    }
    let c1 = counts();
    assert_eq!(c1[0] - c0[0], 1 + n.div_ceil(byteq::chunks::CHUNK), "the outer slots, then one chunk per 32");
    assert_eq!(c1[1] - c0[1], byteq::chunks::MAX_CHUNKS * std::mem::size_of::<byteq::capvec::Slot<CapVec<u64>>>() + n.div_ceil(byteq::chunks::CHUNK) * byteq::chunks::CHUNK * 8, "exact capacities");
    assert_eq!((c1[2] - c0[2], c1[3] - c0[3]), (0, 0), "no realloc, no free");
    for i in 0..n {
        assert_eq!(*c.get(i), 7 * i as u64);
    }
    let (old, _) = c.replace_w(1000, 1);
    assert_eq!((old, *c.get(1000), *c.get(999), *c.get(1001)), (7000, 1, 6993, 7007));
    assert_eq!(counts()[0] - c1[0], 0, "replace_w allocates nothing");
}

/// 9b5 F14: `free_some_w(k)` drops at most `k` elements a call (each a 1-byte `CapVec<u8>`, so each drop is one free), plus
/// at most the emptied chunk and the outer slots, keeps a prefix, and frees everything by the end.
#[test]
fn chunks_free_some() {
    for k in [1, 5, 32, 100] {
        let n: usize = 1000;
        let c0 = counts();
        let mut c = Chunks::<CapVec<u8>>::new();
        for i in 0..n {
            let mut v = CapVec::new(1);
            let _ = v.push_slice(&[i as u8]);
            let _ = c.push_w(v);
        }
        let made = counts()[0] - c0[0];
        assert_eq!(made, n + 1 + n.div_ceil(32));
        loop {
            let (len0, d0) = (c.len(), counts()[3]);
            let (done, _) = c.free_some_w(k);
            let freed = counts()[3] - d0;
            assert!(len0 - c.len() <= k && len0 > c.len(), "k = {k}: dropped {} of {len0}", len0 - c.len());
            assert!(freed <= k + 2, "k = {k}: {freed} frees in one call");
            assert!((0..c.len()).all(|i| c.get(i).as_slice() == [i as u8]), "k = {k}: a prefix stays");
            if done {
                break;
            }
        }
        assert_eq!(c.len(), 0);
        assert_eq!(counts()[3] - c0[3], made, "k = {k}: every allocation freed");
        let d0 = counts()[3];
        assert!(c.free_some_w(k).0, "empty stays empty");
        drop(c);
        assert_eq!(counts()[3], d0, "an emptied list holds nothing");
    }
}
