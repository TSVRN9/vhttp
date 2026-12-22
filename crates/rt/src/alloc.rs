//! The allocator's set-up: the 64 records of `heap::setup` over one reserved region per size class. `x86::rt_call::lemma_ready`
//! takes `init`'s result to the heap from which the entry points' contracts start.
use crate::sys::{die, mmap, Kern, Wrap};
use heap::setup::{map_len_x, set_class};
#[cfg(verus_keep_ghost)]
use heap::setup::*;
use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_write, PointsTo};
#[cfg(all(feature = "model", verus_keep_ghost))]
use x86::rt_call::*;

verus! {

/// The largest area reserved per class, 2^36 bytes, and the least that start-up accepts for the classes up to 2^16.
const LG: u32 = 36;
const LG_MIN: u32 = 22;

/// `set_up` for the classes below `n`, the others empty.
spec fn upto(w: Seq<u64>, rs: Seq<(u64, nat)>, k0: Set<u64>, k1: Set<u64>, n: int) -> bool {
    set_up(w, rs, k0, k1) && forall|i: int| 8 * n <= i < 512 ==> #[trigger] w[i] == 0
}

/// Reserves each class's region and writes the records. A class of blocks as large as its area can hold stays empty, and a
/// request for it fails. The kernel may refuse a large reservation (overcommit modes 0 and 2, RLIMIT_AS), so each halves until it
/// is granted.
pub fn init<W: Wrap>(recs: *mut [u64; 512], Tracked(own): Tracked<&mut PointsTo<[u64; 512]>>, Tracked(k): Tracked<&mut Kern<W>>)
    requires old(own).ptr() == recs,
    ensures
        final(own).ptr() == recs, final(own).is_init(), exists|rs: Seq<(u64, nat)>| set_up(final(own).value()@, rs, old(k)@.own, final(k)@.own),
        forall|x: u64| #[trigger] old(k)@.own.contains(x) ==> final(k)@.own.contains(x),
{
    let mut w = [0u64; 512];
    let mut lg = LG;
    let ghost mut rs: Seq<(u64, nat)> = Seq::new(64, |b: int| (0u64, 0nat));
    let ghost k0 = k@.own;
    let mut b: usize = 3;
    while b < LG as usize
        invariant
            3 <= b <= 36, lg <= 36, upto(w@, rs, k0, k@.own, b as int), forall|x: u64| #[trigger] k0.contains(x) ==> k@.own.contains(x),
        decreases 36 - b,
    {
        let mut set = false;
        while !set && lg >= LG_MIN && lg as usize > b
            invariant
                3 <= b < 36, lg <= 36, upto(w@, rs, k0, k@.own, b + if set { 1int } else { 0 }),
                forall|x: u64| #[trigger] k0.contains(x) ==> k@.own.contains(x),
            decreases 2 * lg + if set { 0int } else { 1 },
        {
            let n = map_len_x(b, lg);
            let ghost k1 = k@.own;
            if n != 0 {
                if let Ok(p) = mmap::<W>(n, Tracked(k)) {
                    let ghost w0 = w@;
                    set = set_class(&mut w, b, lg, p);
                    proof {
                        let rs0 = rs;
                        if set { rs = rs0.update(b as int, (p, n as nat)); }
                        lemma_class(w0, w@, rs0, rs, k0, k1, k@.own, b as int, p, n, set);
                    }
                } else {
                    assert(k@.own == k1);
                }
            }
            if !set { lg -= 1; }
        }
        if !set && b < 16 { die::<W>(b"cannot reserve memory, class", b as u64, 1) }
        b += 1;
    }
    ptr_mut_write(recs, Tracked(own), w);
    assert(set_up(own.value()@, rs, k0, k@.own));
}

/// One class more: its region is new, so it meets no earlier one.
#[verifier::spinoff_prover]
proof fn lemma_class(w0: Seq<u64>, w: Seq<u64>, rs0: Seq<(u64, nat)>, rs: Seq<(u64, nat)>, k0: Set<u64>, k1: Set<u64>, k2: Set<u64>, b: int, p: u64, n: u64, set: bool)
    requires
        upto(w0, rs0, k0, k1, b), 3 <= b < 36, w.len() == 512, forall|x: u64| #[trigger] k0.contains(x) ==> k1.contains(x),
        exists|a: KernV, c: KernV| a.own == k1 && c.own == k2 && #[trigger] granted(a, c, p, n),
        set ==> rs == rs0.update(b, (p, n as nat)) && exists|cap: nat| #[trigger] rec_set(w, b, p, n as nat, cap),
        !set ==> rs == rs0 && w == w0, forall|i: int| 0 <= i < 512 && !(8 * b <= i < 8 * b + 8) ==> #[trigger] w[i] == w0[i],
    ensures upto(w, rs, k0, k2, b + if set { 1int } else { 0 }), forall|x: u64| #[trigger] k0.contains(x) ==> k2.contains(x),
{
    let (a, c) = choose|a: KernV, c: KernV| a.own == k1 && c.own == k2 && #[trigger] granted(a, c, p, n);
    let m = x86::sys::page_up(n);
    assert(n <= m) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n + 4095, 4096); }
    assert forall|x: u64| #[trigger] k1.contains(x) implies k2.contains(x) && !x86::sys::in_range(p, m, x) by {}
    assert forall|d: int| 0 <= d < 64 implies reg_ok(w, d, #[trigger] rs[d]) by {
        if !set || d != b {
            assert(reg_ok(w0, d, rs0[d]));
            assert forall|i: int| 8 * d <= i < 8 * d + 8 implies #[trigger] w[i] == w0[i] by {}
            assert forall|j: int| 0 <= j < 8 implies #[trigger] rw(w, d, j) == rw(w0, d, j) by {}
            if rs0[d].1 != 0 {
                let cap = choose|cap: nat| #[trigger] rec_set(w0, d, rs0[d].0, rs0[d].1, cap);
                assert(rec_set(w, d, rs0[d].0, rs0[d].1, cap));
            } else {
                assert(rec_zero(w0, d) && rec_zero(w, d));
            }
        } else {
            let cap = choose|cap: nat| #[trigger] rec_set(w, b, p, n as nat, cap);
            assert(rs[d] == (p, n as nat) && rec_set(w, d, rs[d].0, rs[d].1, cap));
        }
    }
    assert forall|d: int| 0 <= d < 64 implies reg_new(k0, k2, #[trigger] rs[d]) by {
        if set && d == b {
            assert forall|x: u64| p <= x < p + n implies #[trigger] k2.contains(x) && !k0.contains(x) by { assert(x86::sys::in_range(p, m, x)); }
        } else {
            assert(reg_new(k0, k1, rs0[d]));
        }
    }
    if set {
        assert forall|d: int| 0 <= d < 64 && d != b && rs0[d].1 > 0 implies (#[trigger] rs0[d]).0 + rs0[d].1 <= p || p + n <= rs0[d].0 by {
            assert(reg_new(k0, k1, rs0[d]));
            if rs0[d].0 + rs0[d].1 > p && p + n > rs0[d].0 {
                let x = if p >= rs0[d].0 { p } else { rs0[d].0 };
                assert(k1.contains(x) && x86::sys::in_range(p, m, x));
            }
        }
    }
}

} // verus!
