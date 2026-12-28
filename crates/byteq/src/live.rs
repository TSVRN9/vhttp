//! `Live`: a ghost meter of the bytes held, for work that makes and drops many buffers, where the sum of all it
//! asks for (`Budget::asked`) says nothing: start-up, whose check of an RSA key makes a few buffers for each octet of each product.
//!
//! `live()` counts the bytes asked for and not given back, `peak()` the most it has been. The fns here are the ways to ask: each raises
//! `live()` by its buffer's size, by its own contract, so no caller has a report to forget. `free` is the one way down: it takes
//! the buffer away for good, and lowers `live()` by no more than the buffer had. A buffer dropped without it stays counted.
#[cfg(verus_keep_ghost)]
use vstd::layout::size_of;
use crate::budget::Room;
use vstd::prelude::*;

verus! {

pub tracked struct Live {
    #[allow(dead_code)]
    ghost live: nat,
    #[allow(dead_code)]
    ghost peak: nat,
}

/// From meter `a` to `b`: at most `keep` bytes more are held, and at no moment between were there more than `top` more.
pub open spec fn within<K: Integer, P: Integer>(a: Live, b: Live, keep: K, top: P) -> bool {
    &&& b.live() <= a.live() + (keep as int)
    &&& b.peak() <= a.peak() || b.peak() <= a.live() + (top as int)
}

impl Live {
    /// The bytes held.
    pub closed spec fn live(&self) -> nat {
        self.live
    }

    /// The most bytes held at any moment so far.
    pub closed spec fn peak(&self) -> nat {
        self.peak
    }

    /// Counts `k` bytes that code outside this module asked for (a fn whose bytes a `Budget` counts, or a table).
    pub proof fn ask(tracked &mut self, k: nat)
        ensures
            final(self).live() == old(self).live() + k,
            within(*old(self), *final(self), k, k),
    {
        self.live = self.live + k;
        if self.peak < self.live {
            self.peak = self.live;
        }
    }

    /// Counts a call of a fn that takes no meter: it asked for `top` bytes, by a table its caller vouches for, and what it returned
    /// holds `keep` of them.
    pub proof fn passed(tracked &mut self, keep: nat, top: nat)
        requires
            keep <= top,
        ensures
            final(self).live() == old(self).live() + keep,
            within(*old(self), *final(self), keep, top),
    {
        self.ask(top);
        self.live = (self.live - (top - keep)) as nat;
    }

    /// `passed` for a fn that takes a `Room`: the `top` bytes are counted, and the leave to ask for them is given.
    pub proof fn lend(tracked &mut self, keep: nat, top: nat) -> (tracked r: Room)
        requires
            keep <= top,
        ensures
            final(self).live() == old(self).live() + keep,
            within(*old(self), *final(self), keep, top),
            r.bytes() == top,
    {
        Live::passed(self, keep, top);
        Room::counted(top)
    }

    /// Takes `k` bytes off, or all.
    proof fn give(tracked &mut self, k: nat)
        ensures
            final(self).peak() == old(self).peak(),
            final(self).live() == (if k <= old(self).live() { (old(self).live() - k) as nat } else { 0 }),
    {
        self.live = if k <= self.live { (self.live - k) as nat } else { 0 };
    }
}

/// `n` zero octets.
#[ct::public(n)]
pub fn zeros(n: usize, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<u8>)
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i] == 0u8,
        within(*old(lv), *final(lv), n as nat, n as nat),
{
    proof {
        Live::ask(lv, n as nat);
    }
    vec![0u8; n]
}

/// Room for `n` octets (`room`'s two provisos hold of it too).
#[ct::public(n)]
pub fn octets(n: usize, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<u8>)
    ensures
        r@ == Seq::<u8>::empty(),
        within(*old(lv), *final(lv), n as nat, n as nat),
{
    proof {
        Live::ask(lv, n as nat);
    }
    Vec::with_capacity(n)
}

/// `n` words, each `v`.
pub fn words(v: u32, n: usize, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<u32>)
    ensures
        r@ == Seq::new(n as nat, |i: int| v),
        within(*old(lv), *final(lv), 4 * n, 4 * n),
{
    proof {
        Live::ask(lv, 4 * n as nat);
    }
    let r = vec![v; n];
    assert(r@ =~= Seq::new(n as nat, |i: int| v));
    r
}

/// `n` zeros of 64 bits.
pub fn longs(n: usize, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<u64>)
    ensures
        r@ == Seq::new(n as nat, |i: int| 0u64),
        within(*old(lv), *final(lv), 8 * n, 8 * n),
{
    proof {
        Live::ask(lv, 8 * n as nat);
    }
    let r = vec![0u64; n];
    assert(r@ =~= Seq::new(n as nat, |i: int| 0u64));
    r
}

/// `n` marks, none set.
pub fn marks(n: usize, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<bool>)
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i] == false,
        within(*old(lv), *final(lv), n as nat, n as nat),
{
    proof {
        Live::ask(lv, n as nat);
    }
    vec![false; n]
}

/// Room for `n` entries of at most `z` bytes. That std asks for no more is its documentation's word, and that no push goes past
/// `n` is for its caller's review (row mem-with-cap).
pub fn room<T>(n: usize, Ghost(z): Ghost<nat>, Tracked(lv): Tracked<&mut Live>) -> (r: Vec<T>)
    requires
        size_of::<T>() <= z,
    ensures
        r@ == Seq::<T>::empty(),
        within(*old(lv), *final(lv), n as nat * z, n as nat * z),
{
    proof {
        assert(n as nat * size_of::<T>() <= n as nat * z) by (nonlinear_arith)
            requires
                size_of::<T>() <= z,
        ;
        Live::ask(lv, n as nat * size_of::<T>());
    }
    Vec::with_capacity(n)
}

/// A copy of `s`.
#[ct::secret(s)]
pub fn copy(s: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: Vec<u8>)
    ensures
        r@ == s@,
        within(*old(lv), *final(lv), s@.len(), s@.len()),
{
    proof {
        Live::ask(lv, s@.len());
    }
    vstd::slice::slice_to_vec(s)
}

/// Drops `v`: its entries' bytes are held no more (a buffer has at least the room of its entries). What the entries own
/// themselves stays counted.
#[ct::secret(v)]
pub fn free(v: Vec<u8>, Tracked(lv): Tracked<&mut Live>)
    ensures
        final(lv).peak() == old(lv).peak(),
        final(lv).live() == (if v@.len() <= old(lv).live() { (old(lv).live() - v@.len()) as nat } else { 0 }),
{
    proof {
        Live::give(lv, v@.len());
    }
}

/// `free` of a list of entries of any type.
pub fn free_list<T>(v: Vec<T>, Tracked(lv): Tracked<&mut Live>)
    ensures
        final(lv).peak() == old(lv).peak(),
        final(lv).live() == (if v@.len() * size_of::<T>() <= old(lv).live() {
            (old(lv).live() - v@.len() * size_of::<T>()) as nat
        } else {
            0
        }),
{
    proof {
        Live::give(lv, v@.len() * size_of::<T>());
    }
}

/// A meter at 0. Under the `root` feature, as `budget::mint`: the caller says what it held before.
#[cfg(feature = "root")]
pub fn meter() -> (r: Tracked<Live>)
    ensures
        r@.live() == 0,
        r@.peak() == 0,
{
    let tracked m = Live { live: 0, peak: 0 };
    Tracked(m)
}

} // verus!
