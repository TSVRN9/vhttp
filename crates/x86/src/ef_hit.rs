//! **What was last written to a place**, read back where nothing is known of who may read there: the last write that is of just these bytes gives them if every later one is beside them, both as
//! offsets from one term.
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_mem::*;
use vstd::prelude::*;

verus! {

/// `256` to the `n`.
pub open spec fn b256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 0x100 * b256((n - 1) as nat) }
}

proof fn lemma_b256(n: nat)
    ensures b256(n) > 0,
    decreases n,
{
    if n > 0 { lemma_b256((n - 1) as nat); }
}

/// A byte beside a write keeps what it was.
proof fn lemma_beside(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires forall|j: int| 0 <= j < n ==> x != #[trigger] wrap(a + j),
    ensures put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    if n > 0 {
        assert(wrap(a + 0) == a);
        assert forall|j: int| 0 <= j < n - 1 implies x != #[trigger] wrap(wrap(a + 1) + j) by { assert(wrap(wrap(a + 1) + j) == wrap(a + (j + 1))); }
        lemma_beside(m.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x);
    }
}

/// Reading back what was just written.
proof fn lemma_back(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires n <= 8,
    ensures le_bytes(put_bytes(m, a, n, v), a, n) == v % b256(n),
    decreases n,
{
    if n > 0 {
        let (m1, r, k) = (m.insert(a, (v % 0x100) as u8), put_bytes(m, a, n, v), (n - 1) as nat);
        assert forall|j: int| 0 <= j < k implies a != #[trigger] wrap(wrap(a + 1) + j) by { assert(wrap(wrap(a + 1) + j) == wrap(a + (j + 1))); }
        lemma_beside(m1, wrap(a + 1), k, v / 0x100, a);
        lemma_back(m1, wrap(a + 1), k, v / 0x100);
        lemma_b256(k);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(v as int, 0x100, b256(k) as int);
        assert(r[a] == (v % 0x100) as u8);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_self_0(1);
    }
}

proof fn lemma_b256_is(n: u8)
    requires n_ok(n),
    ensures b256(n as nat) == bmod(n),
{
    reveal_with_fuel(b256, 9);
}

/// A write `d` bytes on, past the `n` bytes and not round to them, leaves them.
proof fn lemma_apart(m: Map<u64, u8>, a: u64, n: u8, d: u64, k: u8, v: nat)
    requires n_ok(n), n_ok(k), n <= d, d + k <= 0x1_0000_0000_0000_0000,
    ensures le_bytes(put_bytes(m, wrap(a + d), k as nat, v), a, n as nat) == le_bytes(m, a, n as nat),
{
    let r = put_bytes(m, wrap(a + d), k as nat, v);
    assert forall|i: int| 0 <= i < n implies r[#[trigger] wrap(a + i)] == m[wrap(a + i)] by {
        assert forall|j: int| 0 <= j < k implies wrap(a + i) != #[trigger] wrap(wrap(a + d) + j) by { assert(wrap(wrap(a + d) + j) == wrap(a + (d + j))); }
        lemma_beside(m, wrap(a + d), k as nat, v, wrap(a + i));
    }
    crate::mem_run::lemma_le_same(r, m, a, n as nat);
}

/// `x` is the `n` bytes at `at` after the first `k` writes.
pub open spec fn hit_is(n0: Seq<Node>, log: Seq<Wr>, at: usize, n: u8, n1: Seq<Node>, x: usize) -> bool {
    forall|q: Rho| le_bytes(lmem(n0, q, log), #[trigger] val(n0, q, at), n as nat) == val(n1, q, x)
}

proof fn lemma_past(ns: Seq<Node>, log: Seq<Wr>, at: usize, n: u8, d: u64)
    requires log.len() > 0, n_ok(n), n_ok(log.last().n), n <= d, d + log.last().n <= 0x1_0000_0000_0000_0000, forall|q: Rho| #[trigger] val(ns, q, log.last().at) == wrap(val(ns, q, at) + d),
    ensures forall|q: Rho| le_bytes(lmem(ns, q, log), #[trigger] val(ns, q, at), n as nat) == le_bytes(lmem(ns, q, log.drop_last()), val(ns, q, at), n as nat),
{
    let w = log.last();
    assert forall|q: Rho| le_bytes(lmem(ns, q, log), #[trigger] val(ns, q, at), n as nat) == le_bytes(lmem(ns, q, log.drop_last()), val(ns, q, at), n as nat) by {
        assert(val(ns, q, w.at) == wrap(val(ns, q, at) + d));
        lemma_apart(lmem(ns, q, log.drop_last()), val(ns, q, at), n, d, w.n, val(ns, q, w.t) as nat);
    }
}

/// What is read where the last write went is what it wrote.
proof fn lemma_last(ns: Seq<Node>, q: Rho, log: Seq<Wr>, y: u64, n: u8)
    requires log.len() > 0, log.last().n == n, n_ok(n), val(ns, q, log.last().at) == y,
    ensures le_bytes(lmem(ns, q, log), y, n as nat) == val(ns, q, log.last().t) as nat % bmod(n),
{
    let w = log.last();
    assert(lmem(ns, q, log) == put_bytes(lmem(ns, q, log.drop_last()), y, n as nat, val(ns, q, w.t) as nat));
    lemma_b256_is(n);
    lemma_back(lmem(ns, q, log.drop_last()), y, n as nat, val(ns, q, w.t) as nat);
}

/// The last write that meets the place is the whole of it.
proof fn lemma_here(a0: Arena, a: Arena, log: Seq<Wr>, k: int, at: usize, n: u8, w: Wr, t: usize)
    requires
        0 < k <= log.len(), log[k - 1] == w, w.n == n, n_ok(n),
        forall|q: Rho| le_bytes(lmem(a0.ns@, q, log), #[trigger] val(a0.ns@, q, at), n as nat) == le_bytes(lmem(a0.ns@, q, log.take(k)), val(a0.ns@, q, at), n as nat),
        forall|q: Rho| #[trigger] val(a0.ns@, q, w.at) == wrap(val(a0.ns@, q, at) + 0),
        forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a0.ns@, q, w.t) as nat % bmod(n),
    ensures forall|q: Rho| le_bytes(lmem(a0.ns@, q, log), #[trigger] val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t),
{
    hide(val);
    hide(lmem);
    hide(le_bytes);
    hide(bmod);
    assert(log.take(k).last() == w);
    assert forall|q: Rho| le_bytes(lmem(a0.ns@, q, log), #[trigger] val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
        let y = val(a0.ns@, q, at);
        crate::ef_place::lemma_wrap_id(y);
        assert(val(a0.ns@, q, w.at) == y);
        lemma_last(a0.ns@, q, log.take(k), y, n);
        assert(val(a.ns@, q, t) == val(a0.ns@, q, w.t) as nat % bmod(n));
    }
}

pub fn hit(a: &mut Arena, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), n_ok(n), log_in(old(a).ns@, log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && hit_is(old(a).ns@, log@, at, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    assert(log@.take(log@.len() as int) =~= log@);
    let mut k = log.len();
    while k > 0
        invariant
            k <= log@.len(), *a == a0, *old(a) == a0, a0.wf(), a0.has(at), n_ok(n), log_in(a0.ns@, log@), ext(a0, a0),
            forall|q: Rho| le_bytes(lmem(a0.ns@, q, log@), #[trigger] val(a0.ns@, q, at), n as nat) == le_bytes(lmem(a0.ns@, q, log@.take(k as int)), val(a0.ns@, q, at), n as nat),
        decreases k,
    {
        let w = log[k - 1];
        assert(wr_in(a0.ns@, log@[k - 1]));
        let d = x_off(a, w.at, at)?;
        proof {
            assert(log@.take(k as int).drop_last() =~= log@.take(k - 1));
            assert(log@.take(k as int).last() == w);
        }
        if d == 0 && w.n == n {
            let t = low(a, n, w.t);
            proof {
                lemma_here(a0, *a, log@, k as int, at, n, w, t);
            }
            return Some(t);
        }
        if !(w.n == 1 || w.n == 2 || w.n == 4 || w.n == 8) || d < n as u64 || d > u64::MAX - w.n as u64 + 1 { return None; }
        proof {
            lemma_past(a0.ns@, log@.take(k as int), at, n, d);
        }
        k -= 1;
    }
    None
}

} // verus!
