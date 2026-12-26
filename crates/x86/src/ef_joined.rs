//! **Bytes side by side** (docs/x86/calls.md §2.4). MIR reads a key or a length byte by byte and so shows of each byte that it may be read; LLVM loads the word. From the permissions for
//! `[p, p + n)` and for `[p + n, p + n + k)` follows the one for both: nothing that may be read is in the last word of the addresses (`eff_abi::full`), so the sum does not wrap.
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, We};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{pinned, Bk};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::full;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::ef_wide::wider;
use crate::ef_wide::{part_at, there_x};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_ret::x_off;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_CUT;
use vstd::prelude::*;

verus! {

/// A run of bytes no longer than this is put together.
pub const LONGEST: u64 = 64;

/// At every beginning of a piece of the function where the facts `fs` hold, the `n` bytes at `p` may be read.
pub open spec fn gives(t: Tab, f: nat, ns: Seq<Node>, fs: Seq<Fact>, p: usize, n: u64) -> bool {
    forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, fs) ==> may_at(b.q.may, val(ns, b.q, p), n, false)
}

/// The bytes of two places, of which one begins where the other ends.
proof fn lemma_next(t: Tab, we: We, f: nat, b: Bk, p: u64, y: u64, n: u64, k: u64)
    requires begun(t, we, f, b), may_at(b.q.may, p, n, false), may_at(b.q.may, y, k, false), y == wrap(p + n), 0 < n <= LONGEST, 0 < k < 8,
    ensures may_at(b.q.may, p, (n + k) as u64, false),
{
    assert(footing(t, we, f, b)) by { reveal(begun); }
    let last = (p + n - 1) as u64;
    assert(b.q.may.contains((last, false)));
    crate::ef_cut::lemma_reads(t, we, f, b, last);
    assert(last < 0xffff_ffff_ffff_fff8) by { reveal(full); }
    crate::tv_step_rg::lemma_wrap_id((p + n) as u64);
    assert(y == p + n);
    assert forall|z: u64| p <= z < p + (n + k) implies #[trigger] b.q.may.contains((z, false)) by { if z < y { } else { } }
}

/// A fact about `k` bytes that begin `n` past `p`.
fn after(a: &Arena, fs: &Vec<Fact>, p: usize, n: u64) -> (r: Option<(usize, usize, u64)>)
    requires a.wf(), a.has(p), facts_in(a.ns@, fs@),
    ensures
        r matches Some((j, y, k)) ==> j < fs@.len() && a.has(y) && 0 < k < 8 && (forall|q: Rho| #[trigger] val(a.ns@, q, y) == wrap(val(a.ns@, q, p) + n))
            && forall|q: Rho| #[trigger] val(a.ns@, q, fs@[j as int].t) == fs@[j as int].v ==> may_at(q.may, val(a.ns@, q, y), k, false),
{
    let mut j: usize = 0;
    while j < fs.len()
        invariant a.wf(), a.has(p), facts_in(a.ns@, fs@),
        decreases fs.len() - j,
    {
        proof { assert(a.has(fs@[j as int].t)); }
        if let Some((y, k)) = part_at(a, &fs[j]) {
            if let Some(c) = x_off(a, y, p) { if c == n { return Some((j, y, k)); } }
        }
        j += 1;
    }
    None
}

/// Some fact is about bytes that end where `p` begins: the run that it begins has those at `p` too.
fn goes_on(a: &Arena, fs: &Vec<Fact>, p: usize) -> (r: bool)
    requires a.wf(), a.has(p), facts_in(a.ns@, fs@),
{
    let mut j: usize = 0;
    while j < fs.len()
        invariant a.wf(), a.has(p), facts_in(a.ns@, fs@),
        decreases fs.len() - j,
    {
        proof { assert(a.has(fs@[j as int].t)); }
        if let Some((y, k)) = part_at(a, &fs[j]) {
            if let Some(c) = x_off(a, p, y) { if c == k { return true; } }
        }
        j += 1;
    }
    false
}

/// The run of bytes that begins with the `n` at `p`: how many there are.
fn run_of(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, a: &Arena, fs: &Vec<Fact>, p: usize, n: u64) -> (r: u64)
    requires a.wf(), a.has(p), facts_in(a.ns@, fs@), 0 < n < 8, gives(t, f, a.ns@, fs@, p, n),
    ensures n <= r, gives(t, f, a.ns@, fs@, p, r),
{
    let mut m = n;
    while m <= LONGEST
        invariant a.wf(), a.has(p), facts_in(a.ns@, fs@), 0 < n <= m < LONGEST + 8, gives(t, f, a.ns@, fs@, p, m),
        decreases LONGEST + 8 - m,
    {
        match after(a, fs, p, m) {
            Some((j, y, k)) => {
                proof {
                    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, fs@) implies may_at(b.q.may, val(a.ns@, b.q, p), (m + k) as u64, false) by {
                        assert(val(a.ns@, b.q, fs@[j as int].t) == fs@[j as int].v);
                        assert(val(a.ns@, b.q, y) == wrap(val(a.ns@, b.q, p) + m));
                        lemma_next(t, we, f, b, val(a.ns@, b.q, p), val(a.ns@, b.q, y), m, k);
                    }
                }
                m = m + k;
            },
            None => return m,
        }
    }
    m
}

/// **The facts, with one for every run of bytes that are told of in parts.**
pub fn joined(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, a: &mut Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), wider(t, f, final(a).ns@, facts@, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    proof { lemma_ext_refl(*a); reveal(wider); }
    let mut r = facts;
    let n0 = r.len();
    let mut i: usize = 0;
    while i < n0
        invariant n0 <= r@.len(), a.wf(), ext(a0, *a), facts_in(a0.ns@, f0), facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
        decreases n0 - i,
    {
        proof { assert(a.has(r@[i as int].t)); }
        if let Some((p, n)) = part_at(a, &r[i]) {
            if !goes_on(a, &r, p) {
                proof {
                    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, r@) implies may_at(b.q.may, val(a.ns@, b.q, p), n, false) by {
                        assert(val(a.ns@, b.q, r@[i as int].t) == r@[i as int].v);
                    }
                }
                let m = run_of(Ghost(t), Ghost(f), a, &r, p, n);
                if m > n { told(Ghost(t), Ghost(f), a, Ghost(a0), Ghost(f0), &mut r, p, m); }
            }
        }
        i += 1;
    }
    r
}

/// One more fact.
fn told(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, a: &mut Arena, Ghost(a0): Ghost<Arena>, Ghost(f0): Ghost<Seq<Fact>>, r: &mut Vec<Fact>, p: usize, m: u64)
    requires
        old(a).wf(), ext(a0, *old(a)), old(a).has(p), facts_in(a0.ns@, f0), facts_in(old(a).ns@, f0), facts_in(old(a).ns@, old(r)@), wider(t, f, old(a).ns@, f0, old(r)@), gives(t, f, old(a).ns@, old(r)@, p, m),
    ensures
        final(a).wf(), ext(a0, *final(a)), facts_in(final(a).ns@, f0), facts_in(final(a).ns@, final(r)@), wider(t, f, final(a).ns@, f0, final(r)@), final(r)@.len() >= old(r)@.len(),
{
    let ghost (a1, r0) = (*a, r@);
    let k = konst(a, m);
    let ghost a2 = *a;
    let z = intern(a, Node::Can(false, p, k));
    proof {
        lemma_ext_trans(a1, a2, *a);
        lemma_ext_trans(a0, a1, *a);
        crate::tv_cut::lemma_facts_ext(a1, *a, f0);
        crate::tv_cut::lemma_facts_ext(a1, *a, r0);
    }
    if there_x(r, z) {
        proof {
            reveal(wider);
            assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by { assert(facts_ok(a1.ns@, b.q, f0)); assert(facts_ok(a1.ns@, b.q, r0)); }
        }
        return;
    }
    r.push(Fact { t: z, v: 1 });
    proof {
        reveal(wider);
        assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by {
            assert(facts_ok(a1.ns@, b.q, f0));
            assert(facts_ok(a1.ns@, b.q, r0));
            assert(facts_ok(a.ns@, b.q, r0));
            lemma_ext_val(a1, *a, b.q, p);
            lemma_ext_val(a2, *a, b.q, k);
            assert(val(a.ns@, b.q, z) == 1);
            assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, b.q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
        }
    }
}

} // verus!
