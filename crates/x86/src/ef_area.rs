//! **What a function has written to the area for its result**, across a cut. The bytes are no object's that others may see and none that the frame's words are of, so a cut has them as writes of
//! what is there: `Stop::m.log` holds pairs of a place in the area and a term, `log_there` says that the memory has them, and from it follows that the writes change nothing.
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_call::kept_same;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::{lit, reads};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `rdi` at the function's entry: the area's address.
pub open spec fn is_rdi(ns: Seq<Node>, i: usize) -> bool { i < ns.len() && ns[i as int] == Node::Var((V_GPR + 7) as usize) }

// ---- the memory has them ----

/// `w` is `o` bytes into the area at `rdi`, which is `z` long, and says what `mem` has there.
pub open spec fn held_at(cs: Seq<Node>, q: Rho, w: Wr, rdi: u64, mem: Map<u64, u8>, z: u64, o: u64) -> bool {
    o + w.n <= z && val(cs, q, w.at) == wrap(rdi + o) && le_bytes(mem, wrap(rdi + o), w.n as nat) == val(cs, q, w.t)
}

pub open spec fn held(u: Fun, cs: Seq<Node>, q: Rho, w: Wr, rdi: u64, mem: Map<u64, u8>) -> bool {
    n_ok(w.n) && !u.sees && (u.area matches Some(z) && exists|o: u64| #[trigger] held_at(cs, q, w, rdi, mem, z, o))
}

#[verifier::opaque]
pub open spec fn log_there(u: Fun, cs: Seq<Node>, q: Rho, log: Seq<Wr>, rdi: u64, mem: Map<u64, u8>) -> bool { forall|i: int| 0 <= i < log.len() ==> held(u, cs, q, #[trigger] log[i], rdi, mem) }

/// The area is mapped, and does not wrap.
pub open spec fn area_there(u: Fun, rdi: u64, mem: Map<u64, u8>) -> bool {
    !u.sees && u.area is Some ==> rdi + u.area->Some_0 <= u64::MAX && forall|x: u64| rdi <= x < rdi + u.area->Some_0 ==> #[trigger] mem.dom().contains(x)
}

/// Two memories have the same bytes there.
pub open spec fn area_same(u: Fun, rdi: u64, m1: Map<u64, u8>, m2: Map<u64, u8>) -> bool {
    !u.sees && u.area is Some ==> rdi + u.area->Some_0 <= u64::MAX && forall|x: u64| rdi <= x < rdi + u.area->Some_0 ==> #[trigger] m1[x] == m2[x]
}

proof fn lemma_one_there(u: Fun, cs: Seq<Node>, q: Rho, w: Wr, rdi: u64, mem: Map<u64, u8>)
    requires held(u, cs, q, w, rdi, mem), area_there(u, rdi, mem),
    ensures crate::state::put_bytes(mem, val(cs, q, w.at), w.n as nat, val(cs, q, w.t) as nat) == mem,
{
    let z = u.area->Some_0;
    let o = choose|o: u64| #[trigger] held_at(cs, q, w, rdi, mem, z, o);
    let p = val(cs, q, w.at);
    assert forall|k: int| 0 <= k < w.n implies mem.dom().contains(#[trigger] wrap(p + k)) by { assert(wrap(p + k) == rdi + o + k); }
    crate::ef_ret::lemma_put_self(mem, p, w.n as nat);
}

/// **Such writes change nothing.**
pub proof fn lemma_log_there(u: Fun, cs: Seq<Node>, q: Rho, log: Seq<Wr>, rdi: u64)
    requires log_there(u, cs, q, log, rdi, q.mem), area_there(u, rdi, q.mem),
    ensures lmem(cs, q, log) == q.mem,
    decreases log.len(),
{
    if log.len() > 0 {
        let w = log.last();
        assert(log_there(u, cs, q, log.drop_last(), rdi, q.mem)) by {
            reveal(log_there);
            assert forall|i: int| 0 <= i < log.drop_last().len() implies held(u, cs, q, #[trigger] log.drop_last()[i], rdi, q.mem) by { assert(held(u, cs, q, log[i], rdi, q.mem)); }
        }
        lemma_log_there(u, cs, q, log.drop_last(), rdi);
        assert(held(u, cs, q, w, rdi, q.mem)) by { reveal(log_there); assert(held(u, cs, q, log[log.len() - 1], rdi, q.mem)); }
        lemma_one_there(u, cs, q, w, rdi, q.mem);
    }
}

proof fn lemma_in_line(r: u64, o: u64, k: int)
    requires 0 <= k, r + o + k <= u64::MAX,
    ensures wrap(wrap(r + o) + k) == r + o + k,
{
}

proof fn lemma_held_too(u: Fun, cs: Seq<Node>, q: Rho, q2: Rho, w: Wr, rdi: u64, m1: Map<u64, u8>, m2: Map<u64, u8>)
    requires held(u, cs, q, w, rdi, m1), area_same(u, rdi, m1, m2), val(cs, q2, w.at) == val(cs, q, w.at), val(cs, q2, w.t) == val(cs, q, w.t),
    ensures held(u, cs, q2, w, rdi, m2),
{
    let z = u.area->Some_0;
    let o = choose|o: u64| #[trigger] held_at(cs, q, w, rdi, m1, z, o);
    let p = wrap(rdi + o);
    assert forall|k: int| 0 <= k < w.n implies m1[#[trigger] wrap(p + k)] == m2[wrap(p + k)] by { lemma_in_line(rdi, o, k); }
    crate::mem_run::lemma_le_same(m1, m2, p, w.n as nat);
    assert(held_at(cs, q2, w, rdi, m2, z, o));
}

/// They are there in another memory with the same area, and under a valuation that gives the terms the same values.
pub proof fn lemma_there_too(u: Fun, cs: Seq<Node>, q: Rho, q2: Rho, log: Seq<Wr>, rdi: u64, m1: Map<u64, u8>, m2: Map<u64, u8>)
    requires log_there(u, cs, q, log, rdi, m1), area_same(u, rdi, m1, m2), forall|i: usize| #[trigger] val(cs, q2, i) == val(cs, q, i),
    ensures log_there(u, cs, q2, log, rdi, m2),
{
    hide(held);
    reveal(log_there);
    assert forall|i: int| 0 <= i < log.len() implies held(u, cs, q2, #[trigger] log[i], rdi, m2) by {
        assert(held(u, cs, q, log[i], rdi, m1));
        lemma_held_too(u, cs, q, q2, log[i], rdi, m1, m2);
    }
}

// ---- the check ----

/// Where the facts hold, the machine's writes leave the site's term there.
#[verifier::opaque]
pub open spec fn kept_is(sa: Seq<Node>, k: Slot, s1: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(ns, q, fs) ==> kept_same(sa, sq(ns, q, s1), k, ns, q, m.log@)
}

pub fn kept_one(cs: &Arena, k: &Slot, s1: &Vec<usize>, rdi: usize, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: bool)
    requires jn_ok(*cs, s1@, a0, *old(a), fs@), n_ok(k.n), is_rdi(a0.ns@, rdi), log_in(a0.ns@, m.log@),
    ensures jn_ok(*cs, s1@, a0, *final(a), fs@), r ==> kept_is(cs.ns@, *k, s1@, a0.ns@, fs@, *m),
{
    let ghost a1 = *a;
    let p = crate::tv_words::offset(a, rdi, k.off);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), m.log@); }
    let x = crate::ef_logs::read(a, fs, &m.log, p, k.n);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); lemma_ids_ext(a0, a3, s1@); }
    let x = match x { Some(x) => x, None => return false };
    let r = term_same(cs, k.t, s1, Ghost(a3), a, fs, x);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if r {
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a2.ns@, q, p) == wrap(q.vars[V_GPR + 7] + k.off) by {
                lemma_ext_val(a0, a1, q, rdi);
                assert(val(a0.ns@, q, rdi) == q.vars[V_GPR + 7]);
            }
            lemma_kept_is(cs.ns@, *k, s1@, a0, a2, a3, fs@, *m, p, x);
        }
    }
    r
}

proof fn lemma_kept_is(sa: Seq<Node>, k: Slot, s1: Seq<usize>, a0: Arena, a2: Arena, a3: Arena, fs: Seq<Fact>, m: MS, p: usize, x: usize)
    requires
        ext(a0, a2), ext(a0, a3), facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), ids_in(a0.ns@, s1), forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a2.ns@, q, p) == wrap(q.vars[V_GPR + 7] + k.off),
        reads(a2.ns@, fs, m.log@, p, k.n, a3.ns@, x), term_is(sa, k.t, s1, a3.ns@, fs, x),
    ensures kept_is(sa, k, s1, a0.ns@, fs, m),
{
    crate::tv_cut::lemma_facts_ext(a0, a2, fs);
    crate::tv_cut::lemma_facts_ext(a0, a3, fs);
    lemma_ids_ext(a0, a3, s1);
    reveal(kept_is);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies kept_same(sa, sq(a0.ns@, q, s1), k, a0.ns@, q, m.log@) by {
        let (lay, s0) = choose|lay: crate::abi::Layout, s0: crate::state::MState| #[trigger] pin(q, lay, s0);
        lemma_lmem_ext(a0, a2, q, m.log@);
        assert(facts_ok(a2.ns@, q, fs) && facts_ok(a3.ns@, q, fs));
        assert(valn(a3.ns@, q, s1) == valn(a0.ns@, q, s1));
        assert(val(a2.ns@, q, p) == wrap(q.vars[V_GPR + 7] + k.off));
        assert(pin(q, lay, s0));
        reveal(reads);
    }
}

/// The write `w` of the cut is what the node's writes leave.
pub open spec fn wr_at(cs: Seq<Node>, w: Wr, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, rdi: usize, m: MS, z: u64, o: u64) -> bool {
    o + w.n <= z && term_off(cs, w.at, ids, ns, rdi, o) && kept_is(cs, Slot { off: o, n: w.n, t: w.t }, ids, ns, fs, m)
}

pub open spec fn wr_is(u: Fun, cs: Seq<Node>, w: Wr, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, rdi: usize, m: MS) -> bool {
    n_ok(w.n) && !u.sees && (u.area matches Some(z) && exists|o: u64| #[trigger] wr_at(cs, w, ids, ns, fs, rdi, m, z, o))
}

#[verifier::opaque]
pub open spec fn log_is(u: Fun, cs: Seq<Node>, log: Seq<Wr>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, rdi: usize, m: MS) -> bool {
    forall|i: int| 0 <= i < log.len() ==> wr_is(u, cs, #[trigger] log[i], ids, ns, fs, rdi, m)
}

/// The cut's writes `log`, over `ids`, are what those of the node `m` leave.
pub fn log_same(u: &Fun, cs: &Arena, log: &Vec<Wr>, ids: &Vec<usize>, rdi: usize, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), is_rdi(a0.ns@, rdi), log_in(a0.ns@, m.log@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> log_is(*u, cs.ns@, log@, ids@, a0.ns@, fs@, rdi, *m),
{
    let mut i: usize = 0;
    while i < log.len()
        invariant
            i <= log@.len(), jn_ok(*cs, ids@, a0, *a, fs@), is_rdi(a0.ns@, rdi), log_in(a0.ns@, m.log@),
            forall|k: int| 0 <= k < i ==> wr_is(*u, cs.ns@, #[trigger] log@[k], ids@, a0.ns@, fs@, rdi, *m),
        decreases log@.len() - i,
    {
        let w = &log[i];
        let z = match u.area { Some(z) => z, None => return false };
        let o = match crate::ef_match::past(cs, w.at, V_GPR + 7) { Some(o) => o, None => return false };
        if u.sees || !(w.n == 1 || w.n == 2 || w.n == 4 || w.n == 8) || o > z || w.n as u64 > z - o { return false; }
        if !term_off_x(cs, w.at, ids, Ghost(a0), a, Ghost(fs@), rdi, o) { return false; }
        if !kept_one(cs, &Slot { off: o, n: w.n, t: w.t }, ids, rdi, Ghost(a0), a, fs, m) { return false; }
        proof { assert(wr_at(cs.ns@, *w, ids@, a0.ns@, fs@, rdi, *m, z, o)); }
        i += 1;
    }
    proof { reveal(log_is); }
    true
}

/// What the check says of a valuation.
pub proof fn lemma_log_is(u: Fun, cs: Seq<Node>, log: Seq<Wr>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, rdi: usize, m: MS, q: Rho)
    requires log_is(u, cs, log, ids, ns, fs, rdi, m), lit(q, None), facts_ok(ns, q, fs), is_rdi(ns, rdi),
    ensures log_there(u, cs, sq(ns, q, ids), log, q.vars[V_GPR + 7], lmem(ns, q, m.log@)),
{
    reveal(log_is);
    reveal(log_there);
    reveal(kept_is);
    let (q2, x) = (sq(ns, q, ids), q.vars[V_GPR + 7]);
    assert(val(ns, q, rdi) == x);
    assert forall|i: int| 0 <= i < log.len() implies held(u, cs, q2, #[trigger] log[i], x, lmem(ns, q, m.log@)) by {
        let w = log[i];
        assert(wr_is(u, cs, w, ids, ns, fs, rdi, m));
        let z = u.area->Some_0;
        let o = choose|o: u64| #[trigger] wr_at(cs, w, ids, ns, fs, rdi, m, z, o);
        assert(kept_same(cs, q2, Slot { off: o, n: w.n, t: w.t }, ns, q, m.log@));
        assert(held_at(cs, q2, w, x, lmem(ns, q, m.log@), z, o));
    }
}

} // verus!
