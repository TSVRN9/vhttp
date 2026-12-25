//! **Two places that MIR says are apart** (docs/x86/calls.md §2.4a): `typed_swap_nonoverlapping` and `copy_nonoverlapping` are undefined where their places meet. MIR's addresses are not
//! the machine's, but both places are bytes of living objects, whose own places are apart, so the machine's words are apart too. After the call the path has the two facts of
//! `ef_apart::apart_facts`: LLVM reads the one place after it has written the other.
use crate::ef_act::Rd;
#[cfg(verus_keep_ghost)]
use crate::ef_apart::{off_all, told_apart};
#[cfg(verus_keep_ghost)]
use crate::ef_left::clear_of;
#[cfg(verus_keep_ghost)]
use crate::ef_may::has;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::{wrap, MState};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{target, Mem, Pl, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::apart;
#[cfg(verus_keep_ghost)]
use crate::state::writable;
use vstd::prelude::*;

verus! {

/// Where the machine has the object of `p`, and the word for `p` in it.
proof fn lemma_in_obj(v: Vw, s: MState, p: PV, x: u64, n: u64, w: bool) -> (a: nat)
    requires mem_rep(v.kn, v.mem, v.l, s), ptr_rep(v.kn, v.mem, v.l, p, x as nat), n > 0, has(v.mem, p, n as nat, w),
    ensures
        target(v.mem, p, n as nat) matches Some((id, d)) && d + n <= v.mem.objs[id as int].size && x == a + d && a + v.mem.objs[id as int].size <= u64::MAX && v.mem.objs[id as int].live
            && (if frozen(v.mem, id) { v.kn.copy.contains((id, a)) } else { (v.l.at)(id) == Some(a) }) && p.addr == v.mem.objs[id as int].addr + d,
{
    let (id, d) = target(v.mem, p, n as nat)->Some_0;
    let o = v.mem.objs[id as int];
    let a = if frozen(v.mem, id) { choose|a: nat| #[trigger] v.kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr) } else { (v.l.at)(id)->Some_0 };
    if !frozen(v.mem, id) { assert(seen(v.mem, v.l, id)); }
    assert(obj_rep(v.kn, v.mem, v.l, o, a, s));
    crate::tv_step_rg::lemma_wrap_id((a + d) as u64);
    a
}

/// **The machine's words of two places that are apart in MIR are apart.** One of them may be written.
proof fn lemma_clear(v: Vw, s: MState, p: PV, r: PV, x: u64, y: u64, n: u64)
    requires
        mem_rep(v.kn, v.mem, v.l, s), ptr_rep(v.kn, v.mem, v.l, p, x as nat), ptr_rep(v.kn, v.mem, v.l, r, y as nat), n > 0,
        has(v.mem, p, n as nat, true), has(v.mem, r, n as nat, false), apart(p.addr, n as nat, r.addr, n as nat),
    ensures clear_of(y, n, x, n),
{
    let a = lemma_in_obj(v, s, p, x, n, true);
    let c = lemma_in_obj(v, s, r, y, n, false);
    let (j, d) = target(v.mem, p, n as nat)->Some_0;
    let (k, f) = target(v.mem, r, n as nat)->Some_0;
    if j == k {
    } else if frozen(v.mem, k) {
        // a byte of both would be one that may be written and one that may not
        if !clear_of(y, n, x, n) {
            assert(seen(v.mem, v.l, j));
            let z = if x < y { y } else { x };
            let (i, h) = (z - a, z - c);
            assert(writable(s, a as u64, v.mem.objs[j as int].size));
            assert(s.wr.contains(wrap(a + i)));
            assert(!s.wr.contains(wrap(c + h)));
        }
    } else {
        assert(seen(v.mem, v.l, j) && seen(v.mem, v.l, k));
        let (g, h) = (extent(v.mem, v.l, j), extent(v.mem, v.l, k));
        assert(off(g, h));
        crate::ef_leaf::lemma_extent(v.kn, v.mem, v.l, s, j);
        crate::ef_leaf::lemma_extent(v.kn, v.mem, v.l, s, k);
    }
}

/// After an operation that needs the `n` bytes at `d`, which it writes, and those at `e` apart, not only the facts `f1` hold but `f2`.
#[verifier::opaque]
pub open spec fn parted(ns: Seq<Node>, st: SSt, d: SPl, e: SPl, n: nat, f1: Seq<Fact>, f2: Seq<Fact>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, pe: Pl| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f1) && #[trigger] pl_ok(v, ns, b.q, d, pl) && #[trigger] pl_ok(v, ns, b.q, e, pe)
        && has(v.mem, pl.p, n, true) && has(v.mem, pe.p, n, false) && apart(pl.p.addr, n, pe.p.addr, n) ==> facts_ok(ns, b.q, f2)
}

/// **The facts after such an operation.** Both places are known by their words.
pub fn part(a: &mut Arena, fs: Vec<Fact>, Ghost(st): Ghost<SSt>, d: &SPl, e: &SPl, n: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), pl_in(old(a).ns@, *d), pl_in(old(a).ns@, *e), st_in(old(a).ns@, st),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), parted(final(a).ns@, st, *d, *e, n as nat, fs@, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let (x, y) = match (d.p, e.p) { (PK::Word(x), PK::Word(y)) if n > 0 => (x, y), _ => { proof { reveal(parted); } return fs } };
    let k = konst(a, n as u64);
    let ghost a1 = *a;
    let mut es: Vec<Rd> = Vec::new();
    es.push(Rd { t: y, n: 0, w: None, h: n as u64 });
    proof { lemma_facts_ext(a0, a1, fs@); }
    let r = crate::ef_apart::apart_facts(a, &fs, &es, x, k);
    proof {
        lemma_ext_trans(a0, a1, *a);
        let ns = a.ns@;
        assert(parted(ns, st, *d, *e, n as nat, fs@, r@)) by {
            reveal(parted);
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, pe: Pl| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, fs@) && #[trigger] pl_ok(v, ns, b.q, *d, pl) && #[trigger] pl_ok(v, ns, b.q, *e, pe)
                && has(v.mem, pl.p, n as nat, true) && has(v.mem, pe.p, n as nat, false) && apart(pl.p.addr, n as nat, pe.p.addr, n as nat) implies facts_ok(ns, b.q, r@) by {
                crate::ef_store::lemma_st_facts(cx_of(b, v), ns, b.q, st, p.c);
                lemma_clear(v, virt(cx_of(b, v), ns, b.q, st.log@), pl.p, pe.p, val(ns, b.q, x), val(ns, b.q, y), n as u64);
                lemma_ext_val(a1, *a, b.q, k);
                assert(off_all(ns, b.q, es@, x, k));
            }
        }
    }
    r
}

} // verus!
