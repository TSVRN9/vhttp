//! **The place of a leaf's result after its return, and the way on** (docs/x86/calls.md §2.5, stage E7): `ef_leafcall::dest_to` and `ef_leafcall::lands` decided. A place whose terms use one of the nine
//! variables that the return makes is refused.
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::{entry_ids, lemma_vars_at};
use crate::ef_arrive::{both, joins_x, plain_x};
use crate::ef_cut::*;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{dest_to, lands};
use crate::ef_leafcall::Then;
use crate::ef_end::st_copy;
use crate::ef_put::put;
use crate::tv_seg::arena_clone;
#[cfg(verus_keep_ghost)]
use crate::ef_walk::lemma_like_in;
use crate::ef_term::jump;
#[cfg(verus_keep_ghost)]
use crate::ef_left::q_after;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{fr_in, pl_in, st_in};
use crate::ef_state::SPl;
#[cfg(verus_keep_ghost)]
use crate::ef_val::cks_in;
use crate::ef_val::{Ck, PK};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
use crate::tv_cut::IDEPTH;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The term has one value under any two valuations that agree on the first `n` variables.
pub open spec fn early(ns: Seq<Node>, i: usize, n: int) -> bool {
    forall|q: Rho, q2: Rho| #![trigger val(ns, q, i), val(ns, q2, i)] n <= q.vars.len() && n <= q2.vars.len() && q.vars.take(n) == q2.vars.take(n) ==> val(ns, q, i) == val(ns, q2, i)
}

/// `fuel` bounds the depth.
pub fn early_x(a: &Arena, i: usize, n: usize, fuel: u8) -> (r: bool)
    requires a.wf(),
    ensures r ==> early(a.ns@, i, n as int),
    decreases fuel,
{
    if fuel == 0 || i >= a.ns.len() { return false; }
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Const(_) => true,
        Node::Var(k) => {
            proof {
                if k < n {
                    assert forall|q: Rho, q2: Rho| #![trigger val(a.ns@, q, i), val(a.ns@, q2, i)] n <= q.vars.len() && n <= q2.vars.len() && q.vars.take(n as int) == q2.vars.take(n as int) implies val(a.ns@, q, i) == val(a.ns@, q2, i) by {
                        assert(q.vars.take(n as int)[k as int] == q.vars[k as int] && q2.vars.take(n as int)[k as int] == q2.vars[k as int]);
                    }
                }
            }
            k < n
        },
        Node::Bin(op, x, y) => {
            if !early_x(a, x, n, fuel - 1) || !early_x(a, y, n, fuel - 1) { return false; }
            proof {
                assert forall|q: Rho, q2: Rho| #![trigger val(a.ns@, q, i), val(a.ns@, q2, i)] n <= q.vars.len() && n <= q2.vars.len() && q.vars.take(n as int) == q2.vars.take(n as int) implies val(a.ns@, q, i) == val(a.ns@, q2, i) by {
                    assert(val(a.ns@, q, x) == val(a.ns@, q2, x) && val(a.ns@, q, y) == val(a.ns@, q2, y));
                }
            }
            true
        },
        Node::Low(_, x) => {
            if !early_x(a, x, n, fuel - 1) { return false; }
            proof {
                assert forall|q: Rho, q2: Rho| #![trigger val(a.ns@, q, i), val(a.ns@, q2, i)] n <= q.vars.len() && n <= q2.vars.len() && q.vars.take(n as int) == q2.vars.take(n as int) implies val(a.ns@, q, i) == val(a.ns@, q2, i) by {
                    assert(val(a.ns@, q, x) == val(a.ns@, q2, x));
                }
            }
            true
        },
        _ => false,
    }
}

pub open spec fn pk_early(ns: Seq<Node>, k: PK, n: int) -> bool { match k { PK::Word(t) => early(ns, t, n), PK::Own { off, .. } => early(ns, off, n) } }

fn pk_early_x(a: &Arena, k: PK, n: usize) -> (r: bool)
    requires a.wf(),
    ensures r ==> pk_early(a.ns@, k, n as int),
{
    match k { PK::Word(t) => early_x(a, t, n, IDEPTH), PK::Own { off, .. } => early_x(a, off, n, IDEPTH) }
}

proof fn lemma_pk_early(cs: Seq<Node>, q1: Rho, q2: Rho, n: int, c: PK, ns: Seq<Node>, q: Rho, k: PK, ps: Seq<usize>)
    requires pk_same(cs, q1, c, ns, q, k, ps), pk_early(cs, c, n), n <= q1.vars.len(), n <= q2.vars.len(), q1.vars.take(n) == q2.vars.take(n),
    ensures pk_same(cs, q2, c, ns, q, k, ps),
{
    match c { PK::Word(t) => { assert(val(cs, q1, t) == val(cs, q2, t)); }, PK::Own { off, .. } => { assert(val(cs, q1, off) == val(cs, q2, off)); } }
}

/// **`d`, on the terms of the node, is `d1` on those of the cut after the return.**
pub fn dest_x(c1: &Stop, bs: &Vec<usize>, a: &mut Arena, fs: &Vec<Fact>, ids: &Vec<usize>, ps: &Vec<usize>, d: &SPl, d1: &SPl) -> (r: bool)
    requires old(a).wf(), c1.a.wf(), entry_ids(old(a).ns@, bs@), ids_in(old(a).ns@, ids@), facts_in(old(a).ns@, fs@), pl_in(old(a).ns@, *d),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> dest_to(*c1, old(a).ns@, fs@, ids@, ps@, *d, *d1),
{
    let ghost a0 = *a;
    if ids.len() > 0xffff || !plain_x(&c1.a) { return false; }
    let n = V_CUT + ids.len();
    if !pk_early_x(&c1.a, d1.p, n) { return false; }
    if let Some(k) = d1.meta { if !pk_early_x(&c1.a, k, n) { return false; } }
    proof { assert(ids_in(a0.ns@, bs@)); }
    let sb = both(bs, ids, Ghost(a0.ns@));
    if !pl_join(&c1.a, d1, &sb, Ghost(a0), a, fs, d, ps) { return false; }
    proof {
        assert forall|q: Rho, ws: Seq<u64>| q.vars.len() >= V_CUT && ws.len() == 9 && #[trigger] facts_ok(a0.ns@, q, fs@) implies pl_same(c1.a.ns@, #[trigger] q_after(vars_at(a0.ns@, q, ids@), ws), *d1, a0.ns@, q, *d, ps@) by {
            lemma_dest_at(*c1, a0.ns@, fs@, bs@, ids@, ps@, *d, *d1, q, ws);
        }
        reveal(dest_to);
    }
    true
}

proof fn lemma_dest_at(c1: Stop, ns: Seq<Node>, fs: Seq<Fact>, bs: Seq<usize>, ids: Seq<usize>, ps: Seq<usize>, d: SPl, d1: SPl, q: Rho, ws: Seq<u64>)
    requires
        entry_ids(ns, bs), pl_is(c1.a.ns@, d1, bs + ids, ns, fs, d, ps), pk_early(c1.a.ns@, d1.p, V_CUT + ids.len()), d1.meta matches Some(k) ==> pk_early(c1.a.ns@, k, V_CUT + ids.len()),
        q.vars.len() >= V_CUT, facts_ok(ns, q, fs),
    ensures pl_same(c1.a.ns@, q_after(vars_at(ns, q, ids), ws), d1, ns, q, d, ps),
{
    let (q1, n) = (vars_at(ns, q, ids), V_CUT + ids.len());
    let q2 = q_after(q1, ws);
    lemma_vars_at(ns, q, bs, ids);
    assert(q1.vars.len() == n);
    assert(q1.vars.take(n) =~= q2.vars.take(n));
    lemma_pk_early(c1.a.ns@, q1, q2, n, d1.p, ns, q, d.p, ps);
    match (d1.meta, d.meta) { (Some(x), Some(y)) => { lemma_pk_early(c1.a.ns@, q1, q2, n, x, ns, q, y, ps); }, _ => {} }
}

/// The nodes `bs` are the entry's variables.
pub fn entry_ids_x(a: &Arena, bs: &Vec<usize>) -> (r: bool)
    ensures r ==> entry_ids(a.ns@, bs@),
{
    if bs.len() != V_CUT { return false; }
    let mut k: usize = 0;
    while k < V_CUT
        invariant k <= V_CUT, bs@.len() == V_CUT, forall|i: int| 0 <= i < k ==> (#[trigger] bs@[i]) < a.ns@.len() && a.ns@[bs@[i] as int] == Node::Var(i as usize),
        decreases V_CUT - k,
    {
        if bs[k] >= a.ns.len() { return false; }
        match a.ns[bs[k]] { Node::Var(v) => if v != k { return false; }, _ => return false }
        k += 1;
    }
    true
}

pub fn ids_in_x(a: &Arena, ids: &Vec<usize>) -> (r: bool)
    ensures r ==> ids_in(a.ns@, ids@),
{
    let mut k: usize = 0;
    while k < ids.len()
        invariant k <= ids@.len(), forall|i: int| 0 <= i < k ==> #[trigger] ids@[i] < a.ns@.len(),
        decreases ids@.len() - k,
    {
        if ids[k] >= a.ns.len() { return false; }
        k += 1;
    }
    true
}

/// **From the cut `c1` after the return, with the result `cs` written to `d1` and MIR in its block `k`, the machine being where it is, to the cut `c2`.** `bs`, `ids`, `ps`: the entry's
/// variables, and those of `c2` with its private objects, in the nodes of `c1`.
pub fn lands_x(Ghost(t): Ghost<Tab>, u: &Fun, c1: &Stop, c2: &Stop, d1: &SPl, cs: &Vec<Ck>, n: usize, k: usize, bs: &Vec<usize>, ids: &Vec<usize>, ps: &Vec<usize>) -> (r: Option<Ghost<Then>>)
    requires
        c1.f < t.funs.len(), t.funs[c1.f as int] == *u, c1.a.wf(), st_in(c1.a.ns@, c1.st), facts_in(c1.a.ns@, c1.facts@), ms_in(c1.a.ns@, u.g.stk, c1.m), pl_in(c1.a.ns@, *d1), cks_in(c1.a.ns@, cs@), crate::ef_cans::rds_in(c1.a.ns@, c1.cans@),
    ensures r matches Some(y) ==> lands(t, *c1, *c2, y@) && y@.d1 == *d1 && y@.cs == cs@ && y@.n == n && y@.k == k,
{
    if c2.f != c1.f || !plain_x(&c2.a) { return None; }
    let (mut a, st) = (arena_clone(&c1.a), st_copy(&c1.st));
    let m = &c1.m;
    let ghost (g1, a1, r1) = (*c1, a, st);
    proof { lemma_like_in(a1.ns@, c1.st, st); }
    let st1 = match put(&mut a, st, d1, cs, n) { Some(r) => r, None => return None };
    let ghost (a2, g2) = (a, st1);
    let st2 = match jump(st1, k) { Some(r) => r, None => return None };
    proof { crate::tv_cut::lemma_facts_ext(g1.a, a2, c1.facts@); }
    let facts = crate::ef_cans::rds_open(Ghost(g1.a), &c1.cans, &mut a, &c1.facts);
    let ghost a3 = a;
    if !entry_ids_x(&a, bs) || !ids_in_x(&a, ids) { return None; }
    proof {
        lemma_ext_trans(g1.a, a2, a3);
        crate::tv_cut::lemma_ms_ext(g1.a, a3, u.g.stk, *m);
        assert(st_in(a2.ns@, st2)) by { assert(fr_in(a2.ns@, g2.frs@.last())); }
        crate::ef_seg::lemma_st_ext(a2, a3, arbitrary(), arbitrary(), st2, arbitrary());
    }
    if !joins_x(Ghost(t), u, c2, bs, &mut a, &facts, Ghost(u.g.stk), m, &st2, ids, ps) { return None; }
    let ghost y = Then { a1, r1, d1: *d1, cs: cs@, n, a2, r: g2, k, r2: st2, ids: ids@, ps: ps@, a3, fs: facts@ };
    proof { assert(lands(t, g1, *c2, y)) by { reveal(lands); } }
    Some(Ghost(y))
}

} // verus!
