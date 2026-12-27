//! **A block of MIR that calls a routine of the runtime, as a step of the walk** (docs/x86/calls.md §2.5, stage E7): `ef_seg::seg` from the block's start, the machine already at the routine's
//! first instruction. `ef_toleaf::thm_to_leaf` brings MIR to the call or shows the block undefined (`ef_ending::thm_end_block`); `ef_routine_x::thm_routine` does the rest.
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::entry_ids;
use crate::ef_arrive::{joins_x, plain_x};
#[cfg(verus_keep_ghost)]
use crate::ef_callee::svs_in;
use crate::ef_dest_x::{dest_x, lands_x};
use crate::ef_left_x::comes_back_x;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{pl_in, st_in};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::log_in;
use crate::tv_seg::arena_clone;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, ends, joins, lemma_knows, one_run, We};
use crate::ef_cut::Stop;
#[cfg(verus_keep_ghost)]
use crate::ef_ending::thm_end_block;
#[cfg(verus_keep_ghost)]
use crate::ef_go::{goal, Went};
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{holds_at, way};
use crate::ef_leafcall::Way;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::sent_if;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::is_leaf_of;
#[cfg(verus_keep_ghost)]
use crate::ef_left::comes_back;
#[cfg(verus_keep_ghost)]
use crate::ef_routine::{near, spill_ok, there};
use crate::ef_routine_x::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{lemma_mac_ext, mac_ok, mir_ok, seg, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Ch, Pt, Side};
use crate::ef_state::SSt;
use crate::ef_toleaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::{amid, at_block, stmts_go};
#[cfg(verus_keep_ghost)]
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::ms_in;
use crate::tv_sym::MS;
#[cfg(verus_keep_ghost)]
use crate::tv_term::{ext, facts_in, facts_ok, Node};
use crate::tv_term::{Arena, Fact};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, Body};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EFr, Mem, Pl};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{panics, Tgt};
use crate::ef_state::SPl;
use crate::ef_val::{Ck, CK, PK};
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
use ctmir::sem_eff_okx::x_panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xl::x_leaf_of;
use ctmir::sem_eff_xt::{x_szal, Cx};
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::soft_ok;
use vstd::prelude::*;

verus! {

/// **No byte that the block sends to the kernel is part of a pointer**, from whatever pair it starts. It is decided where the kernel reads no memory (`silent_x`); elsewhere the pair before the call may be one that nothing is said of (`spill_ok`).
#[verifier::opaque]
pub open spec fn sends_plain(w: Side, r: Rou, c: LCall, ns: Seq<Node>, fs: Seq<Fact>, st: SSt) -> bool {
    r matches Rou::Sys { nr, .. } ==> forall|b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl|
        #[trigger] to_leaf(w, Leaf::Syscall, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))) ==> sent_if(mem, nr as nat, tg.vs)
}

/// The instance that MIR calls for `exit` is not one that panics.
#[verifier::opaque]
pub open spec fn exits(w: Side) -> bool { forall|tg: Tgt| #[trigger] is_leaf_of(w, tg, Leaf::Exit) ==> !panics(w.m.insts@[tg.j as int]) }

/// What the checks show of the call, for the program `m1`.
pub open spec fn checked(m1: MirCrate, t: Tab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way) -> bool {
    &&& joins(t, x.c0, ns, fs, m, st, x.ids, x.ps) && comes_back(t, x.c0, x.c1, x.k, x.need) && x.k % 16 == 0 && x.need == need_of(r) && rou_ok(ns, fs, m, c.args@, x.k, r) && soft_ok(t, x, leaf_is(r))
    &&& r is Exit || (forall|w: Side| w.m == m1 ==> #[trigger] way(w, t, ns, fs, c, x)) && x.y.cs == res_of(r, x.c1.m.g@[0]) && x.y.n == res_of(r, 0).len() * 8
}

/// What the checks and the image show of the call, the block's step apart.
pub open spec fn served_by(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, tab: ReTab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way) -> bool {
    &&& checked(w.m, t, r, ns, fs, m, st, c, x)
    &&& row(we.img, tab, r, x.c0.m.pc) && (we.heap || cold_ok(r)) && we.kn.recs == wrap(we.base + tab.recs) && env_ok(w.z.e)
    &&& if r is Exit { exits(w) } else { holds_at(t, we, w, x.c2, inv) }
}

proof fn lemma_near(w: Side, t: Tab, we: We, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl)
    requires
        to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), begun(t, we, x.c0.f as nat, b), mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, p), p.c.stk.len() > 0,
        joins(t, x.c0, ns, fs, m, st, x.ids, x.ps), comes_back(t, x.c0, x.c1, x.k, x.need), x.k % 16 == 0, soft_ok(t, x, l),
    ensures near(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), is_leaf_of(w, tg, l),
{
    let pm = amid(p, ch1, mem, fr);
    assert(mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, pm));
    assert(ends(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm));
    reveal(near);
}

proof fn lemma_from(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, p: Pt, ch1: Ch, v: Vw,
    o: Result<(Mem, EFr, Tgt, Pl), ctmir::sem_eff::Er>)
    requires
        to_leaf(w, leaf_is(r), c, ns, fs, st, b, p, ch1, v, o), served_by(w, t, we, inv, tab, r, ns, fs, m, st, c, x), sends_plain(w, r, c, ns, fs, st) || spill_ok(w, inv, g), begun(t, we, x.c0.f as nat, b),
        mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, p), p.c.stk.len() > 0,
    ensures goal(w, inv, p, g),
{
    hide(to_leaf);
    match o {
        Err(e) => { thm_end_block(w, inv, g, leaf_is(r), ns, fs, st, c, b, v, p, ch1, e); },
        Ok((mem, fr, tg, d)) => {
            lemma_near(w, t, we, leaf_is(r), ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
            reveal(sends_plain);
            reveal(exits);
            reveal(there);
            thm_routine(w, t, we, inv, g, tab, r, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
        },
    }
}

/// **From every pair at the start of the block, the machine at the routine, the runs come to the cut after the call or to a common end.**
pub proof fn thm_seg_leaf(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, r: Rou, bd: Body, k: BasicBlock, a0: Arena, a2: Arena, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt,
    f2: Seq<Fact>, st2: SSt, m: MS, c: LCall, x: Way)
    requires
        ext(a0, a2), ms_in(a0.ns@, t.funs[x.c0.f as int].g.stk, m), at_block(w, st, bd, k), stmts_go(w, bd, k.statements@, k.statements@.len(), a0.ns@, f0, st, n1, f1, st1),
        leaf_goes(w, bd, k.terminator.kind, leaf_is(r), c, n1, f1, st1, a2.ns@, f2, st2), served_by(w, t, we, inv, tab, r, a2.ns@, f2, m, st2, c, x), sends_plain(w, r, c, a2.ns@, f2, st2) || spill_ok(w, inv, g), one_run(we, w),
    ensures seg(w, inv, |b: Bk| begun(t, we, x.c0.f as nat, b), t.funs[x.c0.f as int].g, a0.ns@, f0, m, st, g),
{
    let gl = t.funs[x.c0.f as int].g;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, gl, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && begun(t, we, x.c0.f as nat, b) implies goal(w, inv, p, g) by {
        lemma_knows(t, we, w, x.c0.f as nat, b);
        let (ch1, v1, o) = thm_to_leaf(w, bd, k, leaf_is(r), c, a0.ns@, f0, st, n1, f1, st1, a2.ns@, f2, st2, b, v, p);
        lemma_mac_ext(w, gl, a0, a2, m, b, p);
        lemma_from(w, t, we, inv, g, tab, r, a2.ns@, f2, m, st2, c, x, b, p, ch1, v1, o);
    }
    reveal(seg);
}

// ---- deciding what is left of it ----

/// **`sends_plain` for a call in which the kernel reads no memory**, and for the other routines. Left are write, bind, setsockopt, sendto, recvfrom, openat and ppoll.
pub fn silent_x(r: Rou) -> (o: bool)
    ensures o ==> forall|w: Side, c: LCall, ns: Seq<Node>, fs: Seq<Fact>, st: SSt| #[trigger] sends_plain(w, r, c, ns, fs, st),
{
    let o = match r { Rou::Sys { nr, .. } => nr != 1 && nr != 49 && nr != 54 && nr != 44 && nr != 257 && nr != 271 && nr != 45, _ => true };
    proof {
        if o {
            assert(r matches Rou::Sys { nr, .. } ==> forall|k: int| 0 <= k < 6 ==> !#[trigger] crate::ef_sys::takes(nr as nat, k));
            reveal(sends_plain);
        }
    }
    o
}

/// `exits` decided, from the instances of the program.
pub fn exits_x(m: &MirCrate) -> (r: bool)
    ensures r ==> forall|w: Side| w.m == *m ==> #[trigger] exits(w),
{
    let mut j: usize = 0;
    while j < m.insts.len()
        invariant j <= m.insts@.len(), forall|i: int| 0 <= i < j && leaf_of(#[trigger] m.insts@[i]) == Some(Leaf::Exit) ==> !panics(m.insts@[i]),
        decreases m.insts@.len() - j,
    {
        if x_panics(&m.insts[j]) { if let Some(Leaf::Exit) = x_leaf_of(&m.insts[j]) { return false; } }
        j += 1;
    }
    proof { reveal(exits); }
    true
}

/// `way` decided, the cuts apart: the result's place is a private object, or it has no bytes, and `n` is the size of its type.
pub fn place_x(cx: &Cx, d: &SPl, n: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> (szal(*cx.m, d.ty) matches Some((z, _)) && n == z && (d.p is Own || z == 0)),
{
    match x_szal(cx, d.ty) { Some((z, _)) => z == n && (z == 0 || matches!(d.p, PK::Own { .. })), None => false }
}

/// What a producer proposes for a call that returns: the cut after it, the place of the result on the terms of the first, the nodes there of the entry's
/// variables, and what the variables and private objects of the cut that the walk goes on to are there. Nothing of it is trusted.
pub struct Back { pub c1: Stop, pub d1: SPl, pub bs: Vec<usize>, pub ids: Vec<usize>, pub ps: Vec<usize> }

fn res_x(r: Rou, a: usize) -> (v: Vec<Ck>)
    ensures v@ == res_of(r, a),
{
    let v = match r { Rou::Dealloc | Rou::Free { .. } => Vec::new(), Rou::Sys { .. } => vec![Ck { n: 8, k: CK::Int(a) }], _ => vec![Ck { n: 8, k: CK::Word(a) }] };
    proof { assert(v@ =~= res_of(r, a)); }
    v
}

pub fn need_x(r: Rou) -> (n: u64)
    ensures n == need_of(r),
{
    match r { Rou::Sys { .. } | Rou::Exit => 0, Rou::Realloc { .. } => 48, _ => 16 }
}

/// **The check of a call of a routine.** `a`, `fs`, `m`, `st`: the node where MIR makes the call and the machine is at the routine; `bs`: its nodes for the entry's variables; `c0`: the cut there, its
/// variables the nodes `ids`, its private objects `ps`; `k`: how far below the entry's rsp the return address is. `c2`: the cut that the walk goes on to. For `Exit`, which does not return, `y.c1` is only asked
/// to be a cut that a return would come to, and `c2` nothing.
pub fn leaf_x(Ghost(t): Ghost<Tab>, u: &Fun, cx: &Cx, a: &Arena, fs: &Vec<Fact>, m: &MS, st: &SSt, bs: &Vec<usize>, c: &LCall, r: Rou, k: u64, c0: &Stop, ids: &Vec<usize>, ps: &Vec<usize>, y: &Back, c2: &Stop) -> (o: Option<Ghost<Way>>)
    requires
        c0.f < t.funs.len(), t.funs[c0.f as int] == *u, cx_ok(*cx), a.wf(), facts_in(a.ns@, fs@), ms_in(a.ns@, u.g.stk, *m), st_in(a.ns@, *st), log_in(a.ns@, m.log@), entry_ids(a.ns@, bs@), ids_in(a.ns@, ids@),
        svs_in(a.ns@, c.args@), pl_in(a.ns@, c.d), c0.a.wf(), facts_in(c0.a.ns@, c0.facts@), crate::ef_cans::rds_in(c0.a.ns@, c0.cans@), crate::ef_cans::rds_in(y.c1.a.ns@, y.c1.cans@), ms_in(c0.a.ns@, u.g.stk, c0.m), st_in(c0.a.ns@, c0.st),
        y.c1.a.wf(), facts_in(y.c1.a.ns@, y.c1.facts@), ms_in(y.c1.a.ns@, u.g.stk, y.c1.m), st_in(y.c1.a.ns@, y.c1.st), pl_in(y.c1.a.ns@, y.d1),
    ensures o matches Some(x) ==> checked(*cx.m, t, r, a.ns@, fs@, *m, *st, *c, x@) && x@.c0 == *c0 && x@.c1 == y.c1 && x@.c2 == *c2 && x@.k == k,
{
    let need = need_x(r);
    let c1 = &y.c1;
    if k % 16 != 0 || c1.f != c0.f || !plain_x(&c0.a) || !rou_x(a, fs, Ghost(u.g.stk), m, &c.args, k, r) || !comes_back_x(Ghost(t), u, c0, c1, k, need, Ghost(u.g.stk)) { return None; }
    if match r {
        Rou::Exit => false,
        Rou::Dealloc | Rou::Free { .. } => u.keeps || crate::ef_olds::has_held_x(&c1.cans),
        Rou::Alloc | Rou::Zeroed { .. } => u.still || !crate::ef_olds::backed_x(&c1.cans),
        _ => u.still || u.keeps || crate::ef_olds::has_old_x(&c1.cans) || crate::ef_olds::has_held_x(&c1.cans),
    } { return None; }
    let mut a1 = arena_clone(a);
    if !joins_x(Ghost(t), u, c0, bs, &mut a1, fs, Ghost(u.g.stk), m, st, ids, ps) { return None; }
    let ghost z = Way { c0: *c0, c1: *c1, c2: *c2, k, need, ids: ids@, ps: ps@, y: arbitrary() };
    if let Rou::Exit = r { return Some(Ghost(z)); }
    let mut a2 = arena_clone(a);
    if !dest_x(c1, bs, &mut a2, fs, ids, ps, &c.d, &y.d1) { return None; }
    let cs = res_x(r, c1.m.g[0]);
    let n = if cs.len() == 0 { 0 } else { 8 };
    if !place_x(cx, &c.d, n) { return None; }
    let j = match c.k { Some(j) => j, None => return None };
    let q = match lands_x(Ghost(t), u, c1, c2, &y.d1, &cs, n, j, &y.bs, &y.ids, &y.ps) { Some(q) => q, None => return None };
    let ghost x = Way { y: q@, ..z };
    proof { assert forall|w: Side| w.m == *cx.m implies #[trigger] way(w, t, a.ns@, fs@, *c, x) by {} }
    Some(Ghost(x))
}

} // verus!
