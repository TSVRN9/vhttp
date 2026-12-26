//! **`Call` of a function without a body that changes memory** (docs/x86/calls.md §2.3): `typed_swap_nonoverlapping`, which is what `mem::swap`, `mem::replace` and `mem::take` come to.
//! Its MIR is two typed reads and two typed writes, so here it is `ef_take::take` and `ef_assign::set_st` twice each. The machine's own loads and stores stand against them at the next
//! cut, as those of an assignment do. `acts` is what any such function has to say of itself; `thm_acts` makes the call's step of it.
#[cfg(verus_keep_ghost)]
use crate::ef_assign::{lemma_amid, lemma_mir_back, lemma_pl_same, write_at, writes};
use crate::ef_assign::set_st;
#[cfg(verus_keep_ghost)]
use crate::ef_back::p_mem;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end_call::{call_ways, lemma_read_normal, lemma_undef};
use crate::ef_end_call::x_tidies;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use ctmir::sem_eff_xt::x_szal;
use crate::ef_leafs::scalars_x;
use crate::ef_far::part;
#[cfg(verus_keep_ghost)]
use crate::ef_far::parted;
use crate::ef_may::permit;
#[cfg(verus_keep_ghost)]
use crate::ef_may::{granted, has};
#[cfg(verus_keep_ghost)]
use crate::ef_leafs::{lemma_whole_args, scalars};
#[cfg(verus_keep_ghost)]
use crate::ef_prim::{end_as, ended, lemma_ended, lemma_set_env, lemma_term_env};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_take::{get_at, get_goes, means};
use crate::ef_take::take;
use crate::ef_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::kept;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{GenericArgs, MirCrate, Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, oper, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, tidy};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::target_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{at_ty, leaf, leaf_of, mem_res, ptr_arg, swap, ty_arg, LRes};
use ctmir::sem_eff_okx::x_rust_call;
use ctmir::sem_eff_xl::{x_leaf_of, x_ty_arg};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use ctmir::sem_eff_xv::x_call_ix;
use vstd::prelude::*;

verus! {

// ---- what the function does ----

/// Under the choices `ch2` the function comes to `o`: undefined, or the memory that `z` describes.
pub open spec fn acts_at(w: Side, l: Leaf, g: Option<GenericArgs>, n2: Seq<Node>, f2: Seq<Fact>, z: SSt, b: Bk, v: Vw, p: Pt, xs: Seq<EV>, rt: Ty, ch2: Ch, o: Result<Mem, Er>) -> bool {
    &&& ch_le(p.ch, ch2) && forall|e: EEnv| #[trigger] under(w, e, ch2) ==> leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, rt) == mem_res(o, p.c.io)
    &&& match o {
        Ok(m2) => kept(v, Vw { mem: m2, ..v }) && facts_ok(n2, b.q, f2) && mir_ok(n2, z, b, Vw { mem: m2, ..v }, p_mem(Pt { ch: ch2, ..p }, m2)),
        Err(r) => r is Ub,
    }
}

/// **From `st` the function on the arguments `svs` leads to `z`**, with the facts `f2`, or is undefined.
#[verifier::opaque]
pub open spec fn acts(w: Side, l: Leaf, g: Option<GenericArgs>, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, n2: Seq<Node>, f2: Seq<Fact>, z: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt, xs: Seq<EV>, rt: Ty| #[trigger] mir_ok(n1, st, b, v, p) && facts_ok(n1, b.q, f1) && knows(w, b) && #[trigger] leaf_args(w.m, v, n1, b.q, svs, xs, rt)
        ==> exists|ch2: Ch, o: Result<Mem, Er>| #[trigger] acts_at(w, l, g, n2, f2, z, b, v, p, xs, rt, ch2, o)
}

/// The arguments of the call.
pub open spec fn leaf_args(m: MirCrate, v: Vw, ns: Seq<Node>, q: Rho, svs: Seq<SV>, xs: Seq<EV>, rt: Ty) -> bool { svs_ok(v, ns, q, svs, xs) && normals(m, xs) }

// ---- swap ----

/// A write keeps the objects where they are, and what the machine's words mean.
proof fn lemma_set_kept(m: MirCrate, e: EEnv, v: Vw, pl: Pl, bs: Seq<AB>)
    requires !e.strict,
    ensures set(m, e, v.mem, pl, bs) matches Ok(m2) ==> kept(v, Vw { mem: m2, ..v }),
{
}

proof fn lemma_kept_two(v: Vw, a: Vw, c: Vw)
    requires kept(v, a), kept(a, c),
    ensures kept(v, c),
{
    assert forall|i: int| 0 <= i < v.ob.len() implies #[trigger] c.ob[i] == v.ob[i] by { assert(a.ob[i] == v.ob[i]); }
    assert forall|k: int| 0 <= k < v.mem.objs.len() implies (#[trigger] c.mem.objs[k]).addr == v.mem.objs[k].addr && c.mem.objs[k].kind == v.mem.objs[k].kind && (c.mem.objs[k].live ==> v.mem.objs[k].live) by {
        assert(a.mem.objs[k].addr == v.mem.objs[k].addr);
    }
}

/// One of the two writes, from a pair that `s0` describes.
proof fn lemma_write(m: MirCrate, e: EEnv, a0: Arena, a1: Arena, s0: SSt, d: SPl, cs: Seq<Ck>, s1: SSt, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires writes(m, a0.ns@, s0, d, cs, a1.ns@, s1), mir_ok(a0.ns@, s0, b, v, p), pl_ok(v, a0.ns@, b.q, d, pl), cks_ok(v, a0.ns@, b.q, cs, bs), !e.strict,
    ensures match set(m, e, v.mem, pl, bs) { Ok(m2) => mir_ok(a1.ns@, s1, b, Vw { mem: m2, ..v }, p_mem(p, m2)) && kept(v, Vw { mem: m2, ..v }), Err(r) => r is Ub },
{
    reveal(writes);
    let _ = set(m, e, v.mem, pl, bs);
    assert(write_at(m, e, a1.ns@, s1, b, v, p, pl, bs));
    lemma_set_kept(m, e, v, pl, bs);
}

/// The function under two environments that read the same.
proof fn lemma_swap_is(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, t: Ty, p: PV, q: PV, x: EV, y: EV)
    requires !e.strict, !u.strict, get(m, e, mem, at_ty(p, t)) == Ok::<EV, Er>(x), get(m, e, mem, at_ty(q, t)) == Ok::<EV, Er>(y),
    ensures
        swap(m, e, mem, t, p, q) == if x.bs.len() > 0 && !ctmir::sem_heap::apart(p.addr, x.bs.len(), q.addr, x.bs.len()) { Err::<Mem, Er>(Er::Ub(Uk::Alias)) } else {
            match set(m, u, mem, at_ty(p, t), y.bs) { Ok(m1) => set(m, u, m1, at_ty(q, t), x.bs), Err(r) => Err(r) }
        },
{
    lemma_set_env(m, e, u, mem, at_ty(p, t), y.bs);
    if let Ok(m1) = set(m, u, mem, at_ty(p, t), y.bs) { lemma_set_env(m, e, u, m1, at_ty(q, t), x.bs); }
}

/// The terms of the swap: the reads `cp` and `cq` of the places `dp` and `dq`, and the writes, and what the writes say of the places: `n` bytes that MIR may write.
pub ghost struct Two { pub dp: SPl, pub dq: SPl, pub cp: Seq<Ck>, pub cq: Seq<Ck>, pub a1: Arena, pub a2: Arena, pub a3: Arena, pub a4: Arena, pub a5: Arena, pub z: SSt, pub s1: SSt, pub n: nat, pub g: Seq<Fact>, pub a6: Arena, pub h: Seq<Fact> }

pub open spec fn swaps(w: Side, f1: Seq<Fact>, st: SSt, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>) -> bool {
    &&& ext(y.a1, y.a2) && ext(y.a2, y.a3) && ext(y.a3, y.a4) && ext(y.a4, y.a5) && st_like(st, y.z)
    &&& facts_in(y.a1.ns@, f1) && st_in(y.a1.ns@, st) && pl_in(y.a1.ns@, y.dp) && pl_in(y.a1.ns@, y.dq) && cks_in(y.a2.ns@, y.cp) && cks_in(y.a3.ns@, y.cq)
    &&& get_goes(w, y.a1.ns@, f1, st, y.dp, y.a2.ns@, y.cp) && get_goes(w, y.a2.ns@, f1, st, y.dq, y.a3.ns@, y.cq)
    &&& writes(w.m, y.a3.ns@, y.z, y.dp, y.cq, y.a4.ns@, y.s1) && writes(w.m, y.a4.ns@, y.s1, y.dq, y.cp, y.a5.ns@, s2)
    &&& ext(y.a5, y.a6) && st_in(y.a4.ns@, y.s1) && st_in(y.a5.ns@, s2) && (szal(w.m, t) matches Some((n, _)) && n == y.n)
    &&& granted(y.a6.ns@, st, y.dp, y.n, true, f1, y.g) && granted(y.a6.ns@, y.s1, y.dq, y.n, true, y.g, y.h) && parted(y.a6.ns@, st, y.dp, y.dq, y.n, y.h, f2)
}

/// What the swap of the values at `p` and `q` comes to, under `ch2`.
pub open spec fn swap_at(w: Side, n2: Seq<Node>, f2: Seq<Fact>, z: SSt, t: Ty, b: Bk, v: Vw, p: Pt, x: PV, y: PV, ch2: Ch, o: Result<Mem, Er>) -> bool {
    &&& ch_le(p.ch, ch2) && forall|e: EEnv| #[trigger] under(w, e, ch2) ==> swap(w.m, e, p.c.mem, t, x, y) == o
    &&& match o {
        Ok(m2) => kept(v, Vw { mem: m2, ..v }) && facts_ok(n2, b.q, f2) && mir_ok(n2, z, b, Vw { mem: m2, ..v }, p_mem(Pt { ch: ch2, ..p }, m2)),
        Err(r) => r is Ub,
    }
}

/// The second write, after the first.
proof fn lemma_put_two(w: Side, f1: Seq<Fact>, st: SSt, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>, b: Bk, v: Vw, p1: Pt, pp: PV, qq: PV, u: EEnv, bp: Seq<AB>, bq: Seq<AB>, m1: Mem)
    requires
        !u.strict, swaps(w, f1, st, y, s2, t, f2), mir_ok(y.a3.ns@, st, b, v, p1), facts_ok(y.a3.ns@, b.q, f1), p1.c.mem == v.mem,
        pl_ok(v, y.a1.ns@, b.q, y.dp, at_ty(pp, t)), pl_ok(v, y.a1.ns@, b.q, y.dq, at_ty(qq, t)), cks_ok(v, y.a2.ns@, b.q, y.cp, bp),
        get(w.m, u, v.mem, at_ty(qq, t)) is Ok, bp.len() > 0 ==> ctmir::sem_heap::apart(pp.addr, bp.len(), qq.addr, bp.len()),
        set(w.m, u, v.mem, at_ty(pp, t), bq) == Ok::<Mem, Er>(m1),
        mir_ok(y.a4.ns@, y.s1, b, Vw { mem: m1, ..v }, p_mem(p1, m1)), kept(v, Vw { mem: m1, ..v }),
    ensures match set(w.m, u, m1, at_ty(qq, t), bp) {
        Ok(m2) => kept(v, Vw { mem: m2, ..v }) && mir_ok(y.a6.ns@, s2, b, Vw { mem: m2, ..v }, p_mem(p1, m2)) && facts_ok(y.a6.ns@, b.q, f2),
        Err(r) => r is Ub,
    },
{
    hide(get);
    hide(set);
    lemma_ext_trans(y.a1, y.a2, y.a3);
    lemma_ext_trans(y.a1, y.a3, y.a4);
    lemma_ext_trans(y.a2, y.a3, y.a4);
    let v1 = Vw { mem: m1, ..v };
    lemma_pl_same(y.a1, y.a4, v, b.q, y.dq, at_ty(qq, t));
    lemma_pl_kept(v, v1, y.a4.ns@, b.q, y.dq, at_ty(qq, t));
    lemma_cks_ext(y.a2, y.a4, v, b.q, y.cp, bp);
    lemma_cks_kept(v, v1, y.a4.ns@, b.q, y.cp, bp);
    lemma_write(w.m, u, y.a4, y.a5, y.s1, y.dq, y.cp, s2, b, v1, p_mem(p1, m1), at_ty(qq, t), bp);
    if let Ok(m2) = set(w.m, u, m1, at_ty(qq, t), bp) {
        lemma_kept_two(v, v1, Vw { mem: m2, ..v });
        lemma_told(w, f1, st, y, s2, t, f2, b, v, p1, pp, qq, u, bp, bq, m1, m2);
    }
}

/// The two writes, after the two reads.
proof fn lemma_puts(w: Side, f1: Seq<Fact>, st: SSt, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>, b: Bk, v: Vw, p: Pt, pp: PV, qq: PV, cb: Ch, x1: EV, x2: EV)
    requires
        swaps(w, f1, st, y, s2, t, f2), ch_le(p.ch, cb), mir_ok(y.a3.ns@, st, b, v, Pt { ch: cb, ..p }), facts_ok(y.a3.ns@, b.q, f1), p.c.mem == v.mem,
        pl_ok(v, y.a1.ns@, b.q, y.dp, at_ty(pp, t)), pl_ok(v, y.a1.ns@, b.q, y.dq, at_ty(qq, t)),
        cks_ok(v, y.a2.ns@, b.q, y.cp, x1.bs), cks_ok(v, y.a3.ns@, b.q, y.cq, x2.bs),
        forall|e: EEnv| #[trigger] under(w, e, cb) ==> get(w.m, e, v.mem, at_ty(pp, t)) == Ok::<EV, Er>(x1) && get(w.m, e, v.mem, at_ty(qq, t)) == Ok::<EV, Er>(x2),
    ensures exists|ch2: Ch, o: Result<Mem, Er>| #[trigger] swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, ch2, o),
{
    hide(get);
    hide(set);
    let u = spot(w.fx, cb, nums_of(cb));
    crate::ef_take::lemma_under_env(w, cb);
    let p1 = Pt { ch: cb, ..p };
    let r1 = set(w.m, u, v.mem, at_ty(pp, t), x2.bs);
    let o = if x1.bs.len() > 0 && !ctmir::sem_heap::apart(pp.addr, x1.bs.len(), qq.addr, x1.bs.len()) { Err::<Mem, Er>(Er::Ub(Uk::Alias)) } else {
        match r1 { Ok(m1) => set(w.m, u, m1, at_ty(qq, t), x1.bs), Err(r) => Err(r) }
    };
    assert forall|e: EEnv| #[trigger] under(w, e, cb) implies swap(w.m, e, p.c.mem, t, pp, qq) == o by { lemma_swap_is(w.m, e, u, v.mem, t, pp, qq, x1, x2); }
    lemma_ext_trans(y.a1, y.a2, y.a3);
    lemma_ext_trans(y.a1, y.a3, y.a4);
    lemma_ext_trans(y.a3, y.a4, y.a5);
    lemma_ext_trans(y.a2, y.a3, y.a4);
    lemma_mir_like(y.a3.ns@, st, y.z, b, v, p1);
    lemma_pl_same(y.a1, y.a3, v, b.q, y.dp, at_ty(pp, t));
    lemma_write(w.m, u, y.a3, y.a4, y.z, y.dp, y.cq, y.s1, b, v, p1, at_ty(pp, t), x2.bs);
    assert(under(w, u, cb));
    assert(get(w.m, u, v.mem, at_ty(qq, t)) is Ok);
    if !(o == Err::<Mem, Er>(Er::Ub(Uk::Alias))) { if let Ok(m1) = r1 { lemma_put_two(w, f1, st, y, s2, t, f2, b, v, p1, pp, qq, u, x1.bs, x2.bs, m1); } }
    assert(swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, cb, o));
}

/// What the writes say holds after both.
proof fn lemma_told(w: Side, f1: Seq<Fact>, st: SSt, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>, b: Bk, v: Vw, p1: Pt, pp: PV, qq: PV, u: EEnv, bp: Seq<AB>, bq: Seq<AB>, m1: Mem, m2: Mem)
    requires
        swaps(w, f1, st, y, s2, t, f2), mir_ok(y.a3.ns@, st, b, v, p1), facts_ok(y.a3.ns@, b.q, f1),
        pl_ok(v, y.a1.ns@, b.q, y.dp, at_ty(pp, t)), pl_ok(v, y.a1.ns@, b.q, y.dq, at_ty(qq, t)), kept(v, Vw { mem: m1, ..v }),
        set(w.m, u, v.mem, at_ty(pp, t), bq) == Ok::<Mem, Er>(m1), set(w.m, u, m1, at_ty(qq, t), bp) == Ok::<Mem, Er>(m2),
        mir_ok(y.a4.ns@, y.s1, b, Vw { mem: m1, ..v }, p_mem(p1, m1)), mir_ok(y.a5.ns@, s2, b, Vw { mem: m2, ..v }, p_mem(p1, m2)),
        get(w.m, u, v.mem, at_ty(qq, t)) is Ok, bp.len() > 0 ==> ctmir::sem_heap::apart(pp.addr, bp.len(), qq.addr, bp.len()),
    ensures mir_ok(y.a6.ns@, s2, b, Vw { mem: m2, ..v }, p_mem(p1, m2)), facts_ok(y.a6.ns@, b.q, f2),
{
    let (v1, a6) = (Vw { mem: m1, ..v }, y.a6);
    lemma_mir_back(y.a5, a6, s2, b, Vw { mem: m2, ..v }, p_mem(p1, m2));
    lemma_ext_trans(y.a4, y.a5, a6);
    lemma_mir_back(y.a4, a6, y.s1, b, v1, p_mem(p1, m1));
    lemma_ext_trans(y.a3, y.a4, a6);
    lemma_ext_trans(y.a1, y.a2, y.a3);
    lemma_facts_ext(y.a1, y.a3, f1);
    lemma_facts_ext(y.a3, a6, f1);
    crate::ef_block::lemma_st_in(y.a1, y.a3, st);
    lemma_mir_back(y.a3, a6, st, b, v, p1);
    lemma_ext_trans(y.a1, y.a3, a6);
    lemma_pl_same(y.a1, a6, v, b.q, y.dp, at_ty(pp, t));
    lemma_pl_same(y.a1, a6, v, b.q, y.dq, at_ty(qq, t));
    lemma_pl_kept(v, v1, a6.ns@, b.q, y.dq, at_ty(qq, t));
    crate::ef_may::lemma_has_set(w.m, u, v.mem, at_ty(pp, t), bq);
    crate::ef_may::lemma_has_set(w.m, u, m1, at_ty(qq, t), bp);
    crate::ef_may::lemma_has_get(w.m, u, v.mem, at_ty(qq, t));
    reveal(granted);
    assert(facts_ok(a6.ns@, b.q, y.g));
    assert(facts_ok(a6.ns@, b.q, y.h));
    reveal(parted);
}

/// **The swap from one pair.**
proof fn lemma_swap_at(w: Side, f1: Seq<Fact>, st: SSt, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>, b: Bk, v: Vw, p: Pt, pp: PV, qq: PV)
    requires
        swaps(w, f1, st, y, s2, t, f2), mir_ok(y.a1.ns@, st, b, v, p), facts_ok(y.a1.ns@, b.q, f1), knows(w, b), pl_ok(v, y.a1.ns@, b.q, y.dp, at_ty(pp, t)), pl_ok(v, y.a1.ns@, b.q, y.dq, at_ty(qq, t)),
    ensures exists|ch2: Ch, o: Result<Mem, Er>| #[trigger] swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, ch2, o),
{
    lemma_amid(y.a1.ns@, st, b, v, p, v.mem);
    reveal(get_goes);
    let (ca, oa) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, y.a2.ns@, f1, st, y.cp, b, v, p, at_ty(pp, t), ch1, o);
    match oa {
        Err(r) => { assert(swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, ca, Err(r))); },
        Ok(x1) => {
            let p1 = Pt { ch: ca, ..p };
            lemma_pl_same(y.a1, y.a2, v, b.q, y.dq, at_ty(qq, t));
            let (cb, ob) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, y.a3.ns@, f1, st, y.cq, b, v, p1, at_ty(qq, t), ch1, o);
            lemma_ch_trans(p.ch, ca, cb);
            assert forall|e: EEnv| #[trigger] under(w, e, cb) implies get(w.m, e, v.mem, at_ty(pp, t)) == Ok::<EV, Er>(x1) && get(w.m, e, v.mem, at_ty(qq, t)) == ob by { lemma_under(w, e, ca, cb); }
            match ob {
                Err(r) => { assert(swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, cb, Err(r))); },
                Ok(x2) => {
                    assert(Pt { ch: cb, ..p1 } == Pt { ch: cb, ..p });
                    lemma_puts(w, f1, st, y, s2, t, f2, b, v, p, pp, qq, cb, x1, x2);
                },
            }
        },
    }
}

/// The permission in a larger arena.
proof fn lemma_granted_ext(a: Arena, c: Arena, st: SSt, d: SPl, n: nat, f1: Seq<Fact>, f2: Seq<Fact>)
    requires ext(a, c), st_in(a.ns@, st), pl_in(a.ns@, d), facts_in(a.ns@, f1), facts_in(a.ns@, f2), granted(a.ns@, st, d, n, true, f1, f2),
    ensures granted(c.ns@, st, d, n, true, f1, f2),
{
    reveal(granted);
    lemma_facts_ext(a, c, f1);
    lemma_facts_ext(a, c, f2);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(c.ns@, st, b, v, p) && facts_ok(c.ns@, b.q, f1) && #[trigger] pl_ok(v, c.ns@, b.q, d, pl) && has(v.mem, pl.p, n, true) implies facts_ok(c.ns@, b.q, f2) by {
        lemma_mir_back(a, c, st, b, v, p);
        lemma_pl_same(a, c, v, b.q, d, pl);
    }
}

/// An argument that is a pointer, as a place.
pub open spec fn aims(m: MirCrate, n1: Seq<Node>, x: SV, t: Ty, d: SPl) -> bool {
    forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, n1, q, x, u) && one_prov(u.bs) ==> match ptr_arg(u) { Ok(p) => pl_ok(v, n1, q, d, at_ty(p, t)), Err(r) => r is Ub }
}

pub fn aim(a: &Arena, Ghost(m): Ghost<MirCrate>, x: &SV, t: Ty) -> (r: Option<SPl>)
    requires a.wf(), cks_in(a.ns@, x.cs@),
    ensures r matches Some(d) ==> pl_in(a.ns@, d) && d.ty == t && aims(m, a.ns@, *x, t, d) && forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, a.ns@, q, *x, u) ==> u.bs.len() == 8,
{
    let p = pointer(a, &x.cs)?;
    if x.cs.len() != 1 || x.cs[0].n != 8 { return None; }
    let d = SPl { p, meta: None, ty: t, var: None };
    proof {
        assert forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, a.ns@, q, *x, u) implies u.bs.len() == 8 by {
            assert(cks_ok(v, a.ns@, q, x.cs@.drop_first(), u.bs.skip(8)));
            assert(x.cs@.drop_first().len() == 0);
        }
        assert forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, a.ns@, q, *x, u) && one_prov(u.bs) implies match ptr_arg(u) { Ok(p) => pl_ok(v, a.ns@, q, d, at_ty(p, t)), Err(r) => r is Ub } by {
            assert(u.bs.len() == 8);
            if let Some(z) = dec_pv(u.bs) { assert(pk_ok(v, a.ns@, q, p, z)); }
        }
    }
    Some(d)
}

/// What the leaf is on two such arguments.
proof fn lemma_leaf_swap(m: MirCrate, e: EEnv, mem: Mem, io: Io, g: Option<GenericArgs>, xs: Seq<EV>, rt: Ty, t: Ty)
    requires xs.len() == 2, ty_arg(g) == Some(t),
    ensures leaf(m, e, mem, io, Leaf::Swap, g, xs, rt) == match (ptr_arg(xs[0]), ptr_arg(xs[1])) {
        (Ok(p), Ok(q)) => mem_res(swap(m, e, mem, t, p, q), io), (Err(r), _) => LRes::Err(r), (_, Err(r)) => LRes::Err(r),
    },
{
}

proof fn lemma_swap_acts(w: Side, g: Option<GenericArgs>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, y: Two, s2: SSt, t: Ty, f2: Seq<Fact>)
    requires swaps(w, f1, st, y, s2, t, f2), svs.len() == 2, scalars(w.m, svs), ty_arg(g) == Some(t), aims(w.m, y.a1.ns@, svs[0], t, y.dp), aims(w.m, y.a1.ns@, svs[1], t, y.dq),
        forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, y.a1.ns@, q, svs[0], u) ==> u.bs.len() == 8, forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, y.a1.ns@, q, svs[1], u) ==> u.bs.len() == 8,
    ensures acts(w, Leaf::Swap, g, y.a1.ns@, f1, st, svs, y.a6.ns@, f2, s2),
{
    reveal(acts);
    let n1 = y.a1.ns@;
    let l = Leaf::Swap;
    assert forall|b: Bk, v: Vw, p: Pt, xs: Seq<EV>, rt: Ty| #[trigger] mir_ok(n1, st, b, v, p) && facts_ok(n1, b.q, f1) && knows(w, b) && #[trigger] leaf_args(w.m, v, n1, b.q, svs, xs, rt)
        implies exists|ch2: Ch, o: Result<Mem, Er>| #[trigger] acts_at(w, l, g, y.a6.ns@, f2, s2, b, v, p, xs, rt, ch2, o) by {
        lemma_whole_args(w.m, v, n1, b.q, svs, xs);
        assert(sv_ok(v, n1, b.q, svs[0], xs[0]) && sv_ok(v, n1, b.q, svs[1], xs[1]));
        assert(one_prov(xs[0].bs) && one_prov(xs[1].bs));
        assert forall|e: EEnv| true implies #[trigger] leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, rt) == match (ptr_arg(xs[0]), ptr_arg(xs[1])) {
            (Ok(p1), Ok(q1)) => mem_res(swap(w.m, e, p.c.mem, t, p1, q1), p.c.io), (Err(r), _) => LRes::Err(r), (_, Err(r)) => LRes::Err(r),
        } by { lemma_leaf_swap(w.m, e, p.c.mem, p.c.io, g, xs, rt, t); }
        lemma_ch_refl(p.ch);
        match (ptr_arg(xs[0]), ptr_arg(xs[1])) {
            (Ok(pp), Ok(qq)) => {
                assert(pl_ok(v, n1, b.q, y.dp, at_ty(pp, t)) && pl_ok(v, n1, b.q, y.dq, at_ty(qq, t)));
                lemma_swap_at(w, f1, st, y, s2, t, f2, b, v, p, pp, qq);
                let (ch2, o) = choose|ch2: Ch, o: Result<Mem, Er>| #[trigger] swap_at(w, y.a6.ns@, f2, s2, t, b, v, p, pp, qq, ch2, o);
                assert(acts_at(w, l, g, y.a6.ns@, f2, s2, b, v, p, xs, rt, ch2, o));
            },
            (Err(r), _) => { assert(acts_at(w, l, g, y.a6.ns@, f2, s2, b, v, p, xs, rt, p.ch, Err(r))); },
            (_, Err(r)) => { assert(acts_at(w, l, g, y.a6.ns@, f2, s2, b, v, p, xs, rt, p.ch, Err(r))); },
        }
    }
}

/// **`typed_swap_nonoverlapping::<t>`**, where reads at `t` have a meaning. Refused: what the reads and writes refuse.
fn swap_x(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, svs: &Vec<SV>, t: Ty, Ghost(g): Ghost<Option<GenericArgs>>) -> (r: Option<(SSt, Vec<Fact>)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, svs@), means(*c.m, t), ty_arg(g) == Some(t),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> st_in(final(a).ns@, z.0) && facts_in(final(a).ns@, z.1@) && forall|w: Side| w.m == *c.m ==> #[trigger] acts(w, Leaf::Swap, g, old(a).ns@, fs@, *st, svs@, final(a).ns@, z.1@, z.0),
{
    let ghost a1 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    if svs.len() != 2 || !scalars_x(c, svs) { return None; }
    proof { assert(cks_in(a.ns@, svs@[0].cs@) && cks_in(a.ns@, svs@[1].cs@)); }
    let dp = aim(a, Ghost(*c.m), &svs[0], t)?;
    let dq = aim(a, Ghost(*c.m), &svs[1], t)?;
    let cp = take(a, c, fs, st, &dp, c.fuel);
    let ghost a2 = *a;
    let cp = cp?;
    proof { lemma_facts_ext(a1, a2, fs@); crate::ef_block::lemma_st_in(a1, a2, *st); lemma_pl_same(a1, a2, arbitrary(), arbitrary(), dq, arbitrary()); }
    let cq = take(a, c, fs, st, &dq, c.fuel);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a1, a2, a3); }
    let cq = cq?;
    let z = st_copy(st);
    let ghost z0 = z;
    proof { crate::ef_block::lemma_st_in(a1, a3, *st); lemma_like_in(a3.ns@, *st, z); lemma_pl_same(a1, a3, arbitrary(), arbitrary(), dp, arbitrary()); }
    let s1 = set_st(a, c, z, &dp, &cq);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a1, a3, a4); }
    let s1 = s1?;
    let ghost g1 = s1;
    proof { lemma_ext_trans(a2, a3, a4); lemma_all_ext(a2, a4, cp@); lemma_pl_same(a1, a4, arbitrary(), arbitrary(), dq, arbitrary()); }
    let s2 = set_st(a, c, s1, &dq, &cp);
    proof { lemma_ext_trans(a1, a4, *a); }
    let s2 = s2?;
    let ghost a5 = *a;
    let (n, _) = x_szal(c, t)?;
    proof {
        lemma_facts_ext(a1, a5, fs@);
        crate::ef_block::lemma_st_in(a1, a5, *st);
        lemma_pl_same(a1, a5, arbitrary(), arbitrary(), dp, arbitrary());
        lemma_pl_same(a1, a5, arbitrary(), arbitrary(), dq, arbitrary());
    }
    let f1 = permit(a, crate::ef_path::facts_copy(fs), Ghost(*st), &dp, n, true);
    let ghost (ab, h1) = (*a, f1@);
    proof {
        lemma_ext_trans(a4, a5, ab);
        crate::ef_block::lemma_st_in(a4, ab, g1);
        lemma_pl_same(a5, ab, arbitrary(), arbitrary(), dq, arbitrary());
    }
    let f2 = permit(a, f1, Ghost(g1), &dq, n, true);
    let ghost (ac, h2) = (*a, f2@);
    proof {
        lemma_ext_trans(a5, ab, ac);
        lemma_ext_trans(a1, a5, ac);
        crate::ef_block::lemma_st_in(a1, ac, *st);
        lemma_pl_same(a1, ac, arbitrary(), arbitrary(), dp, arbitrary());
        lemma_pl_same(a1, ac, arbitrary(), arbitrary(), dq, arbitrary());
    }
    // the two places are apart, or there is no run
    let f2 = part(a, f2, Ghost(*st), &dp, &dq, n);
    proof {
        lemma_ext_trans(ab, ac, *a);
        lemma_ext_trans(a5, ab, *a);
        lemma_ext_trans(a1, a5, *a);
        crate::ef_block::lemma_st_in(a5, *a, s2);
        let y = Two { dp, dq, cp: cp@, cq: cq@, a1, a2, a3, a4, a5, z: z0, s1: g1, n: n as nat, g: h1, a6: *a, h: h2 };
        lemma_granted_ext(ab, *a, *st, dp, n as nat, fs@, h1);
        lemma_granted_ext(ac, *a, g1, dq, n as nat, h1, h2);
        assert forall|w: Side| w.m == *c.m implies #[trigger] acts(w, Leaf::Swap, g, a1.ns@, fs@, *st, svs@, a.ns@, f2@, s2) by {
            assert(swaps(w, fs@, *st, y, s2, t, f2@));
            lemma_swap_acts(w, g, fs@, *st, svs@, y, s2, t, f2@);
        }
    }
    Some((s2, f2))
}

// ---- the call ----

/// `y` is the state after such a call of `insts[j]`: after what the function does, a result of no bytes goes to `pl`, and MIR to the block `to`.
#[verifier::opaque]
pub open spec fn acted(w: Side, j: usize, l: Leaf, g: Option<GenericArgs>, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: usize, a2: Arena, z: SSt, a3: Arena, st1: SSt, y: Mw) -> bool {
    &&& j < w.m.insts@.len() && leaf_of(w.m.insts@[j as int]) == Some(l) && !ctmir::sem_eff_run::rust_call(w.m.insts@[j as int])
    &&& ext(a1, a2) && ext(a2, a3) && acts(w, l, g, a1.ns@, f1, st, svs, a2.ns@, y.facts@, z) && facts_in(a2.ns@, y.facts@)
    &&& writes(w.m, a2.ns@, z, pl, seq![], a3.ns@, st1) && jumped(st1, to, y.st)
}

/// The write of the result and the jump.
proof fn lemma_acted_to(w: Side, to: usize, a1: Arena, f1: Seq<Fact>, pl: SPl, a2: Arena, z: SSt, a3: Arena, st1: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch2: Ch, x: Pl, m2: Mem)
    requires
        facts_in(a2.ns@, y.facts@), pl_in(a1.ns@, pl), facts_ok(a2.ns@, b.q, y.facts@), mir_ok(a2.ns@, z, b, Vw { mem: m2, ..v }, p_mem(Pt { ch: ch2, ..p }, m2)), pl_ok(v, a1.ns@, b.q, pl, x), kept(v, Vw { mem: m2, ..v }),
        ext(a1, a2), ext(a2, a3), writes(w.m, a2.ns@, z, pl, seq![], a3.ns@, st1), jumped(st1, to, y.st),
    ensures ended(w, a3.ns@, y, b, p, ch2, end_as(w, to, p, x, LRes::Val(m2, p.c.io, seq![]), spot(w.fx, ch2, nums_of(ch2)))),
{
    let e1 = spot(w.fx, ch2, nums_of(ch2));
    let (v1, p1) = (Vw { mem: m2, ..v }, p_mem(Pt { ch: ch2, ..p }, m2));
    lemma_pl_same(a1, a2, v, b.q, pl, x);
    lemma_pl_kept(v, v1, a2.ns@, b.q, pl, x);
    assert(cks_ok(v1, a2.ns@, b.q, Seq::<Ck>::empty(), Seq::<AB>::empty()));
    lemma_write(w.m, e1, a2, a3, z, pl, seq![], st1, b, v1, p1, x, seq![]);
    let o = set(w.m, e1, m2, x, seq![]);
    if let Ok(m3) = o {
        let v2 = Vw { mem: m3, ..v1 };
        let p2 = p_mem(p1, m3);
        crate::ef_leafcall::lemma_jump(a3.ns@, st1, to, y.st, b, v2, p2);
        lemma_ext_trans(a1, a2, a3);
        lemma_facts_ext(a2, a3, y.facts@);
        let c1 = crate::ef_leafcall::jump(p2, to as nat).c;
        assert(end_as(w, to, p, x, LRes::Val(m2, p.c.io, seq![]), e1) == St::Go(c1));
        assert(Pt { ch: ch2, c: c1, ..p } == crate::ef_leafcall::jump(p2, to as nat));
        assert(took(w, a3.ns@, y, b, p, ch2, c1, v2));
        lemma_ended(w, a3.ns@, y, b, p, ch2, c1, v2);
    }
}

/// The terminator under every environment of `ch2`.
proof fn lemma_term_acts(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, p: Pt, ch1: Ch, ch2: Ch, xs: Seq<EV>, x: Pl, u: LRes,
)
    requires
        is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == Ok::<(Seq<EV>, Pl), Er>((xs, x)), ch_le(ch1, ch2),
        j < w.m.insts@.len(), leaf_of(w.m.insts@[j as int]) == Some(l), !ctmir::sem_eff_run::rust_call(w.m.insts@[j as int]),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, x.ty) == u,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch2) ==> ctmir::sem_eff_run::term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == end_as(w, to, p, x, u, spot(w.fx, ch2, nums_of(ch2))),
{
    let e1 = spot(w.fx, ch2, nums_of(ch2));
    crate::ef_take::lemma_under_env(w, ch2);
    assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies ctmir::sem_eff_run::term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == end_as(w, to, p, x, u, e1) by {
        lemma_under(w, e, ch1, ch2);
        lemma_term_env(w, bd, k, f, ds, d, to, t, j, l, g, p, xs, x, u, e, e1);
    }
}

/// **One step of the call** from a configuration.
proof fn lemma_acts_step(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    z: SSt, a3: Arena, st1: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>,
)
    requires
        facts_in(a1.ns@, f1), pl_in(a1.ns@, pl), is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g), forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), knows(w, b),
        site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o), acted(w, j, l, g, a1, f1, st, svs, pl, to, a2, z, a3, st1, y),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a3.ns@, seq![y], false, b, p, c, r),
{
    match o {
        Err(r) => {
            crate::ef_site::lemma_call_err(w, bd, k, f, ds, d, Some(to), t, j as nat, g, p, ch1, r);
            lemma_undef(w, bd, k, a3.ns@, y, b, p, ch1, r);
        },
        Ok((xs, x)) => {
            reveal(acted);
            reveal(acts);
            let p1 = Pt { ch: ch1, ..p };
            lemma_read_normal(w, bd, ds, d, p, ch1, xs, x);
            assert(leaf_args(w.m, v, a1.ns@, b.q, svs, xs, x.ty));
            let (ch2, r2) = choose|ch2: Ch, o: Result<Mem, Er>| #[trigger] acts_at(w, l, g, a2.ns@, y.facts@, z, b, v, p1, xs, x.ty, ch2, o);
            lemma_ch_trans(p.ch, ch1, ch2);
            let u = mem_res(r2, p.c.io);
            lemma_term_acts(w, bd, k, f, ds, d, to, t, j, l, g, p, ch1, ch2, xs, x, u);
            if let Ok(m2) = r2 { lemma_acted_to(w, to, a1, f1, pl, a2, z, a3, st1, y, b, v, p, ch2, x, m2); }
            let r = end_as(w, to, p, x, u, spot(w.fx, ch2, nums_of(ch2)));
            assert(ended(w, a3.ns@, y, b, p, ch2, r));
            if let St::Go(c1) = r {
                let v1 = choose|v1: Vw| #[trigger] took(w, a3.ns@, y, b, p, ch2, c1, v1);
                assert(took_at(w, a3.ns@, seq![y], 0, b, p, ch2, c1, v1));
            }
            assert(leaves(w, bd, k, a3.ns@, seq![y], false, b, p, ch2, r));
        },
    }
}

/// **`Call`** of such a function.
pub proof fn thm_acts(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    z: SSt, a3: Arena, st1: SSt, y: Mw,
)
    requires
        facts_in(a1.ns@, f1), pl_in(a1.ns@, pl), is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g), forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]),
        site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl), acted(w, j, l, g, a1, f1, st, svs, pl, to, a2, z, a3, st1, y),
    ensures term_goes(w, bd, k, n0, f0, st, a3.ns@, seq![y], false),
{
    reveal(site_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a3.ns@, seq![y], false, b, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o);
        lemma_acts_step(w, bd, k, f, ds, d, to, t, j, l, g, st, a1, f1, svs, pl, a2, z, a3, st1, y, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

/// The type whose values a call of `f` swaps, if that is what it calls.
pub fn swaps_at(c: &Dump, f: &Operand) -> (r: Option<Ty>)
    requires cx_ok(*c),
{
    let ft = named(c, f)?;
    let j = callee(c, ft)?;
    match x_leaf_of(&c.m.insts[j]) { Some(Leaf::Swap) => {}, _ => return None }
    let i = x_call_ix(c, ft)?;
    x_ty_arg(Some(&c.m.calls[i].args))
}

/// **The way of a call of `typed_swap_nonoverlapping`** on the arguments `svs`, `t` being the type that `swaps_at` found.
pub fn swap_call(a: &mut Arena, c: &Dump, f: &Operand, ds: &Vec<Operand>, fs: &Vec<Fact>, st: &SSt, svs: &Vec<SV>, pl: &SPl, to: usize, t: Ty) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), cx_ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, svs@), pl_in(old(a).ns@, *pl), means(*c.m, t),
    ensures final(a).wf(), ext(*old(a), *final(a)), o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && call_ways(*c.m, *f, ds@, Some(to), old(a).ns@, fs@, *st, svs@, *pl, final(a).ns@, ws@, false),
{
    let ghost a1 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let ft = named(c, f)?;
    let j = callee(c, ft)?;
    match x_leaf_of(&c.m.insts[j]) { Some(Leaf::Swap) => {}, _ => return None }
    if x_rust_call(&c.m.insts[j]) || !x_tidies(c, ds) { return None; }
    let i = x_call_ix(c, ft)?;
    match x_ty_arg(Some(&c.m.calls[i].args)) { Some(u) => if u != t { return None; }, None => return None }
    let ghost g = call_args(*c.m, ft);
    assert(names(*c.m, *f, ft));
    assert(goes_to(*c.m, ft, j as nat, g));
    let z = swap_x(a, c, fs, st, svs, t, Ghost(g));
    let ghost a2 = *a;
    let (z, f2) = z?;
    let ghost z0 = z;
    proof { lemma_pl_same(a1, a2, arbitrary(), arbitrary(), *pl, arbitrary()); assert(cks_in(a2.ns@, Seq::<Ck>::empty())) by { reveal(cks_in); } }
    let no: Vec<Ck> = Vec::new();
    let r = set_st(a, c, z, pl, &no);
    proof { lemma_ext_trans(a1, a2, *a); lemma_facts_ext(a2, *a, f2@); }
    let s1 = r?;
    let ghost st1 = s1;
    let r = jump(s1, to)?;
    let y = Mw { facts: f2, st: r };
    let ghost y0 = y;
    let mut ws: Vec<Mw> = Vec::new();
    ws.push(y);
    proof {
        assert(ws@ =~= seq![y0]);
        assert(no@ =~= seq![]);
        assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
            w.m == *c.m && #[trigger] is_call(k, *f, ds@, d, Some(to)) && #[trigger] site_goes(w, bd, ds@, d, n0, f0, *st, a1.ns@, fs@, svs@, *pl) implies term_goes(w, bd, k, n0, f0, *st, a.ns@, ws@, false) by {
            assert(acts(w, Leaf::Swap, g, a1.ns@, fs@, *st, svs@, a2.ns@, y0.facts@, z0));
            assert(acted(w, j, Leaf::Swap, g, a1, fs@, *st, svs@, *pl, to, a2, z0, *a, st1, y0)) by { reveal(acted); }
            thm_acts(w, bd, k, *f, ds@, d, to, ft, j, Leaf::Swap, g, n0, f0, *st, a1, fs@, svs@, *pl, a2, z0, *a, st1, y0);
        }
    }
    Some(ws)
}

} // verus!
