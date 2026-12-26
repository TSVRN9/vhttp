//! **A block that ends in a copy of a number of bytes that the facts fix, in the walk** (docs/x86/calls.md §2.6). From a pair whose MIR side may cut a pointer in two by it (`ef_haul::torn_at`) nothing is claimed: the relation
//! has it already. So the machine must not have returned (`inv_at`: there the relation is without).
#[cfg(verus_keep_ghost)]
use crate::ef_assign::lemma_amid;
#[cfg(verus_keep_ghost)]
use crate::ef_back::p_mem;
#[cfg(verus_keep_ghost)]
use crate::ef_block::Reads;
use crate::ef_block::{block_x, term_x};
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::torn;
#[cfg(verus_keep_ghost)]
use crate::ef_bulk_seg::lemma_whole;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::*;
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::lemma_like_in;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_haul::*;
#[cfg(not(verus_keep_ghost))]
use crate::ef_haul::Haul;
use crate::ef_led::*;
use crate::ef_led_haul::*;
use crate::ef_haul_x::last_copy;
use crate::ef_block::here_x;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_seg::Mw;
use crate::ef_short::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{lemma_spot_under, opers_at, opers_goes};
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::ef_die::panics;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, EEnv, EFr, Er, Mem, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{num_arg, ptr_arg};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{stmt, stmts};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_end::mws_in;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::Gl;
#[cfg(verus_keep_ghost)]
use crate::ef_bulk_seg::neat;
use vstd::prelude::*;

verus! {

/// `ef_seg::mir_goes`, but for the pairs whose copy may cut a pointer in two.
#[verifier::opaque]
pub open spec fn mir_but(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, ws: Seq<Mw>, die: bool) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) && !torn_at(w, p) ==> exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, n1, ws, die, b, p, ch1)
}

/// What a step of MIR has to say: all of it where the machine has returned (`out`).
pub open spec fn mir_way(w: Side, out: bool, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, ws: Seq<Mw>, die: bool) -> bool { if out { mir_goes(w, n0, f0, st, n1, ws, die) } else { mir_but(w, n0, f0, st, n1, ws, die) } }

// ---- the block ----

/// The statements of the block from `p`: `o1` before the copy, whose operands come to `xs`.
proof fn lemma_ran(w: Side, h: Haul, p: Pt, e: EEnv, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>)
    requires
        copies_last(h), !e.strict, stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), h.k.statements@, (h.k.statements@.len() - 1) as nat) == o1,
        o1 matches Ok((mem, fr)) ==> ctmir::sem_eff_ev::opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == o2 && (o2 matches Ok(xs) ==> pointed(w.m, h, xs[0].ty)),
    ensures ran(w, h.bd, p, h.k.statements@, h.k.statements@.len())(e) == match o1 {
        Ok((mem, fr)) => match o2 { Ok(xs) => match hauls(h, mem, xs) { Ok(m2) => Ok((m2, fr)), Err(r) => Err(r) }, Err(r) => Err(r) },
        Err(r) => Err(r),
    },
{
    hide(hauls);
    let ss = h.k.statements@;
    assert(ss[ss.len() - 1] == ss.last());
    reveal_with_fuel(stmts, 2);
    if let Ok((mem, fr)) = o1 { lemma_haul_stmt(w.m, e, h, mem, fr, o2); }
}

/// What the operands of the copy come to from `p`.
pub open spec fn has_ops(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>) -> bool {
    &&& at_haul(w.m, p.c, h) && ch_le(p.ch, ch1) && ch_le(ch1, ch) && xs.len() == 3 && pointed(w.m, h, xs[0].ty)
    &&& forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), h.k.statements@, (h.k.statements@.len() - 1) as nat) == Ok::<(Mem, EFr), Er>((mem, fr))
    &&& forall|e: EEnv| #[trigger] under(w, e, ch) ==> ctmir::sem_eff_ev::opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs)
}

/// The copy cuts no pointer.
proof fn lemma_not_torn(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>)
    requires has_ops(w, h, p, ch1, mem, fr, ch, xs), !torn_at(w, p),
    ensures (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) matches (Ok(i), Ok(j), Ok(k)) ==> (load(false, mem, i, k * h.z, h.al) matches Ok(bs) ==> !torn(bs, i, j)),
{
    if let (Ok(i), Ok(j), Ok(k)) = (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) {
        if let Ok(bs) = load(false, mem, i, k * h.z, h.al) {
            if torn(bs, i, j) {
                assert forall|e: EEnv| #[trigger] under(w, e, ch) implies torn_by(w.m, h, p.c, e, mem, fr, xs) by { lemma_under(w, e, ch1, ch); }
                assert(torn_all(w, h, p, ch, mem, fr, xs));
                lemma_ch_trans(p.ch, ch1, ch);
                assert(torn_at(w, p)) by { reveal(torn_at); }
            }
        }
    }
}

/// The statements with the copy, under every environment.
proof fn lemma_ran_all(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>)
    requires has_ops(w, h, p, ch1, mem, fr, ch, xs),
    ensures forall|e: EEnv| #[trigger] under(w, e, ch) ==> ran(w, h.bd, p, h.k.statements@, h.k.statements@.len())(e) == match hauls(h, mem, xs) { Ok(m2) => Ok::<(Mem, EFr), Er>((m2, fr)), Err(r) => Err(r) },
{
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies ran(w, h.bd, p, h.k.statements@, h.k.statements@.len())(e) == match hauls(h, mem, xs) { Ok(m2) => Ok::<(Mem, EFr), Er>((m2, fr)), Err(r) => Err(r) } by {
        lemma_under(w, e, ch1, ch);
        lemma_plainly(w, e, ch);
        lemma_ran(w, h, p, e, Ok((mem, fr)), Ok(xs));
    }
}

/// The copy from `pm`, where its operands have values.
proof fn lemma_at_copy(w: Side, h: Haul, st1: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>)
    requires
        neat(w.m, h, vs), shifts(w, h, a2, f2, st1, vs, y, s2, f3), knows(w, b), !torn_at(w, p), has_ops(w, h, p, ch1, mem, fr, ch, xs), crate::ef_toleaf::whole_args(xs),
        mir_ok(a2.ns@, st1, b, v, amid(p, ch, mem, fr)), facts_ok(a2.ns@, b.q, f2), svs_ok(v, a2.ns@, b.q, vs, xs),
    ensures exists|v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, h.k.statements@, h.k.statements@.len()), y.a5.ns@, f3, s2, b, p, ch, v1, o),
{
    let r0 = ran(w, h.bd, p, h.k.statements@, h.k.statements@.len());
    let pm = amid(p, ch, mem, fr);
    lemma_ch_trans(p.ch, ch1, ch);
    lemma_ran_all(w, h, p, ch1, mem, fr, ch, xs);
    lemma_amid(a2.ns@, st1, b, v, pm, mem);
    match hauls(h, mem, xs) {
        Err(r) => { lemma_hauls_ub(w, h, a2, f2, st1, vs, y, s2, f3, v, b.q, xs); assert(comes(w, r0, y.a5.ns@, f3, s2, b, p, ch, v, Err::<(Mem, EFr), Er>(r))); },
        Ok(m2) => {
            lemma_not_torn(w, h, p, ch1, mem, fr, ch, xs);
            thm_shift(w, h, a2, f2, st1, vs, y, s2, f3, b, v, pm, xs, m2);
            assert(p_mem(pm, m2) == amid(p, ch, m2, fr)) by { assert(p_mem(pm, m2).c.stk =~= amid(p, ch, m2, fr).c.stk); }
            assert(comes(w, r0, y.a5.ns@, f3, s2, b, p, ch, Vw { mem: m2, ..v }, Ok::<(Mem, EFr), Er>((m2, fr))));
        },
    }
}

/// All the statements of the block from one pair.
proof fn lemma_short(w: Side, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, b: Bk, v: Vw, p: Pt)
    requires
        before(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs), shifts(w, h, a2, f2, st1, vs, y, s2, f3), pointed(w.m, h, vs[0].ty), knows(w, b), at_haul(w.m, p.c, h), !torn_at(w, p),
        mir_ok(a0.ns@, st, b, v, p), facts_ok(a0.ns@, b.q, f0),
    ensures exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, h.k.statements@, h.k.statements@.len()), y.a5.ns@, f3, s2, b, p, ch1, v1, o),
{
    hide(mir_ok);
    let (ss, k, n3) = (h.k.statements@, (h.k.statements@.len() - 1) as nat, y.a5.ns@);
    let r0 = ran(w, h.bd, p, ss, ss.len());
    assert(exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, ss, k), a1.ns@, f1, st1, b, p, ch1, v1, o)) by { reveal(stmts_go); }
    let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, ss, k), a1.ns@, f1, st1, b, p, ch1, v1, o);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), ss, k) == o by { assert(ran(w, h.bd, p, ss, k)(e) == o); }
    match o {
        Err(r) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies r0(e) == o by { lemma_plainly(w, e, ch1); lemma_ran(w, h, p, e, o, Err(r)); }
            assert(comes(w, r0, n3, f3, s2, b, p, ch1, v1, o));
        },
        Ok((mem, fr)) => {
            let p1 = amid(p, ch1, mem, fr);
            assert(p1.c.stk.last() == fr && p1.c.mem == mem);
            assert(exists|ch: Ch, o2: Result<Seq<EV>, Er>| #[trigger] opers_at(w, h.bd, three(h.cp), 3, a2.ns@, f2, st1, vs, b, v1, p1, ch, o2)) by { reveal(opers_goes); }
            let (ch, o2) = choose|ch: Ch, o2: Result<Seq<EV>, Er>| #[trigger] opers_at(w, h.bd, three(h.cp), 3, a2.ns@, f2, st1, vs, b, v1, p1, ch, o2);
            lemma_ch_trans(p.ch, ch1, ch);
            assert(Pt { ch, ..p1 } == amid(p, ch, mem, fr));
            match o2 {
                Err(r) => {
                    let o3 = Err::<(Mem, EFr), Er>(r);
                    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies r0(e) == o3 by { lemma_under(w, e, ch1, ch); lemma_plainly(w, e, ch); lemma_ran(w, h, p, e, o, o2); }
                    assert(comes(w, r0, n3, f3, s2, b, p, ch, v1, o3));
                },
                Ok(xs) => {
                    lemma_spot_under(w, ch);
                    lemma_whole(w, h, a2.ns@, vs, b, v1, mem, fr, spot(w.fx, ch, nums_of(ch)), xs);
                    assert(sv_ok(v1, a2.ns@, b.q, vs[0], xs[0]));
                    lemma_at_copy(w, h, st1, a2, f2, vs, y, s2, f3, b, v1, p, ch1, mem, fr, ch, xs);
                    let (v2, o3) = choose|v2: Vw, o3: Result<(Mem, EFr), Er>| #[trigger] comes(w, r0, n3, f3, s2, b, p, ch, v2, o3);
                    assert(comes(w, r0, n3, f3, s2, b, p, ch, v2, o3));
                },
            }
        },
    }
}

/// **The block, with its terminator.**
proof fn thm_but(w: Side, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, n4: Seq<Node>, ws: Seq<Mw>, die: bool)
    requires
        before(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs), shifts(w, h, a2, f2, st1, vs, y, s2, f3), pointed(w.m, h, vs[0].ty), term_goes(w, h.bd, h.k.terminator.kind, y.a5.ns@, f3, s2, n4, ws, die),
    ensures mir_but(w, a0.ns@, f0, st, n4, ws, die),
{
    reveal(mir_but);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && knows(w, b) && roomy(b) && !torn_at(w, p) implies exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, n4, ws, die, b, p, ch1) by {
        assert(fr_ok(v, a0.ns@, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
        lemma_short(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs, y, s2, f3, b, v, p);
        let ss = h.k.statements@;
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, ss, ss.len()), y.a5.ns@, f3, s2, b, p, ch1, v1, o);
        lemma_block_at(w, h.bd, h.k, y.a5.ns@, f3, s2, n4, ws, die, b, p, ch1, v1, o);
    }
}

fn copy_x(z: &Wk, a: &mut Arena, facts: &Vec<Fact>, st: SSt) -> (r: Option<(Vec<Mw>, bool)>)
    requires cx_ok(z.c), fit(*z.c.m), z.rd.ok(z.c), old(a).wf(), facts_in(old(a).ns@, facts@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((ws, die)) ==> mws_in(final(a).ns@, ws@) && forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_but(w, old(a).ns@, facts@, st, final(a).ns@, ws@, die),
{
    let ghost (a0, gs) = (*a, st);
    let e = fore_x(z, a, facts, st);
    let ghost a2 = *a;
    proof { lemma_ext(a0, a2); }
    let e = e?;
    let t = ctmir::sem_eff_xt::x_pointee(&z.c, e.vs[0].ty)?;
    let r = shift_x(a, &z.c, &e.fs, &e.st, &e.vs, e.n, Ghost(e.h@), t);
    let ghost a5 = *a;
    proof { lemma_ext_trans(a0, a2, a5); }
    let (f3, s2, y) = r?;
    let r = term_x(z.rd, a, &z.c, e.bd, &f3, &s2, e.k);
    proof { lemma_ext_trans(a0, a5, *a); }
    let (ws, die) = r?;
    proof {
        let h = e.h@;
        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] mir_but(w, a0.ns@, facts@, gs, a.ns@, ws@, die) by {
            assert(before(w, h, a0, facts@, gs, e.a1@, e.f1@, e.st, a2, e.fs@, e.vs@));
            assert(shifts(w, h, a2, e.fs@, e.st, e.vs@, y@, s2, f3@));
            assert(term_goes(w, *e.bd, *e.k, a5.ns@, f3@, s2, a.ns@, ws@, die));
            thm_but(w, h, a0, facts@, gs, e.a1@, e.f1@, e.st, a2, e.fs@, e.vs@, y@, s2, f3@, a.ns@, ws@, die);
        }
    }
    Some((ws, die))
}

/// **One block of MIR**, `out`: where the machine has returned.
pub fn way_x(z: &Wk, a: &mut Arena, facts: &Vec<Fact>, st: SSt, out: bool) -> (r: Option<(Vec<Mw>, bool)>)
    requires cx_ok(z.c), fit(*z.c.m), z.rd.ok(z.c), old(a).wf(), facts_in(old(a).ns@, facts@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((ws, die)) ==> mws_in(final(a).ns@, ws@) && forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_way(w, out, old(a).ns@, facts@, st, final(a).ns@, ws@, die),
{
    let ghost (a0, gs) = (*a, st);
    let has = match here_x(&z.c, &st) { Some((_, k)) => last_copy(&k.statements).is_some(), None => false };
    if has && !out {
        let r = copy_x(z, a, facts, st);
        proof {
            if let Some((ws, die)) = r {
                assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] mir_way(w, out, a0.ns@, facts@, gs, a.ns@, ws@, die) by { assert(mir_but(w, a0.ns@, facts@, gs, a.ns@, ws@, die)); }
            }
        }
        return r;
    }
    let r = block_x(z.rd, a, &z.c, facts, st);
    proof {
        if let Some((ws, die)) = r {
            assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] mir_way(w, out, a0.ns@, facts@, gs, a.ns@, ws@, die) by { assert(mir_goes(w, a0.ns@, facts@, gs, a.ns@, ws@, die)); reveal(mir_but); reveal(mir_goes); }
        }
    }
    r
}

// ---- the step of the walk ----

/// `ef_seg::thm_seg_mir` for a relation that has the pairs of which nothing is claimed.
proof fn thm_seg_but(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, st: SSt, ws: Seq<Mw>, die: bool, h: Went)
    requires
        ext(a0, a1), ms_in(a0.ns@, g.stk, m), mir_but(w, a0.ns@, f0, st, a1.ns@, ws, die), die ==> dead_end(w, hy, g, a0.ns@, f0, m), segs(w, inv, hy, g, a1.ns@, ws, m, h),
        forall|b: Bk| #[trigger] hy(b) ==> roomy(b) && knows(w, b), forall|p: Pt| #[trigger] torn_at(w, p) ==> inv(p), h.mir && h.mach,
    ensures seg(w, inv, hy, g, a0.ns@, f0, m, st, h),
{
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
        if torn_at(w, p) { lemma_arrive(w, inv, p); } else {
            assert(exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, a1.ns@, ws, die, b, p, ch1)) by { reveal(mir_but); }
            let ch1 = choose|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, a1.ns@, ws, die, b, p, ch1);
            if die { assert(dies(w, p.s, p.k)) by { reveal(dead_end); } }
            lemma_mac_ext(w, g, a0, a1, m, b, p);
            lemma_io(a0.ns@, st, b, v, p);
            lemma_mir_at(w, inv, hy, g, a1.ns@, ws, die, m, h, b, p, ch1);
        }
    }
    assert(seg(w, inv, hy, g, a0.ns@, f0, m, st, h)) by { reveal(seg); }
}

/// **A block of MIR**, `ef_led::thm_led_mir` with a copy at its end too. `out`: nothing is left out.
pub proof fn thm_led_way(z: Wk, f: nat, out: bool, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, st: SSt, ws: Seq<Mw>, die: bool, h: Went)
    requires
        tb_ok(z), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_way(w, out, a0.ns@, f0, st, a1.ns@, ws, die),
        die ==> panics(*z.img, m.pc) && m.pc != OUT, leds(z, f, a1.ns@, ws, m, h), !out ==> m.pc != OUT && h.mir && h.mach,
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    if out {
        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] mir_goes(w, a0.ns@, f0, st, a1.ns@, ws, die) by { assert(mir_way(w, out, a0.ns@, f0, st, a1.ns@, ws, die)); }
        thm_led_mir(z, f, a0, a1, f0, m, st, ws, die, h);
    } else {
        assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
            let (inv, hy, g) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f));
            lemma_hy(z, f, w, we);
            if die { lemma_dead(z, f, w, we, a0.ns@, f0, m); }
            assert(segs(w, inv, hy, g, a1.ns@, ws, m, h)) by {
                reveal(segs);
                assert forall|j: int| 0 <= j < ws.len() implies #[trigger] seg_way(w, inv, hy, g, a1.ns@, ws, j, m, h) by { assert(led_way(z, f, a1.ns@, ws[j], m, h)); reveal(led); assert(runs(z, w, we, n)); }
            }
            assert(mir_way(w, out, a0.ns@, f0, st, a1.ns@, ws, die));
            thm_seg_but(w, inv, hy, g, a0, a1, f0, m, st, ws, die, h);
        }
        reveal(led);
    }
}

} // verus!
