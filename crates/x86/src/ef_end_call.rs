//! **`Call` as a block's end** (docs/x86/calls.md §2.3, stage E4): given what it reads (`ef_site::site_goes`), `end_call` gives its ways: the callee's activation on the
//! symbolic state, or none and a panic for the functions of the standard library that only panic.
#[cfg(verus_keep_ghost)]
use crate::ef_begin::MOST;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, GenericArgs, MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, lemma_opers, tidy};
use ctmir::sem_eff_idem::x_tidy;
use ctmir::sem_eff_okx::x_rust_call;
use crate::ef_prim::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_xl::x_leaf_of;
use ctmir::sem_eff_xr::x_panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{lemma_call_same, lemma_call_term, lemma_locals_new};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, new_locals, panics, stop, target_of, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
use crate::ef_inline::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use vstd::prelude::*;

verus! {

/// `y` is the one way of a call of `insts[j]`: `st` with the callee's activation.
pub open spec fn steps_in(m: MirCrate, j: usize, bd: Body, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: Option<SPl>, to: Option<usize>, n2: Seq<Node>, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw) -> bool {
    &&& plain(m, j as nat, bd) && locals_fit(m, bd) && sizes_of(m, bd, zs) && passes(m, j as nat, bd, n1, svs, n2, cs)
    &&& st_like(st, z) && called(z, j, cs, zs, pl, to, y.st) && count(y.st.frs@) <= PER && y.facts@ == fs
}

/// **`Call`** of a function with a body.
pub proof fn thm_end_call(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, cb: Body, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl),
        steps_in(w.m, j, cb, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, cs, zs, z, y),
    ensures term_goes(w, bd, k, n0, f0, st, a2.ns@, seq![y], false),
{
    hide(mir_ok);
    hide(steps_in);
    hide(goes_to);
    hide(names);
    hide(roomy);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, ch1, o) by {
        reveal(site_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o);
        lemma_call_from(w, bd, k, f, ds, d, to, t, j, g, cb, st, a1, f1, svs, pl, a2, cs, zs, z, y, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_call_from(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, cb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), roomy(b), site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o),
        steps_in(w.m, j, cb, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, cs, zs, z, y),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    hide(call);
    hide(given);
    hide(site);
    hide(under);
    hide(goes_to);
    hide(names);
    hide(tidy);
    hide(roomy);
    hide(ch_le);
    hide(steps_in);
    hide(svs_ok);
    hide(pl_ok);
    hide(is_call);
    hide(call_at);
    hide(runs_body);
    hide(leaves);
    match o {
        Err(r) => { lemma_call_ub(w, bd, k, f, ds, d, to, t, j, g, a1, f1, st, svs, pl, a2, y, b, v, p, ch1, r); },
        Ok((xs, x)) => { lemma_call_ok(w, bd, k, f, ds, d, to, t, j, g, cb, st, a1, f1, svs, pl, a2, cs, zs, z, y, b, v, p, ch1, xs, x); },
    }
}

proof fn lemma_call_ub(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, a2: Arena, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, r: Er,
)
    requires is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g), site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, Err(r)),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    lemma_call_err(w, bd, k, f, ds, d, to, t, j as nat, g, p, ch1, r);
    lemma_undef(w, bd, k, a2.ns@, y, b, p, ch1, r);
}

pub proof fn lemma_read_normal(w: Side, bd: Body, ds: Seq<Operand>, d: Place, p: Pt, ch1: Ch, xs: Seq<EV>, x: Pl)
    requires forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == Ok::<(Seq<EV>, Pl), Er>((xs, x)),
    ensures normals(w.m, xs),
{
    hide(site);
    hide(under);
    hide(tidy);
    hide(normals);
    lemma_spot_under(w, ch1);
    lemma_site_normal(w, bd, ds, d, p, spot(w.fx, ch1, nums_of(ch1)));
}

pub proof fn lemma_undef(w: Side, bd: Body, k: TerminatorKind, ns: Seq<Node>, y: Mw, b: Bk, p: Pt, ch1: Ch, r: Er)
    requires r is Ub, ch_le(p.ch, ch1), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r),
    ensures leaves(w, bd, k, ns, seq![y], false, b, p, ch1, stop(p.c, r)),
{
    hide(term);
    hide(under);
}

proof fn lemma_call_ok(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, cb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, xs: Seq<EV>, x: Pl,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), roomy(b), site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, Ok((xs, x))),
        steps_in(w.m, j, cb, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, cs, zs, z, y),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    hide(call);
    hide(given);
    hide(site);
    hide(under);
    hide(goes_to);
    hide(names);
    hide(tidy);
    hide(roomy);
    hide(ch_le);
    hide(steps_in);
    hide(svs_ok);
    hide(pl_ok);
    hide(is_call);
    hide(call_at);
    hide(runs_body);
    hide(leaves);
    let p1 = Pt { ch: ch1, ..p };
    lemma_read_normal(w, bd, ds, d, p, ch1, xs, x);
    let tg = Tgt { j: j as nat, vs: given(w.m, j as nat, xs)->Ok_0, g };
    lemma_lands(w, j, cb, a1, f1, st, svs, pl, to, a2, cs, zs, z, y, b, v, p1, xs, x, tg);
    thm_call_at(w, cb, tg, Some(x), block_of(to), a2.ns@, z, y.st, b, v, p1, j, cs, zs, Some(pl), to);
    let (ch2, r) = choose|c: Ch, r: St| #[trigger] call_at(w, tg, Some(x), block_of(to), a2.ns@, y.st, b, p1, c, r);
    assert(ch_le(ch1, ch2) && forall|e: EEnv| #[trigger] under(w, e, ch2) ==> call(w.m, e, p1.c, p1.c.mem, p1.c.stk.last(), tg, Some(x), block_of(to)) == r) by { reveal(call_at); }
    lemma_runs_on(w, bd, k, f, ds, d, to, t, j, g, p, ch1, ch2, xs, x, r);
    lemma_came(w, bd, k, tg, Some(x), block_of(to), a2.ns@, y, b, p, ch1, ch2, r);
}

/// Under the later choices the terminator is the call.
proof fn lemma_runs_on(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, p: Pt, ch1: Ch, ch2: Ch, xs: Seq<EV>, x: Pl, r: St)
    requires
        is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g), ch_le(ch1, ch2), given(w.m, j as nat, xs) is Ok,
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == Ok::<(Seq<EV>, Pl), Er>((xs, x)),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> call(w.m, e, p.c, p.c.mem, p.c.stk.last(), Tgt { j: j as nat, vs: given(w.m, j as nat, xs)->Ok_0, g }, Some(x), block_of(to)) == r,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch2) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == r,
{
    hide(term);
    hide(call);
    hide(given);
    hide(site);
    hide(under);
    hide(goes_to);
    hide(names);
    hide(ch_le);
    hide(is_call);
    assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == r by {
        lemma_under(w, e, ch1, ch2);
        lemma_call_is(w, bd, k, f, ds, d, to, t, j as nat, g, p, e);
    }
}

/// The end of the call is the block's.
pub proof fn lemma_came(w: Side, bd: Body, k: TerminatorKind, tg: Tgt, x: Option<Pl>, next: Option<nat>, ns: Seq<Node>, y: Mw, b: Bk, p: Pt, ch1: Ch, ch2: Ch, r: St)
    requires
        ch_le(p.ch, ch1), call_at(w, tg, x, next, ns, y.st, b, Pt { ch: ch1, ..p }, ch2, r), facts_ok(ns, b.q, y.facts@),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == r,
    ensures leaves(w, bd, k, ns, seq![y], false, b, p, ch2, r),
{
    hide(mir_ok);
    hide(term);
    hide(call);
    hide(under);
    lemma_ch_trans(p.ch, ch1, ch2);
    if let St::Go(c1) = r {
        let p1 = Pt { ch: ch1, ..p };
        let v1 = choose|v1: Vw| mir_ok(ns, y.st, b, v1, #[trigger] at_v(p1, ch2, c1, v1));
        assert(at_v(p1, ch2, c1, v1) == (Pt { ch: ch2, c: c1, ..p }));
        assert(took_at(w, ns, seq![y], 0, b, p, ch2, c1, v1));
    }
}

/// What `thm_call_at` asks for.
proof fn lemma_lands(
    w: Side, j: usize, cb: Body, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: Option<usize>, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, xs: Seq<EV>, x: Pl, tg: Tgt,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), steps_in(w.m, j, cb, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, cs, zs, z, y),
        facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, p), svs_ok(v, a1.ns@, b.q, svs, xs), normals(w.m, xs), pl_ok(v, a1.ns@, b.q, pl, x), tg.j == j, given(w.m, j as nat, xs) is Ok ==> tg.vs == given(w.m, j as nat, xs)->Ok_0,
    ensures given(w.m, j as nat, xs) is Ok, mir_ok(a2.ns@, z, b, v, p), runs_body(w.m, cb, tg, Some(x), block_of(to), a2.ns@, z, y.st, b.q, v, j, cs, zs, Some(pl), to), facts_ok(a2.ns@, b.q, y.facts@),
{
    hide(plain);
    hide(locals_fit);
    hide(sizes_of);
    hide(called);
    hide(passes);
    hide(st_like);
    hide(mir_ok);
    lemma_all_ext(a1, a2, f1, st, z, pl, b, v, p, x);
    lemma_landed(w.m, j, cb, a1.ns@, svs, a2.ns@, cs, v, b.q, xs);
}

pub proof fn lemma_landed(m: MirCrate, j: usize, cb: Body, n1: Seq<Node>, svs: Seq<SV>, n2: Seq<Node>, cs: Seq<Vec<Ck>>, v: Vw, q: Rho, xs: Seq<EV>)
    requires passes(m, j as nat, cb, n1, svs, n2, cs), svs_ok(v, n1, q, svs, xs), normals(m, xs),
    ensures given(m, j as nat, xs) matches Ok(tv) && call_bytes(m, cb, tv) is Some && args_ok(v, n2, q, cs, call_bytes(m, cb, tv)->Some_0),
{
    hide(args_ok);
    hide(call_bytes);
    hide(given);
    hide(svs_ok);
    hide(normals);
    assert(lands(m, j as nat, cb, xs, v, n2, q, cs));
}

proof fn lemma_all_ext(a1: Arena, a2: Arena, f1: Seq<Fact>, st: SSt, z: SSt, pl: SPl, b: Bk, v: Vw, p: Pt, x: Pl)
    requires ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), st_like(st, z), facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, p), pl_ok(v, a1.ns@, b.q, pl, x),
    ensures mir_ok(a2.ns@, z, b, v, p), facts_ok(a2.ns@, b.q, f1), pl_ok(v, a2.ns@, b.q, pl, x),
{
    hide(st_like);
    hide(mir_ok);
    lemma_facts_ext(a1, a2, f1);
    lemma_mir_ext(a1, a2, st, b, v, p);
    crate::ef_end::lemma_mir_like(a2.ns@, st, z, b, v, p);
    lemma_pl_ext(a1, a2, v, b.q, pl, x);
}

pub proof fn lemma_pl_ext(a: Arena, c: Arena, v: Vw, q: Rho, pl: SPl, x: Pl)
    requires ext(a, c), pl_in(a.ns@, pl), pl_ok(v, a.ns@, q, pl, x),
    ensures pl_ok(v, c.ns@, q, pl, x), pl_in(c.ns@, pl),
{
    lemma_ext(a, c);
}

/// A call that never comes back, of a function of the standard library that panics.
pub open spec fn gives_up(m: MirCrate, j: usize, svs: Seq<SV>) -> bool {
    j < m.insts@.len() && panics(m.insts@[j as int]) && forall|v: Vw, ns: Seq<Node>, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, ns, q, svs, xs) ==> given(m, j as nat, xs) is Ok
}

/// **`Call`** of a function that panics.
pub proof fn thm_end_panic(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, t: Ty, j: usize, g: Option<GenericArgs>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, n2: Seq<Node>,
)
    requires is_call(k, f, ds, d, None), names(w.m, f, t), goes_to(w.m, t, j as nat, g), site_goes(w, bd, ds, d, n0, f0, st, n1, f1, svs, pl), gives_up(w.m, j, svs),
    ensures term_goes(w, bd, k, n0, f0, st, n2, seq![], true),
{
    hide(mir_ok);
    hide(term);
    hide(goes_to);
    hide(names);
    hide(panics);
    hide(site);
    hide(under);
    hide(is_call);
    hide(given);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n2, seq![], true, b, p, ch1, o) by {
        reveal(site_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, n1, f1, st, svs, pl, b, v, p, ch1, o);
        let r = match o { Ok(_) => Er::Panic, Err(r) => r };
        if let Ok((xs, x)) = o { assert(svs_ok(v, n1, b.q, svs, xs)); assert(given(w.m, j as nat, xs) is Ok); }
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r) by { lemma_call_is(w, bd, k, f, ds, d, None, t, j as nat, g, p, e); }
        assert(leaves(w, bd, k, n2, seq![], true, b, p, ch1, stop(p.c, r)));
    }
    reveal(term_goes);
}

/// The arguments of a function that panics are what it takes.
fn x_gives_up(c: &Dump, j: usize, svs: &Vec<SV>) -> (r: bool)
    requires cx_ok(*c), j < c.m.insts@.len(),
    ensures r ==> gives_up(*c.m, j, svs@),
{
    hide(cks_ok);
    hide(panics);
    hide(ctmir::sem_eff_run::rust_call);
    hide(ctmir::sem_eff_run::untuple);
    if !x_panics(&c.m.insts[j]) { return false; }
    if !x_rust_call(&c.m.insts[j]) { return true; }
    if svs.len() == 0 || !x_untuples(c, svs[svs.len() - 1].ty) { return false; }
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, ns, q, svs@, xs) implies given(*c.m, j as nat, xs) is Ok by {
            let k = svs@.len() - 1;
            assert(sv_ok(v, ns, q, svs@[k], xs[k]));
            assert(ctmir::sem_eff_run::untuple(*c.m, xs.last()) is Ok);
        }
    }
    true
}

/// Every operand of a call gives values that are normal.
pub fn x_tidies(c: &Dump, ds: &Vec<Operand>) -> (r: bool)
    requires cx_ok(*c), fit(*c.m),
    ensures r ==> forall|i: int| 0 <= i < ds@.len() ==> tidy(*c.m, #[trigger] ds@[i]),
{
    hide(tidy);
    let mut i: usize = 0;
    while i < ds.len()
        invariant i <= ds@.len(), cx_ok(*c), fit(*c.m), forall|k: int| 0 <= k < i ==> tidy(*c.m, #[trigger] ds@[k]),
        decreases ds@.len() - i,
    {
        if !x_tidy(c, &ds[i]) { return false; }
        i += 1;
    }
    true
}

/// The new state has its terms in the arena.
pub proof fn lemma_called_in(ns: Seq<Node>, st: SSt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, pl: Option<SPl>, to: Option<usize>, r: SSt)
    requires st_in(ns, st), pl matches Some(d) ==> pl_in(ns, d), forall|i: int| 0 <= i < cs.len() ==> cks_in(ns, (#[trigger] cs[i])@), called(st, j, cs, zs, pl, to, r),
    ensures st_in(ns, r),
{
    let h = st.obs@.len();
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by { if i < st.frs@.len() { assert(r.frs@.drop_last()[i] == r.frs@[i]); assert(fr_in(ns, st.frs@[i])); } }
    assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(ns, (#[trigger] r.obs@[i]).cs@) by {
        if i < h { assert(r.obs@.take(h as int)[i] == r.obs@[i]); assert(cks_in(ns, st.obs@[i].cs@)); } else {
            let x = i - h;
            assert(r.obs@[h + x].cs@ == first_cs(cs, zs, x));
            if 1 <= x <= cs.len() { assert(cks_in(ns, cs[x - 1]@)); }
        }
    }
}

/// `ws` are the ways of the call of `f` on `svs`.
pub open spec fn call_ways(m: MirCrate, f: Operand, ds: Seq<Operand>, to: Option<usize>, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, n2: Seq<Node>, ws: Seq<Mw>, die: bool) -> bool {
    forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
        w.m == m && #[trigger] is_call(k, f, ds, d, to) && #[trigger] site_goes(w, bd, ds, d, n0, f0, st, n1, f1, svs, pl) ==> term_goes(w, bd, k, n0, f0, st, n2, ws, die)
}

/// **The ways of a call** whose arguments are `svs` and whose result goes to `pl`: the callee begins, or, if it panics, none. A call of a function that is not named by a
/// constant, or that has no body to run, is refused.
pub fn end_call(a: &mut Arena, c: &Dump, ts: &Vec<Spot>, f: &Operand, ds: &Vec<Operand>, fs: &Vec<Fact>, st: &SSt, svs: Vec<SV>, pl: SPl, to: Option<usize>) -> (o: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, svs@), pl_in(old(a).ns@, pl),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some((ws, die)) ==> mws_in(final(a).ns@, ws@) && call_ways(*c.m, *f, ds@, to, old(a).ns@, fs@, *st, svs@, pl, final(a).ns@, ws@, die),
{
    hide(is_call);
    hide(oper);
    hide(target_of);
    hide(given);
    let t = match named(c, f) { Some(t) => t, None => return None };
    let j = match callee(c, t) { Some(j) => j, None => return None };
    let ghost g = call_args(*c.m, t);
    assert(names(*c.m, *f, t));
    assert(goes_to(*c.m, t, j as nat, g));
    if to.is_none() && x_gives_up(c, j, &svs) {
        proof { lemma_panic_ways(*c.m, *f, ds@, t, j, g, a.ns@, fs@, *st, svs@, pl); }
        let ws: Vec<Mw> = Vec::new();
        proof { assert(ws@ =~= seq![]); }
        return Some((ws, true));
    }
    if x_leaf_of(&c.m.insts[j]).is_some() {
        let k = match to { Some(k) => k, None => return None };
        let r = prim_call(a, c, fs, st, &svs, &pl, k, j, t);
        proof { if let Some(ws) = r { lemma_prim_ways(*c.m, *f, ds@, k, t, j, g, *old(a), fs@, *st, svs@, pl, *a, ws@); } }
        return match r { Some(ws) => Some((ws, false)), None => None };
    }
    match enters(a, c, ts, fs, st, svs, Some(pl), to, j) {
        Some(ws) => {
            if !x_tidies(c, ds) { return None; }
            proof { lemma_call_ways(*c.m, *f, ds@, to, t, j, g, *old(a), fs@, *st, svs@, pl, *a, ws@); }
            Some((ws, false))
        },
        None => None,
    }
}

/// The one way in `ws` is a call of `insts[j]`.
pub open spec fn one_step(m: MirCrate, j: usize, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: Option<SPl>, to: Option<usize>, n2: Seq<Node>, ws: Seq<Mw>) -> bool {
    ws.len() == 1 && exists|bd: Body, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt| #[trigger] steps_in(m, j, bd, n1, fs, st, svs, pl, to, n2, cs, zs, z, ws[0])
}

/// The callee begins.
pub fn enters(a: &mut Arena, c: &Dump, ts: &Vec<Spot>, fs: &Vec<Fact>, st: &SSt, svs: Vec<SV>, pl: Option<SPl>, to: Option<usize>, j: usize) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), cx_ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, svs@), (pl matches Some(x) ==> pl_in(old(a).ns@, x)), j < c.m.insts@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && one_step(*c.m, j, old(a).ns@, fs@, *st, svs@, pl, to, final(a).ns@, ws@),
{
    hide(fit);
    hide(locals_fit);
    hide(sizes_of);
    hide(called);
    hide(passes);
    hide(st_like);
    hide(cks_in);
    hide(panics);
    hide(leaf_of);
    let ghost (a0, v0) = (*a, svs@);
    let b = match body_of(c, j) { Some(b) => b, None => return None };
    let zs = match sizes(c, b) { Some(zs) => zs, None => return None };
    let cs = match passed(a, c, j, b, svs) { Some(cs) => cs, None => return None };
    let ghost cs0 = cs@;
    let z = st_copy(st);
    let ghost z0 = z;
    let ps = spots_in(ts, st, j, zs.len());
    let r = match push_call(z, j, cs, &zs, &ps, pl, to) { Some(r) => r, None => return None };
    if !few(&r) { return None; }
    let y = Mw { facts: crate::tv_seg::facts_clone(fs), st: r };
    let ghost y0 = y;
    let mut ws: Vec<Mw> = Vec::new();
    ws.push(y);
    proof {
        lemma_step_in(a0, *a, *st, z0, fs@, j, cs0, zs@, pl, to, r);
        assert(ws@[0] == y0);
        assert(steps_in(*c.m, j, *b, a0.ns@, fs@, *st, v0, pl, to, a.ns@, cs0, zs@, z0, ws@[0]));
    }
    Some(ws)
}

proof fn lemma_step_in(a0: Arena, a: Arena, st: SSt, z: SSt, fs: Seq<Fact>, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, pl: Option<SPl>, to: Option<usize>, r: SSt)
    requires ext(a0, a), facts_in(a0.ns@, fs), st_in(a0.ns@, st), (pl matches Some(x) ==> pl_in(a0.ns@, x)), st_like(st, z), forall|i: int| 0 <= i < cs.len() ==> cks_in(a.ns@, (#[trigger] cs[i])@), called(z, j, cs, zs, pl, to, r),
    ensures st_in(a.ns@, r), facts_in(a.ns@, fs),
{
    hide(called);
    hide(st_like);
    lemma_facts_ext(a0, a, fs);
    crate::ef_seg::lemma_st_ext(a0, a, arbitrary(), arbitrary(), st, arbitrary());
    lemma_like_in(a.ns@, st, z);
    if let Some(x) = pl { lemma_pl_in_ext(a0, a, x); }
    lemma_called_in(a.ns@, z, j, cs, zs, pl, to, r);
}

proof fn lemma_panic_ways(m: MirCrate, f: Operand, ds: Seq<Operand>, t: Ty, j: usize, g: Option<GenericArgs>, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl)
    requires names(m, f, t), goes_to(m, t, j as nat, g), gives_up(m, j, svs),
    ensures call_ways(m, f, ds, None, n1, f1, st, svs, pl, n1, seq![], true),
{
    hide(is_call);
    hide(names);
    hide(goes_to);
    hide(gives_up);
    assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
        w.m == m && #[trigger] is_call(k, f, ds, d, None) && #[trigger] site_goes(w, bd, ds, d, n0, f0, st, n1, f1, svs, pl) implies term_goes(w, bd, k, n0, f0, st, n1, seq![], true) by {
        thm_end_panic(w, bd, k, f, ds, d, t, j, g, n0, f0, st, n1, f1, svs, pl, n1);
    }
}

proof fn lemma_call_ways(m: MirCrate, f: Operand, ds: Seq<Operand>, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, a2: Arena, ws: Seq<Mw>)
    requires
        names(m, f, t), goes_to(m, t, j as nat, g), ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), forall|i: int| 0 <= i < ds.len() ==> tidy(m, #[trigger] ds[i]),
        one_step(m, j, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, ws),
    ensures call_ways(m, f, ds, to, a1.ns@, f1, st, svs, pl, a2.ns@, ws, false),
{
    hide(is_call);
    hide(names);
    hide(goes_to);
    hide(tidy);
    hide(steps_in);
    let (cb, cs, zs, z) = choose|bd: Body, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt| #[trigger] steps_in(m, j, bd, a1.ns@, f1, st, svs, Some(pl), to, a2.ns@, cs, zs, z, ws[0]);
    assert(ws =~= seq![ws[0]]);
    assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
        w.m == m && #[trigger] is_call(k, f, ds, d, to) && #[trigger] site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl) implies term_goes(w, bd, k, n0, f0, st, a2.ns@, ws, false) by {
        thm_end_call(w, bd, k, f, ds, d, to, t, j, g, cb, n0, f0, st, a1, f1, svs, pl, a2, cs, zs, z, ws[0]);
    }
}

proof fn lemma_prim_ways(m: MirCrate, f: Operand, ds: Seq<Operand>, to: usize, t: Ty, j: usize, g: Option<GenericArgs>, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, a2: Arena, ws: Seq<Mw>)
    requires names(m, f, t), goes_to(m, t, j as nat, g), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), one_on(m, j, g, a1, f1, st, svs, pl, to, a2, ws),
    ensures call_ways(m, f, ds, Some(to), a1.ns@, f1, st, svs, pl, a2.ns@, ws, false),
{
    hide(is_call);
    hide(names);
    hide(goes_to);
    let (l, ar, rs, z, st1) = choose|l: Leaf, ar: Arena, rs: Seq<Ck>, z: SSt, st1: SSt| #[trigger] steps_on(m, j, l, g, a1, f1, st, svs, pl, to, ar, rs, z, a2, st1, ws[0]);
    assert(ws =~= seq![ws[0]]);
    assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
        w.m == m && #[trigger] is_call(k, f, ds, d, Some(to)) && #[trigger] site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl) implies term_goes(w, bd, k, n0, f0, st, a2.ns@, ws, false) by {
        thm_prim(w, bd, k, f, ds, d, to, t, j, l, g, n0, f0, st, a1, f1, svs, pl, ar, rs, z, a2, st1, ws[0]);
    }
}

proof fn lemma_pl_in_ext(a: Arena, c: Arena, pl: SPl)
    requires ext(a, c), pl_in(a.ns@, pl),
    ensures pl_in(c.ns@, pl),
{
}

} // verus!
