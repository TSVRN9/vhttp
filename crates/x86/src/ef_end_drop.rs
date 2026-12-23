//! **`Drop` as a block's end** (docs/x86/calls.md §2.3, stage E4): nothing for a type without glue, or a call of the glue on the place's address. The drop of a trait object is refused.
use crate::ef_branch::{straight, Br};
#[cfg(verus_keep_ghost)]
use crate::ef_branch::open_to;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end_call::{lemma_called_in, lemma_came};
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_inline::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
#[cfg(verus_keep_ghost)]
use crate::ef_rvp::pl_fits;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::place;
use ctmir::sem_eff_idem::x_raw_param;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{raw_param, thm_raw_param};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, call, drop, stop, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use vstd::prelude::*;

verus! {

/// `k` drops `d` and goes on at `to`.
pub open spec fn is_drop(k: TerminatorKind, d: Place, to: usize) -> bool { k matches TerminatorKind::Drop { place, target, .. } && place == d && target == to }

/// A drop at the type `t` does nothing.
#[verifier::opaque]
pub open spec fn no_glue(m: MirCrate, t: ctmir::mir::Ty) -> bool { forall|e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat| pl.ty == t ==> #[trigger] drop(m, e, c, mem, fr, pl, k) == at(c, mem, fr, k) }

/// A drop at the type `t` calls `insts[j]`.
#[verifier::opaque]
pub open spec fn has_glue(m: MirCrate, t: ctmir::mir::Ty, j: nat) -> bool {
    forall|e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat| pl.ty == t ==> #[trigger] drop(m, e, c, mem, fr, pl, k) == call(m, e, c, mem, fr, glue_tgt(j, pl), None, Some(k))
}

proof fn lemma_term_drop(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, p: Pt, ch1: Ch, o: Result<Pl, Er>)
    requires is_drop(k, d, to), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == match o { Ok(x) => drop(w.m, e, p.c, p.c.mem, p.c.stk.last(), x, to as nat), Err(r) => stop(p.c, r) },
{
    hide(drop);
    hide(call);
    hide(under);
    hide(place);
}

/// `p` under the choices `ch1`.
spec fn then(p: Pt, ch1: Ch) -> Pt { Pt { ch: ch1, ..p } }

// ---- nothing ----

pub proof fn thm_drop_skip(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, pl: SPl, rs: Seq<Br>, ws: Seq<Mw>)
    requires is_drop(k, d, to), no_glue(w.m, pl.ty), place_goes(w, bd, d, n0, f0, st, n1, f1, pl), ways_are(f1, st, rs, ws), forall|q: Rho| #[trigger] open_to(n1, q, rs, to as nat),
    ensures term_goes(w, bd, k, n0, f0, st, n1, ws, false),
{
    hide(mir_ok);
    hide(ways_are);
    hide(term);
    hide(place);
    hide(drop);
    hide(under);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n1, ws, false, b, p, ch1, o) by {
        reveal(place_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n1, f1, st, pl, b, v, p, ch1, o);
        lemma_term_drop(w, bd, k, d, to, p, ch1, o);
        match o {
            Ok(x) => {
                assert(open_to(n1, b.q, rs, to as nat));
                lemma_way(w, n1, f1, st, rs, ws, b, v, p, ch1, to as nat);
                assert(x.ty == pl.ty);
                assert(forall|e: EEnv| #[trigger] drop(w.m, e, p.c, p.c.mem, p.c.stk.last(), x, to as nat) == at(p.c, p.c.mem, p.c.stk.last(), to as nat)) by { reveal(no_glue); }
                assert(leaves(w, bd, k, n1, ws, false, b, p, ch1, at(p.c, p.c.mem, p.c.stk.last(), to as nat)));
            },
            Err(r) => { assert(leaves(w, bd, k, n1, ws, false, b, p, ch1, stop(p.c, r))); },
        }
    }
    reveal(term_goes);
}

// ---- the glue ----

/// `cs` describes the glue's argument, whatever `pl` is.
#[verifier::opaque]
pub open spec fn aims(pl: SPl, cs: Seq<Ck>) -> bool { forall|v: Vw, ns: Seq<Node>, q: Rho, x: Pl, j: nat| #[trigger] pl_ok(v, ns, q, pl, x) && pl_fits(x) ==> cks_ok(v, ns, q, cs, (#[trigger] glue_tgt(j, x)).vs[0].bs) }

/// `y` is the one way of a drop by the glue `insts[j]`: `st` with the glue's activation.
pub open spec fn steps_drop(m: MirCrate, j: usize, bd: Body, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, pl: SPl, to: usize, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw) -> bool {
    &&& plain(m, j as nat, bd) && locals_fit(m, bd) && sizes_of(m, bd, zs) && raw_param(m, bd, pl.meta is Some) && cs.len() == 1 && aims(pl, cs[0]@)
    &&& st_like(st, z) && called(z, j, cs, zs, None, Some(to), y.st) && count(y.st.frs@) <= PER && y.facts@ == fs
}

/// The glue begins with the address.
proof fn lemma_aimed(m: MirCrate, j: usize, bd: Body, v: Vw, ns: Seq<Node>, q: Rho, pl: SPl, x: Pl, cs: Seq<Vec<Ck>>)
    requires raw_param(m, bd, pl.meta is Some), cs.len() == 1, aims(pl, cs[0]@), pl_ok(v, ns, q, pl, x), pl_fits(x),
    ensures call_bytes(m, bd, glue_tgt(j as nat, x).vs) matches Some(ys) && args_ok(v, ns, q, cs, ys),
{
    hide(cks_ok);
    hide(ctmir::sem_eff_run::params);
    hide(ctmir::sem_eff_run::param_bytes);
    let t = glue_tgt(j as nat, x);
    assert((x.meta is Some) == (pl.meta is Some));
    thm_raw_param(m, bd, x.ty, x.p, x.meta);
    assert(cks_ok(v, ns, q, cs[0]@, t.vs[0].bs)) by { reveal(aims); }
}

/// **`Drop`** of a type with glue.
pub proof fn thm_drop_glue(
    w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, j: usize, cb: Body, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, pl: SPl, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw,
)
    requires is_drop(k, d, to), has_glue(w.m, pl.ty, j as nat), place_goes(w, bd, d, n0, f0, st, n1, f1, pl), steps_drop(w.m, j, cb, n1, f1, st, pl, to, cs, zs, z, y),
    ensures term_goes(w, bd, k, n0, f0, st, n1, seq![y], false),
{
    hide(mir_ok);
    hide(steps_drop);
    hide(term);
    hide(place);
    hide(drop);
    hide(under);
    hide(roomy);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n1, seq![y], false, b, p, ch1, o) by {
        reveal(place_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n1, f1, st, pl, b, v, p, ch1, o);
        lemma_term_drop(w, bd, k, d, to, p, ch1, o);
        match o {
            Ok(x) => { lemma_drop_ok(w, bd, k, to, j, cb, st, n1, f1, pl, cs, zs, z, y, b, v, p, ch1, x); },
            Err(r) => { assert(leaves(w, bd, k, n1, seq![y], false, b, p, ch1, stop(p.c, r))); },
        }
    }
    reveal(term_goes);
}

proof fn lemma_drop_ok(
    w: Side, bd: Body, k: TerminatorKind, to: usize, j: usize, cb: Body, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, pl: SPl, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, x: Pl,
)
    requires
        has_glue(w.m, pl.ty, j as nat), steps_drop(w.m, j, cb, n1, f1, st, pl, to, cs, zs, z, y), roomy(b), ch_le(p.ch, ch1), facts_ok(n1, b.q, f1), mir_ok(n1, st, b, v, then(p, ch1)), pl_ok(v, n1, b.q, pl, x), pl_fits(x),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == drop(w.m, e, p.c, p.c.mem, p.c.stk.last(), x, to as nat),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, n1, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    hide(drop);
    hide(call);
    hide(under);
    hide(roomy);
    hide(ch_le);
    hide(steps_drop);
    hide(pl_fits);
    hide(call_at);
    hide(runs_body);
    hide(leaves);
    hide(facts_ok);
    let (p1, tg, nx) = (then(p, ch1), glue_tgt(j as nat, x), Some(to as nat));
    assert(x.ty == pl.ty);
    lemma_drop_lands(w.m, j, cb, n1, f1, st, pl, to, cs, zs, z, y, b, v, p1, x);
    thm_call_at(w, cb, tg, None, nx, n1, z, y.st, b, v, p1, j, cs, zs, None, Some(to));
    let (ch2, r) = choose|c: Ch, r: St| #[trigger] call_at(w, tg, None, nx, n1, y.st, b, p1, c, r);
    assert(ch_le(ch1, ch2) && forall|e: EEnv| #[trigger] under(w, e, ch2) ==> call(w.m, e, p1.c, p1.c.mem, p1.c.stk.last(), tg, None, nx) == r) by { reveal(call_at); }
    assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == r by {
        lemma_under(w, e, ch1, ch2);
        assert(drop(w.m, e, p.c, p.c.mem, p.c.stk.last(), x, to as nat) == call(w.m, e, p.c, p.c.mem, p.c.stk.last(), tg, None, nx)) by { reveal(has_glue); }
    }
    lemma_came(w, bd, k, tg, None, nx, n1, y, b, p, ch1, ch2, r);
}

/// What `thm_call_at` asks for.
proof fn lemma_drop_lands(m: MirCrate, j: usize, cb: Body, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, pl: SPl, to: usize, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, x: Pl)
    requires steps_drop(m, j, cb, n1, f1, st, pl, to, cs, zs, z, y), facts_ok(n1, b.q, f1), mir_ok(n1, st, b, v, p), pl_ok(v, n1, b.q, pl, x), pl_fits(x),
    ensures mir_ok(n1, z, b, v, p), runs_body(m, cb, glue_tgt(j as nat, x), None, Some(to as nat), n1, z, y.st, b.q, v, j, cs, zs, None, Some(to)), facts_ok(n1, b.q, y.facts@),
{
    hide(plain);
    hide(locals_fit);
    hide(sizes_of);
    hide(called);
    hide(st_like);
    hide(mir_ok);
    hide(raw_param);
    hide(args_ok);
    hide(call_bytes);
    hide(pl_ok);
    hide(pl_fits);
    lemma_mir_like(n1, st, z, b, v, p);
    lemma_aimed(m, j, cb, v, n1, b.q, pl, x, cs);
}

// ---- the check ----

/// `ws` are the ways of a drop at `pl`.
pub open spec fn drop_ways(m: MirCrate, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, pl: SPl, to: usize, ws: Seq<Mw>) -> bool {
    forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>| w.m == m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, st, n1, f1, pl) ==> term_goes(w, bd, k, n0, f0, st, n1, ws, false)
}

/// **The ways of a `Drop`** of the place `pl`.
pub fn end_drop(a: &Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, pl: &SPl, to: usize) -> (o: Option<Vec<Mw>>)
    requires cx_ok(*c), facts_in(a.ns@, fs@), st_in(a.ns@, *st), pl_in(a.ns@, *pl),
    ensures o matches Some(ws) ==> mws_in(a.ns@, ws@) && drop_ways(*c.m, a.ns@, fs@, *st, *pl, to, ws@),
{
    hide(is_drop);
    hide(drop);
    hide(call);
    hide(at);
    match drop_to(c, pl.ty)? {
        To::Skip => {
            let rs = straight(to);
            let ws = ways(a, fs, st, &rs)?;
            proof {
                assert(no_glue(*c.m, pl.ty)) by { reveal(no_glue); }
                assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>| w.m == *c.m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, *st, a.ns@, fs@, *pl)
                    implies term_goes(w, bd, k, n0, f0, *st, a.ns@, ws@, false) by { thm_drop_skip(w, bd, k, d, to, n0, f0, *st, a.ns@, fs@, *pl, rs@, ws@); }
            }
            Some(ws)
        },
        To::Glue(j) => {
            proof { assert(has_glue(*c.m, pl.ty, j as nat)) by { reveal(has_glue); } }
            let ws = drops(a, c, fs, st, pl, to, j)?;
            proof { lemma_drop_ways(*c.m, a.ns@, fs@, *st, *pl, to, j, ws@); }
            Some(ws)
        },
    }
}

/// The one way in `ws` is a call of the glue `insts[j]`.
pub open spec fn one_drop(m: MirCrate, j: usize, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, pl: SPl, to: usize, ws: Seq<Mw>) -> bool {
    ws.len() == 1 && exists|bd: Body, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt| #[trigger] steps_drop(m, j, bd, ns, fs, st, pl, to, cs, zs, z, ws[0])
}

proof fn lemma_drop_ways(m: MirCrate, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, pl: SPl, to: usize, j: usize, ws: Seq<Mw>)
    requires has_glue(m, pl.ty, j as nat), one_drop(m, j, ns, fs, st, pl, to, ws),
    ensures drop_ways(m, ns, fs, st, pl, to, ws),
{
    hide(is_drop);
    hide(steps_drop);
    let (cb, cs, zs, z) = choose|bd: Body, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt| #[trigger] steps_drop(m, j, bd, ns, fs, st, pl, to, cs, zs, z, ws[0]);
    assert(ws =~= seq![ws[0]]);
    assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>| w.m == m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, st, ns, fs, pl)
        implies term_goes(w, bd, k, n0, f0, st, ns, ws, false) by { thm_drop_glue(w, bd, k, d, to, j, cb, n0, f0, st, ns, fs, pl, cs, zs, z, ws[0]); }
}

/// The glue begins.
fn drops(a: &Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, pl: &SPl, to: usize, j: usize) -> (o: Option<Vec<Mw>>)
    requires cx_ok(*c), facts_in(a.ns@, fs@), st_in(a.ns@, *st), pl_in(a.ns@, *pl), j < c.m.insts@.len(),
    ensures o matches Some(ws) ==> mws_in(a.ns@, ws@) && one_drop(*c.m, j, a.ns@, fs@, *st, *pl, to, ws@),
{
    hide(locals_fit);
    hide(sizes_of);
    hide(called);
    hide(st_like);
    hide(cks_in);
    hide(cks_ok);
    hide(raw_param);
    hide(ctmir::sem_eff_run::panics);
    hide(ctmir::sem_eff_leaf::leaf_of);
    let b = body_of(c, j)?;
    if !x_raw_param(c, b, pl.meta.is_some()) { return None; }
    let zs = sizes(c, b)?;
    let v = glue_arg(pl);
    let ghost v0 = v;
    let mut cs: Vec<Vec<Ck>> = Vec::new();
    cs.push(v.cs);
    let ghost cs0 = cs@;
    proof {
        assert(cks_in(a.ns@, cs0[0]@)) by { assert(pl_in(a.ns@, *pl)); }
        assert(aims(*pl, cs0[0]@)) by {
            reveal(aims);
            assert forall|w: Vw, ns: Seq<Node>, q: Rho, x: Pl, k: nat| #[trigger] pl_ok(w, ns, q, *pl, x) && pl_fits(x) implies cks_ok(w, ns, q, cs0[0]@, (#[trigger] glue_tgt(k, x)).vs[0].bs) by { assert(sv_ok(w, ns, q, v0, glue_tgt(k, x).vs[0])); }
        }
    }
    let z = st_copy(st);
    let ghost z0 = z;
    let r = push_call(z, j, cs, &zs, None, Some(to))?;
    if !few(&r) { return None; }
    let y = Mw { facts: crate::tv_seg::facts_clone(fs), st: r };
    let ghost y0 = y;
    let mut ws: Vec<Mw> = Vec::new();
    ws.push(y);
    proof {
        lemma_like_in(a.ns@, *st, z0);
        lemma_called_in(a.ns@, z0, j, cs0, zs@, None, Some(to), r);
        assert(ws@[0] == y0);
        assert(steps_drop(*c.m, j, *b, a.ns@, fs@, *st, *pl, to, cs0, zs@, z0, ws@[0]));
    }
    Some(ws)
}

} // verus!
