//! **`Drop` on terms** (docs/x86/calls.md §2.1): the place, then nothing, where the type has no glue, or the glue's activation. The glue takes a `&mut T`, and MIR gives it the
//! bytes of the place's address: null or misaligned, the call is undefined.
use crate::ef_branch::straight;
#[cfg(verus_keep_ghost)]
use crate::ef_branch::{open_to, Br};
use crate::ef_callee::*;
use crate::ef_end::*;
use crate::ef_end_call::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{call_bytes, locals_fit};
use crate::ef_inline::*;
#[cfg(verus_keep_ghost)]
use crate::ef_rvp::{addr_bs, counted, pl_fits};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{block_of, place_at, place_goes};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{args_ok, sizes_of};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Body, Mutability, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_enc_pv};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::place;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::normal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, call, drop, enter, panics, param_bytes, params, rust_call, stop, term};
use ctmir::sem_eff_okx::x_rust_call;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{al_of, norm_ptr, tnorm, wide};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_al_of, x_rigid, x_wide, Cx as Dump};
use vstd::prelude::*;

verus! {

pub open spec fn is_drop(k: TerminatorKind, d: Place, to: usize) -> bool { k matches TerminatorKind::Drop { place, target, .. } && place == d && target == to }

/// The glue with the body `b` takes a `&mut t`, of two words if `big`.
pub open spec fn takes(m: MirCrate, j: usize, b: Body, t: Ty, big: bool) -> bool {
    &&& j < m.insts@.len() && !rust_call(m.insts@[j as int]) && b.spread_arg is None && b.arg_count == 1 && b.locals@.len() > 1
    &&& ({ let r = b.locals@[1].ty; rigid(m, r) matches Some(RigidTy::Ref(_, p, _)) && p == t && al_of(m, p) is Some && wide(m, r) == Some(big) })
}

fn x_takes(c: &Dump, j: usize, b: &Body, t: Ty, big: bool) -> (r: bool)
    requires cx_ok(*c), j < c.m.insts@.len(),
    ensures r ==> takes(*c.m, j, *b, t, big),
{
    if x_rust_call(&c.m.insts[j]) || b.spread_arg.is_some() || b.arg_count != 1 || b.locals.len() <= 1 { return false; }
    let r = b.locals[1].ty;
    let ok = match x_rigid(c, r) { Some(RigidTy::Ref(_, p, _)) => *p == t, _ => false };
    ok && x_al_of(c, t).is_some() && match x_wide(c, r) { Some(w) => w == big, None => false }
}

/// The address of a place is a value of the reference's type, or none.
proof fn lemma_addr_norm(m: MirCrate, j: usize, b: Body, x: Pl)
    requires takes(m, j, b, x.ty, x.meta is Some), pl_fits(x), counted(m, x),
    ensures ({ let (r, bs) = (b.locals@[1].ty, addr_bs(x)); normal(m, r, bs) || (tnorm(m, r, bs) matches Err(e) && e is Ub) && ctmir::sem_eff_ty::szal(m, r)->Some_0.0 == bs.len() }),
{
    hide(rigid);
    let (r, bs) = (b.locals@[1].ty, addr_bs(x));
    reveal_with_fuel(cap, 9);
    assert(cap(8) == 0x1_0000_0000_0000_0000);
    lemma_enc_pv(x.p);
    if let Some(d) = x.meta {
        lemma_enc_pv(d);
        assert(part(bs, 0, 8) =~= enc_pv(x.p) && part(bs, 8, 8) =~= enc_pv(d));
    } else { assert(part(bs, 0, 8) =~= enc_pv(x.p)); }
    assert(norm_ptr(m, r, bs) == Ok::<Seq<AB>, Er>(bs) || (norm_ptr(m, r, bs) matches Err(e) && e is Ub));
    assert(tfuel(m) > 0);
    assert(ctmir::sem_eff_ty::prim(m, r) is None);
    assert(tnorm(m, r, bs) == norm_ptr(m, r, bs));
}

/// The parameter's bytes do not depend on the type that the argument is said to have.
proof fn lemma_one_param(m: MirCrate, b: Body, t: Ty, r: Ty, bs: Seq<AB>)
    requires b.spread_arg is None,
    ensures call_bytes(m, b, seq![EV { ty: t, bs }]) == call_bytes(m, b, seq![EV { ty: r, bs }]),
{
    hide(tnorm);
    let (x, y) = (seq![EV { ty: t, bs }], seq![EV { ty: r, bs }]);
    assert(x.len() == 1 && y.len() == 1);
    reveal_with_fuel(param_bytes, 2);
    assert(param_bytes(m, b, x, 1) == param_bytes(m, b, y, 1));
}

/// A call of the glue on an address that is no reference is undefined.
proof fn lemma_glue_ub(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, j: usize, b: Body, x: Pl, k: nat, r: Er)
    requires
        takes(m, j, b, x.ty, x.meta is Some), plain(m, j as nat, b), !e.strict, tnorm(m, b.locals@[1].ty, addr_bs(x)) == Err::<Seq<AB>, Er>(r),
        ctmir::sem_eff_ty::szal(m, b.locals@[1].ty)->Some_0.0 == addr_bs(x).len(),
    ensures call(m, e, c, mem, fr, glue_tgt(j as nat, x), None, Some(k)) == stop(c, r),
{
    hide(tnorm);
    hide(panics);
    hide(leaf_of);
    let vs = glue_tgt(j as nat, x).vs;
    assert(vs.len() == 1 && vs[0].bs == addr_bs(x));
    reveal_with_fuel(param_bytes, 2);
    assert(param_bytes(m, b, vs, 1) == Err::<Seq<Seq<AB>>, Er>(r));
    assert(enter(m, e, mem, j as nat, b, vs, None, Some(k)) == Err::<(Mem, EFr), Er>(r));
}

/// A drop at the type `t` does nothing.
pub open spec fn skips(m: MirCrate, t: Ty) -> bool { forall|e: EEnv, c0: Cfg, mem: Mem, fr: EFr, x: Pl, k: nat| x.ty == t ==> #[trigger] drop(m, e, c0, mem, fr, x, k) == at(c0, mem, fr, k) }

/// A drop at the type `t` calls `insts[j]`.
pub open spec fn glues(m: MirCrate, t: Ty, j: usize) -> bool {
    forall|e: EEnv, c0: Cfg, mem: Mem, fr: EFr, x: Pl, k: nat| x.ty == t ==> #[trigger] drop(m, e, c0, mem, fr, x, k) == call(m, e, c0, mem, fr, glue_tgt(j as nat, x), None, Some(k))
}

/// Under `ch` the terminator ends in `o`.
pub open spec fn ends(w: Side, bd: Body, k: TerminatorKind, p: Pt, ch: Ch, o: St) -> bool { forall|e: EEnv| #[trigger] under(w, e, ch) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == o }

proof fn lemma_term_drop(m: MirCrate, e: EEnv, c: Cfg, bd: Body, k: TerminatorKind, d: Place, to: usize)
    requires is_drop(k, d, to),
    ensures term(m, e, c, bd, c.mem, c.stk.last(), k) == match place(m, e, bd, c.mem, c.stk.last(), d) { Ok(x) => drop(m, e, c, c.mem, c.stk.last(), x, to as nat), Err(r) => stop(c, r) },
{
    hide(drop);
    hide(place);
    hide(stop);
    hide(at);
    hide(call);
    hide(ctmir::sem_eff_run::ret);
    hide(ctmir::sem_eff_run::target_of);
    hide(ctmir::sem_eff_ev::oper);
    hide(ctmir::sem_eff_ev::opers);
    if let TerminatorKind::Drop { place: p, target, .. } = k { assert(p == d && target == to); }
}

proof fn lemma_drop_err(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, p: Pt, ch: Ch, r: Er)
    requires is_drop(k, d, to), forall|e: EEnv| #[trigger] under(w, e, ch) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == Err::<Pl, Er>(r),
    ensures ends(w, bd, k, p, ch, stop(p.c, r)),
{
    hide(is_drop);
    hide(drop);
    hide(term);
    hide(place);
    hide(under);
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r) by { lemma_term_drop(w.m, e, p.c, bd, k, d, to); }
}

proof fn lemma_drop_skips(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, p: Pt, ch: Ch, x: Pl)
    requires is_drop(k, d, to), skips(w.m, x.ty), forall|e: EEnv| #[trigger] under(w, e, ch) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == Ok::<Pl, Er>(x),
    ensures ends(w, bd, k, p, ch, at(p.c, p.c.mem, p.c.stk.last(), to as nat)),
{
    hide(is_drop);
    hide(drop);
    hide(term);
    hide(at);
    hide(place);
    hide(under);
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == at(p.c, p.c.mem, p.c.stk.last(), to as nat) by { lemma_term_drop(w.m, e, p.c, bd, k, d, to); }
}

proof fn lemma_drop_calls(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, p: Pt, ch: Ch, x: Pl, j: usize)
    requires is_drop(k, d, to), glues(w.m, x.ty, j), forall|e: EEnv| #[trigger] under(w, e, ch) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == Ok::<Pl, Er>(x),
    ensures forall|e: EEnv| #[trigger] under(w, e, ch) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == call(w.m, e, p.c, p.c.mem, p.c.stk.last(), glue_tgt(j as nat, x), None, Some(to as nat)),
{
    hide(is_drop);
    hide(drop);
    hide(term);
    hide(call);
    hide(place);
    hide(under);
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == call(w.m, e, p.c, p.c.mem, p.c.stk.last(), glue_tgt(j as nat, x), None, Some(to as nat)) by {
        lemma_term_drop(w.m, e, p.c, bd, k, d, to);
    }
}

/// **A drop that does nothing.**
proof fn thm_drop_skip(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n: Seq<Node>, fs: Seq<Fact>, pl: SPl, rs: Seq<Br>, ws: Seq<Mw>)
    requires is_drop(k, d, to), place_goes(w, bd, d, n0, f0, st, n, fs, pl), forall|q: Rho| #[trigger] open_to(n, q, rs, to as nat), ways_are(fs, st, rs, ws), skips(w.m, pl.ty),
    ensures term_goes(w, bd, k, n0, f0, st, n, ws, false),
{
    hide(mir_ok);
    hide(is_drop);
    hide(skips);
    hide(leaves);
    hide(place_at);
    hide(ways_are);
    hide(roomy);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n, ws, false, b, p, ch1, o) by {
        reveal(place_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n, fs, st, pl, b, v, p, ch1, o);
        assert(open_to(n, b.q, rs, to as nat));
        lemma_skip_at(w, bd, k, d, to, st, n, fs, pl, rs, ws, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_skip_at(w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, st: SSt, n: Seq<Node>, fs: Seq<Fact>, pl: SPl, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Pl, Er>)
    requires is_drop(k, d, to), place_at(w, bd, d, n, fs, st, pl, b, v, p, ch1, o), open_to(n, b.q, rs, to as nat), ways_are(fs, st, rs, ws), skips(w.m, pl.ty),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, n, ws, false, b, p, c, r),
{
    hide(mir_ok);
    hide(is_drop);
    hide(skips);
    hide(term);
    hide(place);
    hide(under);
    hide(ways_are);
    hide(open_to);
    hide(ch_le);
    match o {
        Err(r) => { lemma_drop_err(w, bd, k, d, to, p, ch1, r); assert(leaves(w, bd, k, n, ws, false, b, p, ch1, stop(p.c, r))); },
        Ok(x) => {
            lemma_drop_skips(w, bd, k, d, to, p, ch1, x);
            lemma_way(w, n, fs, st, rs, ws, b, v, p, ch1, to as nat);
            assert(leaves(w, bd, k, n, ws, false, b, p, ch1, at(p.c, p.c.mem, p.c.stk.last(), to as nat)));
        },
    }
}

/// The glue's argument at the type of the parameter.
pub open spec fn arg_of(b: Body, sv: SV, z: SV) -> bool { z.ty == b.locals@[1].ty && z.cs@ == sv.cs@ }

/// `ys` describes the glue's argument.
pub open spec fn holds_glue(pl: SPl, sv: SV) -> bool {
    forall|v: Vw, ns: Seq<Node>, q: Rho, x: Pl, j: nat| #[trigger] pl_ok(v, ns, q, pl, x) && pl_fits(x) ==> sv_ok(v, ns, q, sv, #[trigger] glue_tgt(j, x).vs[0])
}

proof fn lemma_glue_go(
    w: Side, bd: Body, k: TerminatorKind, to: usize, j: usize, gb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, pl: SPl, sv: SV, zv: SV, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, x: Pl,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), takes(w.m, j, gb, pl.ty, pl.meta is Some), holds_glue(pl, sv), arg_of(gb, sv, zv), roomy(b),
        steps_in(w.m, j, gb, a1.ns@, f1, st, seq![zv], None, Some(to), a2.ns@, cs, zs, z, y), ch_le(p.ch, ch1),
        facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, Pt { ch: ch1, ..p }), pl_ok(v, a1.ns@, b.q, pl, x), pl_fits(x), counted(w.m, x),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == call(w.m, e, p.c, p.c.mem, p.c.stk.last(), glue_tgt(j as nat, x), None, Some(to as nat)),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    hide(call);
    hide(under);
    hide(roomy);
    hide(ch_le);
    hide(steps_in);
    hide(pl_ok);
    hide(call_at);
    hide(runs_body);
    hide(leaves);
    hide(takes);
    hide(tnorm);
    let (r, bs) = (gb.locals@[1].ty, addr_bs(x));
    assert(x.ty == pl.ty && (x.meta is Some) == (pl.meta is Some)) by { reveal(pl_ok); }
    lemma_addr_norm(w.m, j, gb, x);
    assert(plain(w.m, j as nat, gb)) by { reveal(steps_in); }
    if !normal(w.m, r, bs) {
        let er = tnorm(w.m, r, bs)->Err_0;
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, er) by {
            assert(!e.strict) by { reveal(under); }
            lemma_glue_ub(w.m, e, p.c, p.c.mem, p.c.stk.last(), j, gb, x, to as nat, er);
        }
        lemma_undef(w, bd, k, a2.ns@, y, b, p, ch1, er);
    } else {
        let p1 = Pt { ch: ch1, ..p };
        lemma_glue_runs(w, to, j, gb, st, a1, f1, pl, sv, zv, a2, cs, zs, z, y, b, v, p1, x);
        thm_call_at(w, gb, glue_tgt(j as nat, x), None, Some(to as nat), a2.ns@, z, y.st, b, v, p1, j, cs, zs, None, Some(to));
        let (ch2, o) = choose|c: Ch, o: St| #[trigger] call_at(w, glue_tgt(j as nat, x), None, Some(to as nat), a2.ns@, y.st, b, p1, c, o);
        assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == o by { reveal(call_at); lemma_under(w, e, ch1, ch2); }
        lemma_came(w, bd, k, glue_tgt(j as nat, x), None, Some(to as nat), a2.ns@, y, b, p, ch1, ch2, o);
    }
}

/// The glue's body runs on the address.
proof fn lemma_glue_runs(
    w: Side, to: usize, j: usize, gb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, pl: SPl, sv: SV, zv: SV, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, x: Pl,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), takes(w.m, j, gb, pl.ty, pl.meta is Some), holds_glue(pl, sv), arg_of(gb, sv, zv),
        steps_in(w.m, j, gb, a1.ns@, f1, st, seq![zv], None, Some(to), a2.ns@, cs, zs, z, y),
        facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, p), pl_ok(v, a1.ns@, b.q, pl, x), pl_fits(x), normal(w.m, gb.locals@[1].ty, addr_bs(x)),
    ensures
        mir_ok(a2.ns@, z, b, v, p), facts_ok(a2.ns@, b.q, y.facts@),
        runs_body(w.m, gb, glue_tgt(j as nat, x), None, Some(to as nat), a2.ns@, z, y.st, b.q, v, j, cs, zs, None, Some(to)),
{
    hide(mir_ok);
    hide(plain);
    hide(locals_fit);
    hide(sizes_of);
    hide(crate::ef_term::called);
    hide(passes);
    hide(st_like);
    hide(tnorm);
    hide(args_ok);
    hide(call_bytes);
    hide(cks_ok);
    let xs = seq![EV { ty: gb.locals@[1].ty, bs: addr_bs(x) }];
    let vs = glue_tgt(j as nat, x).vs;
    assert(sv_ok(v, a1.ns@, b.q, sv, vs[0]));
    assert(svs_ok(v, a1.ns@, b.q, seq![zv], xs));
    assert(normals(w.m, xs));
    lemma_landed(w.m, j, gb, a1.ns@, seq![zv], a2.ns@, cs, v, b.q, xs);
    lemma_one_param(w.m, gb, x.ty, gb.locals@[1].ty, addr_bs(x));
    assert(vs =~= seq![EV { ty: x.ty, bs: addr_bs(x) }]);
    lemma_facts_ext(a1, a2, f1);
    lemma_mir_ext(a1, a2, st, b, v, p);
    lemma_mir_like(a2.ns@, st, z, b, v, p);
}

/// **A drop that calls the glue.**
proof fn thm_drop_glue(
    w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, n0: Seq<Node>, f0: Seq<Fact>, j: usize, gb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, pl: SPl, sv: SV, zv: SV, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw,
)
    requires
        is_drop(k, d, to), place_goes(w, bd, d, n0, f0, st, a1.ns@, f1, pl),
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), takes(w.m, j, gb, pl.ty, pl.meta is Some), holds_glue(pl, sv), arg_of(gb, sv, zv),
        steps_in(w.m, j, gb, a1.ns@, f1, st, seq![zv], None, Some(to), a2.ns@, cs, zs, z, y),
        glues(w.m, pl.ty, j),
    ensures term_goes(w, bd, k, n0, f0, st, a2.ns@, seq![y], false),
{
    hide(mir_ok);
    hide(is_drop);
    hide(glues);
    hide(place_at);
    hide(steps_in);
    hide(takes);
    hide(holds_glue);
    hide(roomy);
    hide(leaves);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, ch1, o) by {
        reveal(place_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, a1.ns@, f1, st, pl, b, v, p, ch1, o);
        lemma_glue_at(w, bd, k, d, to, j, gb, st, a1, f1, pl, sv, zv, a2, cs, zs, z, y, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_glue_at(
    w: Side, bd: Body, k: TerminatorKind, d: Place, to: usize, j: usize, gb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, pl: SPl, sv: SV, zv: SV, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Pl, Er>,
)
    requires
        is_drop(k, d, to), place_at(w, bd, d, a1.ns@, f1, st, pl, b, v, p, ch1, o), roomy(b),
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), takes(w.m, j, gb, pl.ty, pl.meta is Some), holds_glue(pl, sv), arg_of(gb, sv, zv),
        steps_in(w.m, j, gb, a1.ns@, f1, st, seq![zv], None, Some(to), a2.ns@, cs, zs, z, y), glues(w.m, pl.ty, j),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(is_drop);
    hide(glues);
    hide(term);
    hide(call);
    hide(place);
    hide(under);
    hide(steps_in);
    hide(takes);
    hide(holds_glue);
    hide(roomy);
    hide(leaves);
    hide(ch_le);
    match o {
        Err(r) => { lemma_drop_err(w, bd, k, d, to, p, ch1, r); lemma_undef(w, bd, k, a2.ns@, y, b, p, ch1, r); },
        Ok(x) => {
            assert(x.ty == pl.ty);
            lemma_drop_calls(w, bd, k, d, to, p, ch1, x, j);
            lemma_glue_go(w, bd, k, to, j, gb, st, a1, f1, pl, sv, zv, a2, cs, zs, z, y, b, v, p, ch1, x);
        },
    }
}

/// **The ways of a drop** of the place `pl`.
pub fn end_drop(a: &mut Arena, c: &Dump, ts: &Vec<Spot>, fs: &Vec<Fact>, st: &SSt, pl: &SPl, to: usize) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), cx_ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), pl_in(old(a).ns@, *pl),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
            w.m == *c.m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, *st, old(a).ns@, fs@, *pl) ==> term_goes(w, bd, k, n0, f0, *st, final(a).ns@, ws@, false),
{
    hide(call);
    hide(drop);
    hide(fit);
    hide(steps_in);
    hide(takes);
    let ghost a1 = *a;
    proof { crate::tv_mt::lemma_ext_refl(a1); }
    match drop_to(c, pl.ty)? {
        To::Skip => {
            let rs = straight(to);
            let ws = ways(a, fs, st, &rs)?;
            proof {
                assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
                    w.m == *c.m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, *st, a1.ns@, fs@, *pl) implies term_goes(w, bd, k, n0, f0, *st, a.ns@, ws@, false) by {
                    thm_drop_skip(w, bd, k, d, to, n0, f0, *st, a1.ns@, fs@, *pl, rs@, ws@);
                }
            }
            Some(ws)
        },
        To::Glue(j) => {
            let gb = body_of(c, j)?;
            if !x_takes(c, j, gb, pl.ty, pl.meta.is_some()) { return None; }
            let sv = glue_arg(pl);
            let ghost sv0 = sv;
            assert(gb.locals@.len() > 1) by { reveal(takes); }
            let zv = SV { ty: gb.locals[1].ty, cs: sv.cs };
            let ghost zv0 = zv;
            let mut vs: Vec<SV> = Vec::new();
            vs.push(zv);
            assert(vs@ =~= seq![zv0]);
            let ws = enters(a, c, ts, fs, st, vs, None, Some(to), j)?;
            proof {
                let (b2, cs, zs, z) = choose|b2: Body, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, z: SSt| #[trigger] steps_in(*c.m, j, b2, a1.ns@, fs@, *st, seq![zv0], None, Some(to), a.ns@, cs, zs, z, ws@[0]);
                assert(b2 == *gb) by { reveal(steps_in); }
                assert(ws@ =~= seq![ws@[0]]);
                assert forall|w: Side, bd: Body, k: TerminatorKind, d: Place, n0: Seq<Node>, f0: Seq<Fact>|
                    w.m == *c.m && #[trigger] is_drop(k, d, to) && #[trigger] place_goes(w, bd, d, n0, f0, *st, a1.ns@, fs@, *pl) implies term_goes(w, bd, k, n0, f0, *st, a.ns@, ws@, false) by {
                    thm_drop_glue(w, bd, k, d, to, n0, f0, j, b2, *st, a1, fs@, *pl, sv0, zv0, *a, cs, zs, z, ws@[0]);
                }
            }
            Some(ws)
        },
    }
}

} // verus!
