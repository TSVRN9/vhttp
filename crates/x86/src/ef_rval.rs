//! **Rvalues of a step, on terms** (docs/x86/bytes.md §2, stage E3). `vals_rv` has the arm of `sem_eff_ev::rval` for the values of the operands (`ef_rv`, `ef_agg`), and
//! `thm_rval_vals` makes of it a claim about a step of MIR (`rval_goes`), given those of the operands (`ef_end::oper_goes`).
use crate::ef_agg::*;
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_rv::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{opers_at, opers_goes};
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
use crate::tv_term::*;
use ctmir::json::bytes_eq;
use ctmir::json::Json;
use ctmir::mir::{BinOp, Body, CastKind, MirCrate, Operand, Rvalue, Ty, TyConst, UnOp};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{enc, EEnv, EFr, Er, Mem};
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{arr_len, elem, szal};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use vstd::prelude::*;

verus! {

/// The operands of an rvalue that reads no place of its own.
pub open spec fn args(rv: Rvalue) -> Option<Seq<Operand>> {
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(_), _) => Some(seq![]),
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => Some(seq![x]),
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => Some(seq![x, y]),
        Rvalue::Aggregate(_, xs) => Some(xs@),
        _ => None,
    }
}

/// `rval` of the operands' values.
pub open spec fn rval_of(m: MirCrate, e: EEnv, mem: Mem, rv: Rvalue, xs: Seq<EV>, dt: Ty) -> Result<Seq<AB>, Er> {
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(j), _) => if j matches Json::Str(s) && s@ == b"UbChecks"@ { Ok(enc(0, 1, None)) } else { Err(Er::Unsup) },
        Rvalue::Use(_, _) => same(Ok(xs[0]), dt),
        Rvalue::BinaryOp(op, _, _) => rbin(m, mem, op, xs[0], xs[1], dt),
        Rvalue::CheckedBinaryOp(op, _, _) => rchecked(m, op, xs[0], xs[1], dt),
        Rvalue::UnaryOp(op, _) => runary(m, op, xs[0], dt),
        Rvalue::Cast(ck, _, to) => if to != dt { Err(Er::Unsup) } else { rcast(m, e, ck, xs[0], to) },
        Rvalue::Aggregate(ak, _) => ragg(m, ak, xs, dt),
        Rvalue::Repeat(_, k) => repeat_of(m, xs[0], k, dt),
        _ => Err(Er::Unsup),
    }
}

/// One operand, and two.
proof fn lemma_opers_two(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand, y: Operand)
    ensures
        opers(m, e, b, mem, fr, seq![x], 1) == (match oper(m, e, b, mem, fr, x) { Ok(u) => Ok(seq![u]), Err(r) => Err(r) }),
        opers(m, e, b, mem, fr, seq![x, y], 2) == (match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { (Ok(u), Ok(w)) => Ok(seq![u, w]), (Err(r), _) => Err(r), (_, Err(r)) => Err(r) }),
{
    hide(oper);
    reveal_with_fuel(opers, 3);
    let nil = Seq::<EV>::empty();
    if let Ok(u) = oper(m, e, b, mem, fr, x) {
        assert(nil.push(u) =~= seq![u]);
        if let Ok(w) = oper(m, e, b, mem, fr, y) { assert(nil.push(u).push(w) =~= seq![u, w]); }
    }
}

/// `rval` is `rval_of` of the operands' values.
pub open spec fn as_vals(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty) -> bool {
    let ds = args(rv)->Some_0;
    match opers(m, e, b, mem, fr, ds, ds.len()) { Ok(xs) => rval(m, e, b, mem, fr, rv, dt) == rval_of(m, e, mem, rv, xs, dt), Err(r) => rval(m, e, b, mem, fr, rv, dt) == Err::<Seq<AB>, Er>(r) }
}

proof fn lemma_rval_repeat(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand, k: TyConst, dt: Ty)
    ensures rval(m, e, b, mem, fr, Rvalue::Repeat(x, k), dt) == (match oper(m, e, b, mem, fr, x) { Ok(v) => repeat_of(m, v, k, dt), Err(r) => Err(r) }),
{
    hide(oper);
    hide(place);
    hide(szal);
    hide(elem);
    hide(arr_len);
    if let Ok(v) = oper(m, e, b, mem, fr, x) {
        if let Ok(y) = repeat_of(m, v, k, dt) { assert(rval(m, e, b, mem, fr, Rvalue::Repeat(x, k), dt)->Ok_0 =~= y); }
    }
}

proof fn lemma_rval_two(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures
        rval(m, e, b, mem, fr, Rvalue::BinaryOp(op, x, y), dt) == (match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { (Ok(u), Ok(w)) => rbin(m, mem, op, u, w, dt), (Err(r), _) => Err(r), (_, Err(r)) => Err(r) }),
        rval(m, e, b, mem, fr, Rvalue::CheckedBinaryOp(op, x, y), dt) == (match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { (Ok(u), Ok(w)) => rchecked(m, op, u, w, dt), (Err(r), _) => Err(r), (_, Err(r)) => Err(r) }),
{
    hide(oper);
    hide(place);
    hide(rbin);
    hide(rchecked);
}

pub proof fn lemma_rval_one(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand, j: Json, op: UnOp, ck: CastKind, dt: Ty)
    requires !e.strict,
    ensures
        rval(m, e, b, mem, fr, Rvalue::UnaryOp(op, x), dt) == (match oper(m, e, b, mem, fr, x) { Ok(v) => runary(m, op, v, dt), Err(r) => Err(r) }),
        rval(m, e, b, mem, fr, Rvalue::Cast(ck, x, dt), dt) == (match oper(m, e, b, mem, fr, x) { Ok(v) => rcast(m, e, ck, v, dt), Err(r) => Err(r) }),
        !(x is RuntimeChecks) ==> rval(m, e, b, mem, fr, Rvalue::Use(x, j), dt) == same(oper(m, e, b, mem, fr, x), dt),
{
    hide(oper);
    hide(place);
    hide(runary);
    hide(rcast);
}

proof fn lemma_rval_rest(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is Aggregate || rv is Use && rv->Use_0 is RuntimeChecks,
    ensures as_vals(m, e, b, mem, fr, rv, dt),
{
    hide(oper);
    hide(place);
    hide(ragg);
}

/// `strict` asks more (`sem_eff_strict`).
pub proof fn lemma_rval_of(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires !e.strict, args(rv) is Some, rv matches Rvalue::Cast(_, _, to) ==> to == dt,
    ensures as_vals(m, e, b, mem, fr, rv, dt),
{
    hide(oper);
    hide(opers);
    hide(rval);
    hide(place);
    hide(repeat_of);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(rbin);
    hide(rchecked);
    match rv {
        Rvalue::Aggregate(_, _) | Rvalue::Use(Operand::RuntimeChecks(_), _) => lemma_rval_rest(m, e, b, mem, fr, rv, dt),
        Rvalue::Repeat(x, k) => { lemma_rval_repeat(m, e, b, mem, fr, x, k, dt); lemma_opers_two(m, e, b, mem, fr, x, x); },
        Rvalue::BinaryOp(op, x, y) | Rvalue::CheckedBinaryOp(op, x, y) => { lemma_rval_two(m, e, b, mem, fr, op, x, y, dt); lemma_opers_two(m, e, b, mem, fr, x, y); },
        Rvalue::Use(x, j) => { lemma_rval_one(m, e, b, mem, fr, x, j, UnOp::Not, CastKind::IntToInt, dt); lemma_opers_two(m, e, b, mem, fr, x, x); },
        Rvalue::UnaryOp(op, x) => { lemma_rval_one(m, e, b, mem, fr, x, Json::Null, op, CastKind::IntToInt, dt); lemma_opers_two(m, e, b, mem, fr, x, x); },
        Rvalue::Cast(ck, x, _) => { lemma_rval_one(m, e, b, mem, fr, x, Json::Null, UnOp::Not, ck, dt); lemma_opers_two(m, e, b, mem, fr, x, x); },
        _ => {},
    }
}

/// Of the environment only where functions and globals are matters.
proof fn lemma_rval_env(m: MirCrate, e: EEnv, e2: EEnv, mem: Mem, rv: Rvalue, xs: Seq<EV>, dt: Ty)
    requires e.func == e2.func, e.glob == e2.glob, e.cmp == e2.cmp,
    ensures rval_of(m, e, mem, rv, xs, dt) == rval_of(m, e2, mem, rv, xs, dt),
{
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(ragg);
    hide(repeat_of);
}

/// The operand of a `Transmute` that was read from a place is what a typed copy makes.
pub open spec fn read_ok(m: MirCrate, rv: Rvalue, xs: Seq<EV>) -> bool {
    &&& rv matches Rvalue::Cast(CastKind::Transmute, d, _) ==> (d is Copy || d is Move) ==> xs.len() == 1 && ctmir::sem_eff_whole8::came(m, xs[0])
    &&& rv matches Rvalue::BinaryOp(BinOp::Offset, d, e) ==> xs.len() == 2 && (reads(d) ==> crate::ef_off::was(m, xs[0])) && (reads(e) ==> crate::ef_off::was(m, xs[1]))
}

/// The operand's value is that of a typed copy or a constant.
pub open spec fn reads(d: Operand) -> bool { d is Copy || d is Move || d is Constant }

/// The memory that an `Offset` looks at is the one that the view is of.
pub open spec fn looks(v: Vw, mem: Mem, rv: Rvalue) -> bool { rv matches Rvalue::BinaryOp(BinOp::Offset, _, _) ==> mem == v.mem && crate::ef_place::sized(v) && crate::ef_frame::firm(mem) }

fn is_read(d: &Operand) -> (r: bool)
    ensures r == reads(*d),
{
    matches!(d, Operand::Copy(_) | Operand::Move(_) | Operand::Constant(_))
}

/// The arm of `rval` for the values `vs` of the operands.
pub fn vals_rv(a: &mut Arena, c: &Dump, copies: bool, rv: &Rvalue, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), copies ==> crate::ef_take::copies(*c.m, dt), svs_in(old(a).ns@, vs@), args(*rv) matches Some(ds) && ds.len() == vs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> (rv matches Rvalue::Cast(_, _, to) ==> to == dt) && cks_in(final(a).ns@, z@)
            && forall|v: Vw, q: Rho, e: EEnv, mem: Mem, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) && read_ok(*c.m, *rv, xs) && looks(v, mem, *rv) ==> done(#[trigger] rval_of(*c.m, e, mem, *rv, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(repeat_of);
    let ghost a0 = *a;
    proof { assert(forall|v: Vw, q: Rho, xs: Seq<EV>, i: int| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) && 0 <= i < vs@.len() ==> xs.len() == vs@.len() && sv_ok(v, a0.ns@, q, #[trigger] vs@[i], xs[i])); }
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(j), _) => {
            let ok = match j { Json::Str(s) => bytes_eq(s.as_slice(), b"UbChecks"), _ => false };
            if !ok { return None; }
            let t = konst(a, 0);
            let z = int_ck(1, t);
            proof {
                lemma_ext(a0, *a);
                assert forall|v: Vw, q: Rho| #[trigger] cks_ok(v, a.ns@, q, z@, enc(0, 1, None)) by { assert(val(a.ns@, q, t) == 0); assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, t) as nat, 1, None))); }
            }
            Some(z)
        },
        Rvalue::Use(_, _) => if vs[0].ty == dt { Some(copied(&vs[0].cs)) } else { None },
        Rvalue::BinaryOp(op, d, e) => match op {
            BinOp::Offset => if is_read(d) && is_read(e) { crate::ef_off::offset_rv(a, c, &vs[0], &vs[1], dt) } else { None },
            BinOp::Cmp => cmp_rv(a, c, &vs[0], &vs[1]), _ => bin_rv(a, c, op, &vs[0], &vs[1], dt),
        },
        Rvalue::CheckedBinaryOp(op, _, _) => checked_rv(a, c, op, &vs[0], &vs[1], dt),
        Rvalue::UnaryOp(op, _) => un_rv(a, c, op, &vs[0], dt),
        Rvalue::Cast(ck, d, to) => if *to == dt { cast_rv(a, c, copies && matches!(ck, CastKind::Transmute) && matches!(d, Operand::Copy(_) | Operand::Move(_)), ck, &vs[0], dt) } else { None },
        Rvalue::Aggregate(ak, _) => agg_rv(a, c, ak, vs, dt),
        Rvalue::Repeat(_, k) => repeat_rv(a, c, &vs[0], k, dt),
        _ => None,
    }
}

// ---- the claims ----

/// What an rvalue comes to from `p`: the bytes that `cs` describes.
pub open spec fn rval_at(w: Side, bd: Body, rv: Rvalue, dt: Ty, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, cs: Seq<Ck>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<AB>, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> rval(w.m, e, bd, p.c.mem, p.c.stk.last(), rv, dt) == o
    &&& match o { Ok(bs) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && cks_ok(v, n1, b.q, cs, bs), Err(r) => r is Ub }
}

/// **An rvalue on terms**, for a place of type `dt`.
#[verifier::opaque]
pub open spec fn rval_goes(w: Side, bd: Body, rv: Rvalue, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, cs: Seq<Ck>) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, dt, n1, f1, st, cs, b, v, p, ch1, o)
}

proof fn lemma_was_read(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, xs: Seq<EV>)
    requires args(rv) matches Some(ds) && opers(m, e, bd, mem, fr, ds, ds.len()) == Ok::<Seq<EV>, Er>(xs),
    ensures read_ok(m, rv, xs),
{
    hide(oper);
    hide(opers);
    hide(crate::ef_off::was);
    hide(ctmir::sem_eff_whole8::came);
    match rv {
        Rvalue::BinaryOp(BinOp::Offset, d, o) => { lemma_was_two(m, e, bd, mem, fr, d, o); },
        Rvalue::Cast(CastKind::Transmute, d, _) => { lemma_was_one(m, e, bd, mem, fr, d); },
        _ => {},
    }
}

proof fn lemma_was_one(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, d: Operand)
    ensures opers(m, e, bd, mem, fr, seq![d], 1) matches Ok(xs) ==> (d is Copy || d is Move) ==> xs.len() == 1 && ctmir::sem_eff_whole8::came(m, xs[0]),
{
    hide(place);
    lemma_opers_two(m, e, bd, mem, fr, d, d);
    match d {
        Operand::Copy(p) | Operand::Move(p) => { if let Ok(pl) = place(m, e, bd, mem, fr, p) { ctmir::sem_eff_whole8::thm_came(m, e, mem, pl); } },
        _ => {},
    }
}

proof fn lemma_was_two(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, d: Operand, o: Operand)
    ensures opers(m, e, bd, mem, fr, seq![d, o], 2) matches Ok(xs) ==> xs.len() == 2 && (reads(d) ==> crate::ef_off::was(m, xs[0])) && (reads(o) ==> crate::ef_off::was(m, xs[1])),
{
    hide(oper);
    hide(opers);
    hide(crate::ef_off::was);
    lemma_opers_two(m, e, bd, mem, fr, d, o);
    lemma_oper_was(m, e, bd, mem, fr, d);
    lemma_oper_was(m, e, bd, mem, fr, o);
}

proof fn lemma_oper_was(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, d: Operand)
    ensures oper(m, e, bd, mem, fr, d) matches Ok(x) ==> reads(d) ==> crate::ef_off::was(m, x),
{
    hide(place);
    if oper(m, e, bd, mem, fr, d) is Ok {
        match d {
            Operand::Copy(p) | Operand::Move(p) => { ctmir::sem_eff_whole8::thm_came(m, e, mem, place(m, e, bd, mem, fr, p)->Ok_0); },
            _ => {},
        }
    }
}

/// What a value of the rvalue shows of its operands (`ef_rv::no_over`, `ef_off::fits`, `ef_off::up`).
pub open spec fn shows(m: MirCrate, rv: Rvalue, dt: Ty, n1: Seq<Node>, svs: Seq<SV>, n2: Seq<Node>, fs: Seq<Fact>, more: Seq<Fact>) -> bool {
    forall|v: Vw, q: Rho, e: EEnv, mem: Mem, xs: Seq<EV>| #[trigger] svs_ok(v, n1, q, svs, xs) && (#[trigger] rval_of(m, e, mem, rv, xs, dt)) is Ok && read_ok(m, rv, xs) && looks(v, mem, rv) && facts_ok(n2, q, fs) ==> facts_ok(n2, q, more)
}

/// `shown` for a pointer that is moved.
fn shown_off(a: &mut Arena, c: &Dump, fs: Vec<Fact>, rv: &Rvalue, vs: &Vec<SV>, Ghost(dt): Ghost<Ty>) -> (r: Vec<Fact>)
    requires
        old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), vs@.len() == 2, forall|i: int| 0 <= i < vs@.len() ==> cks_in(old(a).ns@, (#[trigger] vs@[i]).cs@),
        *rv matches Rvalue::BinaryOp(BinOp::Offset, x, y) && reads(x) && reads(y),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), shows(*c.m, *rv, dt, old(a).ns@, vs@, final(a).ns@, fs@, r@),
{
    hide(cks_ok);
    hide(rbin);
    hide(crate::ef_off::was);
    hide(crate::ef_place::sized);
    let ghost a0 = *a;
    proof { assert(cks_in(a0.ns@, vs@[0].cs@) && cks_in(a0.ns@, vs@[1].cs@)); }
    let m1 = crate::ef_off::fits(a, c, &vs[0], &vs[1], Ghost(dt));
    let ghost a1 = *a;
    proof {
        assert forall|i: int| 0 <= i < vs@[0].cs@.len() implies ck_in(a1.ns@, #[trigger] vs@[0].cs@[i]) by { assert(ck_in(a0.ns@, vs@[0].cs@[i])); }
        assert forall|i: int| 0 <= i < vs@[1].cs@.len() implies ck_in(a1.ns@, #[trigger] vs@[1].cs@[i]) by { assert(ck_in(a0.ns@, vs@[1].cs@[i])); }
    }
    let m2 = crate::ef_off::up(a, c, &vs[0], &vs[1], Ghost(dt));
    proof {
        lemma_ext_trans(a0, a1, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
        crate::tv_cut::lemma_facts_ext(a1, *a, m1@);
    }
    let r1 = crate::tv_was::with_facts(a, fs, &m1);
    let r = crate::tv_was::with_facts(a, r1, &m2);
    proof {
        assert forall|v: Vw, q: Rho, e: EEnv, mem: Mem, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) && (#[trigger] rval_of(*c.m, e, mem, *rv, xs, dt)) is Ok && read_ok(*c.m, *rv, xs) && looks(v, mem, *rv) && facts_ok(a.ns@, q, fs@)
            implies facts_ok(a.ns@, q, r@) by {
            assert(sv_ok(v, a0.ns@, q, vs@[0], xs[0]) && sv_ok(v, a0.ns@, q, vs@[1], xs[1]));
            assert(rbin(*c.m, mem, BinOp::Offset, xs[0], xs[1], dt) is Ok);
            assert(facts_ok(a1.ns@, q, m1@));
            crate::ef_val::lemma_cks_ext(a0, a1, v, q, vs@[0].cs@, xs[0].bs);
            crate::ef_val::lemma_cks_ext(a0, a1, v, q, vs@[1].cs@, xs[1].bs);
            assert(sv_ok(v, a1.ns@, q, vs@[0], xs[0]) && sv_ok(v, a1.ns@, q, vs@[1], xs[1]));
            assert(facts_ok(a.ns@, q, m2@));
        }
    }
    r
}

/// `fs` with what a value of the rvalue shows.
pub fn shown(a: &mut Arena, c: &Dump, fs: Vec<Fact>, rv: &Rvalue, vs: &Vec<SV>, Ghost(dt): Ghost<Ty>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), args(*rv) matches Some(ds) && vs@.len() == ds.len(), forall|i: int| 0 <= i < vs@.len() ==> cks_in(old(a).ns@, (#[trigger] vs@[i]).cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), shows(*c.m, *rv, dt, old(a).ns@, vs@, final(a).ns@, fs@, r@),
{
    hide(cks_ok);
    hide(rbin);
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    if let Rvalue::BinaryOp(BinOp::Offset, x, y) = rv {
        if is_read(x) && is_read(y) { return shown_off(a, c, fs, rv, vs, Ghost(dt)); }
    }
    if let Rvalue::BinaryOp(op, _, _) = rv {
        proof { assert(cks_in(a0.ns@, vs@[0].cs@) && cks_in(a0.ns@, vs@[1].cs@)); }
        let more = if matches!(op, BinOp::Offset) { crate::ef_off::fits(a, c, &vs[0], &vs[1], Ghost(dt)) } else { no_over(a, c, op, &vs[0], &vs[1], Ghost(dt)) };
        proof { crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
        let r = crate::tv_was::with_facts(a, fs, &more);
        proof {
            assert forall|v: Vw, q: Rho, e: EEnv, mem: Mem, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) && (#[trigger] rval_of(*c.m, e, mem, *rv, xs, dt)) is Ok && facts_ok(a.ns@, q, fs@) implies facts_ok(a.ns@, q, r@) by {
                assert(sv_ok(v, a0.ns@, q, vs@[0], xs[0]) && sv_ok(v, a0.ns@, q, vs@[1], xs[1]));
                assert(rbin(*c.m, mem, *op, xs[0], xs[1], dt) is Ok);
            }
        }
        return r;
    }
    fs
}

/// **An rvalue of operands**: what `vals_rv` gives for the values that they have.
pub proof fn thm_rval_vals(w: Side, bd: Body, rv: Rvalue, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, cs: Seq<Ck>, a3: Arena, f2: Seq<Fact>)
    requires
        args(rv) matches Some(ds) && opers_goes(w, bd, ds, ds.len(), n0, f0, st, a1.ns@, f1, svs), ext(a1, a2), ext(a2, a3), st_in(a1.ns@, st), facts_in(a1.ns@, f1),
        cks_in(a2.ns@, cs), svs_in(a1.ns@, svs), rv matches Rvalue::Cast(_, _, to) ==> to == dt,
        forall|v: Vw, q: Rho, e: EEnv, mem: Mem, xs: Seq<EV>| #[trigger] svs_ok(v, a1.ns@, q, svs, xs) && read_ok(w.m, rv, xs) && looks(v, mem, rv) ==> done(#[trigger] rval_of(w.m, e, mem, rv, xs, dt), v, a2.ns@, q, cs),
        shows(w.m, rv, dt, a2.ns@, svs, a3.ns@, f1, f2),
    ensures rval_goes(w, bd, rv, dt, n0, f0, st, a3.ns@, f2, cs),
{
    hide(mir_ok);
    hide(rval);
    hide(rval_of);
    hide(cks_ok);
    hide(opers);
    reveal(opers_goes);
    reveal(rval_goes);
    let (n1, n2, n3, ds) = (a1.ns@, a2.ns@, a3.ns@, args(rv)->Some_0);
    lemma_ext_trans(a1, a2, a3);
    crate::tv_cut::lemma_facts_ext(a1, a3, f1);
    lemma_svs_ext(a1, a2, svs);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, dt, n3, f2, st, cs, b, v, p, ch1, o) by {
        let (ch1, u) = choose|ch1: Ch, u: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, ds.len(), n1, f1, st, svs, b, v, p, ch1, u);
        let (mem, fr, e1) = (p.c.mem, p.c.stk.last(), spot(w.fx, ch1, nums_of(ch1)));
        let o = match u { Ok(xs) => rval_of(w.m, e1, mem, rv, xs, dt), Err(r) => Err(r) };
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies rval(w.m, e, bd, mem, fr, rv, dt) == o by {
            lemma_rval_of(w.m, e, bd, mem, fr, rv, dt);
            if let Ok(xs) = u { lemma_rval_env(w.m, e, e1, mem, rv, xs, dt); }
        }
        if let Ok(xs) = u {
            crate::ef_take::lemma_under_env(w, ch1);
            assert(opers(w.m, e1, bd, mem, fr, ds, ds.len()) == u);
            lemma_was_read(w.m, e1, bd, mem, fr, rv, xs);
            crate::ef_path::lemma_whole_sized(n1, st, b, v, Pt { ch: ch1, ..p });
            assert(done(rval_of(w.m, e1, mem, rv, xs, dt), v, n2, b.q, cs));
            lemma_mir_ext(a1, a3, st, b, v, Pt { ch: ch1, ..p });
            if let Ok(bs) = o {
                assert(facts_ok(n3, b.q, f1));
                assert(facts_ok(n3, b.q, f2));
                lemma_cks_ext(a2, a3, v, b.q, cs, bs);
            }
        }
        assert(rval_at(w, bd, rv, dt, n3, f2, st, cs, b, v, p, ch1, o));
    }
}

} // verus!
