//! The forwarder check's symbolic run (`block`), and the proof that it tells what `sem`'s run does (`lemma_go`, `lemma_switch`,
//! `lemma_do`, `lemma_end`: one block). Nothing here is part of the claim: `fwd::behaves` names none of it.
use crate::fwd::*;
#[cfg(verus_keep_ghost)]
use crate::json::Json;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    alloc_mem, callee_of, const_val, dec, dfuel, eval_op, eval_ops, eval_place, eval_rv, exec_stmt, extend, find, find_from, ibytes, inst_idx,
    int_of, int_ty, load, no_prov, op_ty, place_ty, places, pres_val, proj_step, rd_int, read_place, rigid, rv_agg, rv_cast, rv_discr, rv_ref, rv_un, store,
    switch_step, PRes, Step,
};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{cast, get, read_at, with_locals, with_slots, write_at, Frame, Loc, Root, Val, PE};
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the symbolic state

/// The state: each local's value, how many calls were made, the lent locals, in the order of their first loan, those whose raw
/// address was taken, whether one of these is out of scope, and the local each call's result went to.
pub ghost struct St { pub l: Seq<Option<Term>>, pub n: nat, pub lent: Seq<usize>, pub raws: Seq<usize>, pub over: bool, pub rets: Seq<Option<usize>> }

/// The locals after call `n`, which may have written each of the first `k` lent.
pub open spec fn after(l: Seq<Option<Term>>, lent: Seq<usize>, k: nat, n: nat) -> Seq<Option<Term>>
    decreases k,
{
    if k == 0 || k > lent.len() { l } else { after(l, lent, (k - 1) as nat, n).update(lent[k - 1] as int, Some(Term::Kept((k - 1) as usize, n as usize))) }
}

/// Local `l` lent: its number among the lent, and the state.
pub open spec fn lend(s: St, l: usize) -> (usize, St) {
    match lent_at(s.lent, l, 0) {
        Some(q) => (q, s),
        None => (s.lent.len() as usize, St { lent: s.lent.push(l), ..s }),
    }
}

/// One step into `t`. `addr`: only the place's address is wanted, so an unknown reference may be followed, once.
pub open spec fn proj(t: Term, e: ProjectionElem, addr: bool) -> Option<Term> {
    match e {
        ProjectionElem::Deref => if far(t) { None } else {
            match t { Term::Ref(x) => Some(*x), _ => if addr { Some(Term::Star(Box::new(t))) } else { None } }
        },
        ProjectionElem::Field(i, _) => match t {
            Term::Tuple(ts) => nth(*ts, i as nat),
            Term::Adt(_, _, ts) => nth(*ts, i as nat),
            _ => Some(Term::Fld(Box::new(t), i)),
        },
        ProjectionElem::Downcast(v) => match t {
            Term::Adt(_, x, _) => if x == v { Some(t) } else { None },
            _ => Some(Term::As(Box::new(t), v)),
        },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => if from_end || offset > 0xffff_ffff { None } else {
            match t { Term::Array(ts) => nth(*ts, offset as usize as nat), _ => Some(Term::Elem(Box::new(t), offset as usize)) }
        },
        _ => None,
    }
}

pub open spec fn along(t: Term, ps: Seq<ProjectionElem>, k: nat, addr: bool) -> Option<Term>
    decreases ps.len() - k,
{
    if k >= ps.len() { Some(t) } else { match proj(t, ps[k as int], addr) { Some(u) => along(u, ps, k + 1, addr), None => None } }
}

pub open spec fn place(s: St, p: Place, addr: bool) -> Option<Term> {
    if p.local < s.l.len() { match s.l[p.local as int] { Some(t) => along(t, p.projection@, 0, addr), None => None } } else { None }
}

/// The value at `p`.
pub open spec fn read(s: St, p: Place) -> Option<Term> {
    match place(s, p, false) { Some(t) => if far(t) { None } else { Some(t) }, None => None }
}

pub open spec fn operand(m: MirCrate, s: St, o: Operand) -> Option<Term> {
    match o { Operand::Copy(p) => read(s, p), Operand::Move(p) => read(s, p), Operand::Constant(c) => konst(m, c.const_), _ => None }
}

/// The operands from `k` on.
pub open spec fn operands(m: MirCrate, s: St, os: Seq<Operand>, k: nat) -> Option<Terms>
    decreases os.len() - k,
{
    if k >= os.len() { Some(Terms::Nil) } else {
        match (operand(m, s, os[k as int]), operands(m, s, os, k + 1)) {
            (Some(t), Some(r)) => Some(Terms::Cons(Box::new(t), Box::new(r))),
            _ => None,
        }
    }
}

pub open spec fn write(s: St, l: usize, t: Term) -> Option<St> {
    if l < s.l.len() && !s.raws.contains(l) { Some(St { l: s.l.update(l as int, Some(t)), ..s }) } else { None }
}

/// What an aggregate of type `t` with fields `ts` is.
pub open spec fn gather(m: MirCrate, k: AggregateKind, ts: Terms, t: Ty) -> Option<Term> {
    match k {
        AggregateKind::Tuple => Some(Term::Tuple(Box::new(ts))),
        AggregateKind::Array(_) => Some(Term::Array(Box::new(ts))),
        AggregateKind::Adt(_, v, _, _, None) => match adt_idx(m, t) { Some(a) => Some(Term::Adt(a as usize, v, Box::new(ts))), None => None },
        _ => None,
    }
}

/// A borrow of `p`: `&` of any place; `&mut` of a whole local, which it lends, or of a place behind an unknown reference.
pub open spec fn borrow(s: St, k: BorrowKind, p: Place) -> Option<(St, Term)> {
    match place(s, p, true) {
        Some(x) => match k {
            BorrowKind::Shared => Some((s, Term::Ref(Box::new(x)))),
            BorrowKind::Mut { .. } => if p.projection@.len() == 0 { if s.lent.len() >= 1000 { None } else { Some((lend(s, p.local).1, Term::MutAt(lend(s, p.local).0, s.n as usize, Box::new(x)))) } }
                else if far(x) { Some((s, Term::Mut(Box::new(x)))) } else { None },
            _ => None,
        },
        None => None,
    }
}

/// A raw address of `p`, a whole local.
pub open spec fn raw(s: St, k: Json, p: Place) -> Option<(St, Term)> {
    let (q, s2) = lend(s, p.local);
    let s3 = St { raws: s.raws.push(p.local), ..s2 };
    match (read(s, p), k) {
        (Some(x), Json::Str(w)) => if p.projection@.len() != 0 || s.lent.len() >= 1000 { None }
            else if w@ == b"Const"@ { Some((s3, Term::RawAt(q, s.n as usize, Box::new(x)))) }
            else if w@ == b"Mut"@ { Some((s3, Term::RawMutAt(q, s.n as usize, Box::new(x)))) }
            else { None },
        _ => None,
    }
}

/// The value of `rv`, assigned to a local of type `t`, and the state its borrows leave.
pub open spec fn rvalue(m: MirCrate, b: Body, s: St, rv: Rvalue, t: Ty) -> Option<(St, Term)> {
    match rv {
        Rvalue::Use(o, _) => match operand(m, s, o) { Some(x) => Some((s, x)), None => None },
        Rvalue::CopyForDeref(p) => match read(s, p) { Some(x) => Some((s, x)), None => None },
        Rvalue::Cast(k, o, to) => if k matches CastKind::PointerCoercion(c) && c is Unsize && to_slice(m, op_ty(m, b, o), to) {
            match (operand(m, s, o), op_ty(m, b, o)) { (Some(x), Some(f)) => Some((s, Term::Cast(Box::new(x), f))), _ => None }
        } else if k is IntToInt {
            match (operand(m, s, o), op_ty(m, b, o)) {
                (Some(x), Some(f)) => match (int_ty(m, f), int_ty(m, to)) {
                    (Some(f), Some(t)) => Some((s, Term::Conv(Box::new(x), f, t))),
                    _ => None,
                },
                _ => None,
            }
        } else { None },
        Rvalue::Aggregate(k, os) => match operands(m, s, os@, 0) {
            Some(ts) => match gather(m, k, ts, t) { Some(x) => Some((s, x)), None => None },
            None => None,
        },
        Rvalue::UnaryOp(op, a) => if op is PtrMetadata {
            match operand(m, s, a) { Some(x) => Some((s, Term::Meta(Box::new(x)))), None => None }
        } else { None },
        Rvalue::Discriminant(p) => match (read(s, p), place_ty(m, b, p)) {
            (Some(x), Some(t)) => match adt_idx(m, t) { Some(a) => Some((s, Term::Tag(Box::new(x), a as usize))), None => None },
            _ => None,
        },
        Rvalue::Ref(_, k, p) => borrow(s, k, p),
        Rvalue::AddressOf(k, p) => raw(s, k, p),
        _ => None,
    }
}

pub open spec fn stmt(m: MirCrate, b: Body, s: St, k: StatementKind) -> Option<St> {
    match k {
        StatementKind::Assign(p, rv) => if p.projection@.len() == 0 && p.local < b.locals@.len() {
            match rvalue(m, b, s, rv, b.locals@[p.local as int].ty) { Some((s2, x)) => write(s2, p.local, x), None => None }
        } else { None },
        StatementKind::StorageLive(l) => if s.raws.contains(l) { None } else { Some(s) },
        StatementKind::StorageDead(l) => if s.raws.contains(l) { Some(St { over: true, ..s }) } else { Some(s) },
        StatementKind::Nop => Some(s),
        _ => None,
    }
}

pub open spec fn stmts(m: MirCrate, b: Body, s: St, ss: Seq<Statement>, k: nat) -> Option<St>
    decreases ss.len() - k,
{
    if k >= ss.len() { Some(s) } else { match stmt(m, b, s, ss[k as int].kind) { Some(s2) => stmts(m, b, s2, ss, k + 1), None => None } }
}

/// Where a block goes. `Do`: a step whose result, if it has one, goes to a local, and the block after it.
pub ghost enum Next {
    Go(usize),
    Do(Act, Option<usize>, Option<usize>),
    Switch(Term, Seq<(u128, usize)>, usize),
    Return(Option<Term>),
    Never,
}

/// The target of value `v`: the first branch from `k` on that names it, else `d`.
pub open spec fn target(bs: Seq<(u128, usize)>, k: nat, v: u128, d: usize) -> usize
    decreases bs.len() - k,
{
    if k >= bs.len() { d } else if bs[k as int].0 == v { bs[k as int].1 } else { target(bs, k + 1, v, d) }
}

pub open spec fn sn(b: Body, s: St) -> Nm { Nm { b, lent: s.lent, rets: s.rets } }

/// Block `bb` run from `s`.
pub open spec fn block(m: MirCrate, b: Body, s: St, bb: usize) -> Option<(St, Next)> {
    if bb >= b.blocks@.len() { None } else {
        match stmts(m, b, s, b.blocks@[bb as int].statements@, 0) {
            None => None,
            Some(s) => match b.blocks@[bb as int].terminator.kind {
                TerminatorKind::Goto { target } => Some((s, Next::Go(target))),
                TerminatorKind::SwitchInt { discr, targets } => match operand(m, s, discr) {
                    Some(Term::Num(_, v)) => Some((s, Next::Go(target(targets.branches@, 0, v as u128, targets.otherwise)))),
                    Some(t) => if asked(m, sn(b, s), t) { Some((s, Next::Switch(t, targets.branches@, targets.otherwise))) } else { None },
                    None => None,
                },
                TerminatorKind::Return => if s.l.len() > 0 && b.locals@.len() > 0 && (s.l[0] matches Some(x) ==> shaped(m, sn(b, s), x, b.locals@[0].ty)) { Some((s, Next::Return(s.l[0]))) } else { None },
                TerminatorKind::Unreachable => Some((s, Next::Never)),
                TerminatorKind::Drop { place, target, .. } => if s.over { None } else { match read(s, place) {
                    Some(x) => if place_ty(m, b, place) matches Some(u) && shaped(m, sn(b, s), x, u) { Some((s, Next::Do(Act::Drop(Box::new(x)), None, Some(target)))) } else { None },
                    None => None,
                } },
                TerminatorKind::Call { func: Operand::Constant(c), args, destination, target, .. } =>
                    if !s.over && c.const_.kind is ZeroSized && destination.projection@.len() == 0 {
                        match (item(m, c.const_.ty), operands(m, s, args@, 0)) {
                            (Some(i), Some(ts)) => if op_tys(m, b, args@, 0) matches Some(us) && shapes(m, sn(b, s), ts, us) {
                                Some((s, Next::Do(Act::Call(i as usize, Box::new(ts)), Some(destination.local), target)))
                            } else { None },
                            _ => None,
                        }
                    } else { None },
                _ => None,
            },
        }
    }
}

/// The state after a call that came back, but for its result, which goes to `d`.
pub open spec fn moved_on(s: St, d: Option<usize>) -> St { St { n: s.n + 1, l: after(s.l, s.lent, s.lent.len(), s.n), rets: s.rets.push(d), ..s } }

/// The state after a call that came back.
pub open spec fn came_back(s: St, d: Option<usize>) -> Option<St> {
    let s2 = moved_on(s, d);
    match d { Some(l) => write(s2, l, Term::Res(s.n as usize)), None => Some(s2) }
}

/// A body's start: its parameters, and nothing else.
pub open spec fn entry(b: Body) -> St {
    St {
        l: Seq::new(b.locals@.len(), |j: int| if 1 <= j <= b.arg_count { Some(Term::Par(j as usize)) } else { None }),
        n: 0, lent: seq![], raws: seq![], over: false, rets: seq![],
    }
}

// ------------------------------------------------------------------ names keep what they name

pub open spec fn cx(w: Env, c: Con) -> Cx { Cx { w, lent: c.lent, loans: c.loans, rets: c.rets } }

/// `y` has every loan `x` has, under the same number.
pub open spec fn grows(x: Cx, y: Cx) -> bool {
    &&& x.w == y.w
    &&& x.lent.len() <= y.lent.len() && forall|i: int| 0 <= i < x.lent.len() ==> x.lent[i] == #[trigger] y.lent[i]
    &&& x.loans.len() <= y.loans.len() && forall|i: int| 0 <= i < x.loans.len() ==> x.loans[i] == #[trigger] y.loans[i]
    &&& x.rets.len() <= y.rets.len() && forall|i: int| 0 <= i < x.rets.len() ==> x.rets[i] == #[trigger] y.rets[i]
}

/// A plain name keeps its type as the run goes on.
proof fn lemma_ty_grow(m: MirCrate, b: Body, x: Cx, y: Cx, t: Term)
    requires grows(x, y), ty_of(m, nm(b, x), t) is Some,
    ensures ty_of(m, nm(b, y), t) == ty_of(m, nm(b, x), t),
    decreases t,
{
    match t {
        Term::Res(k) => assert(x.rets[k as int] == y.rets[k as int]),
        Term::Kept(q, _) => assert(x.lent[q as int] == y.lent[q as int]),
        Term::Fld(u, _) => lemma_ty_grow(m, b, x, y, *u),
        Term::As(u, _) => lemma_ty_grow(m, b, x, y, *u),
        Term::Elem(u, _) => lemma_ty_grow(m, b, x, y, *u),
        Term::Star(u) => lemma_ty_grow(m, b, x, y, *u),
        _ => {},
    }
}

proof fn lemma_asked_grow(m: MirCrate, b: Body, x: Cx, y: Cx, t: Term)
    requires grows(x, y), asked(m, nm(b, x), t),
    ensures asked(m, nm(b, y), t),
{
    match t { Term::Tag(u, _) => lemma_ty_grow(m, b, x, y, *u), Term::Conv(u, _, _) => lemma_ty_grow(m, b, x, y, *u), _ => {} }
}

proof fn lemma_shaped_grow(m: MirCrate, b: Body, x: Cx, y: Cx, t: Term, ty: Ty)
    requires grows(x, y), shaped(m, nm(b, x), t, ty),
    ensures shaped(m, nm(b, y), t, ty),
    decreases t,
{
    hide(grows);
    match t {
        Term::Tuple(ts) => lemma_shapes_grow(m, b, x, y, *ts, rigid(m, ty)->Some_0->Tuple_0@),
        Term::Array(ts) => lemma_shaped_all_grow(m, b, x, y, *ts, rigid(m, ty)->Some_0->Array_0),
        Term::Adt(a, k, ts) => lemma_shapes_grow(m, b, x, y, *ts, m.adts@[a as int].variants@[k as int].fields@),
        Term::Ref(u) => if !far(*u) { lemma_shaped_grow(m, b, x, y, *u, rigid(m, ty)->Some_0->Ref_1); },
        Term::MutAt(_, _, u) => lemma_shaped_grow(m, b, x, y, *u, rigid(m, ty)->Some_0->Ref_1),
        Term::RawAt(_, _, u) | Term::RawMutAt(_, _, u) => lemma_shaped_grow(m, b, x, y, *u, rigid(m, ty)->Some_0->RawPtr_0),
        Term::Cast(u, f) => lemma_shaped_grow(m, b, x, y, *u, f),
        Term::Conv(u, _, _) => lemma_ty_grow(m, b, x, y, *u),
        Term::Tag(u, _) => lemma_ty_grow(m, b, x, y, *u),
        _ => {},
    }
}

proof fn lemma_shapes_grow(m: MirCrate, b: Body, x: Cx, y: Cx, ts: Terms, tys: Seq<Ty>)
    requires grows(x, y), shapes(m, nm(b, x), ts, tys),
    ensures shapes(m, nm(b, y), ts, tys),
    decreases ts,
{
    hide(grows);
    if let Terms::Cons(t, r) = ts { lemma_shaped_grow(m, b, x, y, *t, tys[0]); lemma_shapes_grow(m, b, x, y, *r, tys.drop_first()); }
}

proof fn lemma_shaped_all_grow(m: MirCrate, b: Body, x: Cx, y: Cx, ts: Terms, ty: Ty)
    requires grows(x, y), shaped_all(m, nm(b, x), ts, ty),
    ensures shaped_all(m, nm(b, y), ts, ty),
    decreases ts,
{
    hide(grows);
    if let Terms::Cons(t, r) = ts { lemma_shaped_grow(m, b, x, y, *t, ty); lemma_shaped_all_grow(m, b, x, y, *r, ty); }
}

pub proof fn lemma_fits_grow(m: MirCrate, x: Cx, y: Cx, t: Term, v: Val)
    requires grows(x, y), fits(m, x, t, v),
    ensures fits(m, y, t, v),
    decreases t,
{
    match t {
        Term::Tuple(ts) => lemma_fit_grow(m, x, y, *ts, v->Tup_0),
        Term::Array(ts) => lemma_fit_grow(m, x, y, *ts, v->Arr_0),
        Term::Adt(_, _, ts) => lemma_fit_grow(m, x, y, *ts, v->Adt_1),
        Term::Fld(b, i) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Field(i as nat)); lemma_fits_grow(m, x, y, *b, u); },
        Term::As(b, k) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Variant(k as nat)); lemma_fits_grow(m, x, y, *b, u); },
        Term::Elem(b, i) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Index(i as nat)); lemma_fits_grow(m, x, y, *b, u); },
        Term::Ref(b) => {
            let u = *v->Shr_0;
            if far(*b) {
                let r = choose|r: PRes| #[trigger] pick(r) && at(m, x, *b, r) && (r matches PRes::Snap(z) ==> z == u);
                lemma_at_grow(m, x, y, *b, r);
            } else { lemma_fits_grow(m, x, y, *b, u); }
        },
        Term::Mut(b) => lemma_at_grow(m, x, y, *b, PRes::At(v->Mut_0)),
        Term::MutAt(q, k, b) | Term::RawAt(q, k, b) | Term::RawMutAt(q, k, b) => {
            let j = choose|j: int| 0 <= j < x.loans.len() && (#[trigger] x.loans[j]).0 == x.lent[q as int] && x.loans[j].1 == k && fits(m, x, *b, x.loans[j].2);
            lemma_fits_grow(m, x, y, *b, x.loans[j].2);
            assert(y.loans[j] == x.loans[j]);
            assert(y.lent[q as int] == x.lent[q as int]);
        },
        Term::Cast(b, _) => lemma_fits_grow(m, x, y, *b, v),
        Term::Conv(b, f, g) => { let n = choose|n: u128| #[trigger] pick(n) && fits(m, x, *b, Val::Int(n)) && v == Val::Int(cast(f, g, n)); lemma_fits_grow(m, x, y, *b, Val::Int(n)); },
        Term::Tag(b, a) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && discr_of(m, a, u, v); lemma_fits_grow(m, x, y, *b, u); },
        Term::Meta(b) => {
            let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && (u matches Val::Shr(p) ==> *p matches Val::Arr(vs) && v == Val::Int(vs.len() as u128));
            lemma_fits_grow(m, x, y, *b, u);
        },
        _ => {},
    }
}

proof fn lemma_fit_grow(m: MirCrate, x: Cx, y: Cx, ts: Terms, vs: Seq<Val>)
    requires grows(x, y), fit(m, x, ts, vs),
    ensures fit(m, y, ts, vs),
    decreases ts,
{
    if let Terms::Cons(t, r) = ts { lemma_fits_grow(m, x, y, *t, vs[0]); lemma_fit_grow(m, x, y, *r, vs.drop_first()); }
}

proof fn lemma_at_grow(m: MirCrate, x: Cx, y: Cx, t: Term, r: PRes)
    requires grows(x, y), at(m, x, t, r),
    ensures at(m, y, t, r),
    decreases t,
{
    match t {
        Term::Star(b) => {
            let v = choose|v: Val| #[trigger] pick(v) && fits(m, x, *b, v) && match v { Val::Mut(l) => r == PRes::At(l), Val::Shr(u) => r == PRes::Snap(*u), _ => false };
            lemma_fits_grow(m, x, y, *b, v);
        },
        Term::Fld(b, i) => { let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Field(i as nat)); lemma_at_grow(m, x, y, *b, q); },
        Term::As(b, i) => { let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Variant(i as nat)); lemma_at_grow(m, x, y, *b, q); },
        Term::Elem(b, i) => { let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Index(i as nat)); lemma_at_grow(m, x, y, *b, q); },
        _ => {},
    }
}

// ------------------------------------------------------------------ places

/// `t` names the place `r` of `fr`: by its value, or, behind an unknown reference, as that place or an earlier copy of it.
pub open spec fn names(m: MirCrate, x: Cx, fr: Frame, t: Term, r: PRes) -> bool {
    if far(t) { exists|q: PRes| #[trigger] pick(q) && at(m, x, t, q) && (r == q || (q is At && r is Snap)) }
    else { pres_val(fr, r) matches Some(v) && fits(m, x, t, v) }
}

proof fn lemma_read_push(v: Val, p: Seq<PE>, e: PE)
    ensures read_at(v, p.push(e)) == get(read_at(v, p), e),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p.push(e).drop_first() =~= Seq::<PE>::empty());
        assert(read_at(get(v, e), Seq::<PE>::empty()) == get(v, e));
    } else {
        assert(p.push(e).drop_first() =~= p.drop_first().push(e));
        lemma_read_push(get(v, p[0]), p.drop_first(), e);
    }
}

proof fn lemma_extend(fr: Frame, r: PRes, e: PE)
    requires pres_val(fr, r) is Some,
    ensures pres_val(fr, extend(r, e)) == Some(get(pres_val(fr, r)->Some_0, e)),
{
    if let PRes::At(l) = r { lemma_read_push(crate::sem::root_val(fr, l.root)->Some_0, l.path, e); }
}

/// A name of a value is not one of a place.
proof fn lemma_near(m: MirCrate, x: Cx, t: Term, v: Val)
    requires fits(m, x, t, v),
    ensures !far(t),
    decreases t,
{
    match t {
        Term::Fld(b, i) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Field(i as nat)); lemma_near(m, x, *b, u); },
        Term::As(b, k) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Variant(k as nat)); lemma_near(m, x, *b, u); },
        Term::Elem(b, i) => { let u = choose|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Index(i as nat)); lemma_near(m, x, *b, u); },
        _ => {},
    }
}

proof fn lemma_nth(m: MirCrate, x: Cx, ts: Terms, vs: Seq<Val>, i: nat)
    requires fit(m, x, ts, vs), nth(ts, i) is Some,
    ensures i < vs.len(), fits(m, x, nth(ts, i)->Some_0, vs[i as int]), !far(nth(ts, i)->Some_0),
    decreases ts,
{
    if let Terms::Cons(t, r) = ts { if i == 0 { lemma_near(m, x, *t, vs[0]); } else { lemma_nth(m, x, *r, vs.drop_first(), (i - 1) as nat); } }
}

proof fn lemma_proj(m: MirCrate, x: Cx, fr: Frame, t: Term, r: PRes, e: ProjectionElem, addr: bool)
    requires names(m, x, fr, t, r), proj(t, e, addr) is Some, proj_step(fr, r, e) is Some,
    ensures names(m, x, fr, proj(t, e, addr)->Some_0, proj_step(fr, r, e)->Some_0.0),
{
    let u = proj(t, e, addr)->Some_0;
    let r2 = proj_step(fr, r, e)->Some_0.0;
    let v = pres_val(fr, r)->Some_0;
    let ok = names(m, x, fr, u, r2);
    match e {
        ProjectionElem::Deref => match t {
            Term::Ref(b) => if far(*b) {
                let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && (q matches PRes::Snap(z) ==> z == *v->Shr_0);
                assert(pick(q));
                assert(ok);
            } else { assert(ok); },
            _ => { assert(pick(v)); assert(at(m, x, u, r2)); assert(pick(r2)); assert(ok); },
        },
        ProjectionElem::Field(i, _) => {
            lemma_extend(fr, r, PE::Field(i as nat));
            if far(t) {
                let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, t, q) && (r == q || (q is At && r is Snap));
                assert(pick(q));
                assert(at(m, x, u, extend(q, PE::Field(i as nat))));
                assert(pick(extend(q, PE::Field(i as nat))));
            } else {
                match t {
                    Term::Tuple(ts) => lemma_nth(m, x, *ts, v->Tup_0, i as nat),
                    Term::Adt(_, _, ts) => lemma_nth(m, x, *ts, v->Adt_1, i as nat),
                    _ => { assert(pick(v)); assert(fits(m, x, u, get(v, PE::Field(i as nat)))); },
                }
            }
        },
        ProjectionElem::Downcast(k) => {
            lemma_extend(fr, r, PE::Variant(k as nat));
            if far(t) {
                let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, t, q) && (r == q || (q is At && r is Snap));
                assert(pick(q));
                assert(at(m, x, u, extend(q, PE::Variant(k as nat))));
                assert(pick(extend(q, PE::Variant(k as nat))));
            } else if !(t is Adt) { assert(pick(v)); assert(fits(m, x, u, get(v, PE::Variant(k as nat)))); }
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            lemma_extend(fr, r, PE::Index(offset as nat));
            if far(t) {
                let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, t, q) && (r == q || (q is At && r is Snap));
                assert(pick(q));
                assert(at(m, x, u, extend(q, PE::Index(offset as nat))));
                assert(pick(extend(q, PE::Index(offset as nat))));
            } else {
                match t {
                    Term::Array(ts) => lemma_nth(m, x, *ts, v->Arr_0, offset as nat),
                    _ => { assert(pick(v)); assert(fits(m, x, u, get(v, PE::Index(offset as nat)))); },
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_places_prefix(fr: Frame, base: PRes, ps: Seq<ProjectionElem>, k: nat, n: nat)
    requires k <= n, places(fr, base, ps, n) is Some,
    ensures places(fr, base, ps, k) is Some,
    decreases n,
{
    if k < n { lemma_places_prefix(fr, base, ps, k, (n - 1) as nat); }
}

proof fn lemma_along(m: MirCrate, x: Cx, fr: Frame, base: PRes, t: Term, ps: Seq<ProjectionElem>, k: nat, addr: bool)
    requires k <= ps.len(), places(fr, base, ps, ps.len()) is Some, names(m, x, fr, t, places(fr, base, ps, k)->Some_0.0), along(t, ps, k, addr) is Some,
    ensures names(m, x, fr, along(t, ps, k, addr)->Some_0, places(fr, base, ps, ps.len())->Some_0.0),
    decreases ps.len() - k,
{
    if k < ps.len() {
        lemma_places_prefix(fr, base, ps, k, ps.len());
        lemma_places_prefix(fr, base, ps, k + 1, ps.len());
        lemma_proj(m, x, fr, t, places(fr, base, ps, k)->Some_0.0, ps[k as int], addr);
        lemma_along(m, x, fr, base, proj(t, ps[k as int], addr)->Some_0, ps, k + 1, addr);
    }
}

// ------------------------------------------------------------------ the state

/// Every local with a name holds a value of it. A name in the state is of a value, not of a place behind an unknown reference.
pub open spec fn rel(m: MirCrate, w: Env, s: St, c: Con) -> bool {
    &&& c.n == s.n && c.lent == s.lent && c.raws == s.raws && c.over == s.over && c.rets == s.rets && c.fr.locals.len() == s.l.len()
    &&& s.l.len() <= usize::MAX && s.lent.len() <= 1000 && s.n <= 1000
    &&& forall|i: int| 0 <= i < s.l.len() && (#[trigger] s.l[i]) is None ==> c.fr.locals[i] == (w.start)(i)
    &&& forall|i: int| 0 <= i < s.l.len() && (#[trigger] s.l[i]) is Some ==> !far(s.l[i]->Some_0) && fits(m, cx(w, c), s.l[i]->Some_0, c.fr.locals[i])
}

proof fn lemma_place(m: MirCrate, w: Env, s: St, c: Con, p: Place, addr: bool)
    requires rel(m, w, s, c), place(s, p, addr) is Some, eval_place(c.fr, p) is Some,
    ensures names(m, cx(w, c), c.fr, place(s, p, addr)->Some_0, eval_place(c.fr, p)->Some_0.0),
{
    let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    let t = s.l[p.local as int]->Some_0;
    assert(read_at(c.fr.locals[p.local as int], seq![]) == c.fr.locals[p.local as int]);
    assert(names(m, cx(w, c), c.fr, t, base));
    lemma_along(m, cx(w, c), c.fr, base, t, p.projection@, 0, addr);
}

proof fn lemma_read(m: MirCrate, w: Env, s: St, c: Con, p: Place)
    requires rel(m, w, s, c), read(s, p) is Some, read_place(c.fr, p) is Some,
    ensures fits(m, cx(w, c), read(s, p)->Some_0, read_place(c.fr, p)->Some_0.0), !far(read(s, p)->Some_0),
{
    lemma_place(m, w, s, c, p, false);
}

// ------------------------------------------------------------------ constants

proof fn lemma_le(a: Allocation, off: nat, n: nat)
    requires all_set(a.bytes@), off + n <= a.bytes@.len(),
    ensures crate::sem::le(a, off, n) == Some(le(a.bytes@.subrange(off as int, (off + n) as int))),
    decreases n,
{
    let s = a.bytes@.subrange(off as int, (off + n) as int);
    if n > 0 {
        lemma_le(a, off + 1, (n - 1) as nat);
        assert(s.drop_first() =~= a.bytes@.subrange((off + 1) as int, (off + n) as int));
        assert(s[0] == a.bytes@[off as int]);
    }
}

proof fn lemma_konst(m: MirCrate, x: Cx, c: ConstOperand)
    requires konst(m, c.const_) is Some, const_val(m, c) is Some,
    ensures fits(m, x, konst(m, c.const_)->Some_0, const_val(m, c)->Some_0.0), !far(konst(m, c.const_)->Some_0),
{
    assert(konst(m, c.const_) == Some(konst(m, c.const_)->Some_0));
    if let ConstantKind::Allocated(a) = c.const_.kind {
        if konst(m, c.const_)->Some_0 is Num {
            let t = c.const_.ty;
            let it = int_ty(m, t)->Some_0;
            lemma_le(a, 0, a.bytes@.len());
            assert(a.bytes@.subrange(0, a.bytes@.len() as int) =~= a.bytes@);
            crate::fwd_x::lemma_le_bound(a.bytes@);
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma2_to64_rest();
            if a.bytes@.len() < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases((8 * a.bytes@.len()) as nat, 64); }
            assert(dfuel(m) > 0) by (nonlinear_arith) requires dfuel(m) == (m.tys@.len() + 1) * (m.allocs@.len() + 1);
            assert(dec(m, t, a, 0, dfuel(m)) == match rd_int(a, 0, it) { Some(v) => Some((Val::Int(v), 0nat)), None => None });
        }
    }
}

// ------------------------------------------------------------------ operands

proof fn lemma_operand(m: MirCrate, w: Env, s: St, c: Con, o: Operand)
    requires rel(m, w, s, c), operand(m, s, o) is Some, eval_op(m, c.fr, o) is Some,
    ensures fits(m, cx(w, c), operand(m, s, o)->Some_0, eval_op(m, c.fr, o)->Some_0.0), !far(operand(m, s, o)->Some_0),
{
    match o {
        Operand::Copy(p) => lemma_read(m, w, s, c, p),
        Operand::Move(p) => lemma_read(m, w, s, c, p),
        Operand::Constant(k) => lemma_konst(m, cx(w, c), k),
        _ => {},
    }
}

proof fn lemma_cons(m: MirCrate, x: Cx, t: Term, ts: Terms, vs: Seq<Val>)
    requires vs.len() > 0, fits(m, x, t, vs[0]), fit(m, x, ts, vs.drop_first()),
    ensures fit(m, x, Terms::Cons(Box::new(t), Box::new(ts)), vs),
{
}

/// The values of the operands from `k` on.
proof fn lemma_operands(m: MirCrate, w: Env, s: St, c: Con, os: Seq<Operand>, k: nat)
    requires rel(m, w, s, c), k <= os.len(), operands(m, s, os, k) is Some, eval_ops(m, c.fr, os, os.len()) is Some,
    ensures fit(m, cx(w, c), operands(m, s, os, k)->Some_0, eval_ops(m, c.fr, os, os.len())->Some_0.0.subrange(k as int, os.len() as int)),
        eval_ops(m, c.fr, os, os.len())->Some_0.0.len() == os.len(),
    decreases os.len() - k,
{
    hide(eval_op);
    hide(operand);
    hide(fits);
    hide(rel);
    let vs = eval_ops(m, c.fr, os, os.len())->Some_0.0;
    lemma_eval_ops(m, c.fr, os, os.len());
    let v = vs.subrange(k as int, os.len() as int);
    if k < os.len() {
        assert(op_val(m, c.fr, os, k as int) == Some(vs[k as int]));
        lemma_operand(m, w, s, c, os[k as int]);
        lemma_operands(m, w, s, c, os, k + 1);
        assert(v.drop_first() =~= vs.subrange((k + 1) as int, os.len() as int));
        assert(v[0] == vs[k as int]);
        let ts = operands(m, s, os, k + 1)->Some_0;
        let t = operand(m, s, os[k as int])->Some_0;
        assert(operands(m, s, os, k) == Some(Terms::Cons(Box::new(t), Box::new(ts))));
        lemma_cons(m, cx(w, c), t, ts, v);
    } else { assert(operands(m, s, os, k) == Some(Terms::Nil)); assert(v.len() == 0); }
}

proof fn lemma_eval_ops(m: MirCrate, fr: Frame, os: Seq<Operand>, n: nat)
    requires eval_ops(m, fr, os, n) is Some,
    ensures n <= os.len(), eval_ops(m, fr, os, n)->Some_0.0.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] op_val(m, fr, os, i) == Some(eval_ops(m, fr, os, n)->Some_0.0[i]),
    decreases n,
{
    hide(eval_op);
    if n > 0 {
        lemma_eval_ops(m, fr, os, (n - 1) as nat);
        let (p, vs) = (eval_ops(m, fr, os, (n - 1) as nat)->Some_0.0, eval_ops(m, fr, os, n)->Some_0.0);
        let v = eval_op(m, fr, os[n - 1])->Some_0.0;
        assert(vs == p.push(v));
        assert forall|i: int| 0 <= i < n implies #[trigger] op_val(m, fr, os, i) == Some(vs[i]) by {
            if i < n - 1 { assert(op_val(m, fr, os, i) == Some(p[i])); } else { assert(i == n - 1 && vs[i] == v); }
        }
    }
}

spec fn op_val(m: MirCrate, fr: Frame, os: Seq<Operand>, i: int) -> Option<Val> { match eval_op(m, fr, os[i]) { Some((v, _, _)) => Some(v), None => None } }

// ------------------------------------------------------------------ statements

/// `u` names what `rv` is.
spec fn named(m: MirCrate, b: Body, w: Env, s: St, c: Con, rv: Rvalue, t: Ty) -> bool {
    rvalue(m, b, s, rv, t) matches Some((s2, u)) && s2 == s && !far(u) && (eval_rv(m, b, c.fr, rv) matches Some((v, _, _)) && fits(m, cx(w, c), u, v))
}

proof fn lemma_cast(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: CastKind, o: Operand, to: Ty, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, Rvalue::Cast(k, o, to), t) is Some, eval_rv(m, b, c.fr, Rvalue::Cast(k, o, to)) is Some,
    ensures named(m, b, w, s, c, Rvalue::Cast(k, o, to), t),
{
    hide(rel);
    hide(operand);
    hide(eval_op);
    hide(fits);
    lemma_operand(m, w, s, c, o);
    let y = operand(m, s, o)->Some_0;
    let v = eval_op(m, c.fr, o)->Some_0.0;
    let x = cx(w, c);
    if k is IntToInt {
        let (f, g) = (int_ty(m, op_ty(m, b, o)->Some_0)->Some_0, int_ty(m, to)->Some_0);
        lemma_conv(m, x, y, f, g, v->Int_0);
    } else { lemma_same(m, x, y, v, op_ty(m, b, o)->Some_0); }
}

proof fn lemma_conv(m: MirCrate, x: Cx, y: Term, f: CTy, g: CTy, n: u128)
    requires fits(m, x, y, Val::Int(n)),
    ensures fits(m, x, Term::Conv(Box::new(y), f, g), Val::Int(cast(f, g, n))),
{
    assert(pick(n));
}

proof fn lemma_same(m: MirCrate, x: Cx, y: Term, v: Val, f: Ty)
    requires fits(m, x, y, v),
    ensures fits(m, x, Term::Cast(Box::new(y), f), v),
{
}

proof fn lemma_aggregate(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: AggregateKind, os: Vec<Operand>, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, Rvalue::Aggregate(k, os), t) is Some, eval_rv(m, b, c.fr, Rvalue::Aggregate(k, os)) is Some,
    ensures named(m, b, w, s, c, Rvalue::Aggregate(k, os), t),
{
    hide(rel);
    lemma_operands(m, w, s, c, os@, 0);
    let vs = eval_ops(m, c.fr, os@, os@.len())->Some_0.0;
    assert(vs.subrange(0, os@.len() as int) =~= vs);
    let ts = operands(m, s, os@, 0)->Some_0;
    assert(fit(m, cx(w, c), ts, vs));
}

proof fn lemma_meta(m: MirCrate, b: Body, w: Env, s: St, c: Con, op: UnOp, o: Operand, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, Rvalue::UnaryOp(op, o), t) is Some, eval_rv(m, b, c.fr, Rvalue::UnaryOp(op, o)) is Some,
    ensures named(m, b, w, s, c, Rvalue::UnaryOp(op, o), t),
{
    hide(rel);
    hide(operand);
    hide(eval_op);
    lemma_operand(m, w, s, c, o);
    assert(pick(eval_op(m, c.fr, o)->Some_0.0));
}

proof fn lemma_tag(m: MirCrate, b: Body, w: Env, s: St, c: Con, p: Place, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, Rvalue::Discriminant(p), t) is Some, eval_rv(m, b, c.fr, Rvalue::Discriminant(p)) is Some,
    ensures named(m, b, w, s, c, Rvalue::Discriminant(p), t),
{
    hide(rel);
    hide(read);
    hide(read_place);
    lemma_read(m, w, s, c, p);
    lemma_discr(m, b, c.fr, p);
    assert(pick(read_place(c.fr, p)->Some_0.0));
}

proof fn lemma_shared(m: MirCrate, b: Body, w: Env, s: St, c: Con, a: Json, p: Place, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, Rvalue::Ref(a, BorrowKind::Shared, p), t) is Some, eval_rv(m, b, c.fr, Rvalue::Ref(a, BorrowKind::Shared, p)) is Some,
    ensures named(m, b, w, s, c, Rvalue::Ref(a, BorrowKind::Shared, p), t),
{
    hide(rel);
    hide(place);
    hide(eval_place);
    lemma_place(m, w, s, c, p, true);
    let x = cx(w, c);
    let y = place(s, p, true)->Some_0;
    let r = eval_place(c.fr, p)->Some_0.0;
    if far(y) {
        let q = choose|q: PRes| #[trigger] pick(q) && at(m, x, y, q) && (r == q || (q is At && r is Snap));
        assert(pick(q));
    }
}

proof fn lemma_pure(m: MirCrate, b: Body, w: Env, s: St, c: Con, rv: Rvalue, t: Ty)
    requires rel(m, w, s, c), rvalue(m, b, s, rv, t) is Some, eval_rv(m, b, c.fr, rv) is Some, !(rv matches Rvalue::Ref(_, BorrowKind::Mut { .. }, _)),
        !(rv is AddressOf),
    ensures named(m, b, w, s, c, rv, t),
{
    match rv {
        Rvalue::Use(o, _) => lemma_operand(m, w, s, c, o),
        Rvalue::CopyForDeref(p) => lemma_read(m, w, s, c, p),
        Rvalue::Cast(k, o, to) => lemma_cast(m, b, w, s, c, k, o, to, t),
        Rvalue::Aggregate(k, os) => lemma_aggregate(m, b, w, s, c, k, os, t),
        Rvalue::UnaryOp(op, o) => lemma_meta(m, b, w, s, c, op, o, t),
        Rvalue::Discriminant(p) => lemma_tag(m, b, w, s, c, p, t),
        Rvalue::Ref(a, _, p) => lemma_shared(m, b, w, s, c, a, p, t),
        _ => {},
    }
}

proof fn lemma_discr(m: MirCrate, b: Body, fr: Frame, p: Place)
    requires rv_discr(m, b, fr, p) is Some,
    ensures place_ty(m, b, p) matches Some(t) && adt_idx(m, t) matches Some(a) && a < m.adts@.len()
        && discr_of(m, a as usize, read_place(fr, p)->Some_0.0, rv_discr(m, b, fr, p)->Some_0.0),
{
    let t = place_ty(m, b, p)->Some_0;
    crate::look::lemma_find_spec(m.adts@, |r: Adt| r.ty == t);
    let a = find(m.adts@, |r: Adt| r.ty == t)->Some_0 as int;
    assert(m.adts@[a] == crate::sem::adt_row(m, t)->Some_0);
    assert(m.adts.len() == m.adts@.len());
}

/// `rel` when a local is given a value and a name for it, and loans are added.
proof fn lemma_put(m: MirCrate, w: Env, s: St, c: Con, s2: St, c2: Con, l: usize, t: Term, v: Val)
    requires
        rel(m, w, s, c), grows(cx(w, c), cx(w, c2)), l < s.l.len(), s2.n <= 1000, !far(t), fits(m, cx(w, c2), t, v),
        s2.l == s.l.update(l as int, Some(t)), c2.fr.locals == c.fr.locals.update(l as int, v),
        c2.n == s2.n, c2.lent == s2.lent, c2.lent.len() <= 1000, c2.raws == s2.raws, c2.over == s2.over, c2.rets == s2.rets,
    ensures rel(m, w, s2, c2),
{
    assert forall|i: int| 0 <= i < s2.l.len() && (#[trigger] s2.l[i]) is Some implies
        !far(s2.l[i]->Some_0) && fits(m, cx(w, c2), s2.l[i]->Some_0, c2.fr.locals[i]) by {
        if i != l { assert(s.l[i] is Some); lemma_fits_grow(m, cx(w, c), cx(w, c2), s.l[i]->Some_0, c.fr.locals[i]); }
    }
}

proof fn lemma_lent_at(lent: Seq<usize>, l: usize, k: nat)
    requires lent.len() <= usize::MAX,
    ensures match lent_at(lent, l, k) {
        Some(q) => k <= q < lent.len() && lent[q as int] == l,
        None => forall|j: int| k <= j < lent.len() ==> lent[j] != l,
    },
    decreases lent.len() - k,
{
    if k < lent.len() && lent[k as int] != l { lemma_lent_at(lent, l, k + 1); }
}

/// A loan of local `l`: its number names its address.
proof fn lemma_lend(m: MirCrate, w: Env, s: St, c: Con, l: usize, t: Term)
    requires rel(m, w, s, c), l < s.l.len(), s.l[l as int] == Some(t), s.lent.len() < 1000,
    ensures ({
        let (q, s2) = lend(s, l);
        let d = loan(c, l);
        &&& s2.lent == d.lent && d.lent.len() <= 1000 && grows(cx(w, c), cx(w, d)) && d.fr == c.fr && d.n == c.n && d.raws == c.raws && d.over == c.over
        &&& s2.l == s.l && s2.n == s.n && s2.raws == s.raws && s2.over == s.over
        &&& fits(m, cx(w, d), Term::MutAt(q, s.n as usize, Box::new(t)), addr(l)) && fits(m, cx(w, d), Term::RawAt(q, s.n as usize, Box::new(t)), addr(l))
        &&& fits(m, cx(w, d), Term::RawMutAt(q, s.n as usize, Box::new(t)), addr(l))
    }),
{
    let (q, s2) = lend(s, l);
    let d = loan(c, l);
    lemma_lent_at(s.lent, l, 0);
    assert(d.loans[c.loans.len() as int] == (l, c.n, c.fr.locals[l as int]));
    assert(grows(cx(w, c), cx(w, d)));
    lemma_fits_grow(m, cx(w, c), cx(w, d), t, c.fr.locals[l as int]);
}

proof fn lemma_store(fr: Frame, p: Place, v: Val)
    requires p.projection@.len() == 0, p.local < fr.locals.len(),
    ensures eval_place(fr, p) == Some((PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), Seq::<ctcore::sem::Event>::empty())),
        store(fr, Loc { root: Root::Local(p.local as nat), path: seq![] }, v) == Some(with_locals(fr, fr.locals.update(p.local as int, v))),
{
}

proof fn lemma_stmt_raw(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: Statement)
    requires rel(m, w, s, c), stmt(m, b, s, k.kind) is Some, cstep(m, b, c, k) is Some,
        k.kind matches StatementKind::Assign(_, Rvalue::AddressOf(_, _)),
    ensures rel(m, w, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0),
{
    hide(fits);
    if let StatementKind::Assign(p, Rvalue::AddressOf(_, q)) = k.kind {
        let u = rvalue(m, b, s, k.kind->Assign_1, b.locals@[p.local as int].ty)->Some_0.1;
        lemma_lend(m, w, s, c, q.local, s.l[q.local as int]->Some_0);
        lemma_put(m, w, s, c, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0, p.local, u, addr(q.local));
    }
}

proof fn lemma_stmt_mut(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: Statement)
    requires rel(m, w, s, c), stmt(m, b, s, k.kind) is Some, cstep(m, b, c, k) is Some,
        k.kind matches StatementKind::Assign(_, Rvalue::Ref(_, BorrowKind::Mut { .. }, _)),
    ensures rel(m, w, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0),
{
    reveal(exec_stmt);
    if let StatementKind::Assign(p, Rvalue::Ref(_, _, q)) = k.kind {
        let rv = k.kind->Assign_1;
        let u = rvalue(m, b, s, rv, b.locals@[p.local as int].ty)->Some_0.1;
        let v = eval_rv(m, b, c.fr, rv)->Some_0.0;
        lemma_store(c.fr, p, v);
        if q.projection@.len() == 0 {
            lemma_store(c.fr, q, v);
            lemma_lend(m, w, s, c, q.local, s.l[q.local as int]->Some_0);
            assert(v == addr(q.local));
        } else {
            lemma_place(m, w, s, c, q, true);
            let r = eval_place(c.fr, q)->Some_0.0;
            let y = place(s, q, true)->Some_0;
            let z = choose|z: PRes| #[trigger] pick(z) && at(m, cx(w, c), y, z) && (r == z || (z is At && r is Snap));
            assert(at(m, cx(w, c), y, r));
            assert(fits(m, cx(w, c), u, v));
        }
        lemma_put(m, w, s, c, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0, p.local, u, v);
    }
}

proof fn lemma_stmt_pure(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: Statement, p: Place, rv: Rvalue)
    requires rel(m, w, s, c), stmt(m, b, s, k.kind) is Some, cstep(m, b, c, k) is Some,
        k.kind == StatementKind::Assign(p, rv), !(rv matches Rvalue::Ref(_, BorrowKind::Mut { .. }, _)), !(rv is AddressOf),
    ensures rel(m, w, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0),
{
    hide(fits);
    hide(rvalue);
    hide(eval_rv);
    reveal(exec_stmt);
    let t = b.locals@[p.local as int].ty;
    let v = eval_rv(m, b, c.fr, rv)->Some_0.0;
    lemma_store(c.fr, p, v);
    lemma_pure(m, b, w, s, c, rv, t);
    lemma_put(m, w, s, c, stmt(m, b, s, k.kind)->Some_0, cstep(m, b, c, k)->Some_0, p.local, rvalue(m, b, s, rv, t)->Some_0.1, v);
}

pub proof fn lemma_stmt(m: MirCrate, b: Body, w: Env, s: St, c: Con, k: Statement)
    requires rel(m, w, s, c), stmt(m, b, s, k.kind) is Some, cstmt(m, b, c, k) is Some,
    ensures rel(m, w, stmt(m, b, s, k.kind)->Some_0, cstmt(m, b, c, k)->Some_0),
{
    match k.kind {
        StatementKind::Assign(p, rv) => {
            match rv {
                Rvalue::AddressOf(_, _) => lemma_stmt_raw(m, b, w, s, c, k),
                Rvalue::Ref(_, BorrowKind::Mut { .. }, _) => lemma_stmt_mut(m, b, w, s, c, k),
                _ => lemma_stmt_pure(m, b, w, s, c, k, p, rv),
            }
            lemma_untouched(m, b, s, c, k, p, rv);
        },
        _ => { reveal(exec_stmt); },
    }
}

/// An assignment the symbolic run takes is not to a raw-addressed local.
proof fn lemma_untouched(m: MirCrate, b: Body, s: St, c: Con, k: Statement, p: Place, rv: Rvalue)
    requires stmt(m, b, s, k.kind) is Some, k.kind == StatementKind::Assign(p, rv), cstep(m, b, c, k) is Some,
    ensures !s.raws.contains(p.local), cstep(m, b, c, k)->Some_0.over == c.over,
{
    let s2 = rvalue(m, b, s, rv, b.locals@[p.local as int].ty)->Some_0.0;
    assert(!s2.raws.contains(p.local));
    if let Rvalue::AddressOf(_, q) = rv {
        assert(s2.raws == s.raws.push(q.local));
        if s.raws.contains(p.local) { let i = choose|i: int| 0 <= i < s.raws.len() && s.raws[i] == p.local; assert(s2.raws[i] == p.local); }
    }
}

pub proof fn lemma_stmts(m: MirCrate, b: Body, w: Env, s: St, c: Con, ss: Seq<Statement>, k: nat)
    requires rel(m, w, s, c), stmts(m, b, s, ss, k) is Some, cstmts(m, b, c, ss, k) is Some,
    ensures rel(m, w, stmts(m, b, s, ss, k)->Some_0, cstmts(m, b, c, ss, k)->Some_0), stmts(m, b, s, ss, k)->Some_0.n == s.n,
    decreases ss.len() - k,
{
    if k < ss.len() {
        lemma_stmt(m, b, w, s, c, ss[k as int]);
        lemma_stmts(m, b, w, stmt(m, b, s, ss[k as int].kind)->Some_0, cstmt(m, b, c, ss[k as int])->Some_0, ss, k + 1);
    }
}

// ------------------------------------------------------------------ after a call

proof fn lemma_after(l: Seq<Option<Term>>, lent: Seq<usize>, k: nat, n: nat)
    requires k <= lent.len(),
    ensures ({
        let r = after(l, lent, k, n);
        r.len() == l.len() && forall|i: int| 0 <= i < l.len() ==> (#[trigger] r[i] == l[i] && forall|j: int| 0 <= j < k ==> lent[j] != i)
            || exists|q: int| 0 <= q < k && #[trigger] lent[q] == i && r[i] == Some(Term::Kept(q as usize, n as usize))
    }),
    decreases k,
{
    if k > 0 {
        lemma_after(l, lent, (k - 1) as nat, n);
        let p = after(l, lent, (k - 1) as nat, n);
        let r = after(l, lent, k, n);
        assert forall|i: int| 0 <= i < l.len() implies (#[trigger] r[i] == l[i] && forall|j: int| 0 <= j < k ==> lent[j] != i)
            || exists|q: int| 0 <= q < k && #[trigger] lent[q] == i && r[i] == Some(Term::Kept(q as usize, n as usize)) by {
            if lent[k - 1] == i { assert(r[i] == Some(Term::Kept((k - 1) as usize, n as usize))); } else {
                assert(r[i] == p[i]);
                if !(p[i] == l[i] && forall|j: int| 0 <= j < k - 1 ==> lent[j] != i) {
                    let q = choose|q: int| 0 <= q < k - 1 && #[trigger] lent[q] == i && p[i] == Some(Term::Kept(q as usize, n as usize));
                    assert(lent[q] == i);
                }
            }
        }
    }
}

/// Call `s.n` came back.
proof fn lemma_shaken(m: MirCrate, w: Env, s: St, c: Con, l: Option<usize>)
    requires rel(m, w, s, c), s.n < 1000,
    ensures rel(m, w, moved_on(s, l), shaken(w, c, l)), grows(cx(w, c), cx(w, shaken(w, c, l))),
{
    let s2 = moved_on(s, l);
    let d = shaken(w, c, l);
    lemma_after(s.l, s.lent, s.lent.len(), s.n);
    assert forall|i: int| 0 <= i < s2.l.len() && (#[trigger] s2.l[i]) is Some implies !far(s2.l[i]->Some_0) && fits(m, cx(w, d), s2.l[i]->Some_0, d.fr.locals[i]) by {
        lemma_lent_at(s.lent, i as usize, 0);
        assert(s.l[i] is Some || s.l[i] is None);
        if s2.l[i] == s.l[i] && forall|j: int| 0 <= j < s.lent.len() ==> s.lent[j] != i { lemma_fits_grow(m, cx(w, c), cx(w, d), s.l[i]->Some_0, c.fr.locals[i]); }
        else {
            let q = choose|q: int| 0 <= q < s.lent.len() && #[trigger] s.lent[q] == i && s2.l[i] == Some(Term::Kept(q as usize, s.n as usize));
            assert(s.lent[q] == i);
        }
    }
    assert forall|i: int| 0 <= i < s2.l.len() && (#[trigger] s2.l[i]) is None implies d.fr.locals[i] == (w.start)(i) by {
        lemma_lent_at(s.lent, i as usize, 0);
        assert(s2.l[i] == s.l[i] && forall|j: int| 0 <= j < s.lent.len() ==> s.lent[j] != i);
        assert(s.l[i] is None);
    }
}

// ------------------------------------------------------------------ loans only grow

proof fn lemma_loan_grows(w: Env, c: Con, l: usize)
    ensures grows(cx(w, c), cx(w, loan(c, l))),
{
}

proof fn lemma_cstmts_grow(m: MirCrate, b: Body, w: Env, c: Con, ss: Seq<Statement>, k: nat)
    requires cstmts(m, b, c, ss, k) is Some,
    ensures grows(cx(w, c), cx(w, cstmts(m, b, c, ss, k)->Some_0)),
    decreases ss.len() - k,
{
    if k < ss.len() {
        let d = cstmt(m, b, c, ss[k as int])->Some_0;
        match ss[k as int].kind {
            StatementKind::Assign(_, Rvalue::AddressOf(_, q)) => lemma_loan_grows(w, c, q.local),
            StatementKind::Assign(_, Rvalue::Ref(_, _, q)) => lemma_loan_grows(w, c, q.local),
            _ => {},
        }
        assert(grows(cx(w, c), cx(w, d)));
        lemma_cstmts_grow(m, b, w, d, ss, k + 1);
    }
}

pub open spec fn ox(w: Env, o: Out) -> Cx { Cx { w, lent: o.lent, loans: o.loans, rets: o.rets } }

proof fn lemma_crun_grows(m: MirCrate, b: Body, w: Env, c: Con, bb: nat, fuel: nat)
    requires crun(m, b, w, c, bb, fuel) is Some,
    ensures grows(cx(w, c), ox(w, crun(m, b, w, c, bb, fuel)->Some_0)),
    decreases fuel,
{
    let ss = b.blocks@[bb as int].statements@;
    lemma_cstmts_grow(m, b, w, c, ss, 0);
    let d = cstmts(m, b, c, ss, 0)->Some_0;
    let f = (fuel - 1) as nat;
    match b.blocks@[bb as int].terminator.kind {
        TerminatorKind::Goto { target } => lemma_crun_grows(m, b, w, d, target as nat, f),
        TerminatorKind::SwitchInt { discr, targets } => lemma_crun_grows(m, b, w, d, switch_step(m, d.fr, discr, targets)->Jump_0, f),
        TerminatorKind::Drop { target, .. } => if (w.ret)(d.n) is Some { lemma_crun_grows(m, b, w, shaken(w, d, None), target as nat, f); },
        TerminatorKind::Call { destination, target, .. } => if (w.ret)(d.n) is Some && target is Some {
            let e = shaken(w, d, Some(destination.local));
            let e = Con { fr: with_locals(e.fr, e.fr.locals.update(destination.local as int, (w.ret)(d.n)->Some_0)), over: e.over || e.raws.contains(destination.local), ..e };
            lemma_crun_grows(m, b, w, e, target->Some_0 as nat, f);
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ blocks

/// `t` is what every run from `s` at `bb` does.
pub open spec fn tells(m: MirCrate, b: Body, s: St, bb: usize, t: Tree) -> bool {
    forall|w: Env, c: Con, fuel: nat| rel(m, w, s, c) ==> (#[trigger] crun(m, b, w, c, bb as nat, fuel) matches Some(o) ==> told(m, b, w, t, s.n, o))
}

/// `cs` is what every run from `s` does that goes to the target of a value, the branches before `k` aside.
pub open spec fn tells_at(m: MirCrate, b: Body, s: St, bs: Seq<(u128, usize)>, k: nat, d: usize, cs: Cases) -> bool {
    forall|w: Env, c: Con, v: u128, fuel: nat| rel(m, w, s, c) ==>
        (#[trigger] crun(m, b, w, c, target(bs, k, v, d) as nat, fuel) matches Some(o) ==> path_at(m, b, ox(w, o), v, cs, s.n, o.did, o.end))
}

/// The state both runs are in at the end of block `bb`'s statements.
proof fn lemma_body(m: MirCrate, b: Body, w: Env, s: St, c: Con, bb: usize, fuel: nat)
    requires rel(m, w, s, c), block(m, b, s, bb) is Some, crun(m, b, w, c, bb as nat, fuel) is Some,
    ensures fuel > 0, bb < b.blocks@.len(), ({
        let ss = b.blocks@[bb as int].statements@;
        let s1 = block(m, b, s, bb)->Some_0.0;
        &&& cstmts(m, b, c, ss, 0) is Some && stmts(m, b, s, ss, 0) == Some(s1)
        &&& rel(m, w, s1, cstmts(m, b, c, ss, 0)->Some_0) && s1.n == s.n
        &&& grows(cx(w, cstmts(m, b, c, ss, 0)->Some_0), ox(w, crun(m, b, w, c, bb as nat, fuel)->Some_0))
    }),
{
    let ss = b.blocks@[bb as int].statements@;
    lemma_stmts(m, b, w, s, c, ss, 0);
    let d = cstmts(m, b, c, ss, 0)->Some_0;
    // the same block from `d`, without its statements, runs on as this one does
    lemma_rest_grows(m, b, w, c, d, bb, fuel);
}

proof fn lemma_rest_grows(m: MirCrate, b: Body, w: Env, c: Con, d: Con, bb: usize, fuel: nat)
    requires crun(m, b, w, c, bb as nat, fuel) is Some, cstmts(m, b, c, b.blocks@[bb as int].statements@, 0) == Some(d),
    ensures grows(cx(w, d), ox(w, crun(m, b, w, c, bb as nat, fuel)->Some_0)),
{
    let f = (fuel - 1) as nat;
    match b.blocks@[bb as int].terminator.kind {
        TerminatorKind::Goto { target } => lemma_crun_grows(m, b, w, d, target as nat, f),
        TerminatorKind::SwitchInt { discr, targets } => lemma_crun_grows(m, b, w, d, switch_step(m, d.fr, discr, targets)->Jump_0, f),
        TerminatorKind::Drop { target, .. } => if (w.ret)(d.n) is Some { lemma_crun_grows(m, b, w, shaken(w, d, None), target as nat, f); },
        TerminatorKind::Call { destination, target, .. } => if (w.ret)(d.n) is Some && target is Some {
            let e = shaken(w, d, Some(destination.local));
            let e = Con { fr: with_locals(e.fr, e.fr.locals.update(destination.local as int, (w.ret)(d.n)->Some_0)), over: e.over || e.raws.contains(destination.local), ..e };
            lemma_crun_grows(m, b, w, e, target->Some_0 as nat, f);
        },
        _ => {},
    }
}

/// `target` is `switch_step`'s choice.
proof fn lemma_target(bs: Seq<(u128, usize)>, k: nat, v: u128, d: usize)
    ensures target(bs, k, v, d) == match find_from(bs, |br: (u128, BasicBlockIdx)| br.0 == v, k) { Some(j) => bs[j as int].1, None => d },
    decreases bs.len() - k,
{
    if k < bs.len() { lemma_target(bs, k + 1, v, d); }
}

proof fn lemma_switch_step(m: MirCrate, fr: Frame, x: Operand, tg: SwitchTargets)
    requires switch_step(m, fr, x, tg) is Jump,
    ensures eval_op(m, fr, x) matches Some((Val::Int(v), _, _)) && switch_step(m, fr, x, tg)->Jump_0 == target(tg.branches@, 0, v, tg.otherwise) as nat,
{
    lemma_target(tg.branches@, 0, eval_op(m, fr, x)->Some_0.0->Int_0, tg.otherwise);
}

pub proof fn lemma_go(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, t: usize, r: Tree)
    requires block(m, b, s0, bb) == Some((s1, Next::Go(t))), tells(m, b, s1, t, r),
    ensures tells(m, b, s0, bb, r),
{
    assert forall|w: Env, c: Con, fuel: nat| rel(m, w, s0, c) implies
        (#[trigger] crun(m, b, w, c, bb as nat, fuel) matches Some(o) ==> told(m, b, w, r, s0.n, o)) by {
        if crun(m, b, w, c, bb as nat, fuel) is Some {
            lemma_body(m, b, w, s0, c, bb, fuel);
            let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
            if let TerminatorKind::SwitchInt { discr, targets } = b.blocks@[bb as int].terminator.kind {
                lemma_switch_step(m, d.fr, discr, targets);
                lemma_operand(m, w, s1, d, discr);
            }
            assert(crun(m, b, w, d, t as nat, (fuel - 1) as nat) == crun(m, b, w, c, bb as nat, fuel));
        }
    }
}

pub proof fn lemma_switch(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, x: Term, bs: Seq<(u128, usize)>, d: usize, cs: Cases)
    requires block(m, b, s0, bb) == Some((s1, Next::Switch(x, bs, d))), tells_at(m, b, s1, bs, 0, d, cs),
    ensures tells(m, b, s0, bb, Tree::Match(Box::new(x), Box::new(cs))),
{
    let r = Tree::Match(Box::new(x), Box::new(cs));
    assert forall|w: Env, c: Con, fuel: nat| rel(m, w, s0, c) implies
        (#[trigger] crun(m, b, w, c, bb as nat, fuel) matches Some(o) ==> told(m, b, w, r, s0.n, o)) by {
        if crun(m, b, w, c, bb as nat, fuel) is Some {
            let o = crun(m, b, w, c, bb as nat, fuel)->Some_0;
            lemma_body(m, b, w, s0, c, bb, fuel);
            let e = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
            if let TerminatorKind::SwitchInt { discr, targets } = b.blocks@[bb as int].terminator.kind {
                lemma_switch_step(m, e.fr, discr, targets);
                lemma_operand(m, w, s1, e, discr);
                let v = eval_op(m, e.fr, discr)->Some_0.0->Int_0;
                lemma_fits_grow(m, cx(w, e), ox(w, o), x, Val::Int(v));
                lemma_asked_grow(m, b, cx(w, e), ox(w, o), x);
                assert(crun(m, b, w, e, target(bs, 0, v, d) as nat, (fuel - 1) as nat) == Some(o));
                assert(path_at(m, b, ox(w, o), v, cs, s1.n, o.did, o.end));
                assert(pick(v));
            }
        }
    }
}

pub proof fn lemma_case(m: MirCrate, b: Body, s: St, bs: Seq<(u128, usize)>, k: nat, d: usize, x: u64, t: Tree, r: Cases)
    requires k < bs.len(), bs[k as int].0 == x, tells(m, b, s, bs[k as int].1, t), tells_at(m, b, s, bs, k + 1, d, r),
    ensures tells_at(m, b, s, bs, k, d, Cases::Case(x, Box::new(t), Box::new(r))),
{
    let cs = Cases::Case(x, Box::new(t), Box::new(r));
    assert forall|w: Env, c: Con, v: u128, fuel: nat| rel(m, w, s, c) implies
        (#[trigger] crun(m, b, w, c, target(bs, k, v, d) as nat, fuel) matches Some(o) ==> path_at(m, b, ox(w, o), v, cs, s.n, o.did, o.end)) by {
        if v == x { assert(target(bs, k, v, d) == bs[k as int].1); }
        else { assert(target(bs, k, v, d) == target(bs, k + 1, v, d)); let z = crun(m, b, w, c, target(bs, k + 1, v, d) as nat, fuel); }
    }
}

pub proof fn lemma_else(m: MirCrate, b: Body, s: St, bs: Seq<(u128, usize)>, k: nat, d: usize, t: Tree)
    requires k >= bs.len(), tells(m, b, s, d, t),
    ensures tells_at(m, b, s, bs, k, d, Cases::Else(Box::new(t))),
{
}

pub proof fn lemma_end(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, n: Next, r: Tree)
    requires block(m, b, s0, bb) == Some((s1, n)),
        match n {
            Next::Return(x) => r == Tree::Return(x),
            Next::Never => r is Never,
            Next::Do(a, _, None) => r == Tree::Stop(a),
            _ => false,
        },
    ensures tells(m, b, s0, bb, r),
{
    assert forall|w: Env, c: Con, fuel: nat| rel(m, w, s0, c) implies
        (#[trigger] crun(m, b, w, c, bb as nat, fuel) matches Some(o) ==> told(m, b, w, r, s0.n, o)) by {
        if crun(m, b, w, c, bb as nat, fuel) is Some {
            match n {
                Next::Return(x) => lemma_end_return(m, b, w, s0, s1, c, bb, fuel, x),
                Next::Do(a, l, _) => lemma_end_stop(m, b, w, s0, s1, c, bb, fuel, a, l),
                _ => {},
            }
        }
    }
}

proof fn lemma_end_return(m: MirCrate, b: Body, w: Env, s0: St, s1: St, c: Con, bb: usize, fuel: nat, x: Option<Term>)
    requires block(m, b, s0, bb) == Some((s1, Next::Return(x))), rel(m, w, s0, c), crun(m, b, w, c, bb as nat, fuel) is Some,
    ensures told(m, b, w, Tree::Return(x), s0.n, crun(m, b, w, c, bb as nat, fuel)->Some_0),
{
    hide(shaped);
    hide(fits);
    let o = crun(m, b, w, c, bb as nat, fuel)->Some_0;
    lemma_body(m, b, w, s0, c, bb, fuel);
    let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
    if let Some(x) = x { lemma_fits_grow(m, cx(w, d), ox(w, o), x, d.fr.locals[0]); lemma_shaped_grow(m, b, cx(w, d), ox(w, o), x, b.locals@[0].ty); }
}

proof fn lemma_end_stop(m: MirCrate, b: Body, w: Env, s0: St, s1: St, c: Con, bb: usize, fuel: nat, a: Act, l: Option<usize>)
    requires block(m, b, s0, bb) == Some((s1, Next::Do(a, l, None))), rel(m, w, s0, c), crun(m, b, w, c, bb as nat, fuel) is Some,
    ensures told(m, b, w, Tree::Stop(a), s0.n, crun(m, b, w, c, bb as nat, fuel)->Some_0),
{
    hide(act_fits);
    hide(rel);
    hide(fits);
    lemma_body(m, b, w, s0, c, bb, fuel);
    let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
    lemma_did(m, b, w, s0, s1, c, d, bb, fuel, a, l, None);
}

/// What block `bb` calls or drops, named and done.
proof fn lemma_act(m: MirCrate, b: Body, w: Env, s: St, d: Con, bb: usize, a: Act, l: Option<usize>, t: Option<usize>, o: Out)
    requires bb < b.blocks@.len(), rel(m, w, s, d), grows(cx(w, d), ox(w, o)), o.did.len() > 0,
        match b.blocks@[bb as int].terminator.kind {
            TerminatorKind::Drop { place, .. } => !s.over && read(s, place) is Some && (place_ty(m, b, place) matches Some(u) && shaped(m, sn(b, s), read(s, place)->Some_0, u)) && a == Act::Drop(Box::new(read(s, place)->Some_0))
                && read_place(d.fr, place) is Some && o.did[0] == Did::Drop(read_place(d.fr, place)->Some_0.0, place_ty(m, b, place), d.over),
            TerminatorKind::Call { func: Operand::Constant(c), args, .. } => !s.over && item(m, c.const_.ty) is Some && operands(m, s, args@, 0) is Some
                && (op_tys(m, b, args@, 0) matches Some(us) && shapes(m, sn(b, s), operands(m, s, args@, 0)->Some_0, us))
                && a == Act::Call(item(m, c.const_.ty)->Some_0 as usize, Box::new(operands(m, s, args@, 0)->Some_0))
                && callee_of(m, Operand::Constant(c)) is Some && eval_ops(m, d.fr, args@, args@.len()) is Some
                && o.did[0] == Did::Call(callee_of(m, Operand::Constant(c))->Some_0.0, eval_ops(m, d.fr, args@, args@.len())->Some_0.0, op_tys(m, b, args@, 0), d.over),
            _ => false,
        },
    ensures act_fits(m, b, ox(w, o), a, o.did[0]),
{
    match b.blocks@[bb as int].terminator.kind {
        TerminatorKind::Drop { place, .. } => {
            lemma_read(m, w, s, d, place);
            lemma_fits_grow(m, cx(w, d), ox(w, o), read(s, place)->Some_0, read_place(d.fr, place)->Some_0.0);
            lemma_shaped_grow(m, b, cx(w, d), ox(w, o), read(s, place)->Some_0, place_ty(m, b, place)->Some_0);
        },
        TerminatorKind::Call { func: Operand::Constant(c), args, .. } => {
            lemma_operands(m, w, s, d, args@, 0);
            let vs = eval_ops(m, d.fr, args@, args@.len())->Some_0.0;
            assert(vs.subrange(0, args@.len() as int) =~= vs);
            lemma_fit_grow(m, cx(w, d), ox(w, o), operands(m, s, args@, 0)->Some_0, vs);
            lemma_shapes_grow(m, b, cx(w, d), ox(w, o), operands(m, s, args@, 0)->Some_0, op_tys(m, b, args@, 0)->Some_0);
            crate::look::lemma_find_spec(m.calls@, |r: Call| r.fn_ty == c.const_.ty);
            let k = find(m.calls@, |r: Call| r.fn_ty == c.const_.ty)->Some_0;
            let id = m.calls@[k as int].resolved->Some_0;
            crate::look::lemma_find_spec(m.insts@, |x: Inst| x.id == id);
            assert(inst_idx(m, id)->Some_0 < m.insts@.len());
            assert(m.insts.len() == m.insts@.len());
        },
        _ => {},
    }
}

/// The state after the call that came back.
proof fn lemma_back(m: MirCrate, w: Env, s: St, s2: St, d: Con, l: Option<usize>)
    requires rel(m, w, s, d), s.n < 1000, came_back(s, l) == Some(s2), (w.ret)(d.n) is Some,
    ensures rel(m, w, s2, resumed(w, d, l)), s2.n == s.n + 1,
{
    hide(rel);
    hide(shaken);
    hide(fits);
    lemma_shaken(m, w, s, d, l);
    let e = shaken(w, d, l);
    let s3 = moved_on(s, l);
    if let Some(l) = l {
        let v = (w.ret)(d.n)->Some_0;
        lemma_res(m, w, s, d);
        assert(rel(m, w, s3, e));
        reveal(rel);
        lemma_put(m, w, s3, e, s2, resumed(w, d, Some(l)), l, Term::Res(s.n as usize), v);
    }
}

proof fn lemma_res(m: MirCrate, w: Env, s: St, d: Con)
    requires rel(m, w, s, d), s.n < 1000, (w.ret)(d.n) is Some,
    ensures forall|x: Cx| x.w == w ==> #[trigger] fits(m, x, Term::Res(s.n as usize), (w.ret)(d.n)->Some_0),
{
}

pub open spec fn resumed(w: Env, d: Con, l: Option<usize>) -> Con {
    let e = shaken(w, d, l);
    match l { None => e, Some(l) => Con { fr: with_locals(e.fr, e.fr.locals.update(l as int, (w.ret)(d.n)->Some_0)), over: e.over || e.raws.contains(l), ..e } }
}

/// `crun` at a block that ends in a call or a drop.
proof fn lemma_crun_do(m: MirCrate, b: Body, w: Env, s: St, s0: St, c: Con, bb: usize, fuel: nat, a: Act, l: Option<usize>, t: usize)
    requires crun(m, b, w, c, bb as nat, fuel) is Some, block(m, b, s0, bb) == Some((s, Next::Do(a, l, Some(t)))),
        cstmts(m, b, c, b.blocks@[bb as int].statements@, 0) is Some,
    ensures fuel > 0, ({
        let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
        let o = crun(m, b, w, c, bb as nat, fuel)->Some_0;
        &&& o.did.len() > 0
        &&& match (w.ret)(d.n) {
            None => o.did.len() == 1 && o.end is Stopped,
            Some(_) => crun(m, b, w, resumed(w, d, l), t as nat, (fuel - 1) as nat) matches Some(p) && p.did == o.did.drop_first() && p.end == o.end
                && p.lent == o.lent && p.loans == o.loans && p.rets == o.rets,
        }
    }),
{
    hide(cstmts);
    hide(stmts);
    hide(shaken);
    hide(item);
    hide(operands);
    hide(eval_ops);
    hide(callee_of);
    hide(read_place);
    hide(read);
    hide(operand);
    hide(eval_op);
    hide(switch_step);
    hide(target);
    let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
    let o = crun(m, b, w, c, bb as nat, fuel)->Some_0;
    if (w.ret)(d.n) is Some {
        let p = crun(m, b, w, resumed(w, d, l), t as nat, (fuel - 1) as nat)->Some_0;
        assert(o.did.drop_first() =~= p.did);
    }
}

pub proof fn lemma_do(m: MirCrate, b: Body, s0: St, s1: St, s2: St, bb: usize, a: Act, l: Option<usize>, t: usize, r: Tree)
    requires block(m, b, s0, bb) == Some((s1, Next::Do(a, l, Some(t)))), s1.n < 1000, came_back(s1, l) == Some(s2), tells(m, b, s2, t, r),
    ensures tells(m, b, s0, bb, Tree::Do(a, Box::new(r))),
{
    let tr = Tree::Do(a, Box::new(r));
    assert forall|w: Env, c: Con, fuel: nat| rel(m, w, s0, c) implies
        (#[trigger] crun(m, b, w, c, bb as nat, fuel) matches Some(o) ==> told(m, b, w, tr, s0.n, o)) by {
        if crun(m, b, w, c, bb as nat, fuel) is Some { lemma_do1(m, b, w, s0, s1, s2, c, bb, fuel, a, l, t, r); }
    }
}

proof fn lemma_do1(m: MirCrate, b: Body, w: Env, s0: St, s1: St, s2: St, c: Con, bb: usize, fuel: nat, a: Act, l: Option<usize>, t: usize, r: Tree)
    requires block(m, b, s0, bb) == Some((s1, Next::Do(a, l, Some(t)))), s1.n < 1000, came_back(s1, l) == Some(s2), tells(m, b, s2, t, r),
        rel(m, w, s0, c), crun(m, b, w, c, bb as nat, fuel) is Some,
    ensures told(m, b, w, Tree::Do(a, Box::new(r)), s0.n, crun(m, b, w, c, bb as nat, fuel)->Some_0),
{
    hide(came_back);
    hide(rel);
    hide(act_fits);
    hide(fits);
    let o = crun(m, b, w, c, bb as nat, fuel)->Some_0;
    lemma_body(m, b, w, s0, c, bb, fuel);
    let d = cstmts(m, b, c, b.blocks@[bb as int].statements@, 0)->Some_0;
    lemma_crun_do(m, b, w, s1, s0, c, bb, fuel, a, l, t);
    lemma_did(m, b, w, s0, s1, c, d, bb, fuel, a, l, Some(t));
    assert(d.n == s1.n) by { reveal(rel); }
    if (w.ret)(d.n) is Some {
        lemma_back(m, w, s1, s2, d, l);
        let e = resumed(w, d, l);
        assert(told(m, b, w, r, s2.n, crun(m, b, w, e, t as nat, (fuel - 1) as nat)->Some_0));
    }
}

/// The first step of a run whose block ends in `a` is `a`.
proof fn lemma_did(m: MirCrate, b: Body, w: Env, s0: St, s: St, c: Con, d: Con, bb: usize, fuel: nat, a: Act, l: Option<usize>, t: Option<usize>)
    requires crun(m, b, w, c, bb as nat, fuel) is Some, block(m, b, s0, bb) == Some((s, Next::Do(a, l, t))), rel(m, w, s, d),
        cstmts(m, b, c, b.blocks@[bb as int].statements@, 0) == Some(d), grows(cx(w, d), ox(w, crun(m, b, w, c, bb as nat, fuel)->Some_0)),
    ensures act_fits(m, b, ox(w, crun(m, b, w, c, bb as nat, fuel)->Some_0), a, crun(m, b, w, c, bb as nat, fuel)->Some_0.did[0]),
{
    hide(act_fits);
    hide(fits);
    hide(grows);
    lemma_act(m, b, w, s, d, bb, a, l, t, crun(m, b, w, c, bb as nat, fuel)->Some_0);
}

pub proof fn lemma_entry(m: MirCrate, b: Body, w: Env)
    requires b.locals@.len() <= usize::MAX,
    ensures rel(m, w, entry(b), start(b, w)),
{
}

} // verus!
