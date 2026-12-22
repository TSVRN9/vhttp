//! The forwarder check (design §5.5's E7), the spec: what a fn of an unverified adapter (`crates/os`, `tools/ct-front`)
//! does, as the calls it makes, in order, with the value each argument has, and the value it returns.
//!
//! Design.
//! - An adapter is proved past its trait for ANY impl, so its impl must only forward. Rather than a table of expected
//!   traces in Verus and a checker for it, the check PRINTS each body's behaviour (`Tree`, `tree_text`) and requires the
//!   text to equal a reviewed file, `tools/ct-driver/expected-forward.txt`. The file is the table: one `fn` section per
//!   fn, read beside the trait's doc. No second copy of it exists in code, and nothing parses it.
//! - Values are symbolic (`Term`): a parameter, the result of call k, a constant, what is built from them, a part of one,
//!   a reference to one. A callee is a name (its full instance, generic arguments included) and never opened, not even
//!   another adapter fn, which has a section of its own.
//! - The claim (`behaves`) is about `sem`'s own steps, on values. `crun` runs the body with `sem`'s statements, places, constants,
//!   operands and switches; what is outside the body is an `Env`, any at all: the arguments, what each call returns or that it never
//!   does (a panic, an abort, a hang), and what a call leaves in memory it may reach. The calls made, with their values, are
//!   the run's `Did`s, and `told` says that the tree tells them: each value `fits` the term printed for it. The tree itself comes from
//!   a symbolic run (`fwd_sym`), which is proved to tell every `crun`, and which the claim does not name.
//! - `sem` gives calls bodies and has no raw pointers, so `crun` adds four rules, which are trusted:
//!   1. A call that comes back returns any value, leaves any value in every local lent to it or to a call before it, and behind the
//!      arguments' references, and changes no other local. Lent is a local whose `&mut`, `&raw const` or `&raw mut` was taken; under
//!      `&` a local keeps its value, as in `sem`.
//!   2. A raw address of a local is its location, as `&mut` of it is, and a cast from pointer to pointer keeps it.
//!   3. After a panic the body only drops (`quiet`); what those drops do is not told.
//!   4. A run that `sem` has no step for says nothing. `known` leaves only a value without its type's shape as the reason: every
//!      constant, operator, cast and terminator of the body, reached or not, has a rule.
//! - What the reader must see: that a raw pointer which a call makes from `&x` (`as_ptr`) is not used once x is written or gone (one the
//!   body makes itself is checked: `over`), and that a handle's name (a socket, a lock) still stands for the same thing.
//! - Refused, so that nothing passes unread: loops, closures, arithmetic, dyn, statics, unions made here, writes to a part of a
//!   local, constants with padding, and any statement or terminator not named in `stmt` and `block`.
//! - Coverage (`covered`): every fn item of the adapters' crates, and every instance their dumps hold, has a section. An
//!   unlisted fn changes the text; one that cannot be read fails the run. There is no way to list a fn as left out.
//! - What a section's names mean is the reader's: std's docs, `Sys`'s and `Os`'s, and the man pages. Variants are
//!   numbers: `Option` 0 None, 1 Some; `Result` 0 Ok, 1 Err. A bool is `0:1` or `1:1`.
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::digits;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, alloc_mem, callee_of, const_val, eval_op, eval_ops, exec_stmt, extend, inst_body, int_ty, op_ty, place_ty, read_place, rigid, switch_step, Step,
};
use crate::sem::PRes;
#[cfg(verus_keep_ghost)]
use crate::taint::dumps_are;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, get, with_locals, with_slots, Loc, Root, PE};
use ctcore::sem::{Frame, Val};
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use ctcore::syntax::BinOp as COp;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ values

/// A value of the run. Names are indices into the dump's tables (`adts`, `insts`) and allocation ids.
pub enum Term {
    /// Parameter `j`, from 1.
    Par(usize),
    /// What call `k` returned, from 0.
    Res(usize),
    /// What the run's `q`-th lent local holds after call `k`, both from 0.
    Kept(usize, usize),
    /// A constant of `w` bytes: (w, its little-endian number).
    Num(usize, u64),
    /// A constant of 16 bytes: the numbers of its two halves.
    Two(u64, u64),
    /// A reference to constant bytes (a string or byte-string literal).
    Lit(usize),
    /// The fn item `insts[i]`, as a value.
    Fn(usize),
    /// The unit struct `adts[a]`.
    Unit(usize),
    Tuple(Box<Terms>),
    Array(Box<Terms>),
    /// Variant `v` of `adts[a]`, with its fields.
    Adt(usize, usize, Box<Terms>),
    Fld(Box<Term>, usize),
    /// The value, seen as its variant `v`.
    As(Box<Term>, usize),
    Elem(Box<Term>, usize),
    /// The place an unknown reference points to; only ever under `Ref` or `Mut`.
    Star(Box<Term>),
    Ref(Box<Term>),
    Mut(Box<Term>),
    /// `&mut`, `&raw const` and `&raw mut` of the run's `q`-th lent local, which held the term then.
    MutAt(usize, Box<Term>),
    RawAt(usize, Box<Term>),
    RawMutAt(usize, Box<Term>),
    Cast(Box<Term>),
    /// The value, of the first integer type, as the second.
    Conv(Box<Term>, CTy, CTy),
    /// Which variant the value is.
    Tag(Box<Term>),
    Meta(Box<Term>),
    Eq(Box<Term>, Box<Term>),
    /// `&` of two integers or bools.
    And(Box<Term>, Box<Term>),
}

pub enum Terms { Nil, Cons(Box<Term>, Box<Terms>) }

pub open spec fn nth(ts: Terms, i: nat) -> Option<Term>
    decreases ts,
{
    match ts { Terms::Nil => None, Terms::Cons(t, r) => if i == 0 { Some(*t) } else { nth(*r, (i - 1) as nat) } }
}

/// The address of a place behind an unknown reference: it has no value here.
pub open spec fn far(t: Term) -> bool
    decreases t,
{
    match t { Term::Star(_) => true, Term::Fld(b, _) => far(*b), Term::As(b, _) => far(*b), Term::Elem(b, _) => far(*b), _ => false }
}

// ------------------------------------------------------------------ behaviours

/// One step seen from outside: a call of `insts[i]`, or the drop of a value (a call of its drop glue).
pub enum Act { Call(usize, Box<Terms>), Drop(Box<Term>) }

/// All a body can do: what it calls, how it goes on for each value it branches on, and what it returns.
pub enum Tree {
    Do(Act, Box<Tree>),
    /// A call that never returns (its type is `!`).
    Stop(Act),
    Match(Box<Term>, Box<Cases>),
    /// `None`: nothing was written to the return place, whose type is then zero-sized.
    Return(Option<Term>),
    /// rustc's own mark on a match arm no value reaches.
    Never,
}

pub enum Cases { Else(Box<Tree>), Case(u64, Box<Tree>, Box<Cases>) }

// ------------------------------------------------------------------ a run

/// Everything outside the body, any at all: what each local holds at the start (the arguments; the others are unset), what call
/// `n` returns (`None`: it does not come back), and what it leaves in local `l`, if that is lent, and behind the arguments'
/// references.
pub ghost struct Env {
    pub start: spec_fn(int) -> Val,
    pub ret: spec_fn(nat) -> Option<Val>,
    pub left: spec_fn(int, nat) -> Val,
    pub slots: spec_fn(nat) -> Seq<Val>,
}

/// The state: `sem`'s frame, how many calls were made, the lent locals in the order of their first loan, each loan (the local and
/// what it held), the locals whose raw address was taken, and whether one of these was written or went out of scope since.
pub ghost struct Con {
    pub fr: Frame,
    pub n: nat,
    pub lent: Seq<usize>,
    pub loans: Seq<(usize, Val)>,
    pub raws: Seq<usize>,
    pub over: bool,
}

/// What a call or a drop was given, and whether a raw-addressed local was written or gone by then.
pub ghost enum Did { Call(nat, Seq<Val>, bool), Drop(Val, bool) }

pub ghost enum End { Returned(Val), /** The last call did not come back. */ Stopped }

pub ghost struct Out { pub did: Seq<Did>, pub end: End, pub lent: Seq<usize>, pub loans: Seq<(usize, Val)> }

/// The number of `l` among the lent, from `k` on.
pub open spec fn lent_at(lent: Seq<usize>, l: usize, k: nat) -> Option<usize>
    decreases lent.len() - k,
{
    if k >= lent.len() { None } else if lent[k as int] == l { Some(k as usize) } else { lent_at(lent, l, k + 1) }
}

/// The lent, `l` among them.
pub open spec fn with_lent(lent: Seq<usize>, l: usize) -> Seq<usize> { if lent_at(lent, l, 0) is Some { lent } else { lent.push(l) } }

/// The address of a local.
pub open spec fn addr(l: usize) -> Val { Val::Mut(Loc { root: Root::Local(l as nat), path: seq![] }) }

/// Whole local `q` lent.
pub open spec fn loan(c: Con, q: usize) -> Con {
    if q < c.fr.locals.len() { Con { lent: with_lent(c.lent, q), loans: c.loans.push((q, c.fr.locals[q as int])), ..c } } else { c }
}

pub open spec fn is_raw_kind(k: Json) -> bool { k matches Json::Str(w) && (w@ == b"Const"@ || w@ == b"Mut"@) }

/// A statement: `sem`'s step, which has no raw pointers. Added here: a raw address of a local is its location, a cast of one
/// pointer to another keeps it, and what is lent is written down.
pub open spec fn cstep(m: MirCrate, b: Body, c: Con, s: Statement) -> Option<Con> {
    match s.kind {
        StatementKind::Assign(p, Rvalue::AddressOf(k, q)) =>
            if is_raw_kind(k) && p.projection@.len() == 0 && q.projection@.len() == 0 && p.local < c.fr.locals.len() && q.local < c.fr.locals.len() {
                let d = loan(c, q.local);
                Some(Con { fr: with_locals(d.fr, d.fr.locals.update(p.local as int, addr(q.local))), raws: d.raws.push(q.local), ..d })
            } else { None },
        StatementKind::Assign(p, Rvalue::Cast(CastKind::PtrToPtr, x, _)) =>
            match eval_op(m, c.fr, x) {
                Some((v, _, _)) => if p.projection@.len() == 0 && p.local < c.fr.locals.len() {
                    Some(Con { fr: with_locals(c.fr, c.fr.locals.update(p.local as int, v)), ..c })
                } else { None },
                None => None,
            },
        _ => match exec_stmt(m, b, c.fr, s) {
            Some((fr, _, _)) => match s.kind {
                // a loan of part of a local is outside
                StatementKind::Assign(_, Rvalue::Ref(_, BorrowKind::Mut { .. }, q)) =>
                    if q.projection@.len() == 0 { Some(Con { fr, ..loan(c, q.local) }) }
                    else if exists|i: int| 0 <= i < q.projection@.len() && #[trigger] q.projection@[i] is Deref { Some(Con { fr, ..c }) } else { None },
                _ => Some(Con { fr, ..c }),
            },
            None => None,
        },
    }
}

/// The local a statement writes, begins or ends.
pub open spec fn touches(s: Statement) -> Option<usize> {
    match s.kind { StatementKind::Assign(p, _) => Some(p.local), StatementKind::StorageLive(l) => Some(l), StatementKind::StorageDead(l) => Some(l), _ => None }
}

/// `cstep`, and whether a raw-addressed local is touched.
pub open spec fn cstmt(m: MirCrate, b: Body, c: Con, s: Statement) -> Option<Con> {
    match cstep(m, b, c, s) {
        Some(d) => Some(Con { over: c.over || (touches(s) matches Some(l) && c.raws.contains(l)), ..d }),
        None => None,
    }
}

pub open spec fn cstmts(m: MirCrate, b: Body, c: Con, ss: Seq<Statement>, k: nat) -> Option<Con>
    decreases ss.len() - k,
{
    if k >= ss.len() { Some(c) } else { match cstmt(m, b, c, ss[k as int]) { Some(d) => cstmts(m, b, d, ss, k + 1), None => None } }
}

/// After call `n` came back: whatever is lent, and whatever the arguments' references point to, is anything.
pub open spec fn shaken(w: Env, c: Con) -> Con {
    Con {
        fr: with_slots(
            with_locals(c.fr, Seq::new(c.fr.locals.len(), |i: int| if lent_at(c.lent, i as usize, 0) is Some { (w.left)(i, c.n) } else { c.fr.locals[i] })),
            (w.slots)(c.n),
        ),
        n: c.n + 1,
        ..c
    }
}

pub open spec fn over(c: Con, did: Seq<Did>, end: End) -> Out { Out { did, end, lent: c.lent, loans: c.loans } }

pub open spec fn first(a: Did, o: Out) -> Out { Out { did: seq![a] + o.did, ..o } }

/// The run from block `bb`. `None`: `sem` has no step (undefined behaviour, or outside the model), or more than `fuel` blocks.
pub open spec fn crun(m: MirCrate, b: Body, w: Env, c: Con, bb: nat, fuel: nat) -> Option<Out>
    decreases fuel,
{
    if fuel == 0 || bb >= b.blocks@.len() { None } else {
        let f = (fuel - 1) as nat;
        match cstmts(m, b, c, b.blocks@[bb as int].statements@, 0) {
            None => None,
            Some(c) => match b.blocks@[bb as int].terminator.kind {
                TerminatorKind::Goto { target } => crun(m, b, w, c, target as nat, f),
                TerminatorKind::SwitchInt { discr, targets } => match switch_step(m, c.fr, discr, targets) {
                    Step::Jump(t, _, _, _) => crun(m, b, w, c, t, f),
                    _ => None,
                },
                TerminatorKind::Return => if c.fr.locals.len() > 0 { Some(over(c, seq![], End::Returned(c.fr.locals[0]))) } else { None },
                TerminatorKind::Drop { place, target, .. } => match read_place(c.fr, place) {
                    Some((v, _)) => {
                        let a = Did::Drop(v, c.over);
                        if (w.ret)(c.n) is None { Some(over(c, seq![a], End::Stopped)) } else {
                            match crun(m, b, w, shaken(w, c), target as nat, f) { Some(o) => Some(first(a, o)), None => None }
                        }
                    },
                    None => None,
                },
                TerminatorKind::Call { func, args, destination, target, .. } =>
                    match (callee_of(m, func), eval_ops(m, c.fr, args@, args@.len())) {
                        (Some((i, _)), Some((vs, _, _))) => {
                            let a = Did::Call(i, vs, c.over);
                            match ((w.ret)(c.n), target) {
                                (Some(r), Some(t)) => if destination.projection@.len() == 0 && destination.local < c.fr.locals.len() {
                                    let d = shaken(w, c);
                                    let d = Con {
                                        fr: with_locals(d.fr, d.fr.locals.update(destination.local as int, r)),
                                        over: d.over || d.raws.contains(destination.local),
                                        ..d
                                    };
                                    match crun(m, b, w, d, t as nat, f) { Some(o) => Some(first(a, o)), None => None }
                                } else { None },
                                _ => Some(over(c, seq![a], End::Stopped)),
                            }
                        },
                        _ => None,
                    },
                _ => None,
            },
        }
    }
}

/// A body's start.
pub open spec fn start(b: Body, w: Env) -> Con {
    Con {
        fr: Frame { locals: Seq::new(b.locals@.len(), w.start), slots: (w.slots)(0) },
        n: 0, lent: seq![], loans: seq![], raws: seq![], over: false,
    }
}

// ------------------------------------------------------------------ what a tree says of a run

/// What terms are read in: the outside, and the run's loans.
pub ghost struct Cx { pub w: Env, pub lent: Seq<usize>, pub loans: Seq<(usize, Val)> }

/// Names the value an `exists` is about: always true.
pub open spec fn pick<A>(a: A) -> bool { true }

/// `v` is the discriminant of `x`, in one of the dump's types.
pub open spec fn discr_of(m: MirCrate, x: Val, v: Val) -> bool {
    exists|a: int| 0 <= a < m.adts@.len() && {
        let r = #[trigger] m.adts@[a];
        match r.kind {
            AdtKind::Enum => match x {
                Val::Adt(k, _) => k < r.variants@.len() && r.variants@[k as int].discr is Some && v == Val::Int(r.variants@[k as int].discr->Some_0),
                _ => r.variants@.len() == 1 && r.variants@[0].discr is Some && v == Val::Int(r.variants@[0].discr->Some_0),
            },
            _ => v == Val::Int(0),
        }
    }
}

/// `v` is a value of the name `t`. A name that only stands for something (a literal's bytes, a fn, a unit, a constant of two
/// halves) says nothing of `v`: what it is, is read off the text.
pub open spec fn fits(m: MirCrate, x: Cx, t: Term, v: Val) -> bool
    decreases t,
{
    match t {
        Term::Par(j) => v == (x.w.start)(j as int),
        Term::Res(k) => (x.w.ret)(k as nat) == Some(v),
        Term::Kept(q, k) => q < x.lent.len() && v == (x.w.left)(x.lent[q as int] as int, k as nat),
        Term::Num(_, n) => v == Val::Int(n as u128),
        Term::Two(_, _) | Term::Lit(_) | Term::Fn(_) | Term::Unit(_) => true,
        Term::Tuple(ts) => v matches Val::Tup(vs) && fit(m, x, *ts, vs),
        Term::Array(ts) => v matches Val::Arr(vs) && fit(m, x, *ts, vs),
        Term::Adt(_, k, ts) => v matches Val::Adt(j, vs) && j == k && fit(m, x, *ts, vs),
        Term::Fld(b, i) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Field(i as nat)),
        Term::As(b, k) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Variant(k as nat)),
        Term::Elem(b, i) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Index(i as nat)),
        // only ever under `Ref` and `Mut`
        Term::Star(_) => false,
        // what a reference into a place behind an unknown one holds is not told, but which place it is
        Term::Ref(b) => v matches Val::Shr(u) && if far(*b) { exists|r: PRes| #[trigger] pick(r) && at(m, x, *b, r) && (r matches PRes::Snap(z) ==> z == *u) }
            else { fits(m, x, *b, *u) },
        Term::Mut(b) => v matches Val::Mut(l) && at(m, x, *b, PRes::At(l)),
        Term::MutAt(q, b) | Term::RawAt(q, b) | Term::RawMutAt(q, b) => q < x.lent.len() && v == addr(x.lent[q as int])
            && exists|j: int| 0 <= j < x.loans.len() && (#[trigger] x.loans[j]).0 == x.lent[q as int] && fits(m, x, *b, x.loans[j].1),
        Term::Cast(b) => fits(m, x, *b, v),
        Term::Conv(b, f, g) => exists|n: u128| #[trigger] pick(n) && fits(m, x, *b, Val::Int(n)) && v == Val::Int(cast(f, g, n)),
        Term::Tag(b) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && discr_of(m, u, v),
        // behind a `&mut` the length is not told
        Term::Meta(b) => v is Int && exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u)
            && (u matches Val::Shr(p) ==> *p matches Val::Arr(vs) && v == Val::Int(vs.len() as u128)),
        Term::Eq(a, b) => exists|n: u128, k: u128, it: CTy| fits(m, x, *a, Val::Int(n)) && fits(m, x, *b, Val::Int(k))
            && v == Val::Int(#[trigger] binop(COp::Eq, it, n, k)),
        Term::And(a, b) => exists|n: u128, k: u128, it: CTy| fits(m, x, *a, Val::Int(n)) && fits(m, x, *b, Val::Int(k))
            && v == Val::Int(#[trigger] binop(COp::BitAnd, it, n, k)),
    }
}

pub open spec fn fit(m: MirCrate, x: Cx, ts: Terms, vs: Seq<Val>) -> bool
    decreases ts,
{
    match ts { Terms::Nil => vs.len() == 0, Terms::Cons(t, r) => vs.len() > 0 && fits(m, x, *t, vs[0]) && fit(m, x, *r, vs.drop_first()) }
}

/// `r` is the place the `far` name `t` is of: a part of what an unknown reference points to.
pub open spec fn at(m: MirCrate, x: Cx, t: Term, r: PRes) -> bool
    decreases t,
{
    match t {
        Term::Star(b) => exists|v: Val| #[trigger] pick(v) && fits(m, x, *b, v) && match v { Val::Mut(l) => r == PRes::At(l), Val::Shr(u) => r == PRes::Snap(*u), _ => false },
        Term::Fld(b, i) => exists|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Field(i as nat)),
        Term::As(b, k) => exists|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Variant(k as nat)),
        Term::Elem(b, i) => exists|q: PRes| #[trigger] pick(q) && at(m, x, *b, q) && r == extend(q, PE::Index(i as nat)),
        _ => false,
    }
}

/// Step `d` is the one `a` tells, and every raw-addressed local is still there, unwritten by the body.
pub open spec fn act_fits(m: MirCrate, x: Cx, a: Act, d: Did) -> bool {
    match (a, d) {
        (Act::Call(i, ts), Did::Call(j, vs, late)) => j == i && fit(m, x, *ts, vs) && !late,
        (Act::Drop(t), Did::Drop(v, late)) => fits(m, x, *t, v) && !late,
        _ => false,
    }
}

/// The steps `did`, and the end after them, are a way through tree `t`, `n` calls having been made.
pub open spec fn path(m: MirCrate, x: Cx, t: Tree, n: nat, did: Seq<Did>, end: End) -> bool
    decreases t,
{
    match t {
        Tree::Do(a, t2) => did.len() > 0 && act_fits(m, x, a, did[0]) && if (x.w.ret)(n) is None { did.len() == 1 && end is Stopped }
            else { path(m, x, *t2, n + 1, did.drop_first(), end) },
        Tree::Stop(a) => did.len() == 1 && act_fits(m, x, a, did[0]) && end is Stopped,
        Tree::Match(b, cs) => exists|v: u128| #[trigger] pick(v) && fits(m, x, *b, Val::Int(v)) && path_at(m, x, v, *cs, n, did, end),
        Tree::Return(None) => did.len() == 0 && end is Returned,
        Tree::Return(Some(b)) => did.len() == 0 && (end matches End::Returned(v) && fits(m, x, b, v)),
        Tree::Never => false,
    }
}

/// The first case that names `v`, else the rest.
pub open spec fn path_at(m: MirCrate, x: Cx, v: u128, cs: Cases, n: nat, did: Seq<Did>, end: End) -> bool
    decreases cs,
{
    match cs { Cases::Else(t) => path(m, x, *t, n, did, end), Cases::Case(k, t, r) => if v == k { path(m, x, *t, n, did, end) } else { path_at(m, x, v, *r, n, did, end) } }
}

pub open spec fn told(m: MirCrate, w: Env, t: Tree, n: nat, o: Out) -> bool { path(m, Cx { w, lent: o.lent, loans: o.loans }, t, n, o.did, o.end) }

// ------------------------------------------------------------------ no step is missing

/// An `Unsize` of a reference to an array into one to a slice, as `sem::rv_cast` has it.
pub open spec fn to_slice(m: MirCrate, from: Option<Ty>, to: Ty) -> bool {
    from matches Some(f) && rigid(m, f) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, to) matches Some(RigidTy::Ref(_, q, _))
        && rigid(m, p) matches Some(RigidTy::Array(_, _)) && rigid(m, q) matches Some(RigidTy::Slice(_))
}

pub open spec fn known_op(m: MirCrate, o: Operand) -> bool {
    match o { Operand::Copy(_) | Operand::Move(_) => true, Operand::Constant(c) => const_val(m, c) is Some, _ => false }
}

pub open spec fn known_ops(m: MirCrate, os: Seq<Operand>) -> bool { forall|k: int| 0 <= k < os.len() ==> known_op(m, #[trigger] os[k]) }

pub open spec fn int_op(m: MirCrate, b: Body, o: Operand) -> bool { op_ty(m, b, o) matches Some(t) && int_ty(m, t) is Some }

pub open spec fn slice_ref(m: MirCrate, t: Option<Ty>) -> bool {
    t matches Some(t) && rigid(m, t) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, p) matches Some(RigidTy::Slice(_))
}

/// An enum each of whose variants has a discriminant, or a struct.
pub open spec fn known_adt(a: Adt) -> bool {
    a.kind is Struct || (a.kind is Enum && forall|k: int| 0 <= k < a.variants@.len() ==> (#[trigger] a.variants@[k]).discr is Some)
}

pub open spec fn known_rv(m: MirCrate, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(o, _) => known_op(m, o),
        Rvalue::CopyForDeref(_) => true,
        Rvalue::Aggregate(k, os) => known_ops(m, os@) && (k is Array || k is Tuple || k matches AggregateKind::Adt(_, _, _, _, None)),
        Rvalue::Ref(_, k, _) => k is Shared || k is Mut,
        Rvalue::AddressOf(k, _) => is_raw_kind(k),
        Rvalue::Discriminant(p) => place_ty(m, b, p) matches Some(t) && adt_row(m, t) matches Some(a) && known_adt(a),
        Rvalue::Cast(k, o, to) => known_op(m, o) && match k {
            CastKind::PtrToPtr => true,
            CastKind::IntToInt => int_op(m, b, o) && int_ty(m, to) is Some,
            CastKind::PointerCoercion(PointerCoercion::Unsize) => to_slice(m, op_ty(m, b, o), to),
            _ => false,
        },
        Rvalue::BinaryOp(op, x, y) => (op is Eq || op is BitAnd) && known_op(m, x) && known_op(m, y) && int_op(m, b, x) && int_op(m, b, y),
        Rvalue::UnaryOp(op, x) => op is PtrMetadata && known_op(m, x) && slice_ref(m, op_ty(m, b, x)),
        _ => false,
    }
}

pub open spec fn known_stmt(m: MirCrate, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => p.projection@.len() == 0 && p.local < b.locals@.len() && known_rv(m, b, rv),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        _ => false,
    }
}

pub open spec fn known_term(m: MirCrate, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Goto { .. } | TerminatorKind::Return | TerminatorKind::Drop { .. } | TerminatorKind::Unreachable | TerminatorKind::Resume
        | TerminatorKind::Abort => true,
        TerminatorKind::SwitchInt { discr, .. } => known_op(m, discr),
        TerminatorKind::Call { func, args, destination, .. } => callee_of(m, func) is Some && known_ops(m, args@)
            && destination.projection@.len() == 0 && destination.local < b.locals@.len(),
        _ => false,
    }
}

pub open spec fn known_block(m: MirCrate, b: Body, k: BasicBlock) -> bool {
    known_term(m, b, k.terminator.kind) && forall|i: int| 0 <= i < k.statements@.len() ==> known_stmt(m, b, #[trigger] k.statements@[i])
}

/// **`crun` has a rule for all `b` holds**: each constant has a value, each operator and cast is one of `sem`'s at `sem`'s types, or one
/// `cstmt` adds. So where `crun` has no step, an operand's value does not have the shape its type gives it: undefined behaviour
/// (that a well-typed run of `sem` never gets there is no theorem here: it is what `sem` is trusted to be, P-MIR).
pub open spec fn known(m: MirCrate, b: Body) -> bool { forall|k: int| 0 <= k < b.blocks@.len() ==> known_block(m, b, #[trigger] b.blocks@[k]) }

// ------------------------------------------------------------------ after a panic

/// After a panic goes to `u`, a block of `q` or out of the fn (or the process aborts).
pub open spec fn unwinds(u: Json, q: Seq<bool>) -> bool {
    match u {
        Json::Str(w) => w@ == b"Continue"@ || w@ == b"Unreachable"@ || w@ == b"Terminate"@,
        Json::Obj(f) => f@.len() == 1 && f@[0].0@ == b"Cleanup"@ && (f@[0].1 matches Json::Num(false, k) && k < q.len() && q[k as int]),
        _ => false,
    }
}

/// Terminator `t` of a block of `q` (`cl`) or of any other: a panic goes to `q`; and inside `q`, no call, and on to `q`.
pub open spec fn quiet_term(t: TerminatorKind, q: Seq<bool>, cl: bool) -> bool {
    match t {
        TerminatorKind::Goto { target } => cl ==> target < q.len() && q[target as int],
        TerminatorKind::SwitchInt { targets, .. } => cl ==> targets.otherwise < q.len() && q[targets.otherwise as int]
            && forall|k: int| 0 <= k < targets.branches@.len() ==> (#[trigger] targets.branches@[k]).1 < q.len() && q[targets.branches@[k].1 as int],
        TerminatorKind::Drop { target, unwind, .. } => unwinds(unwind, q) && (cl ==> target < q.len() && q[target as int]),
        TerminatorKind::Call { unwind, .. } => !cl && unwinds(unwind, q),
        TerminatorKind::Return => !cl,
        TerminatorKind::Resume | TerminatorKind::Abort | TerminatorKind::Unreachable => true,
        _ => false,
    }
}

/// Every panic goes to a block of `q`, and `q` is closed under going on and holds no block that calls or returns.
pub open spec fn closed(b: Body, q: Seq<bool>) -> bool {
    q.len() == b.blocks@.len() && forall|k: int| 0 <= k < q.len() ==> quiet_term((#[trigger] b.blocks@[k]).terminator.kind, q, q[k])
}

/// **After a panic the body makes no call but drops.**
pub open spec fn quiet(b: Body) -> bool { exists|q: Seq<bool>| closed(b, q) }

/// **`t` is what `insts[i]` does**: whatever is outside, every run `sem` has a step for all the way is one `t` tells, and after
/// a panic the body only drops.
pub open spec fn behaves(m: MirCrate, i: nat, t: Tree) -> bool {
    inst_body(m, i) matches Some(b) && b.spread_arg is None && quiet(b) && known(m, b)
        && forall|w: Env, fuel: nat| (#[trigger] crun(m, b, w, start(b, w), 0, fuel)) matches Some(o) ==> told(m, w, t, 0, o)
}

// ------------------------------------------------------------------ the text

pub open spec fn hexd(n: u8) -> u8 { if n < 10 { (48 + n) as u8 } else { (87 + n) as u8 } }

/// Printable ASCII but `"` and `\` as it is, any other byte as `\xHH`, an unset one (`lit` admits none) as `\?`.
pub open spec fn quote(b: Option<u8>) -> Seq<u8> {
    match b {
        Some(b) => if 32 <= b && b < 127 && b != 34 && b != 92 { seq![b] } else { seq![92u8, 120u8, hexd(b / 16), hexd(b % 16)] },
        None => seq![92u8, 63u8],
    }
}

pub open spec fn quoted(bs: Seq<Option<u8>>) -> Seq<u8>
    decreases bs.len(),
{
    if bs.len() == 0 { seq![] } else { quoted(bs.drop_last()) + quote(bs.last()) }
}

pub open spec fn inst_name(m: MirCrate, i: usize) -> Seq<u8> { if i < m.insts@.len() { m.insts@[i as int].name@ } else { seq![] } }

pub open spec fn adt_name(m: MirCrate, a: usize) -> Seq<u8> { if a < m.adts@.len() { m.adts@[a as int].name@ } else { seq![] } }

pub open spec fn lit_text(m: MirCrate, id: usize) -> Seq<u8> { match alloc_mem(m, id) { Some(a) => quoted(a.bytes@), None => seq![] } }

pub open spec fn ity_text(it: CTy) -> Seq<u8> {
    match it {
        CTy::U8 => b"u8"@, CTy::U16 => b"u16"@, CTy::U32 => b"u32"@, CTy::U64 => b"u64"@,
        CTy::U128 => b"u128"@, CTy::Usize => b"usize"@, CTy::I8 => b"i8"@, CTy::I16 => b"i16"@,
        CTy::I32 => b"i32"@, CTy::I64 => b"i64"@, CTy::I128 => b"i128"@, CTy::Isize => b"isize"@,
        CTy::Bool => b"bool"@,
    }
}

pub open spec fn term_text(m: MirCrate, t: Term) -> Seq<u8>
    decreases t,
{
    match t {
        Term::Par(j) => b"p"@ + digits(j as nat),
        Term::Res(k) => b"r"@ + digits(k as nat),
        Term::Kept(q, k) => b"#"@ + digits(q as nat) + b"@r"@ + digits(k as nat),
        Term::Num(w, v) => digits(v as nat) + b":"@ + digits(w as nat),
        Term::Two(x, y) => digits(x as nat) + b"+"@ + digits(y as nat) + b":16"@,
        Term::Lit(id) => b"&\""@ + lit_text(m, id) + b"\""@,
        Term::Fn(i) => b"fn "@ + inst_name(m, i),
        Term::Unit(a) => adt_name(m, a),
        Term::Tuple(ts) => b"("@ + terms_text(m, *ts) + b")"@,
        Term::Array(ts) => b"["@ + terms_text(m, *ts) + b"]"@,
        Term::Adt(a, v, ts) => adt_name(m, a) + b"#"@ + digits(v as nat) + b"("@ + terms_text(m, *ts) + b")"@,
        Term::Fld(b, i) => term_text(m, *b) + b"."@ + digits(i as nat),
        Term::As(b, v) => b"("@ + term_text(m, *b) + b" as #"@ + digits(v as nat) + b")"@,
        Term::Elem(b, i) => term_text(m, *b) + b"["@ + digits(i as nat) + b"]"@,
        Term::Star(b) => b"(*"@ + term_text(m, *b) + b")"@,
        Term::Ref(b) => b"&"@ + term_text(m, *b),
        Term::Mut(b) => b"&mut "@ + term_text(m, *b),
        Term::MutAt(q, b) => b"&mut#"@ + digits(q as nat) + b" "@ + term_text(m, *b),
        Term::RawAt(q, b) => b"&raw#"@ + digits(q as nat) + b" "@ + term_text(m, *b),
        Term::RawMutAt(q, b) => b"&raw mut#"@ + digits(q as nat) + b" "@ + term_text(m, *b),
        Term::Conv(b, f, it) => b"("@ + term_text(m, *b) + b": "@ + ity_text(f) + b" as "@ + ity_text(it) + b")"@,
        Term::Cast(b) => b"cast("@ + term_text(m, *b) + b")"@,
        Term::Tag(b) => b"tag("@ + term_text(m, *b) + b")"@,
        Term::Meta(b) => b"len("@ + term_text(m, *b) + b")"@,
        Term::Eq(a, b) => b"eq("@ + term_text(m, *a) + b", "@ + term_text(m, *b) + b")"@,
        Term::And(a, b) => b"and("@ + term_text(m, *a) + b", "@ + term_text(m, *b) + b")"@,
    }
}

pub open spec fn terms_text(m: MirCrate, ts: Terms) -> Seq<u8>
    decreases ts,
{
    match ts {
        Terms::Nil => seq![],
        Terms::Cons(t, r) => term_text(m, *t) + if *r is Nil { Seq::<u8>::empty() } else { b", "@ + terms_text(m, *r) },
    }
}

pub open spec fn act_text(m: MirCrate, a: Act) -> Seq<u8> {
    match a { Act::Call(i, ts) => inst_name(m, i) + b"("@ + terms_text(m, *ts) + b")"@, Act::Drop(t) => b"drop "@ + term_text(m, *t) }
}

/// Call `n`'s line starts `rn = `; a drop's result has no name.
pub open spec fn bind_text(a: Act, n: nat) -> Seq<u8> { match a { Act::Call(_, _) => b"r"@ + digits(n) + b" = "@, Act::Drop(_) => seq![] } }

pub open spec fn pad(d: nat) -> Seq<u8> { Seq::new(d, |_i: int| 32u8) }

/// Tree `t`, `n` calls having been made, at depth `d`.
pub open spec fn tree_text(m: MirCrate, t: Tree, n: nat, d: nat) -> Seq<u8>
    decreases t,
{
    match t {
        Tree::Do(a, t2) => pad(d) + bind_text(a, n) + act_text(m, a) + b"\n"@ + tree_text(m, *t2, n + 1, d),
        Tree::Stop(a) => pad(d) + act_text(m, a) + b" never returns\n"@,
        Tree::Match(x, cs) => pad(d) + b"match "@ + term_text(m, *x) + b"\n"@ + cases_text(m, *cs, n, d + 1),
        Tree::Return(None) => pad(d) + b"return\n"@,
        Tree::Return(Some(x)) => pad(d) + b"return "@ + term_text(m, x) + b"\n"@,
        Tree::Never => pad(d) + b"unreachable\n"@,
    }
}

pub open spec fn cases_text(m: MirCrate, cs: Cases, n: nat, d: nat) -> Seq<u8>
    decreases cs,
{
    match cs {
        Cases::Else(t) => pad(d) + b"else\n"@ + tree_text(m, *t, n, d + 1),
        Cases::Case(v, t, r) => pad(d) + digits(v as nat) + b"\n"@ + tree_text(m, *t, n, d + 1) + cases_text(m, *r, n, d),
    }
}

pub open spec fn section(m: MirCrate, i: nat, t: Tree) -> Seq<u8> { b"fn "@ + inst_name(m, i as usize) + b"\n"@ + tree_text(m, t, 0, 1) }

// ------------------------------------------------------------------ the claim

/// Section `i` of the report: dump `y`'s instance `i` does `t`.
pub ghost struct Sec { pub y: int, pub i: nat, pub t: Tree }

pub open spec fn secs_text(ms: Seq<MirCrate>, ss: Seq<Sec>) -> Seq<u8>
    decreases ss.len(),
{
    if ss.len() == 0 { seq![] } else { secs_text(ms, ss.drop_last()) + section(ms[ss.last().y], ss.last().i, ss.last().t) }
}

/// Instance `i` of dump `y` is a fn of that dump's own crate.
pub open spec fn own(ms: Seq<MirCrate>, y: int, i: int) -> bool { ms[y].insts@[i].krate@ == ms[y].crate_name@ }

/// Some section is of the fn whose path without generic arguments is `k`.
pub open spec fn has_sec(ms: Seq<MirCrate>, ss: Seq<Sec>, k: Seq<u8>) -> bool {
    exists|x: int| 0 <= x < ss.len() && ms[(#[trigger] ss[x]).y].insts@[ss[x].i as int].key@ == k
}

/// **Coverage**: each dump's own instances have a section each, or, when this dump holds no body for one, its fn has one;
/// and so has every fn item of the crate (one that is never used has no instance, and fails).
pub open spec fn covered(ms: Seq<MirCrate>, ss: Seq<Sec>) -> bool {
    &&& forall|y: int, i: int| 0 <= y < ms.len() && 0 <= i < ms[y].insts@.len() && #[trigger] own(ms, y, i) ==>
        if inst_body(ms[y], i as nat) is Some { exists|x: int| 0 <= x < ss.len() && (#[trigger] ss[x]).y == y && ss[x].i == i }
        else { has_sec(ms, ss, ms[y].insts@[i].key@) }
    &&& forall|y: int, k: int| 0 <= y < ms.len() && 0 <= k < ms[y].items@.len() ==> has_sec(ms, ss, (#[trigger] ms[y].items@[k]).name@)
}

pub open spec fn fwd_wit(dumps: Seq<Seq<u8>>, out: Seq<u8>, ms: Seq<MirCrate>, ss: Seq<Sec>) -> bool {
    &&& dumps_are(dumps, ms)
    &&& out == secs_text(ms, ss)
    &&& forall|x: int| 0 <= x < ss.len() ==> 0 <= (#[trigger] ss[x]).y < ms.len() && behaves(ms[ss[x].y], ss[x].i, ss[x].t)
    &&& covered(ms, ss)
}

/// The lines of `t` that do not start with `#`.
pub open spec fn bare(ls: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { bare(ls.drop_last()) + if starts(ls.last(), b"#"@) { Seq::<Seq<u8>>::empty() } else { seq![ls.last()] } }
}

/// **What the check claims** of the adapters' dumps: `out` is one section per fn, each the whole behaviour of that fn's
/// body, no fn is missing, and, when `ok`, `out` is the reviewed file `pin` (its `#` lines aside).
pub open spec fn forwards(dumps: Seq<Seq<u8>>, pin: Seq<u8>, out: Seq<u8>, ok: bool) -> bool {
    &&& exists|ms: Seq<MirCrate>, ss: Seq<Sec>| fwd_wit(dumps, out, ms, ss)
    &&& ok ==> bare(split(pin, 10u8)) == split(out, 10u8)
}

} // verus!
