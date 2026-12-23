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
//!      `&` a local keeps its value, as in `sem` (but see cells below).
//!   2. A raw address of a local is its location, as `&mut` of it is.
//!   3. After a panic the body only drops (`quiet`); what those drops do is not told.
//!   4. A run that `sem` has no step for says nothing. `known` leaves only a value without its type's shape as the reason: every
//!      constant, place, operator, cast and terminator of the body, reached or not, has a rule, and there is no loop.
//! - `sem`'s values do not hold which fn item or unit struct a constant is, the type of a constant or of a struct built here, or which of
//!   `&mut`, `&raw const` and `&raw mut` an address is. The body's types do: each step has the types the body gives what it hands over,
//!   and every name printed is the name of its type (`shaped`). In a conversion `(x: T as U)` and in `tag(x: T)`, `T` is the type the
//!   body gives `x` (`ty_of`): its parameter's, that of the local a call's result went to, the lent local's, or a part of one. A term
//!   whose names no type settles is refused.
//! - What the reader must see:
//!   - A lent local is shown as it was when lent, `/k` calls having been made. Calls `k` and later came between, and rule 1 lets each
//!     write it: that one which was not given its address did not, is to be seen from what they are.
//!   - Writes to locals and the ends of their scopes are not shown. A pointer that a call makes from `&x` or `&mut x` (`as_ptr`) may
//!     outlive x's value; only an address the body takes with `&raw` is checked for that (`over`).
//!   - A type with a cell in it (`Cell`, an atomic, a lock, a handle) can change under `&`: its name then stands for the thing, not for
//!     what it holds.
//! - Refused, so that nothing passes unread: loops, closures, arithmetic, comparisons, dyn, statics, unions made here, writes to a part of a
//!   local, constants with padding, and any statement or terminator not named in `stmt` and `block`.
//! - Coverage (`covered`): every fn item of the adapters' crates, and every instance their dumps hold, has a section. An
//!   unlisted fn changes the text; one that cannot be read fails the run. There is no way to list a fn as left out.
//! - What a section's names mean is the reader's: std's docs, `Sys`'s and `Os`'s, and the man pages. Variants are
//!   numbers: `Option` 0 None, 1 Some; `Result` 0 Ok, 1 Err. A bool is `0:1` or `1:1`.
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::digits;
#[cfg(verus_keep_ghost)]
use crate::lower_fn::succ_seq;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, alloc_mem, callee_of, const_val, eval_op, eval_ops, exec_stmt, extend, find, ibytes, inst_body, int_ty, inst_idx, op_ty, place_ty, proj_ty, read_place, rigid,
    switch_step, Step,
};
use crate::sem::PRes;
#[cfg(verus_keep_ghost)]
use crate::taint::dumps_are;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{cast, get, with_locals, with_slots, Loc, Root, PE};
use ctcore::sem::{Frame, Val};
use ctcore::syntax::IntTy as CTy;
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
    /// A constant of 16 bytes: the numbers of its two halves. Here and in the next three, the last is the constant's type.
    Two(u64, u64, Ty),
    /// A reference to constant bytes (a string or byte-string literal).
    Lit(usize, Ty),
    /// The fn item `insts[i]`, as a value.
    Fn(usize, Ty),
    /// The unit struct `adts[a]`.
    Unit(usize, Ty),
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
    /// `&mut`, `&raw const` and `&raw mut` of the run's `q`-th lent local, taken when `k` calls had been made: it held the term then.
    MutAt(usize, usize, Box<Term>),
    RawAt(usize, usize, Box<Term>),
    RawMutAt(usize, usize, Box<Term>),
    /// A reference to an array, of the type given, as one to a slice.
    Cast(Box<Term>, Ty),
    /// The value, of the first integer type, as the second.
    Conv(Box<Term>, CTy, CTy),
    /// The discriminant of the value, of type `adts[a]`.
    Tag(Box<Term>, usize),
    Meta(Box<Term>),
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
    /// `None`: nothing was written to the return place.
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

/// The state: `sem`'s frame, how many calls were made, the lent locals in the order of their first loan, each loan (the local, how many
/// calls had been made and what it held), the locals whose raw address was taken, whether one of these was written or went out of scope
/// since, and the local each call's result went to.
pub ghost struct Con {
    pub fr: Frame,
    pub n: nat,
    pub lent: Seq<usize>,
    pub loans: Seq<(usize, nat, Val)>,
    pub raws: Seq<usize>,
    pub over: bool,
    pub rets: Seq<Option<usize>>,
}

/// What a call or a drop was given, the types the body gives that, and whether a raw-addressed local was written or gone by then.
pub ghost enum Did { Call(nat, Seq<Val>, Option<Seq<Ty>>, bool), Drop(Val, Option<Ty>, bool) }

/// `Returned`: the value, and the fn's return type.
pub ghost enum End { Returned(Val, Ty), /** The last call did not come back. */ Stopped }

pub ghost struct Out { pub did: Seq<Did>, pub end: End, pub lent: Seq<usize>, pub loans: Seq<(usize, nat, Val)>, pub rets: Seq<Option<usize>> }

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
    if q < c.fr.locals.len() { Con { lent: with_lent(c.lent, q), loans: c.loans.push((q, c.n, c.fr.locals[q as int])), ..c } } else { c }
}

pub open spec fn derefs(ps: Seq<ProjectionElem>) -> bool { exists|i: int| 0 <= i < ps.len() && #[trigger] ps[i] is Deref }

pub open spec fn is_raw_kind(k: Json) -> bool { k matches Json::Str(w) && (w@ == b"Const"@ || w@ == b"Mut"@) }

/// The types of the operands from `k` on.
pub open spec fn op_tys(m: MirCrate, b: Body, os: Seq<Operand>, k: nat) -> Option<Seq<Ty>>
    decreases os.len() - k,
{
    if k >= os.len() { Some(seq![]) } else {
        match (op_ty(m, b, os[k as int]), op_tys(m, b, os, k + 1)) { (Some(t), Some(r)) => Some(seq![t] + r), _ => None }
    }
}

/// A statement: `sem`'s step, which has no raw pointers. Added here: a raw address of a local is its location, and what is lent is
/// written down.
pub open spec fn cstep(m: MirCrate, b: Body, c: Con, s: Statement) -> Option<Con> {
    match s.kind {
        StatementKind::Assign(p, Rvalue::AddressOf(k, q)) =>
            if is_raw_kind(k) && p.projection@.len() == 0 && q.projection@.len() == 0 && p.local < c.fr.locals.len() && q.local < c.fr.locals.len() {
                let d = loan(c, q.local);
                Some(Con { fr: with_locals(d.fr, d.fr.locals.update(p.local as int, addr(q.local))), raws: d.raws.push(q.local), ..d })
            } else { None },
        _ => match exec_stmt(m, b, c.fr, s) {
            Some((fr, _, _)) => match s.kind {
                // a loan of part of a local is outside
                StatementKind::Assign(_, Rvalue::Ref(_, BorrowKind::Mut { .. }, q)) =>
                    if q.projection@.len() == 0 { Some(Con { fr, ..loan(c, q.local) }) }
                    else if derefs(q.projection@) { Some(Con { fr, ..c }) } else { None },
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

/// After call `n` came back, its result for local `d`: whatever is lent, and whatever the arguments' references point to, is anything.
pub open spec fn shaken(w: Env, c: Con, d: Option<usize>) -> Con {
    Con {
        fr: with_slots(
            with_locals(c.fr, Seq::new(c.fr.locals.len(), |i: int| if lent_at(c.lent, i as usize, 0) is Some { (w.left)(i, c.n) } else { c.fr.locals[i] })),
            (w.slots)(c.n),
        ),
        n: c.n + 1,
        rets: c.rets.push(d),
        ..c
    }
}

pub open spec fn over(c: Con, did: Seq<Did>, end: End) -> Out { Out { did, end, lent: c.lent, loans: c.loans, rets: c.rets } }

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
                TerminatorKind::Return => if c.fr.locals.len() > 0 && b.locals@.len() > 0 { Some(over(c, seq![], End::Returned(c.fr.locals[0], b.locals@[0].ty))) } else { None },
                TerminatorKind::Drop { place, target, .. } => match read_place(c.fr, place) {
                    Some((v, _)) => {
                        let a = Did::Drop(v, place_ty(m, b, place), c.over);
                        if (w.ret)(c.n) is None { Some(over(c, seq![a], End::Stopped)) } else {
                            match crun(m, b, w, shaken(w, c, None), target as nat, f) { Some(o) => Some(first(a, o)), None => None }
                        }
                    },
                    None => None,
                },
                TerminatorKind::Call { func, args, destination, target, .. } =>
                    match (callee_of(m, func), eval_ops(m, c.fr, args@, args@.len())) {
                        (Some((i, _)), Some((vs, _, _))) => {
                            let a = Did::Call(i, vs, op_tys(m, b, args@, 0), c.over);
                            match ((w.ret)(c.n), target) {
                                (Some(r), Some(t)) => if destination.projection@.len() == 0 && destination.local < c.fr.locals.len() {
                                    let d = shaken(w, c, Some(destination.local));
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
        n: 0, lent: seq![], loans: seq![], raws: seq![], over: false, rets: seq![],
    }
}

// ------------------------------------------------------------------ constants

/// The little-endian number of `bs`, all of whose bytes are set.
pub open spec fn le(bs: Seq<Option<u8>>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 { 0 } else { bs[0]->Some_0 as nat + 256 * le(bs.drop_first()) }
}

pub open spec fn all_set(bs: Seq<Option<u8>>) -> bool { forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is Some }

/// `a` is a reference to all of allocation `id`: plain bytes, whose number a slice reference holds as its length.
pub open spec fn lit(m: MirCrate, a: Allocation, t: Ty) -> Option<Term> {
    let bs = a.bytes@;
    if a.provenance.ptrs@.len() == 1 && a.provenance.ptrs@[0].0 == 0 && (bs.len() == 8 || bs.len() == 16) && all_set(bs)
        && le(bs.subrange(0, 8)) == 0 {
        match alloc_mem(m, a.provenance.ptrs@[0].1) {
            Some(x) => if x.provenance.ptrs@.len() == 0 && all_set(x.bytes@) && (bs.len() == 16 ==> le(bs.subrange(8, 16)) == x.bytes@.len()) {
                Some(Term::Lit(a.provenance.ptrs@[0].1, t))
            } else { None },
            None => None,
        }
    } else { None }
}

/// `insts[j]` is one fn, not a slot of a vtable.
pub open spec fn still(m: MirCrate, j: nat) -> bool { j < m.insts@.len() && !(m.insts@[j as int].kind is Virtual) }

/// The instance a fn item's type names.
pub open spec fn item(m: MirCrate, t: Ty) -> Option<nat> {
    match rigid(m, t) {
        Some(RigidTy::FnDef(_, _)) => match find(m.calls@, |r: Call| r.fn_ty == t) {
            Some(k) => match m.calls@[k as int].resolved {
                Some(i) => match inst_idx(m, i) { Some(j) => if still(m, j) { Some(j) } else { None }, None => None },
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

pub open spec fn adt_idx(m: MirCrate, t: Ty) -> Option<nat> { find(m.adts@, |r: Adt| r.ty == t) }

pub open spec fn konst(m: MirCrate, c: MirConst) -> Option<Term> {
    match c.kind {
        ConstantKind::ZeroSized => match rigid(m, c.ty) {
            Some(RigidTy::FnDef(_, _)) => match item(m, c.ty) { Some(i) => Some(Term::Fn(i as usize, c.ty)), None => None },
            Some(RigidTy::Adt(_, _)) => match adt_idx(m, c.ty) { Some(a) => Some(Term::Unit(a as usize, c.ty)), None => None },
            _ => None,
        },
        ConstantKind::Allocated(a) => if a.provenance.ptrs@.len() > 0 { lit(m, a, c.ty) }
            else if 1 <= a.bytes@.len() <= 8 && all_set(a.bytes@) && (int_ty(m, c.ty) matches Some(it) && ibytes(it) == a.bytes@.len()) { Some(Term::Num(a.bytes@.len() as usize, le(a.bytes@) as u64)) }
            else if a.bytes@.len() == 16 && all_set(a.bytes@) { Some(Term::Two(le(a.bytes@.subrange(0, 8)) as u64, le(a.bytes@.subrange(8, 16)) as u64, c.ty)) }
            else { None },
        _ => None,
    }
}

// ------------------------------------------------------------------ what a tree says of a run

/// What terms are read in: the outside, the run's loans, and the locals its calls' results went to.
pub ghost struct Cx { pub w: Env, pub lent: Seq<usize>, pub loans: Seq<(usize, nat, Val)>, pub rets: Seq<Option<usize>> }

/// Names the value an `exists` is about: always true.
pub open spec fn pick<A>(a: A) -> bool { true }

/// `v` is the discriminant of `x`, of type `adts[a]`.
pub open spec fn discr_of(m: MirCrate, a: usize, x: Val, v: Val) -> bool {
    a < m.adts@.len() && {
        let r = m.adts@[a as int];
        match r.kind {
            AdtKind::Enum => match x {
                Val::Adt(k, _) => k < r.variants@.len() && r.variants@[k as int].discr is Some && v == Val::Int(r.variants@[k as int].discr->Some_0),
                _ => r.variants@.len() == 1 && r.variants@[0].discr is Some && v == Val::Int(r.variants@[0].discr->Some_0),
            },
            _ => v == Val::Int(0),
        }
    }
}

/// `v` is what `sem` has for a constant printed so.
pub open spec fn const_is(m: MirCrate, t: Term, v: Val) -> bool {
    exists|c: ConstOperand| #[trigger] konst(m, c.const_) == Some(t) && (const_val(m, c) matches Some((u, _)) && u == v)
}

/// `v` is a value of the name `t`.
pub open spec fn fits(m: MirCrate, x: Cx, t: Term, v: Val) -> bool
    decreases t,
{
    match t {
        Term::Par(j) => v == (x.w.start)(j as int),
        Term::Res(k) => (x.w.ret)(k as nat) == Some(v),
        Term::Kept(q, k) => q < x.lent.len() && v == (x.w.left)(x.lent[q as int] as int, k as nat),
        Term::Num(_, n) => v == Val::Int(n as u128),
        Term::Two(..) | Term::Lit(..) | Term::Fn(..) | Term::Unit(..) => const_is(m, t, v),
        Term::Tuple(ts) => v matches Val::Tup(vs) && fit(m, x, *ts, vs),
        Term::Array(ts) => v matches Val::Arr(vs) && fit(m, x, *ts, vs),
        Term::Adt(_, k, ts) => v matches Val::Adt(j, vs) && j == k && fit(m, x, *ts, vs),
        Term::Fld(b, i) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Field(i as nat)),
        Term::As(b, k) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Variant(k as nat)),
        Term::Elem(b, i) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && v == get(u, PE::Index(i as nat)),
        // only ever under `Ref` and `Mut`
        Term::Star(_) => false,
        // behind an unknown `&`; `known` has no `&` of a place behind a `&mut`
        Term::Ref(b) => v matches Val::Shr(u) && if far(*b) { exists|r: PRes| #[trigger] pick(r) && at(m, x, *b, r) && (r matches PRes::Snap(z) ==> z == *u) }
            else { fits(m, x, *b, *u) },
        Term::Mut(b) => v matches Val::Mut(l) && at(m, x, *b, PRes::At(l)),
        Term::MutAt(q, k, b) | Term::RawAt(q, k, b) | Term::RawMutAt(q, k, b) => q < x.lent.len() && v == addr(x.lent[q as int])
            && exists|j: int| 0 <= j < x.loans.len() && (#[trigger] x.loans[j]).0 == x.lent[q as int] && x.loans[j].1 == k && fits(m, x, *b, x.loans[j].2),
        Term::Cast(b, _) => fits(m, x, *b, v),
        Term::Conv(b, f, g) => exists|n: u128| #[trigger] pick(n) && fits(m, x, *b, Val::Int(n)) && v == Val::Int(cast(f, g, n)),
        Term::Tag(b, a) => exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u) && discr_of(m, a, u, v),
        // `known` has it of a `&` only
        Term::Meta(b) => v is Int && exists|u: Val| #[trigger] pick(u) && fits(m, x, *b, u)
            && (u matches Val::Shr(p) ==> *p matches Val::Arr(vs) && v == Val::Int(vs.len() as u128)),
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

/// `t` is a parameter, a result, what a lent local holds, or a part of one: it holds no other name.
pub open spec fn plain(t: Term) -> bool
    decreases t,
{
    match t {
        Term::Par(_) | Term::Res(_) | Term::Kept(_, _) => true,
        Term::Fld(b, _) => plain(*b),
        Term::As(b, _) => plain(*b),
        Term::Elem(b, _) => plain(*b),
        Term::Star(b) => plain(*b),
        _ => false,
    }
}

/// The types of what a body's plain names stand for: its locals', where each call's result went, and the lent.
pub ghost struct Nm { pub b: Body, pub lent: Seq<usize>, pub rets: Seq<Option<usize>> }

pub open spec fn nm(b: Body, x: Cx) -> Nm { Nm { b, lent: x.lent, rets: x.rets } }

pub open spec fn loc_ty(b: Body, l: usize) -> Option<(Ty, Option<usize>)> { if l < b.locals@.len() { Some((b.locals@[l as int].ty, None)) } else { None } }

/// The type of field `i` of a `t`, of its variant `v` if it is an enum.
pub open spec fn part_ty(m: MirCrate, t: Ty, v: Option<usize>, i: usize) -> Option<Ty> {
    match (rigid(m, t), v) {
        (Some(RigidTy::Tuple(us)), None) => if i < us@.len() { Some(us@[i as int]) } else { None },
        _ => match adt_idx(m, t) {
            Some(a) => if a < m.adts@.len() && (v is Some || m.adts@[a as int].kind is Struct) {
                let k = match v { Some(k) => k, None => 0 };
                let vs = m.adts@[a as int].variants@;
                if k < vs.len() && i < vs[k as int].fields@.len() { Some(vs[k as int].fields@[i as int]) } else { None }
            } else { None },
            None => None,
        },
    }
}

/// The type the body gives a plain name, and the variant it is read as: a parameter's, that of the local a call's result went to, the
/// lent local's, and through references and parts what these types say.
pub open spec fn ty_of(m: MirCrate, n: Nm, t: Term) -> Option<(Ty, Option<usize>)>
    decreases t,
{
    match t {
        Term::Par(j) => loc_ty(n.b, j),
        Term::Res(k) => if k < n.rets.len() { match n.rets[k as int] { Some(l) => loc_ty(n.b, l), None => None } } else { None },
        Term::Kept(q, _) => if q < n.lent.len() { loc_ty(n.b, n.lent[q as int]) } else { None },
        Term::Fld(b, i) => match ty_of(m, n, *b) { Some((u, v)) => match part_ty(m, u, v, i) { Some(f) => Some((f, None)), None => None }, None => None },
        Term::As(b, k) => match ty_of(m, n, *b) { Some((u, None)) => Some((u, Some(k))), _ => None },
        Term::Elem(b, _) => match ty_of(m, n, *b) {
            Some((u, None)) => match rigid(m, u) { Some(RigidTy::Array(e, _)) => Some((e, None)), Some(RigidTy::Slice(e)) => Some((e, None)), _ => None },
            _ => None,
        },
        Term::Star(b) => match ty_of(m, n, *b) { Some((u, None)) => match rigid(m, u) { Some(RigidTy::Ref(_, p, _)) => Some((p, None)), _ => None }, _ => None },
        _ => None,
    }
}

/// The body's `t` is an integer of type `f`.
pub open spec fn is_int(m: MirCrate, n: Nm, t: Term, f: CTy) -> bool { ty_of(m, n, t) matches Some((u, None)) && int_ty(m, u) == Some(f) }

/// The body's `t` is an `adts[a]`.
pub open spec fn is_adt(m: MirCrate, n: Nm, t: Term, a: usize) -> bool { ty_of(m, n, t) matches Some((u, None)) && adt_idx(m, u) == Some(a as nat) }

/// **Every name in `t` is that of a type**: `ty`, the type the body has at this place, and those in it. So a struct is printed under its
/// own name, a reference as the kind it is, and a constant (`konst` keeps its type) is one of this type, whose text tells a fn item or a
/// unit struct from any other.
pub open spec fn shaped(m: MirCrate, n: Nm, t: Term, ty: Ty) -> bool
    decreases t,
{
    match t {
        Term::Num(w, _) => int_ty(m, ty) matches Some(it) && ibytes(it) == w,
        Term::Two(_, _, c) => c == ty,
        Term::Lit(_, c) => c == ty,
        Term::Fn(_, c) => c == ty,
        Term::Unit(_, c) => c == ty,
        Term::Tuple(ts) => rigid(m, ty) matches Some(RigidTy::Tuple(us)) && shapes(m, n, *ts, us@),
        Term::Array(ts) => rigid(m, ty) matches Some(RigidTy::Array(u, _)) && shaped_all(m, n, *ts, u),
        Term::Adt(a, k, ts) => adt_idx(m, ty) == Some(a as nat) && a < m.adts@.len() && k < m.adts@[a as int].variants@.len()
            && shapes(m, n, *ts, m.adts@[a as int].variants@[k as int].fields@),
        Term::Ref(b) => rigid(m, ty) matches Some(RigidTy::Ref(_, p, Mutability::Not)) && if far(*b) { plain(*b) } else { shaped(m, n, *b, p) },
        Term::Mut(b) => rigid(m, ty) matches Some(RigidTy::Ref(_, _, Mutability::Mut)) && plain(*b),
        Term::MutAt(_, _, b) => rigid(m, ty) matches Some(RigidTy::Ref(_, p, Mutability::Mut)) && shaped(m, n, *b, p),
        Term::RawAt(_, _, b) => rigid(m, ty) matches Some(RigidTy::RawPtr(p, Mutability::Not)) && shaped(m, n, *b, p),
        Term::RawMutAt(_, _, b) => rigid(m, ty) matches Some(RigidTy::RawPtr(p, Mutability::Mut)) && shaped(m, n, *b, p),
        Term::Cast(b, f) => to_slice(m, Some(f), ty) && shaped(m, n, *b, f),
        Term::Conv(b, f, g) => int_ty(m, ty) == Some(g) && plain(*b) && is_int(m, n, *b, f),
        Term::Tag(b, a) => int_ty(m, ty) is Some && plain(*b) && is_adt(m, n, *b, a),
        Term::Meta(b) => int_ty(m, ty) is Some && plain(*b),
        _ => plain(t),
    }
}

pub open spec fn shapes(m: MirCrate, n: Nm, ts: Terms, tys: Seq<Ty>) -> bool
    decreases ts,
{
    match ts { Terms::Nil => tys.len() == 0, Terms::Cons(t, r) => tys.len() > 0 && shaped(m, n, *t, tys[0]) && shapes(m, n, *r, tys.drop_first()) }
}

pub open spec fn shaped_all(m: MirCrate, n: Nm, ts: Terms, ty: Ty) -> bool
    decreases ts,
{
    match ts { Terms::Nil => true, Terms::Cons(t, r) => shaped(m, n, *t, ty) && shaped_all(m, n, *r, ty) }
}

/// What a tree may branch on: a value from outside, or its discriminant, length or conversion. No other name is in it.
pub open spec fn asked(m: MirCrate, n: Nm, t: Term) -> bool {
    match t { Term::Tag(b, a) => plain(*b) && is_adt(m, n, *b, a), Term::Conv(b, f, _) => plain(*b) && is_int(m, n, *b, f), Term::Meta(b) => plain(*b), _ => plain(t) }
}

/// Step `d` is the one `a` tells, and every raw-addressed local is still there, unwritten by the body.
pub open spec fn act_fits(m: MirCrate, b: Body, x: Cx, a: Act, d: Did) -> bool {
    match (a, d) {
        (Act::Call(i, ts), Did::Call(j, vs, tys, late)) => j == i && fit(m, x, *ts, vs) && (tys matches Some(us) && shapes(m, nm(b, x), *ts, us)) && !late,
        (Act::Drop(t), Did::Drop(v, ty, late)) => fits(m, x, *t, v) && (ty matches Some(u) && shaped(m, nm(b, x), *t, u)) && !late,
        _ => false,
    }
}

/// The steps `did`, and the end after them, are a way through tree `t`, `n` calls having been made.
pub open spec fn path(m: MirCrate, b: Body, x: Cx, t: Tree, n: nat, did: Seq<Did>, end: End) -> bool
    decreases t,
{
    match t {
        Tree::Do(a, t2) => did.len() > 0 && act_fits(m, b, x, a, did[0]) && if (x.w.ret)(n) is None { did.len() == 1 && end is Stopped }
            else { path(m, b, x, *t2, n + 1, did.drop_first(), end) },
        Tree::Stop(a) => did.len() == 1 && act_fits(m, b, x, a, did[0]) && end is Stopped,
        Tree::Match(d, cs) => asked(m, nm(b, x), *d) && exists|v: u128| #[trigger] pick(v) && fits(m, x, *d, Val::Int(v)) && path_at(m, b, x, v, *cs, n, did, end),
        Tree::Return(None) => did.len() == 0 && (end matches End::Returned(v, _) && v == (x.w.start)(0)),
        Tree::Return(Some(r)) => did.len() == 0 && (end matches End::Returned(v, u) && fits(m, x, r, v) && shaped(m, nm(b, x), r, u)),
        Tree::Never => false,
    }
}

/// The first case that names `v`, else the rest.
pub open spec fn path_at(m: MirCrate, b: Body, x: Cx, v: u128, cs: Cases, n: nat, did: Seq<Did>, end: End) -> bool
    decreases cs,
{
    match cs { Cases::Else(t) => path(m, b, x, *t, n, did, end), Cases::Case(k, t, r) => if v == k { path(m, b, x, *t, n, did, end) } else { path_at(m, b, x, v, *r, n, did, end) } }
}

pub open spec fn told(m: MirCrate, b: Body, w: Env, t: Tree, n: nat, o: Out) -> bool { path(m, b, Cx { w, lent: o.lent, loans: o.loans, rets: o.rets }, t, n, o.did, o.end) }

// ------------------------------------------------------------------ no step is missing

/// An `Unsize` of a reference to an array into one to a slice, as `sem::rv_cast` has it.
pub open spec fn to_slice(m: MirCrate, from: Option<Ty>, to: Ty) -> bool {
    from matches Some(f) && rigid(m, f) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, to) matches Some(RigidTy::Ref(_, q, _))
        && rigid(m, p) matches Some(RigidTy::Array(_, _)) && rigid(m, q) matches Some(RigidTy::Slice(_))
}

/// `sem` takes each projection of `ps` from `k` on, `t` being the type there. No step through a raw pointer; `shared`: none through a
/// `&mut` either.
pub open spec fn steps_ok(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, k: nat, shared: bool) -> bool
    decreases ps.len() - k,
{
    k >= ps.len() || {
        &&& match ps[k as int] {
            ProjectionElem::Deref => rigid(m, t) matches Some(RigidTy::Ref(_, _, u)) && (shared ==> u is Not),
            ProjectionElem::Field(_, _) | ProjectionElem::Downcast(_) => true,
            ProjectionElem::ConstantIndex { from_end, .. } => !from_end,
            _ => false,
        }
        &&& proj_ty(m, t, ps[k as int]) matches Some(u) && steps_ok(m, u, ps, k + 1, shared)
    }
}

pub open spec fn known_place(m: MirCrate, b: Body, p: Place, shared: bool) -> bool {
    p.local < b.locals@.len() && steps_ok(m, b.locals@[p.local as int].ty, p.projection@, 0, shared)
}

pub open spec fn whole(b: Body, p: Place) -> bool { p.projection@.len() == 0 && p.local < b.locals@.len() }

pub open spec fn known_op(m: MirCrate, b: Body, o: Operand) -> bool {
    match o { Operand::Copy(p) => known_place(m, b, p, false), Operand::Move(p) => known_place(m, b, p, false), Operand::Constant(c) => const_val(m, c) is Some, _ => false }
}

pub open spec fn known_ops(m: MirCrate, b: Body, os: Seq<Operand>) -> bool { forall|k: int| 0 <= k < os.len() ==> known_op(m, b, #[trigger] os[k]) }

pub open spec fn int_op(m: MirCrate, b: Body, o: Operand) -> bool { op_ty(m, b, o) matches Some(t) && int_ty(m, t) is Some }

pub open spec fn slice_ref(m: MirCrate, t: Option<Ty>) -> bool {
    t matches Some(t) && rigid(m, t) matches Some(RigidTy::Ref(_, p, Mutability::Not)) && rigid(m, p) matches Some(RigidTy::Slice(_))
}

/// An enum each of whose variants has a discriminant, or a struct.
pub open spec fn known_adt(a: Adt) -> bool {
    a.kind is Struct || (a.kind is Enum && forall|k: int| 0 <= k < a.variants@.len() ==> (#[trigger] a.variants@[k]).discr is Some)
}

pub open spec fn known_rv(m: MirCrate, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(o, _) => known_op(m, b, o),
        Rvalue::CopyForDeref(p) => known_place(m, b, p, false),
        Rvalue::Aggregate(k, os) => known_ops(m, b, os@) && (k is Array || k is Tuple || k matches AggregateKind::Adt(_, _, _, _, None)),
        Rvalue::Ref(_, k, p) => match k {
            BorrowKind::Shared => known_place(m, b, p, true),
            BorrowKind::Mut { .. } => known_place(m, b, p, false) && (whole(b, p) || derefs(p.projection@)),
            _ => false,
        },
        Rvalue::AddressOf(k, p) => is_raw_kind(k) && whole(b, p),
        Rvalue::Discriminant(p) => known_place(m, b, p, false) && (place_ty(m, b, p) matches Some(t) && adt_row(m, t) matches Some(a) && known_adt(a)),
        Rvalue::Cast(k, o, to) => known_op(m, b, o) && match k {
            CastKind::IntToInt => int_op(m, b, o) && int_ty(m, to) is Some,
            CastKind::PointerCoercion(PointerCoercion::Unsize) => to_slice(m, op_ty(m, b, o), to),
            _ => false,
        },
        Rvalue::UnaryOp(op, x) => op is PtrMetadata && known_op(m, b, x) && slice_ref(m, op_ty(m, b, x)),
        _ => false,
    }
}

pub open spec fn known_stmt(m: MirCrate, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => whole(b, p) && known_rv(m, b, rv),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        _ => false,
    }
}

pub open spec fn known_term(m: MirCrate, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Goto { .. } | TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Resume | TerminatorKind::Abort => true,
        TerminatorKind::Drop { place, .. } => known_place(m, b, place, false),
        TerminatorKind::SwitchInt { discr, .. } => known_op(m, b, discr),
        TerminatorKind::Call { func, args, destination, .. } => callee_of(m, func) matches Some((j, _)) && still(m, j) && known_ops(m, b, args@)
            && whole(b, destination),
        _ => false,
    }
}

pub open spec fn known_block(m: MirCrate, b: Body, k: BasicBlock) -> bool {
    known_term(m, b, k.terminator.kind) && forall|i: int| 0 <= i < k.statements@.len() ==> known_stmt(m, b, #[trigger] k.statements@[i])
}

/// Each block a run may go to from `k` has a smaller number in `d`.
pub open spec fn falls_at(b: Body, d: Seq<nat>, k: int) -> bool {
    let ss = succ_seq(b.blocks@[k].terminator.kind);
    forall|j: int| 0 <= j < ss.len() ==> (#[trigger] ss[j]) < d.len() && d[ss[j] as int] < d[k]
}

pub open spec fn falls(b: Body, d: Seq<nat>) -> bool { d.len() == b.blocks@.len() && forall|k: int| 0 <= k < d.len() ==> #[trigger] falls_at(b, d, k) }

/// **`crun` has a rule for all `b` holds**, reached or not: each constant has a value, each place, operator and cast is one `sem` or
/// `cstmt` takes at its types, no callee is a vtable's slot, and there is no loop. So where `crun` has no step, however much fuel, an
/// operand's value does not have the shape its type gives it, or a mark `Unreachable` is reached: undefined behaviour (that a well-typed
/// run never gets there is no theorem here).
pub open spec fn known(m: MirCrate, b: Body) -> bool {
    (forall|k: int| 0 <= k < b.blocks@.len() ==> known_block(m, b, #[trigger] b.blocks@[k])) && exists|d: Seq<nat>| falls(b, d)
}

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
        && forall|w: Env, fuel: nat| (#[trigger] crun(m, b, w, start(b, w), 0, fuel)) matches Some(o) ==> told(m, b, w, t, 0, o)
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
        Term::Two(x, y, _) => digits(x as nat) + b"+"@ + digits(y as nat) + b":16"@,
        Term::Lit(id, _) => b"&\""@ + lit_text(m, id) + b"\""@,
        Term::Fn(i, _) => b"fn "@ + inst_name(m, i),
        Term::Unit(a, _) => adt_name(m, a),
        Term::Tuple(ts) => b"("@ + terms_text(m, *ts) + b")"@,
        Term::Array(ts) => b"["@ + terms_text(m, *ts) + b"]"@,
        Term::Adt(a, v, ts) => adt_name(m, a) + b"#"@ + digits(v as nat) + b"("@ + terms_text(m, *ts) + b")"@,
        Term::Fld(b, i) => term_text(m, *b) + b"."@ + digits(i as nat),
        Term::As(b, v) => b"("@ + term_text(m, *b) + b" as #"@ + digits(v as nat) + b")"@,
        Term::Elem(b, i) => term_text(m, *b) + b"["@ + digits(i as nat) + b"]"@,
        Term::Star(b) => b"(*"@ + term_text(m, *b) + b")"@,
        Term::Ref(b) => b"&"@ + term_text(m, *b),
        Term::Mut(b) => b"&mut "@ + term_text(m, *b),
        Term::MutAt(q, k, b) => b"&mut#"@ + digits(q as nat) + b"/"@ + digits(k as nat) + b" "@ + term_text(m, *b),
        Term::RawAt(q, k, b) => b"&raw#"@ + digits(q as nat) + b"/"@ + digits(k as nat) + b" "@ + term_text(m, *b),
        Term::RawMutAt(q, k, b) => b"&raw mut#"@ + digits(q as nat) + b"/"@ + digits(k as nat) + b" "@ + term_text(m, *b),
        Term::Conv(b, f, it) => b"("@ + term_text(m, *b) + b": "@ + ity_text(f) + b" as "@ + ity_text(it) + b")"@,
        Term::Cast(b, _) => b"cast("@ + term_text(m, *b) + b")"@,
        Term::Tag(b, a) => b"tag("@ + term_text(m, *b) + b": "@ + adt_name(m, a) + b")"@,
        Term::Meta(b) => b"len("@ + term_text(m, *b) + b")"@,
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
