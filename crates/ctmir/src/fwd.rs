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
//! - What a call returns is arbitrary. A `World` fixes it: the integer behind every term a body branches on, and which
//!   calls come back. `run` executes the MIR in one world. `behaves` says that in EVERY world the run makes the calls and
//!   ends as the tree says (`play`), so the printed tree is all the body can do. A call that does not come back (a panic,
//!   an abort, a hang) ends the run there; `quiet` says that after a panic the body only drops its locals.
//! - The reference rules `run` adds are unproved, and no premise covers them: it is separate from `sem`, whose values are
//!   concrete, and that a run of `sem` makes the calls the tree says is open (carryover ct-fwd-rules):
//!   1. `&x` is x's value at that moment (`Ref`): safe Rust does not change x while it is borrowed. A raw pointer that a call
//!      makes from `&x` (`as_ptr`) is a result like any other: that it is not used once x is written or gone is the reader's.
//!   2. `&mut x`, `&raw const x` and `&raw mut x` of a local lend it: they are the address of the run's q-th lent local (`q` from 0),
//!      shown with x's value at that moment, and every call from then on may write there, so after call k the local holds
//!      `Kept(q, k)`, unknown and new each time.
//!   3. Memory behind any other reference is never read or written, only its parts' addresses are taken (`Star`), so the
//!      model has no heap. A read or write there is refused, not guessed.
//!   4. A local whose raw address was taken is never written again by the body (`raws`), and once it is out of scope there is no
//!      further call or drop (`over`).
//!   5. A cast is of a reference to an array into one to a slice, or pointer to pointer, or between integers, and is shown, the
//!      last with both types. `Meta` is the length half of a slice reference.
//!   6. A handle (a socket, a lock) is named, not opened: that the same name still acts on the same thing is std's.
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
use crate::sem::{alloc_mem, find, inst_body, inst_idx, int_ty, op_ty, rigid};
#[cfg(verus_keep_ghost)]
use crate::taint::dumps_are;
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

/// One behaviour of everything outside the body: the integer behind a term, and whether call `k` comes back.
pub ghost struct World { pub int: spec_fn(Term) -> u128, pub back: spec_fn(nat) -> bool }

pub ghost enum End { Returned(Option<Term>), /** The last call did not come back. */ Stopped, Never }

pub ghost struct Out { pub acts: Seq<Act>, pub end: End }

pub open spec fn then(a: Act, o: Out) -> Out { Out { acts: seq![a] + o.acts, end: o.end } }

/// What tree `t` says happens in world `w`, `n` calls having been made.
pub open spec fn play(w: World, t: Tree, n: nat) -> Out
    decreases t,
{
    match t {
        Tree::Do(a, t2) => if (w.back)(n) { then(a, play(w, *t2, n + 1)) } else { Out { acts: seq![a], end: End::Stopped } },
        Tree::Stop(a) => Out { acts: seq![a], end: End::Stopped },
        Tree::Match(x, cs) => play_at(w, (w.int)(*x), *cs, n),
        Tree::Return(r) => Out { acts: seq![], end: End::Returned(r) },
        Tree::Never => Out { acts: seq![], end: End::Never },
    }
}

pub open spec fn play_at(w: World, v: u128, cs: Cases, n: nat) -> Out
    decreases cs,
{
    match cs { Cases::Else(t) => play(w, *t, n), Cases::Case(x, t, r) => if v == x { play(w, *t, n) } else { play_at(w, v, *r, n) } }
}

// ------------------------------------------------------------------ the MIR model

/// The state: each local's value, how many calls were made, the lent locals, in the order of their first loan, those whose raw
/// address was taken, and whether one of these is out of scope.
pub ghost struct St { pub l: Seq<Option<Term>>, pub n: nat, pub lent: Seq<usize>, pub raws: Seq<usize>, pub over: bool }

/// The locals after call `n`, which may have written each of the first `k` lent.
pub open spec fn after(l: Seq<Option<Term>>, lent: Seq<usize>, k: nat, n: nat) -> Seq<Option<Term>>
    decreases k,
{
    if k == 0 || k > lent.len() { l } else { after(l, lent, (k - 1) as nat, n).update(lent[k - 1] as int, Some(Term::Kept((k - 1) as usize, n as usize))) }
}

/// The number of `l` among the lent, from `k` on.
pub open spec fn lent_at(lent: Seq<usize>, l: usize, k: nat) -> Option<usize>
    decreases lent.len() - k,
{
    if k >= lent.len() { None } else if lent[k as int] == l { Some(k as usize) } else { lent_at(lent, l, k + 1) }
}

/// Local `l` lent: its number among the lent, and the state.
pub open spec fn lend(s: St, l: usize) -> (usize, St) {
    match lent_at(s.lent, l, 0) {
        Some(q) => (q, s),
        None => (s.lent.len() as usize, St { lent: s.lent.push(l), ..s }),
    }
}

/// The little-endian number of `bs`, all of whose bytes are set.
pub open spec fn le(bs: Seq<Option<u8>>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 { 0 } else { bs[0]->Some_0 as nat + 256 * le(bs.drop_first()) }
}

pub open spec fn all_set(bs: Seq<Option<u8>>) -> bool { forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is Some }

/// `a` is a reference to all of allocation `id`: plain bytes, whose number a slice reference holds as its length.
pub open spec fn lit(m: MirCrate, a: Allocation) -> Option<Term> {
    let bs = a.bytes@;
    if a.provenance.ptrs@.len() == 1 && a.provenance.ptrs@[0].0 == 0 && (bs.len() == 8 || bs.len() == 16) && all_set(bs)
        && le(bs.subrange(0, 8)) == 0 {
        match alloc_mem(m, a.provenance.ptrs@[0].1) {
            Some(x) => if x.provenance.ptrs@.len() == 0 && all_set(x.bytes@) && (bs.len() == 16 ==> le(bs.subrange(8, 16)) == x.bytes@.len()) {
                Some(Term::Lit(a.provenance.ptrs@[0].1))
            } else { None },
            None => None,
        }
    } else { None }
}

/// The instance a fn item's type names.
pub open spec fn item(m: MirCrate, t: Ty) -> Option<nat> {
    match rigid(m, t) {
        Some(RigidTy::FnDef(_, _)) => match find(m.calls@, |r: Call| r.fn_ty == t) {
            Some(k) => match m.calls@[k as int].resolved { Some(i) => inst_idx(m, i), None => None },
            None => None,
        },
        _ => None,
    }
}

pub open spec fn adt_idx(m: MirCrate, t: Ty) -> Option<nat> { find(m.adts@, |r: Adt| r.ty == t) }

pub open spec fn konst(m: MirCrate, c: MirConst) -> Option<Term> {
    match c.kind {
        ConstantKind::ZeroSized => match rigid(m, c.ty) {
            Some(RigidTy::FnDef(_, _)) => match item(m, c.ty) { Some(i) => Some(Term::Fn(i as usize)), None => None },
            Some(RigidTy::Adt(_, _)) => match adt_idx(m, c.ty) { Some(a) => Some(Term::Unit(a as usize)), None => None },
            _ => None,
        },
        ConstantKind::Allocated(a) => if a.provenance.ptrs@.len() > 0 { lit(m, a) }
            else if 1 <= a.bytes@.len() <= 8 && all_set(a.bytes@) { Some(Term::Num(a.bytes@.len() as usize, le(a.bytes@) as u64)) }
            else if a.bytes@.len() == 16 && all_set(a.bytes@) { Some(Term::Two(le(a.bytes@.subrange(0, 8)) as u64, le(a.bytes@.subrange(8, 16)) as u64)) }
            else { None },
        _ => None,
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
        ProjectionElem::ConstantIndex { offset, from_end, .. } => if from_end { None } else {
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

pub open spec fn binary(op: BinOp, x: Term, y: Term) -> Option<Term> {
    match op {
        BinOp::Eq => Some(Term::Eq(Box::new(x), Box::new(y))),
        BinOp::BitAnd => Some(Term::And(Box::new(x), Box::new(y))),
        _ => None,
    }
}

/// A borrow of `p`: `&` of any place; `&mut` of a whole local, which it lends, or of a place behind an unknown reference.
pub open spec fn borrow(s: St, k: BorrowKind, p: Place) -> Option<(St, Term)> {
    match place(s, p, true) {
        Some(x) => match k {
            BorrowKind::Shared => Some((s, Term::Ref(Box::new(x)))),
            BorrowKind::Mut { .. } => if p.projection@.len() == 0 { Some((lend(s, p.local).1, Term::MutAt(lend(s, p.local).0, Box::new(x)))) }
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
        (Some(x), Json::Str(w)) => if p.projection@.len() != 0 { None }
            else if w@ == b"Const"@ { Some((s3, Term::RawAt(q, Box::new(x)))) }
            else if w@ == b"Mut"@ { Some((s3, Term::RawMutAt(q, Box::new(x)))) }
            else { None },
        _ => None,
    }
}

/// An `Unsize` of a reference to an array into one to a slice, as `sem::rv_cast` has it.
pub open spec fn to_slice(m: MirCrate, from: Option<Ty>, to: Ty) -> bool {
    from matches Some(f) && rigid(m, f) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, to) matches Some(RigidTy::Ref(_, q, _))
        && rigid(m, p) matches Some(RigidTy::Array(_, _)) && rigid(m, q) matches Some(RigidTy::Slice(_))
}

/// The value of `rv`, assigned to a local of type `t`, and the state its borrows leave.
pub open spec fn rvalue(m: MirCrate, b: Body, s: St, rv: Rvalue, t: Ty) -> Option<(St, Term)> {
    match rv {
        Rvalue::Use(o, _) => match operand(m, s, o) { Some(x) => Some((s, x)), None => None },
        Rvalue::CopyForDeref(p) => match read(s, p) { Some(x) => Some((s, x)), None => None },
        Rvalue::Cast(k, o, to) => if k is PtrToPtr || (k matches CastKind::PointerCoercion(c) && c is Unsize && to_slice(m, op_ty(m, b, o), to)) {
            match operand(m, s, o) { Some(x) => Some((s, Term::Cast(Box::new(x)))), None => None }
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
        Rvalue::BinaryOp(op, a, b) => match (operand(m, s, a), operand(m, s, b)) {
            (Some(x), Some(y)) => match binary(op, x, y) { Some(z) => Some((s, z)), None => None },
            _ => None,
        },
        Rvalue::UnaryOp(op, a) => if op is PtrMetadata {
            match operand(m, s, a) { Some(x) => Some((s, Term::Meta(Box::new(x)))), None => None }
        } else { None },
        Rvalue::Discriminant(p) => match read(s, p) { Some(x) => Some((s, Term::Tag(Box::new(x)))), None => None },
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

/// Block `bb` run from `s`.
pub open spec fn block(m: MirCrate, b: Body, s: St, bb: usize) -> Option<(St, Next)> {
    if bb >= b.blocks@.len() { None } else {
        match stmts(m, b, s, b.blocks@[bb as int].statements@, 0) {
            None => None,
            Some(s) => match b.blocks@[bb as int].terminator.kind {
                TerminatorKind::Goto { target } => Some((s, Next::Go(target))),
                TerminatorKind::SwitchInt { discr, targets } => match operand(m, s, discr) {
                    Some(Term::Num(_, v)) => Some((s, Next::Go(target(targets.branches@, 0, v as u128, targets.otherwise)))),
                    Some(t) => Some((s, Next::Switch(t, targets.branches@, targets.otherwise))),
                    None => None,
                },
                TerminatorKind::Return => Some((s, Next::Return(if s.l.len() > 0 { s.l[0] } else { None }))),
                TerminatorKind::Unreachable => Some((s, Next::Never)),
                TerminatorKind::Drop { place, target, .. } => if s.over { None } else { match read(s, place) {
                    Some(x) => Some((s, Next::Do(Act::Drop(Box::new(x)), None, Some(target)))),
                    None => None,
                } },
                TerminatorKind::Call { func: Operand::Constant(c), args, destination, target, .. } =>
                    if !s.over && c.const_.kind is ZeroSized && destination.projection@.len() == 0 {
                        match (item(m, c.const_.ty), operands(m, s, args@, 0)) {
                            (Some(i), Some(ts)) => Some((s, Next::Do(Act::Call(i as usize, Box::new(ts)), Some(destination.local), target))),
                            _ => None,
                        }
                    } else { None },
                _ => None,
            },
        }
    }
}

/// The state after a call that came back.
pub open spec fn came_back(s: St, d: Option<usize>) -> Option<St> {
    let s2 = St { n: s.n + 1, l: after(s.l, s.lent, s.lent.len(), s.n), ..s };
    match d { Some(l) => write(s2, l, Term::Res(s.n as usize)), None => Some(s2) }
}

/// The run from block `bb` in world `w`. `None`: something the model does not read, or more than `fuel` blocks.
pub open spec fn run(m: MirCrate, b: Body, w: World, s: St, bb: usize, fuel: nat) -> Option<Out>
    decreases fuel,
{
    if fuel == 0 { None } else {
        let f = (fuel - 1) as nat;
        match block(m, b, s, bb) {
            None => None,
            Some((s, Next::Go(t))) => run(m, b, w, s, t, f),
            Some((s, Next::Switch(x, bs, d))) => run(m, b, w, s, target(bs, 0, (w.int)(x), d), f),
            Some((_, Next::Return(r))) => Some(Out { acts: seq![], end: End::Returned(r) }),
            Some((_, Next::Never)) => Some(Out { acts: seq![], end: End::Never }),
            Some((s, Next::Do(a, d, t))) => if t is None || !(w.back)(s.n) { Some(Out { acts: seq![a], end: End::Stopped }) } else {
                match came_back(s, d) {
                    Some(s2) => match run(m, b, w, s2, t->Some_0, f) { Some(o) => Some(then(a, o)), None => None },
                    None => None,
                }
            },
        }
    }
}

/// A body's start: its parameters, and nothing else.
pub open spec fn entry(b: Body) -> St {
    St {
        l: Seq::new(b.locals@.len(), |j: int| if 1 <= j <= b.arg_count { Some(Term::Par(j as usize)) } else { None }),
        n: 0, lent: seq![], raws: seq![], over: false,
    }
}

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

/// **`t` is what `insts[i]` does**: in every world its run is the one `t` tells, and after a panic it only drops.
pub open spec fn behaves(m: MirCrate, i: nat, t: Tree) -> bool {
    inst_body(m, i) matches Some(b) && b.spread_arg is None && quiet(b)
        && forall|w: World| #[trigger] run(m, b, w, entry(b), 0, b.blocks@.len() + 1) == Some(play(w, t, 0))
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
