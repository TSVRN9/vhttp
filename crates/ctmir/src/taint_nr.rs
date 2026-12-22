//! The runs of the secret-reach check's theorem (`taint_ni::taint_ni`; carryover sc-ct-taint-sem): `nrun` runs a dump's fn as
//! `sem::mir_run` does, with `sem`'s own values, places, operands, rvalues and leaf calls, and shows the same events. Two
//! things differ.
//!
//! **One memory.** `sem` copies a `&mut` argument's pointee into a slot and back, so no other value a call takes, returns or
//! writes may hold a `&mut`. Here a call renames locations instead (`Ren`): the callee's slots are the cells of all frames
//! below it (`enter`, `leave`). A `&mut` in a struct, a tuple or an enum is followed into the callee and out of it, and what a
//! drop's glue writes stays: `ct_taint::drop_orig` and `ct_taint::drop_back`, the fixtures of the hole in the drop rules
//! (docs/rca/2026-12-22-taint-drop-back.md), pass the static gate (`nblock_ok`).
//!
//! **Releases** (`Rel`): when a fn the policy names returns, the parts of its result the policy shows (`msk`) go to the trace as
//! a `Declass` event, beside the events of its body. With no release (`bare`) the trace is `mir_run`'s.
//!
//! **`None`**: beside a run `mir_run` would not complete, one that executes a block outside the subset (`nblock_ok`: `sem`'s,
//! any fn signature, and a transmute of an integer; so no raw pointer, union, `Box`, other transmute, `copy_nonoverlapping`
//! or closure with captures) or calls a fn without a body or without a return target, does not return, panics, meets UB (`ctmir::ub`), enters a fn with two arguments whose `&mut`s lead to the same memory
//! (`entry_apart`), or uses a `&mut` into a variant of an enum that has since become another (`dead`), which Rust's borrow
//! rules forbid. No premise on the types of values.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint_lb::{live};
#[cfg(verus_keep_ghost)]
use crate::ub::{op_ub, ops_ub, place_base, place_ub, stmt_ub};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{mark_ev, Root, PE};
use ctcore::sem::{Event, Frame, Loc, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ releases

/// What a release shows of a value: nothing, all of it, of a tuple, a struct or any variant field `k` as `Parts` says (nothing
/// past its end), or of an array's elements or a shared reference's pointee.
pub enum Show { No, All, Parts(Vec<Show>), Under(Box<Show>) }

pub open spec fn show_at(ss: Seq<Show>, k: int) -> Show { if 0 <= k < ss.len() { ss[k] } else { Show::No } }

/// The parts of `v` that `sh` shows, `Unit` for the others.
pub open spec fn msk(sh: Show, v: Val) -> Val
    decreases v,
{
    match (sh, v) {
        (Show::All, _) => v,
        (Show::Parts(ss), Val::Tup(vs)) => Val::Tup(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { msk(show_at(ss@, k), vs[k]) } else { Val::Unit })),
        (Show::Parts(ss), Val::Adt(d, vs)) => Val::Adt(d, Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { msk(show_at(ss@, k), vs[k]) } else { Val::Unit })),
        (Show::Under(s), Val::Arr(vs)) => Val::Arr(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { msk(*s, vs[k]) } else { Val::Unit })),
        (Show::Under(s), Val::Shr(b)) => Val::Shr(Box::new(msk(*s, *b))),
        _ => Val::Unit,
    }
}

/// What fn `insts[j]`'s result releases when it returns, `None` for nothing.
pub type Rel = spec_fn(nat) -> Option<Show>;

pub open spec fn bare() -> Rel { |_j: nat| None }

pub open spec fn rel_ev(rel: Rel, j: nat, r: Val) -> Seq<Event> { match rel(j) { Some(sh) => seq![Event::Declass(msk(sh, r))], None => seq![] } }

// ------------------------------------------------------------------ dead borrows

/// `v` is a `&mut` into a variant that its enum no longer is.
pub open spec fn dead(fr: Frame, v: Val) -> bool { v matches Val::Mut(l) && (root_val(fr, l.root) matches Some(x) && !live(x, l.path)) }

/// Evaluating place `p` follows a dead `&mut`.
pub open spec fn place_dead(fr: Frame, p: Place) -> bool {
    exists|n: nat| n < p.projection@.len() && #[trigger] places(fr, place_base(p), p.projection@, n) is Some && p.projection@[n as int] is Deref
        && (pres_val(fr, places(fr, place_base(p), p.projection@, n)->Some_0.0) matches Some(v) && dead(fr, v))
}

/// Evaluating operand `x` does, or `x` is one.
pub open spec fn op_dead(fr: Frame, x: Operand) -> bool {
    match x {
        Operand::Copy(p) => place_dead(fr, p) || (read_place(fr, p) matches Some((v, _)) && dead(fr, v)),
        Operand::Move(p) => place_dead(fr, p) || (read_place(fr, p) matches Some((v, _)) && dead(fr, v)),
        _ => false,
    }
}

pub open spec fn ops_dead(fr: Frame, xs: Seq<Operand>) -> bool { exists|k: int| 0 <= k < xs.len() && op_dead(fr, #[trigger] xs[k]) }

pub open spec fn rv_dead(fr: Frame, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(x, _) => op_dead(fr, x),
        Rvalue::BinaryOp(_, x, y) => op_dead(fr, x) || op_dead(fr, y),
        Rvalue::CheckedBinaryOp(_, x, y) => op_dead(fr, x) || op_dead(fr, y),
        Rvalue::UnaryOp(_, x) => op_dead(fr, x),
        Rvalue::Cast(_, x, _) => op_dead(fr, x),
        Rvalue::Aggregate(_, xs) => ops_dead(fr, xs@),
        Rvalue::Repeat(x, _) => op_dead(fr, x),
        Rvalue::Ref(_, _, p) => place_dead(fr, p),
        Rvalue::Len(p) => place_dead(fr, p),
        Rvalue::Discriminant(p) => place_dead(fr, p),
        Rvalue::CopyForDeref(p) => place_dead(fr, p),
        _ => false,
    }
}

pub open spec fn stmt_dead(fr: Frame, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => rv_dead(fr, rv) || place_dead(fr, p),
        StatementKind::SetDiscriminant { place, .. } => place_dead(fr, place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => op_dead(fr, x),
        _ => false,
    }
}

// ------------------------------------------------------------------ one memory: calls rename locations

/// A renaming of locations. `Out(k, n)`: from a frame of `k` slots and `n` locals into the frame a call enters, whose slots
/// are the caller's slots, then its locals; a location of no cell of the frame goes to one past the callee's slots, so
/// `Back(k, n)`, the way back, undoes it; a callee's own local has no place in the caller's frame.
/// `Sub(sg, n)`: from a frame of `n` locals of `sem`'s, which holds copies in its slots, to one of `nrun`'s, where slot `j` is
/// at `sg[j]` (`taint_lk`); a slot that stands for no `&mut` is nowhere.
pub ghost enum Ren { Out(nat, nat), Back(nat, nat), Sub(Seq<Option<Loc>>, nat) }

/// Location `l` renamed, as a value (`Unit`: it is gone).
pub open spec fn mv(r: Ren, l: Loc) -> Val {
    match (r, l.root) {
        (Ren::Out(k, n), Root::Local(x)) => Val::Mut(Loc { root: Root::Slot(if x < n { k + x } else { (k + n + 2 * (x - n) + 1) as nat }), path: l.path }),
        (Ren::Out(k, n), Root::Slot(j)) => Val::Mut(Loc { root: Root::Slot(if j < k { j } else { (k + n + 2 * (j - k)) as nat }), path: l.path }),
        (Ren::Back(k, n), Root::Slot(j)) => Val::Mut(Loc { root: if j < k { Root::Slot(j) } else if j < k + n { Root::Local((j - k) as nat) }
            else if (j - k - n) % 2 == 0 { Root::Slot((k + (j - k - n) / 2) as nat) } else { Root::Local((n + (j - k - n) / 2) as nat) }, path: l.path }),
        (Ren::Back(_, _), Root::Local(_)) => Val::Unit,
        (Ren::Sub(_, n), Root::Local(x)) => if x < n { Val::Mut(l) } else { Val::Unit },
        (Ren::Sub(sg, _), Root::Slot(j)) => if j < sg.len() && sg[j as int] is Some {
            Val::Mut(Loc { root: sg[j as int]->Some_0.root, path: sg[j as int]->Some_0.path + l.path })
        } else { Val::Unit },
    }
}

/// `v` with its locations renamed.
pub open spec fn ren(r: Ren, v: Val) -> Val
    decreases v,
{
    match v {
        Val::Mut(l) => mv(r, l),
        Val::Tup(vs) => Val::Tup(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { ren(r, vs[k]) } else { Val::Unit })),
        Val::Adt(d, vs) => Val::Adt(d, Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { ren(r, vs[k]) } else { Val::Unit })),
        Val::Arr(vs) => Val::Arr(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { ren(r, vs[k]) } else { Val::Unit })),
        Val::Shr(b) => Val::Shr(Box::new(ren(r, *b))),
        _ => v,
    }
}

/// The frame body `cb` starts in when `fr`'s fn calls it on `vs`: its parameters hold the arguments, and its slots are every
/// cell of the frames below, so a `&mut`, alone or inside a value, still points where it did.
pub open spec fn enter(m: MirCrate, cb: Body, fr: Frame, vs: Seq<Val>) -> Frame {
    let k = fr.slots.len();
    let o = Ren::Out(k, fr.locals.len());
    Frame {
        locals: Seq::new(cb.locals@.len(), |x: int| if 1 <= x <= vs.len() { ren(o, vs[x - 1]) } else { ul_val(m, cb.locals@[x].ty) }),
        slots: Seq::new(k + fr.locals.len(), |n: int| ren(o, if n < k { fr.slots[n] } else { fr.locals[n - k] })),
    }
}

/// The caller's frame, of `k` slots, when its callee ends in `cf`.
pub open spec fn leave(k: nat, cf: Frame) -> Frame {
    Frame {
        locals: Seq::new((cf.slots.len() - k) as nat, |x: int| ren(Ren::Back(k, (cf.slots.len() - k) as nat), cf.slots[k + x])),
        slots: Seq::new(k, |n: int| ren(Ren::Back(k, (cf.slots.len() - k) as nat), cf.slots[n])),
    }
}

/// Two paths from one root part, at a field or an element, before either ends.
pub open spec fn paths_apart(p: Seq<PE>, q: Seq<PE>) -> bool
    decreases p.len(),
{
    p.len() > 0 && q.len() > 0 && if p[0] == q[0] { paths_apart(p.drop_first(), q.drop_first()) } else { !(p[0] is Variant) && !(q[0] is Variant) }
}

pub open spec fn locs_apart(a: Loc, b: Loc) -> bool { a.root != b.root || paths_apart(a.path, b.path) }

/// `v` holds a `&mut` to location `l`, not behind a shared reference: `sem` follows none there.
pub open spec fn has_loc(v: Val, l: Loc) -> bool
    decreases v,
{
    match v {
        Val::Mut(q) => q == l,
        Val::Tup(vs) => exists|k: int| 0 <= k < vs.len() && has_loc(#[trigger] vs[k], l),
        Val::Adt(_, vs) => exists|k: int| 0 <= k < vs.len() && has_loc(#[trigger] vs[k], l),
        Val::Arr(vs) => exists|k: int| 0 <= k < vs.len() && has_loc(#[trigger] vs[k], l),
        _ => false,
    }
}

/// `v` leads to location `l` by at most `n` `&mut`s.
pub open spec fn leads(fr: Frame, v: Val, l: Loc, n: nat) -> bool
    decreases n,
{
    n > 0 && (has_loc(v, l) || exists|q: Loc| #[trigger] has_loc(v, q) && load(fr, q) is Some && leads(fr, load(fr, q)->Some_0, l, (n - 1) as nat))
}

/// No two of the first `n` parameters lead to memory that meets, as Rust asks of a call's `&mut`s.
pub open spec fn entry_apart(fr: Frame, n: nat) -> bool {
    forall|x: int, y: int, a: Loc, c: Loc, u: nat, v: nat| 1 <= x < y <= n && y < fr.locals.len()
        && #[trigger] leads(fr, fr.locals[x], a, u) && #[trigger] leads(fr, fr.locals[y], c, v) ==> locs_apart(a, c)
}

// ------------------------------------------------------------------ the constructs

/// The bytes of integer `n`, `w` of them from the `k`th, and no pointer.
pub open spec fn int_bytes(a: Allocation, n: u128, w: nat) -> bool {
    a.provenance.ptrs@.len() == 0 && a.bytes@.len() == w && le(a, 0, w) == Some(n as nat)
}

/// A `Transmute` of an integer: the value of type `to` its bytes are (`sem::dec`, which reads constants).
pub open spec fn pun_val(m: MirCrate, n: u128, w: nat, to: Ty) -> Option<Val> {
    if exists|a: Allocation| int_bytes(a, n, w) { decode_const(m, to, choose|a: Allocation| int_bytes(a, n, w), 0) } else { None }
}

/// The operand a statement transmutes, an integer's, and to what type.
pub open spec fn pun_of(m: MirCrate, b: Body, s: Statement) -> Option<(Place, Operand, Ty)> {
    match s.kind {
        StatementKind::Assign(p, Rvalue::Cast(CastKind::Transmute, x, to)) => if place_ok(m, b, p, true) && int_op(m, b, x) { Some((p, x, to)) } else { None },
        _ => None,
    }
}

/// `sem::stmt_ok`, or a transmute of an integer.
pub open spec fn nstmt_ok(m: MirCrate, b: Body, s: Statement) -> bool { stmt_ok(m, b, s) || pun_of(m, b, s) is Some }

/// `sem::term_ok`, except that a callee may take and return a `&mut` in any value (`sem::sig_ok` allows one only as a whole parameter).
pub open spec fn nterm_ok(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Drop { place, .. } => place_ok(m, b, place, true) && (place_ty(m, b, place) matches Some(ty) && drop_row(m, ty) matches Some(d)
            && (d.empty || vec_flat(m, ty) || (glue_of(m, d.glue) matches Some((_, gb)) && gb.arg_count == 1 && is_mut_ref(m, gb.locals@[1].ty)))),
        TerminatorKind::Call { func, args, destination, target: Some(_), .. } => call_ok(m, pol, b, func, args@, destination)
            || (callee_of(m, func) matches Some((j, g)) && ops_ok(m, b, args@) && place_ok(m, b, destination, true) && j < m.insts@.len()
                && !is_leaf(m, pol, m.insts@[j as int].key@, g) && (inst_body(m, j) matches Some(cb) && args@.len() == cb.arg_count
                && cb.spread_arg is None && args_typed(m, b, args@, cb))),
        _ => term_ok(m, pol, b, t),
    }
}

/// The static gate of a block, `sem::block_ok` widened by the two above.
pub open spec fn nblock_ok(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock) -> bool {
    (forall|k: int| 0 <= k < blk.statements@.len() ==> nstmt_ok(m, b, #[trigger] blk.statements@[k])) && nterm_ok(m, pol, b, blk.terminator.kind)
}

/// `sem::exec_stmt`, or the transmute's assignment.
pub open spec fn nexec(m: MirCrate, b: Body, fr: Frame, s: Statement) -> Option<(Frame, Seq<Event>)> {
    match pun_of(m, b, s) {
        Some((p, x, to)) => match (eval_op(m, fr, x), eval_place(fr, p)) {
            (Some((Val::Int(n), e1, _)), Some((PRes::At(l), e2))) =>
                match pun_val(m, n, ibytes(int_ty(m, op_ty(m, b, x)->Some_0)->Some_0), to) {
                    Some(v) => match store(fr, l, v) { Some(f) => Some((f, e1 + e2)), None => None },
                    None => None,
                },
            _ => None,
        },
        None => match exec_stmt(m, b, fr, s) { Some((f, e, _)) => Some((f, e)), None => None },
    }
}

// ------------------------------------------------------------------ the runs

/// A step's result: the next block (`None`: the fn returned), the frame and the trace.
pub type NStep = Option<(Option<nat>, Frame, Seq<Event>)>;

/// The first `n` statements.
pub open spec fn nstmts(m: MirCrate, b: Body, fr: Frame, ss: Seq<Statement>, n: nat) -> Option<(Frame, Seq<Event>)>
    decreases n,
{
    if n == 0 { Some((fr, seq![])) } else if n > ss.len() { None } else {
        match nstmts(m, b, fr, ss, (n - 1) as nat) {
            Some((f1, e1)) => match nstmt(m, b, f1, ss[n - 1]) { Some((f2, e2)) => Some((f2, e1 + e2)), None => None },
            None => None,
        }
    }
}

/// One statement: `nexec`, without UB or a dead `&mut`.
pub open spec fn nstmt(m: MirCrate, b: Body, fr: Frame, s: Statement) -> Option<(Frame, Seq<Event>)> {
    if stmt_ub(m, b, fr, s) || stmt_dead(fr, s) { None } else { nexec(m, b, fr, s) }
}

/// A completed run of `insts[i]` from entry frame `fr`: its final frame and trace; `None` when `sem`'s run would not
/// return, or as the header lists. Fuel as in `sem::mir_run`.
pub open spec fn nrun(rel: Rel, m: MirCrate, pol: Policy, i: nat, fr: Frame, fuel: nat) -> Option<(Frame, Seq<Event>)>
    decreases fuel, 4nat,
{
    match inst_body(m, i) {
        Some(b) => if entry_apart(fr, b.arg_count as nat) { nblock(rel, m, pol, b, 0, fr, fuel) } else { None },
        None => None,
    }
}

pub open spec fn nblock(rel: Rel, m: MirCrate, pol: Policy, b: Body, bb: nat, fr: Frame, fuel: nat) -> Option<(Frame, Seq<Event>)>
    decreases fuel, 3nat,
{
    if fuel == 0 || bb >= b.blocks@.len() || !nblock_ok(m, cpol(pol), b, b.blocks@[bb as int]) { None } else {
        let blk = b.blocks@[bb as int];
        match nstmts(m, b, fr, blk.statements@, blk.statements@.len()) {
            Some((f1, e1)) => match nterm(rel, m, pol, b, blk.terminator.kind, f1, fuel) {
                Some((None, f2, e2)) => Some((f2, e1 + e2)),
                Some((Some(t), f2, e2)) => match nblock(rel, m, pol, b, t, f2, (fuel - 1) as nat) {
                    Some((f3, e3)) => Some((f3, e1 + e2 + e3)),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

pub open spec fn nterm(rel: Rel, m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 2nat,
{
    match t {
        TerminatorKind::Goto { target } => Some((Some(target as nat), fr, seq![])),
        TerminatorKind::SwitchInt { discr, targets } => if op_ub(fr, discr) || op_dead(fr, discr) { None } else { nplain(switch_step(m, fr, discr, targets)) },
        TerminatorKind::Assert { cond, expected, msg: _, target, unwind: _ } =>
            if op_ub(fr, cond) || op_dead(fr, cond) { None } else { nplain(assert_step(m, fr, cond, expected, target)) },
        TerminatorKind::Return => Some((None, fr, seq![])),
        TerminatorKind::Drop { place, target, unwind: _ } => ndrop(rel, m, pol, b, place, target as nat, fr, fuel),
        TerminatorKind::Call { func, args, destination, target, unwind: _ } => match target {
            Some(tb) => ncall(rel, m, pol, b, func, args@, destination, tb as nat, fr, fuel),
            None => None,
        },
        _ => None,
    }
}

/// `sem`'s step of a branch or an assert.
pub open spec fn nplain(s: Step) -> NStep { match s { Step::Jump(t, f, e, _) => Some((Some(t), f, e)), _ => None } }

/// A body call: the result, the caller's frame, and the callee's trace, after its mark and before its release.
pub open spec fn nbody(rel: Rel, m: MirCrate, pol: Policy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat) -> Option<(Val, Frame, Seq<Event>)>
    decreases fuel, 0nat,
{
    if fuel == 0 || vs.len() != cb.arg_count || cb.arg_count >= cb.locals@.len() { None } else {
        match nrun(rel, m, pol, j, enter(m, cb, fr, vs), (fuel - 1) as nat) {
            Some((cf, e)) => {
                let r = ren(Ren::Back(fr.slots.len(), (cf.slots.len() - fr.slots.len()) as nat), cf.locals[0]);
                Some((r, leave(fr.slots.len(), cf), mark_ev(key_mark(m.insts@[j as int]), vs) + e + rel_ev(rel, j, r)))
            },
            None => None,
        }
    }
}

/// A call's end: the result goes to location `l`.
pub open spec fn call_end(l: Loc, tb: nat, e1: Seq<Event>, e2: Seq<Event>, r: Option<(Val, Frame, Seq<Event>)>) -> NStep {
    match r {
        Some((v, f2, e3)) => if dead(f2, Val::Mut(l)) { None } else { match store(f2, l, v) { Some(f3) => Some((Some(tb), f3, e1 + e3 + e2)), None => None } },
        None => None,
    }
}

/// `sem::call_step`.
pub open spec fn ncall(rel: Rel, m: MirCrate, pol: Policy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 1nat,
{
    match (callee_of(m, func), eval_ops(m, fr, args, args.len()), eval_place(fr, dest)) {
        (Some((j, gargs)), Some((vs, e1, _)), Some((PRes::At(l), e2))) =>
            if j >= m.insts@.len() || ops_ub(fr, args) || place_ub(fr, dest) || ops_dead(fr, args) || place_dead(fr, dest) { None } else {
                let key = m.insts@[j as int].key@;
                let r = if is_leaf(m, cpol(pol), key, gargs) {
                    match leaf_call(m, cpol(pol), key, gargs, place_ty(m, b, dest), vs, fr) { Some((v, f, e, _)) => Some((v, f, e)), None => None }
                } else {
                    match inst_body(m, j) { Some(cb) => nbody(rel, m, pol, j, cb, vs, fr, fuel), None => None }
                };
                call_end(l, tb, e1, e2, r)
            },
        _ => None,
    }
}

/// `sem::drop_step`: the glue runs on a `&mut` of the place, and what it writes, there and through the borrows the value
/// holds, stays.
pub open spec fn ndrop(rel: Rel, m: MirCrate, pol: Policy, b: Body, place: Place, tb: nat, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 1nat,
{
    match (place_ty(m, b, place), eval_place(fr, place)) {
        (Some(t), Some((PRes::At(l), e))) => if place_ub(fr, place) || place_dead(fr, place) { None } else { match drop_row(m, t) {
            Some(d) => if d.empty || vec_flat(m, t) { Some((Some(tb), fr, e)) } else {
                match glue_of(m, d.glue) {
                    Some((j, gb)) => match nbody(rel, m, pol, j, gb, seq![Val::Mut(l)], fr, fuel) { Some((_, f2, e2)) => Some((Some(tb), f2, e + e2)), None => None },
                    None => None,
                }
            },
            None => None,
        } },
        _ => None,
    }
}

} // verus!
