//! The runs of the secret-reach check's theorem (`taint_ni::taint_ni`; carryover sc-ct-taint-sem): `nrun` runs a dump's fn as
//! `sem::mir_run` does, with `sem`'s own values, places, operands, rvalues and leaf calls. Two things differ.
//!
//! **One memory.** `sem` copies a `&mut` argument's pointee into a slot and back, so no other value a call takes, returns or
//! writes may hold a `&mut`. Here a call renames locations instead (`Ren`): the callee's slots are the cells of all frames
//! below it (`enter`, `leave`). A `&mut` in a struct, a tuple or an enum is followed into the callee and out of it, and what a
//! drop's glue writes stays: `ct_taint::drop_orig` and `ct_taint::drop_back`, the fixtures of the hole in the drop rules
//! (docs/rca/2026-12-22-taint-drop-back.md), pass the static gate (`nblock_ok`). `sem_eff` has the same form (objects with an
//! identity, no copies), so the statement can move onto it.
//!
//! **Observation** (`World::obs`; unset, a run shows what `mir_run` shows):
//! - the world picks what a `source` node holds: each value written to one, at its fn's entry, by an assignment
//!   or by a call, becomes `w.src(i, l, v)`. Two runs that differ only in the sources are two worlds (`worlds`: each
//!   keeps the value's shape, `ctcore::ct::shape_eq`, since a buffer's length is public, spec D7);
//! - the trace holds the leakage events of the fns the reach follows (`taint::follows`). A callee it does not follow (a
//!   manifest root, which ct-check checks, or an `exclude`) adds no event of its own;
//! - what a reviewed entry declares public is a release, a `Declass` event, as `ct_mir`'s are: every `public` node's value
//!   at every step (`pubs`), and of a callee the reach does not follow, its `public` parameters and the shape of its
//!   result and of the memory it could reach through its parameters when it was entered, by location (`outs`,
//!   `entry_locs`; for a `verdict` root, its accept bits too). No other cell of the frames below is released: a secret
//!   variant there ends no claim. The shape holds the variants an excluded fn returns or leaves in that memory, which the
//!   check itself takes as secret (`taint_kind::kret`), and those that memory held at entry and the callee kept: so the
//!   claim is of runs where these agree, weaker there than what the check tests.
//!
//! **`None`**: beside a run `mir_run` would not complete, one that executes a block outside the subset (`nblock_ok`: `sem`'s,
//! any fn signature, and a transmute of an integer; so no raw pointer, union, `Box`, other transmute, `copy_nonoverlapping`
//! or closure with captures), meets UB (`ctmir::ub`), enters a fn with two arguments whose `&mut`s lead to the same memory (`entry_apart`), or reaches a state whose
//! values do not have their locals' types (`fits`: the "rustc-typed MIR" premise of TRUSTED.md's "CT semantics" row).
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint::{follows, pub_node, src_node, vroot, TPol};
#[cfg(verus_keep_ghost)]
use crate::taint_acc::vacc;
#[cfg(verus_keep_ghost)]
use crate::typed::field_ty;
#[cfg(verus_keep_ghost)]
use crate::ub::{op_ub, ops_ub, place_ub, stmt_ub};
#[cfg(verus_keep_ghost)]
use ctcore::ct::shape_eq;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{mark_ev, Root, PE};
use ctcore::sem::{Event, Frame, Loc, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ worlds

/// What the sources hold: a value `v` written to `source` node `(i, l)` becomes `src(i, l, v)`. `obs`: the run is observed
/// (the sources are picked, the releases shown, and the events of the fns the reach does not follow left out); else it
/// changes nothing and shows every event, as `sem::mir_run` does (`bare`).
pub ghost struct World { pub src: spec_fn(nat, nat, Val) -> Val, pub obs: bool }

pub open spec fn bare() -> World { World { src: |_i: nat, _l: nat, v: Val| v, obs: false } }

/// Two observed worlds, each of which keeps the shape of a source's value: its lengths, its variants and where it points.
pub open spec fn worlds(w1: World, w2: World) -> bool {
    &&& w1.obs && w2.obs
    &&& forall|i: nat, l: nat, v: Val| shape_eq(v, #[trigger] (w1.src)(i, l, v))
    &&& forall|i: nat, l: nat, v: Val| shape_eq(v, #[trigger] (w2.src)(i, l, v))
}

/// The value local `l` stands for: what a `&mut` local points to, else its own.
pub open spec fn cell(fr: Frame, l: nat) -> Option<Val> {
    match root_val(fr, Root::Local(l)) { Some(Val::Mut(x)) => load(fr, x), r => r }
}

/// `fr` after a write to local `l` of fn `i`, in world `w`.
pub open spec fn src_put(w: World, m: MirCrate, tp: TPol, i: nat, fr: Frame, l: nat) -> Frame {
    if w.obs && src_node(m, tp, i, l) {
        match root_val(fr, Root::Local(l)) {
            Some(Val::Mut(x)) => match load(fr, x) {
                Some(v) => match store(fr, x, (w.src)(i, l, v)) { Some(f) => f, None => fr },
                None => fr,
            },
            Some(v) => set_root(fr, Root::Local(l), (w.src)(i, l, v)),
            None => fr,
        }
    } else { fr }
}

/// Fn `i`'s entry frame in world `w`: each source among its first `n` parameters picked.
pub open spec fn src_entry(w: World, m: MirCrate, tp: TPol, i: nat, fr: Frame, n: nat) -> Frame
    decreases n,
{
    if n == 0 { fr } else { src_put(w, m, tp, i, src_entry(w, m, tp, i, fr, (n - 1) as nat), n) }
}

// ------------------------------------------------------------------ releases

/// The value with every integer 0: two values have one shape exactly when their skeletons are equal.
pub open spec fn skel(v: Val) -> Val
    decreases v,
{
    match v {
        Val::Int(_) => Val::Int(0),
        Val::Tup(vs) => Val::Tup(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { skel(vs[k]) } else { Val::Unit })),
        Val::Adt(d, vs) => Val::Adt(d, Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { skel(vs[k]) } else { Val::Unit })),
        Val::Arr(vs) => Val::Arr(Seq::new(vs.len(), |k: int| if 0 <= k < vs.len() { skel(vs[k]) } else { Val::Unit })),
        Val::Shr(b) => Val::Shr(Box::new(skel(*b))),
        _ => v,
    }
}

/// An accept tuple's release: its bool fields, and the other fields' shapes.
pub open spec fn acc_skel(m: MirCrate, ty: Ty, v: Val) -> Val {
    match (rigid(m, ty), v) {
        (Some(RigidTy::Tuple(ts)), Val::Tup(vs)) => Val::Tup(Seq::new(vs.len(), |k: int|
            if k < ts@.len() && rigid(m, ts@[k]) == Some(RigidTy::Bool) { vs[k] } else { skel(vs[k]) })),
        _ => skel(v),
    }
}

/// The releases of an observed run.
pub open spec fn rel(w: World, e: Seq<Event>) -> Seq<Event> { if w.obs { e } else { seq![] } }

/// The memory a fn entered in `en` can reach: the locations its parameters lead to. Two entry frames whose parameters differ
/// only in integers, and in variants that hold no `&mut`, have one such set.
pub open spec fn entry_locs(en: Frame) -> ISet<Loc> {
    ISet::new(|l: Loc| exists|x: int, n: nat| 0 <= x < en.locals.len() && #[trigger] leads(en, en.locals[x], l, n))
}

pub open spec fn lists(ls: Seq<Loc>, s: ISet<Loc>) -> bool { forall|l: Loc| #[trigger] ls.contains(l) <==> s.contains(l) }

/// A list of `s`'s members, a function of `s` alone (a frame's cells are finite values, so `entry_locs` has one).
pub open spec fn listed(s: ISet<Loc>) -> Seq<Loc> { choose|ls: Seq<Loc>| lists(ls, s) }

/// What a completed call of fn `j`, which the reach does not follow, releases: of its result what its entry declares public
/// (at least the shape), and of its final frame `cf` the shape of the memory it could reach when it was entered in `en`, and
/// of no other cell of the frames below.
pub open spec fn outs(m: MirCrate, pol: Policy, tp: TPol, j: nat, en: Frame, cf: Frame) -> Seq<Event> {
    let ty = inst_body(m, j)->Some_0.locals@[0].ty;
    let r = cf.locals[0];
    let x = if vroot(m, pol, tp, j) { r } else if vacc(m, pol, tp, j) { acc_skel(m, ty, r) } else { skel(r) };
    let ls = listed(entry_locs(en));
    seq![Event::Declass(Val::Tup(seq![x] + Seq::new(ls.len(), |k: int| match load(cf, ls[k]) { Some(v) => skel(v), None => Val::Unit })))]
}

/// The values of fn `i`'s `public` nodes among its first `n` locals.
pub open spec fn pubs(m: MirCrate, tp: TPol, i: nat, fr: Frame, n: nat) -> Seq<Event>
    decreases n,
{
    if n == 0 { seq![] } else {
        pubs(m, tp, i, fr, (n - 1) as nat) + match cell(fr, (n - 1) as nat) {
            Some(v) => if pub_node(m, tp, i, (n - 1) as nat) { seq![Event::Declass(v)] } else { Seq::<Event>::empty() },
            None => Seq::<Event>::empty(),
        }
    }
}

// ------------------------------------------------------------------ typed states

/// The type of part `k` of a tuple's, a variant's, a sequence's or a shared reference's value of type `ty` (`None`: not known).
pub open spec fn part_ty(m: MirCrate, ty: Option<Ty>, v: Val, k: nat) -> Option<Ty> {
    match ty {
        Some(t) => match v {
            Val::Tup(_) => field_ty(m, strip_pat(m, t), None, k),
            Val::Adt(d, _) => field_ty(m, strip_pat(m, t), Some(d), k),
            Val::Arr(_) => crate::typed::elem_ty(m, strip_pat(m, t)),
            Val::Shr(_) => match rigid(m, t) { Some(RigidTy::Ref(_, p, _)) => Some(p), _ => None },
            _ => None,
        },
        None => None,
    }
}

/// Every `&mut` in `v`, a value of type `ty`, and in what it points to, `n` deep, points to a value of its pointee type
/// (or to none yet, `Unit`). A `&mut` in a snapshot (`Shr`) is never followed (`sem::proj_step`).
pub open spec fn ptrs_fit(m: MirCrate, fr: Frame, ty: Option<Ty>, v: Val, n: nat) -> bool
    decreases n, v,
{
    match v {
        Val::Mut(l) => ty matches Some(t) && (rigid(m, t) matches Some(RigidTy::Ref(_, p, Mutability::Mut))
            && (load(fr, l) matches Some(x) && (x is Unit || (wt_rec(m, p, x) && (n > 0 ==> ptrs_fit(m, fr, Some(p), x, (n - 1) as nat)))))),
        Val::Tup(vs) => forall|k: int| 0 <= k < vs.len() ==> ptrs_fit(m, fr, part_ty(m, ty, v, k as nat), #[trigger] vs[k], n),
        Val::Adt(_, vs) => forall|k: int| 0 <= k < vs.len() ==> ptrs_fit(m, fr, part_ty(m, ty, v, k as nat), #[trigger] vs[k], n),
        Val::Arr(vs) => forall|k: int| 0 <= k < vs.len() ==> ptrs_fit(m, fr, part_ty(m, ty, v, k as nat), #[trigger] vs[k], n),
        _ => true,
    }
}

/// `v` may be held by a local of type `ty`: unassigned (`Unit`), or a value of the type whose `&mut`s, however deep, lead
/// to values of their pointee types.
pub open spec fn fit(m: MirCrate, fr: Frame, ty: Ty, v: Val) -> bool {
    v is Unit || (wt_rec(m, ty, v) && forall|n: nat| #[trigger] ptrs_fit(m, fr, Some(ty), v, n))
}

/// Every local's value fits its type.
pub open spec fn fits(m: MirCrate, b: Body, fr: Frame) -> bool {
    fr.locals.len() == b.locals@.len() && forall|l: int| 0 <= l < fr.locals.len() ==> fit(m, fr, b.locals@[l].ty, #[trigger] fr.locals[l])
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
            && (d.empty || vec_int(m, ty) || (glue_of(m, d.glue) matches Some((_, gb)) && gb.arg_count == 1 && is_mut_ref(m, gb.locals@[1].ty)))),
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

/// The local a statement writes.
pub open spec fn stmt_dest(s: Statement) -> Option<nat> { match s.kind { StatementKind::Assign(p, _) => Some(p.local as nat), _ => None } }

/// The first `n` statements.
pub open spec fn nstmts(w: World, m: MirCrate, tp: TPol, i: nat, b: Body, fr: Frame, ss: Seq<Statement>, n: nat) -> Option<(Frame, Seq<Event>)>
    decreases n,
{
    if n == 0 { Some((fr, seq![])) } else if n > ss.len() { None } else {
        match nstmts(w, m, tp, i, b, fr, ss, (n - 1) as nat) {
            Some((f1, e1)) => match nstmt(w, m, tp, i, b, f1, ss[n - 1]) { Some((f2, e2)) => Some((f2, e1 + e2)), None => None },
            None => None,
        }
    }
}

/// One statement: `nexec`, the world's pick, and the public nodes.
pub open spec fn nstmt(w: World, m: MirCrate, tp: TPol, i: nat, b: Body, fr: Frame, s: Statement) -> Option<(Frame, Seq<Event>)> {
    match nexec(m, b, fr, s) {
        Some((f1, e)) => if stmt_ub(m, b, fr, s) { None } else {
            let f2 = match stmt_dest(s) { Some(l) => src_put(w, m, tp, i, f1, l), None => f1 };
            if fits(m, b, f2) { Some((f2, e + rel(w, pubs(m, tp, i, f2, b.locals@.len())))) } else { None }
        },
        None => None,
    }
}

/// A completed run of `insts[i]` from entry frame `fr`: its final frame and trace; `None` when `sem`'s run would not
/// return, or a state's values do not fit their types. Fuel as in `sem::mir_run`.
pub open spec fn nrun(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, fr: Frame, fuel: nat) -> Option<(Frame, Seq<Event>)>
    decreases fuel, 4nat,
{
    match inst_body(m, i) {
        Some(b) => {
            let f0 = src_entry(w, m, tp, i, fr, b.arg_count as nat);
            if entry_apart(fr, b.arg_count as nat) && fits(m, b, f0) {
                match nblock(w, m, pol, tp, i, b, 0, f0, fuel) {
                    Some((f, e)) => Some((f, rel(w, pubs(m, tp, i, f0, b.locals@.len())) + e)),
                    None => None,
                }
            } else { None }
        },
        None => None,
    }
}

pub open spec fn nblock(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, b: Body, bb: nat, fr: Frame, fuel: nat) -> Option<(Frame, Seq<Event>)>
    decreases fuel, 3nat,
{
    if fuel == 0 || bb >= b.blocks@.len() || !nblock_ok(m, cpol(pol), b, b.blocks@[bb as int]) { None } else {
        let blk = b.blocks@[bb as int];
        match nstmts(w, m, tp, i, b, fr, blk.statements@, blk.statements@.len()) {
            Some((f1, e1)) => match nterm(w, m, pol, tp, i, b, blk.terminator.kind, f1, fuel) {
                Some((None, f2, e2)) => Some((f2, e1 + e2)),
                Some((Some(t), f2, e2)) => match nblock(w, m, pol, tp, i, b, t, f2, (fuel - 1) as nat) {
                    Some((f3, e3)) => Some((f3, e1 + e2 + e3)),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

pub open spec fn nterm(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, b: Body, t: TerminatorKind, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 2nat,
{
    match t {
        TerminatorKind::Goto { target } => Some((Some(target as nat), fr, seq![])),
        TerminatorKind::SwitchInt { discr, targets } => if op_ub(fr, discr) { None } else { nplain(switch_step(m, fr, discr, targets)) },
        TerminatorKind::Assert { cond, expected, msg: _, target, unwind: _ } =>
            if op_ub(fr, cond) { None } else { nplain(assert_step(m, fr, cond, expected, target)) },
        TerminatorKind::Return => Some((None, fr, seq![])),
        TerminatorKind::Drop { place, target, unwind: _ } => ndrop(w, m, pol, tp, i, b, place, target as nat, fr, fuel),
        TerminatorKind::Call { func, args, destination, target, unwind: _ } => match target {
            Some(tb) => ncall(w, m, pol, tp, i, b, func, args@, destination, tb as nat, fr, fuel),
            None => None,
        },
        _ => None,
    }
}

/// `sem`'s step of a branch or an assert.
pub open spec fn nplain(s: Step) -> NStep { match s { Step::Jump(t, f, e, _) => Some((Some(t), f, e)), _ => None } }

/// A body call: the result, the caller's frame and the trace: the callee's, with its mark, when the reach follows it (or
/// the run is not observed), else its releases.
pub open spec fn nbody(w: World, m: MirCrate, pol: Policy, tp: TPol, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat) -> Option<(Val, Frame, Seq<Event>)>
    decreases fuel, 0nat,
{
    let en = enter(m, cb, fr, vs);
    if fuel == 0 || vs.len() != cb.arg_count || cb.arg_count >= cb.locals@.len() { None } else {
        match nrun(w, m, pol, tp, j, en, (fuel - 1) as nat) {
            Some((cf, e)) => Some((ren(Ren::Back(fr.slots.len(), (cf.slots.len() - fr.slots.len()) as nat), cf.locals[0]), leave(fr.slots.len(), cf),
                if !w.obs || follows(m, pol, tp, j) { mark_ev(key_mark(m.insts@[j as int]), vs) + e } else {
                    pubs(m, tp, j, src_entry(w, m, tp, j, en, cb.arg_count as nat), cb.locals@.len()) + outs(m, pol, tp, j, en, cf)
                })),
            None => None,
        }
    }
}

/// `sem::call_step`, the destination a source's pick, and the public nodes.
pub open spec fn ncall(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat)
    -> NStep
    decreases fuel, 1nat,
{
    match (callee_of(m, func), eval_ops(m, fr, args, args.len()), eval_place(fr, dest)) {
        (Some((j, gargs)), Some((vs, e1, _)), Some((PRes::At(l), e2))) => if j >= m.insts@.len() || ops_ub(fr, args) || place_ub(fr, dest) { None } else {
            let key = m.insts@[j as int].key@;
            let r = if is_leaf(m, cpol(pol), key, gargs) {
                match leaf_call(m, cpol(pol), key, gargs, place_ty(m, b, dest), vs, fr) { Some((v, f, e, _)) => Some((v, f, e)), None => None }
            } else {
                match inst_body(m, j) { Some(cb) => nbody(w, m, pol, tp, j, cb, vs, fr, fuel), None => None }
            };
            match r {
                Some((v, f2, e3)) => match store(f2, l, v) {
                    Some(f3) => {
                        let f4 = src_put(w, m, tp, i, f3, dest.local as nat);
                        if fits(m, b, f4) { Some((Some(tb), f4, e1 + e3 + e2 + rel(w, pubs(m, tp, i, f4, b.locals@.len())))) } else { None }
                    },
                    None => None,
                },
                None => None,
            }
        },
        _ => None,
    }
}

/// `sem::drop_step`: the glue runs on a `&mut` of the place, and what it writes, there and through the borrows the value
/// holds, stays; then the public nodes, as after a call.
pub open spec fn ndrop(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, b: Body, place: Place, tb: nat, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 1nat,
{
    match (place_ty(m, b, place), eval_place(fr, place)) {
        (Some(t), Some((PRes::At(l), e))) => if place_ub(fr, place) { None } else { match drop_row(m, t) {
            Some(d) => if d.empty || vec_int(m, t) { Some((Some(tb), fr, e)) } else {
                match glue_of(m, d.glue) {
                    Some((j, gb)) => match nbody(w, m, pol, tp, j, gb, seq![Val::Mut(l)], fr, fuel) {
                        Some((_, f2, e2)) => if fits(m, b, f2) { Some((Some(tb), f2, e + e2 + rel(w, pubs(m, tp, i, f2, b.locals@.len())))) } else { None },
                        None => None,
                    },
                    None => None,
                }
            },
            None => None,
        } },
        _ => None,
    }
}

} // verus!
