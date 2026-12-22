//! The secret-reach check's theorem over `sem` (carryover sc-ct-taint-sem): closed tables and clean flows give equal
//! leakage traces for runs that differ only in the sources. `taint_ni` below is the statement; it is NOT proved here yet
//! (a spec fn claims nothing: the row stays open until a proof fn ensures it).
//!
//! **The runs.** `nrun` is written after `sem::mir_run`'s run of `insts[i]`: its values, places, operands, statements, leaf
//! calls, argument passing and a call's write-back are `sem`'s own fns, called here. It differs from `mir_run` in a drop:
//! `sem::drop_step` keeps what the glue leaves in the dropped place, `ndrop` keeps the caller's frame. No lemma ties the two
//! yet; missing is the link: a completed `mir_run` whose states fit their types and that meets no UB is an `nrun` in the
//! world that changes nothing, with the same events apart from the releases and the unfollowed callees' events. `nrun` adds:
//! - a *world* (`World`) picks what a `source` node holds: each value written to one, at its fn's entry, by an assignment
//!   or by a call, becomes `w.src(i, l, v)`. Two runs that differ only in the sources are two worlds (`worlds`: values of
//!   one shape, `ctcore::ct::shape_eq`, since a buffer's length is public, spec D7);
//! - the trace holds the leakage events of the fns the reach follows (`taint::follows`). A callee it does not follow (a
//!   manifest root, which ct-check checks, or an `exclude`) adds no event of its own;
//! - what a reviewed entry declares public is a release, a `Declass` event, as `ct_mir`'s are: every `public` node's value
//!   at every step (`pubs`), and of a callee the reach does not follow, its `public` parameters and the shape of its
//!   result and of what it leaves behind its `&mut` arguments (`outs`; for a `verdict` root, its accept bits too). The
//!   shape holds an excluded fn's variants, which the check itself takes as secret (`taint_kind::kret`): so the claim is of
//!   runs whose excluded fns return the same variants, weaker there than what the check tests.
//!
//! **The claim** (`ni_run`): two such runs of a followed fn, from frames that agree by the tables (`agree`), have equal
//! traces, or traces that first differ at two different releases (`ctcore::ct::diverge`, as `pipeline::ct_out`).
//!
//! **The runs it leaves out.** Where `nrun` is `None`, `ni_run` says nothing: a run that executes a block outside `sem`'s
//! subset (`block_ok`: a raw pointer, a union, a transmute, a `copy_nonoverlapping`), or in which a local holds a `&mut`
//! inside a struct, a tuple or a closure (`fit` and `args_ok` ask `mut_free`). The check's rules for those have no theorem
//! here. The fixtures `ct_taint::drop_orig` and `ct_taint::drop_back` are such runs (`OnDrop` and `TagDrop` hold a `&mut`): so
//! `taint_ni`, once proved, would still not catch the hole in the drop rules that docs/rca/2026-12-22-taint-drop-back.md fixed.
//!
//! **What it assumes beside the tables** (`sem_sites`, `anns_ok`, `lens_ok`), each a static test over the dump that no check makes
//! yet:
//! - `leaf_site`: `sem` runs a std-model fn (`std_model`) as a leaf by its row, and the reach analyses the body the dump
//!   holds for it, which nothing ties to the row: at a call of one, the arguments its row leaks are public and the
//!   destination takes what its row returns;
//! - `tick_site`: a call of `byteq`'s marked `tick` emits `Tick(k)`: `k` is public (`ct::ok_term`'s rule for a root);
//! - `lens_ok`: a `length` entry's struct is a `Vec`, or a type `sem` has no value of;
//! - `anns_ok`: a `Field` projection's type annotation is the field's type (`sem` never reads it, the kind tables do).
//!
//! And of the runs: every state's values have their locals' types (`fits`), the "rustc-typed MIR" premise of TRUSTED.md's
//! "CT semantics" row, and no step is UB (`ub`: a read under a variant the value does not hold); else no run (`None`).
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint::{analysed, any_t, follows, idx_locals, in_t, len_struct, lfree, op_locals, place_locals, pub_node, src_node, t_closed, term_flow_ok};
#[cfg(verus_keep_ghost)]
use crate::taint::{verdict, vroot, TPol};
#[cfg(verus_keep_ghost)]
use crate::taint_acc::{a_closed, vacc};
#[cfg(verus_keep_ghost)]
use crate::taint_kind::{k_closed, kb, km, kown, KTabs};
#[cfg(verus_keep_ghost)]
use crate::taint_org::g_closed;
#[cfg(verus_keep_ghost)]
use crate::typed::{field_ty, lemma_extend};
#[cfg(verus_keep_ghost)]
use crate::ub::{op_ub, ops_ub, place_ub, stmt_ub};
#[cfg(verus_keep_ghost)]
use ctcore::ct::{diverge, shape_eq};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, mark_ev, Loc, Root, PE};
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::{IntTy as CTy, Mark as CMark};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ worlds

/// What the sources hold: a value `v` written to `source` node `(i, l)` becomes `src(i, l, v)`.
pub ghost struct World { pub src: spec_fn(nat, nat, Val) -> Val }

/// Two worlds give a source values of one shape.
pub open spec fn worlds(w1: World, w2: World) -> bool {
    forall|i: nat, l: nat, a: Val, b: Val| #![trigger (w1.src)(i, l, a), (w2.src)(i, l, b)]
        shape_eq(a, b) ==> shape_eq((w1.src)(i, l, a), (w2.src)(i, l, b))
}

/// The value local `l` stands for: what a `&mut` local points to, else its own.
pub open spec fn cell(fr: Frame, l: nat) -> Option<Val> {
    match root_val(fr, Root::Local(l)) { Some(Val::Mut(x)) => load(fr, x), r => r }
}

/// `fr` after a write to local `l` of fn `i`, in world `w`.
pub open spec fn src_put(w: World, m: MirCrate, tp: TPol, i: nat, fr: Frame, l: nat) -> Frame {
    if src_node(m, tp, i, l) {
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

/// What a completed call of fn `j`, which the reach does not follow, releases of its final frame `cf`.
pub open spec fn outs(m: MirCrate, pol: Policy, tp: TPol, j: nat, cf: Frame) -> Seq<Event> {
    let ty = inst_body(m, j)->Some_0.locals@[0].ty;
    let r = cf.locals[0];
    let x = if vroot(m, pol, tp, j) { r } else if vacc(m, pol, tp, j) { acc_skel(m, ty, r) } else { skel(r) };
    seq![Event::Declass(Val::Tup(seq![x] + Seq::new(cf.slots.len(), |k: int| skel(cf.slots[k]))))]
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

/// `v` may be held by a local of type `ty`: unassigned (`Unit`), a value of the type, or a `&mut`'s location whose
/// pointee is one of the pointee type.
pub open spec fn fit(m: MirCrate, fr: Frame, ty: Ty, v: Val) -> bool {
    v is Unit || match v {
        Val::Mut(l) => rigid(m, ty) matches Some(RigidTy::Ref(_, p, Mutability::Mut))
            && (load(fr, l) matches Some(x) && mut_free(x) && (x is Unit || wt_val(m, p, x))),
        _ => mut_free(v) && wt_val(m, ty, v),
    }
}

/// Every local's value fits its type.
pub open spec fn fits(m: MirCrate, b: Body, fr: Frame) -> bool {
    fr.locals.len() == b.locals@.len() && forall|l: int| 0 <= l < fr.locals.len() ==> fit(m, fr, b.locals@[l].ty, #[trigger] fr.locals[l])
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

/// One statement: `sem::exec_stmt`, the world's pick, and the public nodes.
pub open spec fn nstmt(w: World, m: MirCrate, tp: TPol, i: nat, b: Body, fr: Frame, s: Statement) -> Option<(Frame, Seq<Event>)> {
    match exec_stmt(m, b, fr, s) {
        Some((f1, e, _)) => if stmt_ub(m, b, fr, s) { None } else {
            let f2 = match stmt_dest(s) { Some(l) => src_put(w, m, tp, i, f1, l), None => f1 };
            if fits(m, b, f2) { Some((f2, e + pubs(m, tp, i, f2, b.locals@.len()))) } else { None }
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
            if fits(m, b, f0) {
                match nblock(w, m, pol, tp, i, b, 0, f0, fuel) {
                    Some((f, e)) => Some((f, pubs(m, tp, i, f0, b.locals@.len()) + e)),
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
    if fuel == 0 || bb >= b.blocks@.len() || !block_ok(m, cpol(pol), b, b.blocks@[bb as int]) { None } else {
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

/// A body call, `sem::body_call`: the result, the caller's frame after write-back, and the trace: the callee's when the
/// reach follows it, else its releases.
pub open spec fn nbody(w: World, m: MirCrate, pol: Policy, tp: TPol, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat) -> Option<(Val, Frame, Seq<Event>)>
    decreases fuel, 0nat,
{
    let en = mir_entry(m, j, vs, call_slots(m, cb, fr, vs));
    if fuel == 0 || !args_ok(m, cb, fr, vs) { None } else {
        match nrun(w, m, pol, tp, j, en, (fuel - 1) as nat) {
            Some((cf, e)) => match return_to(m, cb, fr, vs, cf) {
                Some((r, f2)) => Some((r, f2, if follows(m, pol, tp, j) { mark_ev(key_mark(m.insts@[j as int]), vs) + e } else {
                    pubs(m, tp, j, src_entry(w, m, tp, j, en, cb.arg_count as nat), cb.locals@.len()) + outs(m, pol, tp, j, cf)
                })),
                None => None,
            },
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
                        if fits(m, b, f4) { Some((Some(tb), f4, e1 + e3 + e2 + pubs(m, tp, i, f4, b.locals@.len()))) } else { None }
                    },
                    None => None,
                },
                None => None,
            }
        },
        _ => None,
    }
}

/// `sem::drop_step`'s events. The frame is the caller's: in `sem`'s subset a dropped value holds no
/// borrow (`args_ok`), so its glue writes only into the place it drops, which MIR leaves uninitialized and nothing reads.
pub open spec fn ndrop(w: World, m: MirCrate, pol: Policy, tp: TPol, i: nat, b: Body, place: Place, tb: nat, fr: Frame, fuel: nat) -> NStep
    decreases fuel, 1nat,
{
    match (place_ty(m, b, place), eval_place(fr, place)) {
        (Some(t), Some((PRes::At(l), e))) => if place_ub(fr, place) { None } else { match drop_row(m, t) {
            Some(d) => if d.empty || vec_int(m, t) { Some((Some(tb), fr, e)) } else {
                match glue_of(m, d.glue) {
                    Some((j, gb)) => match nbody(w, m, pol, tp, j, gb, seq![Val::Mut(l)], fr, fuel) {
                        Some((_, _, e2)) => Some((Some(tb), fr, e + e2)),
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

// ------------------------------------------------------------------ agreement by the tables

/// The type of part `k` of a tuple's, a variant's or a sequence's value of type `ty` (`None`: not known).
pub open spec fn part_ty(m: MirCrate, ty: Option<Ty>, v: Val, k: nat) -> Option<Ty> {
    match ty {
        Some(t) => match v {
            Val::Tup(_) => field_ty(m, strip_pat(m, t), None, k),
            Val::Adt(d, _) => field_ty(m, strip_pat(m, t), Some(d), k),
            Val::Arr(_) => crate::typed::elem_ty(m, strip_pat(m, t)),
            _ => None,
        },
        None => None,
    }
}

/// **Two values of a tainted local's own storage**, of one shape: the bytes the kind tables hold public are equal. An
/// integer is when the `o` bit is clear, a bool when either the `o` or the accept bit is; behind a pointer (a `Shr`, a
/// `Vec`'s elements), any.
pub open spec fn own_eq(m: MirCrate, ty: Option<Ty>, o: bool, a: bool, x: Val, y: Val) -> bool
    decreases x,
{
    match (x, y) {
        (Val::Int(p), Val::Int(q)) => p == q || (o && (a || !(ty matches Some(t) && int_ty(m, strip_pat(m, t)) == Some(CTy::Bool)))),
        (Val::Tup(xs), Val::Tup(ys)) => forall|k: int| 0 <= k < xs.len() && k < ys.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), o, a, #[trigger] xs[k], ys[k]),
        (Val::Adt(_, xs), Val::Adt(_, ys)) => forall|k: int| 0 <= k < xs.len() && k < ys.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), o, a, #[trigger] xs[k], ys[k]),
        (Val::Arr(xs), Val::Arr(ys)) => (ty matches Some(t) && vec_elem(m, t) is Some)
            || forall|k: int| 0 <= k < xs.len() && k < ys.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), o, a, #[trigger] xs[k], ys[k]),
        _ => true,
    }
}

/// Fn `i`'s local `l` in two frames: equal when untainted; else of one shape, and equal in what its kinds hold public.
pub open spec fn loc_agree(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, l: nat, x: Val, y: Val) -> bool {
    if in_t(t, i as int, l as int) {
        shape_eq(x, y) && own_eq(m, Some(b.locals@[l as int].ty), kb(t, kt.o, i, l), kb(t, at, i, l), x, y)
    } else { x == y }
}

/// **Two frames of fn `i` agree by the tables**: every local does, and slot `k` (behind parameter `k + 1`'s pointer) by
/// that parameter's taint; and an untainted local stands for equal values (`cell`): its pointer leads to no secret.
pub open spec fn agree(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, f1: Frame, f2: Frame) -> bool {
    &&& f1.locals.len() == b.locals@.len() && f2.locals.len() == b.locals@.len() && f1.slots.len() == f2.slots.len()
    &&& forall|l: int| #![trigger f1.locals[l]] #![trigger f2.locals[l]] 0 <= l < f1.locals.len() ==> loc_agree(m, b, t, kt, at, i, l as nat, f1.locals[l], f2.locals[l])
    &&& forall|k: int| #![trigger f1.slots[k]] #![trigger f2.slots[k]] 0 <= k < f1.slots.len()
        ==> if in_t(t, i as int, k + 1) { shape_eq(f1.slots[k], f2.slots[k]) } else { f1.slots[k] == f2.slots[k] }
    &&& forall|l: nat| l < f1.locals.len() && !in_t(t, i as int, l as int) ==> #[trigger] cell(f1, l) == cell(f2, l)
}

// ------------------------------------------------------------------ the static tests no check makes yet

/// At a call of std-model fn `f`: no argument its row leaks (an index, a range, a size, `from_elem`'s element) or cuts a
/// length by has an own byte that may be secret, and the destination takes what the row returns of its arguments.
pub open spec fn leaf_site(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, f: StdFn, args: Seq<Operand>, dest: Place) -> bool {
    let pb = |k: int| k < args.len() ==> !kown(m, tp, b, t, kt, i, args[k]);
    let d = dest.local as nat;
    &&& match f {
        StdFn::VecWithCapacity => pb(0),
        StdFn::VecFromElem => pb(0) && pb(1),
        StdFn::VecTruncate | StdFn::VecSet | StdFn::VecIndex => pb(1),
        StdFn::SliceSubrange => pb(1) && pb(2),
        _ => true,
    }
    &&& (f is VecAsSlice || f is ArrayAsSlice || f is VecIndex || f is SliceSubrange || f is SliceToVec || f is Wrapping)
        && (exists|k: int| 0 <= k < args.len() && any_t(t, i, op_locals(#[trigger] args[k]))) && !pub_node(m, tp, i, d) ==> in_t(t, i as int, d as int)
    &&& (f is VecPush || f is VecExtendFromSlice || f is VecSet) && (exists|k: int| 0 <= k < args.len() && any_t(t, i, op_locals(#[trigger] args[k])))
        ==> args.len() > 0 && forall|q: int| 0 <= q < op_locals(args[0]).len() && !pub_node(m, tp, i, #[trigger] op_locals(args[0])[q])
            && !lfree(m, b, op_locals(args[0])[q]) ==> in_t(t, i as int, op_locals(args[0])[q] as int)
    &&& f is Wrapping && (exists|k: int| 0 <= k < args.len() && kown(m, tp, b, t, kt, i, #[trigger] args[k])) ==> km(t, kt.o, i, d)
}

/// A call of the marked `tick`: its amount, which its `Tick` event shows, is public.
pub open spec fn tick_site(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, j: nat, args: Seq<Operand>) -> bool {
    key_mark(m.insts@[j as int]) is Tick && args.len() > 1 ==> !kown(m, tp, b, t, kt, i, args[1])
}

pub open spec fn call_site(m: MirCrate, pol: Policy, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => match callee_of(m, func) {
            Some((j, g)) => if is_leaf(m, cpol(pol), m.insts@[j as int].key@, g) {
                std_model(m, m.insts@[j as int].key@, g) matches Some(f) ==> leaf_site(m, tp, b, t, kt, i, f, args@, destination)
            } else { tick_site(m, tp, b, t, kt, i, j, args@) },
            None => true,
        },
        _ => true,
    }
}

/// Every call of an analysed fn passes `call_site`.
pub open spec fn sem_sites(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs) -> bool {
    forall|i: nat, bb: int| i < m.insts@.len() && analysed(m, pol, i) && 0 <= bb < inst_body(m, i)->Some_0.blocks@.len()
        ==> call_site(m, pol, tp, inst_body(m, i)->Some_0, t, kt, i, #[trigger] inst_body(m, i)->Some_0.blocks@[bb].terminator.kind)
}

/// Every struct a `length` entry names is one whose values `sem` holds as an `Arr` (a `Vec`) or has none of (`RawVecInner`,
/// which holds a raw pointer): so equal shapes are equal lengths, and `sem` reads no length field.
pub open spec fn lens_ok(m: MirCrate, tp: TPol) -> bool {
    forall|ty: Ty| #[trigger] adt_row(m, ty) matches Some(a) && a.kind is Struct && len_struct(tp, a.name@)
        ==> vec_elem(m, ty) is Some || !ty_free(m, ty, tfuel(m), true)
}

/// Along the first `n` projections of `ps` from type `t`, each `Field`'s annotation is the field's type.
pub open spec fn ann_along(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> bool
    decreases n,
{
    if n == 0 { true } else {
        ann_along(m, t, ps, (n - 1) as nat) && match ps[n - 1] {
            ProjectionElem::Field(f, ft) => {
                let var = if n >= 2 { match ps[n - 2] { ProjectionElem::Downcast(k) => Some(k as nat), _ => None } } else { None };
                match tys_along(m, t, ps, (n - 1) as nat) { Some(u) => field_ty(m, u, var, f as nat) == Some(ft), None => false }
            },
            _ => true,
        }
    }
}

pub open spec fn ann_ok(m: MirCrate, b: Body, p: Place) -> bool {
    p.local < b.locals@.len() && ann_along(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len())
}

pub open spec fn op_ann(m: MirCrate, b: Body, o: Operand) -> bool { match o { Operand::Copy(p) => ann_ok(m, b, p), Operand::Move(p) => ann_ok(m, b, p), _ => true } }

pub open spec fn rv_ann(m: MirCrate, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => ann_ok(m, b, p),
        Rvalue::CopyForDeref(p) => ann_ok(m, b, p),
        Rvalue::Discriminant(p) => ann_ok(m, b, p),
        Rvalue::Len(p) => ann_ok(m, b, p),
        Rvalue::Ref(_, _, p) => ann_ok(m, b, p),
        Rvalue::Reborrow(_, _, p) => ann_ok(m, b, p),
        Rvalue::Aggregate(_, os) => forall|k: int| 0 <= k < os@.len() ==> op_ann(m, b, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, x, y) => op_ann(m, b, x) && op_ann(m, b, y),
        Rvalue::CheckedBinaryOp(_, x, y) => op_ann(m, b, x) && op_ann(m, b, y),
        Rvalue::Cast(_, o, _) => op_ann(m, b, o),
        Rvalue::Repeat(o, _) => op_ann(m, b, o),
        Rvalue::UnaryOp(_, o) => op_ann(m, b, o),
        Rvalue::Use(o, _) => op_ann(m, b, o),
        _ => true,
    }
}

/// Body `b`'s field annotations are its fields' types.
pub open spec fn anns_ok(m: MirCrate, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> match (#[trigger] b.blocks@[bb].statements@[k]).kind { StatementKind::Assign(p, rv) => ann_ok(m, b, p) && rv_ann(m, b, rv), _ => true }
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> match (#[trigger] b.blocks@[bb]).terminator.kind {
        TerminatorKind::SwitchInt { discr, .. } => op_ann(m, b, discr),
        TerminatorKind::Assert { cond, .. } => op_ann(m, b, cond),
        TerminatorKind::Drop { place, .. } => ann_ok(m, b, place),
        TerminatorKind::Call { args, destination, .. } => ann_ok(m, b, destination) && forall|k: int| 0 <= k < args@.len() ==> op_ann(m, b, #[trigger] args@[k]),
        _ => true,
    }
}

// ------------------------------------------------------------------ rules proved: untainted reads, branches, asserts

proof fn lemma_get_mf(v: Val, e: PE)
    requires mut_free(v),
    ensures mut_free(get(v, e)),
{
}

/// A place none of whose locals is tainted evaluates alike in frames that agree: to one location (or snapshot), which
/// holds equal values, with equal events.
proof fn lemma_places(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, f1: Frame, f2: Frame, p: Place, n: nat)
    requires agree(m, b, t, kt, at, i, f1, f2), fits(m, b, f1), !any_t(t, i, place_locals(p)), n <= p.projection@.len(),
    ensures ({
        let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
        let r = places(f1, base, p.projection@, n);
        &&& r == places(f2, base, p.projection@, n)
        &&& r matches Some((q, _)) ==> {
            &&& pres_val(f1, q) == pres_val(f2, q)
            &&& q == base || (pres_val(f1, q) matches Some(v) ==> mut_free(v))
        }
    }),
    decreases n,
{
    let l = p.local as nat;
    let base = PRes::At(Loc { root: Root::Local(l), path: seq![] });
    assert(place_locals(p)[0] == l);
    assert(!in_t(t, i as int, l as int));
    if n == 0 {
        if l < f1.locals.len() { assert(loc_agree(m, b, t, kt, at, i, l, f1.locals[l as int], f2.locals[l as int])); }
    } else {
        lemma_places(m, b, t, kt, at, i, f1, f2, p, (n - 1) as nat);
        let e = p.projection@[n - 1];
        if let Some((q, _)) = places(f1, base, p.projection@, (n - 1) as nat) {
            if let Some(cur) = pres_val(f1, q) {
                if q == base { assert(cur == f1.locals[l as int]); assert(fit(m, f1, b.locals@[l as int].ty, cur)); }
                match e {
                    ProjectionElem::Deref => {
                        if cur is Mut { assert(q == base); assert(cell(f1, l) == cell(f2, l)); }
                    },
                    ProjectionElem::Index(x) => {
                        lemma_idx_in(p.projection@, n - 1);
                        let k = choose|k: int| 0 <= k < idx_locals(p.projection@).len() && idx_locals(p.projection@)[k] == x as nat;
                        assert(place_locals(p)[k + 1] == x as nat);
                        assert(!in_t(t, i as int, x as int));
                        if (x as int) < f1.locals.len() { assert(loc_agree(m, b, t, kt, at, i, x as nat, f1.locals[x as int], f2.locals[x as int])); }
                    },
                    _ => {},
                }
                if let Some((q2, _)) = proj_step(f1, q, e) {
                    if !(e is Deref) {
                        let pe = choose|pe: PE| q2 == extend(q, pe);
                        lemma_extend(f1, q, pe);
                        lemma_extend(f2, q, pe);
                        if !(cur is Mut) { lemma_get_mf(cur, pe); }
                    }
                }
            }
        }
    }
}

proof fn lemma_idx_in(ps: Seq<ProjectionElem>, j: int)
    requires 0 <= j < ps.len(), ps[j] is Index,
    ensures exists|k: int| 0 <= k < idx_locals(ps).len() && #[trigger] idx_locals(ps)[k] == ps[j]->Index_0 as nat,
    decreases ps.len(),
{
    let (a, z) = (idx_locals(ps.drop_last()), idx_locals(ps));
    if j == ps.len() - 1 { assert(z[a.len() as int] == ps[j]->Index_0 as nat); } else {
        assert(ps.drop_last()[j] == ps[j]);
        lemma_idx_in(ps.drop_last(), j);
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == ps[j]->Index_0 as nat;
        assert(z[k] == a[k]);
    }
}

/// An operand none of whose locals is tainted has one value and equal events.
proof fn lemma_op_same(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, f1: Frame, f2: Frame, o: Operand)
    requires agree(m, b, t, kt, at, i, f1, f2), fits(m, b, f1), !any_t(t, i, op_locals(o)),
    ensures eval_op(m, f1, o) == eval_op(m, f2, o),
{
    match o {
        Operand::Copy(p) => lemma_places(m, b, t, kt, at, i, f1, f2, p, p.projection@.len()),
        Operand::Move(p) => lemma_places(m, b, t, kt, at, i, f1, f2, p, p.projection@.len()),
        _ => {},
    }
}

/// **The rule of a jump, a branch, an assert and a return**, its test untainted (`taint::term_flow_ok`): from frames that
/// agree, two runs take one step to one block with one trace, and the frames still agree. The other half of
/// `taint_kind::kterm_flow_ok`, a tainted test whose own bytes are public by kind, is open (carryover sc-ct-taint-sem).
proof fn lemma_branch(w1: World, w2: World, m: MirCrate, pol: Policy, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat,
    f1: Frame, f2: Frame, tk: TerminatorKind, fuel: nat)
    requires agree(m, b, t, kt, at, i, f1, f2), fits(m, b, f1), term_flow_ok(t, i, tk),
        tk is Goto || tk is SwitchInt || tk is Assert || tk is Return,
        nterm(w1, m, pol, tp, i, b, tk, f1, fuel) is Some, nterm(w2, m, pol, tp, i, b, tk, f2, fuel) is Some,
    ensures ({
        let (x, y) = (nterm(w1, m, pol, tp, i, b, tk, f1, fuel)->Some_0, nterm(w2, m, pol, tp, i, b, tk, f2, fuel)->Some_0);
        x.0 == y.0 && x.2 == y.2 && x.1 == f1 && y.1 == f2
    }),
{
    match tk {
        TerminatorKind::SwitchInt { discr, .. } => lemma_op_same(m, b, t, kt, at, i, f1, f2, discr),
        TerminatorKind::Assert { cond, .. } => lemma_op_same(m, b, t, kt, at, i, f1, f2, cond),
        _ => {},
    }
}

// ------------------------------------------------------------------ the theorem's statement

/// Completed runs `x` and `y` of fn `i`: equal traces and final frames that agree, or traces that first differ at two
/// different releases.
pub open spec fn ni_out(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, x: (Frame, Seq<Event>), y: (Frame, Seq<Event>)) -> bool {
    (x.1 == y.1 && agree(m, b, t, kt, at, i, x.0, y.0)) || diverge(x.1, y.1)
}

/// **Noninterference of fn `i`**: completed runs in two worlds, from entry frames that agree by the tables, leak the same.
pub open spec fn ni_run(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat) -> bool {
    forall|w1: World, w2: World, f1: Frame, f2: Frame, fuel: nat|
        #![trigger nrun(w1, m, pol, tp, i, f1, fuel), nrun(w2, m, pol, tp, i, f2, fuel)]
        worlds(w1, w2) && agree(m, inst_body(m, i)->Some_0, t, kt, at, i, f1, f2)
            && nrun(w1, m, pol, tp, i, f1, fuel) is Some && nrun(w2, m, pol, tp, i, f2, fuel) is Some
            ==> ni_out(m, inst_body(m, i)->Some_0, t, kt, at, i, nrun(w1, m, pol, tp, i, f1, fuel)->Some_0, nrun(w2, m, pol, tp, i, f2, fuel)->Some_0)
}

/// **The theorem of the secret-reach check** (the statement; its proof is carryover sc-ct-taint-sem): over a dump whose
/// tables are closed (`taint_wit`'s conjuncts) and whose verdict passes, every fn the reach follows is noninterferent.
pub open spec fn taint_ni(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>,
    g: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>) -> bool
{
    t_closed(m, pol, tp, t, o, h) && g_closed(m, tp, g) && k_closed(m, pol, tp, t, o, kt) && a_closed(m, pol, tp, t, o, kt, at)
        && verdict(m, pol, tp, rt, t, o, h, g, kt, at) && sem_sites(m, pol, tp, t, kt) && lens_ok(m, tp)
        && (forall|i: nat| i < m.insts@.len() && #[trigger] follows(m, pol, tp, i) ==> anns_ok(m, inst_body(m, i)->Some_0))
        ==> forall|i: nat| i < m.insts@.len() && #[trigger] follows(m, pol, tp, i) ==> ni_run(m, pol, tp, t, kt, at, i)
}

} // verus!
