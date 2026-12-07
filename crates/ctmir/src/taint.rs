//! The secret-reach check's statement (docs/rca/2026-12-07-ct-scope-unlisted-reach.md, the catch for RCA
//! ct-scope-pem-unlisted's class C1): which fns the declared secrets reach through the dump's
//! calls and data flow, and what a passing report claims about them. The checker is
//! `taint_vd::taint_pipeline`; its ensures is `taint_sound` below.
//!
//! The taint file (`tools/ct-driver/taint.txt`) is read with the manifest's word grammar
//! (`policy::all_ents`: words up to the first word starting with `#`; a path's words joined by
//! one space). Every entry line must carry a `#` comment, its reason (checked, not stated).
//!
//! ```text
//! source  <fn path> <local>   # why   the local (a parameter or a let, by its debug name) holds a secret
//! public  <fn path> <local>   # why   the local is declared public: no flow enters it
//! exclude <fn path>           # why   the fn may run on secrets without being a ct-check root
//! ```
//!
//! **The reach** (`closed`), over one dump, per (fn instance, MIR local) node, flow- and
//! field-insensitive. A node is tainted (`in_t`) when:
//! - it is a declared source;
//! - in an analysed fn (one with a body whose path is not a manifest root), an `Assign`'s
//!   place local, when a local its rvalue reads or its place indexes by is tainted; and,
//!   when the place local's type is not `ty_free` (it can carry a `&mut`, a raw pointer, a `Box`
//!   or an `UnsafeCell`, so a write through it may land in what it points to), each local the
//!   rvalue reads, when the place local is tainted (the alias rule);
//! - every local of an analysed fn holding an opaque statement (an intrinsic, or a construct the
//!   MIR mirror does not know), once any of its locals is;
//! - at a call in an analysed fn: the destination local, when an argument carries taint into
//!   the callee or the callee may originate taint (`orig`); each argument local whose type is
//!   not `ty_free`, likewise, or when the destination is tainted and not `ty_free`; and the
//!   callee's parameter `k + 1`, when argument `k` is tainted (the callee is then `hit`);
//! - at a `Drop` of a tainted place in an analysed fn: its drop glue's parameter (`hit`).
//!
//! A `public` node is never entered. `orig` holds of every fn holding a source and of every fn
//! calling (or dropping through) one that does. Implicit flows (a branch on a secret) are not
//! followed: the branch is in a fn the reach holds, whose listing must cover what it reveals.
//!
//! **The verdict** (`verdict`): every reached fn (a tainted node or `hit`) is a manifest root
//! whose tainted parameters its `ct::secret` labels (or `label` line) declare secret, resolved
//! in some dump of the run (`roots_ok`), or an `exclude` entry; no reached analysed fn holds a
//! terminator the mirror does not know; no tainted call or drop has an unresolved target; no
//! tainted pointer comes from a constant or a thread-local (a static the reach cannot follow);
//! and every `source` entry names a node in some dump (`sources_found`).
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[cfg(verus_keep_ghost)]
use crate::json::print;
#[cfg(verus_keep_ghost)]
use crate::pipeline::{declared, ghost_params};
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::{fn_path, root_of, views};
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::text::join;
use vstd::prelude::*;

verus! {

/// The taint file: `source` and `public` entries as (path, local name), `exclude` paths.
pub struct TPol {
    pub sources: Vec<(Vec<u8>, Vec<u8>)>,
    pub publics: Vec<(Vec<u8>, Vec<u8>)>,
    pub excludes: Vec<Vec<u8>>,
}

pub open spec fn pv(v: Seq<(Vec<u8>, Vec<u8>)>) -> Seq<(Seq<u8>, Seq<u8>)> { v.map_values(|p: (Vec<u8>, Vec<u8>)| (p.0@, p.1@)) }

/// A `source`/`public` entry `[kind, path words.., name]`: (path, name).
pub open spec fn named_entry(e: Seq<Seq<u8>>) -> (Seq<u8>, Seq<u8>) { (join(e.subrange(1, e.len() - 1), b" "@), e.last()) }

pub open spec fn named_of(es: Seq<Seq<Seq<u8>>>, kind: Seq<u8>) -> Seq<(Seq<u8>, Seq<u8>)>
    decreases es.len(),
{
    if es.len() == 0 { seq![] } else {
        named_of(es.drop_last(), kind) + if es.last()[0] == kind { seq![named_entry(es.last())] } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() }
    }
}

pub open spec fn tkind_ok(e: Seq<Seq<u8>>) -> bool {
    (e.len() >= 2 && e[0] == b"exclude"@) || (e.len() >= 3 && (e[0] == b"source"@ || e[0] == b"public"@))
}

/// **The taint file's grammar**: `tp` is what file `t` says.
pub open spec fn tpol_of(t: Seq<u8>, tp: TPol) -> bool {
    let es = all_ents(seq![t]);
    &&& forall|k: int| 0 <= k < es.len() ==> tkind_ok(#[trigger] es[k])
    &&& pv(tp.sources@) == named_of(es, b"source"@)
    &&& pv(tp.publics@) == named_of(es, b"public"@)
    &&& views(tp.excludes@) == paths_of(es, b"exclude"@)
}

// ------------------------------------------------------------------ nodes

/// Node (fn `i`, local `l`) is in `t`.
pub open spec fn in_t(t: Seq<Seq<bool>>, i: int, l: int) -> bool { 0 <= i < t.len() && 0 <= l < t[i].len() && t[i][l] }

/// Debug info binding `name` to plain local `l`.
pub open spec fn names_local(b: Body, name: Seq<u8>, l: nat) -> bool {
    exists|k: int| 0 <= k < b.var_debug_info@.len() && (#[trigger] b.var_debug_info@[k]).name@ == name
        && b.var_debug_info@[k].value is Place && b.var_debug_info@[k].value->Place_0.local == l
        && b.var_debug_info@[k].value->Place_0.projection@.len() == 0
}

/// Entry `(path, name)` names node `(i, l)` of `m`.
pub open spec fn entry_node(m: MirCrate, e: (Seq<u8>, Seq<u8>), i: nat, l: nat) -> bool {
    i < m.insts@.len() && fn_path(m, i) == e.0 && (inst_body(m, i) matches Some(b) && names_local(b, e.1, l))
}

pub open spec fn src_node(m: MirCrate, tp: TPol, i: nat, l: nat) -> bool {
    exists|k: int| 0 <= k < tp.sources@.len() && entry_node(m, #[trigger] pv(tp.sources@)[k], i, l)
}

pub open spec fn pub_node(m: MirCrate, tp: TPol, i: nat, l: nat) -> bool {
    exists|k: int| 0 <= k < tp.publics@.len() && entry_node(m, #[trigger] pv(tp.publics@)[k], i, l)
}

pub open spec fn src_fn(m: MirCrate, tp: TPol, i: nat) -> bool { exists|l: nat| src_node(m, tp, i, l) }

/// The path is a manifest root: the reach does not enter it (ct-check checks its body).
pub open spec fn root_path(pol: Policy, p: Seq<u8>) -> bool { has(pol.roots@, p) }

/// Fn `i` has a body the reach enters.
pub open spec fn analysed(m: MirCrate, pol: Policy, i: nat) -> bool {
    inst_body(m, i) is Some && !root_path(pol, fn_path(m, i))
}

// ------------------------------------------------------------------ locals of MIR terms

pub open spec fn idx_locals(ps: Seq<ProjectionElem>) -> Seq<nat>
    decreases ps.len(),
{
    if ps.len() == 0 { seq![] } else {
        idx_locals(ps.drop_last()) + match ps.last() { ProjectionElem::Index(l) => seq![l as nat], _ => Seq::<nat>::empty() }
    }
}

pub open spec fn place_locals(p: Place) -> Seq<nat> { seq![p.local as nat] + idx_locals(p.projection@) }

pub open spec fn op_locals(o: Operand) -> Seq<nat> {
    match o { Operand::Copy(p) => place_locals(p), Operand::Move(p) => place_locals(p), _ => seq![] }
}

pub open spec fn ops_locals(os: Seq<Operand>) -> Seq<nat>
    decreases os.len(),
{
    if os.len() == 0 { seq![] } else { ops_locals(os.drop_last()) + op_locals(os.last()) }
}

/// The locals an rvalue reads (the places it reads or borrows, and their index locals).
pub open spec fn rv_reads(rv: Rvalue) -> Seq<nat> {
    match rv {
        Rvalue::AddressOf(_, p) => place_locals(p),
        Rvalue::CopyForDeref(p) => place_locals(p),
        Rvalue::Discriminant(p) => place_locals(p),
        Rvalue::Len(p) => place_locals(p),
        Rvalue::Ref(_, _, p) => place_locals(p),
        Rvalue::Reborrow(_, _, p) => place_locals(p),
        Rvalue::Aggregate(_, os) => ops_locals(os@),
        Rvalue::BinaryOp(_, a, b) => op_locals(a) + op_locals(b),
        Rvalue::CheckedBinaryOp(_, a, b) => op_locals(a) + op_locals(b),
        Rvalue::Cast(_, o, _) => op_locals(o),
        Rvalue::Repeat(o, _) => op_locals(o),
        Rvalue::UnaryOp(_, o) => op_locals(o),
        Rvalue::Use(o, _) => op_locals(o),
        _ => seq![],
    }
}

// ------------------------------------------------------------------ constructs the mirror does not know

pub open spec fn proj_opq(ps: Seq<ProjectionElem>) -> bool { exists|k: int| 0 <= k < ps.len() && #[trigger] ps[k] is Unknown }

pub open spec fn place_opq(p: Place) -> bool { proj_opq(p.projection@) }

pub open spec fn op_opq(o: Operand) -> bool {
    match o { Operand::Copy(p) => place_opq(p), Operand::Move(p) => place_opq(p), Operand::Unknown(_) => true, _ => false }
}

pub open spec fn ops_opq(os: Seq<Operand>) -> bool { exists|k: int| 0 <= k < os.len() && op_opq(#[trigger] os[k]) }

pub open spec fn rv_opq(rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => place_opq(p),
        Rvalue::CopyForDeref(p) => place_opq(p),
        Rvalue::Discriminant(p) => place_opq(p),
        Rvalue::Len(p) => place_opq(p),
        Rvalue::Ref(_, _, p) => place_opq(p),
        Rvalue::Reborrow(_, _, p) => place_opq(p),
        Rvalue::Aggregate(_, os) => ops_opq(os@),
        Rvalue::BinaryOp(_, a, b) => op_opq(a) || op_opq(b),
        Rvalue::CheckedBinaryOp(_, a, b) => op_opq(a) || op_opq(b),
        Rvalue::Cast(_, o, _) => op_opq(o),
        Rvalue::Repeat(o, _) => op_opq(o),
        Rvalue::UnaryOp(_, o) => op_opq(o),
        Rvalue::Use(o, _) => op_opq(o),
        Rvalue::ThreadLocalRef(_) => false,
        Rvalue::Unknown(_) => true,
    }
}

/// A statement whose data flow the rules do not spell out: every local of its fn is then one node.
pub open spec fn stmt_opq(s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => place_opq(p) || rv_opq(rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => place_opq(place),
        StatementKind::Intrinsic(_) => true,
        StatementKind::Unknown(_) => true,
        _ => false,
    }
}

pub open spec fn body_opq(b: Body) -> bool {
    exists|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        && stmt_opq(#[trigger] b.blocks@[bb].statements@[k])
}

/// A terminator the rules cannot follow: unknown, inline assembly, or a call or drop over
/// a construct the mirror does not know.
pub open spec fn term_bad(t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, args, destination, target: _, unwind: _ } => op_opq(func) || ops_opq(args@) || place_opq(destination),
        TerminatorKind::Drop { place, target: _, unwind: _ } => place_opq(place),
        TerminatorKind::InlineAsm { .. } => true,
        TerminatorKind::Unknown(_) => true,
        _ => false,
    }
}

pub open spec fn body_bad(b: Body) -> bool {
    exists|bb: int| 0 <= bb < b.blocks@.len() && term_bad(#[trigger] b.blocks@[bb].terminator.kind)
}

// ------------------------------------------------------------------ types

/// Local `l`'s type is `ty_free`: no value of it can write what the fn's other locals or its
/// caller see.
pub open spec fn lfree(m: MirCrate, b: Body, l: nat) -> bool { l < b.locals@.len() && ty_free(m, b.locals@[l as int].ty, tfuel(m), false) }

/// A constant operand whose type is not `ty_free` and that may hold a pointer: one into a static.
pub open spec fn glob_op(m: MirCrate, o: Operand) -> bool {
    o matches Operand::Constant(c) && !ty_free(m, c.const_.ty, tfuel(m), false) && !no_ptr_const(c.const_.kind)
}

/// A constant that holds no pointer: zero-sized, or bytes with no provenance.
pub open spec fn no_ptr_const(k: ConstantKind) -> bool {
    match k {
        ConstantKind::ZeroSized => true,
        ConstantKind::Allocated(a) => a.provenance.ptrs@.len() == 0,
        _ => false,
    }
}

pub open spec fn glob_rv(m: MirCrate, rv: Rvalue) -> bool {
    match rv {
        Rvalue::ThreadLocalRef(_) => true,
        Rvalue::Aggregate(_, os) => exists|k: int| 0 <= k < os@.len() && glob_op(m, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, a, b) => glob_op(m, a) || glob_op(m, b),
        Rvalue::CheckedBinaryOp(_, a, b) => glob_op(m, a) || glob_op(m, b),
        Rvalue::Cast(_, o, _) => glob_op(m, o),
        Rvalue::Repeat(o, _) => glob_op(m, o),
        Rvalue::UnaryOp(_, o) => glob_op(m, o),
        Rvalue::Use(o, _) => glob_op(m, o),
        _ => false,
    }
}

// ------------------------------------------------------------------ the rules

/// Statement `s` of analysed fn `i` (body `b`) is closed in `t`.
pub open spec fn stmt_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => {
            &&& forall|k: int| 0 <= k < rv_reads(rv).len() + idx_locals(p.projection@).len()
                && in_t(t, i as int, #[trigger] (rv_reads(rv) + idx_locals(p.projection@))[k] as int) && !pub_node(m, tp, i, p.local as nat)
                ==> in_t(t, i as int, p.local as int)
            &&& !lfree(m, b, p.local as nat) && in_t(t, i as int, p.local as int)
                ==> forall|k: int| 0 <= k < rv_reads(rv).len() && !pub_node(m, tp, i, #[trigger] rv_reads(rv)[k])
                    ==> in_t(t, i as int, rv_reads(rv)[k] as int)
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } =>
            forall|k: int| 0 <= k < idx_locals(place.projection@).len() && in_t(t, i as int, #[trigger] idx_locals(place.projection@)[k] as int)
                && !pub_node(m, tp, i, place.local as nat) ==> in_t(t, i as int, place.local as int),
        _ => true,
    }
}

/// Some local of `ls` is tainted in fn `i`.
pub open spec fn any_t(t: Seq<Seq<bool>>, i: nat, ls: Seq<nat>) -> bool {
    exists|k: int| 0 <= k < ls.len() && in_t(t, i as int, #[trigger] ls[k] as int)
}

/// A call's target, when the reach can follow it: an `insts` index that is no `Virtual` or
/// unknown instance, whose body (if any) takes exactly `n` arguments.
pub open spec fn call_target(m: MirCrate, func: Operand, n: nat) -> Option<nat> {
    match callee_of(m, func) {
        Some((j, _)) => if m.insts@[j as int].kind is Virtual || m.insts@[j as int].kind is Unknown { None }
            else { match inst_body(m, j) { Some(cb) => if cb.arg_count == n { Some(j) } else { None }, None => Some(j) } },
        None => None,
    }
}

/// Argument `k` carries taint into the call (its target's parameter `k + 1` is not `public`).
pub open spec fn carries(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, func: Operand, args: Seq<Operand>, k: int) -> bool {
    any_t(t, i, op_locals(args[k]))
        && !(call_target(m, func, args.len()) matches Some(j) && inst_body(m, j) is Some && pub_node(m, tp, j, (k + 1) as nat))
}

/// Taint enters the call: an argument carries it, or the function operand (a pointer) is tainted.
pub open spec fn call_in(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, func: Operand, args: Seq<Operand>) -> bool {
    (exists|k: int| 0 <= k < args.len() && #[trigger] carries(m, tp, t, i, func, args, k)) || any_t(t, i, op_locals(func))
}

/// The callee may originate taint.
pub open spec fn call_orig(m: MirCrate, o: Seq<bool>, func: Operand) -> bool {
    callee_of(m, func) matches Some((j, _)) && j < o.len() && o[j as int]
}

/// The call's argument locals that may be written through: the ones not `ty_free`.
pub open spec fn call_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    let tin = call_in(m, tp, t, i, func, args);
    let org = call_orig(m, o, func);
    let d = dest.local as nat;
    &&& (tin || org) && !pub_node(m, tp, i, d) ==> in_t(t, i as int, d as int)
    &&& (tin || org || (in_t(t, i as int, d as int) && !lfree(m, b, d))) ==>
        forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len()
            && !lfree(m, b, #[trigger] op_locals(args[k])[q]) && !pub_node(m, tp, i, op_locals(args[k])[q])
            ==> in_t(t, i as int, op_locals(args[k])[q] as int)
    &&& forall|k: int| 0 <= k < args.len() && #[trigger] carries(m, tp, t, i, func, args, k) && call_target(m, func, args.len()) is Some
        ==> ({
            let j = call_target(m, func, args.len())->Some_0;
            &&& j < h.len() && h[j as int]
            &&& inst_body(m, j) is Some ==> in_t(t, j as int, k + 1)
        })
}

/// A `Drop`'s glue: `None` when the place's type, its `drops` row or the glue instance cannot be
/// found; `Some(None)` for an empty glue; `Some(Some(g))` for glue instance `g`.
/// `proj_ty`, and a raw pointer's `Deref` too (drop glue drops through raw pointers).
pub open spec fn tproj_ty(m: MirCrate, t: Ty, e: ProjectionElem) -> Option<Ty> {
    match e {
        ProjectionElem::Deref => match rigid(m, t) {
            Some(RigidTy::Ref(_, p, _)) => Some(p),
            Some(RigidTy::RawPtr(p, _)) => Some(p),
            _ => None,
        },
        _ => proj_ty(m, t, e),
    }
}

pub open spec fn ttys_along(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> Option<Ty>
    decreases n,
{
    if n == 0 { Some(t) } else if n > ps.len() { None } else {
        match ttys_along(m, t, ps, (n - 1) as nat) { Some(u) => tproj_ty(m, u, ps[n - 1]), None => None }
    }
}

/// The place's type, through `tproj_ty`.
pub open spec fn tplace_ty(m: MirCrate, b: Body, p: Place) -> Option<Ty> {
    if p.local < b.locals@.len() { ttys_along(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len()) } else { None }
}

pub open spec fn drop_target(m: MirCrate, b: Body, p: Place) -> Option<Option<nat>> {
    match tplace_ty(m, b, p) {
        Some(ty) => match drop_row(m, ty) {
            Some(d) => if d.empty { Some(None) } else { match inst_idx(m, d.glue) { Some(g) => Some(Some(g)), None => None } },
            None => None,
        },
        None => None,
    }
}

pub open spec fn drop_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, h: Seq<bool>, i: nat, b: Body, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(g)) => any_t(t, i, place_locals(p)) ==> {
            &&& g < h.len() && h[g as int]
            &&& inst_body(m, g) is Some && !pub_node(m, tp, g, 1) ==> in_t(t, g as int, 1)
        },
        _ => true,
    }
}

pub open spec fn term_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, target: _, unwind: _ } => call_closed(m, tp, t, o, h, i, b, func, args@, destination),
        TerminatorKind::Drop { place, target: _, unwind: _ } => drop_closed(m, tp, t, h, i, b, place),
        _ => true,
    }
}

/// Analysed fn `i` (body `b`) is closed.
pub open spec fn fn_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> stmt_closed(m, tp, t, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> term_closed(m, tp, t, o, h, i, b, #[trigger] b.blocks@[bb].terminator.kind)
    &&& body_opq(b) && (exists|l: int| in_t(t, i as int, l)) ==>
        forall|l: int| 0 <= l < b.locals@.len() && !pub_node(m, tp, i, l as nat) ==> in_t(t, i as int, l)
}

/// Fn `i` calls (or drops through) fn `j`.
pub open spec fn calls_to(m: MirCrate, i: nat, j: nat) -> bool {
    inst_body(m, i) matches Some(b) && exists|bb: int| 0 <= bb < b.blocks@.len() && match #[trigger] b.blocks@[bb].terminator.kind {
        TerminatorKind::Call { func, .. } => callee_of(m, func) matches Some((j2, _)) && j2 == j,
        TerminatorKind::Drop { place, .. } => drop_target(m, b, place) == Some(Some(j)),
        _ => false,
    }
}

/// `orig` (`o`) is closed: it holds of every fn holding a source and of each caller of a fn it holds of.
pub open spec fn orig_closed(m: MirCrate, tp: TPol, o: Seq<bool>) -> bool {
    &&& o.len() == m.insts@.len()
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] src_fn(m, tp, i) ==> o[i as int]
    &&& forall|i: nat, j: nat| i < m.insts@.len() && j < m.insts@.len() && o[j as int] && #[trigger] calls_to(m, i, j) ==> o[i as int]
}

/// **The reach is closed**: `t` (tainted nodes), `o` (`orig`) and `h` (`hit` fns) hold the
/// sources and are closed under the rules.
pub open spec fn t_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>) -> bool {
    &&& t.len() == m.insts@.len() && h.len() == m.insts@.len()
    &&& orig_closed(m, tp, o)
    &&& forall|i: nat, l: nat| #[trigger] src_node(m, tp, i, l) ==> in_t(t, i as int, l as int)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> fn_closed(m, tp, t, o, h, i, inst_body(m, i)->Some_0)
}

// ------------------------------------------------------------------ the verdict

/// Fn `i` is reached: a tainted node, or `hit` by a call or a drop.
pub open spec fn reached(t: Seq<Seq<bool>>, h: Seq<bool>, i: nat) -> bool {
    (i < h.len() && h[i as int]) || exists|l: int| in_t(t, i as int, l)
}

/// Which parameters of root `insts[j]` may hold a secret: those its labels declare secret, and
/// those that take no label (`ghost_params`).
pub open spec fn ok_params(m: MirCrate, pol: Policy, j: nat) -> Seq<bool> {
    let b = inst_body(m, j)->Some_0;
    let g = ghost_params(m, b);
    match declared(m, pol, j) {
        Some(Some(d)) => Seq::new(b.arg_count as nat, |k: int| (k < d.len() && d[k]) || g[k]),
        _ => g,
    }
}

/// Root table entry `(path, okp)`: `path` is root `insts[j]` of dump `ms[y]`, and each parameter `okp` allows is one
/// `ok_params` allows.
pub open spec fn root_entry(ms: Seq<MirCrate>, pol: Policy, r: (Seq<u8>, Seq<bool>)) -> bool {
    exists|y: int, j: nat| 0 <= y < ms.len() && #[trigger] root_of(ms[y], r.0, j) && fn_path(ms[y], j) == r.0
        && inst_body(ms[y], j) is Some && r.1.len() == ok_params(ms[y], pol, j).len()
        && forall|k: int| 0 <= k < r.1.len() && #[trigger] r.1[k] ==> ok_params(ms[y], pol, j)[k]
}

/// A reached fn is allowed: a root, in a plain (not generic) instance, whose tainted nodes are parameters its table
/// entry allows; or an exclusion.
pub open spec fn allowed(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, i: nat) -> bool {
    let p = fn_path(m, i);
    if root_path(pol, p) {
        inst_body(m, i) is Some && m.insts@[i as int].name@ == p && exists|r: int| 0 <= r < rt.len() && (#[trigger] rt[r]).0 == p
            && forall|l: int| #[trigger] in_t(t, i as int, l) ==> 1 <= l <= rt[r].1.len() && rt[r].1[l - 1]
    } else {
        has(tp.excludes@, p)
    }
}

/// Analysed fn `i`'s sites the reach could not follow, and its pointers from statics, are untainted.
pub open spec fn sites_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, i: nat, b: Body) -> bool {
    &&& (exists|l: int| in_t(t, i as int, l)) ==> !body_bad(b)
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> match #[trigger] b.blocks@[bb].terminator.kind {
        TerminatorKind::Call { func, args, destination, .. } => {
            &&& call_in(m, tp, t, i, func, args@) ==> call_target(m, func, args@.len()) is Some
            &&& (call_in(m, tp, t, i, func, args@) || call_orig(m, o, func)
                || (in_t(t, i as int, destination.local as int) && !lfree(m, b, destination.local as nat)))
                ==> forall|k: int| 0 <= k < args@.len() ==> !glob_op(m, #[trigger] args@[k])
        },
        TerminatorKind::Drop { place, .. } => any_t(t, i, place_locals(place)) ==> drop_target(m, b, place) is Some,
        _ => true,
    }
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> match (#[trigger] b.blocks@[bb].statements@[k]).kind {
            StatementKind::Assign(p, rv) => glob_rv(m, rv) && !lfree(m, b, p.local as nat) ==> !in_t(t, i as int, p.local as int),
            _ => true,
        }
}

/// **The verdict over one dump.**
pub open spec fn verdict(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>) -> bool {
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] reached(t, h, i) ==> allowed(m, pol, tp, rt, t, i)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> sites_ok(m, tp, t, o, i, inst_body(m, i)->Some_0)
}

/// Every `source` entry names a node of some dump.
pub open spec fn src_found(ms: Seq<MirCrate>, e: (Seq<u8>, Seq<u8>)) -> bool {
    exists|y: int, i: nat, l: nat| 0 <= y < ms.len() && #[trigger] entry_node(ms[y], e, i, l)
}

pub open spec fn sources_found(ms: Seq<MirCrate>, tp: TPol) -> bool {
    forall|k: int| 0 <= k < tp.sources@.len() ==> #[trigger] src_found(ms, pv(tp.sources@)[k])
}

/// The dumps' bytes are `ms`, each the one crate its JSON decodes to.
pub open spec fn dumps_are(dumps: Seq<Seq<u8>>, ms: Seq<MirCrate>) -> bool {
    ms.len() == dumps.len() && forall|y: int| 0 <= y < ms.len() ==> exists|j: Json| print(j) == #[trigger] dumps[y]
        && (forall|j2: Json| #[trigger] print(j2) == dumps[y] ==> jeq(j2, j)) && decode_crate(j, ms[y])
}

/// **What the check claims.** The dumps decode to `ms`, the manifests to `pol`, the taint file to
/// `tp`; in each dump some closed reach holds every source; and when `ok`, every reached fn of
/// every dump is allowed, every site the reach could not follow is untainted, and every source
/// was found. A fn the least reach holds is in every closed one, so with `ok` it is allowed.
pub open spec fn taint_sound(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool) -> bool {
    exists|w: TWit| #[trigger] taint_wit(dumps, tfile, manifests, ok, w)
}

/// The witnesses of `taint_sound`: the decoded inputs, the root table and one closed reach per dump.
pub ghost struct TWit {
    pub ms: Seq<MirCrate>,
    pub pol: Policy,
    pub tp: TPol,
    pub rt: Seq<(Seq<u8>, Seq<bool>)>,
    pub ts: Seq<Seq<Seq<bool>>>,
    pub os: Seq<Seq<bool>>,
    pub hs: Seq<Seq<bool>>,
}

pub open spec fn taint_wit(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool, w: TWit) -> bool {
    let (ms, pol, tp, rt, ts, os, hs) = (w.ms, w.pol, w.tp, w.rt, w.ts, w.os, w.hs);
    &&& dumps_are(dumps, ms) && policy_of(manifests, pol) && tpol_of(tfile, tp)
    &&& forall|r: int| 0 <= r < rt.len() ==> root_entry(ms, pol, #[trigger] rt[r])
    &&& ts.len() == ms.len() && os.len() == ms.len() && hs.len() == ms.len()
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] t_closed(ms[y], pol, tp, ts[y], os[y], hs[y])
    &&& ok ==> sources_found(ms, tp) && forall|y: int| 0 <= y < ms.len() ==> #[trigger] verdict(ms[y], pol, tp, rt, ts[y], os[y], hs[y])
}

} // verus!
