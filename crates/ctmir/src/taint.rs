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
//! verdict <fn path>           # why   the root's return value (a bool, alone or beside ghost values) is public; or,
//!                                     for an accept tuple (`taint_acc::acc_ty`: bools beside values that hold no
//!                                     bool), its bool fields (`taint_acc::vacc`)
//! length  <struct path> <f>   # why   field <f> (decimal) of the struct is a buffer's length or capacity (spec D7)
//! fresh   <fn path>           # why   a fn with no body whose pointer result, and what it writes through its arguments,
//!                                     point only into its arguments' memory or a fresh allocation (`taint_org`; the
//!                                     heap model's fns need none: `sem_heap::lemma_heap_fresh` proves it of them)
//! ```
//!
//! **The reach** (`closed`), over one dump, per (fn instance, MIR local) node, flow- and
//! field-insensitive. A node is tainted (`in_t`) when:
//! - it is a declared source;
//! - in an analysed fn (one with a body whose path is not a manifest root), an `Assign`'s
//!   place local, when a local its rvalue carries (`rv_carries`: what it reads, except that a
//!   `Len` or `PtrMetadata`, and a copy of a field a `length` entry names whose type is a length's
//!   (`len_ty`: `usize` or a wrapper of it), and a borrow of a place in such a field (`len_borrow`),
//!   carry only their place's index locals: a buffer's length and capacity are public, spec D7, and
//!   every write into one is checked untainted, `len_write_ok`; an enum's variant is not, since a
//!   computed variant can hold a secret bit) or its place indexes by is tainted; and,
//!   when the place local's type is not `ty_free` (it can carry a `&mut`, a raw pointer, a `Box`
//!   or an `UnsafeCell`, so a write through it may land in what it points to), each base local
//!   the rvalue reads (`rv_bases`: not the index locals, which are `usize`s read by value) that
//!   it borrows, whose type is not `ty_free`, or, when the rvalue reads a part of a local (a free
//!   `Vec`'s buffer pointer), any (`alias_ok`), when the place local is tainted (the alias rule);
//! - in an analysed fn, a `copy_nonoverlapping` as `*dst = *src`: `dst`'s base local, when
//!   `src`'s locals, `dst`'s index locals or the count is tainted; `src`'s base local by the alias
//!   rule (`cno_closed`); an `assume` carries nothing;
//! - every local of an analysed fn holding an opaque statement (an intrinsic other than `assume`
//!   and `copy_nonoverlapping`, or a construct the MIR mirror does not know), once any of its
//!   locals is;
//! - at a call in an analysed fn: the destination local (`ret_in`), when an argument carries taint
//!   into the callee or the callee may originate taint (`orig`), unless the callee is a `verdict`
//!   root, or is followed (`follows`: analysed and not excluded) and its return local is
//!   untainted; each argument local whose type is
//!   not `ty_free`, likewise, or when the destination is tainted and not `ty_free`; and the
//!   callee's parameter `k + 1`, when argument `k` is tainted (the callee is then `hit`);
//! - at a `Drop` of a tainted place in an analysed fn: its drop glue's parameter (`hit`); and the place's base local, when
//!   the value may hold a borrow (not `dfree`) and the place is tainted or the glue may originate taint (`orig`): a `Drop`
//!   impl writes through the borrows the value holds, and the alias rule takes it on from there
//!   (docs/rca/2026-12-22-taint-drop-back.md).
//!
//! A `public` node is never entered. `orig` holds of every fn holding a source and of every fn
//! calling (or dropping through) one that does. Implicit flows (a branch on a secret) are not
//! followed: the branch is in a fn the reach holds, whose listing must cover what it reveals.
//!
//! **The verdict** (`verdict`): every reached fn (a tainted node or `hit`) is a manifest root
//! whose tainted parameters its `ct::secret` labels (or `label` line) declare secret, resolved
//! in some dump of the run (`roots_ok`), or an `exclude` entry, or a fn with no body that the heap model has a row for
//! (`hmod`, `sem_heap::heap_fn`), every call of which in every analysed fn keeps to the model's terms
//! (`taint_heap::hsites_ok`: no argument its work depends on has an own byte that may be secret, and `write_bytes` writes
//! no tainted byte into a type holding a `length` struct), or a fn with a body whose flows
//! the check followed and found clean (`taint_kind::kflow_ok`: no opaque statement, no tainted
//! local indexes a place, and no secret, by kind, decides a branch or an assert, is a division's
//! operand, a shift amount or a pointer offset, or a `copy_nonoverlapping`'s count, or is cast to
//! a pointer, a float or by transmute; the kind tables `k_closed` (a tainted value's own bytes,
//! its addresses and its reachable enum tags, apart) say which of a tainted local's bytes are
//! secret, so a branch on a public tag beside a secret payload, or on a pointer to a secret, is
//! clean; `lemma_flow_kflow`: `flow_ok`, the same asked of every tainted local, implies it; an
//! `assume` only reads its operand, which no tainted local indexes; so no secret decides its
//! control flow or its addresses, and it has no implicit flow, which is why its callers may take
//! its return local's taint as the call's, `ret_in`); no reached analysed fn holds a
//! terminator the mirror does not know; no tainted call or drop has an unresolved target; no
//! tainted pointer comes from a constant or a thread-local (a static the reach cannot follow);
//! no analysed fn writes a tainted value into a `length` field (`len_write_ok`: a write into the
//! field or a part of it, the field's operand of an aggregate of the struct, a cast that makes a
//! value holding the struct, and a pointer to the field, which must stay untainted; a typed copy of a
//! whole struct copies a field the same invariant covers); no tainted local of an analysed fn
//! that is not free may hold a pointer the reach cannot follow (`taint_org::g_closed`: into a
//! static, a thread-local or exposed memory, or handed out by a fn with no body that no `fresh`
//! entry names, followed through every fn with a body; a secret written through it lands where
//! no rule follows it);
//! and every `source` entry names a node in some dump (`sources_found`).
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::digits;
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[cfg(verus_keep_ghost)]
use crate::schema_fun::dump_crate;
#[cfg(verus_keep_ghost)]
use crate::json::print;
#[cfg(verus_keep_ghost)]
use crate::pipeline::{declared, ghost_params};
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::taint_kind::{k_closed, kflow_ok};
#[allow(unused_imports)]
use crate::taint_kind::KTabs;
#[cfg(verus_keep_ghost)]
use crate::rel::{fn_path, ghost_adt, root_of, views};
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::text::join;
use vstd::prelude::*;

verus! {

/// The taint file: `source` and `public` entries as (path, local name), `length` entries as (struct path, field index
/// in decimal), `exclude`, `verdict` and `fresh` paths.
pub struct TPol {
    pub sources: Vec<(Vec<u8>, Vec<u8>)>,
    pub publics: Vec<(Vec<u8>, Vec<u8>)>,
    pub excludes: Vec<Vec<u8>>,
    pub verdicts: Vec<Vec<u8>>,
    pub lengths: Vec<(Vec<u8>, Vec<u8>)>,
    pub freshes: Vec<Vec<u8>>,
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
    (e.len() >= 2 && (e[0] == b"exclude"@ || e[0] == b"verdict"@ || e[0] == b"fresh"@))
        || (e.len() >= 3 && (e[0] == b"source"@ || e[0] == b"public"@ || e[0] == b"length"@))
}

/// **The taint file's grammar**: `tp` is what file `t` says.
pub open spec fn tpol_of(t: Seq<u8>, tp: TPol) -> bool {
    let es = all_ents(seq![t]);
    &&& forall|k: int| 0 <= k < es.len() ==> tkind_ok(#[trigger] es[k])
    &&& pv(tp.sources@) == named_of(es, b"source"@)
    &&& pv(tp.publics@) == named_of(es, b"public"@)
    &&& views(tp.excludes@) == paths_of(es, b"exclude"@)
    &&& views(tp.verdicts@) == paths_of(es, b"verdict"@)
    &&& pv(tp.lengths@) == named_of(es, b"length"@)
    &&& views(tp.freshes@) == paths_of(es, b"fresh"@)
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

/// The locals whose values an rvalue's result carries: `rv_reads`, except that a `Len` or
/// `PtrMetadata` carries only the index locals of its place (spec D7: a buffer's length is public;
/// a `Discriminant` carries its place, since a variant an excluded fn computes can hold a secret bit).
pub open spec fn rv_flows(rv: Rvalue) -> Seq<nat> {
    match rv {
        Rvalue::Len(p) => idx_locals(p.projection@),
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => op_idx(o),
        _ => rv_reads(rv),
    }
}

/// An operand's index locals.
pub open spec fn op_idx(o: Operand) -> Seq<nat> {
    match o { Operand::Copy(p) => idx_locals(p.projection@), Operand::Move(p) => idx_locals(p.projection@), _ => seq![] }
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
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => op_opq(o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => op_opq(c.src) || op_opq(c.dst) || op_opq(c.count),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Unknown(_)) => true,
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

// ------------------------------------------------------------------ lengths (spec D7) and aliases

/// A length's type: `usize`, a pattern type over one, or a one-field struct over one (`UsizeNoHighBit`), within `fuel`
/// levels. No such type holds a pointer.
pub open spec fn len_ty(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    match rigid(m, t) {
        Some(RigidTy::Uint(UintTy::Usize)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && len_ty(m, base, (fuel - 1) as nat),
        Some(RigidTy::Adt(_, _)) => fuel > 0 && match adt_row(m, t) {
            Some(a) => a.kind is Struct && a.variants@.len() == 1 && a.variants@[0].fields@.len() == 1
                && len_ty(m, a.variants@[0].fields@[0], (fuel - 1) as nat),
            None => false,
        },
        _ => false,
    }
}

/// A `length` entry names field `f` of the struct named `name`.
pub open spec fn len_entry(tp: TPol, name: Seq<u8>, f: nat) -> bool {
    exists|k: int| 0 <= k < tp.lengths@.len() && #[trigger] pv(tp.lengths@)[k] == (name, digits(f))
}

/// Place `p` of body `b` reads a buffer's length (spec D7): its last projection is field `f`, of a length's type, of a
/// struct a `length` entry names (`Vec`'s `len`, `RawVecInner`'s `cap`).
pub open spec fn len_place(m: MirCrate, tp: TPol, b: Body, p: Place) -> bool {
    let n = p.projection@.len();
    n > 0 && p.local < b.locals@.len() && match p.projection@[n - 1] {
        ProjectionElem::Field(f, fty) => len_ty(m, fty, 3) && match ttys_along(m, b.locals@[p.local as int].ty, p.projection@, (n - 1) as nat) {
            Some(u) => match adt_row(m, u) { Some(a) => a.kind is Struct && len_entry(tp, a.name@, f as nat), None => false },
            None => false,
        },
        _ => false,
    }
}

/// The rvalue copies or moves out a buffer's length.
pub open spec fn len_read(m: MirCrate, tp: TPol, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(Operand::Copy(p), _) => len_place(m, tp, b, p),
        Rvalue::Use(Operand::Move(p), _) => len_place(m, tp, b, p),
        _ => false,
    }
}

/// The statement copies or moves out a buffer's length, or borrows one.
pub open spec fn stmt_lr(m: MirCrate, tp: TPol, b: Body, s: Statement) -> bool {
    match s.kind { StatementKind::Assign(_, rv) => len_read(m, tp, b, rv) || len_borrow(m, tp, b, rv), _ => false }
}

/// A `length` entry names a field of the struct named `name`.
pub open spec fn len_struct(tp: TPol, name: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < tp.lengths@.len() && #[trigger] pv(tp.lengths@)[k].0 == name
}

/// Projection `k` of place `p` is field `f` of a struct a `length` entry names at `f`, or a field of a type the path
/// does not resolve (which may be one).
pub open spec fn len_at(m: MirCrate, tp: TPol, b: Body, p: Place, k: int) -> bool {
    match p.projection@[k] {
        ProjectionElem::Field(f, _) => match ttys_along(m, b.locals@[p.local as int].ty, p.projection@, k as nat) {
            Some(u) => match adt_row(m, u) { Some(a) => a.kind is Struct && len_entry(tp, a.name@, f as nat), None => false },
            None => true,
        },
        _ => false,
    }
}

/// Place `p` lies in a buffer's length (spec D7): some projection along it is a `length` entry's field (`.len`, or
/// `.cap` and `.cap.0`).
pub open spec fn len_dest(m: MirCrate, tp: TPol, b: Body, p: Place) -> bool {
    p.local < b.locals@.len() && exists|k: int| 0 <= k < p.projection@.len() && #[trigger] len_at(m, tp, b, p, k)
}

/// The rvalue borrows a place that lies in a buffer's length.
pub open spec fn len_borrow(m: MirCrate, tp: TPol, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, q) => len_dest(m, tp, b, q),
        Rvalue::Ref(_, _, q) => len_dest(m, tp, b, q),
        Rvalue::Reborrow(_, _, q) => len_dest(m, tp, b, q),
        _ => false,
    }
}

/// What an rvalue's result carries in body `b`: `rv_flows`, except that a buffer's length (`len_read`) and a pointer to
/// one (`len_borrow`) carry only their place's index locals (spec D7, as `Len`; what is written through such a pointer
/// is checked untainted, `len_write_ok`).
pub open spec fn rv_carries(m: MirCrate, tp: TPol, b: Body, rv: Rvalue) -> Seq<nat> {
    match rv {
        Rvalue::Use(o, _) => if len_read(m, tp, b, rv) { op_idx(o) } else { rv_flows(rv) },
        Rvalue::AddressOf(_, q) => if len_borrow(m, tp, b, rv) { idx_locals(q.projection@) } else { rv_flows(rv) },
        Rvalue::Ref(_, _, q) => if len_borrow(m, tp, b, rv) { idx_locals(q.projection@) } else { rv_flows(rv) },
        Rvalue::Reborrow(_, _, q) => if len_borrow(m, tp, b, rv) { idx_locals(q.projection@) } else { rv_flows(rv) },
        _ => rv_flows(rv),
    }
}

/// The type holds no `length` entry's struct by value (in a field, an element or a variant's field), within `fuel`
/// levels: a scalar, a pointer or a fn, or a pattern type, an array, a slice, a tuple, a struct or an enum built of such.
pub open spec fn len_free(m: MirCrate, tp: TPol, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
                | RigidTy::RawPtr(_, _) | RigidTy::Ref(_, _, _) | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Never => true,
                RigidTy::Pat(e, _) => len_free(m, tp, e, f),
                RigidTy::Array(e, _) => len_free(m, tp, e, f),
                RigidTy::Slice(e) => len_free(m, tp, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> len_free(m, tp, #[trigger] ts@[k], f),
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => (a.kind is Struct || a.kind is Enum) && !(a.kind is Struct && len_struct(tp, a.name@))
                        && forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
                            ==> len_free(m, tp, #[trigger] a.variants@[v].fields@[k], f),
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

/// The fuel of `len_free` in the check.
pub open spec fn lfuel() -> nat { 8 }

/// Every pointer the type's own storage holds points to memory that holds no `length` entry's struct (`len_free`), within
/// `fuel` levels.
pub open spec fn pl_free(m: MirCrate, tp: TPol, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
                | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Never => true,
                RigidTy::RawPtr(e, _) => len_free(m, tp, e, lfuel()),
                RigidTy::Ref(_, e, _) => len_free(m, tp, e, lfuel()),
                RigidTy::Pat(e, _) => pl_free(m, tp, e, f),
                RigidTy::Array(e, _) => pl_free(m, tp, e, f),
                RigidTy::Slice(e) => pl_free(m, tp, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> pl_free(m, tp, #[trigger] ts@[k], f),
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => (a.kind is Struct || a.kind is Enum) && forall|v: int, k: int| 0 <= v < a.variants@.len()
                        && 0 <= k < a.variants@[v].fields@.len() ==> pl_free(m, tp, #[trigger] a.variants@[v].fields@[k], f),
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

/// The type is one pointer, what it points to: a raw pointer or a reference, or a pattern type over one or a struct whose
/// first field is one and whose others hold no pointer to a `length` struct's memory (`NonNull`, `Unique`).
pub open spec fn ptee(m: MirCrate, tp: TPol, t: Ty, fuel: nat) -> Option<Ty>
    decreases fuel,
{
    if fuel == 0 { None } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(RigidTy::RawPtr(e, _)) => Some(e),
            Some(RigidTy::Ref(_, e, _)) => Some(e),
            Some(RigidTy::Pat(e, _)) => ptee(m, tp, e, f),
            Some(RigidTy::Adt(_, _)) => match adt_row(m, t) {
                Some(a) => if a.kind is Struct && a.variants@.len() == 1 && a.variants@[0].fields@.len() >= 1
                    && forall|k: int| 1 <= k < a.variants@[0].fields@.len() ==> pl_free(m, tp, #[trigger] a.variants@[0].fields@[k], lfuel())
                    { ptee(m, tp, a.variants@[0].fields@[0], f) } else { None },
                None => None,
            },
            _ => None,
        }
    }
}

/// The type's elements: under arrays, slices and `MaybeUninit` (its value's own bytes), the type itself otherwise.
pub open spec fn peel(m: MirCrate, t: Ty, fuel: nat) -> Ty
    decreases fuel,
{
    if fuel == 0 { t } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(RigidTy::Array(e, _)) => peel(m, e, f),
            Some(RigidTy::Slice(e)) => peel(m, e, f),
            Some(RigidTy::Adt(_, ga)) => match adt_row(m, t) {
                Some(a) => if a.name@ == b"std::mem::MaybeUninit"@ && ga.0@.len() >= 1 && ga.0@[0] is Type { peel(m, ga.0@[0]->Type_0, f) } else { t },
                None => t,
            },
            _ => t,
        }
    }
}

/// Place `q` lies in a `Vec<e>`'s own storage (its fields only, no dereference after it): a pointer read there is the
/// `Vec`'s buffer pointer, which std types `NonNull<u8>` whatever `e` is.
pub open spec fn in_vec(m: MirCrate, b: Body, q: Place, e: Ty) -> bool {
    q.local < b.locals@.len() && exists|k: nat| k <= q.projection@.len() && #[trigger] vec_step(m, b, q, e, k)
}

pub open spec fn vec_step(m: MirCrate, b: Body, q: Place, e: Ty, k: nat) -> bool {
    &&& ttys_along(m, b.locals@[q.local as int].ty, q.projection@, k) matches Some(u) && vec_elem(m, u) == Some(e)
    &&& forall|j: int| k <= j < q.projection@.len() ==> #[trigger] q.projection@[j] is Field
}

/// Statement `s` gives local `l` nothing but a read of a `Vec<e>`'s own storage, and does not borrow it.
pub open spec fn vec_only(m: MirCrate, b: Body, s: Statement, l: nat, e: Ty) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => {
            &&& p.local == l ==> match rv {
                Rvalue::Use(Operand::Copy(q), _) => in_vec(m, b, q, e),
                Rvalue::Use(Operand::Move(q), _) => in_vec(m, b, q, e),
                _ => false,
            }
            &&& match rv {
                Rvalue::AddressOf(_, q) => q.local != l,
                Rvalue::Ref(_, _, q) => q.local != l,
                Rvalue::Reborrow(_, _, q) => q.local != l,
                _ => true,
            }
        },
        _ => true,
    }
}

/// Local `l` of body `b` (no argument) only ever holds what is read out of a `Vec<e>`'s own storage.
pub open spec fn vec_local(m: MirCrate, b: Body, l: nat, e: Ty) -> bool {
    &&& l > b.arg_count
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> vec_only(m, b, #[trigger] b.blocks@[bb].statements@[k], l, e)
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> (#[trigger] b.blocks@[bb].terminator.kind matches TerminatorKind::Call { destination, .. } ==> destination.local != l)
}

/// Operand `o` is the buffer pointer of a `Vec<e>`, read in place or through a local that holds nothing else.
pub open spec fn vec_ptr(m: MirCrate, b: Body, o: Operand, e: Ty) -> bool {
    match o {
        Operand::Copy(p) => in_vec(m, b, p, e) || (p.projection@.len() == 0 && vec_local(m, b, p.local as nat, e)),
        Operand::Move(p) => in_vec(m, b, p, e) || (p.projection@.len() == 0 && vec_local(m, b, p.local as nat, e)),
        _ => false,
    }
}

/// Viewing operand `o` as type `ty` gives no tainted pointer a new view of memory that holds a `length` struct: `ty` holds
/// no pointer to such memory, `o` is untainted, `o` already points to the same elements, or it is a `Vec<e>`'s buffer
/// pointer viewed as a pointer to `e` (std's element access: that the buffer holds `e`s is `Vec`'s own invariant, not
/// checked here, sc-ct-taint-len-pun).
pub open spec fn view_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, o: Operand, ty: Ty) -> bool {
    !pl_free(m, tp, ty, lfuel()) && any_t(t, i, op_locals(o)) ==> match ptee(m, tp, ty, lfuel()) {
        Some(e) => {
            ||| vec_ptr(m, b, o, e)
            ||| op_ty(m, b, o) matches Some(s) && ptee(m, tp, s, lfuel()) matches Some(d) && peel(m, d, lfuel()) == peel(m, e, lfuel())
        },
        None => false,
    }
}

/// **Punned pointers**: bytes written through a pointer to a type that holds no `length` struct may be secret, so a cast
/// (or a raw pointer built from a data pointer) must not turn such a pointer into one through which a `length` field is
/// read as public.
pub open spec fn pun_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, p: Place, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Cast(_, o, ty) => view_ok(m, tp, t, i, b, o, ty),
        Rvalue::Aggregate(AggregateKind::RawPtr(_, _), os) => os@.len() > 0 ==> match tplace_ty(m, b, p) {
            Some(ty) => view_ok(m, tp, t, i, b, os@[0], ty),
            None => !any_t(t, i, op_locals(os@[0])),
        },
        _ => true,
    }
}

/// Assignment `p = rv` of analysed fn `i` writes nothing tainted into a buffer's length (spec D7: the read rule takes a
/// `length` field as public, so every write into one must be): a write into the field (or a part of it) takes an
/// untainted value; an aggregate of the struct takes an untainted operand at the field; a cast (a transmute) makes no
/// value holding the struct from a tainted operand; and a pointer to the field (`len_borrow`, which carries only index
/// locals) stays untainted, so nothing tainted is written through it, here, in a callee or after a copy (the alias and
/// argument rules taint it back). A copy of a whole struct, typed, copies a field this invariant already covers. A
/// pointer viewed as one to memory holding the struct: `pun_ok`. A ct-check root writes no secret into a `Vec`'s length: in
/// ct-check's value model a `Vec` is `Val::Arr` of its elements, and its theorem (`pipeline::ct_out`) relates the results
/// and the `&mut` slots of two runs whose secret arguments have equal shapes by `ctcore::ct::shape_eq`, equal lengths.
pub open spec fn len_write_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, p: Place, rv: Rvalue) -> bool {
    &&& len_dest(m, tp, b, p) ==> !any_t(t, i, rv_carries(m, tp, b, rv))
    &&& match rv {
        Rvalue::Aggregate(_, os) => match tplace_ty(m, b, p) {
            Some(u) => match adt_row(m, u) {
                Some(a) => a.kind is Struct ==> forall|f: int| 0 <= f < os@.len() && #[trigger] len_entry(tp, a.name@, f as nat)
                    ==> !any_t(t, i, op_locals(os@[f])),
                None => true,
            },
            None => true,
        },
        Rvalue::Cast(_, o, ty) => !len_free(m, tp, ty, lfuel()) ==> !any_t(t, i, op_locals(o)),
        _ => true,
    }
    &&& len_borrow(m, tp, b, rv) ==> !in_t(t, i as int, p.local as int)
    &&& pun_ok(m, tp, t, i, b, p, rv)
}

/// An operand's base local (the local of its place).
pub open spec fn op_base(o: Operand) -> Seq<nat> {
    match o { Operand::Copy(p) => seq![p.local as nat], Operand::Move(p) => seq![p.local as nat], _ => seq![] }
}

pub open spec fn ops_base(os: Seq<Operand>) -> Seq<nat>
    decreases os.len(),
{
    if os.len() == 0 { seq![] } else { ops_base(os.drop_last()) + op_base(os.last()) }
}

/// The base locals an rvalue reads: what its result may point into, or copies pointers out of. An index local is a
/// `usize` read by value, so no pointer the result holds reaches it.
pub open spec fn rv_bases(rv: Rvalue) -> Seq<nat> {
    match rv {
        Rvalue::AddressOf(_, p) => seq![p.local as nat],
        Rvalue::CopyForDeref(p) => seq![p.local as nat],
        Rvalue::Discriminant(p) => seq![p.local as nat],
        Rvalue::Len(p) => seq![p.local as nat],
        Rvalue::Ref(_, _, p) => seq![p.local as nat],
        Rvalue::Reborrow(_, _, p) => seq![p.local as nat],
        Rvalue::Aggregate(_, os) => ops_base(os@),
        Rvalue::BinaryOp(_, a, b) => op_base(a) + op_base(b),
        Rvalue::CheckedBinaryOp(_, a, b) => op_base(a) + op_base(b),
        Rvalue::Cast(_, o, _) => op_base(o),
        Rvalue::Repeat(o, _) => op_base(o),
        Rvalue::UnaryOp(_, o) => op_base(o),
        Rvalue::Use(o, _) => op_base(o),
        _ => seq![],
    }
}

/// The rvalue borrows its place: its result points at the base local itself.
pub open spec fn rv_borrow(rv: Rvalue) -> bool { rv is AddressOf || rv is Ref || rv is Reborrow }

/// The operand reads a part of its local (a field, an element or through a pointer).
pub open spec fn op_proj(o: Operand) -> bool {
    match o { Operand::Copy(p) => p.projection@.len() > 0, Operand::Move(p) => p.projection@.len() > 0, _ => false }
}

/// The rvalue reads a part of a local: a free value (`ty_free` takes a `Vec` of free elements as a value) can still hold
/// a pointer in a part, as a `Vec`'s buffer pointer.
pub open spec fn rv_proj(rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => p.projection@.len() > 0,
        Rvalue::CopyForDeref(p) => p.projection@.len() > 0,
        Rvalue::Discriminant(p) => p.projection@.len() > 0,
        Rvalue::Len(p) => p.projection@.len() > 0,
        Rvalue::Ref(_, _, p) => p.projection@.len() > 0,
        Rvalue::Reborrow(_, _, p) => p.projection@.len() > 0,
        Rvalue::Aggregate(_, os) => exists|k: int| 0 <= k < os@.len() && op_proj(#[trigger] os@[k]),
        Rvalue::BinaryOp(_, a, b) => op_proj(a) || op_proj(b),
        Rvalue::CheckedBinaryOp(_, a, b) => op_proj(a) || op_proj(b),
        Rvalue::Cast(_, o, _) => op_proj(o),
        Rvalue::Repeat(o, _) => op_proj(o),
        Rvalue::UnaryOp(_, o) => op_proj(o),
        Rvalue::Use(o, _) => op_proj(o),
        _ => false,
    }
}

/// Base local `l` of an rvalue is one a write through its result may land in: a borrowed place's local, a local whose
/// type is not `ty_free`, or any base local when the rvalue reads a part of one (a free `Vec`'s buffer pointer); only a
/// whole free value copied as it is reaches nothing a write through a non-free result may land in (a `Vec` moves, and a
/// shared borrow is read-only outside an `UnsafeCell`, which is not free).
pub open spec fn alias_ok(m: MirCrate, b: Body, rv: Rvalue, l: nat) -> bool { rv_borrow(rv) || rv_proj(rv) || !lfree(m, b, l) }

// ------------------------------------------------------------------ the rules

/// Statement `s` of analysed fn `i` (body `b`) is closed in `t`.
pub open spec fn stmt_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => {
            &&& forall|k: int| 0 <= k < rv_carries(m, tp, b, rv).len() + idx_locals(p.projection@).len()
                && in_t(t, i as int, #[trigger] (rv_carries(m, tp, b, rv) + idx_locals(p.projection@))[k] as int) && !pub_node(m, tp, i, p.local as nat)
                ==> in_t(t, i as int, p.local as int)
            &&& !lfree(m, b, p.local as nat) && in_t(t, i as int, p.local as int)
                ==> forall|k: int| 0 <= k < rv_bases(rv).len() && alias_ok(m, b, rv, #[trigger] rv_bases(rv)[k]) && !pub_node(m, tp, i, rv_bases(rv)[k])
                    ==> in_t(t, i as int, rv_bases(rv)[k] as int)
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => cno_closed(m, tp, t, i, b, c),
        StatementKind::SetDiscriminant { place, variant_index: _ } =>
            forall|k: int| 0 <= k < idx_locals(place.projection@).len() && in_t(t, i as int, #[trigger] idx_locals(place.projection@)[k] as int)
                && !pub_node(m, tp, i, place.local as nat) ==> in_t(t, i as int, place.local as int),
        _ => true,
    }
}

/// A `copy_nonoverlapping` as `*dst = *src` over `count` elements: what `src` reaches, `dst`'s index locals and the count
/// flow into `dst`'s base local; and, when that is tainted and not `ty_free`, a write through what the copy placed there
/// may land in what `src` reaches, so `src`'s base local is tainted with it (`dst` and `src` each not `ty_free`, or read
/// through a part: a free `Vec`'s elements can hold pointers, as a `Vec` of `Vec`s does).
pub open spec fn cno_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, c: CopyNonOverlapping) -> bool {
    &&& forall|d: int, k: int| 0 <= d < op_base(c.dst).len() && 0 <= k < cno_in(c).len()
        && in_t(t, i as int, #[trigger] cno_in(c)[k] as int) && !pub_node(m, tp, i, #[trigger] op_base(c.dst)[d])
        ==> in_t(t, i as int, op_base(c.dst)[d] as int)
    &&& forall|d: int, k: int| 0 <= d < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
        && in_t(t, i as int, #[trigger] op_base(c.dst)[d] as int) && (!lfree(m, b, op_base(c.dst)[d]) || op_proj(c.dst))
        && (!lfree(m, b, #[trigger] op_base(c.src)[k]) || op_proj(c.src)) && !pub_node(m, tp, i, op_base(c.src)[k])
        ==> in_t(t, i as int, op_base(c.src)[k] as int)
}

/// The locals whose taint a `copy_nonoverlapping` carries into its destination.
pub open spec fn cno_in(c: CopyNonOverlapping) -> Seq<nat> { op_locals(c.src) + op_idx(c.dst) + op_locals(c.count) }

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

/// The reach follows fn `j`'s flows to its callers: it is analysed and no `exclude` names it (a
/// reached one must pass `kflow_ok`, so no secret decides its control flow, and its return local
/// holds whatever taint its result carries).
pub open spec fn follows(m: MirCrate, pol: Policy, tp: TPol, j: nat) -> bool {
    analysed(m, pol, j) && !(has(tp.excludes@, fn_path(m, j)))
}

/// A ghost wrapper (`vstd`'s or `vest_lib`'s `Ghost`/`Tracked`): no run-time value.
pub open spec fn ghost_ty(m: MirCrate, t: Ty) -> bool {
    rigid(m, t) matches Some(RigidTy::Adt(_, _)) && adt_row(m, t) matches Some(a) && ghost_adt(a.name@)
}

/// A verdict's type: `bool`, or a tuple of `bool`s and ghost values with at least one `bool`.
pub open spec fn verdict_ty(m: MirCrate, t: Ty) -> bool {
    match rigid(m, t) {
        Some(RigidTy::Bool) => true,
        Some(RigidTy::Tuple(ts)) => (exists|k: int| 0 <= k < ts@.len() && rigid(m, #[trigger] ts@[k]) == Some(RigidTy::Bool))
            && forall|k: int| 0 <= k < ts@.len() ==> rigid(m, #[trigger] ts@[k]) == Some(RigidTy::Bool) || ghost_ty(m, ts@[k]),
        _ => false,
    }
}

/// Fn `j` is a `verdict` root: a manifest root a `verdict` entry names, whose return local's type is
/// `verdict_ty` (ct-check runs its body; what it returns is accept bits, declared public).
pub open spec fn vroot(m: MirCrate, pol: Policy, tp: TPol, j: nat) -> bool {
    &&& root_path(pol, fn_path(m, j)) && has(tp.verdicts@, fn_path(m, j))
    &&& inst_body(m, j) matches Some(b) && b.locals@.len() > 0 && verdict_ty(m, b.locals@[0].ty)
}

/// Taint reaches the call's result: it enters the call or the callee may originate it, and the callee
/// is no `verdict` root, and, when it is followed, its return local is tainted (each of the two
/// over-approximates the result's taint: the first per call site, the second over all of them).
pub open spec fn ret_in(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, i: nat, func: Operand, args: Seq<Operand>) -> bool {
    &&& call_in(m, tp, t, i, func, args) || call_orig(m, o, func)
    &&& match call_target(m, func, args.len()) {
        Some(j) => !vroot(m, pol, tp, j) && (follows(m, pol, tp, j) ==> in_t(t, j as int, 0)),
        None => true,
    }
}

/// The call's argument locals that may be written through: the ones not `ty_free`.
pub open spec fn call_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    let tin = call_in(m, tp, t, i, func, args);
    let org = call_orig(m, o, func);
    let d = dest.local as nat;
    &&& ret_in(m, pol, tp, t, o, i, func, args) && !pub_node(m, tp, i, d) ==> in_t(t, i as int, d as int)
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

/// The value dropped at `p` has a `ty_free` type: its glue writes nothing but the value itself, which the drop leaves
/// uninitialized.
pub open spec fn dfree(m: MirCrate, b: Body, p: Place) -> bool { tplace_ty(m, b, p) matches Some(ty) && ty_free(m, ty, tfuel(m), false) }

/// Taint enters a drop of place `p` whose glue is fn `g`, or the glue may originate it.
pub open spec fn drop_in(t: Seq<Seq<bool>>, o: Seq<bool>, i: nat, g: nat, p: Place) -> bool {
    any_t(t, i, place_locals(p)) || (g < o.len() && o[g as int])
}

pub open spec fn drop_closed(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(g)) => {
            &&& any_t(t, i, place_locals(p)) ==> {
                &&& g < h.len() && h[g as int]
                &&& inst_body(m, g) is Some && !pub_node(m, tp, g, 1) ==> in_t(t, g as int, 1)
            }
            &&& drop_in(t, o, i, g, p) && !dfree(m, b, p) && !pub_node(m, tp, i, p.local as nat) ==> in_t(t, i as int, p.local as int)
        },
        _ => true,
    }
}

pub open spec fn term_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, target: _, unwind: _ } => call_closed(m, pol, tp, t, o, h, i, b, func, args@, destination),
        TerminatorKind::Drop { place, target: _, unwind: _ } => drop_closed(m, tp, t, o, h, i, b, place),
        _ => true,
    }
}

/// Analysed fn `i` (body `b`) is closed.
pub open spec fn fn_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> stmt_closed(m, tp, t, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> term_closed(m, pol, tp, t, o, h, i, b, #[trigger] b.blocks@[bb].terminator.kind)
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
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> fn_closed(m, pol, tp, t, o, h, i, inst_body(m, i)->Some_0)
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

// ------------------------------------------------------------------ followed fns: no secret decides control flow or addresses

/// No index local of `ps` is tainted in fn `i`.
pub open spec fn idx_ok(t: Seq<Seq<bool>>, i: nat, ps: Seq<ProjectionElem>) -> bool {
    forall|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]) is Index ==> !in_t(t, i as int, ps[k]->Index_0 as int)
}

pub open spec fn op_iok(t: Seq<Seq<bool>>, i: nat, o: Operand) -> bool {
    match o { Operand::Copy(p) => idx_ok(t, i, p.projection@), Operand::Move(p) => idx_ok(t, i, p.projection@), _ => true }
}

/// No place the rvalue reads is indexed by a tainted local.
pub open spec fn rv_iok(t: Seq<Seq<bool>>, i: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => idx_ok(t, i, p.projection@),
        Rvalue::CopyForDeref(p) => idx_ok(t, i, p.projection@),
        Rvalue::Discriminant(p) => idx_ok(t, i, p.projection@),
        Rvalue::Len(p) => idx_ok(t, i, p.projection@),
        Rvalue::Ref(_, _, p) => idx_ok(t, i, p.projection@),
        Rvalue::Reborrow(_, _, p) => idx_ok(t, i, p.projection@),
        Rvalue::Aggregate(_, os) => forall|k: int| 0 <= k < os@.len() ==> op_iok(t, i, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, a, b) => op_iok(t, i, a) && op_iok(t, i, b),
        Rvalue::CheckedBinaryOp(_, a, b) => op_iok(t, i, a) && op_iok(t, i, b),
        Rvalue::Cast(_, o, _) => op_iok(t, i, o),
        Rvalue::Repeat(o, _) => op_iok(t, i, o),
        Rvalue::UnaryOp(_, o) => op_iok(t, i, o),
        Rvalue::Use(o, _) => op_iok(t, i, o),
        _ => true,
    }
}

/// A binary op whose time or address depends on its operands: a division's (both), a shift's or an
/// offset's (the right one); an op the mirror does not know, both.
pub open spec fn bin_vt_ok(t: Seq<Seq<bool>>, i: nat, op: BinOp, a: Operand, b: Operand) -> bool {
    &&& (op is Div || op is Rem || op is Unknown) ==> !any_t(t, i, op_locals(a)) && !any_t(t, i, op_locals(b))
    &&& (op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked || op is Offset) ==> !any_t(t, i, op_locals(b))
}

/// A pointer: a raw pointer or a reference, a pattern type over one, or a struct whose first field is
/// one (`NonNull`, `Unique`, `Box`), within `fuel` levels.
pub open spec fn ptrish(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    match rigid(m, t) {
        Some(RigidTy::RawPtr(_, _)) => true,
        Some(RigidTy::Ref(_, _, _)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && ptrish(m, base, (fuel - 1) as nat),
        Some(RigidTy::Adt(_, _)) => fuel > 0 && match adt_row(m, t) {
            Some(a) => a.variants@.len() == 1 && a.variants@[0].fields@.len() >= 1 && ptrish(m, a.variants@[0].fields@[0], (fuel - 1) as nat),
            None => false,
        },
        _ => false,
    }
}

/// An operand's type in body `b`.
pub open spec fn op_ty(m: MirCrate, b: Body, o: Operand) -> Option<Ty> {
    match o { Operand::Copy(p) => tplace_ty(m, b, p), Operand::Move(p) => tplace_ty(m, b, p), Operand::Constant(c) => Some(c.const_.ty), _ => None }
}

/// A cast whose result's address or time may depend on its operand: one that makes a pointer from
/// an integer, a transmute that makes a pointer from what is no pointer, a float cast, or one the
/// mirror does not know.
pub open spec fn cast_vt(m: MirCrate, b: Body, k: CastKind, o: Operand, ty: Ty) -> bool {
    ||| k is PointerWithExposedProvenance || k is FloatToInt || k is FloatToFloat || k is IntToFloat || k is Unknown
    ||| k is Transmute && ptrish(m, ty, 6) && !(op_ty(m, b, o) matches Some(s) && ptrish(m, s, 6))
}

pub open spec fn rv_vt_ok(m: MirCrate, b: Body, t: Seq<Seq<bool>>, i: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::BinaryOp(op, x, y) => bin_vt_ok(t, i, op, x, y),
        Rvalue::CheckedBinaryOp(op, x, y) => bin_vt_ok(t, i, op, x, y),
        Rvalue::Cast(k, o, ty) => cast_vt(m, b, k, o, ty) ==> !any_t(t, i, op_locals(o)),
        _ => true,
    }
}

pub open spec fn stmt_flow_ok(m: MirCrate, b: Body, t: Seq<Seq<bool>>, i: nat, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => idx_ok(t, i, p.projection@) && rv_iok(t, i, rv) && rv_vt_ok(m, b, t, i, rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => idx_ok(t, i, place.projection@),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => op_iok(t, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            op_iok(t, i, c.src) && op_iok(t, i, c.dst) && op_iok(t, i, c.count) && !any_t(t, i, op_locals(c.count)),
        _ => true,
    }
}

pub open spec fn term_flow_ok(t: Seq<Seq<bool>>, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::SwitchInt { discr, targets: _ } => !any_t(t, i, op_locals(discr)),
        TerminatorKind::Assert { cond, .. } => !any_t(t, i, op_locals(cond)),
        TerminatorKind::Call { func, args, destination, .. } =>
            op_iok(t, i, func) && idx_ok(t, i, destination.projection@) && forall|k: int| 0 <= k < args@.len() ==> op_iok(t, i, #[trigger] args@[k]),
        TerminatorKind::Drop { place, .. } => idx_ok(t, i, place.projection@),
        _ => true,
    }
}

/// **Fn `i`'s flows are clean**: no opaque statement, and no tainted value decides a branch or an
/// assert, indexes a place, or feeds a `bin_vt_ok` or `cast_vt` operand.
pub open spec fn flow_ok(m: MirCrate, t: Seq<Seq<bool>>, i: nat, b: Body) -> bool {
    &&& !body_opq(b)
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> stmt_flow_ok(m, b, t, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> term_flow_ok(t, i, #[trigger] b.blocks@[bb].terminator.kind)
}

/// Fn `j` has no body and the heap model (`sem_heap::heap_fn`) has a row for it.
pub open spec fn hmod(m: MirCrate, j: nat) -> Option<crate::sem_heap::HeapFn> {
    if inst_body(m, j) is None { crate::sem_heap::heap_fn(fn_path(m, j)) } else { None }
}

/// A reached fn is allowed: a root, in a plain (not generic) instance, whose tainted nodes are parameters its table
/// entry allows; an exclusion; a fn with no body the heap model has a row for (its calls are checked by
/// `taint_heap::hsites_ok`, a conjunct of `verdict`); or a fn with a body whose flows are clean by kind (`taint_kind::kflow_ok`: `flow_ok` asked
/// of what a decision reads by its own bytes, over the kind tables `kt` and, for a decision on a bool, the accept table
/// `at` (`taint_acc`); `lemma_flow_kflow`).
pub open spec fn allowed(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat) -> bool {
    let p = fn_path(m, i);
    if root_path(pol, p) {
        inst_body(m, i) is Some && m.insts@[i as int].name@ == p && exists|r: int| 0 <= r < rt.len() && (#[trigger] rt[r]).0 == p
            && forall|l: int| #[trigger] in_t(t, i as int, l) ==> 1 <= l <= rt[r].1.len() && rt[r].1[l - 1]
    } else {
        has(tp.excludes@, p) || (inst_body(m, i) matches Some(b) && kflow_ok(m, tp, t, kt, at, i, b)) || hmod(m, i) is Some
    }
}

/// Analysed fn `i`'s sites the reach could not follow, and its pointers from statics, are untainted; and no tainted local
/// that is not free may hold a pointer of an origin the reach cannot follow (`g`, `taint_org::g_closed`): a secret
/// written through it would land where no rule follows it.
pub open spec fn sites_ok(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, g: Seq<Seq<bool>>, i: nat, b: Body) -> bool {
    &&& (exists|l: int| in_t(t, i as int, l)) ==> !body_bad(b)
    &&& forall|l: int| #[trigger] in_t(t, i as int, l) && in_t(g, i as int, l) ==> lfree(m, b, l as nat)
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> term_site_ok(m, pol, tp, t, o, i, b, #[trigger] b.blocks@[bb].terminator.kind)
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> stmt_site_ok(m, tp, t, i, b, #[trigger] b.blocks@[bb].statements@[k])
}

/// Terminator `tk` of analysed fn `i`: a call taint enters has a target; a call that may write through its arguments
/// takes no pointer into a static; a tainted drop has its glue.
pub open spec fn term_site_ok(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => {
            &&& call_in(m, tp, t, i, func, args@) ==> call_target(m, func, args@.len()) is Some
            &&& (call_in(m, tp, t, i, func, args@) || call_orig(m, o, func)
                || (in_t(t, i as int, destination.local as int) && !lfree(m, b, destination.local as nat)))
                ==> forall|k: int| 0 <= k < args@.len() ==> !glob_op(m, #[trigger] args@[k])
        },
        TerminatorKind::Drop { place, .. } => any_t(t, i, place_locals(place)) ==> drop_target(m, b, place) is Some,
        _ => true,
    }
}

/// Statement `s` of analysed fn `i`: no tainted pointer comes from a static, it makes no pointer from an exposed
/// address (`with_exposed_provenance`: such a pointer may alias any exposed allocation, which no per-local rule follows),
/// and it writes nothing tainted into a buffer's length (`len_write_ok`).
pub open spec fn stmt_site_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => (glob_rv(m, rv) && !lfree(m, b, p.local as nat) ==> !in_t(t, i as int, p.local as int))
            && !(rv matches Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _)) && len_write_ok(m, tp, t, i, b, p, rv),
        _ => true,
    }
}

/// **The verdict over one dump.**
pub open spec fn verdict(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>,
    g: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>) -> bool
{
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] reached(t, h, i) ==> allowed(m, pol, tp, rt, t, kt, at, i)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> sites_ok(m, pol, tp, t, o, g, i, inst_body(m, i)->Some_0)
        && crate::taint_heap::hsites_ok(m, tp, t, kt, i, inst_body(m, i)->Some_0)
}

/// Every `source` entry names a node of some dump.
pub open spec fn src_found(ms: Seq<MirCrate>, e: (Seq<u8>, Seq<u8>)) -> bool {
    exists|y: int, i: nat, l: nat| 0 <= y < ms.len() && #[trigger] entry_node(ms[y], e, i, l)
}

pub open spec fn sources_found(ms: Seq<MirCrate>, tp: TPol) -> bool {
    forall|k: int| 0 <= k < tp.sources@.len() ==> #[trigger] src_found(ms, pv(tp.sources@)[k])
}

/// The dumps' bytes are `ms`, each the one crate (up to views, `dump_crate`) its JSON decodes to.
pub open spec fn dumps_are(dumps: Seq<Seq<u8>>, ms: Seq<MirCrate>) -> bool {
    ms.len() == dumps.len() && forall|y: int| 0 <= y < ms.len() ==> exists|j: Json| print(j) == #[trigger] dumps[y]
        && (forall|j2: Json| #[trigger] print(j2) == dumps[y] ==> jeq(j2, j)) && decode_crate(j, ms[y])
        && dump_crate(dumps[y], ms[y])
}

/// **What the check claims.** The dumps decode to `ms`, the manifests to `pol`, the taint file to
/// `tp`; in each dump some closed reach holds every source; and when `ok`, every reached fn of
/// every dump is allowed, every site the reach could not follow is untainted, and every source
/// was found. A fn the least reach holds is in every closed one, so with `ok` it is allowed.
pub open spec fn taint_sound(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool) -> bool {
    exists|w: TWit| #[trigger] taint_wit(dumps, tfile, manifests, ok, w)
}

/// The witnesses of `taint_sound`: the decoded inputs, the root table, and one closed reach, one closed origin table and
/// closed kind tables per dump.
pub ghost struct TWit {
    pub ms: Seq<MirCrate>,
    pub pol: Policy,
    pub tp: TPol,
    pub rt: Seq<(Seq<u8>, Seq<bool>)>,
    pub ts: Seq<Seq<Seq<bool>>>,
    pub os: Seq<Seq<bool>>,
    pub hs: Seq<Seq<bool>>,
    pub gs: Seq<Seq<Seq<bool>>>,
    pub ks: Seq<KTabs>,
    pub ats: Seq<Seq<Seq<bool>>>,
}

pub open spec fn taint_wit(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool, w: TWit) -> bool {
    let (ms, pol, tp, rt, ts, os, hs, gs, ks, ats) = (w.ms, w.pol, w.tp, w.rt, w.ts, w.os, w.hs, w.gs, w.ks, w.ats);
    &&& dumps_are(dumps, ms) && policy_of(manifests, pol) && tpol_of(tfile, tp)
    &&& forall|r: int| 0 <= r < rt.len() ==> root_entry(ms, pol, #[trigger] rt[r])
    &&& ts.len() == ms.len() && os.len() == ms.len() && hs.len() == ms.len() && gs.len() == ms.len() && ks.len() == ms.len() && ats.len() == ms.len()
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] t_closed(ms[y], pol, tp, ts[y], os[y], hs[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] crate::taint_org::g_closed(ms[y], tp, gs[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] k_closed(ms[y], pol, tp, ts[y], os[y], ks[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] crate::taint_acc::a_closed(ms[y], pol, tp, ts[y], os[y], ks[y], ats[y])
    &&& ok ==> sources_found(ms, tp) && forall|y: int| 0 <= y < ms.len() ==> #[trigger] verdict(ms[y], pol, tp, rt, ts[y], os[y], hs[y], gs[y], ks[y], ats[y])
}

} // verus!
