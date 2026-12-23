//! E9's spec is congruent on views, MIR layer (Task 16, FD-6; review I5): lookups, types, callees and the body
//! predicates of `e9` agree on crates with equal `crate_v` and bodies with equal `body_v`.
#[allow(unused_imports)]
use crate::e9::*;
#[cfg(verus_keep_ghost)]
use crate::e9_cong::{lemma_find_cong, lemma_inst_v, lemma_map2};
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::e9_view::*;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, find, inst_idx, place_ty, proj_ty, rigid, tys_along, ty_kind};
use vstd::prelude::*;

verus! {

pub open spec fn orv(o: Option<RigidTy>) -> Option<RigidV> { match o { Some(r) => Some(rigid_v(r)), None => None } }

// ------------------------------------------------------------------ lookups

pub proof fn lemma_inst_idx(m1: MirCrate, m2: MirCrate, id: InstanceDef)
    requires crate_v(m1) == crate_v(m2),
    ensures inst_idx(m1, id) == inst_idx(m2, id), inst_idx(m1, id) matches Some(k) ==> k < m1.insts@.len(),
{
    lemma_find_cong(m1.insts@, m2.insts@, |x: Inst| x.id == id, |i: Inst| inst_v(i));
    lemma_find_spec(m1.insts@, |x: Inst| x.id == id);
}

pub proof fn lemma_inst_idx_all(m1: MirCrate, m2: MirCrate)
    requires crate_v(m1) == crate_v(m2),
    ensures forall|id: InstanceDef| #![trigger inst_idx(m1, id)] #![trigger inst_idx(m2, id)]
        inst_idx(m1, id) == inst_idx(m2, id) && (inst_idx(m1, id) matches Some(k) ==> k < m1.insts@.len()),
{
    assert forall|id: InstanceDef| #![trigger inst_idx(m1, id)] #![trigger inst_idx(m2, id)]
        inst_idx(m1, id) == inst_idx(m2, id) && (inst_idx(m1, id) matches Some(k) ==> k < m1.insts@.len()) by { lemma_inst_idx(m1, m2, id); }
}

/// Instance `k`'s views agree.
pub proof fn lemma_at(m1: MirCrate, m2: MirCrate, k: nat)
    requires crate_v(m1) == crate_v(m2), k < m1.insts@.len(),
    ensures k < m2.insts@.len(), inst_v(m1.insts@[k as int]) == inst_v(m2.insts@[k as int]),
{
    lemma_inst_v(m1, m2);
}

pub proof fn lemma_rigid(m1: MirCrate, m2: MirCrate, t: Ty)
    requires crate_v(m1) == crate_v(m2),
    ensures orv(rigid(m1, t)) == orv(rigid(m2, t)),
{
    lemma_find_cong(m1.tys@, m2.tys@, |r: TyRow| r.id == t, |r: TyRow| (r.id, tykind_v(r.kind)));
    lemma_map2(m1.tys@, m2.tys@, |r: TyRow| (r.id, tykind_v(r.kind)));
    lemma_find_spec(m1.tys@, |r: TyRow| r.id == t);
    let (a, b) = (m1.tys@.map_values(|r: TyRow| (r.id, tykind_v(r.kind))), m2.tys@.map_values(|r: TyRow| (r.id, tykind_v(r.kind))));
    assert(a == b);
    assert(m1.tys@.len() == a.len() && m2.tys@.len() == b.len());
    if t < m1.tys@.len() { assert(a[t as int] == b[t as int]); }
}

pub proof fn lemma_calls_to(m1: MirCrate, m2: MirCrate, f1: Operand, f2: Operand)
    requires crate_v(m1) == crate_v(m2), op_v(f1) == op_v(f2),
    ensures calls_to(m1, f1) == calls_to(m2, f2), calls_to(m1, f1) matches Some(a) ==> a < m1.insts@.len(),
{
    if let (Operand::Constant(c1), Operand::Constant(c2)) = (f1, f2) {
        let t = c1.const_.ty;
        lemma_find_cong(m1.calls@, m2.calls@, |r: Call| r.fn_ty == t, |c: Call| (c.fn_ty, c.resolved));
        lemma_map2(m1.calls@, m2.calls@, |c: Call| (c.fn_ty, c.resolved));
        lemma_find_spec(m1.calls@, |r: Call| r.fn_ty == t);
        lemma_inst_idx_all(m1, m2);
    }
}

pub proof fn lemma_ty_target(m1: MirCrate, m2: MirCrate, t: Ty)
    requires crate_v(m1) == crate_v(m2),
    ensures ty_target(m1, t) == ty_target(m2, t), ty_target(m1, t) matches Some(a) ==> a < m1.insts@.len(),
{
    lemma_find_cong(m1.calls@, m2.calls@, |r: Call| r.fn_ty == t, |c: Call| (c.fn_ty, c.resolved));
    lemma_map2(m1.calls@, m2.calls@, |c: Call| (c.fn_ty, c.resolved));
    lemma_find_spec(m1.calls@, |r: Call| r.fn_ty == t);
    lemma_inst_idx_all(m1, m2);
}

proof fn lemma_tys_along(m1: MirCrate, m2: MirCrate, t: Ty, ps1: Seq<ProjectionElem>, ps2: Seq<ProjectionElem>, n: nat)
    requires crate_v(m1) == crate_v(m2), ps1.map_values(|e: ProjectionElem| proj_v(e)) == ps2.map_values(|e: ProjectionElem| proj_v(e)),
    ensures tys_along(m1, t, ps1, n) == tys_along(m2, t, ps2, n),
    decreases n,
{
    lemma_map2(ps1, ps2, |e: ProjectionElem| proj_v(e));
    if n > 0 && n <= ps1.len() {
        lemma_tys_along(m1, m2, t, ps1, ps2, (n - 1) as nat);
        if let Some(u) = tys_along(m1, t, ps1, (n - 1) as nat) {
            lemma_rigid(m1, m2, u);
            assert(proj_v(ps1[n - 1]) == proj_v(ps2[n - 1]));
            assert(proj_ty(m1, u, ps1[n - 1]) == proj_ty(m2, u, ps2[n - 1]));
        }
    }
}

pub proof fn lemma_body(b1: Body, b2: Body)
    requires body_v(b1) == body_v(b2),
    ensures b1.blocks@.len() == b2.blocks@.len(), b1.locals@.len() == b2.locals@.len(),
        forall|bi: int| #![trigger b1.blocks@[bi]] #![trigger b2.blocks@[bi]] 0 <= bi < b1.blocks@.len()
            ==> block_v(b1.blocks@[bi]) == block_v(b2.blocks@[bi]),
        forall|l: int| #![trigger b1.locals@[l]] #![trigger b2.locals@[l]] 0 <= l < b1.locals@.len() ==> b1.locals@[l].ty == b2.locals@[l].ty,
{
    lemma_map2(b1.blocks@, b2.blocks@, |k: BasicBlock| block_v(k));
    lemma_map2(b1.locals@, b2.locals@, |l: LocalDecl| l.ty);
}

pub proof fn lemma_block(k1: BasicBlock, k2: BasicBlock)
    requires block_v(k1) == block_v(k2),
    ensures k1.statements@.len() == k2.statements@.len(), term_v(k1.terminator.kind) == term_v(k2.terminator.kind),
        forall|si: int| #![trigger k1.statements@[si]] #![trigger k2.statements@[si]] 0 <= si < k1.statements@.len()
            ==> stmt_v(k1.statements@[si]) == stmt_v(k2.statements@[si]),
{
    lemma_map2(k1.statements@, k2.statements@, |s: Statement| stmt_v(s));
}

pub proof fn lemma_place(p1: Place, p2: Place)
    requires place_v(p1) == place_v(p2),
    ensures p1.local == p2.local, p1.projection@.len() == p2.projection@.len(),
{
    lemma_map2(p1.projection@, p2.projection@, |e: ProjectionElem| proj_v(e));
}

pub proof fn lemma_place_ty(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, p1: Place, p2: Place)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2), place_v(p1) == place_v(p2),
    ensures place_ty(m1, b1, p1) == place_ty(m2, b2, p2),
{
    lemma_body(b1, b2);
    lemma_place(p1, p2);
    if p1.local < b1.locals@.len() {
        assert(b1.locals@[p1.local as int].ty == b2.locals@[p1.local as int].ty);
        lemma_tys_along(m1, m2, b1.locals@[p1.local as int].ty, p1.projection@, p2.projection@, p1.projection@.len());
    }
}

pub proof fn lemma_call_target(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, f1: Operand, f2: Operand)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2), op_v(f1) == op_v(f2),
    ensures call_target(m1, b1, f1) == call_target(m2, b2, f2), call_target(m1, b1, f1) matches Some(a) ==> a < m1.insts@.len(),
        func_ok(m1, b1, f1) == func_ok(m2, b2, f2), fndef_const(m1, f1) == fndef_const(m2, f2),
{
    match (f1, f2) {
        (Operand::Constant(c1), Operand::Constant(c2)) => {
            lemma_ty_target(m1, m2, c1.const_.ty);
            lemma_rigid(m1, m2, c1.const_.ty);
        },
        (Operand::Copy(p1), Operand::Copy(p2)) => {
            lemma_place_ty(m1, m2, b1, b2, p1, p2);
            if let Some(t) = place_ty(m1, b1, p1) { lemma_rigid(m1, m2, t); lemma_ty_target(m1, m2, t); }
        },
        (Operand::Move(p1), Operand::Move(p2)) => {
            lemma_place_ty(m1, m2, b1, b2, p1, p2);
            if let Some(t) = place_ty(m1, b1, p1) { lemma_rigid(m1, m2, t); lemma_ty_target(m1, m2, t); }
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ one instance's body

pub proof fn lemma_builtin_term(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, t1: TerminatorKind, t2: TerminatorKind)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2), term_v(t1) == term_v(t2),
    ensures builtin_term(m1, b1, t1) == builtin_term(m2, b2, t2),
{
    if let (TerminatorKind::Call { func: f1, .. }, TerminatorKind::Call { func: f2, .. }) = (t1, t2) {
        lemma_call_target(m1, m2, b1, b2, f1, f2);
        if let Some(a) = call_target(m1, b1, f1) { lemma_at(m1, m2, a); }
    }
}

/// The predicates of one instance's body and signature agree.
pub proof fn lemma_inst_preds(m1: MirCrate, m2: MirCrate, k: nat)
    requires crate_v(m1) == crate_v(m2), k < m1.insts@.len(),
    ensures panic_body(m1, k) == panic_body(m2, k), panic_if_body(m1, k) == panic_if_body(m2, k),
        builtin_body(m1, k) == builtin_body(m2, k), unit_sig(m1, k) == unit_sig(m2, k), calls_no_ptr(m1, k) == calls_no_ptr(m2, k),
        m1.insts@[k as int].kind is Item == m2.insts@[k as int].kind is Item,
{
    lemma_at(m1, m2, k);
    let (i1, i2) = (m1.insts@[k as int], m2.insts@[k as int]);
    if let (Some(b1), Some(b2)) = (i1.body, i2.body) {
        assert(body_v(b1) == body_v(b2));
        lemma_body(b1, b2);
        assert forall|q: int| #![trigger b1.blocks@[q]] #![trigger b2.blocks@[q]] 0 <= q < b1.blocks@.len() implies
            term_v(b1.blocks@[q].terminator.kind) == term_v(b2.blocks@[q].terminator.kind)
            && builtin_term(m1, b1, b1.blocks@[q].terminator.kind) == builtin_term(m2, b2, b2.blocks@[q].terminator.kind) by {
            lemma_block(b1.blocks@[q], b2.blocks@[q]);
            lemma_builtin_term(m1, m2, b1, b2, b1.blocks@[q].terminator.kind, b2.blocks@[q].terminator.kind);
        }
        if b1.blocks@.len() >= 1 {
            if let (TerminatorKind::Call { func: f1, .. }, TerminatorKind::Call { func: f2, .. }) = (b1.blocks@[0].terminator.kind, b2.blocks@[0].terminator.kind) {
                lemma_calls_to(m1, m2, f1, f2);
                if let Some(a) = calls_to(m1, f1) { lemma_at(m1, m2, a); }
            }
        }
    }
    if let (Some(s1), Some(s2)) = (i1.fn_sig, i2.fn_sig) {
        if s1.inputs_and_output@.len() == 1 { lemma_rigid(m1, m2, s1.inputs_and_output@[0]); }
    }
}

// ------------------------------------------------------------------ reifications

pub open spec fn oop_v(o: Option<Operand>) -> Option<OpV> { match o { Some(x) => Some(op_v(x)), None => None } }

pub proof fn lemma_reify_to(m1: MirCrate, m2: MirCrate, e1: E9Rec, e2: E9Rec, t: Ty)
    requires crate_v(m1) == crate_v(m2), e9_v(e1) == e9_v(e2),
    ensures reify_to(m1, e1, t) == reify_to(m2, e2, t), reify_to(m1, e1, t) matches Some(a) ==> a < m1.insts@.len(),
{
    assert(e1.reifies@ == e2.reifies@);
    lemma_find_spec(e1.reifies@, |r: ReifyRow| r.fn_ty == t);
    lemma_inst_idx_all(m1, m2);
}

pub proof fn lemma_reify_at(m1: MirCrate, m2: MirCrate, e1: E9Rec, e2: E9Rec, s1: Statement, s2: Statement)
    requires crate_v(m1) == crate_v(m2), e9_v(e1) == e9_v(e2), stmt_v(s1) == stmt_v(s2),
    ensures reify_at(m1, e1, s1) == reify_at(m2, e2, s2), reify_cast(s1) is Some == reify_cast(s2) is Some,
        reify_at(m1, e1, s1) matches Some(a) ==> a < m1.insts@.len(),
{
    assert(oop_v(reify_cast(s1)) == oop_v(reify_cast(s2)));
    if let Some(Operand::Constant(c)) = reify_cast(s1) { lemma_reify_to(m1, m2, e1, e2, c.const_.ty); }
}

// ------------------------------------------------------------------ the allowed mention's body shape

pub proof fn lemma_t_op(m1: MirCrate, m2: MirCrate, o1: Operand, o2: Operand, t: Ty)
    requires crate_v(m1) == crate_v(m2), op_v(o1) == op_v(o2),
    ensures t_op(m1, o1, t) == t_op(m2, o2, t),
{
    if let (Operand::Constant(c1), Operand::Constant(c2)) = (o1, o2) { lemma_rigid(m1, m2, c1.const_.ty); }
}

pub open spec fn ops_t(m: MirCrate, os: Seq<Operand>, t: Ty) -> bool { exists|q: int| 0 <= q < os.len() && t_op(m, #[trigger] os[q], t) }

proof fn lemma_ops_t(m1: MirCrate, m2: MirCrate, os1: Seq<Operand>, os2: Seq<Operand>, t: Ty)
    requires crate_v(m1) == crate_v(m2), ops_v(os1) == ops_v(os2),
    ensures os1.len() == os2.len(), forall|q: int| #![trigger os1[q]] #![trigger os2[q]] 0 <= q < os1.len() ==> t_op(m1, os1[q], t) == t_op(m2, os2[q], t),
{
    lemma_map2(os1, os2, |o: Operand| op_v(o));
    assert forall|q: int| #![trigger os1[q]] #![trigger os2[q]] 0 <= q < os1.len() implies t_op(m1, os1[q], t) == t_op(m2, os2[q], t) by {
        lemma_t_op(m1, m2, os1[q], os2[q], t);
    }
}

proof fn lemma_rv_ops(r1: Rvalue, r2: Rvalue)
    requires rv_v(r1) == rv_v(r2),
    ensures ops_v(rv_ops(r1)) == ops_v(rv_ops(r2)),
{
    let (a, b) = (rv_ops(r1), rv_ops(r2));
    if !(r1 is Aggregate) {
        assert(ops_v(a) =~= ops_v(b)) by {
            if a.len() > 0 { assert(ops_v(a)[0] == op_v(a[0])); }
            if a.len() > 1 { assert(ops_v(a)[1] == op_v(a[1])); }
        }
    }
}

proof fn lemma_term_ops(t1: TerminatorKind, t2: TerminatorKind)
    requires term_v(t1) == term_v(t2),
    ensures ops_v(term_ops(t1)) == ops_v(term_ops(t2)),
{
    let (a, b) = (term_ops(t1), term_ops(t2));
    if let (TerminatorKind::Call { func: f1, args: a1, .. }, TerminatorKind::Call { func: f2, args: a2, .. }) = (t1, t2) {
        lemma_map2(a1@, a2@, |o: Operand| op_v(o));
        assert(ops_v(a) =~= ops_v(b)) by {
            assert forall|q: int| 0 <= q < a.len() implies ops_v(a)[q] == ops_v(b)[q] by {
                if q > 0 { assert(a[q] == a1@[q - 1] && b[q] == a2@[q - 1]); }
            }
        }
    } else {
        assert(ops_v(a) =~= ops_v(b)) by { if a.len() > 0 { assert(ops_v(a)[0] == op_v(a[0])); } }
    }
}

pub proof fn lemma_anf_call(m1: MirCrate, m2: MirCrate, t1: TerminatorKind, t2: TerminatorKind, l: Local)
    requires crate_v(m1) == crate_v(m2), term_v(t1) == term_v(t2),
    ensures anf_call(m1, t1, l) == anf_call(m2, t2, l),
{
    if let (TerminatorKind::Call { func: f1, args: a1, .. }, TerminatorKind::Call { func: f2, args: a2, .. }) = (t1, t2) {
        lemma_calls_to(m1, m2, f1, f2);
        if let Some(a) = calls_to(m1, f1) { lemma_at(m1, m2, a); lemma_inst_preds(m1, m2, a); }
        lemma_map2(a1@, a2@, |o: Operand| op_v(o));
        if a1@.len() == 1 {
            assert(op_v(a1@[0]) == op_v(a2@[0]));
            if let (Operand::Move(p1), Operand::Move(p2)) = (a1@[0], a2@[0]) { lemma_place(p1, p2); }
        }
    }
}

pub proof fn lemma_anf_site(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, bi: int, si: int, t: Ty)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2), 0 <= bi < b1.blocks@.len(), 0 <= si < b1.blocks@[bi].statements@.len(),
    ensures anf_site(m1, b1, bi, si, t) == anf_site(m2, b2, bi, si, t),
{
    lemma_body(b1, b2);
    let (k1, k2) = (b1.blocks@[bi], b2.blocks@[bi]);
    lemma_block(k1, k2);
    assert(stmt_v(k1.statements@[si]) == stmt_v(k2.statements@[si]));
    if let (StatementKind::Assign(p1, _), StatementKind::Assign(p2, _)) = (k1.statements@[si].kind, k2.statements@[si].kind) {
        lemma_place(p1, p2);
        lemma_anf_call(m1, m2, k1.terminator.kind, k2.terminator.kind, p1.local);
    }
}

pub proof fn lemma_stmt_t_ok(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, bi: int, si: int, t: Ty, cd: DefId)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2), 0 <= bi < b1.blocks@.len(), 0 <= si < b1.blocks@[bi].statements@.len(),
    ensures stmt_t_ok(m1, b1, bi, si, t, cd) == stmt_t_ok(m2, b2, bi, si, t, cd),
{
    lemma_body(b1, b2);
    let (k1, k2) = (b1.blocks@[bi], b2.blocks@[bi]);
    lemma_block(k1, k2);
    assert(stmt_v(k1.statements@[si]) == stmt_v(k2.statements@[si]));
    lemma_anf_site(m1, m2, b1, b2, bi, si, t);
    if let (StatementKind::Assign(_, r1), StatementKind::Assign(_, r2)) = (k1.statements@[si].kind, k2.statements@[si].kind) {
        lemma_rv_ops(r1, r2);
        lemma_ops_t(m1, m2, rv_ops(r1), rv_ops(r2), t);
    }
}

pub proof fn lemma_term_t_ok(m1: MirCrate, m2: MirCrate, t1: TerminatorKind, t2: TerminatorKind, t: Ty)
    requires crate_v(m1) == crate_v(m2), term_v(t1) == term_v(t2),
    ensures term_t_ok(m1, t1, t) == term_t_ok(m2, t2, t),
{
    lemma_term_ops(t1, t2);
    lemma_ops_t(m1, m2, term_ops(t1), term_ops(t2), t);
}

pub proof fn lemma_only_anf(m1: MirCrate, m2: MirCrate, b1: Body, b2: Body, t: Ty, cd: DefId)
    requires crate_v(m1) == crate_v(m2), body_v(b1) == body_v(b2),
    ensures only_anf(m1, b1, t, cd) == only_anf(m2, b2, t, cd),
{
    lemma_body(b1, b2);
    assert forall|bi: int| #![trigger b1.blocks@[bi]] #![trigger b2.blocks@[bi]] 0 <= bi < b1.blocks@.len() implies
        term_t_ok(m1, b1.blocks@[bi].terminator.kind, t) == term_t_ok(m2, b2.blocks@[bi].terminator.kind, t)
        && b1.blocks@[bi].statements@.len() == b2.blocks@[bi].statements@.len() by {
        lemma_block(b1.blocks@[bi], b2.blocks@[bi]);
        lemma_term_t_ok(m1, m2, b1.blocks@[bi].terminator.kind, b2.blocks@[bi].terminator.kind, t);
    }
    assert forall|bi: int, si: int| #![trigger stmt_t_ok(m1, b1, bi, si, t, cd)] #![trigger stmt_t_ok(m2, b2, bi, si, t, cd)]
        0 <= bi < b1.blocks@.len() && 0 <= si < b1.blocks@[bi].statements@.len() implies
        stmt_t_ok(m1, b1, bi, si, t, cd) == stmt_t_ok(m2, b2, bi, si, t, cd) by {
        lemma_stmt_t_ok(m1, m2, b1, b2, bi, si, t, cd);
    }
    if only_anf(m1, b1, t, cd) {
        assert forall|bi: int, si: int| 0 <= bi < b2.blocks@.len() && 0 <= si < b2.blocks@[bi].statements@.len()
            implies #[trigger] stmt_t_ok(m2, b2, bi, si, t, cd) by { assert(b1.blocks@[bi].statements@.len() == b2.blocks@[bi].statements@.len()); }
    }
    if only_anf(m2, b2, t, cd) {
        assert forall|bi: int, si: int| 0 <= bi < b1.blocks@.len() && 0 <= si < b1.blocks@[bi].statements@.len()
            implies #[trigger] stmt_t_ok(m1, b1, bi, si, t, cd) by { assert(b1.blocks@[bi].statements@.len() == b2.blocks@[bi].statements@.len()); }
    }
}

/// `resolved` agrees.
pub proof fn lemma_resolved(m1: MirCrate, m2: MirCrate, e1: E9Rec, e2: E9Rec, j: nat)
    requires crate_v(m1) == crate_v(m2), e9_v(e1) == e9_v(e2), j < m1.insts@.len(),
    ensures resolved(m1, e1, j) == resolved(m2, e2, j),
{
    lemma_at(m1, m2, j);
    if let (Some(b1), Some(b2)) = (m1.insts@[j as int].body, m2.insts@[j as int].body) {
        assert(body_v(b1) == body_v(b2));
        lemma_body(b1, b2);
        assert forall|bi: int| #![trigger b1.blocks@[bi]] #![trigger b2.blocks@[bi]] 0 <= bi < b1.blocks@.len() implies
            term_v(b1.blocks@[bi].terminator.kind) == term_v(b2.blocks@[bi].terminator.kind)
            && b1.blocks@[bi].statements@.len() == b2.blocks@[bi].statements@.len()
            && (b1.blocks@[bi].terminator.kind is Call ==>
                func_ok(m1, b1, b1.blocks@[bi].terminator.kind->Call_func) == func_ok(m2, b2, b2.blocks@[bi].terminator.kind->Call_func)) by {
            lemma_block(b1.blocks@[bi], b2.blocks@[bi]);
            if let (TerminatorKind::Call { func: f1, .. }, TerminatorKind::Call { func: f2, .. }) = (b1.blocks@[bi].terminator.kind, b2.blocks@[bi].terminator.kind) {
                lemma_call_target(m1, m2, b1, b2, f1, f2);
            }
        }
        assert forall|bi: int, si: int| #![trigger b1.blocks@[bi].statements@[si]] #![trigger b2.blocks@[bi].statements@[si]]
            0 <= bi < b1.blocks@.len() && 0 <= si < b1.blocks@[bi].statements@.len() implies
            reify_cast(b1.blocks@[bi].statements@[si]) is Some == reify_cast(b2.blocks@[bi].statements@[si]) is Some
            && (reify_at(m1, e1, b1.blocks@[bi].statements@[si]) is Some) == (reify_at(m2, e2, b2.blocks@[bi].statements@[si]) is Some) by {
            lemma_block(b1.blocks@[bi], b2.blocks@[bi]);
            lemma_reify_at(m1, m2, e1, e2, b1.blocks@[bi].statements@[si], b2.blocks@[bi].statements@[si]);
        }
    }
}

} // verus!
