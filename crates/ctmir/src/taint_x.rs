//! The secret-reach check's per-dump tables (verified against `taint`'s specs): the locals of MIR
//! terms, each terminator's call or drop target, each analysed fn's `ty_free` locals, and the
//! declared source and public nodes.
use crate::json::bytes_eq;
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::{fn_path, views};
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use vstd::prelude::*;

verus! {

pub open spec fn nv(v: Seq<usize>) -> Seq<nat> { v.map_values(|x: usize| x as nat) }

proof fn lemma_nv_push(v: Seq<usize>, x: usize)
    ensures nv(v.push(x)) == nv(v) + seq![x as nat],
{
    assert(nv(v.push(x)) =~= nv(v) + seq![x as nat]);
}

// ------------------------------------------------------------------ locals of MIR terms

pub fn x_idx_locals(ps: &Vec<ProjectionElem>, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + idx_locals(ps@),
{
    let ghost o = out@;
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), nv(out@) == nv(o) + idx_locals(ps@.subrange(0, k as int)),
        decreases ps.len() - k,
    {
        proof {
            assert(ps@.subrange(0, k + 1).drop_last() =~= ps@.subrange(0, k as int));
            assert(ps@.subrange(0, k + 1).last() == ps@[k as int]);
        }
        if let ProjectionElem::Index(l) = &ps[k] {
            let ghost o2 = out@;
            out.push(*l);
            proof { lemma_nv_push(o2, *l); }
        }
        k += 1;
        proof { assert(nv(out@) =~= nv(o) + idx_locals(ps@.subrange(0, k as int))); }
    }
    proof { assert(ps@.subrange(0, ps@.len() as int) =~= ps@); }
}

pub fn x_place_locals(p: &Place, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + place_locals(*p),
{
    let ghost o = out@;
    out.push(p.local);
    proof { lemma_nv_push(o, p.local); }
    x_idx_locals(&p.projection, out);
    proof { assert(nv(out@) =~= nv(o) + place_locals(*p)); }
}

pub fn x_op_locals(x: &Operand, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + op_locals(*x),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => x_place_locals(p, out),
        _ => { proof { assert(nv(out@) =~= nv(old(out)@) + op_locals(*x)); } },
    }
}

pub fn x_ops_locals(os: &Vec<Operand>, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + ops_locals(os@),
{
    let ghost o = out@;
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), nv(out@) == nv(o) + ops_locals(os@.subrange(0, k as int)),
        decreases os.len() - k,
    {
        proof {
            assert(os@.subrange(0, k + 1).drop_last() =~= os@.subrange(0, k as int));
            assert(os@.subrange(0, k + 1).last() == os@[k as int]);
        }
        let ghost o2 = out@;
        x_op_locals(&os[k], out);
        k += 1;
        proof { assert(nv(out@) =~= nv(o) + ops_locals(os@.subrange(0, k as int))); }
    }
    proof { assert(os@.subrange(0, os@.len() as int) =~= os@); }
}

pub fn x_rv_reads(rv: &Rvalue, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + rv_reads(*rv),
{
    let ghost o = out@;
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p)
        | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => x_place_locals(p, out),
        Rvalue::Aggregate(_, os) => x_ops_locals(os, out),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            x_op_locals(a, out);
            x_op_locals(b, out);
            proof { assert(nv(out@) =~= nv(o) + rv_reads(*rv)); }
        },
        Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Use(x, _) => x_op_locals(x, out),
        _ => { proof { assert(nv(out@) =~= nv(o) + rv_reads(*rv)); } },
    }
}

pub fn x_op_idx(x: &Operand, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + op_idx(*x),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => x_idx_locals(&p.projection, out),
        _ => { proof { assert(nv(out@) =~= nv(old(out)@) + op_idx(*x)); } },
    }
}

pub fn x_rv_flows(rv: &Rvalue, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + rv_flows(*rv),
{
    match rv {
        Rvalue::Len(p) => x_idx_locals(&p.projection, out),
        Rvalue::UnaryOp(UnOp::PtrMetadata, x) => x_op_idx(x, out),
        _ => x_rv_reads(rv, out),
    }
}

// ------------------------------------------------------------------ constructs the mirror does not know

fn x_proj_opq(ps: &Vec<ProjectionElem>) -> (r: bool)
    ensures r == proj_opq(ps@),
{
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), forall|q: int| 0 <= q < k ==> !(#[trigger] ps@[q] is Unknown),
        decreases ps.len() - k,
    {
        if matches!(ps[k], ProjectionElem::Unknown(_)) { return true; }
        k += 1;
    }
    false
}

fn x_op_opq(x: &Operand) -> (r: bool)
    ensures r == op_opq(*x),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => x_proj_opq(&p.projection),
        Operand::Unknown(_) => true,
        _ => false,
    }
}

fn x_ops_opq(os: &Vec<Operand>) -> (r: bool)
    ensures r == ops_opq(os@),
{
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), forall|q: int| 0 <= q < k ==> !op_opq(#[trigger] os@[q]),
        decreases os.len() - k,
    {
        if x_op_opq(&os[k]) { return true; }
        k += 1;
    }
    false
}

fn x_rv_opq(rv: &Rvalue) -> (r: bool)
    ensures r == rv_opq(*rv),
{
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p)
        | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => x_proj_opq(&p.projection),
        Rvalue::Aggregate(_, os) => x_ops_opq(os),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => x_op_opq(a) || x_op_opq(b),
        Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Use(x, _) => x_op_opq(x),
        Rvalue::ThreadLocalRef(_) => false,
        Rvalue::Unknown(_) => true,
    }
}

pub fn x_stmt_opq(s: &Statement) -> (r: bool)
    ensures r == stmt_opq(*s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => x_proj_opq(&p.projection) || x_rv_opq(rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => x_proj_opq(&place.projection),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => x_op_opq(o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => x_op_opq(&c.src) || x_op_opq(&c.dst) || x_op_opq(&c.count),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Unknown(_)) | StatementKind::Unknown(_) => true,
        _ => false,
    }
}

pub fn x_body_opq(b: &Body) -> (r: bool)
    ensures r == body_opq(*b),
{
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len() ==> !stmt_opq(#[trigger] b.blocks@[x].statements@[k]),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements, k <= ss@.len(),
                forall|x: int, q: int| 0 <= x < bb && 0 <= q < b.blocks@[x].statements@.len() ==> !stmt_opq(#[trigger] b.blocks@[x].statements@[q]),
                forall|q: int| 0 <= q < k ==> !stmt_opq(#[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            if x_stmt_opq(&ss[k]) { return true; }
            k += 1;
        }
        bb += 1;
    }
    false
}

pub fn x_term_bad(t: &TerminatorKind) -> (r: bool)
    ensures r == term_bad(*t),
{
    match t {
        TerminatorKind::Call { func, args, destination, target: _, unwind: _ } => x_op_opq(func) || x_ops_opq(args) || x_proj_opq(&destination.projection),
        TerminatorKind::Drop { place, target: _, unwind: _ } => x_proj_opq(&place.projection),
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => true,
        _ => false,
    }
}

pub fn x_body_bad(b: &Body) -> (r: bool)
    ensures r == body_bad(*b),
{
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), forall|x: int| 0 <= x < bb ==> !term_bad(#[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        if x_term_bad(&b.blocks[bb].terminator.kind) { return true; }
        bb += 1;
    }
    false
}

// ------------------------------------------------------------------ targets

pub open spec fn on(o: Option<usize>) -> Option<nat> { match o { Some(x) => Some(x as nat), None => None } }

pub enum Tgt { Call { cal: Option<usize>, tgt: Option<usize> }, Drop { d: Option<Option<usize>>, df: bool }, Other }

/// `x` is terminator `tk`'s target in `m` (body `b`).
pub open spec fn tgt_ok(m: MirCrate, b: Body, tk: TerminatorKind, x: Tgt) -> bool {
    match tk {
        TerminatorKind::Call { func, args, .. } => x matches Tgt::Call { cal, tgt }
            && (match cal { Some(j) => callee_of(m, func) matches Some((j2, _)) && j2 == j as nat, None => callee_of(m, func) is None })
            && on(tgt) == call_target(m, func, args@.len()),
        TerminatorKind::Drop { place, .. } => x matches Tgt::Drop { d, df }
            && (match d { Some(g) => drop_target(m, b, place) == Some(on(g)), None => drop_target(m, b, place) is None }) && (df ==> dfree(m, b, place)),
        _ => x is Other,
    }
}

pub fn x_call_target(m: &MirCrate, func: &Operand, n: usize) -> (r: (Option<usize>, Option<usize>))
    ensures
        match r.0 { Some(j) => callee_of(*m, *func) matches Some((j2, _)) && j2 == j as nat && j < m.insts@.len(), None => callee_of(*m, *func) is None },
        on(r.1) == call_target(*m, *func, n as nat),
        r.1 matches Some(j) ==> j < m.insts@.len(),
{
    match x_callee_of(m, func) {
        Some((j, _k)) => {
            proof { lemma_callee_lt(*m, *func); }
            let kd = &m.insts[j].kind;
            if matches!(kd, InstanceKind::Virtual { .. }) || matches!(kd, InstanceKind::Unknown(_)) { return (Some(j), None); }
            match x_inst_body(m, j) {
                Some(cb) => if cb.arg_count == n { (Some(j), Some(j)) } else { (Some(j), None) },
                None => (Some(j), Some(j)),
            }
        },
        None => (None, None),
    }
}

proof fn lemma_callee_lt(m: MirCrate, func: Operand)
    ensures callee_of(m, func) matches Some((j, _)) ==> j < m.insts@.len(),
{
    if let Operand::Constant(c) = func {
        if let Some(k) = find(m.calls@, |r: Call| r.fn_ty == c.const_.ty) {
            if let Some(id) = m.calls@[k as int].resolved {
                crate::sem_subset::lemma_find(m.insts@, |x: Inst| x.id == id, 0);
            }
        }
    }
}

pub fn x_tproj_ty(m: &MirCrate, t: Ty, e: &ProjectionElem) -> (r: Option<Ty>)
    ensures r == tproj_ty(*m, t, *e),
{
    match e {
        ProjectionElem::Deref => match x_rigid(m, t) {
            Some(RigidTy::Ref(_, p, _)) => Some(*p),
            Some(RigidTy::RawPtr(p, _)) => Some(*p),
            _ => None,
        },
        _ => crate::lower::x_proj_ty(m, t, e),
    }
}

pub proof fn lemma_ttys_none(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, k: nat, n: nat)
    requires k <= n, ttys_along(m, t, ps, k) is None,
    ensures ttys_along(m, t, ps, n) is None,
    decreases n - k,
{
    if k < n { lemma_ttys_none(m, t, ps, k, (n - 1) as nat); }
}

pub fn x_tplace_ty(m: &MirCrate, b: &Body, p: &Place) -> (r: Option<Ty>)
    ensures r == tplace_ty(*m, *b, *p),
{
    if p.local >= b.locals.len() { return None; }
    let mut u = b.locals[p.local].ty;
    let mut k: usize = 0;
    while k < p.projection.len()
        invariant k <= p.projection@.len(), p.local < b.locals@.len(),
            ttys_along(*m, b.locals@[p.local as int].ty, p.projection@, k as nat) == Some(u),
        decreases p.projection.len() - k,
    {
        u = match x_tproj_ty(m, u, &p.projection[k]) {
            Some(v) => v,
            None => {
                proof { lemma_ttys_none(*m, b.locals@[p.local as int].ty, p.projection@, (k + 1) as nat, p.projection@.len()); }
                return None;
            },
        };
        k += 1;
    }
    Some(u)
}

pub fn x_drop_target(m: &MirCrate, b: &Body, p: &Place) -> (r: Option<Option<usize>>)
    ensures
        match r { Some(g) => drop_target(*m, *b, *p) == Some(on(g)), None => drop_target(*m, *b, *p) is None },
        r matches Some(Some(g)) ==> g < m.insts@.len(),
{
    match x_tplace_ty(m, b, p) {
        Some(ty) => match x_drop_row(m, ty) {
            Some(d) => if d.empty { Some(None) } else {
                match x_inst_idx(m, d.glue) { Some(g) => Some(Some(g)), None => None }
            },
            None => None,
        },
        None => None,
    }
}

// ------------------------------------------------------------------ per-fn tables

/// Fn `i`'s tables: whether it has a body, is analysed, is followed and is a `verdict` root, its
/// locals' count, which locals are `ty_free` (only implies), its terminators' targets, its public
/// (only implies) and source (exactly) locals, whether it holds an opaque statement, and (analysed)
/// which statements copy out a buffer's length (exactly).
pub struct FnTab {
    pub has_body: bool,
    pub analysed: bool,
    pub fo: bool,
    pub vr: bool,
    pub va: bool,
    pub fv: bool,
    pub nloc: usize,
    pub fr: Vec<bool>,
    pub tg: Vec<Tgt>,
    pub pb: Vec<bool>,
    pub sn: Vec<bool>,
    pub opq: bool,
    pub lr: Vec<Vec<bool>>,
    pub hm: Option<crate::sem_heap::HeapFn>,
    pub hx: bool,
}

/// `lr` is body `b`'s `stmt_lr` table, per block and statement.
pub open spec fn lr_ok(m: MirCrate, tp: TPol, b: Body, lr: Seq<Vec<bool>>) -> bool {
    &&& lr.len() == b.blocks@.len()
    &&& forall|x: int| 0 <= x < lr.len() ==> (#[trigger] lr[x])@.len() == b.blocks@[x].statements@.len()
        && forall|k: int| 0 <= k < lr[x]@.len() ==> lr[x]@[k] == stmt_lr(m, tp, b, #[trigger] b.blocks@[x].statements@[k])
}

pub open spec fn tab_ok(m: MirCrate, pol: Policy, tp: TPol, i: nat, x: FnTab) -> bool {
    &&& x.has_body == inst_body(m, i) is Some
    &&& x.analysed == analysed(m, pol, i)
    &&& x.fo == follows(m, pol, tp, i)
    &&& x.vr == vroot(m, pol, tp, i)
    &&& x.va ==> crate::taint_acc::vacc(m, pol, tp, i)
    &&& x.fv == crate::taint_org::vouched(m, tp, i)
    &&& x.hm == hmod(m, i)
    &&& x.hx == (hmod(m, i) is Some && !(has(tp.excludes@, fn_path(m, i))))
    &&& x.pb@.len() == x.nloc && x.sn@.len() == x.nloc
    &&& forall|l: int| 0 <= l < x.nloc && #[trigger] x.pb@[l] ==> pub_node(m, tp, i, l as nat)
    &&& forall|l: nat| #[trigger] src_node(m, tp, i, l) <==> (l < x.nloc && x.sn@[l as int])
    &&& match inst_body(m, i) {
        Some(b) => {
            &&& x.nloc == b.locals@.len()
            &&& x.tg@.len() == b.blocks@.len()
            &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> tgt_ok(m, b, (#[trigger] b.blocks@[bb]).terminator.kind, x.tg@[bb])
            &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> match #[trigger] x.tg@[bb] {
                Tgt::Call { cal, tgt } => (cal matches Some(j) ==> j < m.insts@.len()) && (tgt matches Some(j) ==> j < m.insts@.len()),
                Tgt::Drop { d, .. } => d matches Some(Some(g)) ==> g < m.insts@.len(),
                _ => true,
            }
            &&& x.opq == body_opq(b)
            &&& x.fr@.len() == x.nloc && forall|l: int| 0 <= l < x.nloc && #[trigger] x.fr@[l] ==> lfree(m, b, l as nat)
            &&& x.analysed ==> lr_ok(m, tp, b, x.lr@)
        },
        None => x.nloc == 0,
    }
}

/// `fn_path(m, i)`.
pub fn x_fn_path(m: &MirCrate, i: usize) -> (r: &Vec<u8>)
    requires i < m.insts@.len(),
    ensures r@ == fn_path(*m, i as nat),
{
    if matches!(m.insts[i].kind, InstanceKind::Shim) { &m.insts[i].name } else { &m.insts[i].key }
}

/// Marks in `v` every local the debug info names `name`; `false` when one is out of range.
fn mark_named(b: &Body, name: &Vec<u8>, v: &mut Vec<bool>) -> (ok: bool)
    requires old(v)@.len() == b.locals@.len(),
    ensures final(v)@.len() == old(v)@.len(),
        ok ==> forall|l: nat| #[trigger] names_local(*b, name@, l) ==> l < final(v)@.len(),
        ok ==> forall|l: int| 0 <= l < final(v)@.len() ==> (#[trigger] final(v)@[l] <==> (old(v)@[l] || names_local(*b, name@, l as nat))),
{
    let ghost v0 = v@;
    let mut k: usize = 0;
    while k < b.var_debug_info.len()
        invariant k <= b.var_debug_info@.len(), v@.len() == v0.len(), v0 == old(v)@, v0.len() == b.locals@.len(),
            forall|q: int| 0 <= q < k && (#[trigger] b.var_debug_info@[q]).name@ == name@ && b.var_debug_info@[q].value is Place
                && b.var_debug_info@[q].value->Place_0.projection@.len() == 0
                ==> (b.var_debug_info@[q].value->Place_0.local as int) < v@.len() && v@[b.var_debug_info@[q].value->Place_0.local as int],
            forall|l: int| 0 <= l < v@.len() ==> (#[trigger] v@[l] ==> v0[l] || names_local(*b, name@, l as nat)),
            forall|l: int| 0 <= l < v@.len() && v0[l] ==> #[trigger] v@[l],
        decreases b.var_debug_info.len() - k,
    {
        let d = &b.var_debug_info[k];
        if bytes_eq(d.name.as_slice(), name.as_slice()) {
            if let VarDebugInfoContents::Place(p) = &d.value {
                if p.projection.len() == 0 {
                    if p.local >= v.len() { return false; }
                    proof { assert(names_local(*b, name@, p.local as nat)); }
                    v.set(p.local, true);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|l: nat| #[trigger] names_local(*b, name@, l) implies l < v@.len() && v@[l as int] by {
            let q = choose|q: int| 0 <= q < b.var_debug_info@.len() && (#[trigger] b.var_debug_info@[q]).name@ == name@
                && b.var_debug_info@[q].value is Place && b.var_debug_info@[q].value->Place_0.local == l
                && b.var_debug_info@[q].value->Place_0.projection@.len() == 0;
        }
        assert forall|l: int| 0 <= l < v@.len() implies (#[trigger] v@[l] <==> (v0[l] || names_local(*b, name@, l as nat))) by {
            if names_local(*b, name@, l as nat) { assert(v@[(l as nat) as int]); }
        }
    }
    true
}

/// Some entry `es[q]`, `q < k`, names node `(i, l)`.
pub open spec fn named_by(m: MirCrate, es: Seq<(Seq<u8>, Seq<u8>)>, k: int, i: nat, l: nat) -> bool {
    exists|q: int| 0 <= q < k && #[trigger] entry_node(m, es[q], i, l)
}

proof fn lemma_named_by_step(m: MirCrate, es: Seq<(Seq<u8>, Seq<u8>)>, k: int, i: nat, l: nat)
    requires 0 <= k < es.len(),
    ensures named_by(m, es, k + 1, i, l) == (named_by(m, es, k, i, l) || entry_node(m, es[k], i, l)),
{
    if named_by(m, es, k + 1, i, l) {
        let q = choose|q: int| 0 <= q < k + 1 && #[trigger] entry_node(m, es[q], i, l);
        if q < k { assert(named_by(m, es, k, i, l)); }
    }
    if named_by(m, es, k, i, l) {
        let q = choose|q: int| 0 <= q < k && #[trigger] entry_node(m, es[q], i, l);
        assert(named_by(m, es, k + 1, i, l));
    }
    if entry_node(m, es[k], i, l) { assert(named_by(m, es, k + 1, i, l)); }
}

/// The nodes of fn `i` the entries `es` name (exactly); `None` when one is out of range.
pub fn entry_nodes(m: &MirCrate, i: usize, b: &Body, es: &Vec<(Vec<u8>, Vec<u8>)>) -> (r: Option<Vec<bool>>)
    requires i < m.insts@.len(), inst_body(*m, i as nat) == Some(*b),
    ensures r matches Some(v) ==> v@.len() == b.locals@.len()
        && (forall|l: nat| #[trigger] named_by(*m, pv(es@), es@.len() as int, i as nat, l) ==> l < v@.len())
        && (forall|l: int| 0 <= l < v@.len() ==> (#[trigger] v@[l] <==> named_by(*m, pv(es@), es@.len() as int, i as nat, l as nat))),
{
    let ghost e = pv(es@);
    let path = x_fn_path(m, i);
    let mut v: Vec<bool> = Vec::new();
    let mut l: usize = 0;
    while l < b.locals.len()
        invariant l <= b.locals@.len(), v@.len() == l, forall|q: int| 0 <= q < l ==> !v@[q],
        decreases b.locals.len() - l,
    {
        v.push(false);
        l += 1;
    }
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), v@.len() == b.locals@.len(), i < m.insts@.len(), inst_body(*m, i as nat) == Some(*b),
            path@ == fn_path(*m, i as nat), e == pv(es@),
            forall|l: nat| #[trigger] named_by(*m, e, k as int, i as nat, l) ==> l < v@.len(),
            forall|l: int| 0 <= l < v@.len() ==> (#[trigger] v@[l] <==> named_by(*m, e, k as int, i as nat, l as nat)),
        decreases es.len() - k,
    {
        proof {
            assert(e[k as int] == (es@[k as int].0@, es@[k as int].1@));
            assert forall|l: nat| #[trigger] named_by(*m, e, k + 1, i as nat, l) == (named_by(*m, e, k as int, i as nat, l)
                || entry_node(*m, e[k as int], i as nat, l)) by { lemma_named_by_step(*m, e, k as int, i as nat, l); }
        }
        if bytes_eq(es[k].0.as_slice(), path.as_slice()) {
            let ghost v0 = v@;
            if !mark_named(b, &es[k].1, &mut v) { return None; }
            proof {
                assert forall|l: nat| entry_node(*m, e[k as int], i as nat, l) == names_local(*b, es@[k as int].1@, l) by {}
                assert forall|l: nat| #[trigger] named_by(*m, e, k + 1, i as nat, l) implies l < v@.len() by {
                    if !named_by(*m, e, k as int, i as nat, l) { assert(names_local(*b, es@[k as int].1@, l)); }
                }
                assert forall|l: int| 0 <= l < v@.len() implies (#[trigger] v@[l] <==> named_by(*m, e, k + 1, i as nat, l as nat)) by {
                    assert(v0[l] == named_by(*m, e, k as int, i as nat, l as nat));
                }
            }
        } else {
            proof {
                assert forall|l: nat| !entry_node(*m, e[k as int], i as nat, l) by {}
            }
        }
        k += 1;
    }
    Some(v)
}

pub fn x_ghost_ty(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == ghost_ty(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, t) {
            Some(a) => {
                let n = a.name.as_slice();
                bytes_eq(n, b"vstd::prelude::Ghost") || bytes_eq(n, b"vstd::prelude::Tracked")
                    || bytes_eq(n, b"vest_lib::prelude::Ghost") || bytes_eq(n, b"vest_lib::prelude::Tracked")
                    || bytes_eq(n, b"verus_builtin::Ghost") || bytes_eq(n, b"verus_builtin::Tracked")
            },
            None => false,
        },
        _ => false,
    }
}

pub fn x_verdict_ty(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == verdict_ty(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Bool) => true,
        Some(RigidTy::Tuple(ts)) => {
            let mut one = false;
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), rigid(*m, t) == Some(RigidTy::Tuple(*ts)),
                    one ==> exists|q: int| 0 <= q < k && rigid(*m, #[trigger] ts@[q]) == Some(RigidTy::Bool),
                    !one ==> forall|q: int| 0 <= q < k ==> rigid(*m, #[trigger] ts@[q]) != Some(RigidTy::Bool),
                    forall|q: int| 0 <= q < k ==> rigid(*m, #[trigger] ts@[q]) == Some(RigidTy::Bool) || ghost_ty(*m, ts@[q]),
                decreases ts.len() - k,
            {
                let b = matches!(x_rigid(m, ts[k]), Some(RigidTy::Bool));
                if !b && !x_ghost_ty(m, ts[k]) { return false; }
                if b { one = true; }
                k += 1;
            }
            one
        },
        _ => false,
    }
}

/// `ty_free(m, t, tfuel(m), false)`, memoized by type id (`memo[t]`: 0 not yet, 1 free, 2 not shown).
pub fn free_memo(m: &MirCrate, fuel: usize, t: Ty, memo: &mut Vec<u8>) -> (r: bool)
    requires fuel as nat == tfuel(*m), forall|u: int| 0 <= u < old(memo)@.len() && old(memo)@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
    ensures final(memo)@.len() == old(memo)@.len(), forall|u: int| 0 <= u < final(memo)@.len() && final(memo)@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
        r ==> ty_free(*m, t, tfuel(*m), false),
{
    if t < memo.len() && memo[t] != 0 { return memo[t] == 1; }
    let r = x_ty_free(m, t, fuel, false);
    if t < memo.len() { memo.set(t, if r { 1 } else { 2 }); }
    r
}

/// Fn `i`'s tables.
#[verifier::spinoff_prover]
pub fn fn_tab(m: &MirCrate, pol: &Policy, tp: &TPol, i: usize, fuel: usize, memo: &mut Vec<u8>) -> (r: Option<FnTab>)
    requires i < m.insts@.len(), fuel as nat == tfuel(*m),
        forall|u: int| 0 <= u < old(memo)@.len() && old(memo)@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
    ensures final(memo)@.len() == old(memo)@.len(), forall|u: int| 0 <= u < final(memo)@.len() && final(memo)@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
        r matches Some(x) ==> tab_ok(*m, *pol, *tp, i as nat, x),
{
    let b = match x_inst_body(m, i) {
        Some(b) => b,
        None => {
            proof { assert forall|l: nat| !#[trigger] src_node(*m, *tp, i as nat, l) by {} }
            let hm = crate::sem_heap::x_heap_fn(x_fn_path(m, i).as_slice());
            let fv = hm.is_some() || has_exec(&tp.freshes, x_fn_path(m, i).as_slice());
            let hx = hm.is_some() && !has_exec(&tp.excludes, x_fn_path(m, i).as_slice());
            return Some(FnTab { has_body: false, analysed: false, fo: false, vr: false, va: false, fv, nloc: 0, fr: Vec::new(), tg: Vec::new(), pb: Vec::new(), sn: Vec::new(), opq: false, lr: Vec::new(), hm, hx });
        },
    };
    let path = x_fn_path(m, i);
    let analysed = !has_exec(&pol.roots, path.as_slice());
    let fo = analysed && !has_exec(&tp.excludes, path.as_slice());
    let vr = !analysed && has_exec(&tp.verdicts, path.as_slice()) && b.locals.len() > 0 && x_verdict_ty(m, b.locals[0].ty);
    let va = !analysed && has_exec(&tp.verdicts, path.as_slice()) && b.locals.len() > 0 && crate::taint_ax::x_acc_ty(m, b.locals[0].ty);
    let pb = match entry_nodes(m, i, b, &tp.publics) { Some(v) => v, None => return None };
    let sn = match entry_nodes(m, i, b, &tp.sources) { Some(v) => v, None => return None };
    proof {
        assert forall|l: int| 0 <= l < b.locals@.len() && #[trigger] pb@[l] implies pub_node(*m, *tp, i as nat, l as nat) by {
            assert(named_by(*m, pv(tp.publics@), tp.publics@.len() as int, i as nat, l as nat));
            let k = choose|k: int| 0 <= k < tp.publics@.len() && #[trigger] entry_node(*m, pv(tp.publics@)[k], i as nat, l as nat);
            assert(entry_node(*m, pv(tp.publics@)[k], i as nat, l as nat));
        }
        assert forall|l: nat| #[trigger] src_node(*m, *tp, i as nat, l) <==> (l < b.locals@.len() && sn@[l as int]) by {
            if src_node(*m, *tp, i as nat, l) {
                let k = choose|k: int| 0 <= k < tp.sources@.len() && entry_node(*m, #[trigger] pv(tp.sources@)[k], i as nat, l);
                assert(entry_node(*m, pv(tp.sources@)[k], i as nat, l));
                assert(named_by(*m, pv(tp.sources@), tp.sources@.len() as int, i as nat, l));
                assert(sn@[l as int]);
            }
            if l < b.locals@.len() && sn@[l as int] {
                assert(named_by(*m, pv(tp.sources@), tp.sources@.len() as int, i as nat, l));
                let k = choose|k: int| 0 <= k < tp.sources@.len() && #[trigger] entry_node(*m, pv(tp.sources@)[k], i as nat, l);
                assert(entry_node(*m, pv(tp.sources@)[k], i as nat, l));
            }
        }
    }
    let mut tg: Vec<Tgt> = Vec::new();
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tg@.len() == bb, inst_body(*m, i as nat) == Some(*b), fuel as nat == tfuel(*m),
            memo@.len() == old(memo)@.len(), forall|u: int| 0 <= u < memo@.len() && memo@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
            forall|x: int| 0 <= x < bb ==> tgt_ok(*m, *b, (#[trigger] b.blocks@[x]).terminator.kind, tg@[x]),
            forall|x: int| 0 <= x < bb ==> match #[trigger] tg@[x] {
                Tgt::Call { cal, tgt } => (cal matches Some(j) ==> j < m.insts@.len()) && (tgt matches Some(j) ==> j < m.insts@.len()),
                Tgt::Drop { d, .. } => d matches Some(Some(g)) ==> g < m.insts@.len(),
                _ => true,
            },
        decreases b.blocks.len() - bb,
    {
        let x = match &b.blocks[bb].terminator.kind {
            TerminatorKind::Call { func, args, .. } => { let (cal, tgt) = x_call_target(m, func, args.len()); Tgt::Call { cal, tgt } },
            TerminatorKind::Drop { place, .. } => {
                let df = match x_tplace_ty(m, b, place) { Some(ty) => free_memo(m, fuel, ty, memo), None => false };
                Tgt::Drop { d: x_drop_target(m, b, place), df }
            },
            _ => Tgt::Other,
        };
        tg.push(x);
        bb += 1;
    }
    let mut fr: Vec<bool> = Vec::new();
    {
        let mut l: usize = 0;
        while l < b.locals.len()
            invariant l <= b.locals@.len(), fr@.len() == l, fuel as nat == tfuel(*m),
                forall|q: int| 0 <= q < l && #[trigger] fr@[q] ==> lfree(*m, *b, q as nat),
                forall|u: int| 0 <= u < memo@.len() && memo@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
                memo@.len() == old(memo)@.len(),
            decreases b.locals.len() - l,
        {
            let f = free_memo(m, fuel, b.locals[l].ty, memo);
            fr.push(f);
            l += 1;
        }
    }
    let opq = x_body_opq(b);
    let lr = if analysed { crate::taint_len::lr_table(m, tp, b) } else { Vec::new() };
    Some(FnTab { has_body: true, analysed, fo, vr, va, fv: false, nloc: b.locals.len(), fr, tg, pb, sn, opq, lr, hm: None, hx: false })
}

} // verus!
