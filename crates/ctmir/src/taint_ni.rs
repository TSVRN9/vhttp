//! The secret-reach check's theorem over `sem` (carryover sc-ct-taint-sem): a program with a label
//! certificate (`cert_ok`) shows one trace in any two runs that complete and whose entry frames differ only in secrets, up to a
//! release that differs. What is secret is what the certificate says: `cert_ok` names no source and no entry point.
//! `taint_ni` is the statement; `taint_ind::theorem_ni` proves it.
//!
//! **The runs** are `taint_nr::nrun`'s: `sem`'s, with one memory for all frames, so that a `&mut` in a struct is followed;
//! that file's header lists the runs it leaves out, and `taint_lk` ties the others to `sem::mir_run`, under a premise
//! nothing checks yet (`taint_lk::run_sol`).
//!
//! **The certificate** labels each fn once per labelling it is called with (`Li`): a label for every local, which holds for the
//! whole run, and for each block the callee's labelling. Untrusted code finds it. The rules (`stmt_lb`, `term_lb`) say:
//! - a value goes only where it may be copied (`taint_lb::cp`), the result of an operation on a `Sec` integer to a `Sec` place;
//! - no `Sec` integer is branched or asserted on, indexes, divides, shifts, or sizes an allocation. So the two runs take one
//!   path, and lengths, variants and addresses are equal without a rule of their own;
//! - a fn's result is `ret` for its callers: its own label, but for what the policy releases (`rl_ok`).
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint_lb::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame, Root, PE};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::Mark;
use vstd::prelude::*;

verus! {

/// One labelling of fn `insts[f]`: its locals' labels, its result's as its callers see it, the blocks it covers, and for each
/// block that ends in a call or a drop, the labelling its callee runs in.
pub struct Li { pub f: usize, pub lab: Vec<u32>, pub ret: u32, pub seen: Vec<bool>, pub callee: Vec<u32> }

/// A certificate: the label graph, the copies it uses, and the labellings.
pub struct Cert { pub t: Vec<Ln>, pub pairs: Vec<(u32, u32)>, pub insts: Vec<Li> }

impl Cert {
    pub open spec fn s(self) -> Sr { |a: u32, b: u32| self.pairs@.contains((a, b)) }
}

/// The label ids `Pub` and `Sec` have in every certificate.
pub open spec fn PUB() -> u32 { 0 }

pub open spec fn SEC() -> u32 { 1 }

// ------------------------------------------------------------------ places and operands

pub open spec fn proj_lb(t: Lt, a: u32, e: ProjectionElem) -> u32 {
    match e {
        ProjectionElem::Deref => dl(t, a),
        ProjectionElem::Field(i, _) => fl1(t, a, i as nat),
        ProjectionElem::Index(_) => el(t, a),
        ProjectionElem::ConstantIndex { .. } => el(t, a),
        ProjectionElem::Downcast(k) => child(t, a, PE::Variant(k as nat)),
        _ => 0,
    }
}

/// The label after the first `n` projections.
pub open spec fn projs_lb(t: Lt, a: u32, ps: Seq<ProjectionElem>, n: nat) -> u32
    decreases n,
{
    if n == 0 || n > ps.len() { a } else { proj_lb(t, projs_lb(t, a, ps, (n - 1) as nat), ps[n - 1]) }
}

pub open spec fn place_lb(t: Lt, lab: Seq<u32>, p: Place) -> u32 { projs_lb(t, lat(lab, p.local as nat), p.projection@, p.projection@.len()) }

/// An enum's field is read past its variant, and an index is no secret.
pub open spec fn place_lok(t: Lt, lab: Seq<u32>, p: Place) -> bool {
    p.local < lab.len() && forall|n: int| 0 <= n < p.projection@.len() ==> match #[trigger] p.projection@[n] {
        ProjectionElem::Field(_, _) => !is_enum(t, projs_lb(t, lat(lab, p.local as nat), p.projection@, n as nat)),
        ProjectionElem::Index(x) => x < lab.len() && !is_sec(t, lab[x as int]),
        _ => true,
    }
}

/// `place_lok`, and the place is a whole value's.
pub open spec fn dest_lok(t: Lt, lab: Seq<u32>, p: Place) -> bool { place_lok(t, lab, p) && (p.projection@.len() > 0 ==> !(p.projection@.last() is Downcast)) }

pub open spec fn op_lb(t: Lt, lab: Seq<u32>, x: Operand) -> u32 {
    match x { Operand::Copy(p) => place_lb(t, lab, p), Operand::Move(p) => place_lb(t, lab, p), _ => 0 }
}

pub open spec fn op_lok(t: Lt, lab: Seq<u32>, x: Operand) -> bool {
    match x { Operand::Copy(p) => place_lok(t, lab, p), Operand::Move(p) => place_lok(t, lab, p), _ => true }
}

/// The operand is no secret integer.
pub open spec fn op_pub(t: Lt, lab: Seq<u32>, x: Operand) -> bool { op_lok(t, lab, x) && !is_sec(t, op_lb(t, lab, x)) }

pub open spec fn ops_lok(t: Lt, lab: Seq<u32>, xs: Seq<Operand>) -> bool { forall|k: int| 0 <= k < xs.len() ==> op_lok(t, lab, #[trigger] xs[k]) }

pub open spec fn ops_lb(t: Lt, lab: Seq<u32>, xs: Seq<Operand>) -> Seq<u32> { Seq::new(xs.len(), |k: int| op_lb(t, lab, xs[k])) }

// ------------------------------------------------------------------ statements

/// `a` takes the result of an operation on `x` and `y`.
pub open spec fn join_ok(t: Lt, lab: Seq<u32>, x: Operand, y: Operand, a: u32) -> bool { is_sec(t, a) || (op_pub(t, lab, x) && op_pub(t, lab, y)) }

pub open spec fn bin_lb(t: Lt, lab: Seq<u32>, op: BinOp, x: Operand, y: Operand, a: u32) -> bool {
    op_lok(t, lab, x) && op_lok(t, lab, y) && join_ok(t, lab, x, y, a) && match op {
        BinOp::Div | BinOp::Rem => op_pub(t, lab, x) && op_pub(t, lab, y),
        BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked => op_pub(t, lab, y),
        _ => true,
    }
}

/// Rvalue `rv` may be stored at a place labelled `a`.
pub open spec fn rv_lb(t: Lt, s: Sr, lab: Seq<u32>, rv: Rvalue, a: u32) -> bool {
    match rv {
        Rvalue::Use(x, _) => op_lok(t, lab, x) && cp(t, s, op_lb(t, lab, x), a),
        Rvalue::BinaryOp(op, x, y) => bin_lb(t, lab, op, x, y, a),
        Rvalue::CheckedBinaryOp(_, x, y) => op_lok(t, lab, x) && op_lok(t, lab, y) && join_ok(t, lab, x, y, fl(t, a, 0, 0)) && join_ok(t, lab, x, y, fl(t, a, 0, 1)),
        Rvalue::UnaryOp(op, x) => op_lok(t, lab, x) && (op is PtrMetadata || join_ok(t, lab, x, x, a)),
        Rvalue::Cast(ck, x, _) => op_lok(t, lab, x) && match ck {
            CastKind::IntToInt => join_ok(t, lab, x, x, a),
            CastKind::Transmute => op_pub(t, lab, x),
            _ => cp(t, s, op_lb(t, lab, x), a),
        },
        Rvalue::Aggregate(ak, xs) => ops_lok(t, lab, xs@) && match ak {
            AggregateKind::Array(_) => forall|k: int| 0 <= k < xs@.len() ==> cp(t, s, op_lb(t, lab, #[trigger] xs@[k]), el(t, a)),
            AggregateKind::Tuple => forall|k: int| 0 <= k < xs@.len() ==> cp(t, s, op_lb(t, lab, #[trigger] xs@[k]), fl(t, a, 0, k as nat)),
            AggregateKind::Adt(_, var, _, _, _) => forall|k: int| 0 <= k < xs@.len() ==> cp(t, s, op_lb(t, lab, #[trigger] xs@[k]), fl(t, a, var as nat, k as nat)),
            _ => false,
        },
        Rvalue::Repeat(x, _) => op_lok(t, lab, x) && cp(t, s, op_lb(t, lab, x), el(t, a)),
        Rvalue::Ref(_, bk, p) => match bk {
            BorrowKind::Mut { .. } => dest_lok(t, lab, p) && nd(t, a) == Ln::Mut(place_lb(t, lab, p)),
            _ => place_lok(t, lab, p) && cp(t, s, place_lb(t, lab, p), dl(t, a)),
        },
        Rvalue::Len(p) => place_lok(t, lab, p),
        Rvalue::Discriminant(p) => place_lok(t, lab, p),
        Rvalue::CopyForDeref(p) => place_lok(t, lab, p) && cp(t, s, place_lb(t, lab, p), a),
        _ => false,
    }
}

pub open spec fn stmt_lb(t: Lt, s: Sr, lab: Seq<u32>, st: Statement) -> bool {
    match st.kind {
        StatementKind::Assign(p, rv) => dest_lok(t, lab, p) && rv_lb(t, s, lab, rv, place_lb(t, lab, p)),
        // the fields stay, so their labels must not depend on the variant
        StatementKind::SetDiscriminant { place, .. } => dest_lok(t, lab, place) && !is_enum(t, place_lb(t, lab, place)),
        // a whole local, as `sem::stmt_ok` asks: reading it leaves no event
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => match x { Operand::Copy(p) | Operand::Move(p) => p.projection@.len() == 0, _ => true },
        _ => true,
    }
}

// ------------------------------------------------------------------ calls

/// A std-model row on arguments labelled `xs`, its result stored at label `a`.
pub open spec fn std_lb(t: Lt, s: Sr, f: StdFn, xs: Seq<u32>, a: u32) -> bool {
    match f {
        StdFn::VecNew | StdFn::VecLen => true,
        StdFn::VecWithCapacity => xs.len() == 1 && !is_sec(t, xs[0]),
        StdFn::VecFromElem => xs.len() == 2 && !is_sec(t, xs[0]) && !is_sec(t, xs[1]),
        StdFn::VecTruncate => xs.len() == 2 && !is_sec(t, xs[1]),
        StdFn::VecPush => xs.len() == 2 && cp(t, s, xs[1], el(t, dl(t, xs[0]))),
        StdFn::VecExtendFromSlice => xs.len() == 2 && cp(t, s, el(t, dl(t, xs[1])), el(t, dl(t, xs[0]))),
        StdFn::VecAsSlice | StdFn::ArrayAsSlice => xs.len() == 1 && cp(t, s, xs[0], a),
        StdFn::VecSet => xs.len() == 3 && !is_sec(t, xs[1]) && cp(t, s, xs[2], el(t, dl(t, xs[0]))),
        StdFn::VecIndex => xs.len() == 2 && !is_sec(t, xs[1]) && cp(t, s, el(t, dl(t, xs[0])), dl(t, a)),
        StdFn::SliceSubrange => xs.len() == 3 && !is_sec(t, xs[1]) && !is_sec(t, xs[2]) && cp(t, s, el(t, dl(t, xs[0])), el(t, dl(t, a))),
        StdFn::SliceToVec => xs.len() == 1 && cp(t, s, el(t, dl(t, xs[0])), el(t, a)),
        StdFn::Wrapping(_, _) => xs.len() == 2 && (is_sec(t, a) || (!is_sec(t, xs[0]) && !is_sec(t, xs[1]))),
        // a box is its contents, field 0; its own drop does nothing to them
        StdFn::BoxNew => xs.len() == 1 && cp(t, s, xs[0], fl(t, a, 0, 0)),
        StdFn::BoxDrop => true,
    }
}

/// A leaf call: `declassify` shows its argument, a value of integers; a ghost constructor's result is one value.
pub open spec fn leaf_lb(t: Lt, s: Sr, m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, xs: Seq<u32>, a: u32) -> bool {
    if pol.declassify.contains(key) { xs.len() == 1 && (nd(t, xs[0]) is Pub || is_sec(t, xs[0])) } else if pol.ghost_unit.contains(key) { true } else {
        std_model(m, key, g) matches Some(f) ==> std_lb(t, s, f, xs, a)
    }
}

/// A result labelled `a`, once `sh` of it is shown, may be labelled `b`.
pub open spec fn rl_ok(t: Lt, s: Sr, sh: Show, a: u32, b: u32) -> bool
    decreases sh, 1nat,
{
    nd(t, a) is Pub || match sh {
        Show::No => cp(t, s, a, b),
        Show::All => cp(t, s, a, SEC()),
        Show::Parts(ss) => match (nd(t, a), nd(t, b)) {
            (Ln::Rec(fs), Ln::Rec(_)) => rl_parts(t, s, ss@, a, b, fs@.len()),
            (Ln::Enum(vs), Ln::Enum(ws)) => vs@.len() <= ws@.len() && forall|d: int| 0 <= d < vs@.len() ==>
                nd(t, #[trigger] vs@[d]) is Pub || (nd(t, vs@[d]) matches Ln::Rec(fs) && nd(t, ws@[d]) is Rec && rl_parts(t, s, ss@, vs@[d], ws@[d], fs@.len())),
            _ => false,
        },
        Show::Under(x) => match (nd(t, a), nd(t, b)) {
            (Ln::Arr(e), Ln::Arr(f)) => rl_ok(t, s, *x, e, f),
            (Ln::Shr(p), Ln::Shr(q)) => rl_ok(t, s, *x, p, q),
            _ => false,
        },
    }
}

/// `rl_ok` of the first `n` fields.
pub open spec fn rl_parts(t: Lt, s: Sr, ss: Seq<Show>, a: u32, b: u32, n: nat) -> bool
    decreases ss, 0nat,
{
    forall|k: int| 0 <= k < n ==> if k < ss.len() { rl_ok(t, s, ss[k], #[trigger] fl1(t, a, k as nat), fl1(t, b, k as nat)) } else { cp(t, s, fl1(t, a, k as nat), fl1(t, b, k as nat)) }
}

pub open spec fn ret_ok(t: Lt, s: Sr, rel: Rel, li: Li) -> bool {
    match rel(li.f as nat) { Some(sh) => rl_ok(t, s, sh, lat(li.lab@, 0), li.ret), None => cp(t, s, lat(li.lab@, 0), li.ret) }
}

/// A call of `insts[j]` in labelling `c`: the arguments go to its parameters.
pub open spec fn body_lb(t: Lt, s: Sr, m: MirCrate, ct: Cert, c: u32, j: nat, xs: Seq<u32>) -> bool {
    c < ct.insts@.len() && ct.insts@[c as int].f == j && (key_mark(m.insts@[j as int]) is Tick ==> xs.len() > 1 && !is_sec(t, xs[1]))
        && forall|k: int| 0 <= k < xs.len() ==> cp(t, s, #[trigger] xs[k], lat(ct.insts@[c as int].lab@, (k + 1) as nat))
}

pub open spec fn call_lb(m: MirCrate, pol: CallPolicy, ct: Cert, lab: Seq<u32>, c: u32, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    let (t, s) = (ct.t@, ct.s());
    let xs = ops_lb(t, lab, args);
    &&& ops_lok(t, lab, args) && dest_lok(t, lab, dest)
    &&& callee_of(m, func) matches Some((j, g)) ==> j < m.insts@.len() ==>
        if is_leaf(m, pol, m.insts@[j as int].key@, g) { leaf_lb(t, s, m, pol, m.insts@[j as int].key@, g, xs, place_lb(t, lab, dest)) }
        else { inst_body(m, j) is Some ==> body_lb(t, s, m, ct, c, j, xs) && cp(t, s, ct.insts@[c as int].ret, place_lb(t, lab, dest)) }
}

pub open spec fn drop_lb(m: MirCrate, b: Body, ct: Cert, lab: Seq<u32>, c: u32, p: Place) -> bool {
    let (t, s) = (ct.t@, ct.s());
    dest_lok(t, lab, p) && (place_ty(m, b, p) matches Some(ty) ==> (drop_row(m, ty) matches Some(d) ==> d.empty || vec_int(m, ty)
        || (glue_of(m, d.glue) matches Some((j, _)) ==> c < ct.insts@.len() && ct.insts@[c as int].f == j && !(key_mark(m.insts@[j as int]) is Tick)
            && nd(t, lat(ct.insts@[c as int].lab@, 1)) == Ln::Mut(place_lb(t, lab, p)))))
}

pub open spec fn in_seen(li: Li, bb: nat) -> bool { bb < li.seen@.len() ==> li.seen@[bb as int] }

pub open spec fn term_lb(m: MirCrate, pol: CallPolicy, b: Body, ct: Cert, li: Li, c: u32, tk: TerminatorKind) -> bool {
    let (t, lab) = (ct.t@, li.lab@);
    match tk {
        TerminatorKind::Goto { target } => in_seen(li, target as nat),
        TerminatorKind::SwitchInt { discr, targets } => op_pub(t, lab, discr) && in_seen(li, targets.otherwise as nat)
            && forall|k: int| 0 <= k < targets.branches@.len() ==> in_seen(li, (#[trigger] targets.branches@[k]).1 as nat),
        TerminatorKind::Assert { cond, target, .. } => op_pub(t, lab, cond) && in_seen(li, target as nat),
        TerminatorKind::Drop { place, target, .. } => drop_lb(m, b, ct, lab, c, place) && in_seen(li, target as nat),
        TerminatorKind::Call { func, args, destination, target: Some(tb), .. } => call_lb(m, pol, ct, lab, c, func, args@, destination) && in_seen(li, tb as nat),
        _ => true,
    }
}

// ------------------------------------------------------------------ the certificate

/// Block `bb` of labelling `li` meets the rules, if `nrun` runs it at all.
pub open spec fn block_lb(m: MirCrate, pol: CallPolicy, b: Body, ct: Cert, li: Li, bb: int) -> bool {
    li.seen@[bb] && nblock_ok(m, pol, b, b.blocks@[bb]) ==> bb < li.callee@.len()
        && (forall|k: int| 0 <= k < b.blocks@[bb].statements@.len() ==> stmt_lb(ct.t@, ct.s(), li.lab@, #[trigger] b.blocks@[bb].statements@[k]))
        && term_lb(m, pol, b, ct, li, li.callee@[bb], b.blocks@[bb].terminator.kind)
}

pub open spec fn li_ok(m: MirCrate, pol: CallPolicy, rel: Rel, ct: Cert, li: Li) -> bool {
    inst_body(m, li.f as nat) matches Some(b) && {
        &&& li.lab@.len() == b.locals@.len() && b.arg_count < b.locals@.len() && li.seen@.len() == b.blocks@.len() && in_seen(li, 0)
        &&& ret_ok(ct.t@, ct.s(), rel, li)
        &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> #[trigger] block_lb(m, pol, b, ct, li, bb)
    }
}

pub open spec fn cert_ok(m: MirCrate, pol: CallPolicy, rel: Rel, ct: Cert) -> bool {
    &&& cp_closed(ct.t@, ct.s()) && is_sec(ct.t@, SEC())
    &&& forall|c: int| 0 <= c < ct.insts@.len() ==> li_ok(m, pol, rel, ct, #[trigger] ct.insts@[c])
}

// ------------------------------------------------------------------ the statement

/// Two frames agree under labels `g`, and every `&mut` in them points where its label says.
pub open spec fn agree(t: Lt, g: Sg, f1: Frame, f2: Frame) -> bool {
    &&& f1.locals.len() == g.locals.len() && f2.locals.len() == g.locals.len() && f1.slots.len() == g.slots.len() && f2.slots.len() == g.slots.len()
    &&& forall|x: int| 0 <= x < g.locals.len() ==> la(t, g.locals[x], #[trigger] f1.locals[x], f2.locals[x]) && ptv(t, g, g.locals[x], f1.locals[x])
    &&& forall|x: int| 0 <= x < g.slots.len() ==> la(t, g.slots[x], #[trigger] f1.slots[x], f2.slots[x]) && ptv(t, g, g.slots[x], f1.slots[x])
}

/// Two traces are equal and `p` holds, or they first differ at two different releases.
pub open spec fn same_or(e1: Seq<Event>, e2: Seq<Event>, p: bool) -> bool { (e1 == e2 && p) || diverge(e1, e2) }

/// Two runs of labelling `c` from `f1` and `f2`, if both complete: one trace and final frames that agree, or a release that differs.
pub open spec fn ni_at(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, c: int, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat) -> bool {
    match (nrun(rel, m, pol, ct.insts@[c].f as nat, f1, u), nrun(rel, m, pol, ct.insts@[c].f as nat, f2, v)) {
        (Some((g1, e1)), Some((g2, e2))) => same_or(e1, e2, agree(ct.t@, g, g1, g2)),
        _ => true,
    }
}

/// **The theorem.** Let a certificate meet the rules, and let two frames of one of its labellings, over any memory below them,
/// agree. If both runs complete, their traces are equal and their final frames agree, or the traces first differ at a release.
pub open spec fn taint_ni(m: MirCrate, pol: Policy, rel: Rel, ct: Cert) -> bool {
    cert_ok(m, cpol(pol), rel, ct) ==> forall|c: int, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat|
        0 <= c < ct.insts@.len() && g.locals == ct.insts@[c].lab@ && agree(ct.t@, g, f1, f2) ==> #[trigger] ni_at(m, pol, rel, ct, c, g, f1, f2, u, v)
}

} // verus!
