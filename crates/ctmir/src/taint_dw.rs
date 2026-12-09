//! The deep tables' exec (CT-PROVE9 S3): the callees' write effects (`dcw`), and the tables `wr`, `wu` that close
//! under `dwrites` and `dwrites_u` (`w_closed`).
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
use crate::json::Json;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_deep::*;
use crate::taint_x::FnTab;
#[cfg(verus_keep_ghost)]
use crate::taint_org::{ptr_free, pfuel};
use vstd::prelude::*;

verus! {

/// Every fn's table entry is its own (`taint_x::tab_ok`).
pub open spec fn tabs_all(m: MirCrate, pol: crate::policy::Policy, tp: TPol, tabs: Seq<FnTab>) -> bool {
    tabs.len() == m.insts@.len() && forall|j: int| 0 <= j < tabs.len() ==> crate::taint_x::tab_ok(m, pol, tp, j as nat, #[trigger] tabs[j])
}

/// The unwind action leaves no path out (`unw_none`), exactly.
pub fn x_unw_none(u: &Json) -> (r: bool)
    ensures r == unw_none(*u),
{
    match u {
        Json::Str(x) => crate::json::bytes_eq(x.as_slice(), b"Unreachable") || crate::json::bytes_eq(x.as_slice(), b"Terminate"),
        _ => false,
    }
}

/// The place has a `Deref` step (`pl_deref`), exactly.
pub fn x_pl_deref(p: &Place) -> (r: bool)
    ensures r == pl_deref(*p),
{
    let mut k: usize = 0;
    while k < p.projection.len()
        invariant k <= p.projection@.len(), forall|j: int| 0 <= j < k ==> !(#[trigger] p.projection@[j] is Deref),
        decreases p.projection.len() - k,
    {
        if matches!(p.projection[k], ProjectionElem::Deref) { return true; }
        k += 1;
    }
    false
}

/// A callee's write effect, covered: each bit of `dcw` (tables `wr`, `wu`) is set in the result.
pub fn x_dcw(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, wr: &Vec<bool>, wu: &Vec<bool>,
    Ghost(dt): Ghost<DTabs>, func: &Operand, args: &Vec<Operand>) -> (r: (bool, bool))
    requires tabs_all(*m, *pol, *tp, tabs@), dt.wr == wr@, dt.wu == wu@,
    ensures dcw(*m, *b, dt, *func, args@).0 ==> r.0, dcw(*m, *b, dt, *func, args@).1 ==> r.1,
{
    let (_, tg) = crate::taint_x::x_call_target(m, func, args.len());
    match tg {
        Some(j) => {
            proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].has_body {
                (j < wr.len() && wr[j], j < wu.len() && wu[j])
            } else {
                match &tabs[j].hm {
                    Some(h) => {
                        let w = matches!(h, crate::sem_heap::HeapFn::Realloc) || matches!(h, crate::sem_heap::HeapFn::WriteBytes);
                        (w, w)
                    },
                    None => {
                        let mut w = false;
                        let mut k: usize = 0;
                        while k < args.len()
                            invariant k <= args@.len(),
                                !w ==> forall|k2: int| 0 <= k2 < k ==> (match #[trigger] crate::taint::op_ty(*m, *b, args@[k2]) { Some(u) => ptr_free(*m, u, pfuel()), None => false }),
                            decreases args.len() - k,
                        {
                            let pf = match crate::taint_flow::x_op_ty(m, b, &args[k]) {
                                Some(u) => crate::taint_org::x_ptr_free(m, u, 8),
                                None => false,
                            };
                            if !pf { w = true; }
                            k += 1;
                        }
                        (w, w)
                    },
                }
            }
        },
        None => (true, true),
    }
}

} // verus!

verus! {

/// A statement that writes through a pointer (`dwrites`' first arm).
pub open spec fn st_w(s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, _) => pl_deref(p),
        StatementKind::SetDiscriminant { place, variant_index: _ } => pl_deref(place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => true,
        StatementKind::Unknown(_) => true,
        _ => false,
    }
}

pub fn x_st_w(s: &Statement) -> (r: bool)
    ensures r == st_w(*s),
{
    match &s.kind {
        StatementKind::Assign(p, _) => x_pl_deref(p),
        StatementKind::SetDiscriminant { place, .. } => x_pl_deref(place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => true,
        StatementKind::Unknown(_) => true,
        _ => false,
    }
}

/// Body `b`'s write effects, covered: `dwrites` sets the first, `dwrites_u` the second.
pub fn x_dwrites(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, wr: &Vec<bool>, wu: &Vec<bool>,
    Ghost(dt): Ghost<DTabs>) -> (r: (bool, bool))
    requires tabs_all(*m, *pol, *tp, tabs@), dt.wr == wr@, dt.wu == wu@,
    ensures dwrites(*m, dt, *b) ==> r.0, dwrites_u(*m, dt, *b) ==> r.1,
{
    let mut a = false;
    let mut u = false;
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_all(*m, *pol, *tp, tabs@), dt.wr == wr@, dt.wu == wu@,
            !a ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len() ==> !st_w(#[trigger] b.blocks@[x].statements@[k]),
            !a ==> forall|x: int| 0 <= x < bb ==> !(match (#[trigger] b.blocks@[x].terminator).kind {
                TerminatorKind::Call { func, args, target, .. } => dcw(*m, *b, dt, func, args@).0 && target is Some,
                TerminatorKind::Drop { .. } => true,
                TerminatorKind::InlineAsm { .. } => true,
                TerminatorKind::Unknown(_) => true,
                _ => false,
            }),
            !u ==> forall|x: int| 0 <= x < bb ==> !(match (#[trigger] b.blocks@[x].terminator).kind {
                TerminatorKind::Call { func, args, unwind, .. } => dcw(*m, *b, dt, func, args@).1 && !unw_none(unwind),
                _ => false,
            }),
        decreases b.blocks.len() - bb,
    {
        let blk = &b.blocks[bb];
        let ghost a0 = a;
        let mut k: usize = 0;
        while k < blk.statements.len()
            invariant k <= blk.statements@.len(), bb < b.blocks@.len(), *blk == b.blocks@[bb as int], a0 ==> a,
                !a ==> forall|k2: int| 0 <= k2 < k ==> !st_w(#[trigger] blk.statements@[k2]),
                !a ==> forall|x: int, k2: int| 0 <= x < bb && 0 <= k2 < b.blocks@[x].statements@.len() ==> !st_w(#[trigger] b.blocks@[x].statements@[k2]),
            decreases blk.statements.len() - k,
        {
            if x_st_w(&blk.statements[k]) { a = true; }
            k += 1;
        }
        match &blk.terminator.kind {
            TerminatorKind::Call { func, args, target, unwind, .. } => {
                let (w0, w1) = x_dcw(m, pol, tp, tabs, b, wr, wu, Ghost(dt), func, args);
                if w0 && target.is_some() { a = true; }
                if w1 && !x_unw_none(unwind) { u = true; }
            },
            TerminatorKind::Drop { .. } | TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => { a = true; },
            _ => {},
        }
        proof {
            if !a {
                assert(!a0);
                assert forall|x: int| 0 <= x < bb + 1 implies !(match (#[trigger] b.blocks@[x].terminator).kind {
                    TerminatorKind::Call { func, args, target, .. } => dcw(*m, *b, dt, func, args@).0 && target is Some,
                    TerminatorKind::Drop { .. } => true,
                    TerminatorKind::InlineAsm { .. } => true,
                    TerminatorKind::Unknown(_) => true,
                    _ => false,
                }) by { if x == bb as int { assert(b.blocks@[x].terminator == blk.terminator); } }
                assert forall|x: int, k2: int| 0 <= x < bb + 1 && 0 <= k2 < b.blocks@[x].statements@.len() implies !st_w(#[trigger] b.blocks@[x].statements@[k2]) by {
                    if x == bb as int { assert(!st_w(blk.statements@[k2])); }
                }
            }
        }
        bb += 1;
    }
    proof {
        if dwrites(*m, dt, *b) && !a {
            if exists|x: int, k: int| 0 <= x < b.blocks@.len() && 0 <= k < b.blocks@[x].statements@.len() && match (#[trigger] b.blocks@[x].statements@[k]).kind {
                StatementKind::Assign(p, _) => pl_deref(p),
                StatementKind::SetDiscriminant { place, variant_index: _ } => pl_deref(place),
                StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => true,
                StatementKind::Unknown(_) => true,
                _ => false,
            } {
                let (x, k) = choose|x: int, k: int| 0 <= x < b.blocks@.len() && 0 <= k < b.blocks@[x].statements@.len() && match (#[trigger] b.blocks@[x].statements@[k]).kind {
                    StatementKind::Assign(p, _) => pl_deref(p),
                    StatementKind::SetDiscriminant { place, variant_index: _ } => pl_deref(place),
                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => true,
                    StatementKind::Unknown(_) => true,
                    _ => false,
                };
                assert(st_w(b.blocks@[x].statements@[k]));
            }
        }
    }
    (a, u)
}

} // verus!
