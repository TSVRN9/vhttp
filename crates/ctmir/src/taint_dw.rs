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

verus! {

/// The write tables alone, as deep tables.
pub open spec fn wdt(wr: Seq<bool>, wu: Seq<bool>) -> DTabs { DTabs { ins: Seq::empty(), c: Seq::empty(), wr, wu } }

/// `w_closed` reads only the write tables.
pub proof fn lemma_w_dep(m: MirCrate, dt: DTabs)
    ensures w_closed(m, dt) == w_closed(m, wdt(dt.wr, dt.wu)),
{
    let d0 = wdt(dt.wr, dt.wu);
    assert forall|b: Body, func: Operand, args: Seq<Operand>| #[trigger] dcw(m, b, dt, func, args) == dcw(m, b, d0, func, args) by {}
    assert forall|b: Body| #[trigger] dwrites(m, dt, b) == dwrites(m, d0, b) by {
        assert forall|bb: int| 0 <= bb < b.blocks@.len() implies (match (#[trigger] b.blocks@[bb].terminator).kind {
            TerminatorKind::Call { func, args, target, .. } => dcw(m, b, dt, func, args@).0 && target is Some, _ => false })
            == (match b.blocks@[bb].terminator.kind {
            TerminatorKind::Call { func, args, target, .. } => dcw(m, b, d0, func, args@).0 && target is Some, _ => false }) by {}
    }
    assert forall|b: Body| #[trigger] dwrites_u(m, dt, b) == dwrites_u(m, d0, b) by {
        assert forall|bb: int| 0 <= bb < b.blocks@.len() implies (match (#[trigger] b.blocks@[bb].terminator).kind {
            TerminatorKind::Call { func, args, unwind, .. } => dcw(m, b, dt, func, args@).1 && !unw_none(unwind), _ => false })
            == (match b.blocks@[bb].terminator.kind {
            TerminatorKind::Call { func, args, unwind, .. } => dcw(m, b, d0, func, args@).1 && !unw_none(unwind), _ => false }) by {}
    }
}

pub fn x_falses(n: usize) -> (r: Vec<bool>)
    ensures r@.len() == n,
{
    let mut r: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, r@.len() == k,
        decreases n - k,
    {
        r.push(false);
        k += 1;
    }
    r
}

pub open spec fn wj_ok(m: MirCrate, dt: DTabs, j: int) -> bool {
    inst_body(m, j as nat) is Some ==> (dwrites(m, dt, inst_body(m, j as nat)->Some_0) ==> dt.wr[j] && dt.wu[j])
        && (dwrites_u(m, dt, inst_body(m, j as nat)->Some_0) ==> dt.wu[j])
}

/// One pass over every fn: set the bits its body's effects demand. No change: every fn's demand holds.
fn x_wpass(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, wr: &mut Vec<bool>, wu: &mut Vec<bool>) -> (ch: bool)
    requires tabs_all(*m, *pol, *tp, tabs@), old(wr)@.len() == m.insts@.len(), old(wu)@.len() == m.insts@.len(),
    ensures final(wr)@.len() == m.insts@.len(), final(wu)@.len() == m.insts@.len(),
        !ch ==> final(wr)@ == old(wr)@ && final(wu)@ == old(wu)@
            && forall|j: int| 0 <= j < m.insts@.len() ==> #[trigger] wj_ok(*m, wdt(final(wr)@, final(wu)@), j),
{
    let ghost w0 = wr@;
    let ghost u0 = wu@;
    let mut ch = false;
    let mut j: usize = 0;
    while j < tabs.len()
        invariant j <= tabs@.len(), tabs_all(*m, *pol, *tp, tabs@), wr@.len() == m.insts@.len(), wu@.len() == m.insts@.len(),
            !ch ==> wr@ == w0 && wu@ == u0 && forall|j2: int| 0 <= j2 < j ==> #[trigger] wj_ok(*m, wdt(w0, u0), j2),
        decreases tabs.len() - j,
    {
        proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
        if tabs[j].has_body {
            match x_inst_body(m, j) {
                Some(b) => {
                    let (a, u) = x_dwrites(m, pol, tp, tabs, b, wr, wu, Ghost(wdt(wr@, wu@)));
                    if a && !(wr[j] && wu[j]) { wr.set(j, true); wu.set(j, true); ch = true; }
                    if u && !wu[j] { wu.set(j, true); ch = true; }
                },
                None => {},
            }
        }
        proof {
            if !ch {
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] wj_ok(*m, wdt(w0, u0), j2) by {}
            }
        }
        j += 1;
    }
    ch
}

/// The write tables: the least bits closed under every body's effects (`w_closed`), or `None` past the fuel.
pub fn x_wtabs(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>) -> (r: Option<(Vec<bool>, Vec<bool>)>)
    requires tabs_all(*m, *pol, *tp, tabs@),
    ensures r matches Some((wr, wu)) ==> forall|dt: DTabs| dt.wr == wr@ && dt.wu == wu@ ==> #[trigger] w_closed(*m, dt),
{
    let n = tabs.len();
    let mut wr = x_falses(n);
    let mut wu = x_falses(n);
    let lim: usize = if n < usize::MAX / 4 { 2 * n + 2 } else { usize::MAX };
    let mut k: usize = 0;
    while k < lim
        invariant tabs_all(*m, *pol, *tp, tabs@), wr@.len() == m.insts@.len(), wu@.len() == m.insts@.len(),
        decreases lim - k,
    {
        let ch = x_wpass(m, pol, tp, tabs, &mut wr, &mut wu);
        if !ch {
            proof {
                let d0 = wdt(wr@, wu@);
                assert(w_closed(*m, d0)) by {
                    assert forall|j: nat| j < m.insts@.len() && #[trigger] inst_body(*m, j) is Some && dwrites(*m, d0, inst_body(*m, j)->Some_0)
                        implies d0.wr[j as int] && d0.wu[j as int] by { assert(wj_ok(*m, d0, j as int)); }
                    assert forall|j: nat| j < m.insts@.len() && #[trigger] inst_body(*m, j) is Some && dwrites_u(*m, d0, inst_body(*m, j)->Some_0)
                        implies d0.wu[j as int] by { assert(wj_ok(*m, d0, j as int)); }
                }
                assert forall|dt: DTabs| dt.wr == wr@ && dt.wu == wu@ implies #[trigger] w_closed(*m, dt) by { lemma_w_dep(*m, dt); }
            }
            return Some((wr, wu));
        }
        k += 1;
    }
    None
}

} // verus!
