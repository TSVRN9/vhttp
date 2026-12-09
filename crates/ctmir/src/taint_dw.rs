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
