//! The deep tables' exec (CT-PROVE9 S3): one terminator of one instance (`d_term`): a call's case split (followed,
//! root, heap-model, opaque, unknown) and drops.
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_deep::*;
use crate::taint_dx::*;
use crate::taint_dcall::*;
use crate::taint_dw::*;
use crate::taint_x::FnTab;
use crate::json::Json;
use vstd::prelude::*;

verus! {

/// A call whose callee is not followed, on the caller's table: `d_call` holds (for any instance choice) once nothing
/// changed.
pub fn x_call_nf(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>,
    i: usize, func: &Operand, args: &Vec<Operand>, dest: &Place, target: &Option<BasicBlockIdx>, unwind: &Json,
    wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>, Ghost(dt): Ghost<DTabs>, Ghost(y): Ghost<nat>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), tabs_all(*m, *pol, *tp, tabs@), dt.wr == wr@, dt.wu == wu@,
        call_target(*m, *func, args@.len()) matches Some(j) ==> !follows(*m, *pol, *tp, j),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> d_call(*m, *pol, *tp, *b, dt, xt_view(final(t)@), ob@, i as nat, y, *func, args@, *dest, *target, *unwind),
{
    let (cal, tg) = crate::taint_x::x_call_target(m, func, args.len());
    let orig = match cal { Some(j) => j < ob.len() && ob[j], None => false };
    let en = x_denter(m, tp, b, t, args, orig, Ghost(ob@), Ghost(*func));
    let ghost t0 = t@;
    let ghost f0 = xt_view(t@);
    let ghost ls = denter(*m, *tp, *b, f0, ob@, i as nat, *func, args@);
    let (w0, w1) = x_dcw(m, pol, tp, tabs, b, wr, wu, Ghost(dt), func, args);
    let wc = (w0 && target.is_some()) || (w1 && !x_unw_none(unwind));
    match tg {
        Some(j) => {
            proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].has_body && !tabs[j].analysed {
                x_call_root(m, pol, tp, b, t, pb, i, j, func, args, dest, tabs[j].vr, tabs[j].va, en, wc, Ghost(ob@), ch);
            } else if tabs[j].hm.is_some() {
                let h = match &tabs[j].hm { Some(h) => h, None => { proof { assert(false); } return; } };
                x_call_heap(m, tp, b, t, pb, i, h, func, args, dest, en, Ghost(ob@), ch);
            } else {
                x_call_other(m, tp, b, t, pb, i, args, dest, en, wc, Ghost(ls), ch);
            }
        },
        None => {
            x_call_other(m, tp, b, t, pb, i, args, dest, en, true, Ghost(ls), ch);
        },
    }
    proof {
        if xt_same(t0, t@) {
            lemma_same_view(t0, t@);
            assert(dalls(seq![], ls) == dalls(seq![], denter(*m, *tp, *b, xt_view(t@), ob@, i as nat, *func, args@)));
        }
    }
}

} // verus!
