//! Calls to other rows (docs/x86/design.md §8).
use crate::tv_cut::*;
use crate::tv_kont::CL;
use crate::tv_leak::*;
use crate::tv_mt::*;
use crate::tv_mx::*;
use crate::tv_run::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The row that starts at `pc`, if it is the one the MIR path calls.
pub fn callee(cx: &Cx, c: &CL, pc: u64) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < cx.sigs@.len(),
{
    None
}

pub fn mx_call(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, l: &ML, c: &CL, k: usize, fuel: u64) -> (r: Option<PT>)
    requires
        cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), ml_in(old(a).ns@, *l), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk), *l == ML::Call(*c),
        k < cx.sigs@.len(),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *l, final(a).ns@, w)
        },
{
    None
}

} // verus!
