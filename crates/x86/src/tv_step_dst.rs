//! A write to an operand that may be a register, a slot of the stack frame or memory of an exclusive region.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::off_stack;
use crate::tv_step_wr::sym_rg_write;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `sym_write`, or a store to a region of `gs`: the address written, for a memory operand.
#[verifier::spinoff_prover]
pub fn sym_dst(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, o: Opnd, w: Width, v: usize) -> (r: Option<Option<usize>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(v), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ad) ==> ms_in(final(a).ns@, stk, *final(m)) && final(m).pc == old(m).pc && ad_in(final(a).ns@, ad) && (o is Mem <==> ad is Some)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                #![trigger rel(old(a).ns@, q, lay, s0, *old(m), stk, s), write_opnd(s, o, w, x, next)]
                rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) && x == val(old(a).ns@, q, v) ==>
                    (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(final(a).ns@, q, ad, wn(w))
                        && rel(final(a).ns@, q, lay, s0, *final(m), stk, s2) && s2.rip == s.rip),
{
    hide(mrel);
    hide(write_opnd);
    let ghost a0 = *a;
    let ghost m0 = *m;
    if !off_stack(a, stk, m, o) { return sym_write(a, stk, m, o, w, v); }
    match o {
        Opnd::Mem(mm) => {
            if mm.rip { return None; }
            let ad = sym_rg_write(a, stk, gs, fs, m, mm, w, v)?;
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                    #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), write_opnd(s, o, w, x, next)]
                    rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && x == val(a0.ns@, q, v) implies
                        (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(a.ns@, q, Some(ad), wn(w))
                            && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.rip == s.rip) by {
                    let out = write_opnd(s, Opnd::Mem(mm), w, val(a0.ns@, q, v), next);
                    assert(out is Some);
                    assert(wn(w) as nat == width_bytes(w));
                }
            }
            Some(Some(ad))
        },
        _ => None,
    }
}

} // verus!
