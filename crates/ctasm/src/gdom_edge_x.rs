//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G3): the exec premise builders of the entry's facts, the edge and
//! the windows (`p_pre`, `p_edge`, `ne_lin`, `p_bound`). `None` rejects the edge.
use crate::gdom::*;
use crate::isa::Instr;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;

verus! {

// SC-STUB: sc-ct-asm
pub fn p_pre_x(g: &GRel) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_pre(g@),
{
    None
}

// SC-STUB: sc-ct-asm
pub fn p_edge_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_edge(i, pc, n as nat, a@, j as int, b@),
{
    None
}

// SC-STUB: sc-ct-asm
pub fn ne_lin_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: Option<Option<Vec<(EV, i128)>>>)
    ensures r matches Some(d) ==> ne_view(d) == ne_lin(i, pc, n as nat, a@, j as int, b@),
{
    None
}

// SC-STUB: sc-ct-asm
pub fn p_bound_x(a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_bound(a@, b@),
{
    None
}

} // verus!
