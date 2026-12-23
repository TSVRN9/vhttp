//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G4): `gprem`'s exec form, G2's and G3's parts concatenated.
use crate::elf::Image;
use crate::gdom::*;
use crate::isa::Instr;
use crate::seed::Seed;
use crate::taint::*;
use crate::gdom_edge_x::{p_bound_x, p_edge_x, p_pre_x};
use crate::gdom_eff_x::{p_frame_x, p_rem_x, p_xfer_x};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;

verus! {

/// `pcat`.
pub fn pcat_x(x: PremX, y: PremX) -> (r: PremX)
    ensures r@ == pcat(x@, y@),
{
    let (mut x, mut y) = (x, y);
    proof {
        assert((x.pi@ + y.pi@).map_values(|f: LFX| f@) =~= x.pi@.map_values(|f: LFX| f@) + y.pi@.map_values(|f: LFX| f@));
        assert((x.pe@ + y.pe@).map_values(|f: LFX| f@) =~= x.pe@.map_values(|f: LFX| f@) + y.pe@.map_values(|f: LFX| f@));
        assert((x.pc@ + y.pc@).map_values(|c: LCX| c@) =~= x.pc@.map_values(|c: LCX| c@) + y.pc@.map_values(|c: LCX| c@));
    }
    x.pi.append(&mut y.pi);
    x.pe.append(&mut y.pe);
    x.pc.append(&mut y.pc);
    x
}

/// `gprem` (`None`: a part's builder refused).
pub fn gprem_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, g: &GRel, j: usize, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == gprem(env(*img, *seed, depth as nat), i, pc, n as nat, a@, g@, j as int, b@),
{
    let pp = match p_pre_x(g) { Some(p) => p, None => { return None; } };
    let pf = match p_frame_x(img, seed, depth, i, pc, n, a, b) { Some(p) => p, None => { return None; } };
    let px = match p_xfer_x(img, seed, depth, i, pc, n, a, b) { Some(p) => p, None => { return None; } };
    let pe = match p_edge_x(i, pc, n, a, j, b) { Some(p) => p, None => { return None; } };
    if a.gpr.len() != 16 { return None; }
    let po = crate::gdom_bor::p_bor_x(i, pc, n, a, g, j);
    let pb = match p_bound_x(a, b) { Some(p) => p, None => { return None; } };
    let pr = match p_rem_x(i, a, b) { Some(p) => p, None => { return None; } };
    Some(pcat_x(pp, pcat_x(pf, pcat_x(px, pcat_x(pe, pcat_x(po, pcat_x(pb, pr)))))))
}

} // verus!
