//! `post_x`'s SseStr group (SSE, REP MOVS, REP STOS), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
use crate::elf::Image;
use crate::isa::*;
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::post_x::{post_body, succ_v};
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
#[cfg(verus_keep_ghost)]
use crate::sound::{grp, Grp};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::wf;
use vstd::prelude::*;

verus! {

/// The SSE forms and REP MOVS/STOS: `post_data` on `a` with the flags' origin cleared, one successor at `next`
/// (`one_x`).
///
/// Shared mirrors for this group besides the list below: `post_xm::{span_ok_x, cut_region_x, drop_slots_x}`,
/// `post_xv::{mk16_x, bit16_x, on16_x, lt_add_x, rng_x}`. To mirror here: `judge_sse::post_sse` (opaque: reveal it) with
/// `aligned`, `mem16` (`lane_x` per lane, `mk16_x`), `src16`, `set_xmm`, `store16` (`store_x` with `m` the mask itself),
/// `elem16`, `unpack16`, `sse_mask` (`sem_sse::sel`), `ps_mask`, `post_movgx`, `post_mov128`; and `post_rep` (opaque)
/// with `rep_elt`, `rep_span` (`span_ok_x` with `n = c.hi * eb`), `rep_adv` (`rng_x`), its stack filter
/// (`drop_slots_x` with `h = di.hi + c.hi * eb`) and `all_pub_x` over `[si.lo, si.hi + c.hi * eb)`.
///
/// Shared mirrors (each `==` its spec, `vok`/`ranges_ok` carried through): `post_x::{clear_cmp_x, one_x}`;
/// `post_xm::{gpr_x, set_gpr_x, with_flags_x, rd_x, wr_x, acc_x, load_x, lane_x, mem_sec_x, all_pub_x, store_x, abs_ea_x}`;
/// `post_xv::{add_val_x, sub_val_x, trunc_x, merge_x, cst_x, full_w_x, num_w_x, wmask_x, wmod_x, wb_x, is_w8, bit8_x,
/// pfx8_x, sfx8_x, mk8_x, ft_x, fl6_x, cond_t_x}`; `taint_ops::{clone_state, jv_x (join_val), eq_opnd, eq_gpr}`.
#[verifier::exec_allows_no_decreases_clause]
// SC-STUB: sc-ct-asm
pub fn post_sse_str_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::SseStr, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    loop {}
}

} // verus!
