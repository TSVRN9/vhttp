//! `post_x`'s AluMov group (ALU, MOV, MOVSX/MOVZX, LEA, XCHG), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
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

/// ALU, MOV, MOVSX/MOVZX, LEA and XCHG: `post_data` on `a` with the flags' origin cleared (`post_body`'s data arm),
/// one successor at `next` (`one_x`).
///
/// To mirror here: `post_alu` (opaque: reveal it) with `alu_abs`, `alu_fl`, `fl_logic`, `fl_arith`, `fact`, `and_val`
/// (`known`, `nz8`: under `ranges_ok` a number's `lo` is in `[0, 2^64)`, so `nz8`'s lanes are the bytes of a
/// non-negative value), `sext`, and the MOV/MOVX/LEA/XCHG arms (`abs_ea_x` for LEA; XCHG threads one state through two
/// `wr_x`).
///
/// Shared mirrors (each `==` its spec, `vok`/`ranges_ok` carried through): `post_x::{clear_cmp_x, one_x}`;
/// `post_xm::{gpr_x, set_gpr_x, with_flags_x, rd_x, wr_x, acc_x, load_x, lane_x, mem_sec_x, all_pub_x, store_x, abs_ea_x}`;
/// `post_xv::{add_val_x, sub_val_x, trunc_x, merge_x, cst_x, full_w_x, num_w_x, wmask_x, wmod_x, wb_x, is_w8, bit8_x,
/// pfx8_x, sfx8_x, mk8_x, ft_x, fl6_x, cond_t_x}`; `taint_ops::{clone_state, jv_x (join_val), eq_opnd, eq_gpr}`.
#[verifier::exec_allows_no_decreases_clause]
// SC-STUB: sc-ct-asm
pub fn post_alu_mov_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::AluMov, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    loop {}
}

} // verus!
