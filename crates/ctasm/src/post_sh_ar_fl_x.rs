//! `post_x`'s ShArFl group (shifts, unary, multiply, BT*, SETcc, CMOVcc), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
use crate::elf::Image;
use crate::post_ar_saf_x::*;
use crate::post_bit_saf_x::*;
use crate::post_sh_saf_x::*;
use crate::post_x::{clear_cmp_x, one_x};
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

/// SHL/SHR/SAR/ROL/ROR/RCL/RCR, SHLD/SHRD, NOT/NEG/INC/DEC/BSWAP, MUL/IMUL/DIV/IDIV, IMUL r, BT/BTS/BTR/BTC, SETcc and
/// CMOVcc: `post_data` on `a` with the flags' origin cleared, one successor at `next` (`one_x`).
///
/// To mirror here: `post_sh` with `count_imm`, `sh_sec`, `sh_flags` (`sem_core::shift_count`, `wbits`), `post_shd`,
/// `post_un`, `post_mul`, `post_imul`, `post_bit` (all opaque: reveal each), the SETcc arm (`cond_t_x`) and the CMOVcc
/// arm (`jv_x(false, ..)` is `join_val`).
///
/// Shared mirrors (each `==` its spec, `vok`/`ranges_ok` carried through): `post_x::{clear_cmp_x, one_x}`;
/// `post_xm::{gpr_x, set_gpr_x, with_flags_x, rd_x, wr_x, acc_x, load_x, lane_x, mem_sec_x, all_pub_x, store_x, abs_ea_x}`;
/// `post_xv::{add_val_x, sub_val_x, trunc_x, merge_x, cst_x, full_w_x, num_w_x, wmask_x, wmod_x, wb_x, is_w8, bit8_x,
/// pfx8_x, sfx8_x, mk8_x, ft_x, fl6_x, cond_t_x}`; `taint_ops::{clone_state, jv_x (join_val), eq_opnd, eq_gpr}`.
pub fn post_sh_ar_fl_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::ShArFl, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    let a1 = clear_cmp_x(a);
    let r = match i {
        Instr::Sh { op, w, dst, count } => post_sh_x(img, seed, depth, a1, op, w, dst, count, next),
        Instr::Shd { left: _, w, dst, src, count } => post_shd_x(img, seed, depth, a1, w, dst, src, count, next),
        Instr::Un { op, w, dst } => post_un_x(img, seed, depth, a1, op, w, dst, next),
        Instr::MulDiv { op, w, src } => post_mul_x(img, seed, depth, a1, op, w, src, next),
        Instr::Imul { w, dst, src, imm } => post_imul_x(img, seed, depth, a1, w, dst, src, imm, next),
        Instr::Bit { op, w, dst, bit } => post_bit_x(img, seed, depth, a1, op, w, dst, bit, next),
        Instr::Setcc { c, dst } => post_setcc_x(img, seed, depth, a1, c, dst, next),
        Instr::Cmov { c, w, dst, src } => post_cmov_x(img, seed, depth, a1, c, w, dst, src, next),
        _ => {
            proof { assert(false); }
            None
        },
    };
    one_x(next, r)
}

} // verus!
