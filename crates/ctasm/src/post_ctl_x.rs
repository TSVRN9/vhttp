//! `post_x`'s Ctl group (PUSH, POP, CALL, JMP, Jcc, RET, UD2, NOP), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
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

/// PUSH and POP (`post_data`, cmp cleared, one successor at `next`) and the transfers (`judge_ctl::post_ctl`, opaque:
/// reveal it).
///
/// Shared mirrors for this group besides the list below: `post_xm::{push_x, pop_x, at_rsp_x, ind_target_x,
/// target_pc_x, rel_slot_x}`. To mirror here: `is_term`/`is_declass` (an exec `elf_v0::v0_path` over the image's symbol
/// names, its own module, checked against `theorem::terminal_paths`/`is_declassify`), `call_to`, and `refine` with
/// `rel_of`, `cut_imm`, `below`, `above`, `cut2`, `rng_or` (a refined range may be reversed; it is the last step, so
/// nothing after needs `vok`; `rng_or`'s ends stay in i128 because `refine` touches numbers only, `vok` ones).
///
/// Shared mirrors (each `==` its spec, `vok`/`ranges_ok` carried through): `post_x::{clear_cmp_x, one_x}`;
/// `post_xm::{gpr_x, set_gpr_x, with_flags_x, rd_x, wr_x, acc_x, load_x, lane_x, mem_sec_x, all_pub_x, store_x, abs_ea_x}`;
/// `post_xv::{add_val_x, sub_val_x, trunc_x, merge_x, cst_x, full_w_x, num_w_x, wmask_x, wmod_x, wb_x, is_w8, bit8_x,
/// pfx8_x, sfx8_x, mk8_x, ft_x, fl6_x, cond_t_x}`; `taint_ops::{clone_state, jv_x (join_val), eq_opnd, eq_gpr}`.
#[verifier::exec_allows_no_decreases_clause]
// SC-STUB: sc-ct-asm
pub fn post_ctl_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::Ctl, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    loop {}
}

} // verus!
