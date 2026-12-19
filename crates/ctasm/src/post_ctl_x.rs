//! `post_x`'s Ctl group (PUSH, POP, CALL, JMP, Jcc, RET, UD2, NOP), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
use crate::elf::Image;
use crate::isa::*;
use crate::seed::Seed;
use crate::taint::*;
use crate::post_x::{clear_cmp_x, one_x};
use crate::post_xm::{gpr_x, ind_target_x, pop_x, push_x, rd_x, set_gpr_x, target_pc_x, wr_x};
use crate::post_xv::cond_t_x;
use crate::refine_ctl_x::refine_x;
use crate::taint_ops::clone_state;
use crate::v0_path_x::{decl_w_x, sym_at_x, term_n_x};
use crate::post_xv::wmask_x;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::post_x::{post_body, succ_v};
#[cfg(verus_keep_ghost)]
use crate::post_xm::opt_st;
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
pub fn post_ctl_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::Ctl, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    proof { reveal(post_ctl); }
    match i {
        Instr::Push { src } => {
            let a0 = clear_cmp_x(a);
            match rd_x(img, seed, depth, &a0, src, Width::W8, next) {
                Some(v) => one_x(next, push_x(img, seed, depth, a0, v, next)),
                None => None,
            }
        },
        Instr::Pop { dst } => {
            let a0 = clear_cmp_x(a);
            match pop_x(img, seed, depth, a0, next) {
                Some((v, a1)) => one_x(next, wr_x(img, seed, depth, a1, dst, Width::W8, v, next)),
                None => None,
            }
        },
        Instr::Call { t: Target::Direct(x) } => if sym_at_x(img, x, false) {
            let k = term_n_x(img, seed, x);
            if (k < 1 || gpr_x(a, Gpr::Rdi).sec == 0) && (k < 2 || gpr_x(a, Gpr::Rsi).sec == 0)
                && (k < 3 || gpr_x(a, Gpr::Rdx).sec == 0) && (k < 4 || gpr_x(a, Gpr::Rcx).sec == 0)
                && (k < 5 || gpr_x(a, Gpr::R8).sec == 0) && (k < 6 || gpr_x(a, Gpr::R9).sec == 0) {
                none_x()
            } else {
                None
            }
        } else {
            call_to_x(img, seed, depth, a, x, next, decl_w_x(img, x))
        },
        Instr::Call { t: Target::Ind(o) } => match ind_target_x(img, seed, depth, a, o, next) {
            Some(x) => call_to_x(img, seed, depth, a, x, next, None),
            None => None,
        },
        Instr::Jmp { t: Target::Direct(x) } => one_x(x, Some(clone_state(a))),
        Instr::Jmp { t: Target::Ind(o) } => match ind_target_x(img, seed, depth, a, o, next) {
            Some(x) => one_x(x, Some(clone_state(a))),
            None => None,
        },
        Instr::Jcc { c, t } => if matches!(cond_t_x(&a.flags, c), FlagT::Pub) { jcc_x(a, c, t, next) } else { None },
        Instr::Ret => ret_x(img, seed, depth, a, next),
        Instr::Nop => one_x(next, Some(clone_state(a))),
        _ => None,
    }
}

/// No successor.
fn none_x() -> (r: Option<Vec<(u64, AbsState)>>)
    ensures succ_v(r) == Some(Seq::<(u64, AbsSt)>::empty()),
{
    let v: Vec<(u64, AbsState)> = Vec::new();
    proof { assert(succ_v(Some(v))->Some_0 =~= Seq::<(u64, AbsSt)>::empty()); }
    Some(v)
}

/// `call_to`.
fn call_to_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, t: u64, next: u64, dw: Option<Width>) -> (r: Option<Vec<(u64, AbsState)>>)
    requires wf(a@), ranges_ok(a@),
    ensures succ_v(r) == call_to(env(*img, *seed, depth as nat), a@, t, next, dw),
{
    let a0 = clear_cmp_x(a);
    let ret = AbsVal { sec: 0, kind: Kind::Code(next), range: Range { lo: 0, hi: 0, lt: None } };
    assert(ret.range == rng(0, 0, None));
    match push_x(img, seed, depth, a0, ret, next) {
        Some(a1) => {
            let mut a2 = a1;
            if let Some(w) = dw {
                let rdi = gpr_x(&a2, Gpr::Rdi);
                set_gpr_x(&mut a2, Gpr::Rdi, AbsVal { sec: rdi.sec & !wmask_x(w), ..rdi });
            }
            one_x(t, Some(a2))
        },
        None => None,
    }
}

/// Both `jcc` edges, each refined.
fn jcc_x(a: &AbsState, c: Cond, t: u64, next: u64) -> (r: Option<Vec<(u64, AbsState)>>)
    requires wf(a@), ranges_ok(a@),
    ensures succ_v(r) == Some(seq![(t, refine(a@, c, true)), (next, refine(a@, c, false))]),
{
    let mut v: Vec<(u64, AbsState)> = Vec::new();
    v.push((t, refine_x(a, c, true)));
    v.push((next, refine_x(a, c, false)));
    proof { assert(succ_v(Some(v))->Some_0 =~= seq![(t, refine(a@, c, true)), (next, refine(a@, c, false))]); }
    Some(v)
}

/// `ret`: the root's return, or a public code address popped.
fn ret_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, next: u64) -> (r: Option<Vec<(u64, AbsState)>>)
    requires wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_ctl(env(*img, *seed, depth as nat), Instr::Ret, next, a@),
{
    proof { reveal(post_ctl); }
    let rsp = gpr_x(a, Gpr::Rsp);
    let a0 = clear_cmp_x(a);
    match pop_x(img, seed, depth, a0, next) {
        Some((v, a1)) => if v.sec == 0 && matches!(v.kind, Kind::RetAddr(0)) && rsp.sec == 0
            && matches!(rsp.kind, Kind::Ptr(Region::Stack)) && rsp.range.lo == 0 && rsp.range.hi == 0 {
            none_x()
        } else {
            match target_pc_x(v) { Some(x) => one_x(x, Some(a1)), None => None }
        },
        None => None,
    }
}

} // verus!
