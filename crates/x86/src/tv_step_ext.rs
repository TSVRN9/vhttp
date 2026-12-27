//! `tv_step`'s second table: the forms whose operands may come from a region as well as the stack frame. ADC, SBB
//! (`tv_step_adc`), SHL, SHR, SAR (`tv_step_sh`), ROL, ROR (`tv_step_rot`), MUL (`tv_step_mul`), DIV (`tv_step_div`), SSE moves and logic (`tv_step_sse`), BT and
//! BTS (`tv_step_bt`), CMP and TEST of memory (`tv_step_cmp`), SHLD, SHRD (`tv_step_shd`), the double shifts and rotates by CL (`tv_step_shcl`), BSWAP (`tv_step_bsw`), and the ALU operations on memory of a region (`tv_step_rmw`). Any other form is refused.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::transfers;
use crate::tv_step::Go;
use crate::tv_step_adc::sym_adc;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::*;
use crate::tv_step_bsw::sym_bsw;
use crate::tv_step_bt::sym_bt;
use crate::tv_step_cmp::sym_cmp;
use crate::tv_step_mul::sym_mul;
use crate::tv_step_rmw::{sym_alu_rg, sym_setcc_rg, sym_un_rg};
use crate::tv_step_rot::sym_rot;
use crate::tv_step_sh::sym_shift;
use crate::tv_step_shd::sym_shd;
use crate::tv_step_src::*;
use crate::tv_step_sse::sym_sse;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Whether `sym_ext` steps the form; `tv_step` tries its own table for the others.
pub fn is_ext(i: &Instr) -> (r: bool) {
    match *i {
        Instr::Alu { op: Alu::Adc | Alu::Sbb, .. } | Instr::Sh { op: Shift::Shl | Shift::Shr | Shift::Sar | Shift::Rol | Shift::Ror, .. } => true,
        Instr::Alu { op: Alu::Cmp | Alu::Test, dst: Opnd::Mem(_), .. } => true,
        Instr::MulDiv { op: MulDiv::Mul | MulDiv::Div, .. } | Instr::Sse { .. } | Instr::Bit { .. } | Instr::Shd { .. } | Instr::Un { op: Unary::Bswap, .. } => true,
        _ => false,
    }
}

fn sym_ext_of(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, i: &Instr, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, *i, l as nat, vt, ev@),
{
    hide(done_x);
    hide(ms_in);
    match *i {
        Instr::Alu { op: Alu::Adc, w, dst, src } => sym_adc(a, stk, gs, fs, m, false, w, dst, src, l),
        Instr::Alu { op: Alu::Sbb, w, dst, src } => sym_adc(a, stk, gs, fs, m, true, w, dst, src, l),
        Instr::Sh { op: Shift::Rol, w: Width::W8, dst, count: Count::Cl } => crate::tv_step_shcl::sym_cl(a, stk, gs, fs, m, None, true, dst, l),
        Instr::Sh { op: Shift::Ror, w: Width::W8, dst, count: Count::Cl } => crate::tv_step_shcl::sym_cl(a, stk, gs, fs, m, None, false, dst, l),
        Instr::Shd { left, w: Width::W8, dst, src, count: Count::Cl } => crate::tv_step_shcl::sym_cl(a, stk, gs, fs, m, Some(src), left, dst, l),
        Instr::Alu { op: op @ (Alu::Cmp | Alu::Test), w, dst, src } => sym_cmp(a, stk, gs, fs, m, op, w, dst, src, l),
        Instr::Sh { op: op @ (Shift::Rol | Shift::Ror), w, dst, count } => sym_rot(a, stk, gs, fs, m, op, w, dst, count, l),
        Instr::Sh { op, w, dst, count } => sym_shift(a, stk, gs, fs, m, op, w, dst, count, l),
        Instr::Bit { op, w, dst, bit } => sym_bt(a, stk, gs, fs, m, op, w, dst, bit, l),
        Instr::Shd { left, w, dst, src, count } => sym_shd(a, stk, gs, fs, m, left, w, dst, src, count, l),
        Instr::Un { op: Unary::Bswap, w, dst } => sym_bsw(a, stk, gs, fs, m, w, dst, l),
        Instr::Alu { op, w, dst, src } => sym_alu_rg(a, stk, gs, fs, m, op, w, dst, src, l),
        Instr::Un { op, w, dst } => sym_un_rg(a, stk, gs, fs, m, op, w, dst, l),
        Instr::Cmov { c, w, dst, src } => crate::tv_step_cmov::sym_cmov_rg(a, stk, gs, fs, m, c, w, dst, src, l),
        Instr::Setcc { c, dst } => sym_setcc_rg(a, stk, gs, fs, m, c, dst, l),
        Instr::Sse { op, ps, dst, src, imm } => sym_sse(a, stk, gs, fs, m, op, ps, dst, src, imm, l),
        Instr::MulDiv { op: MulDiv::Mul, w, src } => sym_mul(a, stk, gs, fs, m, w, src, l),
        Instr::MulDiv { op: MulDiv::Div, w, src } => crate::tv_step_div::sym_div(a, stk, gs, fs, m, w, src, l),
        _ => None,
    }
}

/// The contract of `tv_step::sym_step`, for the forms of this table.
#[verifier::spinoff_prover]
pub fn sym_ext(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, ls@)
        },
{
    hide(eff_x);
    hide(transfers);
    hide(ms_in);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let pc = m.pc;
    let (vt, ev) = match sym_ext_of(a, stk, gs, fs, m, i, l) { Some(x) => x, None => return None };
    let ghost gvt = vt;
    let ghost gev = ev@;
    let mut ls: Vec<SL> = Vec::new();
    ls.push(SL::Pc(pc));
    if let Some(v) = vt {
        ls.push(SL::Vt(v));
    }
    let mut rest = ev;
    ls.append(&mut rest);
    proof {
        let head = match gvt { Some(v) => seq![SL::Pc(pc), SL::Vt(v)], None => seq![SL::Pc(pc)] };
        assert(ls@ =~= head + gev);
        assert(sls_in(a.ns@, ls@)) by {
            assert forall|k: int| 0 <= k < ls@.len() implies sl_in(a.ns@, #[trigger] ls@[k]) by {
                if k >= head.len() {
                    assert(ls@[k] == gev[k - head.len()]);
                } else if k == 1 {
                    assert(ids_in(a.ns@, gvt->Some_0@));
                }
            }
        }
        lemma_transfers_x(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, *i, l as nat, gvt, gev, ls@);
    }
    Some((Go::On, ls))
}

} // verus!
