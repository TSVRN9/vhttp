//! One symbolic machine step (docs/x86/design.md §8): the per-instruction transfer contract. `sym_step` turns the
//! symbolic state before an instruction into the one after it, for every machine state it describes at once, and gives the
//! instruction's leaks as terms. `None` refuses the instruction, or the access, and claims nothing.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::leak::{data_operands, doit};
#[cfg(verus_keep_ghost)]
use crate::state::Leak;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr, step_instr};
use crate::tv_step_alu::*;
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
use crate::tv_step_ext::*;
use crate::tv_step_ctl::*;
use crate::tv_step_mov::*;
use crate::tv_step_rg::*;
use crate::tv_step_un::*;
use crate::tv_step_wr::sym_wr;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Where the instruction leads: on, at the new state's `pc`; to `t` if the 0/1 term `c` is 1, else to `f`, both image
/// offsets; or back to the caller, by the RET that pops the entry's return address.
pub enum Go { On, Br { c: usize, t: u64, f: u64 }, Ret }

/// The instruction decoded at image offset `o` as it is at `base + o`: direct branch targets move with the load base, the
/// rest is position-independent.
pub open spec fn rebased(base: u64, i: Instr) -> Instr {
    match i {
        Instr::Call { t: Target::Direct(t) } => Instr::Call { t: Target::Direct(wrap(base + t)) },
        Instr::Jmp { t: Target::Direct(t) } => Instr::Jmp { t: Target::Direct(wrap(base + t)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: wrap(base + t) },
        _ => i,
    }
}

pub open spec fn stepped(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, go: Go, s: MState) -> bool {
    &&& mrel(ns, q, lay, s0, m, s)
    &&& match go {
        Go::On => at_pc(lay, m.pc, s),
        Go::Br { c, t, f } => val(ns, q, c) <= 1 && at_pc(lay, if val(ns, q, c) == 1 { t } else { f }, s),
        Go::Ret => s.rip == lay.ret && s.gpr[4] == wrap(lay.rsp + 8),
    }
}

/// **The transfer contract** of one instruction `i`, `l` bytes long: from every machine state `m0` describes, the step
/// succeeds, leaks `ls`, and ends in one that `m1` and `go` describe. `gs` are the regions of the call's reference parameters, `fs` the facts of the path.
pub open spec fn transfers(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat, go: Go, ls: Seq<SL>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == gs && facts_ok(n0, q, fs) && #[trigger] msim(n0, q, lay, s0, m0, s) ==>
        (step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls) && stepped(n1, q, lay, s0, m1, go, s2))
}

/// The instruction's group, or `None` for a form refused.
fn sym_group(a: &mut Arena, stk: u64, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, vt, ev@),
{
    hide(eff);
    hide(kept);
    hide(ms_in);
    match *i {
        Instr::Alu { op, w, dst, src } => sym_alu(a, stk, m, op, w, dst, src, l),
        Instr::Mov { w, dst, src } => sym_mov(a, stk, m, w, dst, src, l),
        Instr::Movx { signed, w, src_w, dst, src } => sym_movx(a, stk, m, signed, w, src_w, dst, src, l),
        Instr::Lea { w, dst, m: mm } => sym_lea(a, stk, m, w, dst, mm, l),
        Instr::Jcc { c, t } => sym_jcc(a, stk, m, c, t, l),
        Instr::Jmp { t: Target::Direct(t) } => sym_jmp(a, stk, m, t, l),
        Instr::Ret => sym_ret(a, stk, m, l),
        Instr::Nop => sym_nop(a, stk, m, l),
        Instr::Push { src } => sym_push(a, stk, m, src, l),
        Instr::Pop { dst: Opnd::Reg(r) } => sym_pop(a, stk, m, r, l),
        Instr::Setcc { c, dst } => sym_setcc(a, stk, m, c, dst, l),
        Instr::Cmov { c, w, dst, src } => sym_cmov(a, stk, m, c, w, dst, src, l),
        Instr::Un { op, w, dst } => sym_un(a, stk, m, op, w, dst, l),
        Instr::Imul { w, dst, src, imm } => sym_imul(a, stk, m, w, dst, src, imm, l),
        _ => None,
    }
}

/// `stk` is the row's stack bound: slots stay within it.
pub fn sym_step(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, ls@)
        },
{
    hide(eff);
    hide(transfers);
    hide(ms_in);
    if m.pc > u64::MAX - l {
        return None;
    }
    if is_ext(i) || crate::tv_step_rmw::is_rmw(a, stk, m, i) { return sym_ext(a, stk, gs, fs, m, i, l); }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let pc = m.pc;
    // loads from outside the stack frame have their own proof, under the regions and facts
    let src = match *i { Instr::Mov { src, .. } | Instr::Movx { src, .. } | Instr::Alu { src, .. } => src, _ => Opnd::Imm(0) };
    proof { reveal(ms_in); }
    if off_stack(a, stk, m, src) {
        return sym_rg(a, stk, gs, fs, m, i, l);
    }
    let dst = match *i { Instr::Mov { dst, .. } => dst, _ => Opnd::Imm(0) };
    if off_stack(a, stk, m, dst) {
        return sym_wr(a, stk, gs, fs, m, i, l);
    }
    if let Instr::Jmp { t: Target::Ind(o) } = *i {
        return crate::tv_step_ro::sym_jmpi(a, stk, gs, fs, m, o, l);
    }
    if let Instr::Call { t } = *i { return crate::tv_step_call::sym_call(a, stk, gs, fs, m, t, l); }
    let out = sym_group(a, stk, m, i, l);
    let (go, vt, ev) = match out { Some(x) => x, None => return None };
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
        reveal(ms_in);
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
        lemma_transfers(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, *i, l as nat, go, gvt, gev, ls@);
    }
    Some((go, ls))
}

/// A group's effect, with `Pc` and the data operands before its events, is the transfer contract.
proof fn lemma_transfers(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat, go: Go, vt: Option<Vec<usize>>,
    ev: Seq<SL>, ls: Seq<SL>)
    requires
        eff(n0, m0, n1, m1, stk, i, l, go, vt, ev),
        ls == (match vt { Some(v) => seq![SL::Pc(m0.pc), SL::Vt(v)], None => seq![SL::Pc(m0.pc)] }) + ev,
    ensures transfers(gs, fs, n0, m0, n1, m1, stk, i, l, go, ls),
{
    hide(exec_instr);
    hide(data_operands);
    hide(doit);
    hide(mrel);
    hide(rebased);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && #[trigger] msim(n0, q, lay, s0, m0, s) implies
        (step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls)
            && stepped(n1, q, lay, s0, m1, go, s2)) by {
        assert(pre(n0, q, lay, s0, m0, stk, s));
        let i2 = rebased(lay.base, i);
        let s1 = at_rip(s, wrap(s.rip + l));
        let (s2, tr) = exec_instr(lay.fs, i2, s1)->Some_0;
        assert(q.vars[0] == lay.base) by { reveal(mrel); }
        let head: Seq<Leak> = if doit(i2) { seq![Leak::Pc(s.rip)] } else { seq![Leak::Pc(s.rip), Leak::Vt(data_operands(i2, s1))] };
        assert(step_instr(lay.fs, i2, l, s) == Some((s2, head + tr))) by {
            assert(seq![Leak::Pc(s.rip)] + Seq::<Leak>::empty() =~= seq![Leak::Pc(s.rip)]);
        }
        assert(sl_vals(n1, q, ls) =~= head + tr) by {
            if let Some(v) = vt {
                assert(Seq::new(v@.len(), |k: int| val(n1, q, v@[k])) =~= vals(n1, q, v@));
            }
        }
    }
}

} // verus!
