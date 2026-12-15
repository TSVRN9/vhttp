//! Spec sanity witnesses for the judgement (plan Task B1 Step 1; no `requires`, so none verifies vacuously): the
//! fixture's secret `bt` feeds a `jae` that is refused, and a byte load indexed by a counter is accepted exactly when
//! the counter carries the slice-length bound.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::post_ctl;
#[cfg(verus_keep_ghost)]
use crate::judge_post::*;
#[cfg(verus_keep_ghost)]
use crate::seed::{Loc, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

pub open spec fn fixture_bt() -> Instr { Instr::Bit { op: BitOp::Bt, w: Width::W8, dst: Opnd::Reg(Gpr::R12), bit: Opnd::Reg(Gpr::Rax) } }

/// `movzbl (%rdi,%rcx,1), %eax`.
pub open spec fn movzbl() -> Instr {
    Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rax,
        src: Opnd::Mem(Mem { base: Some(Gpr::Rdi), index: Some(Gpr::Rcx), scale: 1, disp: 0, rip: false }) }
}

/// The fixture (38e02b07, `bt %rax,%r12; setb; ..; jae`): `bt` on a secret `r12` makes CF secret, and the `jae`
/// reading it has no successors (`rsp` public, as `post` demands of every entry).
proof fn witness_judge_bt(e: Env, a: AbsSt, pc: u64, t: u64)
    ensures
        wf(a) && gpr(a, Gpr::R12).sec == 0xff && gpr(a, Gpr::Rsp).sec == 0 ==> (post(e, fixture_bt(), pc, 4, a) matches Some(s) && s.len() == 1
            && s[0].1.flags[0] == FlagT::Sec && post(e, Instr::Jcc { c: Cond::Ae, t }, s[0].0, 6, s[0].1) is None),
{
    if wf(a) && gpr(a, Gpr::R12).sec == 0xff && gpr(a, Gpr::Rsp).sec == 0 {
        lemma_bt_post(e, a, pc);
        lemma_jae_none(e, bt_after(a), (pc + 4) as u64, t);
    }
}

/// The state after the fixture's `bt` from `a`.
spec fn bt_after(a: AbsSt) -> AbsSt {
    with_flags(AbsSt { cmp: None, ..a }, fl6(FlagT::Sec, FlagT::Undef, FlagT::Undef, a.flags[3], FlagT::Undef, FlagT::Undef))
}

#[verifier::spinoff_prover]
proof fn lemma_bt_post(e: Env, a: AbsSt, pc: u64)
    requires wf(a), gpr(a, Gpr::R12).sec == 0xff, gpr(a, Gpr::Rsp).sec == 0,
    ensures post(e, fixture_bt(), pc, 4, a) == Some(seq![((pc + 4) as u64, bt_after(a))]), wf(bt_after(a)),
{
    reveal(crate::judge_fact::fin);
    assert(0xffu8 & 0xffu8 != 0u8) by (compute_only);
    reveal(post_bit);
    let next = (pc + 4) as u64;
    let a0 = AbsSt { cmp: None, ..a };
    assert(rd(e, a0, Opnd::Reg(Gpr::R12), Width::W8, next) == Some(gpr(a, Gpr::R12)));
    assert(post_bit(e, a0, BitOp::Bt, Width::W8, Opnd::Reg(Gpr::R12), Opnd::Reg(Gpr::Rax), next) == Some(bt_after(a)));
    assert(post_data(e, fixture_bt(), next, a0) == Some(bt_after(a)));
}

#[verifier::spinoff_prover]
proof fn lemma_jae_none(e: Env, a1: AbsSt, pc: u64, t: u64)
    requires wf(a1), a1.flags[0] == FlagT::Sec,
    ensures post(e, Instr::Jcc { c: Cond::Ae, t }, pc, 6, a1) is None,
{
    reveal(post_ctl);
    assert(cond_t(a1.flags, Cond::Ae) == FlagT::Sec);
    assert(post_ctl(e, Instr::Jcc { c: Cond::Ae, t }, (pc + 6) as u64, a1) is None);
}

/// A byte load at `rdi + rcx`, `rdi` view 0's pointer (a slice: length in `rsi`) and `rcx` public: accepted when
/// `rcx < len_0` (the bound a `cmp rcx, rsi; jae` leaves), refused with no bound, and accepted again with no bound
/// once the facts give `rdi + rcx + 1 <= len_0` (`witness_judge_rel`).
proof fn witness_judge_bound(e: Env, a: AbsSt, pc: u64, lt: Option<(Sym, i64)>)
    ensures
        ({
            &&& wf(a) && gpr(a, Gpr::Rsp).sec == 0 && e.seed.views@.len() == 1 && e.seed.views@[0].len == ViewLen::At(Loc::Reg(Gpr::Rsi), 1)
            &&& gpr(a, Gpr::Rdi) == ptr_at(Region::View(0), 0) && a.lens == seq![(0i128, 0x8000_0000_0000i128)]
            &&& gpr(a, Gpr::Rcx) == num(0, Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt }) && a.rel.facts.len() == 0
        }) ==> {
            &&& lt == Some((Sym::ViewLen(0), 0i64)) ==> post(e, movzbl(), pc, 4, a) is Some
            &&& lt is None ==> post(e, movzbl(), pc, 4, a) is None
            &&& lt is None ==> post(e, movzbl(), pc, 4, crate::rel::with_rel(a, rel_rdi_rcx())) is Some
        },
{
    witness_judge_rel(e, crate::rel::with_rel(a, rel_rdi_rcx()), pc);
    assert(pfx8(0u8 | 0u8) & 0xffu8 == 0u8) by (compute_only);
    reveal(acc);
    reveal(span_len);
    reveal(span_rel);
    reveal(ea_base);
    reveal(ea_idx);
    reveal(add_range);
}

/// `rdi + rcx + 1 <= len_0`: the fact the relational rule reads (CT-ASM NUM §15.3).
pub open spec fn fact_rdi_rcx() -> crate::rel::Fact {
    crate::rel::Fact { t0: crate::rel::Term { v: crate::rel::Var::G(Gpr::Rdi), a: 1 }, t1: crate::rel::Term { v: crate::rel::Var::G(Gpr::Rcx), a: 1 },
        t2: crate::rel::Term { v: crate::rel::Var::L(0), a: -1i64 }, c: 1i128 }
}

/// The facts holding just `fact_rdi_rcx`.
pub open spec fn rel_rdi_rcx() -> crate::rel::NumRelS {
    crate::rel::NumRelS { facts: seq![fact_rdi_rcx()], cong: seq![] }
}

/// The same byte load with no bound on `rcx` and no length range is accepted when the facts give
/// `rdi + rcx + 1 <= len_0` (`span_rel`, CT-ASM NUM-R4); with no facts it is refused (`witness_judge_bound`).
proof fn witness_judge_rel(e: Env, a: AbsSt, pc: u64)
    ensures
        ({
            &&& wf(a) && gpr(a, Gpr::Rsp).sec == 0 && e.seed.views@.len() == 1 && e.seed.views@[0].len == ViewLen::At(Loc::Reg(Gpr::Rsi), 1)
            &&& gpr(a, Gpr::Rdi) == ptr_at(Region::View(0), 0) && a.lens == seq![(0i128, 0x8000_0000_0000i128)]
            &&& gpr(a, Gpr::Rcx) == num(0, Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None }) && a.rel.facts == seq![fact_rdi_rcx()]
        }) ==> post(e, movzbl(), pc, 4, a) is Some,
{
    assert(pfx8(0u8 | 0u8) & 0xffu8 == 0u8) by (compute_only);
    reveal(acc);
    reveal(span_len);
    reveal(span_rel);
    reveal(ea_base);
    reveal(ea_idx);
    let g = fact_rdi_rcx();
    assert(span_fact(e, Region::View(0), Gpr::Rdi, Some(Gpr::Rcx), 1, 1) == g);
    crate::span_rel_x::lemma_comb_self(g);
    if a.rel.facts == seq![g] {
        assert(a.rel.facts[0] == g);
        assert(crate::rel_ops::comb_ok(a.rel.facts[0], a.rel.facts[0], span_fact(e, Region::View(0), Gpr::Rdi, Some(Gpr::Rcx), 1, 1), 1, 0));
    }
}

} // verus!
