//! What the groups of `tv_step` share: the relation without the instruction pointer, its transport to a longer arena,
//! and the group contract `eff`.
use crate::abi::Layout;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped, Go};
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `msim` without the instruction pointer, under the row's stack bound.
pub open spec fn rel(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState) -> bool {
    mrel(ns, q, lay, s0, m, s) && stk <= lay.stk
}

/// A state before the instruction.
pub open spec fn pre(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState) -> bool {
    msim(ns, q, lay, s0, m, s) && stk <= lay.stk
}

pub open spec fn vals(ns: Seq<Node>, q: Rho, xs: Seq<usize>) -> Seq<u64> { Seq::new(xs.len(), |i: int| val(ns, q, xs[i])) }

pub open spec fn ids_in(ns: Seq<Node>, xs: Seq<usize>) -> bool { forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] < ns.len() }

/// What a group gives: the access events `ev`, the data operands `vt` of a form outside Intel's list, and the state.
pub open spec fn eff(n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat, go: Go, vt: Option<Vec<usize>>,
    ev: Seq<SL>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(n0, q, lay, s0, m0, stk, s) ==> {
        let i2 = rebased(lay.base, i);
        let s1 = at_rip(s, wrap(s.rip + l));
        &&& exec_instr(lay.fs, i2, s1) matches Some((s2, tr)) && tr == sl_vals(n1, q, ev) && stepped(n1, q, lay, s0, m1, go, s2)
        &&& doit(i2) <==> vt is None
        &&& vt matches Some(v) ==> data_operands(i2, s1) == vals(n1, q, v@)
    }
}

/// What a group promises besides `eff`.
pub open spec fn kept(a0: Arena, a1: Arena, stk: u64, m1: MS, go: Go, vt: Option<Vec<usize>>, ev: Seq<SL>) -> bool {
    &&& a1.wf() && ext(a0, a1)
    &&& ms_in(a1.ns@, stk, m1) && sls_in(a1.ns@, ev)
    &&& vt matches Some(v) ==> ids_in(a1.ns@, v@)
    &&& go matches Go::Br { c, .. } ==> a1.has(c)
}

/// The relation holds over a longer arena too.
pub proof fn lemma_rel_ext(a: Arena, b: Arena, stk: u64, m: MS)
    requires ext(a, b), ms_in(a.ns@, stk, m),
    ensures
        ms_in(b.ns@, stk, m),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, m, stk, s) ==> rel(b.ns@, q, lay, s0, m, stk, s),
{
    assert forall|i: int| 0 <= i < 16 implies #[trigger] m.g@[i] < b.ns@.len() by {
        assert(m.g@[i] < a.ns@.len());
    }
    assert forall|i: int| 0 <= i < m.stk@.len() implies slot_in(b.ns@, stk, #[trigger] m.stk@[i]) by {
        assert(slot_in(a.ns@, stk, m.stk@[i]));
    }
    lemma_lmem_ext(a, b, rho0(), m.log@);
    assert forall|i: int| 0 <= i < m.x@.len() implies xm_in(b.ns@, #[trigger] m.x@[i]) by { assert(xm_in(a.ns@, m.x@[i])); }
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, m, stk, s) implies rel(b.ns@, q, lay, s0, m, stk, s) by {
        lemma_ext(a, b);
        assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(b.ns@, q, #[trigger] m.g@[i]) by {
            assert(a.has(m.g@[i]));
        }
        assert forall|i: int| 0 <= i < m.stk@.len() implies
            le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(b.ns@, q, m.stk@[i].t) by {
            assert(slot_in(a.ns@, stk, m.stk@[i]));
            assert(a.has(m.stk@[i].t));
        }
        lemma_lmem_ext(a, b, q, m.log@);
        assert forall|i: int| 0 <= i < m.x@.len() implies xm_ok(b.ns@, q, #[trigger] m.x@[i], s.xmm[i]) by {
            assert(xm_ok(a.ns@, q, m.x@[i], s.xmm[i]) && xm_in(a.ns@, m.x@[i]));
        }
        let (f, t) = (s.flags, m.fl);
        assert(fl1(a.ns@, q, t.cf, f.cf) && fl1(a.ns@, q, t.zf, f.zf) && fl1(a.ns@, q, t.sf, f.sf) && fl1(a.ns@, q, t.of, f.of));
        if t.cf is Some { assert(a.has(t.cf->Some_0)); }
        if t.zf is Some { assert(a.has(t.zf->Some_0)); }
        if t.sf is Some { assert(a.has(t.sf->Some_0)); }
        if t.of is Some { assert(a.has(t.of->Some_0)); }
        if t.lt is Some { assert(a.has(t.lt->Some_0)); }
    }
}

/// New flags.
pub proof fn lemma_set_flags(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, fl: SFl, f: Flags)
    requires rel(ns, q, lay, s0, m, stk, s), fl_ok(ns, q, fl, f),
    ensures rel(ns, q, lay, s0, MS { g: m.g, fl, stk: m.stk, pc: m.pc, log: m.log, x: m.x, hs: m.hs }, stk, MState { flags: f, ..s }),
{
    lemma_same_mem(ns, q, lay, s0, m, m, s, MState { flags: f, ..s });
}

/// The parts of `mrel` that read neither registers nor flags carry over to a state with the same memory.
pub proof fn lemma_same_mem(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, m1: MS, s: MState, s2: MState)
    requires s2.mem == s.mem, s2.wr == s.wr, s2.xmm == s.xmm, m1.log@ == m.log@, m1.x@ == m.x@,
    ensures
        mem_rel(lay, s0, s2) == mem_rel(lay, s0, s), mem_now(ns, q, lay, s0, m1.log@, s2) == mem_now(ns, q, lay, s0, m.log@, s),
        xms_ok(ns, q, m1.x@, s2) == xms_ok(ns, q, m.x@, s),
{
}

/// The registers written, the memory and the rest as they were.
pub proof fn lemma_set_regs(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, m1: MS, stk: u64, s: MState, s2: MState)
    requires
        rel(ns, q, lay, s0, m, stk, s),
        s2.gpr.len() == 16, s2.xmm == s.xmm, s2.mem == s.mem, s2.wr == s.wr, s2.df == s.df,
        m1.stk@ == m.stk@, m1.log@ == m.log@, m1.x@ == m.x@, m1.hs@ == m.hs@, fl_ok(ns, q, m1.fl, s2.flags),
        forall|i: int| 0 <= i < 16 ==> s2.gpr[i] == val(ns, q, #[trigger] m1.g@[i]),
    ensures rel(ns, q, lay, s0, m1, stk, s2),
{
    lemma_same_mem(ns, q, lay, s0, m, m1, s, s2);
}

} // verus!

verus! {

/// The offset after an instruction of `l` bytes at offset `pc`.
pub proof fn lemma_next(base: u64, pc: u64, l: nat)
    requires pc + l <= u64::MAX,
    ensures wrap(wrap(base + pc) + l) == wrap(base + (pc + l) as u64),
{
    crate::tv_step_opnd::lemma_add_wrap_l(base + pc, l as int);
}

/// The events of one read and one write.
pub fn evs(rd: Option<usize>, wr: Option<usize>, n: u8, Ghost(ns): Ghost<Seq<Node>>) -> (r: Vec<SL>)
    requires rd matches Some(a) ==> a < ns.len(), wr matches Some(a) ==> a < ns.len(),
    ensures
        sls_in(ns, r@),
        forall|m: Seq<Node>, q: Rho| #[trigger] sl_vals(m, q, r@)
            == crate::tv_step_opnd::rd_ev(m, q, rd, n) + crate::tv_step_opnd::wr_ev(m, q, wr, n),
{
    let mut v: Vec<SL> = Vec::new();
    if let Some(a) = rd {
        v.push(SL::Rd(a, n));
    }
    if let Some(a) = wr {
        v.push(SL::Wr(a, n));
    }
    proof {
        assert forall|m: Seq<Node>, q: Rho| #[trigger] sl_vals(m, q, v@)
            == crate::tv_step_opnd::rd_ev(m, q, rd, n) + crate::tv_step_opnd::wr_ev(m, q, wr, n) by {
            assert(sl_vals(m, q, v@) =~= crate::tv_step_opnd::rd_ev(m, q, rd, n) + crate::tv_step_opnd::wr_ev(m, q, wr, n));
        }
    }
    v
}

/// The events of two reads and one write.
pub fn evs2(rd: Option<usize>, rd2: Option<usize>, wr: Option<usize>, n: u8, Ghost(ns): Ghost<Seq<Node>>) -> (r: Vec<SL>)
    requires rd matches Some(a) ==> a < ns.len(), rd2 matches Some(a) ==> a < ns.len(), wr matches Some(a) ==> a < ns.len(),
    ensures
        sls_in(ns, r@),
        forall|m: Seq<Node>, q: Rho| #[trigger] sl_vals(m, q, r@) == crate::tv_step_opnd::rd_ev(m, q, rd, n)
            + crate::tv_step_opnd::rd_ev(m, q, rd2, n) + crate::tv_step_opnd::wr_ev(m, q, wr, n),
{
    let mut v: Vec<SL> = Vec::new();
    if let Some(a) = rd {
        v.push(SL::Rd(a, n));
    }
    if let Some(a) = rd2 {
        v.push(SL::Rd(a, n));
    }
    if let Some(a) = wr {
        v.push(SL::Wr(a, n));
    }
    proof {
        assert forall|m: Seq<Node>, q: Rho| #[trigger] sl_vals(m, q, v@) == crate::tv_step_opnd::rd_ev(m, q, rd, n)
            + crate::tv_step_opnd::rd_ev(m, q, rd2, n) + crate::tv_step_opnd::wr_ev(m, q, wr, n) by {
            assert(sl_vals(m, q, v@) =~= crate::tv_step_opnd::rd_ev(m, q, rd, n) + crate::tv_step_opnd::rd_ev(m, q, rd2, n)
                + crate::tv_step_opnd::wr_ev(m, q, wr, n));
        }
    }
    v
}

/// What is read fits its width.
pub proof fn lemma_read_bound(s: MState, o: Opnd, w: Width, next: u64)
    requires !(w is W16),
    ensures read_opnd(s, o, w, next) matches Some((v, _)) ==> v < wmod(w),
{
    if let Opnd::Mem(m) = o {
        let a = ea(s, m, next);
        crate::xops::lemma_le_bound(s.mem, a, width_bytes(w));
        crate::xops::lemma_wmod_pow2(w);
    }
}

/// The parts of `rel` a proof with `mrel` hidden reads.
pub proof fn lemma_rel_facts(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState)
    requires rel(ns, q, lay, s0, m, stk, s),
    ensures
        q.vars.len() >= V_CUT, q.vars[0] == lay.base, q.vars[3] == lay.rsp, stk <= lay.stk, state_ok(s), !s.df,
        mem_rel(lay, s0, s), mem_now(ns, q, lay, s0, m.log@, s), pin(q, lay, s0),
        forall|i: int| 0 <= i < 16 ==> s.gpr[i] == val(ns, q, #[trigger] m.g@[i]),
        forall|rip: u64| #[trigger] rel(ns, q, lay, s0, m, stk, MState { rip, ..s }),
{
    assert forall|rip: u64| #[trigger] rel(ns, q, lay, s0, m, stk, MState { rip, ..s }) by {
        lemma_same_mem(ns, q, lay, s0, m, m, s, MState { rip, ..s });
    }
}

pub proof fn lemma_pre_rel(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, rip: u64)
    requires pre(ns, q, lay, s0, m, stk, s),
    ensures rel(ns, q, lay, s0, m, stk, MState { rip, ..s }), s.rip == wrap(lay.base + m.pc),
{
    lemma_same_mem(ns, q, lay, s0, m, m, s, MState { rip, ..s });
}

/// `rel` does not read `m.pc`.
pub proof fn lemma_rel_pc(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, pc: u64)
    requires rel(ns, q, lay, s0, m, stk, s),
    ensures rel(ns, q, lay, s0, MS { g: m.g, fl: m.fl, stk: m.stk, pc, log: m.log, x: m.x, hs: m.hs }, stk, s),
{
}

} // verus!
