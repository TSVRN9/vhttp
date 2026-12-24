//! **A callee that is one `ret`** (`__rust_no_alloc_shim_is_unstable_v2`, which the allocator's callers call and which has no body in MIR): the machine is back at its
//! return address one step later. The code is read from the image, for it is in no function of the table.
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_facts_ext, lemma_ms_ext, lemma_mrel_ext};
use crate::ef_die::fetch;
#[cfg(verus_keep_ghost)]
use crate::ef_die::{code_is, lemma_code_is};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
#[cfg(verus_keep_ghost)]
use crate::step::step_instr;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{after_ret, goes, pc1, Fix};
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_glue::Gl;
use crate::tv_mx::ms_clone;
use crate::tv_step_opnd::resolve;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use vstd::prelude::*;

verus! {

/// `m1` is `m` after a RET at `m.pc` to `ret`, the word in the slot `j` that `rsp` points at.
pub open spec fn back_to(ns: Seq<Node>, stk: u64, m: MS, m1: MS, j: int, n1: Seq<Node>) -> bool {
    &&& 0 <= j < m.stk@.len() && m.stk@[j].n == 8 && m.stk@[j].off <= stk
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.g@[4]) == wrap(q.vars[V_RSP as int] - m.stk@[j].off)
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.stk@[j].t) == wrap(q.vars[V_BASE as int] + m1.pc)
    &&& m1.g@.len() == 16 && forall|i: int| 0 <= i < 16 && i != 4 ==> #[trigger] m1.g@[i] == m.g@[i]
    &&& forall|q: Rho| #[trigger] val(n1, q, m1.g@[4]) == wrap(val(ns, q, m.g@[4]) + 8)
    &&& m1.fl == m.fl && m1.stk@ == m.stk@ && m1.log@ == m.log@ && m1.x@ == m.x@ && m1.hs@ == m.hs@
}

proof fn lemma_one(p: u64, l: nat)
    requires l <= 15, wrap(p + l) == wrap(p + 1),
    ensures l == 1,
{
    assert(l == 1) by (nonlinear_arith) requires l <= 15, (p + l) % 0x1_0000_0000_0000_0000 == (p + 1) % 0x1_0000_0000_0000_0000, 0 <= p < 0x1_0000_0000_0000_0000;
}

proof fn lemma_mapped(s: MState, at: u64)
    requires at + 8 <= u64::MAX, forall|a: u64| at <= a < at + 8 ==> #[trigger] s.mem.dom().contains(a),
    ensures mapped(s, at, 8),
{
    assert forall|i: int| 0 <= i < 8 implies s.mem.dom().contains(#[trigger] wrap(at + i)) by { assert(wrap(at + i) == at + i); }
}

/// A RET at a word on the stack that is mapped.
proof fn lemma_ret_goes(img: crate::elf::Image, z: Fix, s: MState, at: u64, d: u64, top: u64) -> (ev: Seq<Leak>)
    requires
        code_is(img, s.rip, Instr::Ret, 1), crate::elf::loaded(img, 0, s), z.ctx.code == crate::elf::code_of(img, 0), state_ok(s), s.gpr[4] == at, at == top - d, at + 8 <= u64::MAX, top <= z.rsp0, z.rsp0 + 8 <= u64::MAX,
        forall|a: u64| at <= a < at + 8 ==> #[trigger] s.mem.dom().contains(a),
    ensures goes(z, s, after_ret(s), ev, 1),
{
    hide(crate::elf::loaded);
    hide(step_instr);
    hide(dec);
    hide(mapped);
    lemma_code_is(img, z.ctx, s, Instr::Ret, 1);
    lemma_mapped(s, at);
    crate::mem_run::f_ret(z.ctx.fs, s, 1);
    let ev = pc1(s) + seq![Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)];
    assert(s.gpr[4] != wrap(z.rsp0 + 8));
    crate::tv_mx::lemma_step2(z, s, Instr::Ret, 1, after_ret(s), ev);
    ev
}

/// The word that `rsp` points at.
proof fn lemma_top(ns: Seq<Node>, q: Rho, stk: u64, lay: Layout, s0: MState, m: MS, j: int, s: MState) -> (at: u64)
    requires
        mrel(ns, q, lay, s0, m, s), ms_in(ns, stk, m), stk <= lay.stk, 0 <= j < m.stk@.len(), m.stk@[j].n == 8, val(ns, q, m.g@[4]) == wrap(q.vars[V_RSP as int] - m.stk@[j].off),
    ensures
        s.gpr[4] == at, s.gpr[4] == val(ns, q, m.g@[4]), at == lay.rsp - m.stk@[j].off, le_bytes(s.mem, at, 8) == val(ns, q, m.stk@[j].t), state_ok(s), q.vars.len() >= V_CUT, q.vars[V_BASE as int] == lay.base,
        forall|a: u64| at <= a < at + 8 ==> #[trigger] s.mem.dom().contains(a),
{
    let k = m.stk@[j];
    assert(slot_in(ns, stk, k));
    let at = (lay.rsp - k.off) as u64;
    assert(s.gpr[4] == val(ns, q, m.g@[4]));
    assert(wrap(lay.rsp - k.off) == at);
    at
}

proof fn lemma_room(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState)
    requires mrel(ns, q, lay, s0, m, s),
    ensures q.vars.len() >= V_CUT, lay.rsp + 8 <= u64::MAX,
{
}

/// The step.
proof fn lemma_back(z: Wk, f: nat, w: Side, we: We, a0: Arena, a1: Arena, m: MS, m1: MS, j: int, b: Bk, p: Pt) -> (r: (MState, Seq<Leak>))
    requires
        run_of(z, w, we), begun(tab(z.t), we, f, b), mac_ok(w, gl(z, f), a0.ns@, m, b, p), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), gl(z, f).up == 0, m.pc != OUT, m1.pc != OUT,
        code_is(*z.img, m.pc, Instr::Ret, 1), back_to(a0.ns@, gl(z, f).stk, m, m1, j, a1.ns@),
    ensures goes(b.z, p.s, r.0, r.1, 1), mac_ok(w, gl(z, f), a1.ns@, m1, b, Pt { s: r.0, ..p }),
{
    hide(mrel);
    hide(crate::elf::loaded);
    lemma_at_dead(z, f, w, we, a0.ns@, m, b, p);
    let (s, lay, k) = (p.s, b.lay, m.stk@[j]);
    lemma_room(a0.ns@, b.q, lay, b.s0, m, s);
    let at = lemma_top(a0.ns@, b.q, gl(z, f).stk, lay, b.s0, m, j, s);
    let ev = lemma_ret_goes(*z.img, b.z, s, at, k.off, lay.rsp);
    let s2 = after_ret(s);
    lemma_there(a0, a1, gl(z, f).stk, b.q, lay, b.s0, m, m1, s, s2);
    (s2, ev)
}

/// The state after it.
proof fn lemma_there(a0: Arena, a1: Arena, stk: u64, q: Rho, lay: Layout, s0: MState, m: MS, m1: MS, s: MState, s2: MState)
    requires
        mrel(a0.ns@, q, lay, s0, m, s), ms_in(a0.ns@, stk, m), ext(a0, a1), m1.g@.len() == 16, forall|i: int| 0 <= i < 16 && i != 4 ==> #[trigger] m1.g@[i] == m.g@[i],
        val(a1.ns@, q, m1.g@[4]) == wrap(s.gpr[4] + 8), m1.fl == m.fl && m1.stk@ == m.stk@ && m1.log@ == m.log@ && m1.x@ == m.x@ && m1.hs@ == m.hs@,
        s2 == (MState { rip: s2.rip, gpr: s.gpr.update(4, wrap(s.gpr[4] + 8)), ..s }),
    ensures mrel(a1.ns@, q, lay, s0, m1, s2),
{
    lemma_mrel_ext(a0, a1, stk, m, q, lay, s0, s);
    assert forall|i: int| 0 <= i < 16 implies s2.gpr[i] == val(a1.ns@, q, #[trigger] m1.g@[i]) by { if i != 4 { assert(s.gpr[i] == val(a1.ns@, q, m.g@[i])); } }
    lemma_lmem_ext(a0, a1, q, m.log@);
    assert(mem_now(a1.ns@, q, lay, s0, m1.log@, s2));
}

/// **The machine is at a RET in a callee, and goes on behind the call.**
pub proof fn thm_led_noop(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, m1: MS, j: int, st: SSt, h: Went)
    requires
        ext(a0, a1), facts_in(a0.ns@, f0), st_in(a0.ns@, st), ms_in(a0.ns@, gl(z, f).stk, m), gl(z, f).up == 0, m.pc != OUT, m1.pc != OUT,
        code_is(*z.img, m.pc, Instr::Ret, 1), back_to(a0.ns@, gl(z, f).stk, m, m1, j, a1.ns@),
        led(z, f, a1.ns@, f0, m1, st, Went { mach: true, ..h }),
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let (inv, hy, g, h1) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f), Went { mach: true, ..h });
        assert(runs(z, w, we, n));
        assert(seg(w, inv, hy, g, a1.ns@, f0, m1, st, h1));
        reveal(seg);
        lemma_facts_ext(a0, a1, f0);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(begun(tab(z.t), we, f, b));
            let (s2, ev) = lemma_back(z, f, w, we, a0, a1, m, m1, j, b, p);
            let p2 = Pt { s: s2, ..p };
            lemma_st_ext(a0, a1, cx_of(b, v), b.q, st, p.c);
            crate::ef_told::lemma_own_ext(a0, a1, v, p.ch.nu, b.q, st.obs@);
            assert(mir_ok(a1.ns@, st, b, v, p2));
            assert(goal(w, inv, p2, h1));
            crate::rt_more::lemma_leads_goes(w.z, b.z, p.s, p.k, s2, ev, 1);
            lemma_mach_step(w, inv, p, s2, ev, 1, h);
        }
    }
}

/// `k` if the term `t` is the image's base and `k` more.
fn from_base(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(c) ==> forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, t) == wrap(q.vars[V_BASE as int] + c),
{
    if let Node::Bin(Op::Add, x, y) = a.ns[t] {
        proof { lemma_node_bin(*a, t, Op::Add, x, y); }
        if let (Node::Var(V_BASE), Node::Const(c)) = (a.ns[x], a.ns[y]) {
            proof {
                assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == wrap(q.vars[V_BASE as int] + c) by {
                    assert(val(a.ns@, q, x) == q.vars[V_BASE as int] && val(a.ns@, q, y) == c);
                    reveal(op_val);
                }
            }
            return Some(c);
        }
    }
    None
}

/// The state after the RET at `m.pc`, if there is one and it is a callee's.
pub fn noop(img: &crate::elf::Image, g: &Gl, a: &mut Arena, m: &MS) -> (r: Option<(MS, Ghost<int>)>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((m1, j)) ==> g.up == 0 && ms_in(final(a).ns@, g.stk, m1) && code_is(*img, m.pc, Instr::Ret, 1) && back_to(old(a).ns@, g.stk, *m, m1, j@, final(a).ns@),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    if g.up != 0 || (m.pc >= g.sym && m.pc - g.sym < g.code.len() as u64) { return None; }
    let next = match fetch(img, m.pc) { Some((Instr::Ret, n)) => n, _ => return None };
    if next != crate::ef_die::add64(m.pc, 1) { return None; }
    proof {
        let l = choose|l: nat| #[trigger] code_is(*img, m.pc, Instr::Ret, l) && l <= 15 && next == wrap(m.pc + l);
        lemma_one(m.pc, l);
    }
    proof { assert(m.g@[4] < a.ns@.len()); }
    let sp = m.g[4];
    let d = 0u64.wrapping_sub(resolve(a, sp)?);
    let mut j: usize = 0;
    while j < m.stk.len()
        invariant *a == a0, a.wf(), ms_in(a.ns@, g.stk, *m), sp == m.g@[4], a.has(sp), g.up == 0, a0 == *old(a), code_is(*img, m.pc, Instr::Ret, 1),
            forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, sp) == wrap(q.vars[3] - d),
        decreases m.stk.len() - j,
    {
        let k = m.stk[j];
        proof { assert(slot_in(a.ns@, g.stk, m.stk@[j as int])); }
        if k.off == d && k.n == 8 {
            let pc = from_base(a, k.t)?;
            let up = bin_c(a, Op::Add, sp, 8, 4);
            let mut m1 = ms_clone(m, pc);
            proof { lemma_ms_ext(a0, *a, g.stk, *m); assert(m.g@.len() == 16); }
            m1.g.set(4, up);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, up) == wrap(val(a0.ns@, q, sp) + 8) by { reveal(op_val); }
                assert(back_to(a0.ns@, g.stk, *m, m1, j as int, a.ns@));
            }
            return Some((m1, Ghost(j as int)));
        }
        j += 1;
    }
    None
}

} // verus!
