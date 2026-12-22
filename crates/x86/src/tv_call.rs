//! Calls to other rows (docs/x86/design.md §8). The MIR path has come to a call the machine makes too, and the machine to the callee's
//! address: `tv_callee` finds that the state enters the callee's row, whose claim says what the machine does until the return; the MIR run
//! goes on in the callers (`tv_mt::resume`) and the machine at the return address, under a valuation with the callee's results in it.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{lemma_le_same, Fix};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
use crate::state::{Leak, MState};
use crate::tv_callee::*;
use crate::tv_cut::*;
use crate::tv_kont::*;
use crate::tv_layout::Sh;
use crate::tv_leak::*;
use crate::tv_mode::RM;
use crate::tv_mt::*;
use crate::tv_mx::*;
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::value_rd;
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::mode_of;
#[cfg(verus_keep_ghost)]
use crate::tv_par::{wd_in, wd_rd};
use crate::tv_par::{x_sv, Wd};
use crate::tv_wrote::*;
use crate::tv_area::Pl;
#[cfg(verus_keep_ghost)]
use crate::tv_area::{lies, span, within};
#[cfg(verus_keep_ghost)]
use crate::tv_fits::{agree, lemma_fits};
use crate::tv_fits::fits_x;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::rel;
use ctcore::sem::{Event, Frame, Val};
use ctmir::interp_val::CVal;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::CallPolicy;
use vstd::prelude::*;

verus! {

/// The row that starts at `pc`, if it is the one the MIR path calls.
pub fn callee(cx: &Cx, c: &CL, pc: u64) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < cx.sigs@.len() && cx.sigs@[k as int].inst == c.j,
{
    let mut k: usize = 0;
    while k < cx.sigs.len()
        decreases cx.sigs@.len() - k,
    {
        if cx.sigs[k].sym == pc && cx.sigs[k].inst == c.j { return Some(k); }
        k += 1;
    }
    None
}

// ---- the valuation after the call ----

/// No term has the variable `v` or a later one.
pub open spec fn fresh(ns: Seq<Node>, v: usize) -> bool { V_CUT <= v <= usize::MAX - 16 && forall|i: int| 0 <= i < ns.len() ==> (#[trigger] ns[i] matches Node::Var(k) ==> k < v) }

pub fn fresh_var(a: &Arena) -> (r: Option<usize>)
    ensures r matches Some(v) ==> fresh(a.ns@, v),
{
    let mut v: usize = V_CUT;
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), v >= V_CUT, forall|i: int| 0 <= i < k ==> (#[trigger] a.ns@[i] matches Node::Var(j) ==> j < v),
        decreases a.ns@.len() - k,
    {
        if let Node::Var(j) = a.ns[k] { if j >= v { if j == usize::MAX { return None; } v = j + 1; } }
        k += 1;
    }
    if v <= usize::MAX - 16 { Some(v) } else { None }
}

/// `q` with the registers of `s2`, where the callee returned, as the variables from `v` on, then the words `w`, and the call's events and leaks.
pub open spec fn q_after(q: Rho, v: usize, s2: MState, t: Seq<Event>, ls: Seq<Leak>, w: Seq<u64>) -> Rho {
    let n = if q.vars.len() > v + 16 + w.len() { q.vars.len() } else { (v + 16 + w.len()) as nat };
    Rho { vars: Seq::new(n, |k: int| if v <= k < v + 16 { s2.gpr[k - v] } else if v + 16 <= k < v + 16 + w.len() { w[k - v - 16] } else if k < q.vars.len() { q.vars[k] } else { 0 }),
        cs: q.cs.insert(v, (t, ls)), ..q }
}

proof fn lemma_after_same(ns: Seq<Node>, q: Rho, v: usize, s2: MState, t: Seq<Event>, ls: Seq<Leak>, w: Seq<u64>)
    requires fresh(ns, v),
    ensures same(ns, q, q_after(q, v, s2, t, ls, w)),
{
}

/// What the callee left in the regions of `x`, in words.
pub open spec fn left_ws(sg: Sig, x: Site, s: MState, s2: MState) -> Seq<u64> { ws(sg.gs@, x.ps@, s, s2.mem, sg.gs@.len() as int) }

/// `s` with what it wrote there.
pub open spec fn left_st(sg: Sig, x: Site, s: MState, s2: MState) -> MState { st_all(sg.gs@, x.ps@, s, s2.mem, sg.gs@.len() as int) }

// ---- the state after the call ----

/// A register the callee need not keep.
pub open spec fn volatile(j: int) -> bool { j <= 2 || 6 <= j <= 11 }

/// `r0`: a term rax is known to be.
pub open spec fn regs_after(n0: Seq<Node>, m: MS, n1: Seq<Node>, g: Seq<usize>, v: usize, r0: Option<usize>) -> bool {
    &&& g.len() == 16 && forall|j: int| 0 <= j < 16 ==> #[trigger] g[j] < n1.len()
    &&& (r0 matches Some(t) ==> g[0] == t) && exists|i: int| 0 <= i < n1.len() && #[trigger] n1[i] == Node::Var(v)
    &&& forall|j: int| 0 <= j < 16 && volatile(j) && !(j == 0 && r0 is Some) ==> n1[#[trigger] g[j] as int] == Node::Var((v + j) as usize)
    &&& forall|j: int| 0 <= j < 16 && !volatile(j) && j != 4 ==> #[trigger] g[j] == m.g@[j]
    &&& forall|q: Rho| #[trigger] val(n1, q, g[4]) == wrap(val(n0, q, m.g@[4]) + 8)
}

/// `m2` is `m` after a return to `ra` from a call `off` below the caller's `rsp` at entry.
pub open spec fn returned(n0: Seq<Node>, m: MS, n1: Seq<Node>, m2: MS, off: u64, ra: u64, v: usize, r0: Option<usize>) -> bool {
    &&& regs_after(n0, m, n1, m2.g@, v, r0) && m2.pc == ra && m2.log@ == m.log@ && m2.x@.len() == 0
    &&& m2.fl.cf is None && m2.fl.zf is None && m2.fl.sf is None && m2.fl.of is None && m2.fl.lt is None
    &&& forall|i: int| 0 <= i < m2.stk@.len() ==> (#[trigger] m2.stk@[i]).off <= off && exists|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == m2.stk@[i]
}

fn regs_x(a: &mut Arena, stk: u64, m: &MS, v: usize, r0: Option<usize>) -> (g: Vec<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), v <= usize::MAX - 16, r0 matches Some(t) ==> old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), regs_after(old(a).ns@, *m, final(a).ns@, g@, v, r0),
{
    let ghost a0 = *a;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let up = bin_c(a, Op::Add, m.g[4], 8, crate::tv_step_opnd::FUEL);
    let ghost ab = *a;
    let w = intern(a, Node::Var(v));
    let ghost a1 = *a;
    proof { lemma_ext_trans(a0, ab, a1); lemma_ext(ab, a1); }
    let mut g: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, g@.len() == k, a.wf(), ext(a0, a1), ext(a1, *a), a1.has(up), ms_in(a0.ns@, stk, *m), v <= usize::MAX - 16, r0 matches Some(t) ==> a0.has(t), a1.has(w), a1.ns@[w as int] == Node::Var(v),
            k > 0 ==> (r0 matches Some(t) ==> g@[0] == t),
            forall|j: int| 0 <= j < k ==> #[trigger] g@[j] < a.ns@.len(),
            forall|j: int| 0 <= j < k && volatile(j) && !(j == 0 && r0 is Some) ==> a.ns@[#[trigger] g@[j] as int] == Node::Var((v + j) as usize),
            forall|j: int| 0 <= j < k && !volatile(j) && j != 4 ==> #[trigger] g@[j] == m.g@[j],
            k > 4 ==> g@[4] == up,
        decreases 16 - k,
    {
        let ghost a2 = *a;
        let t = if let (0, Some(t)) = (k, r0) { t } else if k <= 2 || (6 <= k && k <= 11) { intern(a, Node::Var(v + k)) } else if k == 4 { up } else { m.g[k] };
        proof {
            lemma_ext_trans(a1, a2, *a);
            assert(m.g@[k as int] < a0.ns@.len());
            assert forall|j: int| 0 <= j < k && volatile(j) && !(j == 0 && r0 is Some) implies a.ns@[#[trigger] g@[j] as int] == Node::Var((v + j) as usize) by { assert(a2.ns@[g@[j] as int] == a.ns@[g@[j] as int]); }
        }
        g.push(t);
        k += 1;
    }
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a1, *a); assert(a.ns@[w as int] == Node::Var(v)); }
    g
}

pub fn state_x(a: &mut Arena, stk: u64, m: &MS, x: &Site, v: usize, r0: Option<usize>) -> (r: MS)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), v <= usize::MAX - 16, r0 matches Some(t) ==> old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, r), returned(old(a).ns@, *m, final(a).ns@, r, x.off, x.ra, v, r0),
{
    let ghost a0 = *a;
    let g = regs_x(a, stk, m, v, r0);
    proof { lemma_ms_ext(a0, *a, stk, *m); }
    let mut s: Vec<Slot> = Vec::new();
    let mut k: usize = 0;
    while k < m.stk.len()
        invariant
            k <= m.stk@.len(), ms_in(a.ns@, stk, *m),
            forall|i: int| 0 <= i < s@.len() ==> slot_in(a.ns@, stk, #[trigger] s@[i]) && s@[i].off <= x.off && exists|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == s@[i],
        decreases m.stk@.len() - k,
    {
        let t = m.stk[k];
        if t.off <= x.off {
            proof { assert(m.stk@[k as int] == t && slot_in(a.ns@, stk, m.stk@[k as int])); }
            s.push(t);
        }
        k += 1;
    }
    let m2 = ms_clone(m, x.ra);
    MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: s, pc: x.ra, log: m2.log, x: Vec::new() }
}

/// The state with what the callee wrote: `mw` describes it, and it has the callee's memory but below the callee's `rsp`.
#[verifier::spinoff_prover]
proof fn lemma_put_at(cx: Cx, a: Arena, w: Arena, facts: Seq<Fact>, m: MS, mw: MS, sg: Sig, x: Site, v: usize, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s2: MState, t: Seq<Event>, ls: Seq<Leak>)
    requires
        ext(a, w), fresh(a.ns@, v), facts_in(a.ns@, facts), at(cx, a.ns@, facts, m, q, z, lay, s0, s), ms_in(a.ns@, cx.stk, m),
        all_placed(cx.gs@, cx.stk, x.off, a.ns@, m, sg.gs@, x.ps@), mw.pc == m.pc,
        wrote(cx.gs@, cx.stk, sg.gs@, x.ps@, v + 16, a.ns@, m, w.ns@, mw, sg.gs@.len() as int), vbase(sg.gs@, x.ps@, v + 16, sg.gs@.len() as int) <= usize::MAX,
        8 <= x.off <= cx.stk, x.off + sg.stk <= cx.stk, cx.stk <= lay.stk <= lay.rsp, same_off(sg.gs@, lay_of(sg, lay, s, x.off, x.ra), s, s2.mem),
    ensures ({
        let (q2, sp) = (q_after(q, v, s2, t, ls, left_ws(sg, x, s, s2)), left_st(sg, x, s, s2));
        &&& at(cx, w.ns@, facts, mw, q2, z, lay, s0, sp) && sp.gpr == s.gpr && same(a.ns@, q, q2)
        &&& all_words(sg.gs@, x.ps@, v + 16, q2, s, s2.mem, sg.gs@.len() as int)
        &&& forall|c: u64| !own(lay, c) || c >= lay.rsp - x.off ==> #[trigger] s2.mem[c] == sp.mem[c]
    }),
{
    hide(rgs_ok);
    hide(mrel);
    hide(same);
    hide(lies);
    hide(words_are);
    let (gs, ps, n) = (sg.gs@, x.ps@, sg.gs@.len() as int);
    let w0 = left_ws(sg, x, s, s2);
    let (q2, sp) = (q_after(q, v, s2, t, ls, w0), left_st(sg, x, s, s2));
    lemma_ws_len(gs, ps, s, s2.mem, v + 16, n);
    assert(has_ws(q2, v + 16, w0)) by { assert forall|i: int| 0 <= i < w0.len() implies rv(q2, (v + 16 + i) as usize) == #[trigger] w0[i] by {} }
    lemma_all_words(gs, ps, v + 16, q2, s, s2.mem, n);
    lemma_after_same(a.ns@, q, v, s2, t, ls, w0);
    lemma_same_at(cx, a, facts, m, q, q2, z, lay, s0, s);
    lemma_st_all(gs, ps, s, s2.mem, n);
    assert(rel(w.ns@, q2, lay, s0, mw, cx.stk, sp)) by { reveal(wrote); assert(rel(a.ns@, q2, lay, s0, m, cx.stk, s)); }
    lemma_facts_ext(a, w, facts);
    assert forall|c: u64| !own(lay, c) || c >= lay.rsp - x.off implies #[trigger] s2.mem[c] == sp.mem[c] by {
        assert(!own(lay_of(sg, lay, s, x.off, x.ra), c));
        assert forall|k: int| 0 <= k < n && (#[trigger] gs[k]).x implies lies(cx.gs@, cx.stk, x.off, gs[k], ps[k].x, lay, s0, s) && span(gs[k], s) == pz(ps[k]) && cx.stk <= lay.stk <= lay.rsp by {
            assert(at_place(cx.gs@, cx.stk, x.off, a.ns@, m, gs[k], ps[k]));
        }
        if xset(gs, s, c) {
            let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], s, c);
            assert(within(gs[k], s, c));
        }
        lemma_st_mem(cx.gs@, cx.stk, x.off, gs, ps, lay, s0, s, s2.mem, n, c);
    }
}

/// A state holds under every valuation that says the same of the terms there are.
#[verifier::spinoff_prover]
proof fn lemma_same_at(cx: Cx, a: Arena, facts: Seq<Fact>, m: MS, q: Rho, q2: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires at(cx, a.ns@, facts, m, q, z, lay, s0, s), same(a.ns@, q, q2), q2.gs == q.gs, ms_in(a.ns@, cx.stk, m), facts_in(a.ns@, facts),
    ensures at(cx, a.ns@, facts, m, q2, z, lay, s0, s),
{
    hide(rgs_ok);
    hide(le_bytes);
    let n0 = a.ns@;
    lemma_same_vals(n0, q, q2);
    lemma_same_facts(n0, q, q2, facts);
    assert forall|k: int| 0 <= k < V_CUT implies #[trigger] q2.vars[k] == q.vars[k] by { reveal(same); }
    assert(pin(q2, lay, s0)) by { assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == s0.gpr[i] by { assert(q.vars[V_GPR + i] == s0.gpr[i]); } }
    lemma_same_lmem(n0, q, q2, m.log@);
    assert(mem_now(n0, q2, lay, s0, m.log@, s));
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(n0, q2, #[trigger] m.g@[i]) by { assert(m.g@[i] < n0.len()); }
    assert forall|i: int| 0 <= i < m.stk@.len() implies le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(n0, q2, m.stk@[i].t) by { assert(slot_in(n0, cx.stk, m.stk@[i])); }
    assert forall|i: int| 0 <= i < m.x@.len() implies xm_ok(n0, q2, #[trigger] m.x@[i], s.xmm[i]) by { assert(xm_in(n0, m.x@[i]) && xm_ok(n0, q, m.x@[i], s.xmm[i])); }
    assert(fl_ok(n0, q2, m.fl, s.flags));
}

/// **After the return**: the machine is where `m2` says; `q2` knows what the callee left, and `sp` is the state of the CALL with it.
#[verifier::spinoff_prover]
proof fn lemma_back_at(cx: Cx, a: Arena, b: Arena, facts: Seq<Fact>, m: MS, m2: MS, sg: Sig, x: Site, v: usize, r0: Option<usize>, q2: Rho, z: Fix, lay: Layout, s0: MState, s: MState, sp: MState, fr: Frame, s2: MState)
    requires
        ext(a, b), facts_in(a.ns@, facts), at(cx, a.ns@, facts, m, q2, z, lay, s0, sp), ms_in(a.ns@, cx.stk, m), ms_in(b.ns@, cx.stk, m2),
        returned(a.ns@, m, b.ns@, m2, x.off, x.ra, v, r0), 8 <= x.off <= cx.stk, x.off + sg.stk <= cx.stk, s.gpr[4] == lay.rsp - x.off, cx.stk <= lay.stk <= lay.rsp,
        r0 matches Some(t) ==> t < a.ns@.len() && val(a.ns@, q2, t) == s2.gpr[0], v <= usize::MAX - 16,
        q2.vars.len() >= v + 16, forall|k: int| v <= k < v + 16 ==> #[trigger] q2.vars[k] == s2.gpr[k - v],
        sp.gpr == s.gpr, sp.mem.dom() == s.mem.dom(), sp.wr == s.wr, forall|c: u64| !own(lay, c) || c >= lay.rsp - x.off ==> #[trigger] s2.mem[c] == sp.mem[c],
        at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2),
    ensures at(cx, b.ns@, facts, m2, q2, z, lay, s0, s2),
{
    hide(fixed);
    hide(rgs_ok);
    hide(le_bytes);
    let (n0, n1) = (a.ns@, b.ns@);
    lemma_ext(a, b);
    lemma_facts_ext(a, b, facts);
    lemma_lmem_ext(a, b, q2, m.log@);
    assert(mem_now(n1, q2, lay, s0, m2.log@, s2));
    assert forall|i: int| 0 <= i < 16 implies s2.gpr[i] == val(n1, q2, #[trigger] m2.g@[i]) by {
        assert(m.g@[i] < n0.len() && sp.gpr[i] == val(n0, q2, m.g@[i]));
        if i == 0 && r0 is Some { lemma_ext_val(a, b, q2, r0->Some_0); }
        else if volatile(i) { assert(n1[m2.g@[i] as int] == Node::Var((v + i) as usize)); assert(q2.vars[v + i] == s2.gpr[i]); }
        else if i == 4 { assert(val(n1, q2, m2.g@[4]) == wrap(val(n0, q2, m.g@[4]) + 8)); }
        else { assert(m2.g@[i] == m.g@[i]); lemma_ext_val(a, b, q2, m.g@[i]); }
    }
    assert forall|i: int| 0 <= i < m2.stk@.len() implies le_bytes(s2.mem, (lay.rsp - (#[trigger] m2.stk@[i]).off) as u64, m2.stk@[i].n as nat) == val(n1, q2, m2.stk@[i].t) by {
        let j = choose|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == m2.stk@[i];
        let c = m.stk@[j];
        assert(slot_in(n0, cx.stk, c));
        let ad = (lay.rsp - c.off) as u64;
        assert forall|k: int| 0 <= k < c.n implies s2.mem[#[trigger] wrap(ad + k)] == sp.mem[wrap(ad + k)] by { assert(wrap(ad + k) == ad + k); }
        lemma_le_same(s2.mem, sp.mem, ad, c.n as nat);
    }
}

// ---- the MIR run ----

/// The callers read only the returned value of a callee's frame.
proof fn lemma_back_res(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, g: Frame, h: Frame, w: nat, fr: Frame, tr: Seq<Event>)
    requires ks.len() > 0, g.locals.len() > 0, h.locals.len() > 0, g.locals[0] == h.locals[0], back(m, cp, ks, g, w, fr, tr),
    ensures back(m, cp, ks, h, w, fr, tr),
{
    let (n, w2, g2, t, t2) = choose|n: nat, w2: nat, g2: Frame, t: Seq<Event>, t2: Seq<Event>| pw(n) + w2 <= w && tr == t + t2
        && #[trigger] popped(m, cp, ks.last(), g, n, g2, t) && #[trigger] mark(w2, t2) && back(m, cp, ks.drop_last(), g2, w2, fr, t2);
    assert(popped(m, cp, ks.last(), h, n, g2, t));
}

/// The bytes of the result in the terms `g0` and `g2` of rax and rdx.
pub open spec fn res_rd(at: RM, ns: Seq<Node>, q: Rho, g0: usize, g2: usize) -> spec_fn(int) -> u8 { value_rd(mode_of(at), val(ns, q, g0), val(ns, q, g2)) }

/// The frame the callee returns, as far as its callers read it: its one local is the result, the value rax and rdx (`g0`, `g2`) hold by the
/// shape, or the result area, whose bytes are `ar`.
pub open spec fn res_ok(rk: RK, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, ar: Wd) -> bool {
    &&& cg.locals@.len() == 1 && g0 < ns.len() && g2 < ns.len()
    &&& match rk.at {
        RM::Ignore => cg.locals@[0] == SV::C(CVal::Unit),
        RM::Area => ar matches Wd::Vars { z, .. } && forall|q: Rho, x: Val, rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, x, rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int) ==> x == sval(ns, q, cg.locals@[0]),
        _ => forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, ns, q, g0, g2), 0) ==> x == sval(ns, q, cg.locals@[0]),
    }
}

pub fn result(a: &mut Arena, rk: &RK, g0: usize, g2: usize, ar: Wd) -> (r: Option<SF>)
    requires old(a).wf(), old(a).has(g0), old(a).has(g2), wd_in(old(a).ns@, ar),
    ensures r matches Some(cg) ==> final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, cg) && res_ok(*rk, final(a).ns@, cg, g0, g2, ar),
{
    let ghost a0 = *a;
    let mut l: Vec<SV> = Vec::new();
    match rk.at {
        RM::Ignore => l.push(SV::C(CVal::Unit)),
        RM::Area => {
            let z = match ar { Wd::Vars { z, .. } => z, _ => return None };
            if !fits_x(&rk.sh, 0, z) { return None; }
            let v = match x_sv(a, &rk.sh, ar, 0) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho, x: Val, rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, x, rd, 0) && #[trigger] agree(rd, wd_rd(a.ns@, q, ar), z as int) implies x == sval(a.ns@, q, v) by {
                    lemma_fits(rk.sh, x, rd, wd_rd(a.ns@, q, ar), 0, z as int);
                }
            }
            l.push(v);
        },
        RM::One(n) => {
            if n > 8 { return None; }
            let z = konst(a, 0);
            let ghost a1 = *a;
            let w = Wd::Reg { p0: g0, n0: n, off1: n, p1: z };
            let v = match x_sv(a, &rk.sh, w, 0) { Some(v) => v, None => return None };
            proof {
                lemma_ext(a0, a1);
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, a.ns@, q, g0, g2), 0) implies x == sval(a.ns@, q, v) by {
                    lemma_ext_val(a1, *a, q, z);
                    assert(wd_rd(a.ns@, q, w) == res_rd(rk.at, a.ns@, q, g0, g2));
                }
            }
            l.push(v);
        },
        RM::Two(n, o, _) => {
            if n > o || o > 8 { return None; }
            let w = Wd::Reg { p0: g0, n0: n, off1: o, p1: g2 };
            let v = match x_sv(a, &rk.sh, w, 0) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, a.ns@, q, g0, g2), 0) implies x == sval(a.ns@, q, v) by {
                    assert(wd_rd(a.ns@, q, w) == res_rd(rk.at, a.ns@, q, g0, g2));
                }
            }
            l.push(v);
        },
    }
    proof { lemma_ext(a0, *a); }
    Some(SF { locals: l, slots: Vec::new() })
}

/// The result area's region, and its bytes as variables from `v` on; what the region's address is at the CALL.
pub open spec fn area_ok(rk: RK, gs: Seq<Rg>, ps: Seq<Pl>, v: int, g: Seq<usize>, ar: Wd, r0: Option<usize>) -> bool {
    match rk.at {
        RM::Area => exists|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == rk.slots && gs[k].p < g.len() && r0 == Some(g[gs[k].p as int])
            && (ar matches Wd::Vars { v: u, z } && u == vbase(gs, ps, v, k) && z == pz(ps[k])),
        _ => r0 is None,
    }
}

pub fn area_x(rk: &RK, gs: &Vec<Rg>, ps: &Vec<Pl>, v: usize, g: &Vec<usize>, Ghost(ns): Ghost<Seq<Node>>) -> (r: Option<(Wd, Option<usize>)>)
    requires ps@.len() == gs@.len(), vbase(gs@, ps@, v as int, gs@.len() as int) <= usize::MAX, forall|i: int| 0 <= i < g@.len() ==> #[trigger] g@[i] < ns.len(),
    ensures r matches Some((ar, r0)) ==> area_ok(*rk, gs@, ps@, v as int, g@, ar, r0) && wd_in(ns, ar) && (r0 matches Some(t) ==> t < ns.len()),
{
    match rk.at { RM::Area => {}, _ => return Some((Wd::Vars { v: 0, z: 0 }, None)) }
    let mut u = v;
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), ps@.len() == gs@.len(), rk.at is Area, u == vbase(gs@, ps@, v as int, k as int), forall|i: int| 0 <= i < g@.len() ==> #[trigger] g@[i] < ns.len(),
        decreases gs@.len() - k,
    {
        let z = match ps[k].z { Some(z) => if z <= AREA { z as usize } else { return None }, None => 0 };
        if u > usize::MAX - 0x1000 { return None; }
        if gs[k].x && gs[k].arg == rk.slots {
            if gs[k].p >= g.len() { return None; }
            let ar = Wd::Vars { v: u, z };
            let r0 = Some(g[gs[k].p]);
            proof { assert(gs@[k as int].x); assert(area_ok(*rk, gs@, ps@, v as int, g@, ar, r0)); }
            return Some((ar, r0));
        }
        if gs[k].x { u = u + (z + 7) / 8; }
        k += 1;
    }
    None
}

/// rax is the area's address, and the area's bytes are the variables'.
proof fn lemma_area(sg: Sig, x: Site, v: int, m: MS, ar: Wd, r0: Option<usize>, ns: Seq<Node>, q: Rho, fr: Frame, lay: Layout, s: MState, s2: MState)
    requires
        area_ok(sg.rk, sg.gs@, x.ps@, v, m.g@, ar, r0), args_ok(sg.gs@), at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2),
        all_words(sg.gs@, x.ps@, v, q, s, s2.mem, sg.gs@.len() as int), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> s.gpr[i] == val(ns, q, #[trigger] m.g@[i]),
    ensures
        r0 matches Some(t) ==> val(ns, q, t) == s2.gpr[0],
        sg.rk.at is Area ==> (ar matches Wd::Vars { z, .. } && exists|rd: spec_fn(int) -> u8| #[trigger] holds(sg.rk.sh, fr.locals[0], rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int)),
{
    if sg.rk.at is Area {
        let (gs, i) = (sg.gs@, sg.rk.slots as int);
        let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == sg.rk.slots && gs[k].p < m.g@.len() && r0 == Some(m.g@[gs[k].p as int])
            && (ar matches Wd::Vars { v: u, z } && u == vbase(gs, x.ps@, v, k) && z == pz(x.ps@[k]));
        let j = choose|j: int| 0 <= j < gs.len() && (#[trigger] gs[j]).arg == i;
        assert(gs[k].arg == i && gs[j].arg == i && gs[j].p == gs[k].p);
        let y = lay_of(sg, lay, s, x.off, x.ra);
        assert(y.ptrs[i] == words_of(gs, s, i));
        let p = s.gpr[gs[k].p as int];
        assert(y.ptrs[i][0] == p);
        assert(words_are(q, vbase(gs, x.ps@, v, k), p as int, pz(x.ps@[k]), s2.mem));
        let rd = mem_rd(s2.mem, p as int);
        assert(agree(rd, wd_rd(ns, q, ar), ar->Vars_z as int));
        assert(holds(sg.rk.sh, fr.locals[0], rd, 0));
    }
}

proof fn lemma_res(rk: RK, en: crate::tv_shape::Ends, gs: Seq<Rg>, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, ar: Wd, q: Rho, fr: Frame, y: Layout, s: MState, s2: MState)
    requires
        res_ok(rk, ns, cg, g0, g2, ar), at_ret(rk, en, gs, fr, y, s, s2), unit0(rk, fr), val(ns, q, g0) == s2.gpr[0], val(ns, q, g2) == s2.gpr[2],
        rk.at is Area ==> (ar matches Wd::Vars { z, .. } && exists|rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, fr.locals[0], rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int)),
    ensures fr.locals.len() > 0, sframe(ns, q, cg).locals.len() > 0, sframe(ns, q, cg).locals[0] == fr.locals[0],
{
    assert(sframe(ns, q, cg).locals[0] == sval(ns, q, cg.locals@[0]));
    if !(rk.at is Ignore) && !(rk.at is Area) { assert(holds(rk.sh, fr.locals[0], res_rd(rk.at, ns, q, g0, g2), 0)); }
}

// ---- the rule ----

pub ghost struct Did { pub n: nat, pub w2: nat, pub g: Frame, pub t: Seq<Event>, pub t2: Seq<Event>, pub s2: MState, pub ls: Seq<Leak>, pub nn: nat }

pub open spec fn did_call(cx: Cx, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s: MState, c: CL, k: usize, x: Site, r: Rem, d: Did) -> bool {
    let (m, cp, sg) = (*cx.x.m, cpol(*cx.x.pol), cx.sigs@[k as int]);
    let y = lay_of(sg, lay, s, x.off, x.ra);
    &&& d.w2 <= r.wt && r.tr == d.t + d.t2 && back(m, cp, kvs(m, ns, q, c.ks@), d.g, d.w2, r.fr, d.t2)
    &&& did_at(cx.gh@.ps, sg, k as nat, pb_at(cx, k as int), y, s, sframe(ns, q, c.cf).locals, d.g, d.t, zf(cx.gh@.img, z.e, y), d.s2, d.ls, d.nn)
}

/// The MIR run and the machine's, up to the return.
#[verifier::spinoff_prover]
proof fn lemma_called(cx: Cx, n0: Seq<Node>, m: MS, cf: SF, n1: Seq<Node>, q: Rho, z: Fix, lay: Layout, s: MState, c: CL, k: usize, x: Site, r: Rem) -> (d: Did)
    requires
        left_l(cx, n0, q, ML::Call(c), r), k < cx.sigs@.len(), cx.sigs@[k as int].inst == c.j, cf == c.cf, enters_at(cx, n0, m, cx.sigs@[k as int], cf, n1, x, q, lay, s),
    ensures did_call(cx, n0, q, z, lay, s, c, k, x, r, d),
{
    let (cr, cp, sg) = (*cx.x.m, cpol(*cx.x.pol), cx.sigs@[k as int]);
    let (ks, f) = (kvs(cr, n0, q, c.ks@), sframe(n0, q, c.cf));
    let y = lay_of(sg, lay, s, x.off, x.ra);
    let (n, w2, g, t, t2) = choose|n: nat, w2: nat, g: Frame, t: Seq<Event>, t2: Seq<Event>| pw(n) + w2 <= r.wt && r.tr == t + t2
        && #[trigger] mrun(cr, cp, c.j as nat, f, n, g, t) && #[trigger] mark(w2, t2) && back(cr, cp, ks, g, w2, r.fr, t2);
    assert(claim_x(cx, k as int, n));
    assert(did(cx.gh@.img, cx.gh@.ps, sg, k as nat, pb_at(cx, k as int), z.e, y, s, f.locals, g, t));
    let (s2, ls, nn) = choose|s2: MState, ls: Seq<Leak>, nn: nat| #[trigger] did_at(cx.gh@.ps, sg, k as nat, pb_at(cx, k as int), y, s, f.locals, g, t, zf(cx.gh@.img, z.e, y), s2, ls, nn);
    Did { n, w2, g, t, t2, s2, ls, nn }
}

/// The call node: the callee's variables are the terms `ids`, and it has a leakage function only if it is one of the rows before.
pub open spec fn node_ok_c(cx: Cx, ct: CT, k: usize, x: Site, v: usize) -> bool {
    ct.v == v && ct.j == k && ct.ids@ == x.ids@ && (ct.fl matches Some(fl) ==> pb_at(cx, k as int) && fl@ == cx.sigs@[k as int].cuts@[0].fl@)
}

/// Everything the rule built: `a1` has the callee's variables, `aw` the state `mw` of the CALL with what the callee wrote, `a2` the state after the call, `a3` the MIR run from there, `a4` the machine's.
pub ghost struct Built { pub a0: Arena, pub a1: Arena, pub aw: Arena, pub mw: MS, pub r0: Option<usize>, pub ar: Wd, pub a2: Arena, pub a3: Arena, pub a4: Arena, pub m2: MS, pub cg: SF, pub t: MT, pub w: Box<PT>, pub ct: CT, pub x: Site, pub v: usize, pub k: usize }

pub open spec fn built(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built) -> bool {
    let sg = cx.sigs@[b.k as int];
    &&& b.k < cx.sigs@.len() && sg.inst == c.j && c.ks@.len() > 0
    &&& ext(b.a0, b.a1) && ext(b.a1, b.aw) && ext(b.aw, b.a2) && ext(b.a2, b.a3) && ext(b.a3, b.a4) && facts_in(b.a0.ns@, facts) && ms_in(b.a0.ns@, cx.stk, m) && ks_in(b.a0.ns@, c.ks@)
    &&& enters_row(cx, b.a0.ns@, facts, m, sg, c.cf, b.a1.ns@, b.x) && ids_in(b.a1.ns@, b.x.ids@) && fresh(b.a1.ns@, b.v)
    &&& ms_in(b.a2.ns@, cx.stk, b.m2) && returned(b.aw.ns@, b.mw, b.a2.ns@, b.m2, b.x.off, b.x.ra, b.v, b.r0) && res_ok(sg.rk, b.a2.ns@, b.cg, b.m2.g@[0], b.m2.g@[2], b.ar)
    &&& wrote(cx.gs@, cx.stk, sg.gs@, b.x.ps@, b.v + 16, b.a0.ns@, m, b.aw.ns@, b.mw, sg.gs@.len() as int) && vbase(sg.gs@, b.x.ps@, b.v + 16, sg.gs@.len() as int) <= usize::MAX
    &&& ms_in(b.aw.ns@, cx.stk, b.mw) && b.mw.g@ == m.g@ && b.mw.pc == m.pc && area_ok(sg.rk, sg.gs@, b.x.ps@, b.v + 16, b.mw.g@, b.ar, b.r0) && (b.r0 matches Some(t) ==> t < b.aw.ns@.len())
    &&& back_right(*cx.x.m, *cx.x.pol, *cx.b, c.ks@, b.a2.ns@, facts, b.cg, b.a3.ns@, b.t)
    &&& att_right(cx, cuts, b.a3.ns@, facts, b.m2, b.t, b.a4.ns@, *b.w)
    &&& node_ok_c(cx, b.ct, b.k, b.x, b.v)
}

/// The state at the return, under `q2`.
#[verifier::spinoff_prover]
proof fn lemma_ret_at(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, d: Did)
    requires built(cx, cuts, facts, m, c, b), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), did_call(cx, b.a0.ns@, q, z, lay, s, c, b.k, b.x, r, d),
    ensures ({
        let sg = cx.sigs@[b.k as int];
        let q2 = q_after(q, b.v, d.s2, d.t, d.ls, left_ws(sg, b.x, s, d.s2));
        &&& same(b.a1.ns@, q, q2) && at(cx, b.a2.ns@, facts, b.m2, q2, z, lay, s0, d.s2)
        &&& sg.rk.at is Area ==> (b.ar matches Wd::Vars { z, .. } && exists|rd: spec_fn(int) -> u8| #[trigger] holds(sg.rk.sh, d.g.locals[0], rd, 0) && #[trigger] agree(rd, wd_rd(b.a2.ns@, q2, b.ar), z as int))
    }),
{
    let sg = cx.sigs@[b.k as int];
    let q2 = q_after(q, b.v, d.s2, d.t, d.ls, left_ws(cx.sigs@[b.k as int], b.x, s, d.s2));
    assert(enters_at(cx, b.a0.ns@, m, sg, c.cf, b.a1.ns@, b.x, q, lay, s));
    lemma_facts_ext(b.a0, b.a1, facts);
    lemma_facts_ext(b.a1, b.aw, facts);
    lemma_facts_ext(b.aw, b.a2, facts);
    lemma_after_same(b.a1.ns@, q, b.v, d.s2, d.t, d.ls, left_ws(sg, b.x, s, d.s2));
    let sp = left_st(sg, b.x, s, d.s2);
    let y = lay_of(sg, lay, s, b.x.off, b.x.ra);
    lemma_ext_trans(b.a0, b.a1, b.aw);
    assert(fresh(b.a0.ns@, b.v)) by { reveal(fresh); assert forall|i: int| 0 <= i < b.a0.ns@.len() implies (#[trigger] b.a0.ns@[i] matches Node::Var(k) ==> k < b.v) by { assert(b.a1.ns@[i] == b.a0.ns@[i]); } }
    assert(at_ret(sg.rk, sg.ends, sg.gs@, d.g, y, s, d.s2) && same_off(sg.gs@, y, s, d.s2.mem));
    lemma_put_at(cx, b.a0, b.aw, facts, m, b.mw, sg, b.x, b.v, q, z, lay, s0, s, d.s2, d.t, d.ls);
    assert(sp.mem.dom() == s.mem.dom() && sp.wr == s.wr && b.mw.g@.len() == 16 && forall|i: int| 0 <= i < 16 ==> s.gpr[i] == val(b.aw.ns@, q2, #[trigger] b.mw.g@[i])) by { reveal(at); }
    lemma_area(sg, b.x, b.v + 16, b.mw, b.ar, b.r0, b.aw.ns@, q2, d.g, lay, s, d.s2);
    assert(q2.vars.len() >= b.v + 16 && b.v <= usize::MAX - 16 && forall|k: int| b.v <= k < b.v + 16 ==> #[trigger] q2.vars[k] == d.s2.gpr[k - b.v]) by { reveal(q_after); reveal(fresh); }
    lemma_back_at(cx, b.aw, b.a2, facts, b.mw, b.m2, sg, b.x, b.v, b.r0, q2, z, lay, s0, s, sp, d.g, d.s2);
    if sg.rk.at is Area { assert(wd_rd(b.a2.ns@, q2, b.ar) == wd_rd(b.aw.ns@, q2, b.ar)); }
}

/// The run after the return, under `q2`.
#[verifier::spinoff_prover]
proof fn lemma_rest(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, d: Did)
    requires
        built(cx, cuts, facts, m, c, b), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), rows_ok(cx, r.wt), did_call(cx, b.a0.ns@, q, z, lay, s, c, b.k, b.x, r, d),
    ensures ({
        let q2 = q_after(q, b.v, d.s2, d.t, d.ls, left_ws(cx.sigs@[b.k as int], b.x, s, d.s2));
        same(b.a1.ns@, q, q2) && good(cx, cuts, b.a3.ns@, q2, b.a4.ns@, z, lay, s0, d.s2, Rem { wt: d.w2, fr: r.fr, tr: d.t2 }, *b.w)
    }),
{
    let sg = cx.sigs@[b.k as int];
    let q2 = q_after(q, b.v, d.s2, d.t, d.ls, left_ws(cx.sigs@[b.k as int], b.x, s, d.s2));
    let (cr, cp) = (*cx.x.m, cpol(*cx.x.pol));
    let r1 = Rem { wt: d.w2, fr: r.fr, tr: d.t2 };
    let y = lay_of(sg, lay, s, b.x.off, b.x.ra);
    lemma_ret_at(cx, cuts, facts, m, c, b, q, z, lay, s0, s, r, d);
    lemma_facts_ext(b.a0, b.a1, facts);
    lemma_facts_ext(b.a1, b.aw, facts);
    lemma_facts_ext(b.aw, b.a2, facts);
    lemma_at_ext(cx, b.a2, b.a3, facts, b.m2, q2, z, lay, s0, d.s2);
    assert(val(b.a2.ns@, q2, b.m2.g@[0]) == d.s2.gpr[0] && val(b.a2.ns@, q2, b.m2.g@[2]) == d.s2.gpr[2] && facts_ok(b.a2.ns@, q2, facts)) by { reveal(at); assert(b.m2.g@[0] < b.a2.ns@.len() && b.m2.g@[2] < b.a2.ns@.len()); }
    lemma_res(sg.rk, sg.ends, sg.gs@, b.a2.ns@, b.cg, b.m2.g@[0], b.m2.g@[2], b.ar, q2, d.g, y, s, d.s2);
    let ks = kvs(cr, b.a0.ns@, q, c.ks@);
    lemma_kvs_ext(cr, b.a0, b.a1, c.ks@);
    lemma_same_kvs(cr, b.a1.ns@, q, q2, c.ks@);
    lemma_ext_trans(b.a1, b.aw, b.a2);
    lemma_kvs_ext(cr, b.a1, b.a2, c.ks@);
    assert(kvs(cr, b.a2.ns@, q2, c.ks@) == ks);
    lemma_back_res(cr, cp, ks, d.g, sframe(b.a2.ns@, q2, b.cg), d.w2, r.fr, d.t2);
    assert(tdone(cr, cp, *cx.b, b.a3.ns@, q2, b.t, d.w2, r.fr, d.t2));
    assert(left_t(cx, b.a3.ns@, q2, b.t, r1));
}

#[verifier::spinoff_prover]
proof fn lemma_call_path(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem)
    requires built(cx, cuts, facts, m, c, b), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), left_l(cx, b.a0.ns@, q, ML::Call(c), r),
    ensures good(cx, cuts, b.a0.ns@, q, b.a4.ns@, z, lay, s0, s, r, PT::Call(b.ct, b.w)),
{
    let sg = cx.sigs@[b.k as int];
    let y = lay_of(sg, lay, s, b.x.off, b.x.ra);
    assert(enters_at(cx, b.a0.ns@, m, sg, c.cf, b.a1.ns@, b.x, q, lay, s));
    let d = lemma_called(cx, b.a0.ns@, m, c.cf, b.a1.ns@, q, z, lay, s, c, b.k, b.x, r);
    lemma_rest(cx, cuts, facts, m, c, b, q, z, lay, s0, s, r, d);
    let q2 = q_after(q, b.v, d.s2, d.t, d.ls, left_ws(cx.sigs@[b.k as int], b.x, s, d.s2));
    let r1 = Rem { wt: d.w2, fr: r.fr, tr: d.t2 };
    let (n3, n4) = (b.a3.ns@, b.a4.ns@);
    let q3 = choose|q3: Rho| #[trigger] same(n3, q2, q3) && ends(cx, cuts, n4, q3, z, lay, s0, d.s2, r1, *b.w);
    lemma_ext_trans(b.a1, b.aw, b.a2);
    lemma_ext_trans(b.a1, b.a2, b.a3);
    lemma_ext_trans(b.a0, b.a1, b.a3);
    lemma_ext_trans(b.a1, b.a3, b.a4);
    lemma_same_refl(b.a0.ns@, q);
    lemma_same_trans(b.a0, b.a1, q, q, q2);
    lemma_same_trans(b.a0, b.a3, q, q2, q3);
    lemma_same_trans(b.a1, b.a3, q, q2, q3);
    assert(q3.cs[b.v] == (d.t, d.ls)) by {
        let i = choose|i: int| 0 <= i < b.a2.ns@.len() && #[trigger] b.a2.ns@[i] == Node::Var(b.v);
        assert(b.a2.ns@[i] == Node::Var(b.v) && 0 <= i < b.a2.ns@.len()) by { reveal(returned); }
        assert(n3[i] == Node::Var(b.v));
    }
    assert(z.rsp0 == lay.rsp && z.ctx == crate::abi::ctx_of(cx.gh@.img, lay)) by { reveal(at); }
    lemma_gos_y(cx, z, lay, y, s, d);
    assert(valn(n4, q3, b.ct.ids@) == q0(sg.gs@, y, s, seq![]).vars) by {
        lemma_valn_ext(b.a1, b.a4, b.x.ids@);
        lemma_same_valn(b.a1.ns@, q, q3, b.x.ids@);
    }
    lemma_ends_call(cx, cuts, n4, q3, z, lay, s0, s, d.s2, d.nn, r, r1, b.ct, b.w);
}

/// The callee's run, as one of the caller's.
proof fn lemma_gos_y(cx: Cx, z: Fix, lay: Layout, y: Layout, s: MState, d: Did)
    requires gos(zf(cx.gh@.img, z.e, y), s, d.s2, d.ls, d.nn), y.base == lay.base, y.fs == lay.fs, y.rsp <= lay.rsp, z.rsp0 == lay.rsp, z.ctx == crate::abi::ctx_of(cx.gh@.img, lay),
    ensures gos(z, s, d.s2, d.ls, d.nn),
{
    lemma_gos_up(zf(cx.gh@.img, z.e, y), z, s, d.s2, d.ls, d.nn);
}

/// **The call rule.**
#[verifier::spinoff_prover]
pub fn mx_call(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, l: &ML, c: &CL, k: usize, fuel: u64) -> (r: Option<PT>)
    requires
        cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), ml_in(old(a).ns@, *l), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk), *l == ML::Call(*c),
        k < cx.sigs@.len(), cx.sigs@[k as int].inst == c.j,
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *l, final(a).ns@, w)
        },
    decreases fuel, 2int, MT::End(ML::Dead),
{
    let ghost (a0, f0) = (*a, facts@);
    if c.ks.len() == 0 { return None; }
    let sg = &cx.sigs[k];
    proof { assert(sig_in(cx.sigs@[k as int])); }
    let x = match enter_row(cx, sg, a, facts, m, &c.cf) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    let v = match fresh_var(a) { Some(v) => v, None => return None };
    proof { lemma_ms_ext(a0, a1, cx.stk, *m); assert(v <= usize::MAX - 16) by { reveal(fresh); } assert(ids_in(a1.ns@, x.ids@)) by { reveal(site_ok); } }
    if v > usize::MAX - 0x1000 { return None; }
    let mw = match put_all(a, &cx.gs, cx.stk, Ghost(x.off), m, &sg.gs, &x.ps, v + 16, Ghost(a0)) { Some(mw) => mw, None => return None };
    let ghost aw = *a;
    proof { assert(mw.g@.len() == 16 && forall|i: int| 0 <= i < mw.g@.len() ==> #[trigger] mw.g@[i] < aw.ns@.len()); }
    let (ar, r0) = match area_x(&sg.rk, &sg.gs, &x.ps, v + 16, &mw.g, Ghost(a.ns@)) { Some(p) => p, None => return None };
    let m2 = state_x(a, cx.stk, &mw, &x, v, r0);
    let ghost am = *a;
    proof { assert(m2.g@[0] < am.ns@.len() && m2.g@[2] < am.ns@.len()); }
    let cg = match result(a, &sg.rk, m2.g[0], m2.g[2], ar) { Some(x) => x, None => return None };
    let ghost a2 = *a;
    let ghost cgv = cg;
    proof {
        lemma_ms_ext(am, a2, cx.stk, m2);
        lemma_returned_ext(aw, am, a2, cx.stk, mw, m2, x.off, x.ra, v, r0);
        lemma_ext_trans(aw, am, a2);
        lemma_ext_trans(a1, aw, a2);
        lemma_ext_trans(a0, a1, a2);
        lemma_facts_ext(a0, a2, f0);
        lemma_kvs_ext(*cx.x.m, a0, a2, c.ks@);
        assert(ctmir::sem::inst_body(*cx.x.m, cx.bi as nat) == Some(*cx.b));
    }
    let t = match resume(cx.x, cx.bi, cx.b, cx.stops, &c.ks, a, facts, cg, crate::tv_seg::M_FUEL) { Some(t) => t, None => return None };
    let ghost a3 = *a;
    proof { lemma_ms_ext(a2, a3, cx.stk, m2); lemma_ext_trans(a0, a2, a3); lemma_facts_ext(a0, a3, f0); }
    let w = match crate::tv_seg::attach(cx, cuts, a, facts, &m2, &t, fuel) { Some(w) => w, None => return None };
    let fl = if k < cx.pbs.len() && cx.pbs[k] { Some(crate::tv_fun::vclone(&sg.cuts[0].fl)) } else { None };
    let w = Box::new(w);
    let ghost gx = x;
    let ct = CT { v, j: k, ids: x.ids, fl };
    proof {
        let b = Built { a0, a1, aw, mw, r0, ar, a2, a3, a4: *a, m2, cg: cgv, t, w, ct, x: gx, v, k };
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a1, a3, *a);
        assert(built(*cx, cuts@, f0, *m, *c, b));
        assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(*cx, a0.ns@, f0, *m, q, z, lay, s0, s) && #[trigger] left_l(*cx, a0.ns@, q, *l, r)
            implies good(*cx, cuts@, a0.ns@, q, a.ns@, z, lay, s0, s, r, PT::Call(ct, w)) by {
            lemma_call_path(*cx, cuts@, f0, *m, *c, b, q, z, lay, s0, s, r);
        }
    }
    Some(PT::Call(ct, w))
}

proof fn lemma_returned_ext(a: Arena, b: Arena, c: Arena, stk: u64, m: MS, m2: MS, off: u64, ra: u64, v: usize, r0: Option<usize>)
    requires returned(a.ns@, m, b.ns@, m2, off, ra, v, r0), ext(b, c),
    ensures returned(a.ns@, m, c.ns@, m2, off, ra, v, r0),
{
    lemma_ext(b, c);
    let i = choose|i: int| 0 <= i < b.ns@.len() && #[trigger] b.ns@[i] == Node::Var(v);
    assert(c.ns@[i] == Node::Var(v));
    assert forall|j: int| 0 <= j < 16 && volatile(j) && !(j == 0 && r0 is Some) implies c.ns@[#[trigger] m2.g@[j] as int] == Node::Var((v + j) as usize) by { assert(b.ns@[m2.g@[j] as int] == c.ns@[m2.g@[j] as int]); }
}

} // verus!
