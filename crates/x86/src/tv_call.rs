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
use crate::tv_leak::*;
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
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::mode_of;
#[cfg(verus_keep_ghost)]
use crate::tv_par::wd_rd;
use crate::tv_par::{x_sv, Wd};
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

/// `q` with the registers of `s2`, where the callee returned, as the variables from `v` on, and the call's events and leaks.
pub open spec fn q_after(q: Rho, v: usize, s2: MState, t: Seq<Event>, ls: Seq<Leak>) -> Rho {
    let n = if q.vars.len() > v + 16 { q.vars.len() } else { (v + 16) as nat };
    Rho { vars: Seq::new(n, |k: int| if v <= k < v + 16 { s2.gpr[k - v] } else if k < q.vars.len() { q.vars[k] } else { 0 }), cs: q.cs.insert(v, (t, ls)), ..q }
}

proof fn lemma_after_same(ns: Seq<Node>, q: Rho, v: usize, s2: MState, t: Seq<Event>, ls: Seq<Leak>)
    requires fresh(ns, v),
    ensures same(ns, q, q_after(q, v, s2, t, ls)),
{
}

// ---- the state after the call ----

/// A register the callee need not keep.
pub open spec fn volatile(j: int) -> bool { j <= 2 || 6 <= j <= 11 }

pub open spec fn regs_after(n0: Seq<Node>, m: MS, n1: Seq<Node>, g: Seq<usize>, v: usize) -> bool {
    &&& g.len() == 16 && forall|j: int| 0 <= j < 16 ==> #[trigger] g[j] < n1.len()
    &&& forall|j: int| 0 <= j < 16 && volatile(j) ==> n1[#[trigger] g[j] as int] == Node::Var((v + j) as usize)
    &&& forall|j: int| 0 <= j < 16 && !volatile(j) && j != 4 ==> #[trigger] g[j] == m.g@[j]
    &&& forall|q: Rho| #[trigger] val(n1, q, g[4]) == wrap(val(n0, q, m.g@[4]) + 8)
}

/// `m2` is `m` after a return to `ra` from a call `off` below the caller's `rsp` at entry.
pub open spec fn returned(n0: Seq<Node>, m: MS, n1: Seq<Node>, m2: MS, off: u64, ra: u64, v: usize) -> bool {
    &&& regs_after(n0, m, n1, m2.g@, v) && m2.pc == ra && m2.log@ == m.log@ && m2.x@.len() == 0
    &&& m2.fl.cf is None && m2.fl.zf is None && m2.fl.sf is None && m2.fl.of is None && m2.fl.lt is None
    &&& forall|i: int| 0 <= i < m2.stk@.len() ==> (#[trigger] m2.stk@[i]).off <= off && exists|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == m2.stk@[i]
}

fn regs_x(a: &mut Arena, stk: u64, m: &MS, v: usize) -> (g: Vec<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), v <= usize::MAX - 16,
    ensures final(a).wf(), ext(*old(a), *final(a)), regs_after(old(a).ns@, *m, final(a).ns@, g@, v),
{
    let ghost a0 = *a;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let up = bin_c(a, Op::Add, m.g[4], 8, crate::tv_step_opnd::FUEL);
    let ghost a1 = *a;
    let mut g: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, g@.len() == k, a.wf(), ext(a0, a1), ext(a1, *a), a1.has(up), ms_in(a0.ns@, stk, *m), v <= usize::MAX - 16,
            forall|j: int| 0 <= j < k ==> #[trigger] g@[j] < a.ns@.len(),
            forall|j: int| 0 <= j < k && volatile(j) ==> a.ns@[#[trigger] g@[j] as int] == Node::Var((v + j) as usize),
            forall|j: int| 0 <= j < k && !volatile(j) && j != 4 ==> #[trigger] g@[j] == m.g@[j],
            k > 4 ==> g@[4] == up,
        decreases 16 - k,
    {
        let ghost a2 = *a;
        let t = if k <= 2 || (6 <= k && k <= 11) { intern(a, Node::Var(v + k)) } else if k == 4 { up } else { m.g[k] };
        proof {
            lemma_ext_trans(a1, a2, *a);
            assert(m.g@[k as int] < a0.ns@.len());
            assert forall|j: int| 0 <= j < k && volatile(j) implies a.ns@[#[trigger] g@[j] as int] == Node::Var((v + j) as usize) by { assert(a2.ns@[g@[j] as int] == a.ns@[g@[j] as int]); }
        }
        g.push(t);
        k += 1;
    }
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a1, *a); }
    g
}

pub fn state_x(a: &mut Arena, stk: u64, m: &MS, x: &Site, v: usize) -> (r: MS)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), v <= usize::MAX - 16,
    ensures final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, r), returned(old(a).ns@, *m, final(a).ns@, r, x.off, x.ra, v),
{
    let ghost a0 = *a;
    let g = regs_x(a, stk, m, v);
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

/// The bytes at and above the callee's `rsp`, and those off the caller's stack, are as before the call.
proof fn lemma_kept(sg: Sig, lay: Layout, s: MState, s2: MState, off: u64, ra: u64, a: u64)
    requires
        same_off(sg.gs@, lay_of(sg, lay, s, off, ra), s, s2.mem), forall|k: int| 0 <= k < sg.gs@.len() ==> !(#[trigger] sg.gs@[k]).x, off <= lay.rsp, off + sg.stk <= lay.stk,
        !own(lay, a) || a >= lay.rsp - off,
    ensures s2.mem[a] == s.mem[a],
{
    assert(!xset(sg.gs@, s, a));
    assert(!own(lay_of(sg, lay, s, off, ra), a));
}

/// **After the return**: the machine is where `m2` says, under the valuation that knows what the callee left.
#[verifier::spinoff_prover]
proof fn lemma_back_at(cx: Cx, a: Arena, b: Arena, facts: Seq<Fact>, m: MS, m2: MS, sg: Sig, cf: SF, x: Site, v: usize, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, fr: Frame, s2: MState, t: Seq<Event>, ls: Seq<Leak>)
    requires
        ext(a, b), fresh(a.ns@, v), facts_in(a.ns@, facts), at(cx, a.ns@, facts, m, q, z, lay, s0, s), ms_in(a.ns@, cx.stk, m), ms_in(b.ns@, cx.stk, m2),
        returned(a.ns@, m, b.ns@, m2, x.off, x.ra, v), 8 <= x.off <= cx.stk, x.off + sg.stk <= cx.stk, s.gpr[4] == lay.rsp - x.off, cx.stk <= lay.stk <= lay.rsp,
        forall|k: int| 0 <= k < sg.gs@.len() ==> !(#[trigger] sg.gs@[k]).x,
        at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2),
    ensures at(cx, b.ns@, facts, m2, q_after(q, v, s2, t, ls), z, lay, s0, s2), same(a.ns@, q, q_after(q, v, s2, t, ls)),
{
    hide(fixed);
    hide(rgs_ok);
    hide(le_bytes);
    hide(q_after);
    hide(same);
    let q2 = q_after(q, v, s2, t, ls);
    let (n0, n1) = (a.ns@, b.ns@);
    assert(q2.gs == q.gs && q2.mem == q.mem && q2.vals == q.vals && q2.vars.len() >= v + 16) by { reveal(q_after); }
    assert forall|k: int| v <= k < v + 16 implies #[trigger] q2.vars[k] == s2.gpr[k - v] by { reveal(q_after); }
    lemma_after_same(n0, q, v, s2, t, ls);
    lemma_same_vals(n0, q, q2);
    lemma_ext(a, b);
    lemma_facts_ext(a, b, facts);
    lemma_same_facts(n0, q, q2, facts);
    assert(facts_ok(n1, q2, facts));
    assert(fixed(cx, q2, z, lay, s0)) by { reveal(fixed); }
    assert forall|k: int| 0 <= k < V_CUT implies #[trigger] q2.vars[k] == q.vars[k] by { reveal(same); }
    assert(pin(q2, lay, s0)) by { assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == s0.gpr[i] by { assert(q.vars[V_GPR + i] == s0.gpr[i]); } }
    assert forall|c: u64| !own(lay, c) || c >= lay.rsp - x.off implies #[trigger] s2.mem[c] == s.mem[c] by { lemma_kept(sg, lay, s, s2, x.off, x.ra, c); }
    assert(lmem(n1, q2, m2.log@) == lmem(n0, q, m.log@)) by { lemma_same_lmem(n0, q, q2, m.log@); lemma_lmem_ext(a, b, q2, m.log@); }
    assert(mem_now(n1, q2, lay, s0, m2.log@, s2));
    assert forall|i: int| 0 <= i < 16 implies s2.gpr[i] == val(n1, q2, #[trigger] m2.g@[i]) by {
        assert(m.g@[i] < n0.len() && s.gpr[i] == val(n0, q, m.g@[i]));
        if volatile(i) { assert(n1[m2.g@[i] as int] == Node::Var((v + i) as usize)); assert(q2.vars[v + i] == s2.gpr[i]); }
        else if i == 4 { assert(val(n1, q2, m2.g@[4]) == wrap(val(n0, q2, m.g@[4]) + 8)); }
        else { assert(m2.g@[i] == m.g@[i]); }
    }
    assert forall|i: int| 0 <= i < m2.stk@.len() implies le_bytes(s2.mem, (lay.rsp - (#[trigger] m2.stk@[i]).off) as u64, m2.stk@[i].n as nat) == val(n1, q2, m2.stk@[i].t) by {
        let j = choose|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == m2.stk@[i];
        let c = m.stk@[j];
        assert(slot_in(n0, cx.stk, c));
        let ad = (lay.rsp - c.off) as u64;
        assert forall|k: int| 0 <= k < c.n implies s2.mem[#[trigger] wrap(ad + k)] == s.mem[wrap(ad + k)] by { assert(wrap(ad + k) == ad + k); }
        lemma_le_same(s2.mem, s.mem, ad, c.n as nat);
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

/// The frame the callee returns, as far as its callers read it: its one local is the result, the value rax and rdx (`g0`, `g2`) hold by the shape.
pub open spec fn res_ok(rk: RK, ns: Seq<Node>, cg: SF, g0: usize, g2: usize) -> bool {
    &&& cg.locals@.len() == 1 && g0 < ns.len() && g2 < ns.len()
    &&& match rk.at {
        RM::Ignore => cg.locals@[0] == SV::C(CVal::Unit),
        RM::Area => false,
        _ => forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, ns, q, g0, g2), 0) ==> x == sval(ns, q, cg.locals@[0]),
    }
}

pub fn result(a: &mut Arena, rk: &RK, g0: usize, g2: usize) -> (r: Option<SF>)
    requires old(a).wf(), old(a).has(g0), old(a).has(g2),
    ensures r matches Some(cg) ==> final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, cg) && res_ok(*rk, final(a).ns@, cg, g0, g2),
{
    let ghost a0 = *a;
    let mut l: Vec<SV> = Vec::new();
    match rk.at {
        RM::Ignore => l.push(SV::C(CVal::Unit)),
        RM::Area => return None,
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

proof fn lemma_res(rk: RK, en: crate::tv_shape::Ends, gs: Seq<Rg>, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, q: Rho, fr: Frame, y: Layout, s: MState, s2: MState)
    requires res_ok(rk, ns, cg, g0, g2), at_ret(rk, en, gs, fr, y, s, s2), unit0(rk, fr), val(ns, q, g0) == s2.gpr[0], val(ns, q, g2) == s2.gpr[2],
    ensures fr.locals.len() > 0, sframe(ns, q, cg).locals.len() > 0, sframe(ns, q, cg).locals[0] == fr.locals[0],
{
    assert(sframe(ns, q, cg).locals[0] == sval(ns, q, cg.locals@[0]));
    if !(rk.at is Ignore) { assert(holds(rk.sh, fr.locals[0], res_rd(rk.at, ns, q, g0, g2), 0)); }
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

/// Everything the rule built: `a1` has the callee's variables, `a2` the state after the call, `a3` the MIR run from there, `a4` the machine's.
pub ghost struct Built { pub a0: Arena, pub a1: Arena, pub a2: Arena, pub a3: Arena, pub a4: Arena, pub m2: MS, pub cg: SF, pub t: MT, pub w: Box<PT>, pub ct: CT, pub x: Site, pub v: usize, pub k: usize }

pub open spec fn built(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built) -> bool {
    let sg = cx.sigs@[b.k as int];
    &&& b.k < cx.sigs@.len() && sg.inst == c.j && c.ks@.len() > 0
    &&& ext(b.a0, b.a1) && ext(b.a1, b.a2) && ext(b.a2, b.a3) && ext(b.a3, b.a4) && facts_in(b.a0.ns@, facts) && ms_in(b.a0.ns@, cx.stk, m) && ks_in(b.a0.ns@, c.ks@)
    &&& enters_row(cx, b.a0.ns@, facts, m, sg, c.cf, b.a1.ns@, b.x) && ids_in(b.a1.ns@, b.x.ids@) && fresh(b.a1.ns@, b.v)
    &&& ms_in(b.a2.ns@, cx.stk, b.m2) && returned(b.a1.ns@, m, b.a2.ns@, b.m2, b.x.off, b.x.ra, b.v) && res_ok(sg.rk, b.a2.ns@, b.cg, b.m2.g@[0], b.m2.g@[2])
    &&& back_right(*cx.x.m, *cx.x.pol, *cx.b, c.ks@, b.a2.ns@, facts, b.cg, b.a3.ns@, b.t)
    &&& att_right(cx, cuts, b.a3.ns@, facts, b.m2, b.t, b.a4.ns@, *b.w)
    &&& node_ok_c(cx, b.ct, b.k, b.x, b.v)
}

/// The run after the return, under `q2`.
#[verifier::spinoff_prover]
proof fn lemma_rest(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, c: CL, b: Built, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, d: Did)
    requires
        built(cx, cuts, facts, m, c, b), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), rows_ok(cx, r.wt), did_call(cx, b.a0.ns@, q, z, lay, s, c, b.k, b.x, r, d),
    ensures ({
        let q2 = q_after(q, b.v, d.s2, d.t, d.ls);
        same(b.a1.ns@, q, q2) && good(cx, cuts, b.a3.ns@, q2, b.a4.ns@, z, lay, s0, d.s2, Rem { wt: d.w2, fr: r.fr, tr: d.t2 }, *b.w)
    }),
{
    let sg = cx.sigs@[b.k as int];
    let q2 = q_after(q, b.v, d.s2, d.t, d.ls);
    let (cr, cp) = (*cx.x.m, cpol(*cx.x.pol));
    let r1 = Rem { wt: d.w2, fr: r.fr, tr: d.t2 };
    assert(enters_at(cx, b.a0.ns@, m, sg, c.cf, b.a1.ns@, b.x, q, lay, s));
    lemma_at_ext(cx, b.a0, b.a1, facts, m, q, z, lay, s0, s);
    lemma_facts_ext(b.a0, b.a1, facts);
    lemma_facts_ext(b.a1, b.a2, facts);
    lemma_ms_ext(b.a0, b.a1, cx.stk, m);
    lemma_back_at(cx, b.a1, b.a2, facts, m, b.m2, sg, c.cf, b.x, b.v, q, z, lay, s0, s, d.g, d.s2, d.t, d.ls);
    lemma_at_ext(cx, b.a2, b.a3, facts, b.m2, q2, z, lay, s0, d.s2);
    assert(val(b.a2.ns@, q2, b.m2.g@[0]) == d.s2.gpr[0] && val(b.a2.ns@, q2, b.m2.g@[2]) == d.s2.gpr[2] && facts_ok(b.a2.ns@, q2, facts)) by { reveal(at); assert(b.m2.g@[0] < b.a2.ns@.len() && b.m2.g@[2] < b.a2.ns@.len()); }
    lemma_res(sg.rk, sg.ends, sg.gs@, b.a2.ns@, b.cg, b.m2.g@[0], b.m2.g@[2], q2, d.g, lay_of(sg, lay, s, b.x.off, b.x.ra), s, d.s2);
    let ks = kvs(cr, b.a0.ns@, q, c.ks@);
    lemma_kvs_ext(cr, b.a0, b.a1, c.ks@);
    lemma_same_kvs(cr, b.a1.ns@, q, q2, c.ks@);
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
    let q2 = q_after(q, b.v, d.s2, d.t, d.ls);
    let r1 = Rem { wt: d.w2, fr: r.fr, tr: d.t2 };
    let (n3, n4) = (b.a3.ns@, b.a4.ns@);
    let q3 = choose|q3: Rho| #[trigger] same(n3, q2, q3) && ends(cx, cuts, n4, q3, z, lay, s0, d.s2, r1, *b.w);
    lemma_ext_trans(b.a1, b.a2, b.a3);
    lemma_ext_trans(b.a0, b.a1, b.a3);
    lemma_ext_trans(b.a1, b.a3, b.a4);
    lemma_same_refl(b.a0.ns@, q);
    lemma_same_trans(b.a0, b.a1, q, q, q2);
    lemma_same_trans(b.a0, b.a3, q, q2, q3);
    lemma_same_trans(b.a1, b.a3, q, q2, q3);
    assert(q3.cs[b.v] == (d.t, d.ls)) by {
        let i = b.m2.g@[0] as int;
        assert(volatile(0));
        assert(b.a2.ns@[i] == Node::Var(b.v) && i < b.a2.ns@.len()) by { reveal(returned); }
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
    let m2 = state_x(a, cx.stk, m, &x, v);
    let ghost am = *a;
    proof { assert(m2.g@[0] < am.ns@.len() && m2.g@[2] < am.ns@.len()); }
    let cg = match result(a, &sg.rk, m2.g[0], m2.g[2]) { Some(x) => x, None => return None };
    let ghost a2 = *a;
    let ghost cgv = cg;
    proof {
        lemma_ms_ext(am, a2, cx.stk, m2);
        lemma_returned_ext(a1, am, a2, cx.stk, *m, m2, x.off, x.ra, v);
        lemma_ext_trans(a1, am, a2);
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
        let b = Built { a0, a1, a2, a3, a4: *a, m2, cg: cgv, t, w, ct, x: gx, v, k };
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

proof fn lemma_returned_ext(a: Arena, b: Arena, c: Arena, stk: u64, m: MS, m2: MS, off: u64, ra: u64, v: usize)
    requires returned(a.ns@, m, b.ns@, m2, off, ra, v), ext(b, c),
    ensures returned(a.ns@, m, c.ns@, m2, off, ra, v),
{
    lemma_ext(b, c);
    assert forall|j: int| 0 <= j < 16 && volatile(j) implies c.ns@[#[trigger] m2.g@[j] as int] == Node::Var((v + j) as usize) by { assert(b.ns@[m2.g@[j] as int] == c.ns@[m2.g@[j] as int]); }
}

} // verus!
