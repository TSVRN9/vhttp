//! The machine side of a segment (docs/x86/design.md §8): from a symbolic state, under the facts of a MIR path, runs the
//! code symbolically until it returns or reaches a cut at the block where the MIR path ended, and gives the leaks on the
//! way as a tree. A conditional branch the facts decide is followed; on another both sides are explored.
use crate::abi::Layout;
use crate::decode::decode;
#[cfg(verus_keep_ghost)]
use crate::decode::{abs_target, dec, dec_fam};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::{at15, dec0};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::{run, step, step_instr, window, RunOut};
use crate::tv_cut::*;
use crate::tv_leak::*;
#[cfg(verus_keep_ghost)]
use crate::tv_kont::{pw, ran};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::{ml_in, todo};
use crate::tv_mt::{ML, MT};
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
use crate::tv_shape::*;
use crate::tv_step::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::{Frame, Val};
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
use vstd::prelude::*;

verus! {

pub use crate::tv_ret::RK;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::ret_val;
use crate::tv_ret::{x_ret_val, x_slot};
#[cfg(verus_keep_ghost)]
use crate::tv_ret::{area_at, lemma_area_back};

/// `s2` is a return to the entry's caller with the MIR result of `fr` where `rk` and `en` say, and what `en` says of the `&mut` slots; it
/// wrote nothing but its stack and the exclusive regions of `gs`.
pub open spec fn at_ret(rk: RK, en: Ends, gs: Seq<Rg>, fr: Frame, lay: Layout, s0: MState, s2: MState) -> bool {
    &&& s2.rip == lay.ret && s2.gpr[4] == wrap(lay.rsp + 8) && !s2.df && state_ok(s2)
    &&& s2.gpr[3] == s0.gpr[3] && s2.gpr[5] == s0.gpr[5] && forall|j: int| 12 <= j < 16 ==> #[trigger] s2.gpr[j] == s0.gpr[j]
    &&& mem_rel(lay, s0, s2) && ends_ok(en, gs, fr, lay, s0, s2)
    &&& fr.locals.len() > 0 && fr.slots.len() == rk.slots
    &&& ret_val(rk, fr.locals[0], lay, s2)
}

pub open spec fn cuts_in(cuts: Seq<Cut>, stk: u64) -> bool { forall|c: int| 0 <= c < cuts.len() ==> cut_in(#[trigger] cuts[c], stk) }

// ---- one step ----

proof fn lemma_retarget(i0: Instr, base: u64, n1: u64, n2: u64)
    requires n2 == base + n1,
    ensures rebased(base, abs_target(i0, n1)) == abs_target(i0, n2),
{
    match i0 {
        Instr::Call { t: Target::Direct(t) } => lemma_retarget1(base, n1, n2, t),
        Instr::Jmp { t: Target::Direct(t) } => lemma_retarget1(base, n1, n2, t),
        Instr::Jcc { c, t } => lemma_retarget1(base, n1, n2, t),
        _ => {},
    }
}

proof fn lemma_retarget1(base: u64, n1: u64, n2: u64, t: u64)
    requires n2 == base + n1,
    ensures wrap(base + ((n1 + t) % 0x1_0000_0000_0000_0000) as u64) == ((n2 + t) % 0x1_0000_0000_0000_0000) as u64,
{
}

/// Decoding does not depend on the address but for direct targets.
#[verifier::spinoff_prover]
proof fn lemma_rebase(bs: Seq<u8>, pc: u64, base: u64, i: Instr, l: nat)
    requires dec(bs, pc) == Some((i, l)), base + pc + l <= u64::MAX,
    ensures dec(bs, (base + pc) as u64) == Some((rebased(base, i), l)), 1 <= l <= 15,
{
    hide(dec_fam);
    hide(crate::prim::prefixes);
    hide(crate::decode::fam);
    hide(abs_target);
    hide(rebased);
    let i0 = dec0(bs)->Some_0.0;
    lemma_retarget(i0, base, (pc + l) as u64, (base + pc + l) as u64);
}

/// The code is in place in every state the function reaches: its own stack and what it may write are writable, the code is not.
pub proof fn lemma_code(gs: Seq<Rg>, may: ISet<(u64, bool)>, z: Fix, lay: Layout, s0: MState, s: MState)
    requires code_in(z, s0.mem, s0.wr), mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), same_off(gs, may, lay, s0, s.mem), may_ok(may, lay, s0),
    ensures code_in(z, s.mem, s.wr),
{
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let a = #[trigger] pc(z, o);
        s.mem.dom().contains(a) && z.ctx.code.contains(a) && !s.wr.contains(a) && s.mem[a] == z.bs[o]
    } by {
        let a = pc(z, o);
        if own(lay, a) {
            let k = a - (lay.rsp - lay.stk);
            assert(wrap((lay.rsp - lay.stk) as u64 + k) == a);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + k)));
        }
        if xset(gs, s0, a) { lemma_xset(gs, lay, s0, a); }
        if may.contains((a, true)) { assert(s0.wr.contains(a)); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_exec_sys(fs: u64, l: nat, s: MState)
    ensures step_instr(fs, Instr::Syscall, l, s) is None,
{
}

/// The step at image offset `p` of a state there.
#[verifier::spinoff_prover]
proof fn lemma_step0(z: Fix, lay: Layout, s: MState, p: u64, o: int, i: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        code_in(z, s.mem, s.wr), z.at == lay.base + (p - o), 0 <= o, o + 15 <= z.bs.len(), at_pc(lay, p, s),
        dec(at15(z.bs, o), p) == Some((i, l)),
        step_instr(z.ctx.fs, rebased(lay.base, i), l, s) == Some((s2, ev)),
    ensures dec(window(z.ctx, s), s.rip) == Some((rebased(lay.base, i), l)), step(z.ctx, s) == Some((s2, ev)), !(rebased(lay.base, i) is Syscall),
{
    hide(dec);
    hide(step_instr);
    hide(rebased);
    assert(1 <= l <= 15) by { reveal(dec); }
    assert(s.rip == pc(z, o));
    lemma_rebase(at15(z.bs, o), p, lay.base, i, l);
    lemma_fetch(z, s, o);
    if rebased(lay.base, i) is Syscall { lemma_exec_sys(z.ctx.fs, l, s); }
}

/// One step at image offset `p`, below the return.
#[verifier::spinoff_prover]
proof fn lemma_step1(z: Fix, lay: Layout, s: MState, p: u64, o: int, i: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        code_in(z, s.mem, s.wr), z.at == lay.base + (p - o), 0 <= o, o + 15 <= z.bs.len(), at_pc(lay, p, s),
        dec(at15(z.bs, o), p) == Some((i, l)),
        s.gpr[4] <= z.rsp0,
        step_instr(z.ctx.fs, rebased(lay.base, i), l, s) == Some((s2, ev)),
    ensures gos(z, s, s2, ev, 1),
{
    hide(dec);
    hide(step);
    hide(step_instr);
    hide(rebased);
    lemma_step0(z, lay, s, p, o, i, l, s2, ev);
    assert forall|ret: u64, sp: u64| z.rsp0 <= sp && sp + 8 <= u64::MAX implies #[trigger] goes(Fix { ret, rsp0: sp, ..z }, s, s2, ev, 1) by {
        assert(wrap(sp + 8) == sp + 8);
        lemma_step2(Fix { ret, rsp0: sp, ..z }, s, rebased(lay.base, i), l, s2, ev);
    }
}

/// One step at image offset `p`, which is not the return.
#[verifier::spinoff_prover]
pub proof fn lemma_step1_goes(z: Fix, lay: Layout, s: MState, p: u64, o: int, i: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        code_in(z, s.mem, s.wr), z.at == lay.base + (p - o), 0 <= o, o + 15 <= z.bs.len(), at_pc(lay, p, s),
        dec(at15(z.bs, o), p) == Some((i, l)),
        s.gpr[4] != wrap(z.rsp0 + 8),
        step_instr(z.ctx.fs, rebased(lay.base, i), l, s) == Some((s2, ev)),
    ensures goes(z, s, s2, ev, 1),
{
    hide(dec);
    hide(step);
    hide(step_instr);
    hide(rebased);
    lemma_step0(z, lay, s, p, o, i, l, s2, ev);
    lemma_step2(z, s, rebased(lay.base, i), l, s2, ev);
}

#[verifier::spinoff_prover]
pub proof fn lemma_step2(z: Fix, s: MState, j: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires dec(window(z.ctx, s), s.rip) == Some((j, l)), !(j is Syscall), step(z.ctx, s) == Some((s2, ev)), s.gpr[4] != wrap(z.rsp0 + 8),
    ensures goes(z, s, s2, ev, 1),
{
    reveal(goes);
    assert forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + 1) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k, n);
        RunOut { trace: ev + r.trace, calls: r.calls, end: r.end }
    } by {
        assert((n + 1 - 1) as nat == n);
    }
}

/// `t` is `rsp` at entry less this, a number up to `stk`.
pub fn rsp_down(a: &Arena, t: usize, stk: u64) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(d) ==> d <= stk && forall|q: Rho| q.vars.len() >= V_CUT && q.vars[3] >= stk ==> #[trigger] val(a.ns@, q, t) == q.vars[3] - d,
{
    match a.ns[t] {
        Node::Var(V_RSP) => Some(0),
        Node::Bin(Op::Add, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Add, x, y); }
            match (a.ns[x], as_const(a, y)) {
                (Node::Var(V_RSP), Some(c)) => {
                    proof { lemma_node_const(*a, y, c); }
                    let d = 0u64.wrapping_sub(c);
                    if d <= stk { Some(d) } else { None }
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// ---- facts ----

/// Records that `t` has the value `v`, and what that says of its parts.
pub fn add_fact(a: &Arena, facts: &mut Vec<Fact>, t: usize, v: u64)
    requires a.wf(), a.has(t), facts_in(a.ns@, old(facts)@),
    ensures
        facts_in(a.ns@, final(facts)@), final(facts)@.len() >= old(facts)@.len(), final(facts)@.take(old(facts)@.len() as int) == old(facts)@,
        forall|q: Rho| #[trigger] facts_ok(a.ns@, q, final(facts)@) <== facts_ok(a.ns@, q, old(facts)@) && val(a.ns@, q, t) == v,
{
    crate::tv_facts::deep(a, facts, t, v, 8);
}

/// Results `simp1` already has, by the id of the term modulo the length: (term, result), or `usize::MAX` for none. A term is a graph with much
/// sharing (13 multiplications of a byte by 8 steps in `sbox_ct`), a tree of it has more nodes than can be visited.
pub open spec fn memo_ok(ns: Seq<Node>, facts: Seq<Fact>, c: Seq<(usize, usize)>) -> bool {
    &&& c.len() > 0
    &&& forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX ==> c[k].0 < ns.len() && c[k].1 < ns.len()
        && forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, c[k].1) == val(ns, q, c[k].0)
}

/// How many nodes the term has as a tree, counted down from `left`; 0 if there are more.
fn count(a: &Arena, i: usize, left: u16) -> (r: u16)
    requires a.wf(), a.has(i),
    ensures r <= left,
    decreases i,
{
    if left == 0 { return 0; }
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let left = left - 1;
    match a.ns[i] {
        Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => { let l = count(a, x, left); count(a, y, l) },
        Node::Low(_, x) | Node::Load(_, x) => count(a, x, left),
        _ => left,
    }
}

/// How long the table is for the term `i`, whose parts all have smaller ids: most terms are small, and to fill a table takes longer than to simplify them.
fn memo_len(a: &Arena, i: usize) -> (r: usize)
    requires a.wf(), a.has(i),
    ensures r > 0,
{
    if count(a, i, 48) > 0 { 64 } else if i < 256 { 256 } else if i < 1024 { 1024 } else { 4096 }
}

proof fn lemma_memo_ext(a0: Arena, a1: Arena, facts: Seq<Fact>, c: Seq<(usize, usize)>)
    requires ext(a0, a1), facts_in(a0.ns@, facts), memo_ok(a0.ns@, facts, c),
    ensures memo_ok(a1.ns@, facts, c),
{
    assert forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX implies c[k].0 < a1.ns@.len() && c[k].1 < a1.ns@.len()
        && forall|q: Rho| facts_ok(a1.ns@, q, facts) ==> #[trigger] val(a1.ns@, q, c[k].1) == val(a1.ns@, q, c[k].0) by {
        assert forall|q: Rho| facts_ok(a1.ns@, q, facts) implies #[trigger] val(a1.ns@, q, c[k].1) == val(a1.ns@, q, c[k].0) by {
            lemma_facts_ext(a0, a1, facts);
            lemma_ext_val(a0, a1, q, c[k].0);
            lemma_ext_val(a0, a1, q, c[k].1);
            assert(facts_ok(a0.ns@, q, facts));
        }
    }
}

/// `i` with every subterm the facts decide replaced by its value, to a depth of 64 times `fuel`.
pub fn simp(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    proof { lemma_ext(*a, *a); }
    if let Some(c) = known(a, facts, i) { return konst(a, c); }
    if matches!(a.ns[i], Node::Const(_) | Node::Var(_) | Node::Can(_, _, _) | Node::Live(_, _)) { return i; }
    let n = memo_len(a, i);
    let mut c: Vec<(usize, usize)> = Vec::with_capacity(n);
    while c.len() < n
        invariant c.len() <= n, forall|k: int| 0 <= k < c.len() ==> (#[trigger] c@[k]).0 == usize::MAX,
        decreases n - c.len(),
    {
        c.push((usize::MAX, 0));
    }
    simp1(a, facts, i, fuel as u16 * 64, &mut c)
}

fn simp1(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@),
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 3nat,
{
    let ghost a0 = *a;
    let n = c.len();
    let e = c[i % n];
    proof { lemma_ext(a0, a0); }
    if e.0 == i && i != usize::MAX { return e.1; }
    let r = simp2(a, facts, i, fuel, c);
    let n = c.len();
    let ghost (a2, r2) = (*a, r);
    let r = crate::tv_rule_bit::bits(a, r);
    let ghost (a4, r4) = (*a, r);
    let r = crate::tv_rule_ones::ones(a, r);
    let ghost (a5, r5) = (*a, r);
    proof { lemma_ext(a2, a4); lemma_ext_trans(a2, a4, a5); assert forall|q: Rho| #[trigger] val(a5.ns@, q, r5) == val(a2.ns@, q, r2) by { assert(val(a4.ns@, q, r4) == val(a2.ns@, q, r2)); } }
    proof { lemma_ext(a2, a5); lemma_ext_trans(a0, a2, a5); lemma_facts_ext(a0, a5, facts@); lemma_facts_ext(a0, a2, facts@); }
    let r = crate::tv_span::sums(a, facts, r);
    proof { lemma_ext_trans(a2, a5, *a); lemma_ext_trans(a0, a2, *a); lemma_ext(a2, *a); }
    let ghost (ab, rb) = (*a, r);
    let r = crate::tv_rule_part::part(a, r);
    let ghost (a3, r3) = (*a, r);
    proof { lemma_ext(ab, a3); lemma_ext_trans(a0, ab, a3); lemma_facts_ext(a0, a3, facts@); }
    let r = crate::tv_rule_tag::more(a, facts, r);
    proof {
        lemma_ext(ab, a3); lemma_ext_trans(a2, ab, a3); lemma_ext(a2, a3);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext(a2, *a);
        lemma_ext_trans(a0, a2, *a);
        lemma_facts_ext(a0, *a, facts@);
        lemma_facts_ext(a0, a2, facts@);
        lemma_memo_ext(a2, *a, facts@, c@);
        assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by { assert(facts_ok(a5.ns@, q, facts@)); assert(val(a5.ns@, q, r5) == val(a2.ns@, q, r2)); assert(val(ab.ns@, q, rb) == val(a5.ns@, q, r5)); assert(val(a3.ns@, q, r3) == val(ab.ns@, q, rb)); assert(val(a2.ns@, q, r2) == val(a0.ns@, q, i)); }
    }
    let ghost c1 = c@;
    c.set(i % n, (i, r));
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i) by {
            assert(facts_ok(a0.ns@, q, facts@));
            lemma_ext_val(a0, *a, q, i);
        }
        assert forall|k: int| 0 <= k < c@.len() && (#[trigger] c@[k]).0 != usize::MAX implies c@[k].0 < a.ns@.len() && c@[k].1 < a.ns@.len()
            && forall|q: Rho| facts_ok(a.ns@, q, facts@) ==> #[trigger] val(a.ns@, q, c@[k].1) == val(a.ns@, q, c@[k].0) by {
            if k != i as int % n as int { assert(c@[k] == c1[k]); }
        }
    }
    r
}

/// `simp1` for a term it has no result for.
fn simp2(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@),
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 2nat,
{
    let ghost a0 = *a;
    if fuel == 0 { return i; }
    if let Some(k) = known(a, facts, i) {
        let r = konst(a, k);
        proof { lemma_memo_ext(a0, *a, facts@, c@); }
        return r;
    }
    let i = crate::tv_zbit::bit(a, facts, crate::tv_simp::narrow(a, facts, i));
    if let Some(k) = known(a, facts, i) {
        let r = konst(a, k);
        proof { lemma_memo_ext(a0, *a, facts@, c@); }
        return r;
    }
    let t = crate::tv_was::told(a, facts, i);
    let t = if t != i { t } else { crate::tv_chosen::chosen(a, facts, i) };
    if t != i { return simp1(a, facts, t, fuel - 1, c); }
    if let Some(k) = match crate::tv_was::ordered(a, facts, i) { Some(k) => Some(k), None => match crate::tv_was::begins(a, facts, i) { Some(k) => Some(k), None => match crate::tv_rule_bit::told(a, facts, i) { Some(k) => Some(k), None => crate::tv_orb::stepped(a, facts, i) } } } {
        let r = konst(a, k);
        proof { lemma_memo_ext(a0, *a, facts@, c@); }
        return r;
    }
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Bin(Op::Or, _, _) => simp_or(a, facts, i, fuel, c),
        Node::Bin(_, _, _) => simp_bin(a, facts, i, fuel, c),
        Node::Low(_, _) => simp_low(a, facts, i, fuel, c),
        Node::Load(_, _) => simp_load(a, facts, i, fuel, c),
        _ => i,
    }
}

/// `simp2` of an `|`, as a sum where the facts tell that it is one.
fn simp_or(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@), fuel > 0,
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 1nat,
{
    let ghost a0 = *a;
    let t = crate::tv_orb::beside(a, facts, i);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_memo_ext(a0, a1, facts@, c@); }
    let r = simp_bin(a, facts, t, fuel, c);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            assert(facts_ok(a1.ns@, q, facts@));
            assert(val(a1.ns@, q, t) == val(a0.ns@, q, i));
        }
    }
    r
}

/// The two sides of a comparison, each without the cut to its low bytes where the facts keep it within them.
fn two_fit(a: &mut Arena, facts: &Vec<Fact>, u: usize, v: usize) -> (r: (usize, usize))
    requires old(a).wf(), old(a).has(u), old(a).has(v), facts_in(old(a).ns@, facts@),
    ensures
        grew(*old(a), *final(a), r.0), final(a).has(r.1),
        forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> val(final(a).ns@, q, r.0) == val(old(a).ns@, q, u) && val(final(a).ns@, q, r.1) == val(old(a).ns@, q, v),
{
    let ghost a0 = *a;
    let x = crate::tv_fit::fit(a, facts, u);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    let y = crate::tv_fit::fit(a, facts, v);
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) implies val(a.ns@, q, x) == val(a0.ns@, q, u) && val(a.ns@, q, y) == val(a0.ns@, q, v) by {
            assert(facts_ok(a1.ns@, q, facts@));
            assert(val(a.ns@, q, x) == val(a1.ns@, q, x));
            assert(val(a1.ns@, q, v) == val(a0.ns@, q, v));
        }
    }
    (x, y)
}

/// `simp2` of an operation.
#[verifier::spinoff_prover]
fn simp_bin(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@), fuel > 0,
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 0nat,
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); lemma_ext(a0, a0); }
    let (op, x, y) = match a.ns[i] { Node::Bin(op, x, y) => (op, x, y), _ => return i };
    proof { lemma_node_bin(a0, i, op, x, y); }
    let u = simp1(a, facts, x, fuel - 1, c);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    let v = simp1(a, facts, y, fuel - 1, c);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, facts@); }
    let ghost (u0, v0) = (u, v);
    let (u, v) = if matches!(op, Op::Lt | Op::Eq) { two_fit(a, facts, u, v) } else { proof { lemma_ext(a2, a2); } (u, v) };
    let ghost b2 = *a;
    let r = bin(a, op, u, v, 8);
    let ghost (a3, r3) = (*a, r);
    let r = crate::tv_rule_or::gather(a, r);
    let ghost (a4, r4) = (*a, r);
    let r = crate::tv_rule_msk::masks(a, r);
    proof {
        lemma_ext_trans(a2, b2, a3);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a2, a3, a4);
        lemma_ext_trans(a2, a4, *a);
        lemma_facts_ext(a0, a2, facts@);
        lemma_memo_ext(a2, *a, facts@, c@);
        assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            assert(val(a.ns@, q, r) == val(a4.ns@, q, r4));
            assert(val(a4.ns@, q, r4) == val(a3.ns@, q, r3));
            assert(val(a1.ns@, q, u0) == val(a0.ns@, q, x));
            assert(facts_ok(a2.ns@, q, facts@));
            assert(val(b2.ns@, q, u) == val(a2.ns@, q, u0) && val(b2.ns@, q, v) == val(a2.ns@, q, v0));
            assert(val(a2.ns@, q, u0) == val(a1.ns@, q, u0));
            assert(val(a1.ns@, q, y) == val(a0.ns@, q, y));
            assert(val(a2.ns@, q, v0) == val(a1.ns@, q, y));
        }
    }
    r
}

/// `simp2` of low bytes.
#[verifier::spinoff_prover]
fn simp_low(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@), fuel > 0,
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 0nat,
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); lemma_ext(a0, a0); }
    let (n, x) = match a.ns[i] { Node::Low(n, x) => (n, x), _ => return i };
    if let Some(k) = crate::tv_lows::lows(a, facts, n, x, 16) {
        proof { assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a0.ns@, q, i) == k by { assert(val(a0.ns@, q, x) as nat % bmod(n) == k); } }
        let r = konst(a, k);
        proof { lemma_memo_ext(a0, *a, facts@, c@); }
        return r;
    }
    let u = simp1(a, facts, x, fuel - 1, c);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); }
    let r = match crate::tv_lows::lows(a, facts, n, u, 16) {
        Some(k) => {
            proof { assert forall|q: Rho| facts_ok(a1.ns@, q, facts@) implies #[trigger] val(a1.ns@, q, u) as nat % bmod(n) == k by {} }
            konst(a, k)
        },
        None => crate::tv_simp::low_in(a, facts, n, u),
    };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_memo_ext(a1, *a, facts@, c@);
        assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
            assert(val(a0.ns@, q, i) == (val(a0.ns@, q, x) as nat % bmod(n)) as u64);
        }
    }
    r
}

/// `simp2` of a load.
#[verifier::spinoff_prover]
fn simp_load(a: &mut Arena, facts: &Vec<Fact>, i: usize, fuel: u16, c: &mut Vec<(usize, usize)>) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, facts@), memo_ok(old(a).ns@, facts@, old(c)@), fuel > 0,
    ensures
        grew(*old(a), *final(a), r), memo_ok(final(a).ns@, facts@, final(c)@),
        forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel, 0nat,
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); lemma_ext(a0, a0); }
    let (n, x) = match a.ns[i] { Node::Load(n, x) => (n, x), _ => return i };
    let u = simp1(a, facts, x, fuel - 1, c);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    if u == x {
        let r = crate::tv_was::first(a, facts, i);
        proof { lemma_ext_trans(a0, a1, *a); lemma_memo_ext(a1, *a, facts@, c@); lemma_ext(a1, *a); }
        return match r { Some(r) => r, None => i };
    }
    let r = intern(a, Node::Load(n, u));
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_memo_ext(a1, *a, facts@, c@);
        assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
            lemma_ext_val(a1, *a, q, u);
        }
    }
    r
}

/// `x` and `y` are equal wherever the facts hold.
pub fn eq_under(a: &mut Arena, facts: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, facts@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> val(old(a).ns@, q, x) == val(old(a).ns@, q, y),
{
    if x == y { return true; }
    let ghost a0 = *a;
    let u = simp(a, facts, x, 32);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    let v = simp(a, facts, y, 32);
    let ghost a2 = *a;
    proof {
        lemma_ext(a1, a2);
        lemma_ext_trans(a0, a1, a2);
        if u == v {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                assert(facts_ok(a1.ns@, q, facts@));
                assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
                assert(val(a2.ns@, q, u) == val(a1.ns@, q, u));
                assert(val(a1.ns@, q, y) == val(a0.ns@, q, y));
                assert(val(a2.ns@, q, v) == val(a1.ns@, q, y));
            }
        }
    }
    if u == v { return true; }
    let (cu, cv) = crate::tv_canon::canon(a, u, v);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if cu == cv {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                assert(facts_ok(a1.ns@, q, facts@));
                assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
                assert(val(a2.ns@, q, u) == val(a1.ns@, q, u));
                assert(val(a1.ns@, q, y) == val(a0.ns@, q, y));
                assert(val(a2.ns@, q, v) == val(a1.ns@, q, y));
                assert(val(a.ns@, q, cu) == val(a2.ns@, q, u));
                assert(val(a.ns@, q, cv) == val(a2.ns@, q, v));
            }
        }
    }
    cu == cv
}

// ---- the return ----

/// The callee-saved register `j` holds its entry value.
fn reg_kept(a: &Arena, m: &MS, j: usize) -> (r: bool)
    requires m.g@.len() == 16, j < 16,
    ensures r ==> m.g@[j as int] < a.ns@.len() && a.ns@[m.g@[j as int] as int] == Node::Var((V_GPR + j) as usize),
{
    let i = m.g[j];
    if i < a.ns.len() { match a.ns[i] { Node::Var(k) => k == V_GPR + j, _ => false } } else { false }
}

/// The machine holds the final value of the `k`th `&mut` parameter's slot.
pub open spec fn mut_at(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, g: SF, k: int) -> bool {
    let u = cx.en.muts@[k];
    u.arg < g.slots@.len() && area_at(u.arg, u.sh, ns, facts, cx.gs@, m, cx.stk, g.slots@[u.arg as int])
}

/// The machine holds the final values of all of them.
fn muts_ok(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &MS, g: &SF, Ghost(a0): Ghost<Arena>) -> (r: bool)
    requires old(a).wf(), ext(a0, *old(a)), ms_in(a0.ns@, cx.stk, *m), sf_in(a0.ns@, *g), facts_in(a0.ns@, facts@),
    ensures final(a).wf(), ext(a0, *final(a)), ext(*old(a), *final(a)), r ==> forall|k: int| 0 <= k < cx.en.muts@.len() ==> #[trigger] mut_at(*cx, a0.ns@, facts@, *m, *g, k),
{
    let ghost a1 = *a;
    let mut k: usize = 0;
    while k < cx.en.muts.len()
        invariant
            a.wf(), ext(a0, *a), ext(a1, *a), a1 == *old(a), ms_in(a0.ns@, cx.stk, *m), sf_in(a0.ns@, *g), facts_in(a0.ns@, facts@),
            forall|j: int| 0 <= j < k ==> #[trigger] mut_at(*cx, a0.ns@, facts@, *m, *g, j),
        decreases cx.en.muts.len() - k,
    {
        let u = &cx.en.muts[k];
        if u.arg >= g.slots.len() { return false; }
        let v = &g.slots[u.arg];
        let ghost a2 = *a;
        proof {
            assert(sv_in(a0.ns@, *v));
            lemma_facts_ext(a0, a2, facts@);
            lemma_sval_ext(a0, a2, rho0(), *v);
            lemma_ms_ext(a0, a2, cx.stk, *m);
        }
        let ok = x_slot(u.arg, u.z, &u.sh, a, facts, &cx.gs, m, v, Ghost(cx.stk));
        proof { lemma_ext_trans(a0, a2, *a); lemma_ext_trans(a1, a2, *a); }
        if !ok { return false; }
        proof { lemma_area_back(u.arg, u.sh, a0, a2, facts@, cx.gs@, *m, cx.stk, *v); assert(mut_at(*cx, a0.ns@, facts@, *m, *g, k as int)); }
        k += 1;
    }
    true
}

/// The state after the RET that pops the entry's return address is a proper return.
fn ret_ok(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &MS, g: &SF) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), sf_in(old(a).ns@, *g), facts_in(old(a).ns@, facts@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, lay: Layout, s0: MState, s: MState| cx.stk <= lay.stk && q.gs == cx.gs@ && no_may(q) && facts_ok(old(a).ns@, q, facts@) && #[trigger] stepped(old(a).ns@, q, lay, s0, *m, Go::Ret, s)
            ==> at_ret(*cx.rk, *cx.en, cx.gs@, sframe(old(a).ns@, q, *g), lay, s0, s),
{
    let ghost a0 = *a;
    if !(reg_kept(a, m, 3) && reg_kept(a, m, 5) && reg_kept(a, m, 12) && reg_kept(a, m, 13) && reg_kept(a, m, 14) && reg_kept(a, m, 15)) { return false; }
    if g.locals.len() == 0 || g.slots.len() != cx.rk.slots { return false; }
    proof { assert(sv_in(a.ns@, g.locals@[0])); }
    if !x_ret_val(cx.rk, a, facts, &cx.gs, m, &g.locals[0], Ghost(cx.stk)) { return false; }
    let ok = muts_ok(cx, a, facts, m, g, Ghost(a0));
    proof {
        if ok {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| cx.stk <= lay.stk && q.gs == cx.gs@ && no_may(q) && facts_ok(a0.ns@, q, facts@) && #[trigger] stepped(a0.ns@, q, lay, s0, *m, Go::Ret, s)
                implies at_ret(*cx.rk, *cx.en, cx.gs@, sframe(a0.ns@, q, *g), lay, s0, s) by {
                assert forall|j: int| 0 <= j < 16 && a0.ns@[#[trigger] m.g@[j] as int] == Node::Var((V_GPR + j) as usize) && m.g@[j] < a0.ns@.len() implies s.gpr[j] == s0.gpr[j] by {
                    assert(q.vars[V_GPR + j] == s0.gpr[j]);
                }
                assert(s.gpr[3] == s0.gpr[3] && s.gpr[5] == s0.gpr[5]) by { let _ = (m.g@[3], m.g@[5]); }
                assert forall|j: int| 12 <= j < 16 implies #[trigger] s.gpr[j] == s0.gpr[j] by { let _ = m.g@[j]; }
                assert(s.gpr[0] == val(a0.ns@, q, m.g@[0]));
                assert(sframe(a0.ns@, q, *g).slots.len() == g.slots@.len() && sframe(a0.ns@, q, *g).locals.len() == g.locals@.len());
                assert(s.gpr[2] == val(a0.ns@, q, m.g@[2]));
                assert(sframe(a0.ns@, q, *g).locals[0] == sval(a0.ns@, q, g.locals@[0]));
                assert forall|k: int| 0 <= k < cx.en.muts@.len() implies mu_ok(#[trigger] cx.en.muts@[k], lay, sframe(a0.ns@, q, *g), s) by {
                    let u = cx.en.muts@[k];
                    assert(mut_at(*cx, a0.ns@, facts@, *m, *g, k));
                    assert(sframe(a0.ns@, q, *g).slots[u.arg as int] == sval(a0.ns@, q, g.slots@[u.arg as int]));
                }
            }
        }
    }
    ok
}

// ---- the explorer ----

pub fn ms_clone(m: &MS, pc: u64) -> (r: MS)
    ensures r.g@ == m.g@, r.fl == m.fl, r.stk@ == m.stk@, r.pc == pc, r.log@ == m.log@, r.x@ == m.x@, r.hs@ == m.hs@,
{
    let mut g: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < m.g.len()
        invariant k <= m.g@.len(), g@ =~= m.g@.take(k as int),
        decreases m.g@.len() - k,
    {
        g.push(m.g[k]);
        k += 1;
    }
    let mut stk: Vec<Slot> = Vec::new();
    let mut j: usize = 0;
    while j < m.stk.len()
        invariant j <= m.stk@.len(), stk@ =~= m.stk@.take(j as int),
        decreases m.stk@.len() - j,
    {
        stk.push(m.stk[j]);
        j += 1;
    }
    let mut log: Vec<Wr> = Vec::new();
    let mut j: usize = 0;
    while j < m.log.len()
        invariant j <= m.log@.len(), log@ =~= m.log@.take(j as int),
        decreases m.log@.len() - j,
    {
        log.push(m.log[j]);
        j += 1;
    }
    let mut x: Vec<Xm> = Vec::new();
    let mut j: usize = 0;
    while j < m.x.len()
        invariant j <= m.x@.len(), x@ =~= m.x@.take(j as int),
        decreases m.x@.len() - j,
    {
        x.push(m.x[j]);
        j += 1;
    }
    let hs = holes_clone(&m.hs);
    MS { g, fl: m.fl, stk, pc, log, x, hs }
}

pub fn holes_clone(v: &Vec<Hole>) -> (r: Vec<Hole>)
    ensures r@ == v@,
{
    let mut r: Vec<Hole> = Vec::new();
    let mut j: usize = 0;
    while j < v.len()
        invariant j <= v@.len(), r@ =~= v@.take(j as int),
        decreases v@.len() - j,
    {
        r.push(v[j]);
        j += 1;
    }
    r
}

/// The cut at block `bb` whose machine address is `pc`.
fn cut_at(cuts: &Vec<Cut>, bb: usize, pc: u64) -> (r: Option<usize>)
    ensures r matches Some(c) ==> c < cuts@.len() && cuts@[c as int].bb == bb,
{
    let mut c: usize = 0;
    while c < cuts.len()
        decreases cuts@.len() - c,
    {
        if cuts[c].bb == bb && cuts[c].m.pc == pc { return Some(c); }
        c += 1;
    }
    None
}

/// The step at `m.pc`: the new symbolic state, its leaks, and that every state `m` describes takes it.
pub open spec fn fetched(cx: Cx, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, go: Go, ls: Seq<SL>) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(cx, n0, fs, m0, q, z, lay, s0, s)
        ==> exists|s2: MState| #[trigger] stepped(n1, q, lay, s0, m1, go, s2) && gos(z, s, s2, sl_vals(n1, q, ls), 1)
}

fn one(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &mut MS) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *old(m)), facts_in(old(a).ns@, facts@),
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, cx.stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& fetched(*cx, facts@, old(a).ns@, *old(m), final(a).ns@, *final(m), go, ls@)
        },
{
    hide(crate::elf::loaded);
    let ghost (a0, m0) = (*a, *m);
    let p = m.pc;
    if p < cx.sym || cx.code.len() < 15 || p - cx.sym > (cx.code.len() - 15) as u64 { return None; }
    proof { assert(m.g@[4] < a.ns@.len()); }
    if rsp_down(a, m.g[4], cx.stk).is_none() { return None; }
    let o = (p - cx.sym) as usize;
    let bs = vstd::slice::slice_subrange(cx.code.as_slice(), o, o + 15);
    proof { assert(bs@ =~= at15(cx.code@, o as int)); }
    let (i, l) = match decode(bs, p) { Some(x) => x, None => return None };
    if l < 1 || l > 15 { return None; }
    match sym_step(a, cx.stk, &cx.gs, facts, m, &i, l as u64) {
        Some((go, ls)) => {
            proof {
                assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(*cx, a0.ns@, facts@, m0, q, z, lay, s0, s)
                    implies exists|s2: MState| #[trigger] stepped(a.ns@, q, lay, s0, *m, go, s2) && gos(z, s, s2, sl_vals(a.ns@, q, ls@), 1) by {
                    let (s2, tr) = step_instr(lay.fs, rebased(lay.base, i), l as nat, s)->Some_0;
                    lemma_code(q.gs, q.may, z, lay, s0, s);
                    assert(s.gpr[4] == val(a0.ns@, q, m0.g@[4]));
                    lemma_step1(z, lay, s, p, o as int, i, l as nat, s2, tr);
                    assert(stepped(a.ns@, q, lay, s0, *m, go, s2));
                }
            }
            Some((go, ls))
        },
        None => None,
    }
}

/// A unit result is `()` in the frame.
fn unit_x(rk: &RK, g: &SF) -> (r: bool)
    requires g.locals@.len() > 0,
    ensures r ==> forall|ns: Seq<Node>, q: Rho| unit0(*rk, #[trigger] sframe(ns, q, *g)),
{
    let r = !rk.unit || match &g.locals[0] { SV::C(CVal::Unit) => true, _ => false };
    proof { if r { assert forall|ns: Seq<Node>, q: Rho| unit0(*rk, #[trigger] sframe(ns, q, *g)) by { assert(sframe(ns, q, *g).locals[0] == sval(ns, q, g.locals@[0])); } } }
    r
}

/// The path is at cut `c`, and the MIR run too.
#[verifier::spinoff_prover]
proof fn lemma_mx_goto(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, facts: Seq<Fact>, m: MS, bb: usize, g: SF, c: usize, ids: Vec<usize>)
    requires
        ext(a0, a1), sf_in(a0.ns@, g), c < cuts.len(), cuts[c as int].bb == bb, enters(cuts[c as int], a0.ns@, facts, m, g, a1.ns@, ids@),
    ensures mx_right(cx, cuts, a0.ns@, facts, m, ML::At(bb, g), a1.ns@, PT::Goto(c, ids)),
{
    lemma_sframe_ext(a0, a1, g);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, facts, m, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, ML::At(bb, g), r)
        implies good(cx, cuts, a0.ns@, q, a1.ns@, z, lay, s0, s, r, PT::Goto(c, ids)) by {
        let cu = cuts[c as int];
        let q3 = enter_q(a1.ns@, q, ids@, g);
        let f = sframe(a0.ns@, q, g);
        assert(at_cut(cu, q3, lay, s0, f, s));
        assert(f == sframe(cu.a.ns@, q3, cu.f)) by { reveal(at_cut); }
        let n = choose|n: nat| #[trigger] ran(*cx.x.m, cpol(*cx.x.pol), *cx.b, bb as nat, f, n, r.fr, r.tr) && pw(n) <= r.wt;
        assert(onward(cx, cu, next_vars(a1.ns@, q, ids@), q3, lay, s0, s, n, r));
        lemma_ends_goto(cx, cuts, a1.ns@, q, z, lay, s0, s, r, c, ids, q3, n);
        lemma_same_refl(a0.ns@, q);
    }
}

/// The last step returns, and so does the MIR run.
#[verifier::spinoff_prover]
proof fn lemma_mx_ret(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, m0: MS, m1: MS, g: SF, ls: Vec<SL>, e: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), sf_in(a0.ns@, g), facts_in(a0.ns@, facts), sls_in(a1.ns@, ls@), *e == PT::End,
        fetched(cx, facts, a0.ns@, m0, a1.ns@, m1, Go::Ret, ls@), forall|ns: Seq<Node>, q: Rho| unit0(*cx.rk, #[trigger] sframe(ns, q, g)),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| cx.stk <= lay.stk && q.gs == cx.gs@ && no_may(q) && facts_ok(a1.ns@, q, facts) && #[trigger] stepped(a1.ns@, q, lay, s0, m1, Go::Ret, s)
            ==> at_ret(*cx.rk, *cx.en, cx.gs@, sframe(a1.ns@, q, g), lay, s0, s),
    ensures mx_right(cx, cuts, a0.ns@, facts, m0, ML::Ret(g), a2.ns@, PT::Lk(ls, e)),
{
    lemma_sframe_ext(a0, a1, g);
    lemma_facts_ext(a0, a1, facts);
    lemma_ext_trans(a0, a1, a2);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, facts, m0, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, ML::Ret(g), r)
        implies good(cx, cuts, a0.ns@, q, a2.ns@, z, lay, s0, s, r, PT::Lk(ls, e)) by {
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, Go::Ret, s2) && gos(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
        assert(r.fr == sframe(a1.ns@, q, g));
        assert(facts_ok(a1.ns@, q, facts));
        lemma_ends_ret(cx, cuts, a2.ns@, q, z, lay, s0, s2, r);
        lemma_same_refl(a1.ns@, q);
        assert(good(cx, cuts, a1.ns@, q, a2.ns@, z, lay, s0, s2, r, *e));
        lemma_good_lk(cx, cuts, a1, q, a2, z, lay, s0, s, s2, 1, r, ls, e);
        lemma_good_back(cx, cuts, a0, a1, q, a2.ns@, z, lay, s0, s, r, PT::Lk(ls, e));
    }
}

/// **The machine explorer.** `l` is where the MIR path has come to.
pub fn mx(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: MS, l: &ML, fuel: u64) -> (r: Option<PT>)
    requires
        cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, m), ml_in(old(a).ns@, *l), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, m, *l, final(a).ns@, w)
        },
    decreases fuel, 0int, MT::End(ML::Dead),
{
    if fuel == 0 { return None; }
    let ghost (a0, f0) = (*a, facts@);
    match l {
        ML::At(bb, g) => if let Some(c) = cut_at(cuts, *bb, m.pc) {
            proof { assert(cut_in(cuts@[c as int], cx.stk)); }
            let n = a.ns.len();
            match enter(&cuts[c], cx.stk, a, facts, &m, g) {
                Some(ids) => {
                    proof { lemma_mx_goto(*cx, cuts@, a0, *a, f0, m, *bb, *g, c, ids); }
                    return Some(PT::Goto(c, ids));
                },
                // a segment starts at the address of its own cut, which it may have to come back to
                None => if fuel != crate::tv_seg::X_FUEL { return None; },
            }
            crate::tv_case::back_to(a, n, Ghost(a0));
        },
        ML::Call(c) => if let Some(k) = crate::tv_call::callee(cx, c, m.pc) {
            return crate::tv_call::mx_call(cx, cuts, a, facts, &m, l, c, k, fuel - 1);
        },
        _ => {},
    }
    if let Some(f) = crate::tv_memcall::routine(cx.mt, m.pc) { return crate::tv_memcall::mx_mem(cx, cuts, a, facts, &m, l, f, fuel - 1); }
    let mut m = m;
    let ghost m0 = m;
    if let Some((t, ks)) = crate::tv_case::cases(cx, a, facts, &m) {
        let ghost ac = *a;
        proof { lemma_facts_ext(a0, ac, f0); lemma_ms_ext(a0, ac, cx.stk, m0); lemma_left_l_ext(*cx, a0, ac, rho0(), *l, arbitrary()); }
        let w = match crate::tv_case::mx_cases(cx, cuts, a, facts, &m, l, t, &ks, 0, fuel - 1) { Some(w) => w, None => return None };
        proof { lemma_ext_trans(a0, ac, *a); crate::tv_case::lemma_weaker(*cx, cuts@, a0, ac, *a, f0, f0, m0, *l, w); }
        return Some(w);
    }
    proof { lemma_ext(*a, a0); assert(a.ns@ == a0.ns@); }
    let keep = if crate::tv_case::at_c3(cx, &m) { Some(ms_clone(&m, m.pc)) } else { None };
    let (go, ls) = match one(cx, a, facts, &mut m) { Some(x) => x, None => return None };
    let ghost (a1, m1) = (*a, m);
    proof { lemma_left_l_ext(*cx, a0, a1, rho0(), *l, arbitrary()); lemma_facts_ext(a0, a1, f0); }
    match go {
        Go::Ret => {
            let g = match l { ML::Ret(g) => g, _ => return None };
            if g.locals.len() == 0 || !unit_x(cx.rk, g) { return None; }
            if !ret_ok(cx, a, facts, &m, g) {
                let ghost ar = *a;
                proof { lemma_ext_trans(a0, a1, ar); lemma_facts_ext(a0, ar, f0); }
                let mk = match keep { Some(mk) => mk, None => return None };
                let (t, ks) = match crate::tv_case::a_byte(a, facts) { Some(x) => x, None => return None };
                let ghost ac = *a;
                proof {
                    lemma_ext_trans(a0, ar, ac);
                    lemma_facts_ext(a0, ac, f0);
                    lemma_left_l_ext(*cx, a0, ac, rho0(), *l, arbitrary());
                    lemma_ms_view(a0.ns@, cx.stk, m0, mk);
                    lemma_ms_ext(a0, ac, cx.stk, mk);
                    lemma_ms_ext(a0, ac, cx.stk, m0);
                }
                let w = match crate::tv_case::mx_cases(cx, cuts, a, facts, &mk, l, t, &ks, 0, fuel - 1) { Some(w) => w, None => return None };
                proof {
                    lemma_ext_trans(a0, ac, *a);
                    crate::tv_case::lemma_ms_same(ac.ns@, *cx, cuts@, f0, m0, *l, a.ns@, w);
                    crate::tv_case::lemma_weaker(*cx, cuts@, a0, ac, *a, f0, f0, m0, *l, w);
                }
                return Some(w);
            }
            let e = Box::new(PT::End);
            proof {
                lemma_sls_ext(a1, *a, ls@);
                lemma_ext_trans(a0, a1, *a);
                assert(pt_in(a.ns@, *e));
                lemma_mx_ret(*cx, cuts@, a0, a1, *a, f0, m0, m1, *g, ls, e);
            }
            Some(PT::Lk(ls, e))
        },
        Go::On => {
            let x = match mx(cx, cuts, a, facts, m, l, fuel - 1) { Some(x) => x, None => return None };
            let b = Box::new(x);
            proof { lemma_after(*cx, cuts@, a0, a1, *a, f0, m0, m1, m1, go, ls, *l, b); }
            Some(PT::Lk(ls, b))
        },
        Go::Br { c, t, f } => {
            match crate::tv_case::decide(a, facts, c) {
                Some(v) => {
                    if v > 1 { return None; }
                    let m2 = ms_clone(&m, if v == 1 { t } else { f });
                    let ghost m2v = m2;
                    let x = match mx(cx, cuts, a, facts, m2, l, fuel - 1) { Some(x) => x, None => return None };
                    let b = Box::new(x);
                    proof { lemma_after(*cx, cuts@, a0, a1, *a, f0, m0, m1, m2v, go, ls, *l, b); }
                    Some(PT::Lk(ls, b))
                },
                None => {
                    let n0 = facts.len();
                    add_fact(a, facts, c, 1);
                    let ghost f1 = facts@;
                    let m2 = ms_clone(&m, t);
                    let ghost m2v = m2;
                    let x = match mx(cx, cuts, a, facts, m2, l, fuel - 1) { Some(x) => x, None => return None };
                    let ghost a2 = *a;
                    facts.truncate(n0);
                    proof { assert(facts@ =~= f0); lemma_facts_ext(a1, a2, f0); }
                    add_fact(a, facts, c, 0);
                    let ghost f2 = facts@;
                    let m3 = ms_clone(&m, f);
                    let ghost m3v = m3;
                    proof { lemma_ms_ext(a1, a2, cx.stk, m1); lemma_ms_view(a2.ns@, cx.stk, m1, m3v); lemma_left_l_ext(*cx, a1, a2, rho0(), *l, arbitrary()); }
                    let y = match mx(cx, cuts, a, facts, m3, l, fuel - 1) { Some(y) => y, None => return None };
                    facts.truncate(n0);
                    proof { assert(facts@ =~= f0); }
                    let (bx, by_) = (Box::new(x), Box::new(y));
                    let w = Box::new(PT::If(c, bx, by_));
                    proof { lemma_split(*cx, cuts@, a0, a1, a2, *a, f0, f1, f2, m0, m1, m2v, m3v, go, ls, *l, bx, by_, w); }
                    Some(PT::Lk(ls, w))
                },
            }
        },
    }
}

/// `ms_in` and `mrel` see only the views.
pub proof fn lemma_ms_view(ns: Seq<Node>, stk: u64, m: MS, m2: MS)
    requires m2.g@ == m.g@, m2.fl == m.fl, m2.stk@ == m.stk@, m2.log@ == m.log@, m2.x@ == m.x@, m2.hs@ == m.hs@,
    ensures
        ms_in(ns, stk, m) ==> ms_in(ns, stk, m2),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(ns, q, lay, s0, m2, s) == mrel(ns, q, lay, s0, m, s),
{
}

/// The state after the step goes on as `m2`, its `pc` the step's.
pub open spec fn leads(m1: MS, go: Go, m2: MS, v: u64) -> bool {
    &&& m2.g@ == m1.g@ && m2.fl == m1.fl && m2.stk@ == m1.stk@ && m2.log@ == m1.log@ && m2.x@ == m1.x@ && m2.hs@ == m1.hs@
    &&& go matches Go::Br { t, f, .. } ==> m2.pc == if v == 1 { t } else { f }
    &&& go is On ==> m2.pc == m1.pc
    &&& !(go is Ret)
}

pub open spec fn cond_of(ns: Seq<Node>, q: Rho, go: Go) -> u64 { if let Go::Br { c, .. } = go { val(ns, q, c) } else { 0 } }

/// One step, then the rest from the state `m2` it leads to.
#[verifier::spinoff_prover]
proof fn lemma_after(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, m0: MS, m1: MS, m2: MS, go: Go, ls: Vec<SL>, l: ML, w: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), sls_in(a1.ns@, ls@), facts_in(a0.ns@, f0), ml_in(a0.ns@, l),
        fetched(cx, f0, a0.ns@, m0, a1.ns@, m1, go, ls@),
        forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) ==> leads(m1, go, m2, cond_of(a1.ns@, q, go)),
        mx_right(cx, cuts, a1.ns@, f0, m2, l, a2.ns@, *w), pt_in(a2.ns@, *w),
    ensures
        ext(a0, a2), pt_in(a2.ns@, PT::Lk(ls, w)),
        mx_right(cx, cuts, a0.ns@, f0, m0, l, a2.ns@, PT::Lk(ls, w)),
{
    lemma_ext_trans(a0, a1, a2);
    lemma_sls_ext(a1, a2, ls@);
    lemma_facts_ext(a0, a1, f0);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, f0, m0, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, l, r)
        implies good(cx, cuts, a0.ns@, q, a2.ns@, z, lay, s0, s, r, PT::Lk(ls, w)) by {
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && gos(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
        assert(facts_ok(a1.ns@, q, f0));
        lemma_ms_view(a1.ns@, cx.stk, m1, m2);
        assert(mrel(a1.ns@, q, lay, s0, m2, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
        assert(at(cx, a1.ns@, f0, m2, q, z, lay, s0, s2));
        lemma_left_l_ext(cx, a0, a1, q, l, r);
        lemma_good_lk(cx, cuts, a1, q, a2, z, lay, s0, s, s2, 1, r, ls, w);
        lemma_good_back(cx, cuts, a0, a1, q, a2.ns@, z, lay, s0, s, r, PT::Lk(ls, w));
    }
}

/// One conditional branch, then both sides, each under its fact.
#[verifier::spinoff_prover]
proof fn lemma_split(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, a3: Arena, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>, m0: MS, m1: MS, m2: MS, m3: MS, go: Go,
    ls: Vec<SL>, l: ML, x: Box<PT>, y: Box<PT>, w: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), sls_in(a1.ns@, ls@), facts_in(a0.ns@, f0), ml_in(a0.ns@, l), ms_in(a1.ns@, cx.stk, m1),
        fetched(cx, f0, a0.ns@, m0, a1.ns@, m1, go, ls@), leads(m1, go, m2, 1), leads(m1, go, m3, 0),
        go matches Go::Br { c, .. } && a1.has(c) && *w == PT::If(c, x, y)
            && (forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f1) <== facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) == 1)
            && (forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, f2) <== facts_ok(a2.ns@, q, f0) && val(a2.ns@, q, c) == 0),
        mx_right(cx, cuts, a1.ns@, f1, m2, l, a2.ns@, *x), pt_in(a2.ns@, *x),
        mx_right(cx, cuts, a2.ns@, f2, m3, l, a3.ns@, *y), pt_in(a3.ns@, *y),
    ensures
        ext(a0, a3), pt_in(a3.ns@, PT::Lk(ls, w)),
        mx_right(cx, cuts, a0.ns@, f0, m0, l, a3.ns@, PT::Lk(ls, w)),
{
    let c = go->c;
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_trans(a1, a2, a3);
    lemma_ext_trans(a0, a1, a3);
    lemma_sls_ext(a1, a3, ls@);
    lemma_facts_ext(a0, a1, f0);
    lemma_facts_ext(a0, a2, f0);
    lemma_pt_ext(a2, a3, cx.gh@.ps, *x);
    assert(c < a3.ns@.len());
    assert(pt_in(a3.ns@, *w));
    lemma_ms_view(a1.ns@, cx.stk, m1, m2);
    lemma_ms_view(a2.ns@, cx.stk, m1, m3);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, f0, m0, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, l, r)
        implies good(cx, cuts, a0.ns@, q, a3.ns@, z, lay, s0, s, r, PT::Lk(ls, w)) by {
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && gos(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
        assert(facts_ok(a1.ns@, q, f0) && facts_ok(a2.ns@, q, f0));
        assert(q.vars.len() > 0) by { reveal(mrel); }
        lemma_ext_val(a1, a2, q, c);
        lemma_left_l_ext(cx, a0, a1, q, l, r);
        lemma_left_l_ext(cx, a0, a2, q, l, r);
        if val(a1.ns@, q, c) == 1 {
            assert(facts_ok(a1.ns@, q, f1));
            assert(mrel(a1.ns@, q, lay, s0, m2, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
            assert(at(cx, a1.ns@, f1, m2, q, z, lay, s0, s2));
            lemma_good_ext(cx, cuts, a1.ns@, q, a2, a3, z, lay, s0, s2, r, *x);
        } else {
            assert(facts_ok(a2.ns@, q, f2));
            lemma_mrel_ext(a1, a2, cx.stk, m1, q, lay, s0, s2);
            assert(mrel(a2.ns@, q, lay, s0, m3, s2) == mrel(a2.ns@, q, lay, s0, m1, s2));
            assert(at(cx, a2.ns@, f2, m3, q, z, lay, s0, s2));
            lemma_good_back(cx, cuts, a1, a2, q, a3.ns@, z, lay, s0, s2, r, *y);
        }
        lemma_good_if(cx, cuts, a1, q, a3, z, lay, s0, s2, r, c, x, y);
        lemma_good_lk(cx, cuts, a1, q, a3, z, lay, s0, s, s2, 1, r, ls, w);
        lemma_good_back(cx, cuts, a0, a1, q, a3.ns@, z, lay, s0, s, r, PT::Lk(ls, w));
    }
}

} // verus!
