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
use crate::tv_shape::*;
use crate::tv_step::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::{Frame, Val};
use vstd::prelude::*;

verus! {

pub use crate::tv_ret::RK;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::ret_val;
use crate::tv_ret::x_ret_val;

/// The function: its code bytes, from image offset `sym` on, its stack bound and its result.
pub struct Cx { pub code: Vec<u8>, pub sym: u64, pub stk: u64, pub rk: RK, pub en: Ends, pub gs: Vec<Rg> }

/// `z` is the function entered in `s0` at `lay`, its bytes in place.
pub open spec fn fixed(cx: Cx, q: Rho, z: Fix, lay: Layout, s0: MState) -> bool {
    &&& z.at == lay.base + cx.sym && z.bs == cx.code@ && z.ret == lay.ret && z.rsp0 == lay.rsp && z.ctx.fs == lay.fs
    &&& code_in(z, s0.mem, s0.wr)
    &&& cx.stk <= lay.stk && q.gs == cx.gs@
}

/// `s2` is a return to the entry's caller with the MIR result of `fr` where `rk` and `en` say, and what `en` says of the `&mut` slots; it
/// wrote nothing but its stack and the exclusive regions of `gs`.
pub open spec fn at_ret(rk: RK, en: Ends, gs: Seq<Rg>, fr: Frame, lay: Layout, s0: MState, s2: MState) -> bool {
    &&& s2.rip == lay.ret && s2.gpr[4] == wrap(lay.rsp + 8) && !s2.df && state_ok(s2)
    &&& s2.gpr[3] == s0.gpr[3] && s2.gpr[5] == s0.gpr[5] && forall|j: int| 12 <= j < 16 ==> #[trigger] s2.gpr[j] == s0.gpr[j]
    &&& mem_rel(lay, s0, s2) && ends_ok(en, gs, fr, lay, s0, s2)
    &&& fr.locals.len() > 0 && fr.slots.len() == rk.slots
    &&& ret_val(rk, fr.locals[0], lay, s2)
}

/// The segment's end `en` is one the MIR path, ended in `g` at block `at` or at a return, may have.
pub open spec fn arrives(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, en: XE, s2: MState) -> bool {
    match (en, at) {
        (XE::End, None) => at_ret(cx.rk, cx.en, cx.gs@, sframe(ns, q, g), lay, s0, s2),
        (XE::Goto(c, ids), Some(bb)) => c < cuts.len() && cuts[c as int].bb == bb && ids.len() == cuts[c as int].src@.len()
            && at_cut(cuts[c as int], enter_q(ns, q, ids, g), lay, s0, sframe(ns, q, g), s2),
        _ => false,
    }
}

pub open spec fn ends_at(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, w: XT, s: MState, s2: MState, n: nat) -> bool {
    goes(z, s, s2, xend(ns, q, w).0, n) && arrives(cx, cuts, ns, q, lay, s0, g, at, xend(ns, q, w).1, s2)
}

/// From `s`, the path `q` takes in `w` is run, with `w`'s leaks, to its end.
pub open spec fn lands(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, w: XT, s: MState) -> bool {
    exists|s2: MState, n: nat| #[trigger] ends_at(z, cx, cuts, ns, q, lay, s0, g, at, w, s, s2, n)
}

/// **What the machine explorer claims** of `w`, from the state `m` under `facts`.
pub open spec fn mx_right(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, g: SF, at: Option<usize>, n1: Seq<Node>, w: XT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, q, z, lay, s0) && facts_ok(n0, q, facts) && #[trigger] msim(n0, q, lay, s0, m, s)
        ==> lands(z, cx, cuts, n1, q, lay, s0, g, at, w, s)
}

pub open spec fn cuts_in(cuts: Seq<Cut>, stk: u64) -> bool { forall|c: int| 0 <= c < cuts.len() ==> cut_in(#[trigger] cuts[c], stk) }

pub proof fn lemma_lands_ext(a: Arena, b: Arena, z: Fix, cx: Cx, cuts: Seq<Cut>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, w: XT, s: MState)
    requires ext(a, b), xt_in(a.ns@, w), sf_in(a.ns@, g), lands(z, cx, cuts, a.ns@, q, lay, s0, g, at, w, s),
    ensures lands(z, cx, cuts, b.ns@, q, lay, s0, g, at, w, s),
{
    lemma_xt_ext(a, b, w);
    lemma_sframe_ext(a, b, g);
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(z, cx, cuts, a.ns@, q, lay, s0, g, at, w, s, s2, n);
    let en = xend(a.ns@, q, w).1;
    if let XE::Goto(c, ids) = en {
        lemma_goto_in(a.ns@, q, w);
        assert(next_vars(b.ns@, q, ids) =~= next_vars(a.ns@, q, ids)) by {
            assert forall|k: int| 0 <= k < ids.len() implies val(b.ns@, q, #[trigger] ids[k]) == val(a.ns@, q, ids[k]) by { lemma_ext_val(a, b, q, ids[k]); }
        }
    }
    assert(sframe(b.ns@, q, g).locals == sframe(a.ns@, q, g).locals);
    assert(enter_q(b.ns@, q, seq![], g).vals == enter_q(a.ns@, q, seq![], g).vals);
    assert(ends_at(z, cx, cuts, b.ns@, q, lay, s0, g, at, w, s, s2, n));
}

proof fn lemma_goto_in(ns: Seq<Node>, q: Rho, w: XT)
    requires xt_in(ns, w),
    ensures xend(ns, q, w).1 matches XE::Goto(_, ids) ==> ids_in(ns, ids),
    decreases w,
{
    match w {
        XT::Lk(_, x) => lemma_goto_in(ns, q, *x),
        XT::If(_, x, y) => { lemma_goto_in(ns, q, *x); lemma_goto_in(ns, q, *y); },
        _ => {},
    }
}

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
pub proof fn lemma_code(gs: Seq<Rg>, z: Fix, lay: Layout, s0: MState, s: MState)
    requires code_in(z, s0.mem, s0.wr), mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), same_off(gs, lay, s0, s.mem),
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
    }
}

#[verifier::spinoff_prover]
proof fn lemma_exec_sys(fs: u64, l: nat, s: MState)
    ensures step_instr(fs, Instr::Syscall, l, s) is None,
{
}

/// One step at image offset `p`, which is not the return.
#[verifier::spinoff_prover]
pub proof fn lemma_step1(z: Fix, lay: Layout, s: MState, p: u64, o: int, i: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        code_in(z, s.mem, s.wr), z.at == lay.base + (p - o), 0 <= o, o + 15 <= z.bs.len(), at_pc(lay, p, s),
        dec(at15(z.bs, o), p) == Some((i, l)),
        s.gpr[4] != wrap(z.rsp0 + 8),
        step_instr(z.ctx.fs, rebased(lay.base, i), l, s) == Some((s2, ev)),
    ensures goes(z, s, s2, ev, 1),
{
    hide(dec);
    hide(step_instr);
    hide(rebased);
    assert(1 <= l <= 15) by { reveal(dec); }
    assert(s.rip == pc(z, o));
    lemma_rebase(at15(z.bs, o), p, lay.base, i, l);
    lemma_fetch(z, s, o);
    let j = rebased(lay.base, i);
    if j is Syscall { lemma_exec_sys(z.ctx.fs, l, s); }
    assert(dec(window(z.ctx, s), s.rip) == Some((j, l)));
    assert(step(z.ctx, s) == Some((s2, ev)));
    lemma_step2(z, s, j, l, s2, ev);
}

#[verifier::spinoff_prover]
proof fn lemma_step2(z: Fix, s: MState, j: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires dec(window(z.ctx, s), s.rip) == Some((j, l)), !(j is Syscall), step(z.ctx, s) == Some((s2, ev)), s.gpr[4] != wrap(z.rsp0 + 8),
    ensures goes(z, s, s2, ev, 1),
{
    hide(dec);
    hide(step);
    reveal(goes);
    assert forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + 1) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k, n);
        RunOut { trace: ev + r.trace, calls: r.calls, end: r.end }
    } by {
        assert((n + 1 - 1) as nat == n);
    }
}

/// `rsp` is `rsp0 + c`, `c` not 8, so that the run is not at its return.
fn rsp_ok(a: &Arena, i: usize) -> (r: bool)
    requires a.wf(), a.has(i),
    ensures r ==> forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, i) != wrap(q.vars[3] + 8),
{
    match a.ns[i] {
        Node::Var(V_RSP) => true,
        Node::Bin(Op::Add, x, y) => {
            proof { lemma_node_bin(*a, i, Op::Add, x, y); }
            match (a.ns[x], as_const(a, y)) {
                (Node::Var(V_RSP), Some(c)) => {
                    proof { lemma_node_const(*a, y, c); }
                    c != 8
                },
                _ => false,
            }
        },
        _ => false,
    }
}

// ---- facts ----

/// Records that `t` has the value `v`, and what that says of the comparison under a negation.
pub fn add_fact(a: &Arena, facts: &mut Vec<Fact>, t: usize, v: u64)
    requires a.wf(), a.has(t), facts_in(a.ns@, old(facts)@),
    ensures
        facts_in(a.ns@, final(facts)@), final(facts)@.len() >= old(facts)@.len(), final(facts)@.take(old(facts)@.len() as int) == old(facts)@,
        forall|q: Rho| #[trigger] facts_ok(a.ns@, q, final(facts)@) <== facts_ok(a.ns@, q, old(facts)@) && val(a.ns@, q, t) == v,
{
    let ghost f0 = facts@;
    facts.push(Fact { t, v });
    proof { assert(facts@.take(f0.len() as int) =~= f0); }
    if let Node::Bin(Op::Eq, x, y) = a.ns[t] {
        proof { lemma_node_bin(*a, t, Op::Eq, x, y); }
        if let Some(c) = as_const(a, y) {
            proof { lemma_node_const(*a, y, c); }
            if v == 1 {
                facts.push(Fact { t: x, v: c });
                proof { assert(facts@.take(f0.len() as int) =~= f0); }
            } else if v == 0 && c == 0 && cmp_node(a, x) {
                facts.push(Fact { t: x, v: 1 });
                proof { assert(facts@.take(f0.len() as int) =~= f0); }
            }
        }
    }
}

/// Results `simp1` already has, by the id of the term modulo the length: (term, result), or `usize::MAX` for none. A term is a graph with much
/// sharing (13 multiplications of a byte by 8 steps in `sbox_ct`), a tree of it has more nodes than can be visited.
pub open spec fn memo_ok(ns: Seq<Node>, facts: Seq<Fact>, c: Seq<(usize, usize)>) -> bool {
    &&& c.len() == MEMO
    &&& forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX ==> c[k].0 < ns.len() && c[k].1 < ns.len()
        && forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, c[k].1) == val(ns, q, c[k].0)
}

pub const MEMO: usize = 4096;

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
    if matches!(a.ns[i], Node::Const(_) | Node::Var(_) | Node::Load(_, _)) { return i; }
    let mut c: Vec<(usize, usize)> = Vec::with_capacity(MEMO);
    while c.len() < MEMO
        invariant c.len() <= MEMO, forall|k: int| 0 <= k < c.len() ==> (#[trigger] c@[k]).0 == usize::MAX,
        decreases MEMO - c.len(),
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
    decreases fuel, 1nat,
{
    let ghost a0 = *a;
    let e = c[i % MEMO];
    proof { lemma_ext(a0, a0); }
    if e.0 == i && i != usize::MAX { return e.1; }
    let r = simp2(a, facts, i, fuel, c);
    proof { lemma_facts_ext(a0, *a, facts@); }
    let ghost c1 = c@;
    c.set(i % MEMO, (i, r));
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, facts@) implies #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i) by {
            assert(facts_ok(a0.ns@, q, facts@));
            lemma_ext_val(a0, *a, q, i);
        }
        assert forall|k: int| 0 <= k < c@.len() && (#[trigger] c@[k]).0 != usize::MAX implies c@[k].0 < a.ns@.len() && c@[k].1 < a.ns@.len()
            && forall|q: Rho| facts_ok(a.ns@, q, facts@) ==> #[trigger] val(a.ns@, q, c@[k].1) == val(a.ns@, q, c@[k].0) by {
            if k != i as int % MEMO as int { assert(c@[k] == c1[k]); }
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
    decreases fuel, 0nat,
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
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Bin(op, x, y) => {
            proof { lemma_node_bin(a0, i, op, x, y); }
            let u = simp1(a, facts, x, fuel - 1, c);
            let ghost a1 = *a;
            proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
            let v = simp1(a, facts, y, fuel - 1, c);
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
            let r = bin(a, op, u, v, 8);
            let ghost (a3, r3) = (*a, r);
            let r = crate::tv_rule_or::gather(a, r);
            let ghost (a4, r4) = (*a, r);
            let r = crate::tv_rule_msk::masks(a, r);
            proof {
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
                    assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
                    assert(val(a2.ns@, q, u) == val(a1.ns@, q, u));
                    assert(val(a1.ns@, q, y) == val(a0.ns@, q, y));
                    assert(val(a2.ns@, q, v) == val(a1.ns@, q, y));
                }
            }
            r
        },
        Node::Low(n, x) => {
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
        },
        _ => i,
    }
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
    u == v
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

/// The state after the RET that pops the entry's return address is a proper return.
fn ret_ok(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &MS, g: &SF) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), sf_in(old(a).ns@, *g), facts_in(old(a).ns@, facts@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, lay: Layout, s0: MState, s: MState| cx.stk <= lay.stk && q.gs == cx.gs@ && facts_ok(old(a).ns@, q, facts@) && #[trigger] stepped(old(a).ns@, q, lay, s0, *m, Go::Ret, s)
            ==> at_ret(cx.rk, cx.en, cx.gs@, sframe(old(a).ns@, q, *g), lay, s0, s),
{
    let ghost a0 = *a;
    if !(reg_kept(a, m, 3) && reg_kept(a, m, 5) && reg_kept(a, m, 12) && reg_kept(a, m, 13) && reg_kept(a, m, 14) && reg_kept(a, m, 15)) { return false; }
    if g.locals.len() == 0 || g.slots.len() != cx.rk.slots || cx.en.res.is_some() || cx.en.muts.len() > 0 { return false; }
    proof { assert(sv_in(a.ns@, g.locals@[0])); }
    let ok = x_ret_val(&cx.rk, a, facts, &cx.gs, m, &g.locals[0], Ghost(cx.stk));
    proof {
        if ok {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| cx.stk <= lay.stk && q.gs == cx.gs@ && facts_ok(a0.ns@, q, facts@) && #[trigger] stepped(a0.ns@, q, lay, s0, *m, Go::Ret, s)
                implies at_ret(cx.rk, cx.en, cx.gs@, sframe(a0.ns@, q, *g), lay, s0, s) by {
                assert forall|j: int| 0 <= j < 16 && a0.ns@[#[trigger] m.g@[j] as int] == Node::Var((V_GPR + j) as usize) && m.g@[j] < a0.ns@.len() implies s.gpr[j] == s0.gpr[j] by {
                    assert(q.vars[V_GPR + j] == s0.gpr[j]);
                }
                assert(s.gpr[3] == s0.gpr[3] && s.gpr[5] == s0.gpr[5]) by { let _ = (m.g@[3], m.g@[5]); }
                assert forall|j: int| 12 <= j < 16 implies #[trigger] s.gpr[j] == s0.gpr[j] by { let _ = m.g@[j]; }
                assert(s.gpr[0] == val(a0.ns@, q, m.g@[0]));
                assert(sframe(a0.ns@, q, *g).slots.len() == g.slots@.len() && sframe(a0.ns@, q, *g).locals.len() == g.locals@.len());
                assert(s.gpr[2] == val(a0.ns@, q, m.g@[2]));
                assert(sframe(a0.ns@, q, *g).locals[0] == sval(a0.ns@, q, g.locals@[0]));
            }
        }
    }
    ok
}

// ---- the explorer ----

pub fn ms_clone(m: &MS, pc: u64) -> (r: MS)
    ensures r.g@ == m.g@, r.fl == m.fl, r.stk@ == m.stk@, r.pc == pc, r.log@ == m.log@, r.x@ == m.x@,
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
    MS { g, fl: m.fl, stk, pc, log, x }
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

proof fn lemma_lands_goto(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, bb: usize, c: usize, ids: Vec<usize>, s: MState)
    requires c < cuts.len(), cuts[c as int].bb == bb, ids@.len() == cuts[c as int].src@.len(),
        at_cut(cuts[c as int], enter_q(ns, q, ids@, g), lay, s0, sframe(ns, q, g), s),
    ensures lands(z, cx, cuts, ns, q, lay, s0, g, Some(bb), XT::Goto(c, ids), s),
{
    lemma_goes_refl(z, s);
    assert(ends_at(z, cx, cuts, ns, q, lay, s0, g, Some(bb), XT::Goto(c, ids), s, s, 0));
}

/// A step in front of a path.
proof fn lemma_lands_step(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, ls: Vec<SL>, w: Box<XT>, s: MState, s1: MState)
    requires goes(z, s, s1, sl_vals(ns, q, ls@), 1), lands(z, cx, cuts, ns, q, lay, s0, g, at, *w, s1),
    ensures lands(z, cx, cuts, ns, q, lay, s0, g, at, XT::Lk(ls, w), s),
{
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(z, cx, cuts, ns, q, lay, s0, g, at, *w, s1, s2, n);
    lemma_goes_trans(z, s, s1, s2, sl_vals(ns, q, ls@), 1, xend(ns, q, *w).0, n);
    assert(ends_at(z, cx, cuts, ns, q, lay, s0, g, at, XT::Lk(ls, w), s, s2, 1 + n));
}

pub proof fn lemma_lands_if(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, at: Option<usize>, c: usize, x: Box<XT>, y: Box<XT>, s: MState)
    requires lands(z, cx, cuts, ns, q, lay, s0, g, at, if val(ns, q, c) != 0 { *x } else { *y }, s),
    ensures lands(z, cx, cuts, ns, q, lay, s0, g, at, XT::If(c, x, y), s),
{
    let w = if val(ns, q, c) != 0 { *x } else { *y };
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(z, cx, cuts, ns, q, lay, s0, g, at, w, s, s2, n);
    assert(ends_at(z, cx, cuts, ns, q, lay, s0, g, at, XT::If(c, x, y), s, s2, n));
}

proof fn lemma_lands_ret(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, g: SF, s: MState)
    requires at_ret(cx.rk, cx.en, cx.gs@, sframe(ns, q, g), lay, s0, s),
    ensures lands(z, cx, cuts, ns, q, lay, s0, g, None, XT::End, s),
{
    lemma_goes_refl(z, s);
    assert(ends_at(z, cx, cuts, ns, q, lay, s0, g, None, XT::End, s, s, 0));
}

/// The step at `m.pc`: the new symbolic state, its leaks, and that every state `m` describes takes it.
pub open spec fn fetched(cx: Cx, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, go: Go, ls: Seq<SL>) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, q, z, lay, s0) && facts_ok(n0, q, fs) && #[trigger] msim(n0, q, lay, s0, m0, s)
        ==> exists|s2: MState| #[trigger] stepped(n1, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(n1, q, ls), 1)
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
    let ghost (a0, m0) = (*a, *m);
    let p = m.pc;
    if p < cx.sym || cx.code.len() < 15 || p - cx.sym > (cx.code.len() - 15) as u64 { return None; }
    proof { assert(m.g@[4] < a.ns@.len()); }
    if !rsp_ok(a, m.g[4]) { return None; }
    let o = (p - cx.sym) as usize;
    let bs = vstd::slice::slice_subrange(cx.code.as_slice(), o, o + 15);
    proof { assert(bs@ =~= at15(cx.code@, o as int)); }
    let (i, l) = match decode(bs, p) { Some(x) => x, None => return None };
    if l < 1 || l > 15 { return None; }
    match sym_step(a, cx.stk, &cx.gs, facts, m, &i, l as u64) {
        Some((go, ls)) => {
            proof {
                assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(*cx, q, z, lay, s0) && facts_ok(a0.ns@, q, facts@) && #[trigger] msim(a0.ns@, q, lay, s0, m0, s)
                    implies exists|s2: MState| #[trigger] stepped(a.ns@, q, lay, s0, *m, go, s2) && goes(z, s, s2, sl_vals(a.ns@, q, ls@), 1) by {
                    let (s2, tr) = step_instr(lay.fs, rebased(lay.base, i), l as nat, s)->Some_0;
                    lemma_code(q.gs, z, lay, s0, s);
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

/// **The machine explorer.** `at` is the block the MIR path stopped at, `None` for a return; `g` its frame.
pub fn mx(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: MS, g: &SF, at: Option<usize>, fuel: u64) -> (r: Option<XT>)
    requires
        old(a).wf(), ms_in(old(a).ns@, cx.stk, m), sf_in(old(a).ns@, *g), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && xt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, m, *g, at, final(a).ns@, w)
        },
    decreases fuel, 0int,
{
    if fuel == 0 { return None; }
    let ghost (a0, f0) = (*a, facts@);
    if let Some(bb) = at {
        if let Some(c) = cut_at(cuts, bb, m.pc) {
            proof { assert(cut_in(cuts@[c as int], cx.stk)); }
            let ids = match enter(&cuts[c], cx.stk, a, facts, &m, g) { Some(ids) => ids, None => return None };
            proof {
                lemma_sframe_ext(a0, *a, *g);
                assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(*cx, q, z, lay, s0) && facts_ok(a0.ns@, q, f0) && #[trigger] msim(a0.ns@, q, lay, s0, m, s)
                    implies lands(z, *cx, cuts@, a.ns@, q, lay, s0, *g, at, XT::Goto(c, ids), s) by {
                    assert(sframe(a.ns@, q, *g) == sframe(a0.ns@, q, *g));
                    lemma_lands_goto(z, *cx, cuts@, a.ns@, q, lay, s0, *g, bb, c, ids, s);
                }
            }
            return Some(XT::Goto(c, ids));
        }
    }
    let mut m = m;
    let ghost m0 = m;
    if let Some((t, ks)) = crate::tv_case::cases(cx, a, facts, &m) {
        let ghost ac = *a;
        proof { lemma_facts_ext(a0, ac, f0); lemma_ms_ext(a0, ac, cx.stk, m0); lemma_sframe_ext(a0, ac, *g); }
        let w = match crate::tv_case::mx_cases(cx, cuts, a, facts, &m, g, at, t, &ks, 0, fuel - 1) { Some(w) => w, None => return None };
        proof { lemma_ext_trans(a0, ac, *a); crate::tv_case::lemma_weaker(*cx, cuts@, a0, ac, *a, f0, f0, m0, *g, at, w); }
        return Some(w);
    }
    proof { lemma_ext(*a, a0); assert(a.ns@ == a0.ns@); }
    let keep = if crate::tv_case::at_c3(cx, &m) { Some(ms_clone(&m, m.pc)) } else { None };
    let (go, ls) = match one(cx, a, facts, &mut m) { Some(x) => x, None => return None };
    let ghost (a1, m1) = (*a, m);
    proof { lemma_sframe_ext(a0, a1, *g); lemma_facts_ext(a0, a1, f0); }
    match go {
        Go::Ret => {
            if at.is_some() { return None; }
            if !ret_ok(cx, a, facts, &m, g) {
                let ghost ar = *a;
                proof { lemma_ext_trans(a0, a1, ar); lemma_facts_ext(a0, ar, f0); }
                let mk = match keep { Some(mk) => mk, None => return None };
                let (t, ks) = match crate::tv_case::a_byte(a, facts) { Some(x) => x, None => return None };
                let ghost ac = *a;
                proof {
                    lemma_ext_trans(a0, ar, ac);
                    lemma_facts_ext(a0, ac, f0);
                    lemma_sframe_ext(a0, ac, *g);
                    lemma_ms_view(a0.ns@, cx.stk, m0, mk);
                    lemma_ms_ext(a0, ac, cx.stk, mk);
                    lemma_ms_ext(a0, ac, cx.stk, m0);
                }
                let w = match crate::tv_case::mx_cases(cx, cuts, a, facts, &mk, g, at, t, &ks, 0, fuel - 1) { Some(w) => w, None => return None };
                proof {
                    lemma_ext_trans(a0, ac, *a);
                    crate::tv_case::lemma_ms_same(ac.ns@, *cx, cuts@, f0, m0, *g, at, a.ns@, w);
                    crate::tv_case::lemma_weaker(*cx, cuts@, a0, ac, *a, f0, f0, m0, *g, at, w);
                }
                return Some(w);
            }
            let e = Box::new(XT::End);
            let w = XT::Lk(ls, e);
            proof {
                assert(xt_in(a.ns@, *e));
                lemma_sls_ext(a1, *a, ls@);
                lemma_sframe_ext(a1, *a, *g);
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(*cx, q, z, lay, s0) && facts_ok(a0.ns@, q, f0) && #[trigger] msim(a0.ns@, q, lay, s0, m0, s)
                    implies lands(z, *cx, cuts@, a.ns@, q, lay, s0, *g, at, w, s) by {
                    let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
                    assert(facts_ok(a1.ns@, q, f0));
                    assert(cx.stk <= lay.stk && q.gs == cx.gs@);
                    assert(at_ret(cx.rk, cx.en, cx.gs@, sframe(a1.ns@, q, *g), lay, s0, s2));
                    assert(sframe(a.ns@, q, *g) == sframe(a1.ns@, q, *g));
                    lemma_lands_ret(z, *cx, cuts@, a.ns@, q, lay, s0, *g, s2);
                    assert(sl_vals(a.ns@, q, ls@) == sl_vals(a1.ns@, q, ls@));
                    lemma_lands_step(z, *cx, cuts@, a.ns@, q, lay, s0, *g, at, ls, e, s, s2);
                }
            }
            let r = w;
            proof { assert(facts@ == f0); assert(a.wf()); assert(ext(a0, *a)); assert(xt_in(a.ns@, r)); assert(mx_right(*cx, cuts@, a0.ns@, f0, m0, *g, at, a.ns@, r)); }
            Some(r)
        },
        Go::On => {
            let x = match mx(cx, cuts, a, facts, m, g, at, fuel - 1) { Some(x) => x, None => return None };
            let b = Box::new(x);
            proof { lemma_after(*cx, cuts@, a0, a1, *a, f0, f0, m0, m1, m1, go, ls, *g, at, b); }
            let r = XT::Lk(ls, b);
            proof { assert(facts@ == f0); assert(a.wf()); assert(ext(a0, *a)); assert(xt_in(a.ns@, r)); assert(mx_right(*cx, cuts@, a0.ns@, f0, m0, *g, at, a.ns@, r)); }
            Some(r)
        },
        Go::Br { c, t, f } => {
            match crate::tv_case::decide(a, facts, c) {
                Some(v) => {
                    if v > 1 { return None; }
                    let m2 = ms_clone(&m, if v == 1 { t } else { f });
                    let ghost m2v = m2;
                    let x = match mx(cx, cuts, a, facts, m2, g, at, fuel - 1) { Some(x) => x, None => return None };
                    let b = Box::new(x);
                    proof { lemma_after(*cx, cuts@, a0, a1, *a, f0, f0, m0, m1, m2v, go, ls, *g, at, b); }
                    let r = XT::Lk(ls, b);
                    proof { assert(facts@ == f0); assert(a.wf()); assert(ext(a0, *a)); assert(xt_in(a.ns@, r)); assert(mx_right(*cx, cuts@, a0.ns@, f0, m0, *g, at, a.ns@, r)); }
                    Some(r)
                },
                None => {
                    let n0 = facts.len();
                    add_fact(a, facts, c, 1);
                    let ghost f1 = facts@;
                    let m2 = ms_clone(&m, t);
                    let ghost m2v = m2;
                    let x = match mx(cx, cuts, a, facts, m2, g, at, fuel - 1) { Some(x) => x, None => return None };
                    let ghost a2 = *a;
                    facts.truncate(n0);
                    proof { assert(facts@ =~= f0); lemma_facts_ext(a1, a2, f0); }
                    add_fact(a, facts, c, 0);
                    let ghost f2 = facts@;
                    let m3 = ms_clone(&m, f);
                    let ghost m3v = m3;
                    proof { lemma_ms_ext(a1, a2, cx.stk, m1); lemma_ms_view(a2.ns@, cx.stk, m1, m3v); lemma_sframe_ext(a1, a2, *g); }
                    let y = match mx(cx, cuts, a, facts, m3, g, at, fuel - 1) { Some(y) => y, None => return None };
                    facts.truncate(n0);
                    proof { assert(facts@ =~= f0); }
                    let (bx, by_) = (Box::new(x), Box::new(y));
                    let w = Box::new(XT::If(c, bx, by_));
                    proof {
                        lemma_xt_ext(a2, *a, *bx);
                        lemma_ext_trans(a1, a2, *a);
                        lemma_split(*cx, cuts@, a0, a1, a2, *a, f0, f1, f2, m0, m1, m2v, m3v, go, ls, *g, at, bx, by_);
                        assert(go->c == c);
                        assert(w == Box::new(XT::If(go->c, bx, by_)));
                    }
                    let r = XT::Lk(ls, w);
                    proof {
                        assert(xt_in(a.ns@, r));
                        assert(mx_right(*cx, cuts@, a0.ns@, f0, m0, *g, at, a.ns@, r));
                    }
                    Some(r)
                },
            }
        },
    }
}

/// `ms_in` and `mrel` see only the views.
pub proof fn lemma_ms_view(ns: Seq<Node>, stk: u64, m: MS, m2: MS)
    requires m2.g@ == m.g@, m2.fl == m.fl, m2.stk@ == m.stk@, m2.log@ == m.log@, m2.x@ == m.x@,
    ensures
        ms_in(ns, stk, m) ==> ms_in(ns, stk, m2),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(ns, q, lay, s0, m2, s) == mrel(ns, q, lay, s0, m, s),
{
}

/// One step, then the rest from the state `m2` it leads to.
proof fn lemma_after(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, f1: Seq<Fact>, m0: MS, m1: MS, m2: MS, go: Go, ls: Vec<SL>, g: SF, at: Option<usize>, w: Box<XT>)
    requires
        ext(a0, a1), ext(a1, a2), sls_in(a1.ns@, ls@), facts_in(a0.ns@, f0), f1 == f0,
        fetched(cx, f0, a0.ns@, m0, a1.ns@, m1, go, ls@),
        m2.g@ == m1.g@, m2.fl == m1.fl, m2.stk@ == m1.stk@, m2.log@ == m1.log@, m2.x@ == m1.x@,
        (go is On && m2.pc == m1.pc)
            || (go matches Go::Br { c, t, f } && forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) ==> m2.pc == (if val(a1.ns@, q, c) == 1 { t } else { f })),
        mx_right(cx, cuts, a1.ns@, f1, m2, g, at, a2.ns@, *w), xt_in(a2.ns@, *w),
    ensures
        ext(a0, a2), xt_in(a2.ns@, XT::Lk(ls, w)),
        mx_right(cx, cuts, a0.ns@, f0, m0, g, at, a2.ns@, XT::Lk(ls, w)),
{
    lemma_ext_trans(a0, a1, a2);
    lemma_sls_ext(a1, a2, ls@);
    lemma_facts_ext(a0, a1, f0);
    lemma_ms_view(a1.ns@, cx.stk, m1, m2);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, q, z, lay, s0) && facts_ok(a0.ns@, q, f0) && #[trigger] msim(a0.ns@, q, lay, s0, m0, s)
        implies lands(z, cx, cuts, a2.ns@, q, lay, s0, g, at, XT::Lk(ls, w), s) by {
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
        assert(facts_ok(a1.ns@, q, f0));
        assert(mrel(a1.ns@, q, lay, s0, m2, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
        assert(msim(a1.ns@, q, lay, s0, m2, s2));
        assert(sl_vals(a2.ns@, q, ls@) == sl_vals(a1.ns@, q, ls@));
        lemma_lands_step(z, cx, cuts, a2.ns@, q, lay, s0, g, at, ls, w, s, s2);
    }
}

/// One conditional branch, then both sides, each under its fact.
proof fn lemma_split(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, a3: Arena, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>, m0: MS, m1: MS, m2: MS, m3: MS, go: Go,
    ls: Vec<SL>, g: SF, at: Option<usize>, x: Box<XT>, y: Box<XT>)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), sls_in(a1.ns@, ls@), facts_in(a0.ns@, f0), sf_in(a0.ns@, g), ms_in(a1.ns@, cx.stk, m1),
        fetched(cx, f0, a0.ns@, m0, a1.ns@, m1, go, ls@),
        m2.g@ == m1.g@, m2.fl == m1.fl, m2.stk@ == m1.stk@, m2.log@ == m1.log@, m2.x@ == m1.x@, m3.log@ == m1.log@, m3.x@ == m1.x@, m3.g@ == m1.g@, m3.fl == m1.fl, m3.stk@ == m1.stk@,
        go matches Go::Br { c, t, f } && a1.has(c) && m2.pc == t && m3.pc == f
            && (forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f1) <== facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) == 1)
            && (forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, f2) <== facts_ok(a2.ns@, q, f0) && val(a2.ns@, q, c) == 0),
        mx_right(cx, cuts, a1.ns@, f1, m2, g, at, a2.ns@, *x), xt_in(a2.ns@, *x),
        mx_right(cx, cuts, a2.ns@, f2, m3, g, at, a3.ns@, *y), xt_in(a3.ns@, *y),
    ensures
        ext(a0, a3), xt_in(a3.ns@, XT::Lk(ls, Box::new(XT::If(go->c, x, y)))),
        mx_right(cx, cuts, a0.ns@, f0, m0, g, at, a3.ns@, XT::Lk(ls, Box::new(XT::If(go->c, x, y)))),
{
    let c = go->c;
    let w = Box::new(XT::If(c, x, y));
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_trans(a1, a2, a3);
    lemma_ext_trans(a0, a1, a3);
    lemma_sls_ext(a1, a3, ls@);
    lemma_xt_ext(a2, a3, *x);
    lemma_facts_ext(a0, a1, f0);
    lemma_facts_ext(a1, a2, f0);
    lemma_sframe_ext(a0, a2, g);
    lemma_ms_view(a1.ns@, cx.stk, m1, m2);
    lemma_ms_view(a2.ns@, cx.stk, m1, m3);
    assert(xt_in(a3.ns@, *w));
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, q, z, lay, s0) && facts_ok(a0.ns@, q, f0) && #[trigger] msim(a0.ns@, q, lay, s0, m0, s)
        implies lands(z, cx, cuts, a3.ns@, q, lay, s0, g, at, XT::Lk(ls, w), s) by {
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, ls@), 1);
        assert(facts_ok(a1.ns@, q, f0) && facts_ok(a2.ns@, q, f0));
        lemma_ext_val(a1, a2, q, c);
        lemma_ext_val(a1, a3, q, c);
        if val(a1.ns@, q, c) == 1 {
            assert(facts_ok(a1.ns@, q, f1));
            assert(mrel(a1.ns@, q, lay, s0, m2, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
            assert(msim(a1.ns@, q, lay, s0, m2, s2));
            lemma_lands_ext(a2, a3, z, cx, cuts, q, lay, s0, g, at, *x, s2);
        } else {
            assert(facts_ok(a2.ns@, q, f2));
            lemma_mrel_ext(a1, a2, cx.stk, m1, q, lay, s0, s2);
            assert(mrel(a2.ns@, q, lay, s0, m3, s2) == mrel(a2.ns@, q, lay, s0, m1, s2));
            assert(msim(a2.ns@, q, lay, s0, m3, s2));
        }
        lemma_lands_if(z, cx, cuts, a3.ns@, q, lay, s0, g, at, c, x, y, s2);
        assert(sl_vals(a3.ns@, q, ls@) == sl_vals(a1.ns@, q, ls@));
        lemma_lands_step(z, cx, cuts, a3.ns@, q, lay, s0, g, at, ls, w, s, s2);
    }
}

} // verus!
