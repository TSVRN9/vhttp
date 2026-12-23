//! **`SwitchInt` and `Assert` on terms** (docs/x86/calls.md §2.1, E4): the operand is a number with the term `t` (`ef_val::number`), and each block that MIR may go to is
//! a way with the facts that lead there.
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::tv_term::*;
use ctmir::mir::SwitchTargets;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Operand, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::oper;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, pick, term};
use vstd::prelude::*;

verus! {

/// A block, and the facts beside those of the node that lead there.
pub struct Br { pub facts: Vec<Fact>, pub to: usize }

pub open spec fn brs_in(ns: Seq<Node>, ws: Seq<Br>) -> bool { forall|j: int| 0 <= j < ws.len() ==> facts_in(ns, (#[trigger] ws[j]).facts@) }

/// Of the ways `ws` one is open and goes to `k`.
pub open spec fn open_to(ns: Seq<Node>, q: Rho, ws: Seq<Br>, k: nat) -> bool { exists|j: int| 0 <= j < ws.len() && facts_ok(ns, q, (#[trigger] ws[j]).facts@) && ws[j].to == k }

/// Whatever `t` is, one of the ways is open and goes where the switch goes.
pub open spec fn switched(ns: Seq<Node>, t: usize, tg: SwitchTargets, ws: Seq<Br>) -> bool { forall|q: Rho| open_to(ns, q, ws, pick(tg, #[trigger] val(ns, q, t) as u128)) }

/// Way `y` is that of branch `z`.
spec fn of(y: Br, t: usize, z: (u128, usize)) -> bool { y.to == z.1 && y.facts@ == seq![Fact { t, v: z.0 as u64 }] }

/// The ways of a switch on `t`: `t` is the branch's number, or, on the last, none of the numbers. A number that 64 bits do not hold has no way.
pub fn switch(a: &mut Arena, t: usize, tg: &SwitchTargets) -> (ws: Vec<Br>)
    requires old(a).wf(), old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(t), brs_in(final(a).ns@, ws@), switched(final(a).ns@, t, *tg, ws@),
{
    let ghost a0 = *a;
    let bs = &tg.branches;
    let mut ws: Vec<Br> = Vec::new();
    let mut no: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < bs.len()
        invariant
            i <= bs@.len(), a.wf(), ext(a0, *a), a0.has(t), a.has(t), brs_in(a.ns@, ws@), facts_in(a.ns@, no@),
            forall|k: int| 0 <= k < i && (#[trigger] bs@[k]).0 <= u64::MAX ==> exists|j: int| 0 <= j < ws@.len() && #[trigger] of(ws@[j], t, bs@[k]),
            forall|q: Rho| (forall|k: int| 0 <= k < i ==> (#[trigger] bs@[k]).0 != val(a.ns@, q, t)) ==> #[trigger] facts_ok(a.ns@, q, no@),
        decreases bs.len() - i,
    {
        let (v, to) = bs[i];
        if v <= u64::MAX as u128 {
            let ghost (a1, w0, n0) = (*a, ws@, no@);
            let mut fs: Vec<Fact> = Vec::new();
            fs.push(Fact { t, v: v as u64 });
            let e = bin_c(a, Op::Eq, t, v as u64, 2);
            ws.push(Br { facts: fs, to });
            no.push(Fact { t: e, v: 0 });
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert(fs@ =~= seq![Fact { t, v: v as u64 }]);
                assert(of(ws@[w0.len() as int], t, bs@[i as int]));
                assert forall|k: int| 0 <= k < i + 1 && (#[trigger] bs@[k]).0 <= u64::MAX implies exists|j: int| 0 <= j < ws@.len() && #[trigger] of(ws@[j], t, bs@[k]) by {
                    if k < i { let j = choose|j: int| 0 <= j < w0.len() && #[trigger] of(w0[j], t, bs@[k]); assert(of(ws@[j], t, bs@[k])); }
                }
                assert forall|q: Rho| (forall|k: int| 0 <= k < i + 1 ==> (#[trigger] bs@[k]).0 != val(a.ns@, q, t)) implies #[trigger] facts_ok(a.ns@, q, no@) by {
                    lemma_ext_val(a1, *a, q, t);
                    assert(bs@[i as int].0 != val(a.ns@, q, t));
                    assert(facts_ok(a1.ns@, q, n0));
                    assert forall|k: int| 0 <= k < no@.len() implies val(a.ns@, q, (#[trigger] no@[k]).t) == no@[k].v by { if k < n0.len() { assert(no@[k] == n0[k]); lemma_ext_val(a1, *a, q, n0[k].t); } }
                }
                assert forall|j: int| 0 <= j < ws@.len() implies facts_in(a.ns@, (#[trigger] ws@[j]).facts@) by { if j < w0.len() { assert(facts_in(a1.ns@, w0[j].facts@)); } }
            }
        }
        i += 1;
    }
    let ghost w0 = ws@;
    ws.push(Br { facts: no, to: tg.otherwise });
    proof {
        let ns = a.ns@;
        assert forall|q: Rho| open_to(ns, q, ws@, pick(*tg, #[trigger] val(ns, q, t) as u128)) by {
            let x = val(ns, q, t) as u128;
            lemma_pick(*tg, x);
            if exists|k: int| 0 <= k < bs@.len() && (#[trigger] bs@[k]).0 == x && pick(*tg, x) == bs@[k].1 {
                let k = choose|k: int| 0 <= k < bs@.len() && (#[trigger] bs@[k]).0 == x && pick(*tg, x) == bs@[k].1;
                let j = choose|j: int| 0 <= j < w0.len() && #[trigger] of(w0[j], t, bs@[k]);
                assert(ws@[j] == w0[j]);
                assert(facts_ok(ns, q, ws@[j].facts@));
            } else {
                let j = w0.len() as int;
                assert(ws@[j].facts@ == no@);
                assert(facts_ok(ns, q, ws@[j].facts@));
            }
        }
    }
    ws
}

/// `v`'s bytes are the number `t`, if they are one (what `number` gives).
pub open spec fn numbered(ns: Seq<Node>, q: Rho, t: usize, v: EV) -> bool { v.bs.len() <= 8 && (dec(v.bs) matches Some(x) ==> x == val(ns, q, t)) }

/// Way `j` is open, and `r`, which is `st` at its block, is the configuration `c2`.
pub open spec fn gone(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, ws: Seq<Br>, c2: Cfg, j: int) -> bool {
    0 <= j < ws.len() && facts_ok(ns, q, ws[j].facts@) && forall|r: SSt| #[trigger] jumped(st, ws[j].to, r) ==> st_ok(x, ns, q, r, c2)
}

/// The configuration at block `k` is that of the state after the jump.
proof fn lemma_at(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, ws: Seq<Br>, c: Cfg, fr: EFr, k: nat)
    requires c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), open_to(ns, q, ws, k),
    ensures at(c, x.v.mem, fr, k) matches St::Go(c2) && exists|j: int| #[trigger] gone(x, ns, q, st, ws, c2, j),
{
    let (c1, c2) = (mid(c, x.v.mem, fr), at(c, x.v.mem, fr, k)->Go_0);
    let j = choose|j: int| 0 <= j < ws.len() && facts_ok(ns, q, (#[trigger] ws[j]).facts@) && ws[j].to == k;
    assert forall|r: SSt| #[trigger] jumped(st, ws[j].to, r) implies st_ok(x, ns, q, r, c2) by {
        thm_jumped(x, ns, q, st, r, ws[j].to, c1);
        assert(c1.stk.update(c1.stk.len() - 1, EFr { bb: k, ..c1.stk.last() }) =~= c2.stk);
    }
    assert(gone(x, ns, q, st, ws, c2, j));
}

/// **`SwitchInt` on terms**: undefined, or on along an open way.
pub proof fn thm_switch(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, m: MirCrate, e: EEnv, c: Cfg, b: Body, fr: EFr, d: Operand, tg: SwitchTargets, t: usize, ws: Seq<Br>, v: EV)
    requires
        c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), oper(m, e, b, x.v.mem, fr, d) == Ok::<EV, Er>(v), numbered(ns, q, t, v), switched(ns, t, tg, ws),
    ensures
        match term(m, e, c, b, x.v.mem, fr, TerminatorKind::SwitchInt { discr: d, targets: tg }) {
            St::Go(c2) => exists|j: int| #[trigger] gone(x, ns, q, st, ws, c2, j),
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Invalid), c.io),
        },
{
    lemma_switch(m, e, c, b, x.v.mem, fr, d, tg, v);
    if let Some(n) = dec(v.bs) {
        assert(open_to(ns, q, ws, pick(tg, val(ns, q, t) as u128)));
        lemma_at(x, ns, q, st, ws, c, fr, pick(tg, n as u128));
    }
}

/// `Goto`, and any end without a condition: one way, no facts.
pub fn straight(to: usize) -> (ws: Vec<Br>)
    ensures brs_in(seq![], ws@), forall|ns: Seq<Node>, q: Rho| #[trigger] open_to(ns, q, ws@, to as nat), ws@.len() == 1,
{
    let mut ws: Vec<Br> = Vec::new();
    ws.push(Br { facts: Vec::new(), to });
    proof { assert forall|ns: Seq<Node>, q: Rho| #[trigger] open_to(ns, q, ws@, to as nat) by { assert(facts_ok(ns, q, ws@[0].facts@)); } }
    ws
}

pub proof fn thm_goto(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, m: MirCrate, e: EEnv, c: Cfg, b: Body, fr: EFr, to: usize, ws: Seq<Br>)
    requires c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), open_to(ns, q, ws, to as nat),
    ensures term(m, e, c, b, x.v.mem, fr, TerminatorKind::Goto { target: to }) matches St::Go(c2) && exists|j: int| #[trigger] gone(x, ns, q, st, ws, c2, j),
{
    lemma_at(x, ns, q, st, ws, c, fr, to as nat);
}

/// Where `t` is as the assertion expects it: the fact of that. The facts of the panic are those of `held(.., !expected)`.
pub open spec fn held(ns: Seq<Node>, q: Rho, t: usize, expected: bool) -> bool { (val(ns, q, t) != 0) == expected }

/// The fact that `t` is 0, or is not.
pub fn asserted(a: &mut Arena, t: usize, expected: bool) -> (f: Fact)
    requires old(a).wf(), old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(t), final(a).has(f.t), forall|q: Rho| (#[trigger] val(final(a).ns@, q, f.t) == f.v) == held(final(a).ns@, q, t, expected),
{
    let ghost a0 = *a;
    if !expected { return Fact { t, v: 0 }; }
    let e = bin_c(a, Op::Eq, t, 0, 2);
    proof { assert forall|q: Rho| (#[trigger] val(a.ns@, q, e) == 0) == held(a.ns@, q, t, expected) by { lemma_ext_val(a0, *a, q, t); } }
    Fact { t: e, v: 0 }
}

/// **`Assert` on terms**: undefined, a panic where the operand is not as expected, or on to the target.
pub proof fn thm_assert(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, m: MirCrate, e: EEnv, c: Cfg, b: Body, fr: EFr, k: TerminatorKind, d: Operand, expected: bool, to: usize, t: usize, ws: Seq<Br>, v: EV)
    requires
        k matches TerminatorKind::Assert { cond, expected: y, target, .. } && cond == d && y == expected && target == to,
        c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), oper(m, e, b, x.v.mem, fr, d) == Ok::<EV, Er>(v), numbered(ns, q, t, v), open_to(ns, q, ws, to as nat),
    ensures
        match term(m, e, c, b, x.v.mem, fr, k) {
            St::Go(c2) => held(ns, q, t, expected) && exists|j: int| #[trigger] gone(x, ns, q, st, ws, c2, j),
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Invalid), c.io) || (o == EOut::Stop(Er::Panic, c.io) && !held(ns, q, t, expected)),
        },
{
    lemma_assert(m, e, c, b, x.v.mem, fr, k, d, v, expected, to);
    lemma_at(x, ns, q, st, ws, c, fr, to as nat);
}

} // verus!
