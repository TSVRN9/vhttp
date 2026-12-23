//! Relative step bounds (design §6.3, E2/E3; Task 16 F2, F3). A certificate's potential may rise at a call of a
//! tick-marked fn by `k1 · max(k, 1)`, `k` the tick's amount (`block_rel_ok`, the one new clause; every other
//! terminator owes what it owes in `block_step_ok`, so absolute certificates are relative ones: `lemma_cert_rel`).
//! `theorem_cost_rel`: a returning run takes at most `summary(inputs) + k1 · ticks(trace)` steps, `ticks` summing
//! `max(k, 1)` over the trace's `Tick(k)` events. Recursion needs no rule of its own: the proof is by induction on
//! fuel, as `theorem_cost`'s is, so a recursive call is admitted whenever its certificate pays for it.
//! `theorem_no_mint`: a program with no call of a mint-marked fn emits no `Mint` (F4's conjunct for every root E6
//! admits today; a minting root is refused before any claim).
#[allow(unused_imports)]
use crate::cost::*;
#[allow(unused_imports)]
use crate::ct::*;
#[allow(unused_imports)]
use crate::ct_lemmas::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ ticks and mints of a trace

/// A tick's amount as the bound counts it: `max(k, 1)`. Verus proves `1 <= k` at every call, so on every run Verus
/// admits this is `k`; the model stays faithful for `k == 0` too.
pub open spec fn tick_amt(k: u128) -> nat { if k == 0 { 1 } else { k as nat } }

pub open spec fn ev_ticks(e: Event) -> nat {
    match e { Event::Tick(k) => tick_amt(k), _ => 0 }
}

/// `T`: the ticks of a trace.
pub open spec fn ticks(t: Seq<Event>) -> nat
    decreases t.len(),
{
    if t.len() == 0 { 0 } else { ticks(t.drop_last()) + ev_ticks(t.last()) }
}

pub open spec fn ev_mints(e: Event) -> nat {
    match e { Event::Mint => 1, _ => 0 }
}

/// The `Mint` events of a trace.
pub open spec fn mints(t: Seq<Event>) -> nat
    decreases t.len(),
{
    if t.len() == 0 { 0 } else { mints(t.drop_last()) + ev_mints(t.last()) }
}

pub proof fn lemma_ticks_add(a: Seq<Event>, b: Seq<Event>)
    ensures ticks(a + b) == ticks(a) + ticks(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_ticks_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

pub proof fn lemma_mints_add(a: Seq<Event>, b: Seq<Event>)
    ensures mints(a + b) == mints(a) + mints(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_mints_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_ticks_one(e: Event)
    ensures ticks(seq![e]) == ev_ticks(e),
{
    assert(seq![e].drop_last() =~= Seq::<Event>::empty());
    assert(seq![e].last() == e);
    assert(ticks(Seq::<Event>::empty()) == 0);
    assert(ticks(seq![e]) == ticks(seq![e].drop_last()) + ev_ticks(seq![e].last()));
}

proof fn lemma_mul_le(k1: nat, a: nat, b: nat)
    requires a <= b,
    ensures k1 * a <= k1 * b,
{
    vstd::arithmetic::mul::lemma_mul_inequality(a as int, b as int, k1 as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(k1 as int, a as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(k1 as int, b as int);
}

proof fn lemma_mul_add(k1: nat, a: nat, b: nat)
    ensures k1 * (a + b) == k1 * a + k1 * b,
{
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(k1 as int, a as int, b as int);
}

// ------------------------------------------------------------------ the new certificate clause

/// What a call of fn `g` adds to the caller's potential: `k1 · max(k, 1)` for a tick, `k` its second argument; else 0.
pub open spec fn income(p: Program, k1: nat, g: nat, fr1: Frame, args: Seq<Operand>) -> nat {
    if g < p.fns@.len() && p.fns@[g as int].mark is Tick { k1 * tick_amt(as_int(nth(op_vals(fr1, args), 1))) } else { 0 }
}

/// `block_step_ok` with tick income (the one new clause): at a call of a tick-marked fn the potential may rise by its
/// income; every other terminator owes what it owes in `block_step_ok`.
pub open spec fn block_rel_ok(p: Program, f: nat, b: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat, fr: Frame) -> bool {
    let blk = p.fns@[f as int].blocks@[b as int];
    let k = blk.stmts@.len();
    let fr1 = exec_stmts(blk.stmts@, 0, fr).0;
    let pot = poly_val(fr, c.blocks@[b as int].pot);
    match blk.term {
        Term::Call(Callee::Fn(g), args, dst, next) => {
            let (cf, wb, _) = call_enter(p, g as nat, fr1, args@);
            &&& sums[g as int] is Some
            &&& forall|out: Frame, n: nat| frame_len_ok(out) && n <= poly_val(cf, sums[g as int].unwrap())
                    ==> #[trigger] call_out_ok(c, next as nat, pot + income(p, k1, g as nat, fr1, args@), k, fr1, wb, dst, out, n)
        },
        _ => block_step_ok(p, f, b, c, sums, fr),
    }
}

pub open spec fn cert_rel_sem_ok(p: Program, f: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat) -> bool {
    &&& c.blocks@.len() == p.fns@[f as int].blocks@.len()
    &&& forall|ls: Seq<FnLab>, b: nat, fr: Frame| #![trigger plc(p, ls, f, fr), block_rel_ok(p, f, b, c, sums, k1, fr)]
            b < c.blocks@.len() && ok_prog(p, ls) && plc(p, ls, f, fr)
            && facts_hold(fr, c.blocks@[b as int].facts@) && frame_len_ok(fr)
            ==> block_rel_ok(p, f, b, c, sums, k1, fr)
}

pub open spec fn cert_rel_for(p: Program, f: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat) -> bool {
    &&& cert_rel_sem_ok(p, f, c, sums, k1)
    &&& c.blocks@[0].facts@.len() == 0
    &&& sums[f as int] is Some
    &&& poly_same(sums[f as int].unwrap(), c.blocks@[0].pot)
}

/// Closed, not opaque (RCA 2026-11-16 incident 13): `lemma_all_cert_rel_for` unfolds it.
pub closed spec fn all_cert_rel_for(p: Program, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat) -> bool {
    forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_rel_for(p, g as nat, certs[g], sums, k1)
}

pub proof fn lemma_all_cert_rel_for(p: Program, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat)
    ensures all_cert_rel_for(p, certs, sums, k1)
        == forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_rel_for(p, g as nat, certs[g], sums, k1),
{
}

/// The old clause implies the new one (income is never negative).
pub proof fn lemma_step_rel(p: Program, f: nat, b: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat, fr: Frame)
    requires block_step_ok(p, f, b, c, sums, fr),
    ensures block_rel_ok(p, f, b, c, sums, k1, fr),
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let k = blk.stmts@.len();
    let fr1 = exec_stmts(blk.stmts@, 0, fr).0;
    let pot = poly_val(fr, c.blocks@[b as int].pot);
    if let Term::Call(Callee::Fn(g), args, dst, next) = blk.term {
        let (cf, wb, _) = call_enter(p, g as nat, fr1, args@);
        let inc = income(p, k1, g as nat, fr1, args@);
        assert forall|out: Frame, n: nat| frame_len_ok(out) && n <= poly_val(cf, sums[g as int].unwrap())
            implies #[trigger] call_out_ok(c, next as nat, pot + inc, k, fr1, wb, dst, out, n) by {
            assert(call_out_ok(c, next as nat, pot, k, fr1, wb, dst, out, n));
        }
    }
}

/// Every absolute certificate (`cert_for`, e.g. a counted loop's) is a relative one at any `k1`.
pub proof fn lemma_cert_rel(p: Program, f: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat)
    requires cert_for(p, f, c, sums),
    ensures cert_rel_for(p, f, c, sums, k1),
{
    assert forall|ls: Seq<FnLab>, b: nat, fr: Frame| #![trigger plc(p, ls, f, fr), block_rel_ok(p, f, b, c, sums, k1, fr)]
        b < c.blocks@.len() && ok_prog(p, ls) && plc(p, ls, f, fr)
        && facts_hold(fr, c.blocks@[b as int].facts@) && frame_len_ok(fr)
        implies block_rel_ok(p, f, b, c, sums, k1, fr) by {
        assert(block_step_ok(p, f, b, c, sums, fr));
        lemma_step_rel(p, f, b, c, sums, k1, fr);
    }
}

// ------------------------------------------------------------------ constant summaries

/// No monomial reads an atom: the summary is a constant, `poly_c`.
pub open spec fn poly_const(b: Poly) -> bool {
    forall|i: int| 0 <= i < b.monos@.len() ==> (#[trigger] b.monos@[i]).atoms@.len() == 0
}

pub open spec fn monos_c(ms: Seq<Mono>) -> nat
    decreases ms.len(),
{
    if ms.len() == 0 { 0 } else { ms[0].coef as nat + monos_c(ms.drop_first()) }
}

pub open spec fn poly_c(b: Poly) -> nat { monos_c(b.monos@) }

proof fn lemma_monos_c(fr: Frame, ms: Seq<Mono>)
    requires forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).atoms@.len() == 0,
    ensures monos_val(fr, ms) == monos_c(ms),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let d = ms.drop_first();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).atoms@.len() == 0 by { assert(d[i] == ms[i + 1]); }
        lemma_monos_c(fr, d);
        assert(ms[0].atoms@ =~= Seq::<Atom>::empty());
        assert(atoms_val(fr, ms[0].atoms@) == 1);
        assert(mono_val(fr, ms[0]) == ms[0].coef as nat) by (nonlinear_arith)
            requires mono_val(fr, ms[0]) == ms[0].coef as nat * atoms_val(fr, ms[0].atoms@), atoms_val(fr, ms[0].atoms@) == 1;
    }
}

/// A constant summary's value at every frame.
pub proof fn lemma_poly_c(fr: Frame, b: Poly)
    requires poly_const(b),
    ensures poly_val(fr, b) == poly_c(b),
{
    lemma_monos_c(fr, b.monos@);
}

// ------------------------------------------------------------------ the bound

/// The run's steps are within `pot` plus `k1` per tick of its trace.
pub open spec fn rel_le(r: Res, pot: nat, k1: nat) -> bool {
    r.unwrap().2 <= pot + k1 * ticks(r.unwrap().1)
}

proof fn lemma_entry_rel(p: Program, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, g: nat)
    requires all_cert_rel_for(p, certs, sums, k1), g < p.fns@.len(), sums[g as int] is Some,
    ensures
        certs[g as int].blocks@[0].facts@.len() == 0,
        forall|fr: Frame| #[trigger] poly_val(fr, sums[g as int].unwrap()) == poly_val(fr, certs[g as int].blocks@[0].pot),
{
    lemma_all_cert_rel_for(p, certs, sums, k1);
    assert(cert_rel_for(p, g, certs[g as int], sums, k1));
    assert forall|fr: Frame| #[trigger] poly_val(fr, sums[g as int].unwrap()) == poly_val(fr, certs[g as int].blocks@[0].pot) by {
        lemma_monos_view(fr, sums[g as int].unwrap().monos@, certs[g as int].blocks@[0].pot.monos@);
    }
}

proof fn lemma_block_rel(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b: nat, fr: Frame)
    requires
        all_cert_rel_for(p, certs, sums, k1), ok_prog(p, ls), f < p.fns@.len(), sums[f as int] is Some,
        b < p.fns@[f as int].blocks@.len(),
        plc(p, ls, f, fr), facts_hold(fr, certs[f as int].blocks@[b as int].facts@), frame_len_ok(fr),
    ensures block_rel_ok(p, f, b, certs[f as int], sums, k1, fr),
{
    lemma_all_cert_rel_for(p, certs, sums, k1);
    assert(cert_rel_for(p, f, certs[f as int], sums, k1));
    assert(plc(p, ls, f, fr));
    assert(block_rel_ok(p, f, b, certs[f as int], sums, k1, fr));
}

/// `pre + n` steps with trace `pre_t + t`, the rest `n <= q + k1·ticks(t)` and `pre + q <= pot + inc`.
proof fn lemma_rel_join(pre: nat, pre_t: Seq<Event>, n: nat, t: Seq<Event>, q: nat, pot: nat, k1: nat, inc: nat)
    requires n <= q + k1 * ticks(t), pre + q <= pot + inc, inc <= k1 * ticks(pre_t),
    ensures pre + n <= pot + k1 * ticks(pre_t + t),
{
    lemma_ticks_add(pre_t, t);
    lemma_mul_add(k1, ticks(pre_t), ticks(t));
}

proof fn cost_rel_jump(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b2: nat, f1: Frame,
    fuel: nat, pot: nat, n1: nat)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        all_cert_rel_for(p, certs, sums, k1),
        sums[f as int] is Some, plc(p, ls, f, f1), frame_len_ok(f1),
        succ_ok(certs[f as int], b2, pot, n1, f1),
        run_from(p, f, b2, f1, fuel) is Some,
    ensures rel_le(run_from(p, f, b2, f1, fuel), poly_val(f1, certs[f as int].blocks@[b2 as int].pot), k1),
        n1 + poly_val(f1, certs[f as int].blocks@[b2 as int].pot) <= pot,
    decreases fuel, 3nat,
{
    cost_rel_from(p, ls, certs, sums, k1, f, b2, f1, fuel);
}

proof fn cost_rel_intr(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b: nat, fr: Frame, fuel: nat)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        all_cert_rel_for(p, certs, sums, k1), sums[f as int] is Some,
        fuel > 0, b < p.fns@[f as int].blocks@.len(),
        block_rel_ok(p, f, b, certs[f as int], sums, k1, fr),
        plc(p, ls, f, exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        frame_len_ok(exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        ok_term(p, ls, f, p.fns@[f as int].blocks@[b as int].term),
        p.fns@[f as int].blocks@[b as int].term matches Term::Call(Callee::Intr(_), _, _, _),
        run_from(p, f, b, fr, fuel) is Some,
    ensures rel_le(run_from(p, f, b, fr, fuel), poly_val(fr, certs[f as int].blocks@[b as int].pot), k1),
    decreases fuel, 0nat,
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
    let pot = poly_val(fr, certs[f as int].blocks@[b as int].pot);
    if let Term::Call(Callee::Intr(k), args, dst, next) = blk.term {
        let (f2, e, x) = exec_intr(k, f1, args@, dst).unwrap();
        lemma_plc_intr(p, ls, f, f1, k, args@, dst);
        lemma_intr_len_ok(k, f1, args@, dst);
        cost_rel_jump(p, ls, certs, sums, k1, f, next as nat, f2, (fuel - 1) as nat, pot, blk.stmts@.len() + 1 + x);
        let r3 = run_from(p, f, next as nat, f2, (fuel - 1) as nat).unwrap();
        lemma_rel_join(blk.stmts@.len() + 1 + x, t1 + e, r3.2, r3.1,
            poly_val(f2, certs[f as int].blocks@[next as int].pot), pot, k1, 0);
        assert(run_from(p, f, b, fr, fuel).unwrap() == (r3.0, t1 + e + r3.1, blk.stmts@.len() + 1 + x + r3.2));
    }
}

/// A call's own event pays its income.
proof fn lemma_income_paid(p: Program, k1: nat, g: nat, f1: Frame, args: Seq<Operand>)
    ensures income(p, k1, g, f1, args) <= k1 * ticks(call_ev(p, g, f1, args)),
{
    lemma_call_ev(p, g, f1, args);
    if g < p.fns@.len() && p.fns@[g as int].mark is Tick {
        let k = as_int(nth(op_vals(f1, args), 1));
        lemma_ticks_one(Event::Tick(k));
    }
}

proof fn cost_rel_call(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b: nat, fr: Frame, fuel: nat)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        all_cert_rel_for(p, certs, sums, k1), sums[f as int] is Some,
        fuel > 0, b < p.fns@[f as int].blocks@.len(),
        block_rel_ok(p, f, b, certs[f as int], sums, k1, fr),
        plc(p, ls, f, exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        frame_len_ok(exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        ok_term(p, ls, f, p.fns@[f as int].blocks@[b as int].term),
        wf_term(p, f, p.fns@[f as int].blocks@[b as int].term),
        p.fns@[f as int].blocks@[b as int].term matches Term::Call(Callee::Fn(_), _, _, _),
        run_from(p, f, b, fr, fuel) is Some,
    ensures rel_le(run_from(p, f, b, fr, fuel), poly_val(fr, certs[f as int].blocks@[b as int].pot), k1),
    decreases fuel, 0nat,
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
    let fuel1 = (fuel - 1) as nat;
    let pot = poly_val(fr, certs[f as int].blocks@[b as int].pot);
    if let Term::Call(Callee::Fn(g), args, dst, next) = blk.term {
        let (cf, wb, ae) = call_enter(p, g as nat, f1, args@);
        let ce = call_ev(p, g as nat, f1, args@);
        let inc = income(p, k1, g as nat, f1, args@);
        lemma_plc_enter(p, ls, f, g, args, dst, next, f1);
        lemma_call_enter_len_ok(p, g as nat, f1, args@);
        assert(sums[g as int] is Some);
        lemma_entry_rel(p, certs, sums, k1, g as nat);
        let r = run_from(p, g as nat, 0, cf, fuel1).unwrap();
        cost_rel_from(p, ls, certs, sums, k1, g as nat, 0, cf, fuel1);
        lemma_plc_reachable(p, ls, g as nat, 0, cf, fuel1);
        lemma_run_len_ok(p, g as nat, 0, cf, fuel1);
        lemma_plc_call_leave(p, ls, f, g as nat, f1, r.0, wb, dst);
        lemma_call_leave_len_ok(f1, r.0, wb, dst);
        // the certificate pays the callee's summary `sg`; the callee's ticks pay the rest, the call's own tick the income
        let sg = poly_val(cf, sums[g as int].unwrap());
        assert(call_out_ok(certs[f as int], next as nat, pot + inc, blk.stmts@.len(), f1, wb, dst, r.0, sg));
        let (f2, de) = call_leave(f1, r.0, wb, dst);
        cost_rel_jump(p, ls, certs, sums, k1, f, next as nat, f2, fuel1, pot + inc, blk.stmts@.len() + 1 + sg);
        let r3 = run_from(p, f, next as nat, f2, fuel1).unwrap();
        let pre_t = t1 + ae + ce + r.1 + de;
        lemma_income_paid(p, k1, g as nat, f1, args@);
        lemma_ticks_add(t1 + ae, ce);
        lemma_ticks_add(t1 + ae + ce, r.1);
        lemma_ticks_add(t1 + ae + ce + r.1, de);
        lemma_mul_add(k1, ticks(ce), ticks(r.1));
        lemma_mul_le(k1, ticks(ce) + ticks(r.1), ticks(pre_t));
        lemma_rel_join(blk.stmts@.len() + 1 + r.2, pre_t, r3.2, r3.1,
            poly_val(f2, certs[f as int].blocks@[next as int].pot), pot, k1, inc + k1 * ticks(r.1));
        assert(run_from(p, f, b, fr, fuel).unwrap() == (r3.0, pre_t + r3.1, blk.stmts@.len() + 1 + r.2 + r3.2));
    }
}

proof fn cost_rel_block(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b: nat, fr: Frame, fuel: nat)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        all_cert_rel_for(p, certs, sums, k1), sums[f as int] is Some,
        b < p.fns@[f as int].blocks@.len(),
        block_rel_ok(p, f, b, certs[f as int], sums, k1, fr),
        plc(p, ls, f, exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        frame_len_ok(exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0),
        ok_term(p, ls, f, p.fns@[f as int].blocks@[b as int].term),
        wf_term(p, f, p.fns@[f as int].blocks@[b as int].term),
        run_from(p, f, b, fr, fuel) is Some,
    ensures rel_le(run_from(p, f, b, fr, fuel), poly_val(fr, certs[f as int].blocks@[b as int].pot), k1),
    decreases fuel, 1nat,
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
    let fuel1 = (fuel - 1) as nat;
    let pot = poly_val(fr, certs[f as int].blocks@[b as int].pot);
    let n1 = blk.stmts@.len() + 1;
    match blk.term {
        Term::Goto(b2) => {
            cost_rel_jump(p, ls, certs, sums, k1, f, b2 as nat, f1, fuel1, pot, n1);
            let r = run_from(p, f, b2 as nat, f1, fuel1).unwrap();
            lemma_rel_join(n1, t1, r.2, r.1, poly_val(f1, certs[f as int].blocks@[b2 as int].pot), pot, k1, 0);
        },
        Term::Switch(op, ts, o) => {
            let b2 = switch_target(ts@, 0, as_int(eval_op(f1, op).0), o) as nat;
            cost_rel_jump(p, ls, certs, sums, k1, f, b2, f1, fuel1, pot, n1);
            let r = run_from(p, f, b2, f1, fuel1).unwrap();
            let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
            lemma_rel_join(n1, pre, r.2, r.1, poly_val(f1, certs[f as int].blocks@[b2 as int].pot), pot, k1, 0);
        },
        Term::Assert(op, _, b2) => {
            cost_rel_jump(p, ls, certs, sums, k1, f, b2 as nat, f1, fuel1, pot, n1);
            let r = run_from(p, f, b2 as nat, f1, fuel1).unwrap();
            let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
            lemma_rel_join(n1, pre, r.2, r.1, poly_val(f1, certs[f as int].blocks@[b2 as int].pot), pot, k1, 0);
        },
        Term::Call(Callee::Intr(_), _, _, _) => cost_rel_intr(p, ls, certs, sums, k1, f, b, fr, fuel),
        Term::Call(Callee::Fn(_), _, _, _) => cost_rel_call(p, ls, certs, sums, k1, f, b, fr, fuel),
        Term::Return => {},
        Term::Abort => {},
    }
}

/// A run from block `b` takes at most `b`'s potential plus `k1` per tick.
pub proof fn cost_rel_from(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat, b: nat, fr: Frame, fuel: nat)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        all_cert_rel_for(p, certs, sums, k1),
        sums[f as int] is Some,
        plc(p, ls, f, fr),
        facts_hold(fr, certs[f as int].blocks@[b as int].facts@),
        frame_len_ok(fr),
        run_from(p, f, b, fr, fuel) is Some,
    ensures rel_le(run_from(p, f, b, fr, fuel), poly_val(fr, certs[f as int].blocks@[b as int].pot), k1),
    decreases fuel, 2nat,
{
    hide(run_from);
    hide(exec_stmts);
    hide(ok_prog);
    hide(block_rel_ok);
    hide(poly_val);
    assert(b < p.fns@[f as int].blocks@.len()) by { reveal(run_from); }
    lemma_block_rel(p, ls, certs, sums, k1, f, b, fr);
    lemma_plc_block(p, ls, f, b, fr);
    lemma_exec_stmts_len_ok(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr);
    cost_rel_block(p, ls, certs, sums, k1, f, b, fr, fuel);
}

/// **The relative cost theorem (core)**: a returning run takes at most `summary(inputs)` steps plus `k1` per unit its
/// `tick` calls consume.
pub proof fn theorem_cost_rel(p: Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, f: nat,
                              args: Seq<Val>, slots: Seq<Val>, fuel: nat, b: Poly)
    requires
        ok_prog(p, ls), f < p.fns@.len(), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[f as int] == Some(b),
        forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_rel_for(p, g as nat, certs[g], sums, k1),
        entry_plc(p, f, args, slots), vals_len_ok(args), vals_len_ok(slots),
        run_fn(p, f, init_entry(p, f, args, slots), fuel) is Some,
    ensures
        run_fn(p, f, init_entry(p, f, args, slots), fuel).unwrap().2
            <= poly_val(init_entry(p, f, args, slots), b) + k1 * ticks(run_fn(p, f, init_entry(p, f, args, slots), fuel).unwrap().1),
{
    let e = init_entry(p, f, args, slots);
    assert(all_cert_rel_for(p, certs, sums, k1)) by { lemma_all_cert_rel_for(p, certs, sums, k1); }
    lemma_entry_rel(p, certs, sums, k1, f);
    lemma_entry_plc(p, ls, f, args, slots);
    lemma_init_entry_len_ok(p, f, args, slots);
    cost_rel_from(p, ls, certs, sums, k1, f, 0, e, fuel);
}

} // verus!
