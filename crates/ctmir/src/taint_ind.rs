//! The induction of the secret-reach check's theorem (`taint_ni::taint_ni`; carryover sc-ct-taint-sem) over a run: from
//! the rules one by one to `ni_run` of every fn the reach follows (`lemma_ni_run`), by the fuel of `taint_nr::nrun`.
//!
//! **The invariant** (`inv`): the two frames agree by the tables (`agree`), their values fit their types, and what a tainted
//! local leads to is tainted (`back`), so a secret written through a pointer lands where the tables show one.
//!
//! **Proved here**: the jump, the return, and the branch and assert on an untainted test (`taint_ni::lemma_branch`), a fn's
//! statements in sequence, a block, and the run. **Not yet**: the rules that `lemma_ni_run` takes as its hypothesis
//! `rules_left`, each a spec fn below: `entry_rule`, `stmt_rule`, `test_rule` (a tainted test whose own bytes the kind tables
//! hold public), `call_rule` and `drop_rule`. The row names them; each goes when a lemma proves it.
//!
//! **No caller outside**: `lemma_ni_run`, `lemma_ni_term` and `lemma_ni_block` are called only by each other. scripts/proof-callers.sh
//! counts such a cycle as called, so it does not notice that nothing shows `rules_left` can hold. Once `rules_left` is gone,
//! the caller is ct-check's exec check, whose ensures becomes `taint_ni`.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint::{follows, reached, term_flow_ok};
#[cfg(verus_keep_ghost)]
use crate::taint_kind::{kflow_ok, kterm_flow_ok};
use crate::taint::TPol;
use crate::taint_kind::KTabs;
#[cfg(verus_keep_ghost)]
use crate::taint_ni::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
#[cfg(verus_keep_ghost)]
use ctcore::ni::{dv_append, dv_prefix};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame, Root};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the invariant

/// The dump, its policies and its tables (`taint::verdict`'s arguments).
pub ghost struct Tabs {
    pub m: MirCrate, pub pol: Policy, pub tp: TPol, pub rt: Seq<(Seq<u8>, Seq<bool>)>, pub t: Seq<Seq<bool>>, pub o: Seq<bool>, pub h: Seq<bool>,
    pub g: Seq<Seq<bool>>, pub kt: KTabs, pub at: Seq<Seq<bool>>,
}

/// `taint_ni`'s premise.
pub open spec fn prem(c: Tabs) -> bool { taint_ok(c.m, c.pol, c.tp, c.rt, c.t, c.o, c.h, c.g, c.kt, c.at) }

/// **The invariant** of two runs of fn `i` (body `b`), whose slots have labels `sl`.
pub open spec fn inv(c: Tabs, i: nat, b: Body, sl: Seq<Lab>, f1: Frame, f2: Frame) -> bool {
    &&& agree(c.m, b, c.t, c.kt, c.at, i, sl, f1, f2)
    &&& fits(c.m, b, f1) && fits(c.m, b, f2)
    &&& back(c.m, c.tp, c.t, c.kt, c.at, i, sl, f1)
}

/// Two pieces of two runs, each a next block, a frame and a trace: one block, one trace and the invariant, or traces that
/// first differ at two different releases.
pub open spec fn step_ok(c: Tabs, i: nat, b: Body, sl: Seq<Lab>, x: (Option<nat>, Frame, Seq<Event>), y: (Option<nat>, Frame, Seq<Event>)) -> bool {
    (x.0 == y.0 && x.2 == y.2 && inv(c, i, b, sl, x.1, y.1)) || diverge(x.2, y.2)
}

pub open spec fn next(x: (Frame, Seq<Event>)) -> (Option<nat>, Frame, Seq<Event>) { (None, x.0, x.1) }

/// `ni_run` at one fuel.
pub open spec fn ni_at(c: Tabs, i: nat, fuel: nat) -> bool {
    let b = inst_body(c.m, i)->Some_0;
    forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame|
        #![trigger nrun(w1, c.m, c.pol, c.tp, i, f1, fuel), nrun(w2, c.m, c.pol, c.tp, i, f2, fuel), sl.len()]
        worlds(w1, w2) && agree(c.m, b, c.t, c.kt, c.at, i, sl, f1, f2) && back(c.m, c.tp, c.t, c.kt, c.at, i, sl, f1)
            && nrun(w1, c.m, c.pol, c.tp, i, f1, fuel) is Some && nrun(w2, c.m, c.pol, c.tp, i, f2, fuel) is Some
            ==> ni_out(c.m, b, c.t, c.kt, c.at, i, sl,
                nrun(w1, c.m, c.pol, c.tp, i, f1, fuel)->Some_0, nrun(w2, c.m, c.pol, c.tp, i, f2, fuel)->Some_0)
}

/// The theorem for every followed fn, below `fuel`: the induction's hypothesis at a call.
pub open spec fn ni_below(c: Tabs, fuel: nat) -> bool {
    forall|j: nat, f: nat| j < c.m.insts@.len() && follows(c.m, c.pol, c.tp, j) && f < fuel ==> #[trigger] ni_at(c, j, f)
}

// ------------------------------------------------------------------ the rules not yet proved

/// The entry of fn `i`: the sources' picks and the first releases, from frames that agree, reach the invariant.
pub open spec fn entry_rule(c: Tabs, i: nat, b: Body) -> bool {
    forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame|
        #![trigger src_entry(w1, c.m, c.tp, i, f1, b.arg_count as nat), src_entry(w2, c.m, c.tp, i, f2, b.arg_count as nat), sl.len()]
        worlds(w1, w2) && agree(c.m, b, c.t, c.kt, c.at, i, sl, f1, f2) && back(c.m, c.tp, c.t, c.kt, c.at, i, sl, f1) && entry_apart(f1, b.arg_count as nat) && entry_apart(f2, b.arg_count as nat) ==> {
            let g1 = src_entry(w1, c.m, c.tp, i, f1, b.arg_count as nat);
            let g2 = src_entry(w2, c.m, c.tp, i, f2, b.arg_count as nat);
            let n = b.locals@.len();
            fits(c.m, b, g1) && fits(c.m, b, g2)
                ==> step_ok(c, i, b, sl, (None, g1, pubs(c.m, c.tp, i, g1, n)), (None, g2, pubs(c.m, c.tp, i, g2, n)))
        }
}

/// A statement of fn `i`.
pub open spec fn stmt_rule(c: Tabs, i: nat, b: Body) -> bool {
    forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame, bb: int, k: int|
        #![trigger inv(c, i, b, sl, f1, f2), nstmt(w1, c.m, c.tp, i, b, f1, b.blocks@[bb].statements@[k]), nstmt(w2, c.m, c.tp, i, b, f2, b.blocks@[bb].statements@[k])]
        worlds(w1, w2) && inv(c, i, b, sl, f1, f2) && 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
            && nstmt_ok(c.m, b, b.blocks@[bb].statements@[k]) ==> match (nstmt(w1, c.m, c.tp, i, b, f1, b.blocks@[bb].statements@[k]),
                nstmt(w2, c.m, c.tp, i, b, f2, b.blocks@[bb].statements@[k])) {
                (Some(x), Some(y)) => step_ok(c, i, b, sl, next(x), next(y)),
                _ => true,
            }
}

/// Terminators of fn `i` of the kinds `sel` picks, with the theorem below the fuel for their callees.
pub open spec fn term_rule(c: Tabs, i: nat, b: Body, sel: spec_fn(TerminatorKind) -> bool) -> bool {
    forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame, bb: int, fuel: nat|
        #![trigger inv(c, i, b, sl, f1, f2), nterm(w1, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f1, fuel), nterm(w2, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f2, fuel)]
        worlds(w1, w2) && inv(c, i, b, sl, f1, f2) && 0 <= bb < b.blocks@.len() && sel(b.blocks@[bb].terminator.kind) && ni_below(c, fuel)
            && nterm_ok(c.m, cpol(c.pol), b, b.blocks@[bb].terminator.kind) ==> match (nterm(w1, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f1, fuel),
                nterm(w2, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f2, fuel)) {
                (Some(x), Some(y)) => step_ok(c, i, b, sl, x, y),
                _ => true,
            }
}

/// A branch or an assert on a tainted test whose own bytes the kind tables hold public.
pub open spec fn test_rule(c: Tabs, i: nat, b: Body) -> bool {
    term_rule(c, i, b, |tk: TerminatorKind| (tk is SwitchInt || tk is Assert) && kterm_flow_ok(c.m, c.tp, b, c.t, c.kt, c.at, i, tk) && !term_flow_ok(c.t, i, tk))
}

/// A call. Its proof has to show too, for a callee the reach does not follow, that the call changes no memory the callee
/// could not reach at entry (`taint_nr::entry_locs`), since `taint_nr::outs` releases nothing of the rest, and that the two
/// runs' `entry_locs` are one set.
pub open spec fn call_rule(c: Tabs, i: nat, b: Body) -> bool { term_rule(c, i, b, |tk: TerminatorKind| tk is Call) }

pub open spec fn drop_rule(c: Tabs, i: nat, b: Body) -> bool { term_rule(c, i, b, |tk: TerminatorKind| tk is Drop) }

/// **The rules not yet proved**, for every fn the reach follows.
pub open spec fn rules_left(c: Tabs) -> bool {
    forall|i: nat| i < c.m.insts@.len() && #[trigger] follows(c.m, c.pol, c.tp, i) ==> {
        let b = inst_body(c.m, i)->Some_0;
        entry_rule(c, i, b) && stmt_rule(c, i, b) && test_rule(c, i, b) && call_rule(c, i, b) && drop_rule(c, i, b)
    }
}

// ------------------------------------------------------------------ the induction

/// The flows of a followed fn are clean, by kind.
pub open spec fn clean_fn(c: Tabs, i: nat, b: Body) -> bool {
    forall|bb: int| 0 <= bb < b.blocks@.len() ==> kterm_flow_ok(c.m, c.tp, b, c.t, c.kt, c.at, i, #[trigger] b.blocks@[bb].terminator.kind)
}

/// The verdict gives a followed fn clean flows: `allowed` when the reach reaches it, else no local of it is tainted.
proof fn lemma_clean_fn(c: Tabs, i: nat)
    requires prem(c), i < c.m.insts@.len(), follows(c.m, c.pol, c.tp, i),
    ensures clean_fn(c, i, inst_body(c.m, i)->Some_0),
{
    let b = inst_body(c.m, i)->Some_0;
    if !reached(c.t, c.h, i) {
        assert forall|bb: int| 0 <= bb < b.blocks@.len() implies kterm_flow_ok(c.m, c.tp, b, c.t, c.kt, c.at, i, #[trigger] b.blocks@[bb].terminator.kind) by {
            match b.blocks@[bb].terminator.kind {
                TerminatorKind::SwitchInt { discr, .. } => crate::taint_acc::lemma_aown_t(c.m, c.tp, b, c.t, c.kt, c.at, i, discr),
                TerminatorKind::Assert { cond, .. } => crate::taint_acc::lemma_aown_t(c.m, c.tp, b, c.t, c.kt, c.at, i, cond),
                _ => {},
            }
        }
    } else {
        assert(crate::taint::allowed(c.m, c.pol, c.tp, c.rt, c.t, c.kt, c.at, i));
        assert(kflow_ok(c.m, c.tp, c.t, c.kt, c.at, i, b));
    }
}

/// Two pieces one after the other.
proof fn lemma_seq(c: Tabs, i: nat, b: Body, sl: Seq<Lab>, a1: (Option<nat>, Frame, Seq<Event>), a2: (Option<nat>, Frame, Seq<Event>),
    x: (Option<nat>, Frame, Seq<Event>), y: (Option<nat>, Frame, Seq<Event>))
    requires step_ok(c, i, b, sl, a1, a2), diverge(a1.2, a2.2) || step_ok(c, i, b, sl, x, y),
    ensures step_ok(c, i, b, sl, (x.0, x.1, a1.2 + x.2), (y.0, y.1, a2.2 + y.2)),
{
    if diverge(a1.2, a2.2) { dv_append(a1.2, a2.2, x.2, y.2); } else if diverge(x.2, y.2) { dv_prefix(a1.2, x.2, y.2); }
}

/// The first `n` statements of block `bb`.
proof fn lemma_ni_stmts(c: Tabs, w1: World, w2: World, i: nat, b: Body, sl: Seq<Lab>, bb: int, n: nat, f1: Frame, f2: Frame)
    requires worlds(w1, w2), stmt_rule(c, i, b), inv(c, i, b, sl, f1, f2), 0 <= bb < b.blocks@.len(), n <= b.blocks@[bb].statements@.len(),
        nblock_ok(c.m, cpol(c.pol), b, b.blocks@[bb]),
        nstmts(w1, c.m, c.tp, i, b, f1, b.blocks@[bb].statements@, n) is Some, nstmts(w2, c.m, c.tp, i, b, f2, b.blocks@[bb].statements@, n) is Some,
    ensures step_ok(c, i, b, sl, next(nstmts(w1, c.m, c.tp, i, b, f1, b.blocks@[bb].statements@, n)->Some_0), next(nstmts(w2, c.m, c.tp, i, b, f2, b.blocks@[bb].statements@, n)->Some_0)),
    decreases n,
{
    if n > 0 {
        let ss = b.blocks@[bb].statements@;
        let k = (n - 1) as nat;
        lemma_ni_stmts(c, w1, w2, i, b, sl, bb, k, f1, f2);
        let (a1, a2) = (nstmts(w1, c.m, c.tp, i, b, f1, ss, k)->Some_0, nstmts(w2, c.m, c.tp, i, b, f2, ss, k)->Some_0);
        let (x, y) = (nstmt(w1, c.m, c.tp, i, b, a1.0, ss[n - 1])->Some_0, nstmt(w2, c.m, c.tp, i, b, a2.0, ss[n - 1])->Some_0);
        assert(nstmt_ok(c.m, b, ss[n - 1]));
        if !diverge(a1.1, a2.1) { assert(inv(c, i, b, sl, a1.0, a2.0)); assert(step_ok(c, i, b, sl, next(x), next(y))); }
        lemma_seq(c, i, b, sl, next(a1), next(a2), next(x), next(y));
    }
}

/// **The step of a terminator.**
proof fn lemma_ni_term(c: Tabs, w1: World, w2: World, i: nat, b: Body, sl: Seq<Lab>, bb: int, f1: Frame, f2: Frame, fuel: nat)
    requires worlds(w1, w2), rules_left(c), prem(c), i < c.m.insts@.len(), follows(c.m, c.pol, c.tp, i), inst_body(c.m, i) == Some(b),
        inv(c, i, b, sl, f1, f2), 0 <= bb < b.blocks@.len(), nblock_ok(c.m, cpol(c.pol), b, b.blocks@[bb]),
        nterm(w1, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f1, fuel) is Some, nterm(w2, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f2, fuel) is Some,
    ensures step_ok(c, i, b, sl, nterm(w1, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f1, fuel)->Some_0, nterm(w2, c.m, c.pol, c.tp, i, b, b.blocks@[bb].terminator.kind, f2, fuel)->Some_0),
    decreases fuel, 1nat,
{
    let tk = b.blocks@[bb].terminator.kind;
    assert forall|j: nat, f: nat| j < c.m.insts@.len() && follows(c.m, c.pol, c.tp, j) && f < fuel implies #[trigger] ni_at(c, j, f) by { lemma_ni_run(c, j, f); }
    lemma_clean_fn(c, i);
    if (tk is Goto || tk is SwitchInt || tk is Assert || tk is Return) && term_flow_ok(c.t, i, tk) {
        lemma_branch(w1, w2, c.m, c.pol, c.tp, b, c.t, c.kt, c.at, i, sl, f1, f2, tk, fuel);
    } else {
        assert(tk is SwitchInt || tk is Assert || tk is Call || tk is Drop);
        assert(entry_rule(c, i, b) && stmt_rule(c, i, b) && test_rule(c, i, b) && call_rule(c, i, b) && drop_rule(c, i, b));
    }
}

/// A run from block `bb`.
proof fn lemma_ni_block(c: Tabs, w1: World, w2: World, i: nat, b: Body, sl: Seq<Lab>, bb: nat, f1: Frame, f2: Frame, fuel: nat)
    requires worlds(w1, w2), rules_left(c), prem(c), i < c.m.insts@.len(), follows(c.m, c.pol, c.tp, i), inst_body(c.m, i) == Some(b),
        inv(c, i, b, sl, f1, f2), nblock(w1, c.m, c.pol, c.tp, i, b, bb, f1, fuel) is Some, nblock(w2, c.m, c.pol, c.tp, i, b, bb, f2, fuel) is Some,
    ensures step_ok(c, i, b, sl, next(nblock(w1, c.m, c.pol, c.tp, i, b, bb, f1, fuel)->Some_0), next(nblock(w2, c.m, c.pol, c.tp, i, b, bb, f2, fuel)->Some_0)),
    decreases fuel, 2nat,
{
    let blk = b.blocks@[bb as int];
    let n = blk.statements@.len();
    assert(entry_rule(c, i, b) && stmt_rule(c, i, b));
    lemma_ni_stmts(c, w1, w2, i, b, sl, bb as int, n, f1, f2);
    let (a1, a2) = (nstmts(w1, c.m, c.tp, i, b, f1, blk.statements@, n)->Some_0, nstmts(w2, c.m, c.tp, i, b, f2, blk.statements@, n)->Some_0);
    let (x, y) = (nterm(w1, c.m, c.pol, c.tp, i, b, blk.terminator.kind, a1.0, fuel)->Some_0, nterm(w2, c.m, c.pol, c.tp, i, b, blk.terminator.kind, a2.0, fuel)->Some_0);
    let (z1, z2) = (nblock(w1, c.m, c.pol, c.tp, i, b, bb, f1, fuel)->Some_0, nblock(w2, c.m, c.pol, c.tp, i, b, bb, f2, fuel)->Some_0);
    if diverge(a1.1, a2.1) {
        lemma_tail(w1, c, i, b, bb, f1, fuel);
        lemma_tail(w2, c, i, b, bb, f2, fuel);
        let (q1, q2) = (choose|q: Seq<Event>| z1.1 == a1.1 + x.2 + q, choose|q: Seq<Event>| z2.1 == a2.1 + y.2 + q);
        dv_append(a1.1, a2.1, x.2, y.2);
        dv_append(a1.1 + x.2, a2.1 + y.2, q1, q2);
    } else {
        lemma_ni_term(c, w1, w2, i, b, sl, bb as int, a1.0, a2.0, fuel);
        lemma_seq(c, i, b, sl, next(a1), next(a2), x, y);
        if diverge(x.2, y.2) {
            lemma_tail(w1, c, i, b, bb, f1, fuel);
            lemma_tail(w2, c, i, b, bb, f2, fuel);
            let (q1, q2) = (choose|q: Seq<Event>| z1.1 == a1.1 + x.2 + q, choose|q: Seq<Event>| z2.1 == a2.1 + y.2 + q);
            dv_prefix(a1.1, x.2, y.2);
            dv_append(a1.1 + x.2, a2.1 + y.2, q1, q2);
        } else if let Some(tb) = x.0 {
            lemma_ni_block(c, w1, w2, i, b, sl, tb, x.1, y.1, (fuel - 1) as nat);
            let (u, v) = (nblock(w1, c.m, c.pol, c.tp, i, b, tb, x.1, (fuel - 1) as nat)->Some_0, nblock(w2, c.m, c.pol, c.tp, i, b, tb, y.1, (fuel - 1) as nat)->Some_0);
            lemma_seq(c, i, b, sl, (x.0, x.1, a1.1 + x.2), (y.0, y.1, a2.1 + y.2), next(u), next(v));
        }
    }
}

/// A block's trace starts with its statements' and its terminator's.
proof fn lemma_tail(w: World, c: Tabs, i: nat, b: Body, bb: nat, f: Frame, fuel: nat)
    requires nblock(w, c.m, c.pol, c.tp, i, b, bb, f, fuel) is Some,
    ensures ({
        let blk = b.blocks@[bb as int];
        let a = nstmts(w, c.m, c.tp, i, b, f, blk.statements@, blk.statements@.len())->Some_0;
        let x = nterm(w, c.m, c.pol, c.tp, i, b, blk.terminator.kind, a.0, fuel)->Some_0;
        exists|q: Seq<Event>| nblock(w, c.m, c.pol, c.tp, i, b, bb, f, fuel)->Some_0.1 == #[trigger] (a.1 + x.2 + q)
    }),
{
    let blk = b.blocks@[bb as int];
    let a = nstmts(w, c.m, c.tp, i, b, f, blk.statements@, blk.statements@.len())->Some_0;
    let x = nterm(w, c.m, c.pol, c.tp, i, b, blk.terminator.kind, a.0, fuel)->Some_0;
    let q = match x.0 { Some(tb) => nblock(w, c.m, c.pol, c.tp, i, b, tb, x.1, (fuel - 1) as nat)->Some_0.1, None => Seq::<Event>::empty() };
    assert(nblock(w, c.m, c.pol, c.tp, i, b, bb, f, fuel)->Some_0.1 =~= a.1 + x.2 + q);
}

/// **Noninterference of a followed fn at `fuel`**, by induction on it: `taint_ni` for a dump whose `rules_left` hold.
proof fn lemma_ni_run(c: Tabs, i: nat, fuel: nat)
    requires rules_left(c), prem(c), i < c.m.insts@.len(), follows(c.m, c.pol, c.tp, i),
    ensures ni_at(c, i, fuel),
    decreases fuel, 3nat,
{
    let b = inst_body(c.m, i)->Some_0;
    assert forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame|
        #![trigger nrun(w1, c.m, c.pol, c.tp, i, f1, fuel), nrun(w2, c.m, c.pol, c.tp, i, f2, fuel), sl.len()]
        worlds(w1, w2) && agree(c.m, b, c.t, c.kt, c.at, i, sl, f1, f2) && back(c.m, c.tp, c.t, c.kt, c.at, i, sl, f1)
            && nrun(w1, c.m, c.pol, c.tp, i, f1, fuel) is Some && nrun(w2, c.m, c.pol, c.tp, i, f2, fuel) is Some
        implies ni_out(c.m, b, c.t, c.kt, c.at, i, sl,
            nrun(w1, c.m, c.pol, c.tp, i, f1, fuel)->Some_0, nrun(w2, c.m, c.pol, c.tp, i, f2, fuel)->Some_0) by {
        assert(entry_rule(c, i, b));
        let a = b.arg_count as nat;
        let n = b.locals@.len();
        let (g1, g2) = (src_entry(w1, c.m, c.tp, i, f1, a), src_entry(w2, c.m, c.tp, i, f2, a));
        let (p1, p2) = ((None::<nat>, g1, pubs(c.m, c.tp, i, g1, n)), (None::<nat>, g2, pubs(c.m, c.tp, i, g2, n)));
        assert(step_ok(c, i, b, sl, p1, p2));
        let (z1, z2) = (nblock(w1, c.m, c.pol, c.tp, i, b, 0, g1, fuel)->Some_0, nblock(w2, c.m, c.pol, c.tp, i, b, 0, g2, fuel)->Some_0);
        if !diverge(p1.2, p2.2) { lemma_ni_block(c, w1, w2, i, b, sl, 0, g1, g2, fuel); }
        lemma_seq(c, i, b, sl, p1, p2, next(z1), next(z2));
    }
}

} // verus!
