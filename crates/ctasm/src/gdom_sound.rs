//! CT-ASM GDOM (docs/design/ct-asm.md §16.5): the domain's obligation and its lemmas' frozen signatures.
//! - `g_steps(e)`: every edge's premises (`gdom_prem::gprem`) hold of the two states of a step, and `ne_lin`'s form
//!   is nonzero, whenever the entry's facts hold before it. With L2, L3 and L4 it gives the target entry's facts
//!   after the step (`st_gedge`), which the cutover (§16.7) adds to the soundness invariant.
//! - `st_*` hold L1 to L9 and the cert lemmas as predicates (rule 14: interface first, no escape): each fill proves
//!   `ensures st_X()`, the composition is proved from `st_gdom()`. A trait was the first form; that trait
//!   moved `seed_wit::lemma_loc_val_stack` from 1.8M to 12M (§16.8). L10 (call summaries) has none: calls are inlined.
use crate::gdom::*;
use crate::rel::Var;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_cert::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{nu, val};
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::{at_pc, at_succ, desc, Frame};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;

verus! {

/// The two-state valuation of an edge: `Pre(v)` in `s` as `a` describes it, `Post(v)` in `t` as `b` does.
pub open spec fn nu2(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState) -> spec_fn(EV) -> int {
    |v: EV| match v { EV::Pre(x) => val(e, f, a, s, x), EV::Post(x) => val(e, f, b, t, x) }
}

/// Every fact and congruence of `g` holds of `s` (R-A1's meaning: `rel::val`).
pub open spec fn grel_ok(e: Env, f: Frame, a: AbsSt, g: GRelS, s: MState) -> bool { grel_holds(nu(e, f, a, s), g) }

/// One step from `s` (at `pc`, described by `a`, whose NUM facts hold: `acc` may bound a slot by one) to `t`, successor `j` of `i`'s `post`, which describes `t`.
pub open spec fn gctx(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int) -> bool {
    &&& insn_at(e.img, pc) == Some((i, n)) && post(e, i, pc, n, a) == Some(succ)
    &&& at_pc(e, f, pc, s) && desc(e, f, a, s) && crate::rel::rel_ok(e, f, a, s)
    &&& step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t
    &&& at_succ(e, f, succ, j, t)
}

/// `ne_lin`'s form is nonzero after the step (j2's antecedent).
pub open spec fn ne_ok(n2: spec_fn(EV) -> int, d: Option<LF<EV>>) -> bool {
    match d { Some(d) => glin(n2, d.ts) + d.c != 0, None => true }
}

/// The domain's obligation at one state.
pub open spec fn g_one(e: Env, f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState) -> bool {
    match insn_at(e.img, pc) {
        None => true,
        Some((i, n)) => match post(e, i, pc, n, a) {
            None => true,
            Some(succ) => (at_pc(e, f, pc, s) && desc(e, f, a, s) && crate::rel::rel_ok(e, f, a, s) && grel_ok(e, f, a, ga, s)) ==> match step(ctx_of(e.img, e.seed, f.b), s) {
                StepOut::Next(t, _) => forall|j: int| #[trigger] at_succ(e, f, succ, j, t) ==> {
                    let n2 = nu2(e, f, a, s, succ[j].1, t);
                    prem_holds(n2, gprem(e, i, pc, n, a, ga, j, succ[j].1)) && ne_ok(n2, ne_lin(i, pc, n, a, j, succ[j].1))
                },
                _ => true,
            },
        },
    }
}

pub open spec fn g_steps(e: Env) -> bool {
    forall|f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState| #[trigger] g_one(e, f, pc, a, ga, s)
}

/// L1 to L9 and the cert lemmas' statements (§16.5), frozen as predicates (rule 14, no escape): each fill proves
/// `proof fn lemma_X() ensures st_X()` (or the lemma itself, then this from it); `st_gdom()` is all of L1 to L9.
// ---- L1: linear forms ----
pub open spec fn st_glin_cat() -> bool {
    forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, y: Seq<(EV, int)>| #[trigger] glin(n, x + y) == glin(n, x) + glin(n, y)
}

pub open spec fn st_glin_sc() -> bool {
    forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, l: int| #[trigger] glin(n, sc(x, l)) == l * glin(n, x)
}

/// Coefficients that sum to a multiple of `m` per variable give a multiple of `m` (`m == 0`: zero).
pub open spec fn st_glin_emod() -> bool {
    forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, m: int| #![trigger emod(x, m), glin(n, x)]
        m >= 0 && emod(x, m) ==> if m == 0 { glin(n, x) == 0 } else { glin(n, x) % m == 0 }
}

pub open spec fn st_prem_cat() -> bool {
    forall|n: spec_fn(EV) -> int, x: Prem, y: Prem| prem_holds(n, x) && prem_holds(n, y) ==> #[trigger] prem_holds(n, pcat(x, y))
}

// ---- L2: Farkas ----
pub open spec fn st_farkas() -> bool {
    forall|n: spec_fn(EV) -> int, p: Prem, w: FWit, g: LF<EV>| #![trigger farkas_ok(p, w, g), gholds(n, g)]
        prem_holds(n, p) && farkas_ok(p, w, g) ==> gholds(n, g)
}

pub open spec fn st_farkas_dead() -> bool {
    forall|n: spec_fn(EV) -> int, p: Prem, w: FWit| #![trigger farkas_dead(p, w), prem_holds(n, p)]
        !(prem_holds(n, p) && farkas_dead(p, w))
}

// ---- L3: congruences, j2 ----
pub open spec fn st_cwit() -> bool {
    forall|n: spec_fn(EV) -> int, p: Prem, w: CWit, c: LC<EV>| #![trigger cwit_ok(p, w, c), gcong(n, c)]
        prem_holds(n, p) && cwit_ok(p, w, c) ==> gcong(n, c)
}

pub open spec fn st_j2() -> bool {
    forall|n: spec_fn(EV) -> int, p: Prem, d: Option<LF<EV>>, w: Option<J2>|
        prem_holds(n, p) && ne_ok(n, d) ==> #[trigger] prem_holds(n, j2_prem(p, d, w))
}

// ---- L4: meaning (R-A1) ----
/// The entry's facts over `Pre`.
pub open spec fn st_p_pre() -> bool {
    forall|e: Env, f: Frame, a: AbsSt, ga: GRelS, s: MState, b: AbsSt, t: MState|
        grel_ok(e, f, a, ga, s) ==> #[trigger] prem_holds(nu2(e, f, a, s, b, t), p_pre(ga))
}

/// A target fact's `Post` value is its value in the target entry's state when its variables are `tgt_ok`.
pub open spec fn st_gmean() -> bool {
    forall|e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, c: AbsSt, t: MState, ts: Seq<(Var, int)>|
        #![trigger glin(nu2(e, f, a, s, b, t), post_ts(ts)), tgt_ok(b, c, ts)]
        desc(e, f, b, t) && tgt_ok(b, c, ts) ==> glin(nu2(e, f, a, s, b, t), post_ts(ts)) == glin(nu(e, f, c, t), ts)
}

// ---- L5 to L9: the premises hold over a step ----
pub open spec fn st_p_xfer() -> bool {
    forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) ==> prem_holds(nu2(e, f, a, s, succ[j].1, t), p_xfer(e, i, pc, n, a, succ[j].1))
}

pub open spec fn st_p_frame() -> bool {
    forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) ==> prem_holds(nu2(e, f, a, s, succ[j].1, t), p_frame(e, i, pc, n, a, succ[j].1))
}

pub open spec fn st_p_edge() -> bool {
    forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) ==> {
            &&& prem_holds(nu2(e, f, a, s, succ[j].1, t), p_edge(i, pc, n, a, j, succ[j].1))
            &&& ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1))
        }
}

pub open spec fn st_p_bound() -> bool {
    forall|e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState|
        desc(e, f, a, s) && desc(e, f, b, t) ==> #[trigger] prem_holds(nu2(e, f, a, s, b, t), p_bound(a, b))
}

pub open spec fn st_p_rem() -> bool {
    forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) ==> prem_holds(nu2(e, f, a, s, succ[j].1, t), p_rem(i, a, succ[j].1))
}

/// L1 to L9.
pub open spec fn st_gdom() -> bool {
    &&& st_glin_cat() && st_glin_sc() && st_glin_emod() && st_prem_cat()
    &&& st_farkas() && st_farkas_dead() && st_cwit() && st_j2()
    &&& st_p_pre() && st_gmean()
    &&& st_p_xfer() && st_p_frame() && st_p_edge() && st_p_bound() && st_p_rem()
}

// ---- the composition (G4: `lemma_g_steps`, `lemma_gedge`, `lemma_gseed` prove these from `st_gdom()`) ----
/// One covered edge: entry `k`'s facts before the step give the facts of the entry its witness names after it, and
/// the successor with its narrowed windows (J, `gdom_cert::wnar`) describes the new state; or the edge is dead. The cutover's step lemma uses it.
pub open spec fn st_gedge(e: Env) -> bool {
    forall|f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #![trigger gok_at(e, at, g, k), gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)]
        (0 <= k < at.len() && g.len() == at.len() && gok_at(e, at, g, k) && gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)
            && grel_ok(e, f, at[k].1@, g[k].rel@, s)) ==> match g[k].wit@[j] {
                EdgeWit::Dead { .. } => false,
                EdgeWit::To { k: k2, ws, .. } => (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
                    && grel_ok(e, f, at[k2 as int].1@, g[k2 as int].rel@, t) && desc(e, f, crate::gdom_cert::wnar(succ[j].1, ws@), t),
            }
}

/// The seed: the entry `g0` names has its facts in a root's entry state `s` (`entry_ok`, frame `f` its frame) that the
/// seed describes. The entry gives C5's links (`p_link`), which the seed's abstract values cannot state.
pub open spec fn st_gseed(e: Env) -> bool {
    forall|f: Frame, sym: u64, seed: crate::seed::Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, s: MState|
        #![trigger gseed_ok(sym, seed, at, g, w), desc(e, f, crate::judge::seed_state(seed), s)]
        (gseed_ok(sym, seed, at, g, w) && desc(e, f, crate::judge::seed_state(seed), s) && e.seed == seed
            && crate::seed::entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s) && f == crate::sound::frame_of(seed, f.b, f.ret, s)) ==> match w {
            Some(EdgeWit::To { k, .. }) => (k as int) < at.len() && grel_ok(e, f, at[k as int].1@, g[k as int].rel@, s),
            _ => false,
        }
}

} // verus!
