//! CT-ASM GDOM (docs/design/ct-asm.md §16.5, fill G4): the composition, proved from the lemma statements
//! (`st_gdom()`): the obligation `g_steps`, one covered edge (`st_gedge`) and the seed (`st_gseed`).
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_cert::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::nu;
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::{at_pc, at_succ, desc, Frame};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;

verus! {

/// Successor `j`'s premises hold, and its `ne_lin` is nonzero (L4 to L9, L1's `pcat`).
pub proof fn lemma_gprem_holds(e: Env, f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires st_gdom(), gctx(e, f, pc, a, s, i, n, succ, t, j), grel_ok(e, f, a, ga, s),
    ensures
        prem_holds(nu2(e, f, a, s, succ[j].1, t), gprem(e, i, pc, n, a, ga, j, succ[j].1)),
        ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1)),
{
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    assert(desc(e, f, b, t));
    assert(prem_holds(n2, p_pre(ga)));
    assert(prem_holds(n2, p_frame(e, i, pc, n, a, b)));
    assert(prem_holds(n2, p_xfer(e, i, pc, n, a, b)));
    assert(prem_holds(n2, p_edge(i, pc, n, a, j, b)));
    assert(prem_holds(n2, p_bound(a, b)));
    assert(prem_holds(n2, p_rem(i, a, b)));
    assert(prem_holds(n2, pcat(p_bound(a, b), p_rem(i, a, b))));
    assert(prem_holds(n2, pcat(p_edge(i, pc, n, a, j, b), pcat(p_bound(a, b), p_rem(i, a, b)))));
    assert(prem_holds(n2, pcat(p_xfer(e, i, pc, n, a, b), pcat(p_edge(i, pc, n, a, j, b), pcat(p_bound(a, b), p_rem(i, a, b))))));
    assert(prem_holds(n2, pcat(p_frame(e, i, pc, n, a, b), pcat(p_xfer(e, i, pc, n, a, b), pcat(p_edge(i, pc, n, a, j, b),
        pcat(p_bound(a, b), p_rem(i, a, b)))))));
    assert(prem_holds(n2, gprem(e, i, pc, n, a, ga, j, b)));
}

/// The obligation (§16.5).
pub proof fn lemma_g_steps(e: Env)
    requires st_gdom(),
    ensures g_steps(e),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState| #[trigger] g_one(e, f, pc, a, ga, s) by {
        if let Some((i, n)) = insn_at(e.img, pc) {
            if let Some(succ) = post(e, i, pc, n, a) {
                if at_pc(e, f, pc, s) && desc(e, f, a, s) && crate::rel::rel_ok(e, f, a, s) && grel_ok(e, f, a, ga, s) {
                    if let StepOut::Next(t, ev) = step(ctx_of(e.img, f.b), s) {
                        assert forall|j: int| #[trigger] at_succ(e, f, succ, j, t) implies
                            prem_holds(nu2(e, f, a, s, succ[j].1, t), gprem(e, i, pc, n, a, ga, j, succ[j].1))
                            && ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1)) by {
                            lemma_gprem_holds(e, f, pc, a, ga, s, i, n, succ, t, j);
                        }
                    }
                }
            }
        }
    }
}

/// A target entry's facts and congruences hold after the step: each follows from the premises `q` (which hold
/// under `nu2`) by its witness, and means in `c` what it means in `b` (L2, L3, L4).
pub proof fn lemma_tgt(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, c: AbsSt, t: MState, q: Prem, gt: GRelS,
    fw: Seq<FWit>, cw: Seq<CWit>)
    requires st_gdom(), desc(e, f, b, t), prem_holds(nu2(e, f, a, s, b, t), q), tgt_cov(q, b, c, gt, fw, cw),
    ensures grel_ok(e, f, c, gt, t),
{
    let n2 = nu2(e, f, a, s, b, t);
    let nc = nu(e, f, c, t);
    assert forall|q2: int| 0 <= q2 < gt.fs.len() implies gholds(nc, #[trigger] gt.fs[q2]) by {
        assert(tgt_ok(b, c, gt.fs[q2].ts) && farkas_ok(q, fw[q2], lpost(gt.fs[q2])));
        assert(gholds(n2, lpost(gt.fs[q2])));
        assert(glin(n2, post_ts(gt.fs[q2].ts)) == glin(nc, gt.fs[q2].ts));
    }
    assert forall|q2: int| 0 <= q2 < gt.cs.len() implies gcong(nc, #[trigger] gt.cs[q2]) by {
        assert(tgt_ok(b, c, gt.cs[q2].ts) && cwit_ok(q, cw[q2], cpost(gt.cs[q2])));
        assert(gcong(n2, cpost(gt.cs[q2])));
        assert(glin(n2, post_ts(gt.cs[q2].ts)) == glin(nc, gt.cs[q2].ts));
    }
}

/// One covered edge (`st_gedge`'s body).
pub proof fn lemma_gedge1(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        st_gdom(), 0 <= k < at.len(), g.len() == at.len(), gok_at(e, at, g, k),
        gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j), grel_ok(e, f, at[k].1@, g[k].rel@, s),
    ensures
        match g[k].wit@[j] {
            EdgeWit::Dead(_) => false,
            EdgeWit::To { k: k2, .. } => (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
                && grel_ok(e, f, at[k2 as int].1@, g[k2 as int].rel@, t),
        },
{
    let (pc, a, b) = (at[k].0, at[k].1@, succ[j].1);
    let n2 = nu2(e, f, a, s, b, t);
    let p = gprem(e, i, pc, n, a, g[k].rel@, j, b);
    lemma_gprem_holds(e, f, pc, a, g[k].rel@, s, i, n, succ, t, j);
    assert(gedge_ok(e, at, g, k, i, n, succ, j));
    match g[k].wit@[j] {
        EdgeWit::Dead(w) => {
            assert(farkas_dead(p, w) && prem_holds(n2, p));
        },
        EdgeWit::To { k: k2, j2, fw, cw } => {
            let q = j2_prem(p, ne_lin(i, pc, n, a, j, b), j2);
            assert(prem_holds(n2, q));
            lemma_tgt(e, f, a, s, b, at[k2 as int].1@, t, q, g[k2 as int].rel@, fw@, cw@);
        },
    }
}

/// `st_gedge`.
pub proof fn lemma_gedge(e: Env)
    requires st_gdom(),
    ensures st_gedge(e),
{
    assert forall|f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, i: Instr, n: nat,
        succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #![trigger gok_at(e, at, g, k), gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)]
        (0 <= k < at.len() && g.len() == at.len() && gok_at(e, at, g, k) && gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)
            && grel_ok(e, f, at[k].1@, g[k].rel@, s)) implies match g[k].wit@[j] {
                EdgeWit::Dead(_) => false,
                EdgeWit::To { k: k2, .. } => (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
                    && grel_ok(e, f, at[k2 as int].1@, g[k2 as int].rel@, t),
            } by {
        lemma_gedge1(e, f, at, g, k, s, i, n, succ, t, j);
    }
}

/// `st_gseed`.
pub proof fn lemma_gseed(e: Env)
    requires st_gdom(),
    ensures st_gseed(e),
{
    assert forall|f: Frame, sym: u64, seed: crate::seed::Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, s: MState|
        #![trigger gseed_ok(sym, seed, at, g, w), desc(e, f, crate::judge::seed_state(seed), s)]
        (gseed_ok(sym, seed, at, g, w) && desc(e, f, crate::judge::seed_state(seed), s)
            && crate::seed::entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s) && f == crate::sound::frame_of(seed, f.b, f.ret, s)) implies match w {
            Some(EdgeWit::To { k, .. }) => (k as int) < at.len() && grel_ok(e, f, at[k as int].1@, g[k as int].rel@, s),
            _ => false,
        } by {
        let s0 = crate::judge::seed_state(seed);
        if let Some(EdgeWit::To { k, j2, fw, cw }) = w {
            let n2 = nu2(e, f, s0, s, s0, s);
            assert(prem_holds(n2, p_bound(s0, s0)));
            lemma_seed_links(e, f, sym, seed, s);
            assert(prem_holds(n2, p_link(s0, seed.views@)));
            lemma_tgt(e, f, s0, s, s0, at[k as int].1@, s, seed_prem(seed), g[k as int].rel@, fw@, cw@);
        }
    }
}

/// C5: a root's entry state holds the seed's links (`seed::view_at`: an `At(l, z)` view's length is the count at `l`
/// times `z`; `frame_of` takes the views at entry).
proof fn lemma_seed_links(e: Env, f: Frame, sym: u64, seed: crate::seed::Seed, s: MState)
    requires
        desc(e, f, crate::judge::seed_state(seed), s),
        crate::seed::entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s), f == crate::sound::frame_of(seed, f.b, f.ret, s),
    ensures prem_holds(nu2(e, f, crate::judge::seed_state(seed), s, crate::judge::seed_state(seed), s),
        p_link(crate::judge::seed_state(seed), seed.views@)),
{
    let vs = seed.views@;
    crate::sound::lemma_frame_of(seed, f.b, f.ret, s);
    crate::sound_entry::lemma_views_len(seed);
    assert forall|k: int| 0 <= k < vs.len() implies (match (#[trigger] vs[k]).len {
        crate::seed::ViewLen::At(crate::seed::Loc::Reg(r), z) => k < f.views.len()
            && s.gpr[crate::rel_alu::gi(r)] as int * z as int == f.views[k].1,
        _ => true,
    }) by {
        reveal(crate::sound::va);
        assert(crate::seed::view_at(s, vs[k]) is Some);
    }
    crate::gdom_edge::lemma_links(e, f, crate::judge::seed_state(seed), s, vs);
}

/// The domain's three results from L1 to L9: what the cutover's soundness proof uses (integration calls it after
/// `lemma_st_gdom`).
pub proof fn lemma_gdom(e: Env)
    requires st_gdom(),
    ensures g_steps(e), st_gedge(e), st_gseed(e),
{
    lemma_g_steps(e);
    lemma_gedge(e);
    lemma_gseed(e);
}

/// L1 to L9, from the fills (G1: `gdom_arith`; G2: `gdom_eff`; G3: `gdom_edge`).
pub proof fn lemma_st_gdom()
    ensures st_gdom(),
{
    crate::gdom_arith::lemma_g1();
    crate::gdom_edge::lemma_p_pre();
    crate::gdom_edge::lemma_gmean();
    crate::gdom_eff::lemma_p_xfer();
    crate::gdom_eff::lemma_p_frame();
    crate::gdom_edge::lemma_p_edge();
    crate::gdom_edge::lemma_p_bound();
    crate::gdom_eff::lemma_p_rem();
}

} // verus!
