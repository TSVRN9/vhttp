//! **The pieces of the simulation that call a leaf** (docs/x86/calls.md E7). A block of MIR that ends in the call of a leaf is one step; the machine's piece for
//! it is the code up to the leaf's entry, the leaf's own run, and the code after its return. `served` says what the middle does on both sides, for each
//! leaf shown once here (the allocator) and in `ef_piece_sys` (the kernel); `thm_leaf_piece` puts it between the other two.
#[cfg(verus_keep_ghost)]
use crate::ef_run::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, How, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, io_of};
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, lemma_leads_trans};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
use ctmir::sem_eff::{EEnv, EFr, EOut, Er, Io, Mem, Pl, St, Uk, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::*;
use ctmir::sem_eff_leaf::{LRes, Leaf};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::*;
use ctmir::sem_eff_run::Tgt;
use vstd::prelude::*;

verus! {

/// Both runs in the middle of a piece: MIR has run the block's statements, the machine is at the leaf's entry, or has come back from it.
pub ghost struct Mid { pub ch: Ch, pub mem: Mem, pub io: Io, pub s: MState, pub k: nat }

/// The machine goes from `a` to `b`, and the exchanges grow by those it makes.
pub open spec fn moves(w: Side, a: Mid, b: Mid, h: How) -> bool {
    leads(w.z, a.s, a.k, b.s, h.tr, h.cs, h.b) && b.k == a.k + h.cs.len() && prefix(a.io, b.io) && io_in(b.io) == io_in(a.io) + io_of(h.cs) && ch_le(a.ch, b.ch)
}

/// **The leaf `l`, called with `t` for a result of type `rt`**, gives the bytes `bs`, and `b` is where both sides are then.
#[verifier::opaque]
pub open spec fn served(w: Side, a: Mid, t: Tgt, l: Leaf, rt: Ty, b: Mid, bs: Seq<AB>, h: How) -> bool {
    moves(w, a, b, h) && forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) ==> leaf(w.m, e, a.mem, a.io, l, t.g, t.vs, rt) == LRes::Val(b.mem, b.io, bs)
}

/// `p`'s block comes, with memory `mem` and frame `fr`, to the call of `t`.
pub open spec fn comes_to(w: Side, p: Pt, e: EEnv, mem: Mem, fr: EFr, t: Tgt, d: Pl, next: Option<nat>) -> bool {
    step(w.m, e, p.c) == call(w.m, e, p.c, mem, fr, t, Some(d), next)
}

pub open spec fn is_leaf_of(w: Side, t: Tgt, l: Leaf) -> bool { t.j < w.m.insts@.len() && leaf_of(w.m.insts@[t.j as int]) == Some(l) }

pub proof fn lemma_adv1(w: Side, e: EEnv, p: Pt)
    ensures adv(w.m, e, p.c, 1) == step(w.m, e, p.c),
{
    reveal_with_fuel(adv, 2);
}

/// **A piece with a leaf in it.** `h0`: the machine up to the leaf's entry; `h`: the leaf; `h1`: from its return to the next cut. `m2`: MIR's memory with the
/// result where the call wants it.
#[verifier::spinoff_prover]
pub proof fn thm_leaf_piece(w: Side, p: Pt, a: Mid, l: Leaf, t: Tgt, b: Mid, bs: Seq<AB>, fr: EFr, d: Pl, k: nat, m2: Mem, p1: Pt, h0: How, h: How, h1: How) -> (g: How)
    requires
        a.ch == p.ch, a.io == p.c.io, a.k == p.k, leads(w.z, p.s, p.k, a.s, h0.tr, seq![], h0.b),
        is_leaf_of(w, t, l), served(w, a, t, l, d.ty, b, bs, h),
        p1.ch == b.ch, p1.k == b.k, leads(w.z, b.s, b.k, p1.s, h1.tr, seq![], h1.b), h0.b + h.b + h1.b >= 1,
        at(ctmir::sem_eff::Cfg { io: b.io, ..p.c }, m2, fr, k) == St::Go(p1.c),
        forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) ==> comes_to(w, p, e, a.mem, fr, t, d, Some(k)) && set(w.m, e, b.mem, d, bs) == Ok::<Mem, Er>(m2),
    ensures piece(w, p, p1, g),
{
    hide(leaf);
    hide(leaf_of);
    hide(step);
    hide(set);
    hide(follows);
    hide(panics);
    reveal(served);
    let e0 = Seq::<(MState, MState)>::empty();
    assert(p.k + e0.len() == p.k);
    lemma_leads_trans(w.z, p.s, p.k, a.s, h0.tr, e0, h0.b, b.s, h.tr, h.cs, h.b);
    assert(e0 + h.cs =~= h.cs);
    lemma_leads_trans(w.z, p.s, p.k, b.s, h0.tr + h.tr, h.cs, h0.b + h.b, p1.s, h1.tr, e0, h1.b);
    assert(h.cs + e0 =~= h.cs);
    let g = How { a: 1, b: h0.b + h.b + h1.b, tr: h0.tr + h.tr + h1.tr, cs: h.cs };
    assert(p1.c.io == b.io);
    reveal(piece);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p1.ch, p1.c.io) implies adv(w.m, e, p.c, 1) == St::Go(p1.c) by {
        lemma_adv1(w, e, p);
        assert(comes_to(w, p, e, a.mem, fr, t, d, Some(k)));
        assert(leaf(w.m, e, a.mem, a.io, l, t.g, t.vs, d.ty) == LRes::Val(b.mem, b.io, bs));
    }
    g
}

/// The call of a leaf without a defined result.
#[verifier::spinoff_prover]
proof fn lemma_call_err(m: ctmir::mir::MirCrate, e: EEnv, c: ctmir::sem_eff::Cfg, mem: Mem, fr: EFr, t: Tgt, d: Pl, k: Option<nat>, l: Leaf, r: Er)
    requires t.j < m.insts@.len(), leaf_of(m.insts@[t.j as int]) == Some(l), k is Some || !panics(m.insts@[t.j as int]), leaf(m, e, mem, c.io, l, t.g, t.vs, d.ty) == LRes::Err(r),
    ensures call(m, e, c, mem, fr, t, Some(d), k) == St::Halt(EOut::Stop(r, c.io)),
{
    hide(leaf);
    hide(leaf_of);
    hide(panics);
    hide(enter);
    hide(set);
    hide(at);
}

/// MIR's step on a leaf without a defined result.
#[verifier::spinoff_prover]
proof fn lemma_leaf_ub(w: Side, p: Pt, e: EEnv, mem: Mem, l: Leaf, t: Tgt, fr: EFr, d: Pl, k: Option<nat>, u: Uk)
    requires
        is_leaf_of(w, t, l), k is Some || !panics(w.m.insts@[t.j as int]), comes_to(w, p, e, mem, fr, t, d, k),
        leaf(w.m, e, mem, p.c.io, l, t.g, t.vs, d.ty) == LRes::Err(Er::Ub(u)),
    ensures adv(w.m, e, p.c, 1) == St::Halt(EOut::Stop(Er::Ub(u), p.c.io)),
{
    hide(leaf);
    hide(leaf_of);
    hide(step);
    hide(call);
    hide(panics);
    lemma_adv1(w, e, p);
    lemma_call_err(w.m, e, p.c, mem, fr, t, d, k, l, Er::Ub(u));
}

/// Undefined behaviour ends both runs: whatever the machine does then is allowed.
#[verifier::spinoff_prover]
proof fn lemma_ub_ends(w: Side, p: Pt, u: Uk, g: How)
    requires g.a == 1, forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) ==> adv(w.m, e, p.c, 1) == St::Halt(EOut::Stop(Er::Ub(u), p.c.io)),
    ensures ending(w, p, p.ch, EOut::Stop(Er::Ub(u), p.c.io), p.s, g),
{
    hide(follows);
    hide(dies);
    hide(mach);
    hide(io_of);
    hide(io_in);
    lemma_prefix_refl(p.ch.ob);
    lemma_prefix_refl(p.ch.mp);
    reveal(ending);
}

/// **A leaf without a defined result** ends both runs.
#[verifier::spinoff_prover]
pub proof fn thm_leaf_ub(w: Side, p: Pt, mem: Mem, l: Leaf, t: Tgt, fr: EFr, d: Pl, k: Option<nat>, u: Uk) -> (g: How)
    requires
        is_leaf_of(w, t, l), k is Some || !panics(w.m.insts@[t.j as int]),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) ==> comes_to(w, p, e, mem, fr, t, d, k) && leaf(w.m, e, mem, p.c.io, l, t.g, t.vs, d.ty) == LRes::Err(Er::Ub(u)),
    ensures ending(w, p, p.ch, EOut::Stop(Er::Ub(u), p.c.io), p.s, g),
{
    hide(leaf);
    hide(is_leaf_of);
    hide(comes_to);
    hide(follows);
    hide(panics);
    let g = How { a: 1, b: 0, tr: seq![], cs: seq![] };
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) implies adv(w.m, e, p.c, 1) == St::Halt(EOut::Stop(Er::Ub(u), p.c.io)) by {
        lemma_leaf_ub(w, p, e, mem, l, t, fr, d, k, u);
    }
    lemma_ub_ends(w, p, u, g);
    g
}

} // verus!
