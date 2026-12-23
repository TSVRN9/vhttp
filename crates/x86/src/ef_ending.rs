//! **Where a leaf ends the run** (docs/x86/calls.md §2.5, stage E7): MIR leaves the call, or the block before it, undefined; or the leaf is `rt_exit`, which returns on neither side.
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::ef_go::{goal, lemma_over};
#[cfg(verus_keep_ghost)]
use crate::ef_leaves::halts;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::*;
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::num_at;
#[cfg(verus_keep_ghost)]
use crate::ef_piece_sys::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{ch_le, ending, follows, mach};
use crate::ef_sim::{Ch, How, Pt, Side};
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_stand::*;
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::*;
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::rt_code::exit_code;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::ef_state::SSt;
use crate::tv_term::{Fact, Node};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Er, EOut, St, Uk};
use ctmir::sem_eff::{EFr, EV, Mem, Pl};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{leaf, num_arg, LRes};
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{panics, step};
#[cfg(verus_keep_ghost)]
use crate::ef_run::adv;
use vstd::prelude::*;

verus! {

/// Argument `i` is a number with the low half of `x`, or no number at all.
pub open spec fn num32_in(vs: Seq<EV>, i: int, x: u64) -> bool {
    0 <= i < vs.len() && match num_arg(vs[i]) { Ok(n) => same32(n, x), Err(r) => r == Er::Ub(Uk::Invalid) }
}

/// The run of `p` under more choices ends: so does `p`'s.
proof fn lemma_ending_from(w: Side, p: Pt, ch1: Ch, o: EOut, s1: crate::state::MState, h: How)
    requires ch_le(p.ch, ch1), ending(w, Pt { ch: ch1, ..p }, ch1, o, s1, h),
    ensures ending(w, p, ch1, o, s1, h),
{
    reveal(ending);
}

/// **MIR leaves the leaf undefined.**
#[verifier::spinoff_prover]
pub proof fn thm_end_ub(w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, c: LCall, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, u: Uk)
    requires to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), c.k is Some || !panics(w.m.insts@[tg.j as int]), halts(w, l, amid(p, ch1, mem, fr), tg, d.ty, u),
    ensures goal(w, inv, p, g),
{
    hide(leaf);
    hide(panics);
    hide(comes_to);
    hide(follows);
    let q = Pt { ch: ch1, ..p };
    assert(is_leaf_of(w, tg, l));
    assert forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) implies comes_to(w, q, e, mem, fr, tg, d, after(c)) && leaf(w.m, e, mem, p.c.io, l, tg.g, tg.vs, d.ty) == LRes::Err(Er::Ub(u)) by {
        assert(comes_to(w, p, e, mem, fr, tg, d, after(c)));
        assert(comes_to(w, q, e, mem, fr, tg, d, after(c))) by { reveal(comes_to); }
        assert(follows(w.fx, e, amid(p, ch1, mem, fr).ch, amid(p, ch1, mem, fr).c.io));
    }
    let h = thm_leaf_ub(w, q, mem, l, tg, fr, d, after(c), u);
    lemma_ending_from(w, p, ch1, EOut::Stop(Er::Ub(u), p.c.io), p.s, h);
    lemma_over(w, inv, p, ch1, EOut::Stop(Er::Ub(u), p.c.io), p.s, h, g);
}

/// **MIR leaves the block undefined before the call.**
#[verifier::spinoff_prover]
pub proof fn thm_end_block(w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, c: LCall, b: Bk, v: Vw, p: Pt, ch1: Ch, x: Er)
    requires to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Err(x)),
    ensures goal(w, inv, p, g),
{
    let o = EOut::Stop(x, p.c.io);
    let h = How { a: 1, b: 0, tr: seq![], cs: seq![] };
    assert forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) implies adv(w.m, e, p.c, 1) == St::Halt(o) by { lemma_adv1(w, e, p); }
    assert(ending(w, p, ch1, o, p.s, h)) by { reveal(ending); }
    lemma_over(w, inv, p, ch1, o, p.s, h, g);
}

/// **`rt_exit`.**
#[verifier::spinoff_prover]
pub proof fn thm_end_exit(w: Side, inv: spec_fn(Pt) -> bool, g: Went, we: We, sym: u64, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, c: LCall, b0: Bk, b: Bk, v0: Vw, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl)
    requires
        to_leaf(w, Leaf::Exit, c, ns, fs, st, b0, p, ch1, v0, Ok((mem, fr, tg, d))), !panics(w.m.insts@[tg.j as int]), tg.vs.len() == 1, num32_in(tg.vs, 0, p.s.gpr[7]),
        holds(we.img, sym, exit_code()), enters_leaf(we, w, 0, b, v, amid(p, ch1, mem, fr)), p.s.rip == wrap(we.base + sym), env_ok(w.z.e), p.s.gpr[4] + 16 <= u64::MAX, mapped(p.s, p.s.gpr[4], 16),
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    match num_arg(tg.vs[0]) {
        Err(_) => {
            assert(halts(w, Leaf::Exit, pm, tg, d.ty, Uk::Invalid));
            thm_end_ub(w, inv, g, Leaf::Exit, ns, fs, st, c, b0, v0, p, ch1, mem, fr, tg, d, Uk::Invalid);
        },
        Ok(n) => {
            let q = Pt { ch: ch1, ..p };
            let h0 = How { a: 0, b: 0, tr: seq![], cs: seq![] };
            crate::mem_run::lemma_goes_refl(w.z, p.s);
            crate::rt_more::lemma_leads_goes(w.z, w.z, p.s, p.k, p.s, seq![], 0);
            assert(is_leaf_of(w, tg, Leaf::Exit));
            assert forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, q.ch, q.c.io) implies comes_to(w, q, e, mem, fr, tg, d, after(c)) by {
                assert(comes_to(w, p, e, mem, fr, tg, d, after(c)));
                reveal(comes_to);
            }
            assert(at_asm(we.img, w, lay_leaf(we, 0, b, pm), sym, exit_code(), p.s));
            let (o, s1, h) = thm_piece_exit(we.img, w, lay_leaf(we, 0, b, pm), sym, q, mem, p.s, tg, fr, d, after(c), n, h0);
            lemma_ending_from(w, p, ch1, o, s1, h);
            lemma_over(w, inv, p, ch1, o, s1, h, g);
        },
    }
}

} // verus!
