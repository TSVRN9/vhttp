//! **The inside of a piece** (docs/x86/calls.md §2.2): `ef_sim::closed` step by step, backwards. `goal(p)` says that from the pair `p` the two runs
//! come to a related pair or to a common end. It holds of a related pair, and of any pair from which some steps of either side alone lead to one of which it
//! holds. So the machine and MIR may go on in any order, which is what a compiler that moves code asks for; and a checker that has shown `goal` after a
//! step need not say how far either run went.
//!
//! No exchange happens inside a piece: a system call ends one (`lemma_last`), so where MIR has undefined behaviour the machine has made nothing that MIR has not.
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, io_of};
use crate::ef_run::*;
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, lemma_leads_goes, lemma_leads_trans};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::run;
#[cfg(verus_keep_ghost)]
use crate::whole::dying;
use ctmir::mir::MirCrate;
use ctmir::sem_eff::{Cfg, EEnv, EOut, Er, IoCall, Mem, St, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_blank::{no_answer, thm_blank, up, up_s};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::step;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
use vstd::prelude::*;

verus! {

/// Which sides have made a step since the piece began: a piece is one of both.
#[derive(Clone, Copy)]
pub struct Went { pub mir: bool, pub mach: bool }

/// `ef_sim::piece` without its counts.
#[verifier::opaque]
pub open spec fn part(w: Side, p: Pt, p1: Pt, h: How) -> bool {
    &&& mach(w, p, p1.s, p1.c.io, h) && p1.k == p.k + h.cs.len() && ch_le(p.ch, p1.ch)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, p1.ch, p1.c.io) ==> adv(w.m, e, p.c, h.a) == St::Go(p1.c)
}

pub open spec fn comes_to(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, g: Went, p1: Pt, h: How) -> bool { inv(p1) && part(w, p, p1, h) && (g.mir || h.a >= 1) && (g.mach || h.b >= 1) }

/// **From `p` the runs go on to a related pair, or end together.**
#[verifier::opaque]
pub open spec fn goal(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, g: Went) -> bool { has_end(w, p) || exists|p1: Pt, h: How| #[trigger] comes_to(w, inv, p, g, p1, h) }

/// `a` steps of MIR and `b` of the machine, without an exchange, lead from `p` to `p1`.
pub open spec fn on(w: Side, p: Pt, p1: Pt, a: nat, b: nat, tr: Seq<Leak>) -> bool {
    &&& leads(w.z, p.s, p.k, p1.s, tr, seq![], b) && p1.k == p.k && p1.c.io == p.c.io && ch_le(p.ch, p1.ch)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, p1.ch, p.c.io) ==> adv(w.m, e, p.c, a) == St::Go(p1.c)
}

// ---- the end of a piece ----

/// A related pair.
pub proof fn lemma_arrive(w: Side, inv: spec_fn(Pt) -> bool, p: Pt)
    requires inv(p),
    ensures goal(w, inv, p, Went { mir: true, mach: true }),
{
    reveal(goal);
    reveal(part);
    reveal(adv);
    let h = How { a: 0, b: 0, tr: seq![], cs: seq![] };
    crate::mem_run::lemma_goes_refl(w.z, p.s);
    lemma_leads_goes(w.z, w.z, p.s, p.k, p.s, seq![], 0);
    lemma_prefix_refl(p.ch.ob);
    lemma_prefix_refl(p.ch.mp);
    lemma_prefix_refl(p.c.io);
    assert(io_in(p.c.io) + io_of(h.cs) =~= io_in(p.c.io));
    assert(comes_to(w, inv, p, Went { mir: true, mach: true }, p, h));
}

/// Steps with exchanges, right before a related pair.
pub proof fn lemma_last(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, p1: Pt, h: How, g: Went)
    requires inv(p1), part(w, p, p1, h), g.mir || h.a >= 1, g.mach || h.b >= 1,
    ensures goal(w, inv, p, g),
{
    reveal(goal);
    assert(comes_to(w, inv, p, g, p1, h));
}

/// Both runs end.
pub proof fn lemma_over(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, ch1: Ch, o: EOut, s1: MState, h: How, g: Went)
    requires ending(w, p, ch1, o, s1, h),
    ensures goal(w, inv, p, g),
{
    reveal(goal);
}

// ---- steps back ----

/// The calls of the machine's next `n` steps.
spec fn calls_of(w: Side, s: MState, k: nat, n: nat) -> Seq<(MState, MState)> { run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n).calls }

/// Steps without a call are not seen in the calls.
proof fn lemma_calls_back(w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat, n: nat)
    requires leads(w.z, s, k, s1, tr, seq![], b),
    ensures calls_of(w, s, k, n + b) == calls_of(w, s1, k, n),
{
    reveal(leads);
    assert(run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n + b).calls == Seq::<(MState, MState)>::empty() + calls_of(w, s1, k, n));
    assert(Seq::<(MState, MState)>::empty() + calls_of(w, s1, k, n) =~= calls_of(w, s1, k, n));
}

/// The steps before make no exchange.
proof fn lemma_dies_early(w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat, n: nat)
    requires leads(w.z, s, k, s1, tr, seq![], b), n < b,
    ensures io_of(calls_of(w, s, k, n)).len() == 0,
{
    hide(run);
    lemma_run_more(w, s, k, n, b);
    lemma_calls_back(w, s, k, s1, tr, b, 0);
    assert(calls_of(w, s1, k, 0).len() == 0) by { reveal(run); }
    assert(io_of(calls_of(w, s1, k, 0)) =~= seq![]);
    let x = io_of(calls_of(w, s, k, n));
    assert(x.len() == 0) by { assert(io_of(calls_of(w, s, k, b)).take(x.len() as int) == x); }
}

/// What the machine makes after steps without a call: no more than from where they lead.
proof fn lemma_dies_back(w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat)
    requires leads(w.z, s, k, s1, tr, seq![], b), dies(w, s1, k),
    ensures dies(w, s, k),
{
    hide(run);
    assert forall|n: nat| dying(io_of((#[trigger] run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n)).calls)) by {
        if n >= b {
            lemma_calls_back(w, s, k, s1, tr, b, (n - b) as nat);
            assert(dying(io_of(run(w.z.ctx, w.z.e, s1, w.z.ret, w.z.rsp0, k, (n - b) as nat).calls)));
        } else {
            lemma_dies_early(w, s, k, s1, tr, b, n);
            assert(dying(io_of(calls_of(w, s, k, n)))) by { reveal(dying); }
        }
    }
}

proof fn lemma_mach_back(w: Side, p: Pt, p1: Pt, a: nat, b: nat, tr: Seq<Leak>, s2: MState, io2: EIo, h: How)
    requires on(w, p, p1, a, b, tr), mach(w, p1, s2, io2, h),
    ensures mach(w, p, s2, io2, How { a: a + h.a, b: b + h.b, tr: tr + h.tr, cs: h.cs }),
{
    lemma_leads_trans(w.z, p.s, p.k, p1.s, tr, seq![], b, s2, h.tr, h.cs, h.b);
    assert(Seq::<(MState, MState)>::empty() + h.cs =~= h.cs);
}

proof fn lemma_adv_back(w: Side, p: Pt, p1: Pt, a: nat, b: nat, tr: Seq<Leak>, ch2: Ch, io2: EIo, a2: nat, e: EEnv)
    requires on(w, p, p1, a, b, tr), ch_le(p1.ch, ch2), prefix(p1.c.io, io2), follows(w.fx, e, ch2, io2),
    ensures adv(w.m, e, p.c, a + a2) == adv(w.m, e, p1.c, a2),
{
    lemma_follows_less(w.fx, e, p1.ch, p1.c.io, ch2, io2);
    lemma_adv_add(w.m, e, p.c, a, a2);
}

/// **Steps of either side, or both, that make no exchange.**
pub proof fn lemma_back(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, p1: Pt, a: nat, b: nat, tr: Seq<Leak>, g: Went)
    requires on(w, p, p1, a, b, tr), goal(w, inv, p1, Went { mir: g.mir || a >= 1, mach: g.mach || b >= 1 }),
    ensures goal(w, inv, p, g),
{
    reveal(goal);
    let g1 = Went { mir: g.mir || a >= 1, mach: g.mach || b >= 1 };
    if has_end(w, p1) {
        let (ch2, o, s2, h) = choose|ch1: Ch, o: EOut, s1: MState, h: How| #[trigger] ending(w, p1, ch1, o, s1, h);
        let h2 = How { a: a + h.a, b: b + h.b, tr: tr + h.tr, cs: h.cs };
        assert(ending(w, p, ch2, o, s2, h2)) by {
            reveal(ending);
            lemma_ch_trans(p.ch, p1.ch, ch2);
            lemma_prefix_refl(p1.c.io);
            if o matches EOut::Stop(Er::Panic, _) { lemma_dies_back(w, p.s, p.k, p1.s, tr, b); }
            if o is Exit { lemma_mach_back(w, p, p1, a, b, tr, s2, io_out(o), h); }
            assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch2, io_out(o)) implies adv(w.m, e, p.c, h2.a) == St::Halt(o) by { lemma_adv_back(w, p, p1, a, b, tr, ch2, io_out(o), h.a, e); }
        }
    } else {
        let (p2, h) = choose|p2: Pt, h: How| #[trigger] comes_to(w, inv, p1, g1, p2, h);
        let h2 = How { a: a + h.a, b: b + h.b, tr: tr + h.tr, cs: h.cs };
        assert(part(w, p, p2, h2)) by {
            reveal(part);
            lemma_ch_trans(p.ch, p1.ch, p2.ch);
            lemma_mach_back(w, p, p1, a, b, tr, p2.s, p2.c.io, h);
            assert forall|e: EEnv| #[trigger] follows(w.fx, e, p2.ch, p2.c.io) implies adv(w.m, e, p.c, h2.a) == St::Go(p2.c) by { lemma_adv_back(w, p, p1, a, b, tr, p2.ch, p2.c.io, h.a, e); }
        }
        assert(comes_to(w, inv, p, g, p2, h2));
    }
}

/// A part without exchanges.
proof fn lemma_quiet(w: Side, p: Pt, p1: Pt, h: How)
    requires part(w, p, p1, h), p1.k == p.k,
    ensures on(w, p, p1, h.a, h.b, h.tr),
{
    reveal(part);
    assert(h.cs =~= seq![]);
    assert(io_of(h.cs) =~= seq![]);
    assert(io_in(p1.c.io).len() == p1.c.io.len() && io_in(p.c.io).len() == p.c.io.len());
    assert(p1.c.io =~= p.c.io);
}

/// The same for a relation that has more pairs.
pub proof fn lemma_goal_wide(w: Side, inv: spec_fn(Pt) -> bool, j: spec_fn(Pt) -> bool, p: Pt, g: Went)
    requires goal(w, inv, p, g), forall|q: Pt| #[trigger] inv(q) ==> j(q),
    ensures goal(w, j, p, g),
{
    reveal(goal);
    if !has_end(w, p) {
        let (p1, h) = choose|p1: Pt, h: How| #[trigger] comes_to(w, inv, p, g, p1, h);
        assert(comes_to(w, j, p, g, p1, h));
    }
}

/// **One goal after another**: `j` is where the first leads, without an exchange.
pub proof fn lemma_then(w: Side, inv: spec_fn(Pt) -> bool, j: spec_fn(Pt) -> bool, p: Pt, g: Went)
    requires goal(w, j, p, Went { mach: true, ..g }), forall|p1: Pt| #[trigger] j(p1) ==> p1.k == p.k && goal(w, inv, p1, Went { mir: false, mach: false }),
    ensures goal(w, inv, p, g),
{
    if has_end(w, p) { reveal(goal); } else {
        assert(exists|p1: Pt, h: How| #[trigger] comes_to(w, j, p, Went { mach: true, ..g }, p1, h)) by { reveal(goal); }
        let (p1, h) = choose|p1: Pt, h: How| #[trigger] comes_to(w, j, p, Went { mach: true, ..g }, p1, h);
        assert(j(p1));
        lemma_quiet(w, p, p1, h);
        lemma_more_went(w, inv, p1, Went { mir: g.mir || h.a >= 1, mach: g.mach || h.b >= 1 });
        lemma_back(w, inv, p, p1, h.a, h.b, h.tr, g);
    }
}

/// Less is asked of a piece that has begun.
proof fn lemma_more_went(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, g: Went)
    requires goal(w, inv, p, Went { mir: false, mach: false }),
    ensures goal(w, inv, p, g),
{
    reveal(goal);
    if !has_end(w, p) {
        let (p1, h) = choose|p1: Pt, h: How| #[trigger] comes_to(w, inv, p, Went { mir: false, mach: false }, p1, h);
        assert(comes_to(w, inv, p, g, p1, h));
    }
}

/// Steps of the machine.
pub proof fn lemma_mach_step(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, s1: MState, tr: Seq<Leak>, b: nat, g: Went)
    requires leads(w.z, p.s, p.k, s1, tr, seq![], b), goal(w, inv, Pt { s: s1, ..p }, Went { mach: g.mach || b >= 1, ..g }),
    ensures goal(w, inv, p, g),
{
    lemma_ch_refl(p.ch);
    reveal(adv);
    lemma_back(w, inv, p, Pt { s: s1, ..p }, 0, b, tr, g);
}

// ---- a step of MIR ----

/// What a pointer's bytes are as numbers (`EEnv::num`).
pub type Nums = spec_fn(Mem, PV) -> Seq<u8>;

/// The numbers `f` are those that `ch` has settled, where it has any.
pub open spec fn agrees(f: Nums, ch: Ch) -> bool { forall|mem: Mem, p: PV| ch.nu.contains_key((mem, p)) ==> #[trigger] f(mem, p) == ch.nu[(mem, p)] }

pub open spec fn nums_of(ch: Ch) -> Nums { |mem: Mem, p: PV| if ch.nu.contains_key((mem, p)) { ch.nu[(mem, p)] } else { seq![] } }

/// The environment that says where the objects of `ch` lie and has the numbers `f`, and nothing more: a step of MIR may be looked at under it alone.
pub open spec fn spot(fx: Fx, ch: Ch, f: Nums) -> EEnv {
    EEnv {
        heap: |sh: Seq<BShape>, n: nat, al: nat| if sh.len() < ch.ob.len() { ch.ob[sh.len() as int] } else { Some(0nat) },
        stack: |sh: Seq<BShape>, n: nat, al: nat| if sh.len() < ch.ob.len() { ch.ob[sh.len() as int] } else { None },
        map: |ms: Seq<(nat, nat)>, n: nat| u64::MAX as nat + 1, io: |io: EIo, q: IoCall| no_answer(),
        glob: fx.glob, func: fx.func, cmp: fx.cmp, strict: false, num: Some(f),
    }
}

/// **One step of MIR from `c` ends in `r`**, whatever the numbers are that `ch` has not settled: a read that takes one must have its key in `ch.nu`.
pub open spec fn ends(w: Side, ch: Ch, c: Cfg, r: St) -> bool { forall|f: Nums| #[trigger] agrees(f, ch) ==> step(w.m, spot(w.fx, ch, f), c) == r }

/// The end, if there is one for all numbers.
pub open spec fn end_of(w: Side, ch: Ch, c: Cfg) -> St { step(w.m, spot(w.fx, ch, nums_of(ch)), c) }

pub proof fn lemma_spot(w: Side, c: Cfg, ch: Ch, e: EEnv, io: EIo, r: St)
    requires follows(w.fx, e, ch, io), ends(w, ch, c, r),
    ensures up_s(step(w.m, e, c), r),
{
    let f = e.num->Some_0;
    assert(agrees(f, ch));
    assert(up(e, spot(w.fx, ch, f), ch.ob.len())) by { reveal(up); }
    thm_blank(w.m, e, spot(w.fx, ch, f), ch.ob.len(), c);
}

/// **One step of MIR**, with its new objects where `ch1` has them.
pub proof fn lemma_mir_step(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, ch1: Ch, c1: Cfg, g: Went)
    requires
        ch_le(p.ch, ch1), ends(w, ch1, p.c, St::Go(c1)), c1.io == p.c.io, goal(w, inv, Pt { ch: ch1, c: c1, ..p }, Went { mir: true, ..g }),
    ensures goal(w, inv, p, g),
{
    crate::mem_run::lemma_goes_refl(w.z, p.s);
    lemma_leads_goes(w.z, w.z, p.s, p.k, p.s, seq![], 0);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) implies adv(w.m, e, p.c, 1) == St::Go(c1) by { lemma_spot(w, p.c, ch1, e, p.c.io, St::Go(c1)); lemma_adv_one(w.m, e, p.c); }
    lemma_back(w, inv, p, Pt { ch: ch1, c: c1, ..p }, 1, 0, seq![], g);
}

/// One step, which is undefined: nothing is left to show. Or a panic: the machine must be at one too.
pub proof fn lemma_mir_stop(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, ch1: Ch, r: Er, g: Went)
    requires ch_le(p.ch, ch1), ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io))), r is Ub || (r is Panic && dies(w, p.s, p.k)),
    ensures goal(w, inv, p, g),
{
    hide(step);
    let h = How { a: 1, b: 0, tr: seq![], cs: seq![] };
    assert(ending(w, p, ch1, EOut::Stop(r, p.c.io), p.s, h)) by {
        reveal(ending);
        assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) implies adv(w.m, e, p.c, 1) == St::Halt(EOut::Stop(r, p.c.io)) by { lemma_spot(w, p.c, ch1, e, p.c.io, St::Halt(EOut::Stop(r, p.c.io))); lemma_adv_one(w.m, e, p.c); }
    }
    lemma_over(w, inv, p, ch1, EOut::Stop(r, p.c.io), p.s, h, g);
}

proof fn lemma_adv_one(m: MirCrate, e: EEnv, c: Cfg)
    ensures adv(m, e, c, 1) == step(m, e, c),
{
    reveal_with_fuel(adv, 2);
}

// ---- all pieces ----

/// **If from every related pair the runs go on to one, or end, `ef_sim::theorem_main` applies.**
pub proof fn lemma_closed(w: Side, inv: spec_fn(Pt) -> bool)
    requires forall|p: Pt| #[trigger] inv(p) ==> goal(w, inv, p, Went { mir: false, mach: false }),
    ensures closed(w, inv),
{
    reveal(closed);
    assert forall|p: Pt| #[trigger] inv(p) implies has_piece(w, inv, p) || has_end(w, p) by {
        reveal(goal);
        if !has_end(w, p) {
            let (p1, h) = choose|p1: Pt, h: How| #[trigger] comes_to(w, inv, p, Went { mir: false, mach: false }, p1, h);
            assert(piece(w, p, p1, h)) by { reveal(piece); reveal(part); }
        }
    }
}

} // verus!
