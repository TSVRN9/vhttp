//! **The states of MIR that the pieces say nothing of** (docs/x86/calls.md §2.1): one gone deeper than the stack is measured for (`ef_act::sunk`), and one about to
//! make a copy that may cut a pointer in two (`ef_bulk::torn`) or to send the kernel a byte of one (`ef_spill`). `ef_led::inv_of` holds of them as they are, so from such a pair nothing goes on. `tame` says, of MIR alone, that no run comes
//! to one. Under it the pairs that a run does come to are a simulation, which is what `ef_begin::stepped` asks for (`theorem_tame`).
#[cfg(verus_keep_ghost)]
use crate::ef_act::sunk;
#[cfg(verus_keep_ghost)]
use crate::ef_begin::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_haul::Haul;
#[cfg(verus_keep_ghost)]
use crate::ef_haul::{three, torn_all, torn_at, torn_by};
#[cfg(verus_keep_ghost)]
use crate::ef_run::*;
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_spill::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::Body;
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Io, IoCall};
use ctmir::sem_eff::{Cfg, EEnv, EFr, Mem, St, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_blank::{lemma_opers, lemma_stmts, no_answer, up};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{enter, Tgt};
use vstd::prelude::*;

verus! {

// ---- on MIR alone ----

/// The next step of `c` makes a copy that may cut a pointer in two.
pub open spec fn tears(m: MirCrate, e: EEnv, c: Cfg) -> bool { exists|h: Haul, mem: Mem, fr: EFr, xs: Seq<EV>| #[trigger] torn_by(m, h, c, e, mem, fr, xs) }

/// **No run from `c0` comes to a state that the pieces say nothing of.**
pub open spec fn tame(m: MirCrate, e: EEnv, c0: Cfg) -> bool { forall|n: nat| (#[trigger] adv(m, e, c0, n) matches St::Go(c) ==> !sunk(c.stk) && !tears(m, e, c) && !spills(m, e, c)) }

/// `c` is what `rt_start(at, mode)`, the body of `insts[i]`, begins with (`whole::main_out`).
pub open spec fn main_at(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64, c: Cfg) -> bool {
    m.insts@[i as int].body matches Some(b) && enter(m, e, main_mem(m, e, at), i, b, vs0(m, b, at, mode), None, None) matches Ok((mem, fr)) && c == (Cfg { mem, stk: seq![fr], io: seq![] })
}

/// **The hypothesis of the simulation**: in every environment, however `rt_start` is called, the run is tame.
pub open spec fn main_tame(m: MirCrate, i: nat) -> bool {
    forall|e: EEnv, at: nat, mode: u64, c: Cfg| !e.strict && #[trigger] main_at(m, i, e, at, mode, c) ==> tame(m, e, c)
}

/// **No run from `c0` comes to a configuration that `bad` names.**
pub open spec fn shuns(m: MirCrate, e: EEnv, c0: Cfg, bad: spec_fn(Cfg) -> bool) -> bool { forall|n: nat| (#[trigger] adv(m, e, c0, n) matches St::Go(c) ==> !bad(c)) }

/// The address `at` is one for the allocator's records.
pub open spec fn recs_fit(at: nat) -> bool { 0 < at && at % 8 == 0 && at + 4096 <= BASE }

/// A hypothesis of that form on the program: in every environment, however `rt_start` is called with its records at an address for them.
pub open spec fn main_shuns(m: MirCrate, i: nat, bad: spec_fn(Cfg) -> bool) -> bool {
    forall|e: EEnv, at: nat, mode: u64, c: Cfg| !e.strict && recs_fit(at) && #[trigger] main_at(m, i, e, at, mode, c) ==> shuns(m, e, c, bad)
}

/// Both hold of the runs that follow `p0`.
pub open spec fn good_from(w: Side, p0: Pt, bad: spec_fn(Cfg) -> bool) -> bool { tame_from(w, p0) && forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) ==> shuns(w.m, e, p0.c, bad) }

// ---- along the pieces ----

/// The same from a pair, in the environments that begin as it says.
pub open spec fn tame_from(w: Side, p0: Pt) -> bool { forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) ==> tame(w.m, e, p0.c) }

/// An environment that follows `ch` and `io`.
pub open spec fn some_env(fx: Fx, ch: Ch, io: Io) -> EEnv {
    EEnv {
        io: |h: Io, q: IoCall| if h.len() < io.len() { io[h.len() as int].1 } else { no_answer() },
        map: |ms: Seq<(nat, nat)>, n: nat| if ms.len() < ch.mp.len() { ch.mp[ms.len() as int] } else { 0 },
        ..spot(fx, ch, nums_of(ch))
    }
}

proof fn lemma_some_env(fx: Fx, ch: Ch, io: Io)
    ensures follows(fx, some_env(fx, ch, io), ch, io),
{
}

/// The copy that tears under `spot`, which answers no call, tears under an environment that does.
proof fn lemma_tears(w: Side, p: Pt, ch1: Ch, e: EEnv, h: Haul, mem: Mem, fr: EFr, xs: Seq<EV>)
    requires torn_all(w, h, p, ch1, mem, fr, xs), e == some_env(w.fx, ch1, p.c.io),
    ensures tears(w.m, e, p.c),
{
    let u = spot(w.fx, ch1, nums_of(ch1));
    lemma_ch_refl(ch1);
    assert(agrees(nums_of(ch1), ch1));
    assert(under(w, u, ch1));
    assert(torn_by(w.m, h, p.c, u, mem, fr, xs));
    assert(up(e, u, ch1.ob.len())) by { reveal(up); }
    let ss = h.k.statements@;
    assert(ctmir::sem_eff_blank::alt(e, u) == u);
    lemma_stmts(w.m, e, u, h.bd, p.c.mem, p.c.stk.last(), ss, (ss.len() - 1) as nat, ch1.ob.len());
    lemma_opers(w.m, e, u, h.bd, mem, fr, three(h.cp), 3);
    assert(torn_by(w.m, h, p.c, e, mem, fr, xs));
}

/// The run that follows `ch1`, which goes on from `p`, comes to `p`.
proof fn lemma_told_at(w: Side, p0: Pt, p: Pt, h: How, ch1: Ch)
    requires come(w, p0, p, h), tame_from(w, p0), ch_le(p.ch, ch1),
    ensures !sunk(p.c.stk), !tears(w.m, some_env(w.fx, ch1, p.c.io), p.c), !spills(w.m, some_env(w.fx, ch1, p.c.io), p.c),
{
    reveal(come);
    let (e, none) = (some_env(w.fx, ch1, p.c.io), seq![]);
    assert(p.c.io.take(0) =~= none);
    lemma_prefix_refl(p.c.io);
    lemma_some_env(w.fx, ch1, p.c.io);
    lemma_follows_less(w.fx, e, p.ch, p.c.io, ch1, p.c.io);
    lemma_follows_less(w.fx, e, p0.ch, none, p.ch, p.c.io);
    assert(adv(w.m, e, p0.c, h.a) == St::Go(p.c));
}

/// A pair that a tame run comes to.
proof fn lemma_told(w: Side, p0: Pt, p: Pt, h: How)
    requires come(w, p0, p, h), tame_from(w, p0),
    ensures !sunk(p.c.stk), !torn_at(w, p), !spills_at(w, p),
{
    lemma_ch_refl(p.ch);
    lemma_told_at(w, p0, p, h, p.ch);
    if torn_at(w, p) {
        reveal(torn_at);
        let (ch1, g, mem, fr, xs) = choose|ch1: Ch, h: Haul, mem: Mem, fr: EFr, xs: Seq<EV>| ch_le(p.ch, ch1) && #[trigger] torn_all(w, h, p, ch1, mem, fr, xs);
        lemma_told_at(w, p0, p, h, ch1);
        lemma_tears(w, p, ch1, some_env(w.fx, ch1, p.c.io), g, mem, fr, xs);
    }
    if spills_at(w, p) {
        reveal(spills_at);
        let (ch1, mem, fr, t) = choose|ch1: Ch, mem: Mem, fr: EFr, t: Tgt| ch_le(p.ch, ch1) && #[trigger] made_at(w, p, ch1, mem, fr, t) && spilt(w.m, mem, t);
        lemma_told_at(w, p0, p, h, ch1);
        lemma_some_env(w.fx, ch1, p.c.io);
        lemma_spills(w, p, ch1, mem, fr, t, some_env(w.fx, ch1, p.c.io));
    }
}

/// A pair of `inv` that the runs come to from `p0`.
pub open spec fn met(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt) -> spec_fn(Pt) -> bool { |p: Pt| inv(p) && exists|h: How| #[trigger] come(w, p0, p, h) }

/// `inv`, or a pair that nothing is said of.
pub open spec fn or_wild(w: Side, inv: spec_fn(Pt) -> bool) -> spec_fn(Pt) -> bool { |p: Pt| inv(p) || sunk(p.c.stk) || torn_at(w, p) || spills_at(w, p) }

/// Or one that `bad` names.
pub open spec fn or_bad(w: Side, inv: spec_fn(Pt) -> bool, bad: spec_fn(Cfg) -> bool) -> spec_fn(Pt) -> bool { |p: Pt| or_wild(w, inv)(p) || bad(p.c) }

/// None is one that `bad` names.
proof fn lemma_shunned(w: Side, p0: Pt, p: Pt, h: How, bad: spec_fn(Cfg) -> bool)
    requires come(w, p0, p, h), good_from(w, p0, bad),
    ensures !bad(p.c),
{
    reveal(come);
    lemma_ch_refl(p.ch);
    let (e, none) = (some_env(w.fx, p.ch, p.c.io), seq![]);
    assert(p.c.io.take(0) =~= none);
    lemma_prefix_refl(p.c.io);
    lemma_some_env(w.fx, p.ch, p.c.io);
    lemma_follows_less(w.fx, e, p0.ch, none, p.ch, p.c.io);
    assert(adv(w.m, e, p0.c, h.a) == St::Go(p.c));
}

/// **From pairs that go on or come to one nothing is said of, a simulation of a tame run.**
pub proof fn theorem_tame(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, bad: spec_fn(Cfg) -> bool)
    requires
        inv(p0), p0.c.io.len() == 0, good_from(w, p0, bad), forall|p: Pt| #[trigger] inv(p) ==> goal(w, or_bad(w, inv, bad), p, Went { mir: false, mach: false }),
    ensures met(w, inv, p0)(p0), closed(w, met(w, inv, p0)),
{
    let (all, me) = (or_bad(w, inv, bad), met(w, inv, p0));
    lemma_come_none(w, p0);
    reveal(closed);
    assert forall|p: Pt| #[trigger] me(p) implies has_piece(w, me, p) || has_end(w, p) by {
        let h = choose|h: How| #[trigger] come(w, p0, p, h);
        assert(inv(p));
        reveal(goal);
        if !has_end(w, p) {
            let (p1, g) = choose|p1: Pt, g: How| #[trigger] comes_to(w, all, p, Went { mir: false, mach: false }, p1, g);
            assert(piece(w, p, p1, g)) by { reveal(piece); reveal(part); }
            lemma_come_step(w, p0, p, p1, h, g);
            let h1 = How { a: h.a + g.a, b: h.b + g.b, tr: h.tr + g.tr, cs: h.cs + g.cs };
            lemma_told(w, p0, p1, h1);
            lemma_shunned(w, p0, p1, h1, bad);
            assert(all(p1));
            assert(me(p1));
        }
    }
}

// ---- from the start ----

/// The first pair of `ef_begin` begins as `rt_start` does.
pub proof fn lemma_tame_from(w: Side, m: MirCrate, i: nat, b: Body, at: spec_fn(nat) -> nat, recs: nat, mode: u64, p0: Pt, bad: spec_fn(Cfg) -> bool)
    requires
        main_tame(m, i), main_shuns(m, i, bad), w.m == m, m.insts@[i as int].body == Some(b), takes_two(m, i, b), at_ok(m, b, at), fx_at(m, w.fx, at), 0 < recs, recs % 8 == 0, recs + 4096 <= BASE,
        p0.ch == ch0(m, b, at), p0.c == cfg0(m, i, b, env_fx(w.fx), at, recs, mode),
    ensures good_from(w, p0, bad),
{
    hide(at_ok);
    hide(enter);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) implies tame(w.m, e, p0.c) && shuns(w.m, e, p0.c, bad) by {
        lemma_enter(m, i, b, w.fx, e, at, recs, mode);
        lemma_same_globals(m, e, env_fx(w.fx), recs);
        assert(mem0(m, b, e, at, recs, mode, b.locals@.len()) == mem0(m, b, env_fx(w.fx), at, recs, mode, b.locals@.len()));
        assert(main_at(m, i, e, recs, mode, p0.c));
    }
}

} // verus!
