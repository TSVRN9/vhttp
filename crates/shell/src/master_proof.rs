//! The proofs of the master statement's clauses (`master.rs`), as far as they go: F, memory (`mem_bounded`), and G, time
//! (`cost_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};

verus! {

// =====================================================================================================================
// F. Memory
// =====================================================================================================================

/// The bytes each slot holds, in the order `slots_mem` sums them.
pub open spec fn slot_bytes(m: Map<ConnId, SpecSlot>) -> Seq<nat>
    decreases m.dom().len(),
    via slot_bytes_decreases
{
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        slot_bytes(m.remove(c)).push(m[c].mem)
    } else {
        Seq::empty()
    }
}

#[via_fn]
proof fn slot_bytes_decreases(m: Map<ConnId, SpecSlot>) {
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
    }
}

/// One number a slot.
pub proof fn lemma_slot_count(m: Map<ConnId, SpecSlot>)
    requires
        m.dom().finite(),
    ensures
        slot_bytes(m).len() == m.dom().len(),
    decreases m.dom().len(),
{
    if m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
        lemma_slot_count(m.remove(c));
    }
}

proof fn lemma_slot_bytes(m: Map<ConnId, SpecSlot>, cap: nat)
    requires
        m.dom().finite(),
        forall|c: ConnId| #[trigger] m.contains_key(c) ==> m[c].mem <= cap,
    ensures
        slot_bytes(m).len() == m.dom().len(),
        forall|i: int| 0 <= i < slot_bytes(m).len() ==> #[trigger] slot_bytes(m)[i] <= cap,
        slot_bytes(m).fold_left(0nat, |s: nat, x: nat| s + x) == slots_mem(m),
    decreases m.dom().len(),
{
    let f = |s: nat, x: nat| s + x;
    if m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.contains_key(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
        lemma_slot_bytes(m.remove(c), cap);
        let r = slot_bytes(m.remove(c));
        assert(slot_bytes(m) == r.push(m[c].mem));
        assert(slot_bytes(m).drop_last() =~= r);
        assert(slot_bytes(m).fold_left(0nat, f) == f(r.fold_left(0nat, f), m[c].mem));
    } else {
        assert(slot_bytes(m).fold_left(0nat, f) == 0);
    }
}

/// F, from the unit layer's sum (`Units::lemma_wf`).
pub proof fn lemma_mem_bounded(s: SpecServer, mem: nat, tables: nat, steps: Seq<nat>, asked: Seq<nat>)
    requires
        crate::theorem::mem_ok(s),
        s.slots.dom().finite(),
        mem == slots_mem(s.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
    ensures
        mem_bounded(Res { conns: slot_bytes(s.slots), mem, steps, asked, boot: 0 }),
{
    lemma_slot_bytes(s.slots, mem_conn());
}

// =====================================================================================================================
// G. Time
// =====================================================================================================================

/// No clock is read in `h` from `n` on: the clock reads are `h.take(n)`'s.
proof fn lemma_clocks_rest(h: Seq<Ev>, n: int)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> !(#[trigger] h[i] is Clock),
    ensures
        clocks(h) == clocks(h.take(n)),
    decreases h.len(),
{
    if n == h.len() {
        assert(h.take(n) =~= h);
    } else {
        let p = h.drop_last();
        assert(!(h[h.len() - 1] is Clock));
        assert forall|i: int| n <= i < p.len() implies !(#[trigger] p[i] is Clock) by {
            assert(p[i] == h[i]);
        }
        lemma_clocks_rest(p, n);
        assert(p.take(n) =~= h.take(n));
    }
}

/// The clock reads are positions of `h`, in order.
pub proof fn lemma_clocks_in(h: Seq<Ev>)
    ensures
        forall|i: int| 0 <= i < clocks(h).len() ==> 0 <= #[trigger] clocks(h)[i] < h.len() && h[clocks(h)[i]] is Clock,
        forall|i: int, j: int| 0 <= i < j < clocks(h).len() ==> #[trigger] clocks(h)[i] < #[trigger] clocks(h)[j],
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_clocks_in(p);
        assert forall|i: int| 0 <= i < clocks(h).len() implies 0 <= #[trigger] clocks(h)[i] < h.len() && h[clocks(h)[i]] is Clock by {
            if i < clocks(p).len() {
                assert(clocks(h)[i] == clocks(p)[i]);
                assert(p[clocks(p)[i]] == h[clocks(p)[i]]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < clocks(h).len() implies #[trigger] clocks(h)[i] < #[trigger] clocks(h)[j] by {
            assert(clocks(h)[i] == clocks(p)[i]);
            if j < clocks(p).len() {
                assert(clocks(h)[j] == clocks(p)[j]);
            }
        }
    }
}

/// A turn reads the clock once, first.
pub proof fn lemma_turn_clocks(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64)
    requires
        turn_events_ok(h0, h1, last_now),
    ensures
        clocks(h1) == clocks(h0).push(h0.len() as int),
{
    let n = h0.len() as int;
    assert forall|i: int| n + 1 <= i < h1.len() implies !(#[trigger] h1[i] is Clock) by {}
    lemma_clocks_rest(h1, n + 1);
    let q = h1.take(n + 1);
    assert(q.last() == h1[n]);
    assert(q.drop_last() =~= h1.take(n));
}

/// G for a history a turn extended.
pub proof fn lemma_cost_turn(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, r0: Res, r1: Res, used: nat)
    requires
        cost_ok(h0, r0),
        turn_events_ok(h0, h1, last_now),
        used <= x_turn(turn_in(h0, h1), turn_out(h0, h1), n_max()),
        r1.steps == r0.steps.push(used),
    ensures
        cost_ok(h1, r1),
{
    let n = h0.len() as int;
    let c0 = clocks(h0);
    let c1 = clocks(h1);
    lemma_turn_clocks(h0, h1, last_now);
    lemma_clocks_in(h0);
    assert forall|i: int| 0 <= i < r1.steps.len() implies #[trigger] r1.steps[i] <= x_turn(
        recv_bytes(turn_of(h1, i)),
        sent_bytes(turn_of(h1, i)),
        n_max(),
    ) by {
        if i < c0.len() {
            assert(r1.steps[i] == r0.steps[i]);
            assert(0 <= c0[i] < n);
            assert(c1[i] == c0[i]);
            if i + 1 < c0.len() {
                assert(0 <= c0[i + 1] < n);
                assert(c1[i + 1] == c0[i + 1]);
                assert(c0[i] < c0[i + 1]);
                assert(h1.take(n).subrange(c0[i], c0[i + 1]) =~= h1.subrange(c0[i], c0[i + 1]));
            } else {
                assert(h1.take(n).subrange(c0[i], n) =~= h1.subrange(c0[i], n));
            }
            assert(turn_of(h1, i) == turn_of(h0, i));
        } else {
            assert(turn_of(h1, i) == h1.subrange(n, h1.len() as int));
        }
    }
}

/// An event that is no clock read begins no turn and adds no bytes.
pub proof fn lemma_cost_quiet(h: Seq<Ev>, e: Ev, r: Res)
    requires
        cost_ok(h, r),
        e is Stop,
    ensures
        cost_ok(h.push(e), r),
{
    let h1 = h.push(e);
    let n = h.len() as int;
    assert(h1.drop_last() =~= h);
    lemma_clocks_in(h);
    assert forall|i: int| 0 <= i < r.steps.len() implies #[trigger] r.steps[i] <= x_turn(
        recv_bytes(turn_of(h1, i)),
        sent_bytes(turn_of(h1, i)),
        n_max(),
    ) by {
        let c = clocks(h);
        assert(0 <= c[i] < n);
        if i + 1 < c.len() {
            assert(0 <= c[i + 1] < n && c[i] < c[i + 1]);
            assert(turn_of(h1, i) =~= turn_of(h, i));
        } else {
            assert(turn_of(h1, i).drop_last() =~= turn_of(h, i));
        }
    }
}

/// A history with no clock read has had no turn.
pub proof fn lemma_cost_boot(h: Seq<Ev>, r: Res)
    requires
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Clock),
        r.steps.len() == 0,
    ensures
        cost_ok(h, r),
{
    lemma_clocks_rest(h, 0);
    assert(h.take(0) =~= Seq::<Ev>::empty());
}

// =====================================================================================================================
// T. One clock
// =====================================================================================================================

/// Every event of `h` has its turn's time, and `last` is the last clock read (0 before any).
#[verifier::opaque]
pub open spec fn clocked(h: Seq<Ev>, last: u64) -> bool {
    &&& h.len() > 0
    &&& h[0] is Start
    &&& forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at)
    &&& last == ev_now(h[tick_of(h, h.len() - 1)])
}

/// The last clock read before `h[at]` is no matter of what comes after.
pub proof fn lemma_tick_prefix(h0: Seq<Ev>, h1: Seq<Ev>, at: int)
    requires
        h0.len() <= h1.len(),
        h1.take(h0.len() as int) == h0,
        at < h0.len(),
        h0.len() > 0,
    ensures
        tick_of(h1, at) == tick_of(h0, at),
        0 <= tick_of(h0, at) < h0.len(),
        h1[tick_of(h0, at)] == h0[tick_of(h0, at)],
    decreases at,
{
    assert forall|i: int| 0 <= i < h0.len() implies #[trigger] h1[i] == h0[i] by {
        assert(h1.take(h0.len() as int)[i] == h1[i]);
    }
    if at > 0 && !(h0[at] is Clock) {
        lemma_tick_prefix(h0, h1, at - 1);
    }
}

/// A clock read somewhere before `at` is what `tick_of` finds.
proof fn lemma_tick_is_clock(h: Seq<Ev>, at: int, i: int)
    requires
        h.len() > 0,
        h[0] is Start,
        0 <= i <= at < h.len(),
        h[i] is Clock,
    ensures
        h[tick_of(h, at)] is Clock,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_is_clock(h, at - 1, i);
    }
}

/// One more event `e`: a clock read made monotone, a datagram at the last read's time, or neither.
proof fn lemma_clocked_push(h: Seq<Ev>, last: u64, e: Ev, last2: u64)
    requires
        clocked(h, last),
        match e {
            Ev::Clock { read, now, .. } => read < u64::MAX && now == (if read > last { read } else { last }) && last2 == now,
            Ev::Recv { now, .. } | Ev::Sent { now, .. } => now == last && last2 == last && clock_read(h),
            Ev::Start { .. } => false,
            _ => last2 == last,
        },
    ensures
        clocked(h.push(e), last2),
{
    reveal(clocked);
    let h1 = h.push(e);
    let n = h.len() as int;
    assert(h1.take(n) =~= h);
    lemma_tick_prefix(h, h1, n - 1);
    assert(tick_of(h1, n) == if e is Clock { n } else { tick_of(h, n - 1) });
    assert forall|at: int| 0 <= at < h1.len() implies #[trigger] clock_ok(h1, at) by {
        if at < n {
            assert(clock_ok(h, at));
            assert(h1[at] == h[at]);
            lemma_tick_prefix(h, h1, at);
            lemma_tick_prefix(h, h1, at - 1);
        } else if e is Recv || e is Sent {
            let i = choose|i: int| 0 <= i < h.len() && #[trigger] h[i] is Clock;
            lemma_tick_is_clock(h, n - 1, i);
        }
    }
}

/// Events `h0.len()..` of `h1`, each a datagram sent at `last`.
proof fn lemma_clocked_sends(h0: Seq<Ev>, h1: Seq<Ev>, last: u64)
    requires
        clocked(h0, last),
        clock_read(h0),
        h0.len() <= h1.len(),
        h1.take(h0.len() as int) == h0,
        forall|i: int| h0.len() <= i < h1.len() ==> (#[trigger] h1[i] matches Ev::Sent { now, .. } && now == last),
    ensures
        clocked(h1, last),
    decreases h1.len(),
{
    if h1.len() == h0.len() {
        assert(h1.take(h0.len() as int) =~= h1);
    } else {
        let p = h1.drop_last();
        assert(p.take(h0.len() as int) =~= h1.take(h0.len() as int));
        lemma_clocked_sends(h0, p, last);
        let i = choose|i: int| 0 <= i < h0.len() && #[trigger] h0[i] is Clock;
        assert(h1.take(h0.len() as int)[i] == h1[i]);
        assert(p[i] is Clock);
        assert(h1 =~= p.push(h1.last()));
        assert(h1[h1.len() - 1] is Sent);
        lemma_clocked_push(p, last, h1.last(), last);
    }
}

/// The history a datagram taken up leaves: the datagram, and at most one answer sent at once.
pub open spec fn one_answer(h: Seq<Ev>, new: Seq<Ev>, now: u64) -> bool {
    new == h || new.len() == h.len() + 1 && new.take(h.len() as int) == h && (new.last() matches Ev::Sent { now: t, .. } && t == now)
}

pub proof fn lemma_initial_hist(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        initial_ok(old, d, from, now, rnd, new),
    ensures
        one_answer(old.hist.push(Ev::Recv { now, from, bytes: d }), new.hist, now),
{
    hide(admitted_ok);
    hide(drew_at);
    reveal(refused_close);
}

proof fn lemma_datagram_hist(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        one_answer(old.hist.push(Ev::Recv { now, from, bytes: d }), new.hist, now),
{
    hide(initial_ok);
    hide(delivered);
    if quic::api_spec::conn_api::route_spec(old.route, d) is NewInitial {
        lemma_initial_hist(old, d, from, now, rnd, new);
    }
}

/// A received datagram, and what the unit sent at once, keep the history clocked.
proof fn lemma_clocked_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        clocked(old.hist, old.last_now),
        clock_read(old.hist),
        now == old.last_now,
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        clocked(new.hist, old.last_now),
{
    hide(dispatch_ok);
    lemma_datagram_hist(old, d, from, now, rnd, new);
    let r = Ev::Recv { now, from, bytes: d };
    let h = old.hist.push(r);
    lemma_clocked_push(old.hist, old.last_now, r, old.last_now);
    if new.hist != h {
        let i = choose|i: int| 0 <= i < old.hist.len() && #[trigger] old.hist[i] is Clock;
        assert(h[i] is Clock);
        assert forall|k: int| h.len() <= k < new.hist.len() implies (#[trigger] new.hist[k] matches Ev::Sent { now: t, .. } && t
            == old.last_now) by {
            assert(k == new.hist.len() - 1);
        }
        lemma_clocked_sends(h, new.hist, old.last_now);
    }
}

/// A slot's datagrams, sent at the turn's time, keep the history clocked.
proof fn lemma_clocked_transmit(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        clocked(old.hist, old.last_now),
        clock_read(old.hist),
        now == old.last_now,
        unit_step(old, Unit::Transmit { slot, now }, new),
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
    ensures
        clocked(new.hist, old.last_now),
{
    let n = old.hist.len() as int;
    let (chain, paths) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>|
        #[trigger] sends_chain(old, slot, now, new, chain, paths);
    assert forall|i: int| n <= i < new.hist.len() implies (#[trigger] new.hist[i] matches Ev::Sent { now: t, .. } && t
        == old.last_now) by {
        assert(sent_at(new.hist, n, old.slots[slot], now, paths, chain, i - n));
    }
    lemma_clocked_sends(old.hist, new.hist, old.last_now);
}

/// One unit keeps the history clocked: a datagram's or a send's.
#[verifier::spinoff_prover]
proof fn lemma_clocked_io(old: SpecServer, u: Unit, new: SpecServer)
    requires
        clocked(old.hist, old.last_now),
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
        u is Datagram || u is Transmit,
    ensures
        clocked(new.hist, new.last_now),
{
    let _ = crate::compose::lemma_units_frame(old, u, new);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_clocked_datagram(old, d, from, now, rnd, new);
        },
        Unit::Transmit { slot, now } => {
            lemma_clocked_transmit(old, slot, now, new);
        },
        _ => {},
    }
}

/// ... and any.
#[verifier::spinoff_prover]
proof fn lemma_clocked_unit(old: SpecServer, u: Unit, new: SpecServer)
    requires
        clocked(old.hist, old.last_now),
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
    ensures
        clocked(new.hist, new.last_now),
{
    if u is Datagram || u is Transmit {
        lemma_clocked_io(old, u, new);
        return ;
    }
    if !(u is Observe) {
        let _ = crate::compose::lemma_units_frame(old, u, new);
    }
    match u {
        Unit::Observe { e } => {
            lemma_clocked_push(old.hist, old.last_now, e, new.last_now);
        },
        Unit::Dropped { d, from, now, pool } => {
            lemma_clocked_push(old.hist, old.last_now, Ev::Recv { now, from, bytes: d }, old.last_now);
        },
        _ => {},
    }
}

/// The run's history is clocked at every step.
proof fn lemma_clocked_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        clocked(run[k].hist, run[k].last_now),
    decreases k,
{
    if k == 0 {
        reveal(clocked);
        let h0 = run[0].hist;
        assert(h0.len() == 1 && h0[0] is Start);
        assert(clock_ok(h0, 0));
    } else {
        lemma_clocked_run(h, cfg, run, units, k - 1);
        let i = k - 1;
        assert(unit_ok(run[i], units[i], run[i + 1]));
        assert(unit_turn(run[i], units[i]));
        assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
        assert(run[i].hist.len() <= run[i + 1].hist.len());
        lemma_clocked_unit(run[i], units[i], run[i + 1]);
    }
}

/// The clock of a view is below the last value, for no read is it (`clock_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_clock_low(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        run[k].last_now < u64::MAX,
{
    let g = run[k].hist;
    lemma_clocked_run(h, cfg, run, units, k);
    reveal(clocked);
    crate::moves::lemma_clock_ends(g, g.len() - 1);
}

/// T: one clock through the whole history, monotone; every datagram in and out has its turn's time.
pub proof fn lemma_one_clock(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        crate::compose::explained(v, run, units),
    ensures
        one_clock(v.hist),
{
    reveal(crate::compose::explained);
    lemma_clocked_run(v.hist, v.cfg, run, units, run.len() - 1);
    reveal(clocked);
}

} // verus!
