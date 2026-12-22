//! What the statement promises of time and randomness in every history it accepts (docs/areas, mastercheck). Fixed by
//! e8812ebe; before it, MC-2 (an invented first table), MC-3 (a datagram at any time), MC-6 (a clock that runs back) and
//! MC-9 (pools that mean nothing) were each a lemma here or in `silent.rs`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::runs::{lemma_grows, lemma_run_prefix};
#[cfg(verus_keep_ghost)]
use super::silent::clock_after;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// Event `i` of `h` is at the server's one clock, and a datagram comes just after a random pool.
pub open spec fn on_time(h: Seq<Ev>, i: int) -> bool {
    match h[i] {
        Ev::Recv { now, .. } => now == clock_after(h.take(i)) && h[i - 1] is Rand,
        Ev::Sent { now, .. } => now == clock_after(h.take(i)),
        Ev::Clock { read, now, .. } => now == if read > clock_after(h.take(i)) { read } else { clock_after(h.take(i)) },
        _ => true,
    }
}

/// A view whose history is on time, and whose clock is its history's.
pub open spec fn clocked(s: SpecServer) -> bool {
    &&& s.hist.len() >= 1
    &&& s.last_now == clock_after(s.hist)
    &&& forall|i: int| 1 <= i < s.hist.len() ==> #[trigger] on_time(s.hist, i)
}

/// Appending events of one time to a clocked view's history.
proof fn lemma_append(h: Seq<Ev>, g: Seq<Ev>, now: u64)
    requires
        h.len() >= 1,
        g.len() >= h.len(),
        g.take(h.len() as int) == h,
        now == clock_after(h),
        forall|i: int| 1 <= i < h.len() ==> #[trigger] on_time(h, i),
        forall|i: int| h.len() <= i < g.len() ==> (#[trigger] g[i] matches Ev::Recv { now: t, .. } && t == now && g[i - 1] is Rand)
            || (g[i] matches Ev::Sent { now: t, .. } && t == now),
    ensures
        clock_after(g) == now,
        forall|i: int| 1 <= i < g.len() ==> #[trigger] on_time(g, i),
    decreases g.len(),
{
    if g.len() == h.len() {
        assert(g =~= h);
    } else {
        let f = g.drop_last();
        let n = f.len() as int;
        assert(f.take(h.len() as int) =~= h) by {
            assert forall|i: int| 0 <= i < h.len() implies f[i] == h[i] by {
                assert(g.take(h.len() as int)[i] == g[i]);
            }
        }
        assert forall|i: int| h.len() <= i < f.len() implies (#[trigger] f[i] matches Ev::Recv { now: t, .. } && t == now && f[i - 1]
            is Rand) || (f[i] matches Ev::Sent { now: t, .. } && t == now) by {
            assert(f[i] == g[i] && f[i - 1] == g[i - 1]);
        }
        lemma_append(h, f, now);
        assert(g[n] is Recv || g[n] is Sent);
        assert forall|i: int| 1 <= i < g.len() implies #[trigger] on_time(g, i) by {
            if i < n {
                assert(on_time(f, i));
                assert(f.take(i) =~= g.take(i));
            } else {
                assert(g.take(i) =~= f);
            }
        }
    }
}

proof fn lemma_clocked_step(s: SpecServer, u: Unit, t: SpecServer)
    requires
        clocked(s),
        unit_ok(s, u, t),
        unit_turn(s, u),
        t.hist.take(s.hist.len() as int) == s.hist,
        t.hist.len() >= s.hist.len(),
    ensures
        clocked(t),
{
    let n = s.hist.len() as int;
    assert forall|i: int| 0 <= i < n implies t.hist[i] == #[trigger] s.hist[i] by {
        assert(t.hist.take(n)[i] == t.hist[i]);
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(s.hist.last() is Rand);
            assert(t.hist.take(n + 1)[n] == t.hist[n]);
            assert(t.hist[n] == Ev::Recv { now, from, bytes: d });
            lemma_append(s.hist, t.hist, now);
        },
        Unit::Dropped { d, from, now, pool } => {
            lemma_append(s.hist, t.hist, now);
        },
        Unit::Transmit { slot, now } => {
            let (chain, paths) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>|
                #[trigger] sends_chain(s, slot, now, t, chain, paths);
            assert forall|i: int| n <= i < t.hist.len() implies (#[trigger] t.hist[i] matches Ev::Sent { now: x, .. } && x == now) by {
                assert(sent_at(t.hist, n, s.slots[slot], now, paths, chain, i - n));
            }
            lemma_append(s.hist, t.hist, now);
        },
        Unit::Observe { e } => {
            assert(t.hist.drop_last() =~= s.hist);
            assert forall|i: int| 1 <= i < t.hist.len() implies #[trigger] on_time(t.hist, i) by {
                if i < n {
                    assert(on_time(s.hist, i));
                    assert(s.hist.take(i) =~= t.hist.take(i));
                } else {
                    assert(t.hist.take(i) =~= s.hist);
                }
            }
        },
        _ => {
            assert(t.hist == s.hist);
        },
    }
}

proof fn lemma_clocked_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        clocked(run[k]),
    decreases k,
{
    if k == 0 {
        assert(run[0].hist.drop_last() =~= Seq::<Ev>::empty());
        assert(clock_after(run[0].hist) == 0) by {
            reveal_with_fuel(clock_after, 2);
        }
    } else {
        lemma_clocked_run(h, cfg, run, units, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k]));
        lemma_grows(run[k - 1], units[k - 1], run[k]);
        lemma_clocked_step(run[k - 1], units[k - 1], run[k]);
    }
}

/// Every history the statement accepts is on one clock that never runs back, and no datagram is taken without a pool
/// drawn for it (MC-3, MC-6, MC-9): one that is not `on_time` anywhere is rejected.
pub proof fn lemma_off_time_rejects(h: Seq<Ev>, cfg: SpecConfig, i: int)
    requires
        1 <= i < h.len(),
        !on_time(h, i),
    ensures
        !server_ok(h, cfg),
{
    if server_ok(h, cfg) {
        reveal_server_ok(h, cfg);
        let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units);
        lemma_clocked_run(h, cfg, run, units, run.len() - 1);
        lemma_run_prefix(h, cfg, run, units, run.len() - 1);
        assert(run.last().hist == h);
    }
}

/// MC-3's and MC-6's history: the clock reads 1000, then a datagram comes at 5.
pub proof fn lemma_free_time_rejects(cfg: SpecConfig, pool: Seq<u8>, from: Addr)
    ensures
        !server_ok(
            seq![
                Ev::Start { cfg },
                Ev::Clock { read: 1000, now: 1000, slept: None },
                Ev::Rand { bytes: pool },
                Ev::Recv { now: 5, from, bytes: Seq::empty() },
            ],
            cfg,
        ),
{
    let h = seq![
        Ev::Start { cfg },
        Ev::Clock { read: 1000, now: 1000, slept: None },
        Ev::Rand { bytes: pool },
        Ev::Recv { now: 5, from, bytes: Seq::empty() },
    ];
    assert(h.take(3).drop_last() =~= h.take(2));
    assert(h.take(2).last() == h[1] && h.take(3).last() == h[2]);
    assert(clock_after(h.take(3)) == 1000) by {
        reveal_with_fuel(clock_after, 3);
    }
    assert(!on_time(h, 3));
    lemma_off_time_rejects(h, cfg, 3);
}

} // verus!
