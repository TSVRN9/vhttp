//! MC-9 (docs/areas, mastercheck): the random bytes in the history mean nothing.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;

verus! {

/// `s` with event `i` of its history, if it has come, replaced by `e`.
spec fn redrawn(s: SpecServer, i: int, e: Ev) -> SpecServer {
    SpecServer {
        hist: if i < s.hist.len() {
            s.hist.update(i, e)
        } else {
            s.hist
        },
        ..s
    }
}

/// `u` with the event it observed, when that is event `i`, replaced by `e`.
spec fn redrawn_unit(s: SpecServer, u: Unit, i: int, e: Ev) -> Unit {
    if u is Observe && s.hist.len() == i {
        Unit::Observe { e }
    } else {
        u
    }
}

/// One unit's step stands whatever the pool drawn was.
proof fn lemma_redrawn_step(s: SpecServer, u: Unit, t: SpecServer, i: int, p: Seq<u8>)
    requires
        unit_ok(s, u, t),
        t.hist.take(s.hist.len() as int) == s.hist,
        t.hist.len() >= s.hist.len(),
        i >= 0,
        i < t.hist.len() ==> t.hist[i] is Rand,
    ensures
        ({
            let e = Ev::Rand { bytes: p };
            let (s2, t2) = (redrawn(s, i, e), redrawn(t, i, e));
            &&& unit_ok(s2, redrawn_unit(s, u, i, e), t2)
            &&& t2.hist.take(s2.hist.len() as int) == s2.hist
        }),
{
    let e = Ev::Rand { bytes: p };
    let (s2, t2) = (redrawn(s, i, e), redrawn(t, i, e));
    let n = s.hist.len() as int;
    assert(t2.hist.take(n) =~= s2.hist) by {
        assert forall|j: int| 0 <= j < n implies t2.hist[j] == s2.hist[j] by {
            assert(t.hist.take(n)[j] == t.hist[j]);
        }
    }
    assert(admitted_ok(s2, t2)) by {
        assert(handshakes(s2) =~= handshakes(s));
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let r = s.hist.push(Ev::Recv { now, from, bytes: d });
            let r2 = s2.hist.push(Ev::Recv { now, from, bytes: d });
            assert(t.hist.take(n + 1)[n] == t.hist[n]);
            assert(t.hist[n] == r[n]);
            assert(i != n);
            if t.hist == r {
                assert(t2.hist =~= r2);
            }
            assert(handshakes(s2) =~= handshakes(s));
            assert(t2.hist.take(n + 1) =~= r2) by {
                assert forall|j: int| 0 <= j < n + 1 implies t2.hist[j] == r2[j] by {
                    assert(t.hist.take(n + 1)[j] == t.hist[j]);
                }
            }
            assert(dispatch_ok(s2, d, from, now, rnd, t2));
        },
        Unit::Dropped { d, from, now, pool } => {
            assert(t2.hist =~= s2.hist.push(Ev::Recv { now, from, bytes: d }));
        },
        Unit::Observe { e: e0 } => {
            assert(t2.hist =~= s2.hist.push(if n == i { e } else { e0 }));
        },
        Unit::Transmit { slot, now } => {
            let (chain, paths) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>|
                #[trigger] sends_chain(s, slot, now, t, chain, paths);
            assert forall|k: int| 0 <= k < t.hist.len() - n implies #[trigger] sent_at(t2.hist, n, s2.slots[slot], now, paths, chain, k) by {
                assert(sent_at(t.hist, n, s.slots[slot], now, paths, chain, k));
            }
            assert(sends_chain(s2, slot, now, t2, chain, paths));
        },
        _ => {},
    }
}

/// MC-9: replace any random pool of an accepted history by any other, and it is accepted still, with every byte the
/// server sent as it was. So nothing says the server's connection IDs, reset tokens, TLS random and ephemeral key come
/// from the randomness it drew, or differ from one connection to the next (RFC 9000 §5.1, §10.3; RFC 8446 §C.1).
pub proof fn lemma_random_is_unused(h: Seq<Ev>, cfg: SpecConfig, i: int, p: Seq<u8>)
    requires
        server_ok(h, cfg),
        1 <= i < h.len(),
        h[i] is Rand,
    ensures
        server_ok(h.update(i, Ev::Rand { bytes: p }), cfg),
{
    reveal_server_ok(h, cfg);
    let e = Ev::Rand { bytes: p };
    let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units);
    let run2 = Seq::new(run.len(), |k: int| redrawn(run[k], i, e));
    let units2 = Seq::new(units.len(), |k: int| redrawn_unit(run[k], units[k], i, e));
    let h2 = h.update(i, e);
    assert forall|k: int| 0 <= k < units2.len() implies unit_ok(run2[k], #[trigger] units2[k], run2[k + 1])
        && run2[k + 1].hist.take(run2[k].hist.len() as int) == run2[k].hist by {
        super::runs::lemma_run_prefix(h, cfg, run, units, k);
        super::runs::lemma_run_prefix(h, cfg, run, units, k + 1);
        assert(unit_ok(run[k], units[k], run[k + 1]));
        super::runs::lemma_grows(run[k], units[k], run[k + 1]);
        lemma_redrawn_step(run[k], units[k], run[k + 1], i, p);
    }
    assert(run_ok(h2, cfg, run2, units2)) by {
        assert(run2.last() == redrawn(run.last(), i, e));
        assert(run2[0] == run[0]);
        assert forall|k: int| 0 <= k < units2.len() implies (#[trigger] run2[k + 1]).hist.take(run2[k].hist.len() as int)
            == run2[k].hist by {
            assert(unit_ok(run2[k], units2[k], run2[k + 1]));
        }
    }
    lemma_server_ok_t1_t6(h2, cfg, run2, units2);
    assert forall|c: ConnId| #[trigger] conn_ok(run2, c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert forall|k: int| 0 <= k < run2.len() - 1 && #[trigger] run2[k].slots.contains_key(c)
            && run2[k + 1].slots.contains_key(c) implies conn_moved(run2[k].slots[c].q, run2[k + 1].slots[c].q) by {
            assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
        }
    }
    assert(requests_ok(run2)) by {
        reveal(requests_ok);
        assert forall|k: int| 0 <= k < run2.len() implies #[trigger] slots_held(run2[k]) by {
            assert(slots_held(run[k]));
        }
    }
    assert(handshakes_ok(run2, units2)) by {
        reveal(handshakes_ok);
        assert forall|k: int| 0 <= k < run2.len() implies #[trigger] hs_slots(run2[k]) by {
            assert(hs_slots(run[k]));
        }
        assert forall|k: int| #![trigger units2[k]] 0 <= k < units2.len() implies (units2[k] matches Unit::Timer {
            now,
            rnd,
        } ==> hs_ended(run2[k], now, rnd, run2[k + 1])) by {
            assert(units[k] == units[k]);
        }
    }
    assert(server_ok_run(h2, cfg, run2, units2));
    reveal_server_ok(h2, cfg);
}

} // verus!
