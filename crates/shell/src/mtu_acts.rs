//! RFC 9000 §14.2 over the lives (row mm-path-act, item 3): a path that quic marks as carrying no 1200 bytes, and what that says of its
//! life's acts, in the terms of `master::progress::too_small`. quic says of such a path that a challenge in 1200 bytes stayed unanswered for
//! three PTOs (`path_run::theorem_mtu_failed_rfc9000_14_2`). Here: that datagram is an act, and the address is validated by the acts. What is
//! not proved of runs (open carryover mm-path-act) is asked for by `lemma_too_small` (docs/areas/cl-pathact.md, item (3)).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, ev_at, full_to};
use crate::asked_from::lemma_frame_there;
use crate::chal_wait::chal_told;
use crate::exact::led_of;
use crate::gone_paths::open_one;
use crate::woven::whole_of;
use crate::gens::lemma_tick_low;
use crate::lives::ticks_ok;
use crate::master::*;
use crate::theorem::*;
use crate::ConnId;
#[cfg(verus_keep_ghost)]
use quic::amp::{validated_in, AmpEv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{mtu_gave_up, theorem_mtu_failed_rfc9000_14_2, theorem_validated_rfc9000_8_2_3};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::spec_sat3;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Item (1): a challenge that the path's history has as sent in 1200 bytes went to the path's address in an act of at least that size.
pub proof fn lemma_full_sent(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, s: int)
        -> (i: int)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.ever(p),
        0 <= s < tr(q.h3s.conn.paths.paths, p).len(),
        tr(q.h3s.conn.paths.paths, p)[s] is Asked,
        tr(q.h3s.conn.paths.paths, p)[s]->Asked_padded,
    ensures
        m.contains_key(p),
        asks_at(h, a, i, tr(q.h3s.conn.paths.paths, p)[s]->Asked_data@, m[p]),
        ev_data(h[a[i]->Sent_at]).len() >= 1200,
{
    let c = q.h3s.conn;
    let t = tr(c.paths.paths, p);
    assert(m.contains_key(p) && ev_at(h, a, c.rx_log, p, t[s], m)) by {
        reveal(amp_told);
    }
    let d = t[s]->Asked_data@;
    assert(full_to(h, a, d, m[p]));
    reveal(full_to);
    choose|i: int| #[trigger] asks_at(h, a, i, d, m[p]) && ev_data(h[a[i]->Sent_at]).len() >= 1200
}

/// The acts' address of a path marked `mtu_failed` is validated (the first half of item (5)).
pub proof fn lemma_failed_valid(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId)
        -> (w: (int, int))
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        q.h3s.conn.paths.paths.path(p).mtu_failed,
    ensures
        m.contains_key(p),
        q.h3s.conn.paths.paths.ever(p),
        tr(q.h3s.conn.paths.paths, p) == q.h3s.conn.paths.paths.path(p).amp_trace,
        mtu_gave_up(tr(q.h3s.conn.paths.paths, p), w.0, w.1),
        validated(h, a, m[p]),
{
    let ps = q.h3s.conn.paths.paths;
    ps.lemma_wf();
    assert(ps.has(p) && ps.ever(p));
    let y = ps.path(p);
    assert(quic::path::path_ok(y));
    assert(tr(ps, p) == ps.amp_trace(p));
    assert(tr(ps, p) == y.amp_trace);
    assert(quic::api_spec::path_run::path_ran(y));
    let w = theorem_mtu_failed_rfc9000_14_2(y);
    let v = theorem_validated_rfc9000_8_2_3(y);
    assert(validated_in(y.amp_trace)) by {
        assert(y.amp_trace[v] is Validated || y.amp_trace[v] is Answered);
    }
    assert(quic::api_spec::path_run::run_may(y.amp_trace)) by {
        reveal(quic::api_spec::path_run::path_ran);
    }
    assert(m.contains_key(p)) by {
        reveal(amp_told);
    }
    crate::amps::lemma_path_valid(h, o, j, n, a, q, m, p);
    w
}

/// In a run's history, which starts before any clock is read, each time read, received at or sent at is before the clock's end.
proof fn lemma_read_low(h: Seq<Ev>, at: int)
    requires
        one_clock(h),
        0 <= at < h.len(),
        h[0] is Start,
    ensures
        ev_now(h[at]) < crate::io::CLOCK_END,
    decreases at,
{
    assert(clock_ok(h, at));
    if h[at] is Clock {
        lemma_tick_low(h, at - 1);
        lemma_read_low(h, tick_of(h, at - 1));
    } else if h[at] is Recv || h[at] is Sent {
        lemma_tick_low(h, at);
        lemma_read_low(h, tick_of(h, at));
    }
}

/// So the time of a life's acts is (the premise of `master::progress` that the clock is not at its end).
proof fn lemma_time_low(h: Seq<Ev>, l: Life, a: Seq<Act>)
    requires
        one_clock(h),
        h[0] is Start,
        ticks_ok(h, l),
        a.is_prefix_of(l.acts),
    ensures
        time_of(h, a) < crate::io::CLOCK_END,
    decreases a.len(),
{
    if a.len() > 0 {
        let i = a.len() - 1;
        assert(a.last() == l.acts[i]) by {
            assert(l.acts.take(a.len() as int)[i] == l.acts[i]);
        }
        match a.last() {
            Act::Tick { at } => lemma_read_low(h, at),
            Act::Opened { at, .. } if a.len() == 1 => lemma_read_low(h, at),
            Act::Refused { at, .. } if a.len() == 1 => lemma_read_low(h, at),
            _ => {
                assert(a.drop_last().is_prefix_of(l.acts)) by {
                    assert(a.drop_last() =~= l.acts.take(i));
                }
                lemma_time_low(h, l, a.drop_last());
            },
        }
    }
}

/// At a view of a run, an open connection's clock is not after its acts'.
pub proof fn lemma_now_by(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
    ensures
        run[k].slots[c].q.h3s.conn.now <= time_of(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    crate::road_upto::lemma_seen_time(h, cfg, run, units, k, c);
    let w = led_of(run, units, k).0;
    reveal(crate::recs::conn_rec);
    assert(w.who.contains_key(c));
}

/// `too_small` of the address of a path marked `mtu_failed`, at a view of a run where the connection is open: given that the statement waits
/// for each challenge as long as the server does (`chal_wait::chal_told`, proved of runs only under `chal_run::sends_settled`), and what no
/// lemma says of a run yet, of the challenge given up (asked at `s`, given up at `e`): (4) no packet opened answers it; (5) no answer to a
/// challenge of 1200 bytes, and no Handshake packet, came from there.
pub proof fn lemma_too_small(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer,
    m: Map<PathId, Addr>, p: PathId, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        q.h3s.conn.paths.paths.path(p).mtu_failed,
        one_clock(h),
        h.len() > 0 && h[0] is Start,
        ticks_ok(h, l),
        a.is_prefix_of(l.acts),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
        q == run[k].slots[c].q,
        a == whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
        // (2)
        chal_told(h, cfg, l, a, q.h3s.conn.paths.paths, m),
        // (4)
        forall|s: int, e: int| #[trigger] mtu_gave_up(tr(q.h3s.conn.paths.paths, p), s, e) ==> times_in(
            frames_in(h, a),
            SpecFrame::PathResponse(tr(q.h3s.conn.paths.paths, p)[s]->Asked_data@),
        ) == 0,
        // (5)
        !carried_full(h, a, m[p]),
    ensures
        too_small(h, cfg, l, a, m[p]),
{
    lemma_time_low(h, l, a);
    lemma_now_by(h, cfg, run, units, k, c);
    let w = lemma_failed_valid(h, o, j, n, a, q, m, p);
    let t = tr(q.h3s.conn.paths.paths, p);
    let (s, e) = w;
    assert(t[s] is Asked && t[s]->Asked_padded && t[e] is Expired);
    let d = t[s]->Asked_data@;
    let x = m[p];
    assert(q.h3s.conn.paths.paths.ever(p));
    assert(m.contains_key(p)) by {
        reveal(amp_told);
    }
    let i = choose|i: int| #[trigger] asks_at(h, a, i, d, x) && waits_until(h, cfg, l, a.take(i), ev_now(h[a[i]->Sent_at]), x)
        == t[s]->Asked_now + 3 * t[s]->Asked_pto_us && (t[s]->Asked_padded ==> ev_data(h[a[i]->Sent_at]).len() >= 1200);
    let until = waits_until(h, cfg, l, a.take(i), ev_now(h[a[i]->Sent_at]), x);
    assert(t[e]->Expired_now <= q.h3s.conn.now) by {
        reveal(amp_told);
    }
    assert(until <= time_of(h, a));
    let (at, ps) = (a[i]->Sent_at, a[i]->Sent_ps);
    let k = choose|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]).frames.contains(SpecFrame::PathChallenge(d));
    let f = lemma_frame_there(0, x, ps, k, SpecFrame::PathChallenge(d));
    assert(frames_of(0, x, ps)[f].f == SpecFrame::PathChallenge(d));
    crate::counted::lemma_taken_silent(h, a, i, x, d);
    assert(ask_met(h, a, i, x, false));
    assert(small_at(h, cfg, l, a, i, x));
}

} // verus!
