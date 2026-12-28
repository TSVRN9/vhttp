//! A server asked to stop has told every client by its first wait more than `stop_turns()` turns later (`master::stop_told`),
//! given that the schedule of the stop has each connection told by then (`stop_served`, which `crate::run` proves of its own).
//! The rest is what a wait says of any byte written: it was sent, or the client or a limit keeps it (`home_new`, `home_sent`).
use vstd::prelude::*;

use crate::cut_run::*;
use crate::rest_held::lemma_cut_polls;
use crate::decided::*;
use crate::heard_step::*;
use crate::home_ack::*;
use crate::home_pto::*;
use crate::judged_run::*;
use crate::woven::*;
use crate::wrote::*;
use crate::exact::*;
use crate::heard::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::resting::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::used::*;
#[cfg(verus_keep_ghost)]
use crate::flushed::polls_end;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use h3::frame::VARINT_MAX;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_ensures::{h3s_h3_told, h3s_ids_spent};
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::{h3s_read, lemma_highest_read};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ensures::qs_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Each connection of a view more than `stop_turns()` turns after the request has been told.
#[verifier::opaque]
pub open spec fn stop_served(run: Seq<SpecServer>) -> bool {
    forall|k: int, c: ConnId| 0 <= k < run.len() && reads_after_stop(run[k].hist, 0) > stop_turns() && #[trigger] run[k].slots.contains_key(c)
        ==> qs_told(run[k].slots[c].q)
}

/// Each connection of the view has been told.
pub open spec fn told_all(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> qs_told(s.slots[c].q)
}

/// The server's loop saw every client told at view `m` of its run, in time.
pub open spec fn marked(run: Seq<SpecServer>, m: int) -> bool {
    0 <= m < run.len() && run[m].stop && told_all(run[m]) && reads_after_stop(run[m].hist, 0) <= stop_turns()
}

/// What the account of a server says of its stop.
#[verifier::opaque]
pub open spec fn served_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, ls: Seq<Life>) -> bool {
    stop_served(run) ==> leave_kept(h, cfg, ls)
}

/// A part of a history has no more clock reads after the request, and no more are late than there are.
pub proof fn lemma_reads_take(h: Seq<Ev>, n: int, after: nat)
    requires
        0 <= n <= h.len(),
    ensures
        reads_after_stop(h.take(n), after) <= reads_after_stop(h, after),
        reads_after_stop(h, after) <= reads_after_stop(h, 0),
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        if n < h.len() {
            lemma_reads_take(p, n, after);
            assert(h.take(n) =~= p.take(n));
        } else {
            lemma_reads_take(p, p.len() as int, after);
            assert(h.take(n) =~= h);
        }
    }
}

/// A turn's events are one clock read and no request to stop: they add one read, and a late one if that read is late.
pub proof fn lemma_turn_reads(h0: Seq<Ev>, h1: Seq<Ev>, last: u64, after: nat)
    requires
        turn_events_ok(h0, h1, last),
    ensures
        asked_at(h1) == asked_at(h0),
        clock_at_end(h1) == h1[h0.len() as int]->Clock_now,
        reads_after_stop(h1, after) == reads_after_stop(h0, after) + match asked_at(h0) {
            Some(t) => if clock_at_end(h1) >= t + after { 1nat } else { 0nat },
            None => 0nat,
        },
    decreases h1.len(),
{
    let p = h1.drop_last();
    if h1.len() == h0.len() + 1 {
        assert(p =~= h0) by {
            assert(h1.take(h0.len() as int) =~= p);
        }
    } else {
        assert(turn_events_ok(h0, p, last)) by {
            assert(p.take(h0.len() as int) =~= h1.take(h0.len() as int));
            assert forall|i: int| h0.len() < i < p.len() implies !(#[trigger] p[i] is Clock) && !(p[i] is Start) && !(p[i] is Stop) by {
                assert(p[i] == h1[i]);
            }
            assert(p[h0.len() as int] == h1[h0.len() as int]);
        }
        lemma_turn_reads(h0, p, last, after);
        assert(h1.last() == h1[h1.len() - 1]);
    }
}

/// The request to stop, after a history that had none.
pub proof fn lemma_stop_reads(h: Seq<Ev>, after: nat)
    requires
        asked_at(h) is None,
    ensures
        asked_at(h.push(Ev::Stop)) == Some(clock_at_end(h)),
        clock_at_end(h.push(Ev::Stop)) == clock_at_end(h),
        reads_after_stop(h.push(Ev::Stop), after) == 0,
{
    assert(h.push(Ev::Stop).drop_last() =~= h);
    lemma_none_read(h, after);
}

proof fn lemma_none_read(h: Seq<Ev>, after: nat)
    requires
        asked_at(h) is None,
    ensures
        reads_after_stop(h, after) == 0,
    decreases h.len(),
{
    if h.len() > 0 {
        lemma_none_read(h.drop_last(), after);
    }
}

/// The steps of a server and its type invariant: the history's last clock read is the server's clock, and a request to stop
/// comes with a step aside in the schedule. A boot reads no clock and is asked nothing.
pub proof fn lemma_boot_clock(h: Seq<Ev>)
    requires
        h.len() == 3,
        !(h[0] is Clock) && !(h[1] is Clock) && !(h[2] is Clock),
    ensures
        clock_at_end(h) == 0,
{
    reveal_with_fuel(clock_at_end, 4);
    assert(h.drop_last().last() == h[1]);
    assert(h.drop_last().drop_last().last() == h[0]);
}

/// ... a step aside leaves the clock at the history's.
pub proof fn lemma_aside_clock(h0: Seq<Ev>, h1: Seq<Ev>, t0: u64, t1: u64)
    requires
        crate::fair::aside_events(h0, h1, t0, t1),
        clock_at_end(h0) == t0 as nat,
    ensures
        clock_at_end(h1) == t1 as nat,
{
    lemma_aside_clock_at(h0, h1, t0, t1, h1.len() as int);
    assert(h1.take(h1.len() as int) =~= h1);
}

proof fn lemma_aside_clock_at(h0: Seq<Ev>, h1: Seq<Ev>, t0: u64, t1: u64, k: int)
    requires
        crate::fair::aside_events(h0, h1, t0, t1),
        clock_at_end(h0) == t0 as nat,
        h0.len() <= k <= h1.len(),
    ensures
        clock_at_end(h1.take(k)) == if k == h0.len() { t0 as nat } else { t1 as nat },
    decreases k,
{
    let n = h0.len() as int;
    if k == n {
        assert(h1.take(k) =~= h0);
    } else {
        lemma_aside_clock_at(h0, h1, t0, t1, k - 1);
        let p = h1.take(k);
        assert(p.drop_last() =~= h1.take(k - 1));
        assert(p.last() == h1[k - 1]);
        assert(h1[k - 1] is Sent || h1[k - 1] is Stop || k - 1 == n && h1[k - 1] is Clock || k - 1 == n + 1 && h1[k - 1] is Rand);
    }
}

/// ... and counts in the schedule, where nothing uncounts one.
pub proof fn lemma_asides_push(ts: Seq<crate::fair::Turn>, t: crate::fair::Turn)
    ensures
        crate::fair::asides(ts.push(t)) >= crate::fair::asides(ts),
        t.src is Aside ==> crate::fair::asides(ts.push(t)) > 0,
{
    assert(ts.push(t).drop_last() =~= ts);
}

/// A stopping server whose clients are all told keeps them so: it takes no new one.
proof fn lemma_told_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].stop,
        told_all(run[k]),
    ensures
        run[k + 1].stop,
        told_all(run[k + 1]),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    crate::compose::lemma_units_frame(old, u, new);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies qs_told(new.slots[c].q) by {
        assert(old.slots.contains_key(c));
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(conn_moved(cert_names(run[k].cfg), old.slots[c].q, new.slots[c].q));
        quictls::api::lemma_told(old.slots[c].q, new.slots[c].q);
    }
}

proof fn lemma_told_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        run[m].stop,
        told_all(run[m]),
    ensures
        run[k].stop,
        told_all(run[k]),
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        lemma_told_from(h, cfg, run, units, m, k - 1);
        lemma_told_step(h, cfg, run, units, k - 1);
    }
}

/// So every client was told in time: at the views before the mark no more reads had been made than at it, and those after it
/// keep what it has.
pub proof fn lemma_marked_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        marked(run, m),
    ensures
        stop_served(run),
{
    hide(server_ok_run);
    assert forall|k: int, c: ConnId| 0 <= k < run.len() && reads_after_stop(run[k].hist, 0) > stop_turns() && #[trigger] run[k].slots.contains_key(c)
        implies qs_told(run[k].slots[c].q) by {
        if k >= m {
            lemma_told_from(h, cfg, run, units, m, k);
        } else {
            crate::timely::lemma_view_logs(h, cfg, run, units, k);
            crate::timely::lemma_view_logs(h, cfg, run, units, m);
            let (a, b) = (run[k].hist, run[m].hist);
            lemma_hist_grows(h, cfg, run, units, k, m);
            assert(a =~= b.take(a.len() as int));
            lemma_reads_take(b, a.len() as int, 0);
        }
    }
    reveal(stop_served);
}

proof fn lemma_hist_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= m < run.len(),
    ensures
        run[k].hist.is_prefix_of(run[m].hist),
    decreases m - k,
{
    if k < m {
        lemma_hist_grows(h, cfg, run, units, k, m - 1);
        assert(run[m - 1 + 1].hist.take(run[m - 1].hist.len() as int) == run[m - 1].hist);
        assert(run[m - 1].hist.len() <= run[m - 1 + 1].hist.len());
    }
}

/// A history with no request to stop has no clock read after one.
pub proof fn lemma_unasked(h: Seq<Ev>)
    requires
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Stop),
    ensures
        asked_at(h) is None,
        reads_after_stop(h, 0) == 0,
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies !(#[trigger] p[i] is Stop) by {
            assert(p[i] == h[i]);
        }
        lemma_unasked(p);
    }
}

/// So a server that was never asked to stop has told in time.
pub proof fn lemma_unasked_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Stop),
    ensures
        stop_served(run),
{
    hide(server_ok_run);
    assert forall|k: int| 0 <= k < run.len() implies reads_after_stop((#[trigger] run[k]).hist, 0) == 0 by {
        crate::timely::lemma_view_logs(h, cfg, run, units, k);
        let g = run[k].hist;
        assert forall|i: int| 0 <= i < g.len() implies !(#[trigger] g[i] is Stop) by {
            assert(g[i] == h[i]);
        }
        lemma_unasked(g);
    }
    reveal(stop_served);
}

/// The first of the GOAWAYs begins them all.
proof fn lemma_first_frame(g: Seq<u64>)
    requires
        g.len() > 0,
    ensures
        goaway_frames(seq![g[0]]).is_prefix_of(goaway_frames(g)),
    decreases g.len(),
{
    reveal_with_fuel(goaway_frames, 2);
    if g.len() == 1 {
        assert(g =~= seq![g[0]]);
    } else {
        lemma_first_frame(g.drop_last());
        assert(g.drop_last()[0] == g[0]);
    }
}

/// A connection told has its GOAWAY on our control stream, or HTTP/3 has read of the last request there can be, whose next no
/// GOAWAY can name.
#[verifier::spinoff_prover]
proof fn lemma_told_says(q: SpecQuicServer)
    requires
        qs_told(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.started,
        crate::h3_run::held(q),
        crate::closed_h3::owned(q),
    ensures
        ({
            ||| q.h3s.h3.v_goaways().len() > 0 && (ctrl_preamble() + goaway_frames(seq![q.h3s.h3.v_goaways()[0]])).is_prefix_of(
                q.h3s.v_emitted(3))
            ||| exists|x: u64| x % 4 == 0 && x + 4 > VARINT_MAX && #[trigger] h3s_read(q.h3s, x) != (0nat, false)
        }),
{
    reveal(crate::h3_run::held);
    reveal(crate::closed_h3::owned);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    reveal(h3::api::h3_ctrl_ok);
    assert(!q.h3s.h3.v_closed());
    let g = q.h3s.h3.v_goaways();
    if g.len() > 0 {
        lemma_first_frame(g);
        assert(q.h3s.v_emitted(3) == q.h3s.h3.v_ctrl_bytes());
        assert((ctrl_preamble() + goaway_frames(seq![g[0]])).is_prefix_of(ctrl_preamble() + goaway_frames(g)));
    } else {
        assert(h3s_ids_spent(q.h3s.h3));
        let x = q.h3s.h3.v_highest_accepted()->0;
        // it wrote on our control stream, so the connection has streams
        assert(q.h3s.conn.streams.streams is Some) by {
            reveal(quic::h3_server_api::h3s_bytes_ok);
            assert(quic::h3_server_api::h3s_bytes_on(q.h3s, 3));
        }
        assert(x % 4 == 0);
        lemma_highest_read(q.h3s, x);
    }
}

/// At the wait of unit `k`, told: the slot holds what the invariants give, and the life has its GOAWAY.
#[verifier::spinoff_prover]
proof fn lemma_leave_written(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        tps_as(led_of(run, units, k).0, ls),
        crate::home_sent::outs_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::home_streams::fed(cfg, run[k].slots[c].q),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        qs_told(run[k].slots[c].q),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.started,
        !last_used(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    ensures
        goaway_written(ls[led_of(run, units, k).0.who[c]]),
        run[k].slots[c].q.h3s.h3.v_goaways().len() > 0,
        (ctrl_preamble() + goaway_frames(seq![run[k].slots[c].q.h3s.h3.v_goaways()[0]])).is_prefix_of(run[k].slots[c].q.h3s.v_emitted(3)),
        (ctrl_preamble() + goaway_frames(seq![run[k].slots[c].q.h3s.h3.v_goaways()[0]])).is_prefix_of(ls[led_of(run, units, k).0.who[c]].out[3]),
        (ctrl_preamble() + goaway_frames(seq![run[k].slots[c].q.h3s.h3.v_goaways()[0]])).len() > ctrl_preamble().len(),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    let m = led_of(run, units, k).0.ls[j];
    reveal(crate::owed::known);
    reveal(crate::h3_run::held);
    crate::said::lemma_conn_fits(run[k].cfg, q.h3s);
    reveal(crate::closed_h3::owned);
    crate::theorem::lemma_conn_own(run[k].cfg, q.h3s);
    assert(crate::h3_run::held(q));
    assert(crate::closed_h3::owned(q)) by {
        crate::closed_h3::lemma_slots_owned(h, cfg, run, units, k);
        reveal(crate::closed_h3::slots_owned);
    }
    assert(crate::h3_run::h3_at(m.acts, q));
    assert(m.out == out_of(q));
    lemma_told_says(q);
    // the request read is one the life says it read
    if exists|y: u64| y % 4 == 0 && y + 4 > VARINT_MAX && #[trigger] h3s_read(q.h3s, y) != (0nat, false) {
        let y = choose|y: u64| y % 4 == 0 && y + 4 > VARINT_MAX && #[trigger] h3s_read(q.h3s, y) != (0nat, false);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        assert(strip(a) == strip(m.acts)) by {
            reveal(wholes);
        }
        crate::blind_rest::lemma_strip_reads(a, y, tls::flight::Level::OneRtt);
        crate::blind_rest::lemma_strip_reads(m.acts, y, tls::flight::Level::OneRtt);
        assert(crate::h3_run::says_of(m.acts, q, y)) by {
            reveal(crate::h3_run::h3_at);
        }
        assert(h3_read(a, y) != (0nat, false));
        assert(false);
    }
    let g0 = q.h3s.h3.v_goaways()[0];
    let w = ctrl_preamble() + goaway_frames(seq![g0]);
    assert(w.len() > ctrl_preamble().len()) by {
        reveal_with_fuel(goaway_frames, 2);
        reveal(h3::frame::spec_varint);
    }
    lemma_out_of(q);
    assert(w.is_prefix_of(q.h3s.v_emitted(3)));
    assert(m.out.contains_key(3) && m.out[3] == q.h3s.v_emitted(3));
    assert(l.out.contains_key(3) && m.out[3].is_prefix_of(l.out[3]));
    assert(w.is_prefix_of(l.out[3]));
}

/// What a byte of the control stream that is still owed says: it was never sent, and the client's credit lets it go.
proof fn lemma_leave_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: nat, w: Seq<u8>, g0: u64)
    requires
        goaway_due(h, cfg, l, a, o),
        crate::home_sent::bytes_quiet(h, a),
        w == ctrl_preamble() + goaway_frames(seq![g0]),
        w.is_prefix_of(l.out[3]),
    ensures
        o < w.len(),
        high(frames_out(h, a), 3) <= o,
        o < may_send(tls(h, cfg, l, a).1, frames_in(h, a), 3),
        high_all(frames_out(h, a)) < may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)),
        !stream_stopped(h, a, 3),
        !(is_new(h, l, a, 3, o) && held_up(h, cfg, l, a, 3)),
{
    if o < high(frames_out(h, a), 3) {
        assert(crate::home_sent::byte_kept(h, a, 3, o)) by {
            reveal(crate::home_sent::bytes_quiet);
        }
        assert(false);
    }
}

/// A byte of it that was never sent, within the client's credit: the server holds it back, or has reset the stream.
#[verifier::spinoff_prover]
proof fn lemma_leave_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>, o: nat)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        tps_as(led_of(run, units, k).0, ls),
        crate::home_sent::outs_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::home_streams::fed(cfg, run[k].slots[c].q),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        qs_told(run[k].slots[c].q),
        run[k].slots.contains_key(c),
        hs_complete(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        may_go(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        !spent(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        high(frames_out(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), 3) <= o < run[k].slots[c].q.h3s.v_emitted(3).len(),
        o < may_send(tls(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]).1, frames_in(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), 3),
        high_all(frames_out(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])) < may_send_all(tls(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]).1, frames_in(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])),
    ensures
        reset_by(frames_out(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), 3) || held_up(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], 3),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let q = run[k].slots[c].q;
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    crate::resting::lemma_run_len(h, cfg, run, units);
    lemma_cut_polls(run, units, k);
    crate::rest_held::lemma_held_at(h, cfg, run, units, ls, k, c, x, until);
    lemma_read_state(h, cfg, run, units, k, c, until);
    crate::resting::lemma_queue_empty(h, cfg, run, units, k, c, until);
    crate::rest_held::lemma_done_at(q, run[k], c, until);
    crate::home_fits::lemma_home_owed(g, cfg, ls, r2, u2, k, c, x);
    assert(crate::home_streams::sent_all(g, cfg, ls, r2, u2, k, c, x));
    crate::home_new::lemma_control_held(g, cfg, ls, r2, u2, k, c, x);
}

/// At the wait of unit `k`, by the acts the life of slot `c` had then: told, it owes no news.
#[verifier::spinoff_prover]
proof fn lemma_leave_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        tps_as(led_of(run, units, k).0, ls),
        crate::home_sent::outs_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::home_streams::fed(cfg, run[k].slots[c].q),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        qs_told(run[k].slots[c].q),
    ensures
        !leave_owed(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    if hs_complete(g, cfg, l, a) && !last_used(a) {
        let (r2, u2) = cut(run, units, k);
        lemma_cut_home(h, cfg, run, units, k, c, x);
        crate::resting::lemma_run_len(h, cfg, run, units);
        lemma_cut_polls(run, units, k);
        crate::rest_held::lemma_held_at(h, cfg, run, units, ls, k, c, x, until);
        crate::home_road::lemma_view_phase(g, cfg, ls, r2, u2, k, c, x);
        lemma_view_in(h, cfg, run, units, k);
        assert(run[k].slots.contains_key(c)) by {
            assert(led_of(run, units, k).0.who.dom().contains(c));
        }
        assert(q.h3s.started) by {
            reveal(crate::home_streams::fed);
            reveal(crate::used::idle);
            reveal(crate::dropped::slot_sound);
            quictls::rested::lemma_runs(q);
        }
        lemma_leave_written(h, cfg, run, units, ls, k, c, x, until);
        let g0 = q.h3s.h3.v_goaways()[0];
        let w = ctrl_preamble() + goaway_frames(seq![g0]);
        if may_go(g, cfg, l, a) && !spent(g, cfg, l, a) {
            assert forall|o: nat| !#[trigger] goaway_due(g, cfg, l, a, o) by {
                if goaway_due(g, cfg, l, a, o) {
                    assert(crate::home_sent::bytes_quiet(g, a)) by {
                        reveal(crate::rest_held::none_owed);
                    }
                    lemma_leave_due(g, cfg, l, a, o, w, g0);
                    lemma_leave_new(h, cfg, run, units, ls, k, c, x, until, o);
                    assert(is_new(g, l, a, 3, o));
                }
            }
        }
    }
}

/// So of every wait in the life of a client that stayed where it was.
#[verifier::spinoff_prover]
pub proof fn lemma_leave(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        one_clock(h),
        polls_end(run, units, 0, units.len() as int),
        stop_served(run),
        crate::gone_told::run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_address(h, ls[j], x),
        lives_told(h, cfg, ts),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        crate::home_sent::outs_as(led_of(run, units, units.len() as int).0, ls),
        crate::home_begun::begun_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        stop_told(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let l = ls[j];
    assert forall|at: int| 0 <= at < h.len() && (#[trigger] h[at] matches Ev::Clock { slept: Some(_), .. }) && reads_after_stop(h.take(at), 0)
        > stop_turns() implies (until_tick(l, at) matches Some(a) ==> open_then(h, cfg, l, a, at) ==> !leave_owed(h.take(at), cfg, l, a)) by {
        let until = h[at]->slept->0;
        if until_tick(l, at) is Some && open_then(h, cfg, l, until_tick(l, at)->0, at) {
            let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
            let a = l.acts.take(i);
            assert(until_tick(l, at) == Some(a));
            let k = lemma_read_unit(h, cfg, run, units, n, j, i, at);
            let w = led_of(run, units, k).0;
            if works_on(l.acts, a.len() as int) {
                lemma_open_then(h, cfg, run, units, k, j);
            } else if !end_known(h, cfg, l, a, at) {
                crate::open_until::lemma_open_unended(h, cfg, run, units, ts, ls, k, j);
            } else {
                crate::open_until::lemma_open_later(h, cfg, run, units, ts, ls, k, j, x);
            }
            let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open;
            lemma_stayed_at(h, cfg, run, units, ts, k, n, j, x);
            lemma_stayed_at(h, cfg, run, units, ls, k, n, j, x);
            crate::home_sent::lemma_outs_at(h, cfg, run, units, ls, k, n);
            crate::home_begun::lemma_begun_at(h, cfg, run, units, ls, k, n);
            crate::home_streams::lemma_fed_at(h, cfg, run, units, ts, ls, k, c, x, until);
            crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
            assert(h.take(at) =~= run[k].hist);
            lemma_view_in(h, cfg, run, units, k);
            assert(run[k].slots.contains_key(c)) by {
                assert(w.who.dom().contains(c));
            }
            assert(qs_told(run[k].slots[c].q)) by {
                reveal(stop_served);
            }
            lemma_leave_at(h, cfg, run, units, ls, k, c, x, until);
        }
    }
    reveal(stop_told);
}

} // verus!
