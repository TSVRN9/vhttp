//! No credit to send is owed at a clock read by an open connection that is not in the backlog and whose client has not moved
//! (`credit_quiet`, a part of `uses_rest::settled_duty`): it has no work left, so HTTP/3 read all that came (`home_streams::fed`), and
//! the output of the clock read is flushed, so what quic had to say is in a packet not lost (`home_fits`, `home_held`). That is what
//! `rest_held` says of a wait, here at every clock read.
//! For data a connection in the backlog is no different: what it has not delivered yet its limits already leave room past
//! (`h3s_credit`, on `streams::spent`), and loss recovery has handed on all it found (`settled::clocked_ok`). For streams to open it
//! is: HTTP/3 may still have requests to take.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
use crate::exact::*;
use crate::flushed::{lemma_flushed_polls, moves_one, poll_goes_on, polls_end, spent_at, work_ends, work_served};
use crate::home_begun::{begun_as, control_begun};
use crate::home_end::lemma_stayed_till;
use crate::home_owed::{lemma_home_owed, slot_done};
use crate::home_rtt::{stayed, tps_as};
use crate::home_sent::{lemma_outs_at, outs_as};
use crate::home_streams::{fed, heard, lemma_data_kept, lemma_fed_of, lemma_ours_at, lemma_took_at, lemma_windows_kept, sent_all, sent_done};
use crate::lives::{led, ticks_ok};
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::{lemma_cut_home, lemma_run_len, lemma_tps_back};
use crate::soon::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::uses_rest::lemma_acts_now;
use crate::woven::{whole, whole_of};
use crate::wake::timer_of;
use crate::strip::{same_life, same_lives};
use quic::route::ConnId;

verus! {

/// Credit, of a server whose configuration lets a client speak HTTP/3 and a client that had not moved by the clock read `h[n]`.
pub open spec fn credit_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, d: Duty) -> bool {
    &&& d is Data || d is StreamData || d is Streams
    &&& params_ok(cfg)
    &&& until_tick(l, n) matches Some(a) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)
}

/// The polls before view `k` of the run are those of the run cut there.
#[verifier::spinoff_prover]
proof fn lemma_polls_cut(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run.len() == units.len() + 1,
        0 <= k < units.len(),
        !(units[k] is Transmit),
        !(units[k] is Slot),
        polls_end(run, units, 0, k),
    ensures
        polls_end(cut(run, units, k).0, cut(run, units, k).1, 0, k),
{
    reveal(polls_end);
    let (r2, u2) = cut(run, units, k);
    assert forall|i: int| 0 <= i < k implies #[trigger] poll_goes_on(r2, u2, i, k) by {
        assert(poll_goes_on(run, units, i, k));
        if let Unit::Transmit { slot: c, .. } = units[i] {
            if spent_at(run, units, i, c) {
                assert(spent_at(r2, u2, i, c));
            }
        }
    }
    assert forall|i: int| 0 <= i < k implies #[trigger] work_ends(r2, u2, i, k) by {
        assert(work_ends(run, units, i, k));
        if moves_one(u2[i]) {
            let (c, e) = choose|c: ConnId, e: int| #[trigger] work_served(run, units, i, k, c, e);
            assert(r2.subrange(i + 1, e) =~= run.subrange(i + 1, e));
            assert(work_served(r2, u2, i, k, c, e));
        }
    }
}

/// The run at the clock read of view `k`.
#[verifier::spinoff_prover]
proof fn lemma_read_view(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
    ensures
        ({
            let (run, units, i) = (t.run, t.units, t.at[k]);
            &&& server_ok_run(h, cfg, run, units)
            &&& run.len() == units.len() + 1 && 0 <= i < units.len()
            &&& clock_next(run, units, i)
            &&& polls_end(run, units, 0, i)
            &&& lives_are(run, units, ls) && same_lives(ls, ms) && ticks_all(h, ls)
            &&& 0 <= j < ls.len() && 0 <= j < ms.len()
            &&& life_timed(h, ls[j]) && life_timed(h, ms[j])
            &&& run[i] == t.r.views[k]
            &&& pos(t.r, k) < h.len() && h[pos(t.r, k)] is Clock
        }),
{
    hide(server_ok_run);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    assert(server_ok_run(h, cfg, t.run, t.units) && lives_are(t.run, t.units, ls) && same_lives(ls, ms) && ticks_all(h, ls) && life_timed(h, ms[j])
        && 0 <= j < ls.len() && life_timed(h, ls[j])) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    lemma_run_len(h, cfg, t.run, t.units);
    assert(over_all(t.r, h) && woven_at_ok(t)) by {
        reveal(told_ok);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    lemma_step_in(t.r, h, k);
    lemma_clock_unit(t, h, cfg, k);
    assert(polls_end(t.run, t.units, 0, t.at[k])) by {
        reveal(woven_at_ok);
    }
}

/// An open slot with no work left has sent all it could at a clock read: the output of every one of them is flushed.
#[verifier::spinoff_prover]
proof fn lemma_slot_flushed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::dropped::slot_sound(run[i].slots[c].q),
    ensures
        ({
            let q = run[i].slots[c].q;
            &&& run[i].slots.contains_key(c)
            &&& slot_done(q)
            &&& crate::slot_paths::slot_on_paths(run[i].slots[c])
            &&& !crate::units::work_due(q) ==> !quic::h3_server_api::h3s_flush_due(q.h3s) && !quic::h3_server_api::h3s_req_due(q.h3s)
        }),
{
    hide(server_ok_run);
    let q = run[i].slots[c].q;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    assert(unit_ok(run[i], units[i], run[i + 1])) by {
        reveal(run_ok);
    }
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(run[i].slots.contains_key(c)) by {
        assert(led_of(run, units, i).0.who.dom().contains(c));
    }
    assert(crate::settled::owes_none(q)) by {
        reveal(crate::settled::clocked_ok);
    }
    assert(crate::slot_paths::slot_on_paths(run[i].slots[c])) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(crate::theorem::none_waiting(q)) by {
        reveal(crate::settled::clocked_ok);
    }
    assert(slot_done(q)) by {
        reveal(crate::settled::owes_none);
    }
    assert(!crate::units::work_due(q) ==> !quic::h3_server_api::h3s_flush_due(q.h3s) && !quic::h3_server_api::h3s_req_due(q.h3s)) by {
        reveal(crate::units::work_due);
    }
}

/// HTTP/3 of such a slot was fed, its client not moved.
#[verifier::spinoff_prover]
proof fn lemma_slot_fed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        crate::dropped::slot_sound(run[i].slots[c].q),
        quictls::rested::pumped(run[i].slots[c].q.h3s),
        quictls::api_spec::tls_broke::unbroken(run[i].slots[c].q),
        !run[i].slots[c].q.v_has_backlog_spec(),
    ensures
        fed(cfg, run[i].slots[c].q),
{
    hide(server_ok_run);
    let q = run[i].slots[c].q;
    assert(crate::used::idle(q)) by {
        reveal(crate::used::idle);
    }
    lemma_ours_at(h, cfg, run, units, ls, ls, i, c, x);
    lemma_took_at(h, cfg, run, units, i, c, x);
    lemma_fed_of(cfg, q);
}

/// ... and heard, queued or not: its events are taken at every step.
#[verifier::spinoff_prover]
proof fn lemma_slot_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        crate::dropped::slot_sound(run[i].slots[c].q),
    ensures
        heard(cfg, run[i].slots[c].q),
{
    hide(server_ok_run);
    let q = run[i].slots[c].q;
    assert(quictls::rested::pumped(q.h3s)) by {
        crate::used::lemma_all_pumped(h, cfg, run, units, i);
        reveal(crate::used::all_pumped);
    }
    lemma_ours_at(h, cfg, run, units, ls, ls, i, c, x);
    lemma_took_at(h, cfg, run, units, i, c, x);
}

/// Nothing is owed for the connection's credit.
#[verifier::spinoff_prover]
proof fn lemma_kept_data(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, until: Option<u64>, m: u64)
    requires
        sent_done(g, cfg, ls, run, units, i, c, x),
        heard(cfg, run[i].slots[c].q),
        params_ok(cfg),
    ensures
        !owes(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, Duty::Data(m)),
{
    hide(sent_done);
    lemma_data_kept(g, cfg, ls, run, units, i, c, x, m);
}

/// `lemma_windows_kept`, apart from the duties (split from `lemma_kept_window` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_window_unowed(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, id: u64, m: u64)
    requires
        sent_done(g, cfg, ls, run, units, i, c, x),
        heard(cfg, run[i].slots[c].q),
        params_ok(cfg),
    ensures
        !owes_stream_data(g, cfg, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], id, m),
{
    hide(sent_done);
    lemma_windows_kept(g, cfg, ls, run, units, i, c, x, id, m);
}

/// No credit owed for a stream's data is no such duty, read out of the duties alone (split likewise).
#[verifier::spinoff_prover]
proof fn lemma_unowed_stream_data(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, m: u64)
    requires
        !owes_stream_data(g, cfg, a, id, m),
    ensures
        !owes(g, cfg, l, a, until, Duty::StreamData(id, m)),
{
}

/// Nor for a stream's.
#[verifier::spinoff_prover]
proof fn lemma_kept_window(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, until: Option<u64>, id: u64, m: u64)
    requires
        sent_done(g, cfg, ls, run, units, i, c, x),
        heard(cfg, run[i].slots[c].q),
        params_ok(cfg),
    ensures
        !owes(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, Duty::StreamData(id, m)),
{
    hide(sent_done);
    lemma_window_unowed(g, cfg, ls, run, units, i, c, x, id, m);
    let j = led_of(run, units, i).0.who[c];
    lemma_unowed_stream_data(g, cfg, ls[j], whole_of(run, units, i)[j], until, id, m);
}

/// No limit of streams owed is no such duty, read out of the duties alone (split likewise).
#[verifier::spinoff_prover]
proof fn lemma_unowed_streams(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, m: u64)
    requires
        !owes_streams(g, cfg, l, a, m),
    ensures
        !owes(g, cfg, l, a, until, Duty::Streams(m)),
{
}

/// Nor for streams to open.
#[verifier::spinoff_prover]
proof fn lemma_kept_streams(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, until: Option<u64>, m: u64)
    requires
        sent_all(g, cfg, ls, run, units, i, c, x),
        params_ok(cfg),
        run[i].hist == g,
        outs_as(led_of(run, units, i).0, ls),
        !quic::h3_server_api::h3s_flush_due(run[i].slots[c].q.h3s),
        !quic::h3_server_api::h3s_req_due(run[i].slots[c].q.h3s),
    ensures
        !owes(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, Duty::Streams(m)),
{
    hide(sent_all);
    lemma_opens_no(g, cfg, ls, run, units, i, c, x, m);
    let j = led_of(run, units, i).0.who[c];
    lemma_unowed_streams(g, cfg, ls[j], whole_of(run, units, i)[j], until, m);
}

/// `lemma_opens_quiet` of the one limit `m`: said without a quantifier, so that `lemma_kept_streams` need not unfold every duty for it (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_opens_no(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, m: u64)
    requires
        sent_all(g, cfg, ls, run, units, i, c, x),
        params_ok(cfg),
        run[i].hist == g,
        outs_as(led_of(run, units, i).0, ls),
        !quic::h3_server_api::h3s_flush_due(run[i].slots[c].q.h3s),
        !quic::h3_server_api::h3s_req_due(run[i].slots[c].q.h3s),
    ensures
        !owes_streams(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], m),
{
    hide(sent_all);
    crate::home_over::lemma_opens_quiet(g, cfg, ls, run, units, i, c, x);
    reveal(crate::home_over::opens_quiet);
}

/// Of a slot that sent all it could, by the run cut at its view: no credit is owed.
#[verifier::spinoff_prover]
proof fn lemma_credit_sent(
    g: Seq<Ev>,
    cfg: SpecConfig,
    ls: Seq<Life>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    i: int,
    c: ConnId,
    x: Addr,
    until: Option<u64>,
    d: Duty,
)
    requires
        server_ok_run(g, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        i == units.len(),
        tps_as(led_of(run, units, i).0, ls),
        outs_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].hist == g,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(g, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        slot_done(run[i].slots[c].q),
        crate::dropped::slot_sound(run[i].slots[c].q),
        crate::slot_paths::slot_on_paths(run[i].slots[c]),
        heard(cfg, run[i].slots[c].q),
        // Streams to open wait for HTTP/3 to have nothing left to do; data does not (`h3s_credit`).
        d is Streams ==> fed(cfg, run[i].slots[c].q) && !quic::h3_server_api::h3s_flush_due(run[i].slots[c].q.h3s)
            && !quic::h3_server_api::h3s_req_due(run[i].slots[c].q.h3s),
        d is Data || d is StreamData || d is Streams,
        params_ok(cfg),
    ensures
        !owes(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, d),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, i)[j]);
    if owes(g, cfg, l, a, until, d) {
        assert(hs_complete(g, cfg, l, a) && may_go(g, cfg, l, a) && !spent(g, cfg, l, a));
        lemma_home_owed(g, cfg, ls, run, units, i, c, x);
        assert(sent_done(g, cfg, ls, run, units, i, c, x));
        if d is Streams {
            assert(sent_all(g, cfg, ls, run, units, i, c, x));
        }
        match d {
            Duty::Data(m) => lemma_kept_data(g, cfg, ls, run, units, i, c, x, until, m),
            Duty::StreamData(id, m) => lemma_kept_window(g, cfg, ls, run, units, i, c, x, until, id, m),
            Duty::Streams(m) => lemma_kept_streams(g, cfg, ls, run, units, i, c, x, until, m),
            _ => {},
        }
    }
}

/// The client of `m` had not moved by view `i`, by the lives the run has.
#[verifier::spinoff_prover]
proof fn lemma_had_stayed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, i: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        0 <= i <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, i).0.ls.len(),
        same_lives(ls, whole(run, units, ls)),
        m == whole(run, units, ls)[j],
        life_timed(h, ls[j]),
        life_timed(h, m),
        stayed_till(h, m, whole_of(run, units, i)[j], run[i].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, i).0, j, x),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert forall|q: int| 0 <= q < ls.len() implies ticks_ok(h, #[trigger] ls[q]) by {
        reveal(ticks_all);
    }
    assert(same_life(ls[j], m)) by {
        reveal(same_lives);
    }
    lemma_stayed_till(h, cfg, run, units, ls, m, j, i, x);
}

/// **An open connection, its client not moved, owes no credit for data at a clock read, queued or not; nor for streams to open,
/// if it is not queued.**
#[verifier::spinoff_prover]
pub proof fn lemma_credit_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        // Streams to open wait for HTTP/3's work; credit for data does not.
        d is Streams ==> !t.r.views[k].backlog.contains(c),
        credit_quiet(h, cfg, ms[j], pos(t.r, k), d),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    hide(server_ok_run);
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units, len) = (t.run, t.units, t.units.len() as int);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_view(t, h, cfg, ls, ms, j, c, k);
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    assert(led_of(run, units, len).0.ls == ls) by {
        reveal(lives_are);
    }
    let w = led_of(run, units, i).0;
    assert(w.who.contains_key(c) && w.who[c] == j);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        assert(w.who.dom().contains(c));
    }
    assert(tps_as(led_of(run, units, len).0, ms) && tps_as(led_of(run, units, len).0, ls) && outs_as(led_of(run, units, len).0, ms)) by {
        reveal(same_lives);
    }
    lemma_tps_back(h, cfg, run, units, ms, i, len);
    lemma_tps_back(h, cfg, run, units, ls, i, len);
    lemma_outs_at(h, cfg, run, units, ms, i, len);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    lemma_had_stayed(h, cfg, run, units, ls, ms[j], j, i, x);
    let q = v.slots[c].q;
    lemma_slot_flushed(h, cfg, run, units, i, c);
    lemma_slot_heard(h, cfg, run, units, ls, i, c, x);
    if d is Streams {
        assert(!crate::units::work_due(q));
        assert(!q.v_has_backlog_spec()) by {
            reveal(crate::units::work_due);
        }
        lemma_slot_fed(h, cfg, run, units, ls, i, c, x);
    }
    lemma_polls_cut(run, units, i);
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    let g = run[i].hist;
    assert(g == h.take(n));
    lemma_credit_sent(g, cfg, ms, r2, u2, i, c, x, timer_of(v, c), d);
    reveal(owing);
}

/// Of a slot that sent all it could and read all that came, by the run cut at its view: no byte of a stream is owed.
#[verifier::spinoff_prover]
proof fn lemma_stream_sent(g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, until: Option<u64>, id: u64, o: nat)
    requires
        server_ok_run(g, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        i == units.len(),
        tps_as(led_of(run, units, i).0, ls),
        outs_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].hist == g,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(g, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        slot_done(run[i].slots[c].q),
        crate::dropped::slot_sound(run[i].slots[c].q),
        crate::slot_paths::slot_on_paths(run[i].slots[c]),
        fed(cfg, run[i].slots[c].q),
        !quic::h3_server_api::h3s_write_due(run[i].slots[c].q.h3s, id),
    ensures
        !owes(g, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, Duty::Stream(id, o)),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, i)[j]);
    if owes(g, cfg, l, a, until, Duty::Stream(id, o)) {
        assert(hs_complete(g, cfg, l, a) && may_go(g, cfg, l, a) && !spent(g, cfg, l, a));
        assert(owes_stream(g, cfg, a, l, id, o) && has_credit(g, cfg, l, a, id, o) && !(is_new(g, l, a, id, o) && held_up(g, cfg, l, a, id)));
        lemma_home_owed(g, cfg, ls, run, units, i, c, x);
        assert(sent_all(g, cfg, ls, run, units, i, c, x));
        if is_new(g, l, a, id, o) {
            crate::home_new::lemma_news_quiet_of(g, cfg, ls, run, units, i, c, x, id);
            crate::home_new::lemma_new_paid_of(g, cfg, l, a, id, o);
        } else {
            crate::home_sent::lemma_bytes_quiet(g, cfg, ls, run, units, i, c, x);
            crate::home_sent::lemma_end_quiet(g, cfg, ls, run, units, i, c, x, id);
            crate::home_sent::lemma_old_paid_of(g, cfg, l, a, id, o);
        }
    }
}

/// **An open connection, its client not moved, owes no byte of a stream at a clock read, queued or not, while no input waits for it and
/// no write of that stream could go on.** So of one queued for requests that the application holds, or for the writes of other streams.
#[verifier::spinoff_prover]
pub proof fn lemma_stream_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64, o: nat)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !t.r.views[k].slots[c].q.v_has_backlog_spec(),
        !quic::h3_server_api::h3s_write_due(t.r.views[k].slots[c].q.h3s, id),
        until_tick(ms[j], pos(t.r, k)) matches Some(a) && exists|x: Addr| #[trigger] stayed_till(h, ms[j], a, pos(t.r, k), x),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Stream(id, o)),
{
    hide(server_ok_run);
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units, len) = (t.run, t.units, t.units.len() as int);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_view(t, h, cfg, ls, ms, j, c, k);
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    assert(led_of(run, units, len).0.ls == ls) by {
        reveal(lives_are);
    }
    let w = led_of(run, units, i).0;
    assert(w.who.contains_key(c) && w.who[c] == j);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        assert(w.who.dom().contains(c));
    }
    assert(tps_as(led_of(run, units, len).0, ms) && tps_as(led_of(run, units, len).0, ls) && outs_as(led_of(run, units, len).0, ms)) by {
        reveal(same_lives);
    }
    lemma_tps_back(h, cfg, run, units, ms, i, len);
    lemma_tps_back(h, cfg, run, units, ls, i, len);
    lemma_outs_at(h, cfg, run, units, ms, i, len);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    lemma_had_stayed(h, cfg, run, units, ls, ms[j], j, i, x);
    lemma_slot_flushed(h, cfg, run, units, i, c);
    lemma_slot_heard(h, cfg, run, units, ls, i, c, x);
    lemma_slot_fed(h, cfg, run, units, ls, i, c, x);
    lemma_polls_cut(run, units, i);
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    let g = run[i].hist;
    assert(g == h.take(n));
    lemma_stream_sent(g, cfg, ms, r2, u2, i, c, x, timer_of(v, c), id, o);
    reveal(owing);
}

} // verus!
