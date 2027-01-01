//! What is sent before the handshake is complete, at every clock read and not only at a wait: once the client's first Handshake packet
//! discarded the Initial keys (`master::under_way`), an open connection whose client had not moved owes no probe of the Handshake space, and
//! no byte of its CRYPTO data that loss recovery does not keep back (`hs_settled`, `lemma_hs_done`). A turn polls each connection it touched
//! until nothing more goes (`flushed::polls_end`) and reads the clock after that (`settled::clocked_ok`), so it holds of a connection in the
//! backlog too.
//!
//! Before that packet, at the server's first flight, the same of the Initial level's CRYPTO data (`first_flight`).
//!
//! What `byte_free` leaves out, `lives_asleep_rest` still asks for: data that never went may wait behind short pieces unacknowledged
//! (`byte_lets`), and no packet goes but a probe while the table of packets is full (`rec_free`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut, lemma_cut_lives};
use crate::exact::*;
use crate::flushed::{moves_one, poll_goes_on, polls_end, spent_at, work_ends, work_served};
use crate::home_crypto::{byte_lets, crypto_now, crypto_rests, first_level, lemma_byte_paid, lemma_byte_quiet, lemma_empty_free, lemma_initial_paid, rec_free, rec_lets};
use crate::home_road::slot_waits;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::ticks_ok;
use crate::master::*;
use crate::moves::*;
use crate::resting::{lemma_cut_home, lemma_run_len, lemma_tps_back};
use crate::soon::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::uses_rest::lemma_acts_now;
use crate::wake::timer_of;
use crate::woven::{whole, whole_of};
use quic::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rec_has_backlog;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The client of `l`, whose acts were `a`, had stayed at one address up to the event `h[n]`.
pub open spec fn unmoved(h: Seq<Ev>, l: Life, a: Seq<Act>, n: int) -> bool {
    exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)
}

/// Of a CRYPTO byte: loss recovery does not keep it back (`rec_free`, `byte_lets`).
pub open spec fn byte_free(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecRecovery, d: Duty) -> bool {
    d matches Duty::Crypto(k, o) ==> rec_free(v) && byte_lets(h, cfg, l, a, v, k, o)
}

/// Of the Initial level's CRYPTO data before the client's first Handshake packet, where TLS wrote its Handshake flight too: a byte sent,
/// or any while none is out, or while nothing can hold it back (`home_crypto::crypto_now`), and what came from the client leaves room.
pub open spec fn first_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    d matches Duty::Crypto(k, o) && k is Initial && first_level(h, cfg, l, a) && crypto_now(h, cfg, l, a, k, o)
}

/// What the flushed output of a clock read settles of the handshake under way, of an open connection whose client had not moved: the probes of
/// its packets, and their CRYPTO data unless loss recovery keeps it back; and of the server's first flight (`first_flight`).
pub open spec fn hs_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, q: SpecQuicServer, d: Duty) -> bool {
    until_tick(l, n) matches Some(a) && unmoved(h, l, a, n) && (under_way(h.take(n), cfg, l, a, d) && byte_free(
        h.take(n), cfg, l, a, q.h3s.conn.ld.now_state().v, d,
    ) || first_flight(h.take(n), cfg, l, a, d))
}

/// The polls before view `n` ended before it, and so they did in the run cut there.
#[verifier::spinoff_prover]
proof fn lemma_polls_cut(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        polls_end(run, units, 0, n),
    ensures
        polls_end(cut(run, units, n).0, cut(run, units, n).1, 0, n),
{
    reveal(polls_end);
    let (r2, u2) = cut(run, units, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] poll_goes_on(r2, u2, i, n) by {
        assert(poll_goes_on(run, units, i, n));
        if let Unit::Transmit { slot: c, .. } = units[i] {
            if spent_at(run, units, i, c) {
                assert(spent_at(r2, u2, i, c));
            }
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] work_ends(r2, u2, i, n) by {
        assert(work_ends(run, units, i, n));
        if moves_one(u2[i]) {
            let (c, e) = choose|c: ConnId, e: int| #[trigger] work_served(run, units, i, n, c, e);
            assert(r2.subrange(i + 1, e) =~= run.subrange(i + 1, e));
            assert(work_served(r2, u2, i, n, c, e));
        }
    }
}

/// What a clock read finds of an open slot: nothing it may send is left, and loss recovery stands where its history does.
#[verifier::spinoff_prover]
proof fn lemma_read_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        clock_next(run, units, i),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        slot_waits(run[i].slots[c].q),
        run[i].slots[c].q.h3s.conn.v_crypto_out(),
        crate::slot_paths::slot_on_paths(run[i].slots[c]),
        !rec_has_backlog(run[i].slots[c].q.h3s.conn.ld.now_state().v),
{
    let q = run[i].slots[c].q;
    assert(unit_ok(run[i], units[i], run[i + 1]));
    assert(crate::settled::owes_none(q) && none_waiting(q)) by {
        reveal(crate::settled::clocked_ok);
    }
    reveal(crate::settled::owes_none);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.h3s.conn);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    reveal(crate::slot_paths::slots_on_paths);
}

proof fn lemma_run_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run_ok(h, cfg, run, units),
{
}

/// The client had stayed, by the run up to view `i`.
#[verifier::spinoff_prover]
proof fn lemma_stayed_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        0 <= i <= units.len(),
        leads(run, units, i, c, j),
        stayed_till(h, ms[j], whole_of(run, units, i)[j], run[i].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, i).0, j, x),
{
    hide(server_ok_run);
    lemma_run_is(h, cfg, run, units);
    assert(same_life(ls[j], ms[j]) && ls.len() == ms.len()) by {
        reveal(same_lives);
    }
    assert forall|e: int| 0 <= e < ls.len() implies ticks_ok(h, #[trigger] ls[e]) by {
        reveal(ticks_all);
    }
    crate::home_end::lemma_stayed_till(h, cfg, run, units, ls, ms[j], j, i, x);
}

/// No such duty is owed, by the history as it was at view `i` and the run cut there.
#[verifier::spinoff_prover]
proof fn lemma_hs_cut(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, c: ConnId, x: Addr, until: Option<u64>, d: Duty)
    requires
        server_ok_run(g, cfg, run, units),
        polls_end(run, units, 0, i),
        i == units.len(),
        run[i].hist == g,
        tps_as(led_of(run, units, i).0, ms),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(g, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        slot_waits(run[i].slots[c].q),
        run[i].slots[c].q.h3s.conn.v_crypto_out(),
        crate::dropped::slot_sound(run[i].slots[c].q),
        crate::slot_paths::slot_on_paths(run[i].slots[c]),
        !rec_has_backlog(run[i].slots[c].q.h3s.conn.ld.now_state().v),
        under_way(g, cfg, ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], d) && byte_free(g, cfg,
            ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld.now_state().v, d)
            || first_flight(g, cfg, ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], d),
    ensures
        !owes(g, cfg, ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], until, d),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (l, a) = (ms[j], whole_of(run, units, i)[j]);
    if first_flight(g, cfg, l, a, d) {
        let o = d->Crypto_1;
        if may_go(g, cfg, l, a) {
            lemma_empty_free(run[i].slots[c].q.h3s.conn.ld.now_state().v);
            assert(crypto_rests(g, cfg, ms, run, units, i, c, x));
            lemma_byte_quiet(g, cfg, ms, run, units, i, c, x, PacketKind::Initial, o);
        }
        lemma_initial_paid(g, cfg, l, a, until, o);
        return;
    }
    match d {
        Duty::Crypto(k, o) => {
            if may_go(g, cfg, l, a) && k is Handshake {
                assert(crypto_rests(g, cfg, ms, run, units, i, c, x));
                lemma_byte_quiet(g, cfg, ms, run, units, i, c, x, PacketKind::Handshake, o);
            }
            lemma_byte_paid(g, cfg, l, a, until, k, o);
        },
        Duty::Probe(k, n) => {
            lemma_probe_kind(g, cfg, l, a, until, k, n);
            crate::home_early::lemma_hs_probe_spent(g, cfg, ms, run, units, i, c, x);
        },
        _ => {},
    }
}

/// A probe of the handshake under way is of the Handshake space: the Initial keys are discarded.
proof fn lemma_probe_kind(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, n: nat)
    requires
        under_way(h, cfg, l, a, Duty::Probe(k, n)),
    ensures
        under_way(h, cfg, l, a, Duty::Probe(PacketKind::Handshake, 0)),
        owes(h, cfg, l, a, until, Duty::Probe(k, n)) ==> owes_probe(a, PacketKind::Handshake),
{
    hide(hs_complete);
}

/// No such duty is owed at the clock read after view `i` of the run, by the history as it was then.
#[verifier::spinoff_prover]
proof fn lemma_hs_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, until: Option<u64>, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        ms == whole(run, units, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        clock_next(run, units, i),
        polls_end(run, units, 0, i),
        leads(run, units, i, c, j),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::dropped::slot_sound(run[i].slots[c].q),
        unmoved(h, ms[j], whole_of(run, units, i)[j], run[i].hist.len() as int),
        under_way(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], d) && byte_free(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j],
            run[i].slots[c].q.h3s.conn.ld.now_state().v, d) || first_flight(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], d),
    ensures
        !owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], until, d),
{
    hide(server_ok_run);
    let len = units.len() as int;
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], whole_of(run, units, i)[j], run[i].hist.len() as int, x);
    lemma_stayed_view(h, cfg, run, units, ls, ms, i, c, j, x);
    lemma_read_slot(h, cfg, run, units, i, c);
    assert(tps_as(led_of(run, units, len).0, ms)) by {
        reveal(lives_are);
    }
    lemma_tps_back(h, cfg, run, units, ms, i, len);
    lemma_run_len(h, cfg, run, units);
    lemma_cut_home(h, cfg, run, units, i, c, x);
    lemma_polls_cut(run, units, i);
    let (r2, u2) = cut(run, units, i);
    lemma_hs_cut(run[i].hist, cfg, r2, u2, ms, i, c, x, until, d);
}

/// **An open connection owes none of `hs_settled` at a clock read, queued or not.**
#[verifier::spinoff_prover]
pub proof fn lemma_hs_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        hs_settled(h, cfg, ms[j], pos(t.r, k), t.r.views[k].slots[c].q, d),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    hide(server_ok_run);
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units) = (t.run, t.units);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    assert(ls.len() == ms.len()) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && same_lives(ls, ms) && ticks_all(h, ls) && life_timed(h, ls[j]) && life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(clock_next(run, units, i) && n < h.len() && h[n] is Clock && polls_end(run, units, 0, i)) by {
        assert(over_all(t.r, h) && woven_at_ok(t)) by {
            reveal(told_ok);
        }
        assert(t.r.views.len() == t.r.ts.len() + 1) by {
            reveal(over_all);
        }
        lemma_step_in(t.r, h, k);
        lemma_clock_unit(t, h, cfg, k);
        reveal(woven_at_ok);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    lemma_hs_run(h, cfg, run, units, ls, ms, i, c, j, timer_of(v, c), d);
    reveal(owing);
}

} // verus!
