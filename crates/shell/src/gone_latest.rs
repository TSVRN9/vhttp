//! The drop after a late close: the run's facts, lifted to the life that was dropped (`gone_late`). A module of its own, so that each
//! proof has only what it uses in its context.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::slot_sound;
use crate::exact::led_of;
use crate::blind_gone::*;
use crate::gone_closed::{lemma_before, lemma_by_waited, lemma_end_first, lemma_over as lemma_over_gone, lemma_same_kept};
use crate::gone_kept::{last_word, lemma_born_shut, lemma_ender, lemma_ender_like, lemma_ender_read, lemma_ender_who, lemma_ender_whole, lemma_mute_first, said_like, slight, unit_ended};
use crate::gone_lift::{lemma_drop_side, lemma_why_blind};
use crate::client_reset::lemma_view_told;
use crate::idled::{idled_at, lemma_idled};
use crate::wrote::lemma_led_heard;
use crate::exact::draw_ix;
use quictls::api_spec::qs_acts::*;
use crate::gone_tied::lemma_turn_step;
use crate::gone_told::*;
use crate::strip::*;
use crate::woven::*;
use crate::gone::*;
use crate::heard::*;
use crate::heard_step::{heard_ok, slot_told};
use crate::home_run::home_slot;
use crate::home::*;
use crate::home_unit::*;
use crate::slept::*;
use crate::outs::*;
use crate::gone_waited::*;
use crate::gone_kept::{ends_unit, lemma_ends_unit, lemma_kept_on, lemma_more_else, since_to};
use crate::home_rtt::*;
use crate::lives::World;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::units_g::qsg_needs::{lemma_qsg_part, lemma_qsg_paths};
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quictls::api_spec::qs_view::stash_on_path;
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
#[cfg(verus_keep_ghost)]
use tls::flight::SpecTlsEvent;
use quictls::api_spec::qs_tls::answers;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_peer_mad_spec, lemma_unfold_v_pto_spec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::close_frame_spec;
use quic::conn::{conn_ld_ok, peer_tp_stands};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{by_choice, phase_le, spec_sat3, spec_sat_add, Phase};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::cids::lemma_call_tp_stands;
use quictls::closing::lemma_close_dgram;
use quictls::qsg::cuts::{lemma_call_unsampled, lemma_unsampled_refl, lemma_unsampled_trans, unsampled};
use quictls::qsg::sends::{lemma_sent_accept, lemma_sent_transmit};
use quictls::qsg::unheard::{lemma_undisturbed_refl, lemma_undisturbed_trans, lemma_undisturbed_transmit, undisturbed};
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_open_sends_no_close, lemma_sent_close_framed, lemma_sent_has_close, lemma_sent_restarts, lemma_shut, still_call};

use crate::gone_late::*;
use quic::api_spec::numbered::spent_all;
use quic::datagram::SpecOutDatagram;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
verus! {

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId, d: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i < units.len(),
        logged_by(run, k, i, c, d),
    ensures
        sends_in(units, k, c),
{
    reveal(logged_by);
    reveal(sends_in);
    if !(units[k] is Transmit && units[k]->slot == c) {
        lemma_quiet_sent(h, cfg, run, units, k, c);
        lemma_log_len(run[k + 1].slots[c].q, run[k].slots[c].q);
    }
}

/// Unit `k` is a `transmit` of slot `c`. Opaque: with it known the lives' step unfolds.
#[verifier::opaque]
pub open spec fn sends_in(units: Seq<Unit>, k: int, c: ConnId) -> bool {
    units[k] is Transmit && units[k]->slot == c
}

/// The log of a connection of the table is what its life sent.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_log(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        sent_log(run[k].slots[c].q) == sents(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
        sent_log(run[k].slots[c].q).len() == run[k].slots[c].q.h3s.conn.v_out_log().len(),
{
    lemma_told_at(h, cfg, run, units, k, c);
    assert(logs_ok(run[k], led_of(run, units, k).0));
    reveal(logs_ok);
}

pub(crate) proof fn lemma_log_len(p: SpecQuicServer, q: SpecQuicServer)
    requires
        sent_log(p) == sent_log(q),
    ensures
        p.h3s.conn.v_out_log().len() == q.h3s.conn.v_out_log().len(),
{
    assert(sent_log(p).len() == p.h3s.conn.v_out_log().len());
    assert(sent_log(q).len() == q.h3s.conn.v_out_log().len());
}

/// Unit `k` of slot `c`, before view `i`, logged datagram `d`. Opaque: with it open, any goal is dear.
#[verifier::opaque]
pub open spec fn logged_by(run: Seq<SpecServer>, k: int, i: int, c: ConnId, d: int) -> bool {
    &&& 0 <= k < i && stays(run, c, k, i)
    &&& run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c)
    &&& run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len()
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_logged(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, d: int) -> (k: int)
    requires
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= d < sents(led_of(run, units, i).0.ls[j].acts).len(),
    ensures
        logged_by(run, k, i, c, d),
{
    lemma_late_log(h, cfg, run, units, i, c);
    let k = lemma_dgram_unit(h, cfg, run, units, i, c, d);
    assert(logged_by(run, k, i, c, d)) by {
        reveal(logged_by);
    }
    k
}

/// The unit that logged it is a `transmit` of the slot.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_sender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, d: int) -> (k: int)
    requires
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= d < sents(led_of(run, units, i).0.ls[j].acts).len(),
    ensures
        logged_by(run, k, i, c, d),
        sends_in(units, k, c),
{
    let k = lemma_late_logged(h, cfg, run, units, i, c, j, d);
    lemma_late_grows(h, cfg, run, units, k, i, c, d);
    k
}

/// What the lives of views `k` and `k + 1` are to that of view `i`. Opaque, as `logged_by`.
#[verifier::opaque]
pub open spec fn lives_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId, j: int) -> bool {
    &&& led_of(run, units, k).0.who[c] == j
    &&& led_of(run, units, k).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts)
    &&& led_of(run, units, k + 1).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts)
    &&& sent_log(run[k].slots[c].q) == sents(led_of(run, units, k).0.ls[j].acts)
    &&& sent_log(run[k + 1].slots[c].q) == sents(led_of(run, units, k + 1).0.ls[j].acts)
    &&& sent_log(run[k].slots[c].q).len() == run[k].slots[c].q.h3s.conn.v_out_log().len()
    &&& sent_log(run[k + 1].slots[c].q).len() == run[k + 1].slots[c].q.h3s.conn.v_out_log().len()
}

/// The lives of views `k` and `k + 1`, and what they sent.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId, j: int, d: int)
    requires
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        logged_by(run, k, i, c, d),
        led_of(run, units, i).0.who[c] == j,
    ensures
        lives_at(run, units, k, i, c, j),
{
    reveal(logged_by);
    assert(run[k].slots.contains_key(c));
    assert(stays(run, c, k + 1, i));
    assert(run[k + 1].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, k, i, c);
    lemma_who_back(h, cfg, run, units, k + 1, i, c);
    lemma_led_on(h, cfg, run, units, ts, k, i, c, j);
    lemma_led_on(h, cfg, run, units, ts, k + 1, i, c, j);
    lemma_late_log(h, cfg, run, units, k, c);
    lemma_late_log(h, cfg, run, units, k + 1, c);
    assert(lives_at(run, units, k, i, c, j)) by {
        reveal(lives_at);
    }
}

/// Act `na` of view `i`'s acts, that sent datagram `d`, is one that unit `k` added.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_between(run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId, j: int, na: int, d: int)
    requires
        lives_at(run, units, k, i, c, j),
        logged_by(run, k, i, c, d),
        ({
            let a = led_of(run, units, i).0.ls[j].acts;
            &&& 0 <= na < a.len() && a[na] is Sent
            &&& d == sents(a.take(na)).len()
        }),
    ensures
        ({
            let a = led_of(run, units, i).0.ls[j].acts;
            let (b0, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, k + 1).0.ls[j].acts);
            &&& led_of(run, units, k).0.who[c] == j
            &&& b.is_prefix_of(a) && b0.len() <= na < b.len()
            &&& a.take(na) == b.take(na) && b[na] == a[na]
            &&& sent_log(run[k + 1].slots[c].q) == sents(b) && d < sents(b).len()
        }),
{
    reveal(lives_at);
    reveal(logged_by);
    let a = led_of(run, units, i).0.ls[j].acts;
    let (b0, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, k + 1).0.ls[j].acts);
    lemma_late_index(a, b0, b, na, d);
    assert(b[na] == a[na]) by {
        assert(a.take(b.len() as int)[na] == b[na]);
    }
    assert(a.take(na) =~= b.take(na)) by {
        assert(a.take(b.len() as int) =~= b);
    }
}

/// The first close, in the run's acts `a` of the life: unit `k` of slot `c` sent it, datagram `d`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_at_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId, j: int, na: int, d: int, app: bool, code: u64)
    requires
        run_told(h, cfg, run, units, ts),
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        close_sent_at(h, led_of(run, units, i).0.ls[j].acts, na, d, app, code),
        logged_by(run, k, i, c, d),
    ensures
        time_of(h, led_of(run, units, i).0.ls[j].acts.take(na)) == run[k].last_now,
{
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_late_dgram(h, a, na, d);
    lemma_late_lives(h, cfg, run, units, ts, k, i, c, j, d);
    lemma_late_between(run, units, k, i, c, j, na, d);
    reveal(logged_by);
    lemma_turn_step(h, cfg, run, units, ts, k, c, j, na);
}

/// The first close, in the run's acts `a` of the life: unit `k` of slot `c` sent it, datagram `d`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_is_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId, j: int, na: int, d: int, app: bool, code: u64)
    requires
        run_told(h, cfg, run, units, ts),
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        close_sent_at(h, led_of(run, units, i).0.ls[j].acts, na, d, app, code),
        logged_by(run, k, i, c, d),
    ensures
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
{
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_late_dgram(h, a, na, d);
    lemma_late_lives(h, cfg, run, units, ts, k, i, c, j, d);
    lemma_late_between(run, units, k, i, c, j, na, d);
    let b = led_of(run, units, k + 1).0.ls[j].acts;
    lemma_late_choice(h, run[k + 1].slots[c].q, a, b, na, d, app, code);
}

/// The first close, in the run's acts `a` of the life: unit `k` of slot `c` sent it, datagram `d`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, c: ConnId, j: int, na: int, d: int, app: bool, code: u64) -> (k: int)
    requires
        run_told(h, cfg, run, units, ts),
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        close_sent_at(h, led_of(run, units, i).0.ls[j].acts, na, d, app, code),
    ensures
        logged_by(run, k, i, c, d),
        sends_in(units, k, c),
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
        time_of(h, led_of(run, units, i).0.ls[j].acts.take(na)) == run[k].last_now,
{
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_late_dgram(h, a, na, d);
    let k = lemma_late_sender(h, cfg, run, units, i, c, j, d);
    lemma_late_at_time(h, cfg, run, units, ts, k, i, c, j, na, d, app, code);
    lemma_late_is_first(h, cfg, run, units, ts, k, i, c, j, na, d, app, code);
    k
}

/// Datagram `d` of the run's acts is the one act `na` sent.
pub(crate) proof fn lemma_late_dgram(h: Seq<Ev>, a: Seq<Act>, na: int, d: int)
    requires
        0 <= na < a.len() && a[na] is Sent,
        d == sents(a.take(na)).len(),
    ensures
        0 <= d < sents(a).len(),
        sents(a)[d] == a[na]->Sent_ps,
{
    let t = a.take(na + 1);
    assert(t.drop_last() =~= a.take(na));
    assert(t.last() == a[na]);
    assert(sents(t) == sents(a.take(na)).push(a[na]->Sent_ps));
    assert(t.is_prefix_of(a)) by {
        assert(a.take(t.len() as int) =~= t);
    }
    lemma_sents_in(t, a);
    assert(sents(a).take(sents(t).len() as int)[d] == sents(a)[d]);
}

/// The views between which datagram `d` appeared stand on either side of act `na`.
pub(crate) proof fn lemma_late_index(a: Seq<Act>, b0: Seq<Act>, b: Seq<Act>, na: int, d: int)
    requires
        b0.is_prefix_of(a),
        b.is_prefix_of(a),
        0 <= na < a.len() && a[na] is Sent,
        d == sents(a.take(na)).len(),
        sents(b0).len() <= d < sents(b).len(),
    ensures
        b0.len() <= na < b.len(),
{
    if b0.len() > na {
        let t = a.take(na + 1);
        assert(t.drop_last() =~= a.take(na));
        assert(t.last() == a[na]);
        assert(t.is_prefix_of(b0)) by {
            assert(b0.take(t.len() as int) =~= t) by {
                assert(a.take(b0.len() as int) =~= b0);
            }
        }
        lemma_sents_in(t, b0);
    }
    if b.len() <= na {
        assert(b.is_prefix_of(a.take(na))) by {
            assert(a.take(na).take(b.len() as int) =~= b) by {
                assert(a.take(b.len() as int) =~= b);
            }
        }
        lemma_sents_in(b, a.take(na));
    }
}

/// The datagram is the first with a close, one of choice.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_choice(h: Seq<Ev>, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, na: int, d: int, app: bool, code: u64)
    requires
        close_sent_at(h, a, na, d, app, code),
        b.is_prefix_of(a),
        na < b.len(),
        sent_log(q) == sents(b),
        d < sents(b).len(),
    ensures
        first_choice(q.h3s.conn, d, app, code),
{
    let ps = a[na]->Sent_ps;
    lemma_late_dgram(h, a, na, d);
    lemma_sents_in(b, a);
    assert(sents(a).take(sents(b).len() as int)[d] == sents(a)[d]);
    let out = q.h3s.conn.v_out_log();
    assert(sent_log(q)[d] == out[d].packets);
    assert(out[d].packets == ps);
    let t = a.take(na + 1);
    assert(t.drop_last() =~= a.take(na));
    assert(t.last() == a[na]);
    assert(last_close(frames_of(0, arbitrary(), ps)) == Some((app, code)));
    assert forall|v: int| 0 <= v < d implies !closes_it(#[trigger] out[v]) by {
        if closes_it(out[v]) {
            let p = a.take(na);
            assert(p.is_prefix_of(a)) by {
                assert(a.take(p.len() as int) =~= p);
            }
            lemma_sents_in(p, a);
            assert(sents(a).take(sents(p).len() as int)[v] == sents(p)[v]);
            assert(sents(a).take(sents(b).len() as int)[v] == sents(a)[v]);
            assert(sent_log(q)[v] == out[v].packets);
            lemma_close_sent(h, p, v);
        }
    }
    assert(first_choice(q.h3s.conn, d, app, code)) by {
        reveal(first_choice);
    }
}

/// `late_at`'s close, in the run's acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_in_run(h: Seq<Ev>, a: Seq<Act>, e: Seq<Act>, n: int) -> (r: (int, int, bool, u64))
    requires
        strip(a) == strip(e),
        starts(a) && starts(e),
        0 <= n < e.len() && e[n] is Sent,
        closed_by_us(h, e.take(n)) is None,
        closed_by_us(h, e.take(n + 1)) matches Some(x) && by_choice(x.0, x.1),
    ensures
        close_sent_at(h, a, r.0, r.1, r.2, r.3),
        time_of(h, a.take(r.0)) == time_of(h, e.take(n + 1)),
{
    let na = lemma_place(a, e, n);
    let (p, q) = (a.take(na), e.take(n));
    lemma_blind_closed(h, p);
    lemma_blind_closed(h, q);
    let (s, t) = (a.take(na + 1), e.take(n + 1));
    assert(s.drop_last() =~= p && t.drop_last() =~= q);
    assert(s.last() == a[na] && t.last() == e[n]);
    assert(a[na] == e[n]);
    lemma_starts_take(a, na);
    lemma_starts_take(e, n);
    lemma_blind(h, p);
    lemma_blind(h, q);
    let x = closed_by_us(h, t)->Some_0;
    (na, sents(p).len() as int, x.0, x.1)
}

/// The unit that ended the connection, one that was there, and the last thing the connection did while open.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, va: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        ({
            let a = led_of(run, units, i).0.ls[j].acts;
            &&& 0 <= va < a.len() && a[va] is Sent && live_act(a[va]) && !works_on(a, va + 1)
            &&& forall|t: int| va < t < a.len() ==> !heard_act(#[trigger] a[t])
        }),
    ensures
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
{
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    if !run[m].slots.contains_key(c) {
        lemma_late_born(h, cfg, run, units, m, i, c, va);
        assert(false);
    }
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(last_word(a, va, led_of(run, units, m).0.ls[j].acts.len()));
    m
}

/// ... and what it was before, and the lives then.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, va: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
    ensures
        late_end_unit(run, units, m, i, c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
{
    lemma_ender_who(h, cfg, run, units, m, i, c, va, j);
    lemma_late_world(h, cfg, run, units, m, c, j);
    lemma_late_world(h, cfg, run, units, m + 1, c, j);
    assert(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open);
    assert(run[m + 1].slots.contains_key(c) && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open));
    lemma_late_heard_end(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c));
    lemma_late_stays(run, m, i, c);
    lemma_late_set(run, units, m, i, c);
}

pub(crate) proof fn lemma_late_stays(run: Seq<SpecServer>, m: int, i: int, c: ConnId)
    requires
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
    ensures
        stays(run, c, m, i),
{
    assert forall|v: int| m <= v <= i implies (#[trigger] run[v]).slots.contains_key(c) by {
        if v > m {
            assert(stays(run, c, m + 1, i));
        }
    }
}

pub(crate) proof fn lemma_late_set(run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        0 <= m < i && i < units.len() && stays(run, c, m, i),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        quictls::api_spec::qs_gone::timer_told(run[m].slots[c].q),
        conn_ld_ok(run[m].slots[c].q.h3s.conn),
        undisturbed(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
    ensures
        late_end_unit(run, units, m, i, c),
{
    reveal(late_end_unit);
}

pub(crate) proof fn lemma_late_heard_end(p: SpecQuicServer, q: SpecQuicServer, now: u64, timed: bool)
    requires
        unit_ended(p, q, now, timed),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        quictls::api_spec::qs_gone::timer_told(p),
        conn_ld_ok(p.h3s.conn),
        undisturbed(p.h3s.conn, q.h3s.conn),
{
    reveal(unit_ended);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_world(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        0 <= j < led_of(run, units, k).0.ls.len(),
{
    lemma_led_heard(h, cfg, run, units, k);
    reveal(world_ok);
}

/// A connection that was never there when it ended sent nothing.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && live_act(a[v]) && a[v] is Sent
        }),
    ensures
        false,
{
    let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
    let ss = lemma_born_shut(h, cfg, run, units, m, i, c, v);
    let log = run[m + 1].slots[c].q.log;
    lemma_mute_first(log, run[m].hist.len() as int, draw_ix(run[m].hist), ss, a, v);
}

/// What the run has at the unit `m` that ended the connection, to the client's address `x`: the slot counts what the acts `f` of then say, the
/// whole acts `e` at the drop go on from them by nothing that changes how long it is kept, or what TLS was told.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, va: int, v: int, n: int, x: Addr) -> (f: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        !moved_about(h, ts[j]),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        ({
            let e = ls[j].acts.drop_last();
            &&& 0 <= v < n < e.len() && e[v] is Sent && live_act(e[v]) && !works_on(e, v + 1)
            &&& forall|t: int| v < t < e.len() ==> !heard_act(#[trigger] e[t])
        }),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
    ensures
        counts_seen(h, cfg, ls[j], f, run[m].slots[c], run[m].last_now, x),
        tls(h, cfg, ls[j], f) == tls(h, cfg, ls[j], ls[j].acts.drop_last().take(v)),
        kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(n + 1), false) == kept_for(h, cfg, ls[j], f, false),
        time_of(h, ls[j].acts.drop_last()) == run[i].last_now,
{
    let z = ls[j];
    let e = z.acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    let f = whole_of(run, units, m)[j];
    let g = whole_of(run, units, m + 1)[j];
    let n_u = units.len() as int;
    // the client's address, at both views
    lemma_stayed_at(h, cfg, run, units, ls, m, n_u, j, x);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, n_u, j, x);
    let led1 = led_of(run, units, m + 1).0.ls[j].acts;
    assert(homebody(h, led1, x)) by {
        reveal(stayed);
    }
    assert(!crate::gone_pn::numbers_out(h, ts[j].acts.drop_last())) by {
        lemma_why_blind(h, ts[j].acts.drop_last(), z.acts.drop_last(), 0);
    }
    assert(crate::gone_pn::few(h, ts[j].acts.drop_last())) by {
        reveal(crate::gone_pn::few);
    }
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, z.acts);
    assert(g.len() < z.acts.len() && e.take(g.len() as int) == g && !works_on(e, g.len() as int));
    lemma_before(h, z, x);
    lemma_late_new(h, cfg, run, units, m, i, c, va, j);
    lemma_late_grow(h, cfg, run, units, m, j);
    assert(homebody(h, g, x)) by {
        assert(g.is_prefix_of(e));
        lemma_home_take(h, g, e, x);
    }
    lemma_home_take(h, f, g, x);
    lemma_ender_like(h, cfg, run, units, z, m, i, c, va, x, j, f, g);
    assert(v < g.len()) by {
        if g.len() <= v {
            assert(works_on(e, g.len() as int));
        }
    }
    lemma_late_same(h, cfg, z, e, v, n, g.len() as int, x);
    assert(kept_for(h, cfg, z, g, false) == kept_for(h, cfg, z, f, false)) by {
        reveal(said_like);
    }
    lemma_late_tls(h, cfg, z, e, f, g, v);
    lemma_ender_read(h, cfg, run, units, ls, m, c, x, j, f);
    f
}

/// The whole acts of a life go on, unit after unit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        whole_of(run, units, m)[j].is_prefix_of(whole_of(run, units, m + 1)[j]),
{
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, m, m + 1);
    assert(j < whole_of(run, units, m).len()) by {
        reveal(wholes);
    }
}

/// What the unit that ended it wrote past the whole acts of before calls TLS no more, a transmit woven with its polls or not.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= m < units.len(),
    ensures
        ({
            let (f, g) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            &&& f.is_prefix_of(g)
            &&& forall|t: int| f.len() <= t < g.len() ==> !((#[trigger] g[t]) is Tls)
        }),
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    assert(run[m + 1].slots.contains_key(c));
    assert(led_of(run, units, m).0.ls[j].acts.len() > 0) by {
        lemma_idled(h, cfg, run, units, m);
        reveal(idled_at);
    }
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    if crate::judged_run::ends_here(old, u, new, w1, j) {
        lemma_late_woven(h, cfg, run, units, m, j, xs);
    } else {
        crate::gone_late::lemma_put_slight(f, xs);
    }
}

/// ... woven with its polls: their acts call TLS no more either.
#[verifier::spinoff_prover]
proof fn lemma_late_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        xs == led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int),
        forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t]),
    ensures
        ({
            let (f, g) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            &&& f.is_prefix_of(g)
            &&& forall|t: int| f.len() <= t < g.len() ==> !((#[trigger] g[t]) is Tls)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    let d = crate::wrote::leader(w1, j);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, m);
    crate::judged_run::lemma_ends_shape(h, old, u, new, w, w1, whole_of(run, units, m), j);
    let o = old.slots[d].q.h3s.conn.ld.steps.len() as int;
    let r = crate::woven::end_ld(old, u->Transmit_now, new, d);
    let q = |y: Act| !(y is Tls);
    assert(crate::home_full::puts_all(xs, q)) by {
        reveal(crate::home_full::puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(slight(xs[i]));
        }
    }
    crate::judged_run::lemma_polls_woven(r, new.slots[d].addrs, o, f, xs, q);
    let g = whole_of(run, units, m + 1)[j];
    reveal(crate::home_full::goes_on);
    assert forall|t: int| f.len() <= t < g.len() implies !((#[trigger] g[t]) is Tls) by {
        assert(q(g[t]));
    }
}

/// TLS was told nothing after act `v`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_tls(h: Seq<Ev>, cfg: SpecConfig, z: Life, e: Seq<Act>, f: Seq<Act>, g: Seq<Act>, v: int)
    requires
        0 <= v < g.len() <= e.len(),
        e.take(g.len() as int) == g,
        f.is_prefix_of(g),
        forall|t: int| f.len() <= t < g.len() ==> !((#[trigger] g[t]) is Tls),
        e[v] is Sent,
        forall|t: int| v < t < e.len() ==> !heard_act(#[trigger] e[t]),
    ensures
        tls(h, cfg, z, f) == tls(h, cfg, z, e.take(v)),
{
    assert forall|t: int| v <= t < g.len() implies !((#[trigger] g[t]) is Tls) by {
        assert(g[t] == e[t]);
        if t > v {
            assert(!heard_act(e[t]));
        }
    }
    lemma_tls_still(h, cfg, z, g, f.len() as int, g.len() as int);
    lemma_tls_still(h, cfg, z, g, v, g.len() as int);
    assert(g.take(g.len() as int) =~= g);
    assert(g.take(f.len() as int) =~= f);
    assert(g.take(v) =~= e.take(v));
}

/// Why a Closed connection that was to be kept till `d` is Closed: the time came, or its acts say what else ended it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, a: Seq<Act>, d: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(d), None), run[i].slots[c].q.h3s.conn),
    ensures
        ({
            ||| d <= run[i].last_now
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let x = since_to(run, units, i, c, Some(d), None);
    let q = run[i].slots[c].q.h3s.conn;
    assert(kept_till(run[i].hist, run[i].last_now, x, q, d)) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_view_told(h, cfg, run, units, i, c);
    lemma_logs_as(h, run[i], led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]], run[i].slots[c].q);
    if spent_all(q.out_log) {
        assert(sents(a) == q.out_log.map_values(|l: SpecOutDatagram| l.packets)) by {
            reveal(logs_as);
            lemma_unfold_v_out_log(q);
        }
        lemma_spent_acts(h, a, q.out_log);
    } else if x.timed {
        let k = choose|k: int| 0 <= k < i && stays(run, c, k, i) && #[trigger] times_out(run[k], units[k], run[k + 1], c);
        if !timed_slot(run, units, k, i, c) {
            lemma_ever_told(h, cfg, run, units, ls, k, i, c);
        }
    }
}

/// What the unit that ended the connection gives of its life. Opaque: these lemmas are near their limit.
#[verifier::opaque]
pub open spec fn then_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, f: Seq<Act>, m: int, i: int, c: ConnId, v: int, n: int, x: Addr) -> bool {
    let e = z.acts.drop_last();
    &&& late_end_unit(run, units, m, i, c)
    &&& counts_seen(h, cfg, z, f, run[m].slots[c], run[m].last_now, x)
    &&& their_mad(tls(h, cfg, z, f).1) != 25_000
    &&& kept_for(h, cfg, z, e.take(n + 1), false) == kept_for(h, cfg, z, f, false)
    &&& time_of(h, e) == run[i].last_now
}

/// The connection is kept, at view `i`, till a time not yet come.
#[verifier::opaque]
pub open spec fn long_kept(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    exists|d: int| d > run[i].last_now && #[trigger] state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(d), None), run[i].slots[c].q.h3s.conn)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int) -> (r: (int, Seq<Act>))
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
    ensures
        then_given(h, cfg, run, units, ls[j], r.1, r.0, i, c, v, n, x),
{
    hide(run_ok);
    reveal(crate::gone_lift::lift_from);
    let z = ls[j];
    let e = z.acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(a == ts[j].acts.drop_last());
    assert(strip(a) == strip(e) && starts(a) && starts(e));
    assert(run_told(h, cfg, run, units, ts));
    assert(explained(h, cfg, run, units) && server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
        reveal(explained);
    }
    let va = lemma_spoke_blind(a, e, v);
    let m = lemma_late_ends(h, cfg, run, units, i, c, j, va);
    lemma_late_ended(h, cfg, run, units, i, c, j, va, m);
    assert(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(late_end_unit);
    }
    let f = lemma_late_then(h, cfg, run, units, ts, ls, m, i, c, j, va, v, n, x);
    assert(then_given(h, cfg, run, units, z, f, m, i, c, v, n, x)) by {
        reveal(then_given);
    }
    (m, f)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_kept_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
    ensures
        long_kept(run, units, i, c),
{
    let (m, f) = lemma_late_given(h, cfg, run, units, ts, ls, j, x, i, c, v, n);
    lemma_late_long_from(h, cfg, run, units, ts, ls, j, x, i, c, v, n, m, f);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_long_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int, m: int, f: Seq<Act>)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
        then_given(h, cfg, run, units, ls[j], f, m, i, c, v, n, x),
    ensures
        long_kept(run, units, i, c),
{
    reveal(crate::gone_lift::lift_from);
    reveal(then_given);
    let z = ls[j];
    let e = z.acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(a == ts[j].acts.drop_last());
    assert(strip(a) == strip(e) && starts(a) && starts(e));
    assert(run_told(h, cfg, run, units, ts));
    assert(explained(h, cfg, run, units) && server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
        reveal(explained);
    }
    let (na, d, app, code) = lemma_late_in_run(h, a, e, n);
    let k = lemma_late_found(h, cfg, run, units, ts, i, c, j, na, d, app, code);
    reveal(sends_in);
    reveal(logged_by);
    let s = lemma_late_long(h, cfg, run, units, z, f, m, i, k, c, d, app, code, x);
    let till = late_end(run, k, s);
    assert(till > run[i].last_now);
    assert(long_kept(run, units, i, c)) by {
        reveal(long_kept);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_waits(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
    ensures
        exists|w: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), w),
{
    lemma_late_kept_on(h, cfg, run, units, ts, ls, j, x, i, c, v, n);
    lemma_late_timed_out(h, cfg, run, units, ts, ls, j, x, i, c, v, n);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_timed_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
        long_kept(run, units, i, c),
    ensures
        exists|w: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), w),
{
    reveal(crate::gone_lift::lift_from);
    reveal(long_kept);
    let e = ls[j].acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(a == ts[j].acts.drop_last());
    assert(run_told(h, cfg, run, units, ts));
    let till = choose|d: int| d > run[i].last_now && #[trigger] state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(d), None), run[i].slots[c].q.h3s.conn);
    lemma_why_blind(h, a, e, 0);
    lemma_late_why(h, cfg, run, units, ts, i, c, a, till);
    assert(!(exists|g: PacketKind| #[trigger] count_of(pkts(h, a), g) >= spent_count(g)));
    assert(!asked_ever(h, a));
    let w = choose|w: int| #[trigger] timed_slot(run, units, w, i, c);
    crate::gone_first::lemma_took_timed(h, cfg, run, units, ts, ls, j, x, i, c, w);
}

/// The connection was kept from the close for as long as the acts say, or its wait for the client had run out.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_late_life(h: Seq<Ev>, cfg: SpecConfig, z: Life, v: int, n: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, z),
        one_address(h, z, x),
        z.acts.len() > 1,
        late_at(h, cfg, z, z.acts.drop_last(), v, n),
        time_of(h, z.acts.drop_last().take(n + 1)) + kept_for(h, cfg, z, z.acts.drop_last().take(n + 1), false) > time_of(h, z.acts.drop_last())
            ==> exists|w: int| #[trigger] waited_at(h, cfg, z, z.acts.drop_last(), w),
    ensures
        gone_ok(h, cfg, z, z.acts.drop_last()),
{
    let e = z.acts.drop_last();
    if time_of(h, e.take(n + 1)) + kept_for(h, cfg, z, e.take(n + 1), false) <= time_of(h, e) {
        lemma_late_ran(h, cfg, z, e, n);
    } else {
        let w = choose|w: int| #[trigger] waited_at(h, cfg, z, e, w);
        lemma_late_waited(h, cfg, z, v, w, x);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_gone_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_late(h, cfg, ls[j], ls[j].acts.drop_last()),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::moves::lemma_run_len(h, cfg, run, units);
    let z = ls[j];
    let e = z.acts.drop_last();
    let (v, n) = choose|v: int, n: int| #[trigger] late_at(h, cfg, z, e, v, n);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    if time_of(h, e.take(n + 1)) + kept_for(h, cfg, z, e.take(n + 1), false) > time_of(h, e) {
        lemma_late_waits(h, cfg, run, units, ts, ls, j, x, i, c, v, n);
    }
    lemma_late_life(h, cfg, z, v, n, x);
}

} // verus!
