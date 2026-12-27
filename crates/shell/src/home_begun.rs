//! What a connection whose handshake is complete has done by any wait: HTTP/3 opened its control stream and wrote its SETTINGS there
//! (RFC 9114 §6.2.1); and the one address of a client that stayed is validated, so no challenge is owed (RFC 9000 §9.3).
#![allow(unused_imports)]
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;


use crate::home_rtt::*;
use crate::tally::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_calm_count, lemma_paired_count, paired, ptos, some_early, some_taken};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::timed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::{gone_by, gone_told, hs_got};

use quic::api::ld_timer::LdEnv;
use crate::amps::*;
use crate::credit::bare;
use crate::home_fired::*;
use crate::home_pto::{lemma_seen_all, lemma_view_in, seen_all};
use crate::home_probe::*;
use crate::home_tally::*;
use crate::numbers::{lemma_acts_nums, lemma_count_nums, lemma_log_nums};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{answers as answers_to, backed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::road::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_is, got_pkts};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::rx_told;

use crate::decided::decided;
use crate::home_road::*;
use crate::home_used::*;
#[cfg(verus_keep_ghost)]
use crate::home_full::stands_met;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{bl_count, rec_has_backlog, rec_inv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_flying_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
#[cfg(verus_keep_ghost)]
use quic::rec_link::store_link;

use crate::acked_run::lemma_step_got;
use crate::home_owed::*;
use quic::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_held::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, flying};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::same_packet;
#[cfg(verus_keep_ghost)]
use quic::rec_frames::{desc_spec, descs};

use crate::home_held::*;
use crate::strip::*;

use crate::home_frames::*;
use quic::api_spec::conn_marks::*;
use quic::api_spec::ld_set::*;
use quic::rfc_cids::*;

use crate::cut_run::*;
use crate::h3_run::*;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
use crate::home_retires::lemma_out_kept;
use crate::resting::lemma_cut_home;
use crate::slept::*;
use crate::used::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::tp_rest;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::conn_rx_run;
#[cfg(verus_keep_ghost)]
use quic::h3s_credit::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_close::{data_limit, got, stream_limit};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, frame_stream_id, rst_in};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::{got_frames, streams_took_log};

use crate::home_streams::*;
use crate::home_retires::lemma_stays_kept;
#[cfg(verus_keep_ghost)]
use quic::h3s_sent::*;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_flush_due;
#[cfg(verus_keep_ghost)]
use quic::conn::sent_frames;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use h3::conn::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::response_wire;
use crate::owed::{known, lemma_life_on, lemma_slot_known, lemma_step_known};

use crate::home_sent::*;


verus! {

/// The control stream of `l` is written.
pub open spec fn control_begun(l: Life) -> bool {
    l.out.contains_key(3) && l.out[3].len() > 0 && control_ok(l.out[3])
}

/// So it is of the lives `ls` where `w`'s had one.
pub open spec fn begun_as(w: World, ls: Seq<Life>) -> bool {
    w.ls.len() <= ls.len() && forall|j: int| 0 <= j < w.ls.len() && (#[trigger] w.ls[j]).out.contains_key(3) ==> control_begun(ls[j])
}

/// What was there at a view stays.
#[verifier::spinoff_prover]
pub proof fn lemma_begun_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        begun_as(led_of(run, units, m).0, ls),
    ensures
        begun_as(led_of(run, units, k).0, ls),
    decreases m - k,
{
    hide(server_ok_run);
    if k < m {
        let (w, g) = (led_of(run, units, m - 1).0, led_of(run, units, m).0);
        lemma_step_known(h, cfg, run, units, m - 1);
        assert forall|j: int| 0 <= j < w.ls.len() && (#[trigger] w.ls[j]).out.contains_key(3) implies control_begun(ls[j]) by {
            assert(life_grows(w.ls[j], g.ls[j]));
            assert(g.ls[j].out.contains_key(3));
        }
        lemma_begun_at(h, cfg, run, units, ls, k, m - 1);
    }
}

/// Of a connection whose HTTP/3 runs.
proof fn lemma_control_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
        q.h3s.started,
    ensures
        l.out.contains_key(3),
{
    reveal(known);
    lemma_out_of(q);
    reveal(crate::h3_run::held);
    lemma_conn_own(cfg, q.h3s);
    reveal(conn_own_ok);
}

/// At a wait: the control stream is written, and the path the client is on is validated.
#[verifier::spinoff_prover]
pub proof fn lemma_begun(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        fed(cfg, run[k].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            hs_complete(h, cfg, ls[j], whole_of(run, units, k)[j]) ==> settled_in(h, cfg, ls[j], whole_of(run, units, k)[j])
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let (j, q) = (w.who[c], s.slots[c].q);
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    if hs_complete(h, cfg, l, a) {
        lemma_view_in(h, cfg, run, units, k);
        assert(s.slots.contains_key(c)) by {
            assert(w.who.dom().contains(c));
        }
        lemma_slot_known(h, cfg, run, units, k, c);
        assert(q.h3s.started) by {
            reveal(fed);
            reveal(idle);
            reveal(crate::dropped::slot_sound);
            quictls::rested::lemma_runs(q);
        }
        lemma_control_out(s.hist, s.cfg, w.ls[j], q);
        assert(control_begun(l));
        lemma_wholes_upto(h, cfg, run, units, k, k);
        assert(strip(a) == strip(w.ls[j].acts)) by {
            reveal(wholes);
        }
        assert(hs_got(q.log)) by {
            reveal(view_good);
            lemma_log_got(h, cfg, s, w, whole_of(run, units, k), c);
        }
        lemma_seen_all(h, cfg, ls, run, units, k, c, x);
        assert(homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)) by {
            reveal(seen_all);
            reveal(stands);
        }
        assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
            reveal(known);
        }
        crate::home_tally::lemma_hs_told(s.hist, s.cfg.chains, w.ls[j], q.log, a);
        crate::home::lemma_home_valid(h, a, x, x);
        lemma_stays_put(h, cfg, l, a, x);
        assert(unanswered(h, a)) by {
            crate::home::lemma_home_since(h, a, x, x);
            reveal(unanswered);
        }
        reveal(settled_in);
    }
}

/// The client answered no challenge.
#[verifier::opaque]
pub open spec fn unanswered(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is PathResponse)
}

/// So there is no second validation to make.
#[verifier::spinoff_prover]
proof fn lemma_none_wide(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        unanswered(h, a),
    ensures
        !owes_wide(h, cfg, l, a, x),
{
    hide(challenge_out);
    hide(frames_in);
    reveal(owes_wide);
    if owes_wide(h, cfg, l, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, true);
        let fs = frames_of(0, x, a[n]->Sent_ps);
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]).f matches SpecFrame::PathChallenge(d) && (times_in(frames_in(h, a), SpecFrame::PathResponse(
            d,
        )) > 0));
        let j = crate::client_reset::lemma_times_in(frames_in(h, a), SpecFrame::PathResponse(fs[i].f->PathChallenge_0));
        reveal(unanswered);
        assert(frames_in(h, a)[j].f is PathResponse);
    }
}

/// The control stream is written, and the client's one address, validated, is where the connection was all along; it answered no challenge.
#[verifier::opaque]
pub open spec fn settled_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& control_begun(l)
    &&& forall|k: PacketKind| !(k is OneRtt) ==> #[trigger] discarded(h, cfg, l, a, k)
    &&& validated(h, a, current_path(h, cfg, l, a)) && unanswered(h, a)
    &&& forall|m: int, y: Addr| !#[trigger] left_by(h, cfg, l, a, m, y)
}

/// The client never moved.
proof fn lemma_stays_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
    ensures
        current_path(h, cfg, l, a) == x,
        forall|m: int, y: Addr| !#[trigger] left_by(h, cfg, l, a, m, y),
{
    lemma_home_path(h, cfg, l, a, x);
    assert forall|m: int, y: Addr| !#[trigger] left_by(h, cfg, l, a, m, y) by {
        if 0 < m < a.len() {
            let (b, d) = (a.take(m), a.take(m + 1));
            lemma_home_take(h, b, a, x);
            lemma_home_take(h, d, a, x);
            assert(b[0] == a[0] && d[0] == a[0]);
            lemma_home_path(h, cfg, l, b, x);
            lemma_home_path(h, cfg, l, d, x);
        }
    }
}

/// So neither is owed.
pub proof fn lemma_begun_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        hs_complete(h, cfg, l, a) ==> settled_in(h, cfg, l, a),
        d is Control || d is Challenge || past_handshake(h, cfg, l, a, d),
    ensures
        !owes(h, cfg, l, a, until, d),
{
    if debt(h, cfg, l, a, until, d) {
        if let Duty::Challenge(x) = d {
            lemma_challenge_paid(h, cfg, l, a, until, x);
        } else if past_handshake(h, cfg, l, a, d) {
            lemma_crypto_paid(h, cfg, l, a, until, d);
        } else {
            lemma_control_paid(h, cfg, l, a, until);
        }
    }
}

/// TLS never writes a 1-RTT message: no NewSessionTicket goes out.
proof fn lemma_no_tickets(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        tls_messages(tls(h, cfg, l, a).1, Level::OneRtt).len() == 0,
    decreases a.len(),
{
    hide(tls::server::spec_on_crypto);
    if a.len() > 0 {
        lemma_no_tickets(h, cfg, l, a.drop_last());
        let (s, ev, stop) = tls(h, cfg, l, a.drop_last());
        if let Act::Tls { level, data, rand } = a.last() {
            if stop is None {
                let r = tls_rand(h, rand);
                tls::server::theorem_event_discipline(cfg.chains, l.tp, s, level, data, r);
                if let Ok(e) = spec_on_crypto(cfg.chains, l.tp, s, level, data, r).1 {
                    lemma_no_level(ev, e);
                }
            }
        }
    }
}

proof fn lemma_no_level(ev: Seq<SpecTlsEvent>, e: Seq<SpecTlsEvent>)
    requires
        tls_messages(ev, Level::OneRtt).len() == 0,
        forall|i: int| 0 <= i < e.len() ==> !tls::server::spec_send_level(#[trigger] e[i], Level::OneRtt),
    ensures
        tls_messages(ev + e, Level::OneRtt).len() == 0,
    decreases e.len(),
{
    if e.len() == 0 {
        assert(ev + e =~= ev);
    } else {
        assert((ev + e).drop_last() =~= ev + e.drop_last());
        assert forall|i: int| 0 <= i < e.drop_last().len() implies !tls::server::spec_send_level(#[trigger] e.drop_last()[i], Level::OneRtt) by {
            assert(e.drop_last()[i] == e[i]);
        }
        lemma_no_level(ev, e.drop_last());
        assert((ev + e).last() == e[e.len() - 1]);
    }
}

/// No CRYPTO data is owed at a level whose keys are gone, or at which TLS wrote nothing.
#[verifier::spinoff_prover]
proof fn lemma_crypto_unowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, o: nat)
    requires
        !(k is OneRtt) ==> discarded(h, cfg, l, a, k),
        tls_messages(tls(h, cfg, l, a).1, Level::OneRtt).len() == 0,
    ensures
        !owes_crypto(h, cfg, l, a, k, o),
{
    hide(discarded);
    hide(tls);
    hide(carried_by);
}

#[verifier::spinoff_prover]
proof fn lemma_crypto_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, o: nat)
    requires
        !owes_crypto(h, cfg, l, a, k, o),
    ensures
        !debt(h, cfg, l, a, until, Duty::Crypto(k, o)),
{
}

/// ... and no probe.
#[verifier::spinoff_prover]
proof fn lemma_probe_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, n: nat)
    requires
        discarded(h, cfg, l, a, k),
    ensures
        !debt(h, cfg, l, a, until, Duty::Probe(k, n)),
{
}

#[verifier::spinoff_prover]
proof fn lemma_keys_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        settled_in(h, cfg, l, a),
        !(k is OneRtt),
    ensures
        discarded(h, cfg, l, a, k),
{
    reveal(settled_in);
}

/// The keys of the handshake are gone with it, so are its CRYPTO data and its probes.
#[verifier::spinoff_prover]
proof fn lemma_crypto_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        settled_in(h, cfg, l, a),
        past_handshake(h, cfg, l, a, d),
    ensures
        !debt(h, cfg, l, a, until, d),
{
    hide(debt);
    lemma_no_tickets(h, cfg, l, a);
    match d {
        Duty::Crypto(k, o) => {
            if !(k is OneRtt) {
                lemma_keys_gone(h, cfg, l, a, k);
            }
            lemma_crypto_unowed(h, cfg, l, a, k, o);
            lemma_crypto_none(h, cfg, l, a, until, k, o);
        },
        Duty::Probe(k, n) => {
            lemma_keys_gone(h, cfg, l, a, k);
            lemma_probe_none(h, cfg, l, a, until, k, n);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_control_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a) ==> settled_in(h, cfg, l, a),
    ensures
        !debt(h, cfg, l, a, until, Duty::Control),
{
    if hs_complete(h, cfg, l, a) {
        assert(control_begun(l)) by {
            reveal(settled_in);
        }
    }
}

/// No challenge is owed to the path the client is on, or to one it left.
#[verifier::spinoff_prover]
proof fn lemma_none_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        settled_in(h, cfg, l, a),
    ensures
        !owes_challenge(h, cfg, l, a),
        !owes_left(h, cfg, l, a, x),
        unanswered(h, a),
{
    reveal(settled_in);
}

#[verifier::spinoff_prover]
proof fn lemma_challenge_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, x: Addr)
    requires
        hs_complete(h, cfg, l, a) ==> settled_in(h, cfg, l, a),
    ensures
        !debt(h, cfg, l, a, until, Duty::Challenge(x)),
{
    if hs_complete(h, cfg, l, a) {
        lemma_none_left(h, cfg, l, a, x);
        lemma_none_wide(h, cfg, l, a, x);
    }
}

} // verus!
