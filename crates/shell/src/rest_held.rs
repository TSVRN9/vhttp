//! E, of a wait that the connection outlived: of what RFC 9000 §13.3 has sent until it is acknowledged, nothing is owed (`none_owed`).
//! The poll before the wait found nothing to send, so while the acts have room for a full datagram quic has nothing pending
//! (`home_owed::lemma_home_owed`), and what is not pending is in a packet in flight or was acknowledged (`home_held`).
use vstd::prelude::*;

use crate::cut_run::*;
use crate::decided::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_pto::*;
use crate::home_rtt::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::used::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{sp, MAX_RECORDS};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::waiting;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::flushed::{moves_one, poll_goes_on, polls_end, spent_at, work_ends, work_served};
use crate::home_owed::*;
use crate::home_held::*;
use crate::home_streams::*;
use crate::home_sent::*;
use crate::resting::*;
use crate::home_begun::{begun_as, lemma_begun, settled_in};

verus! {

/// While the handshake is complete and a full datagram may go, the table of packets sent holding a place: no HANDSHAKE_DONE is
/// owed (RFC 9001 §4.1.2). And while it holds one below `N_DATA` (`may_go`): no RETIRE_CONNECTION_ID and no STOP_SENDING, and by a
/// server whose configuration lets a client speak HTTP/3 no credit, for the connection or a stream.
#[verifier::opaque]
pub open spec fn none_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& hs_complete(h, cfg, l, a) ==> settled_in(h, cfg, l, a)
    &&& may_go(h, cfg, l, a) ==> crate::home_crypto::hs_crypto_quiet(h, cfg, l, a)
    &&& hs_complete(h, cfg, l, a) && may_fly(h, cfg, l, a) && tracked(h, cfg, l, a) < MAX_RECORDS && !spent(h, cfg, l, a) ==> !owes_done(h, cfg, l, a)
    &&& hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a) ==> {
        &&& forall|seq: u64| !#[trigger] owes_retire(h, cfg, a, seq)
        &&& streams_quiet(h, cfg, a)
        &&& bytes_quiet(h, a)
        &&& ends_quiet(h, l, a)
        &&& crate::home_new::news_quiet(h, cfg, l, a)
        &&& crate::home_reset::cuts_quiet(h, a)
        &&& crate::home_replies::replies_quiet(h, cfg, l, a)
        &&& crate::home_over::opens_quiet(h, cfg, l, a)
    }
}

/// The polls before unit `k`, itself no transmit and no call of the shell's own, ended before it.
pub proof fn lemma_cut_polls(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run.len() == units.len() + 1,
        0 <= k < units.len(),
        !(units[k] is Transmit) && !(units[k] is Slot),
        polls_end(run, units, 0, units.len() as int),
    ensures
        polls_end(cut(run, units, k).0, cut(run, units, k).1, 0, k),
{
    reveal(polls_end);
    let (r2, u2) = cut(run, units, k);
    assert forall|i: int| 0 <= i < k implies #[trigger] poll_goes_on(r2, u2, i, k) by {
        assert(poll_goes_on(run, units, i, units.len() as int));
        if let Unit::Transmit { slot: c, .. } = units[i] {
            if spent_at(run, units, i, c) {
                assert(spent_at(r2, u2, i, c));
            }
        }
    }
    assert forall|i: int| 0 <= i < k implies #[trigger] work_ends(r2, u2, i, k) by {
        assert(work_ends(run, units, i, units.len() as int));
        if moves_one(u2[i]) {
            let (c, e) = choose|c: ConnId, e: int| #[trigger] work_served(run, units, i, units.len() as int, c, e);
            // unit `k` is not among the calls after step `i`
            assert(e <= k + 1) by {
                if e - 1 > k {
                    assert(units[k] == (Unit::Slot { c }));
                }
            }
            assert(r2.subrange(i + 1, e) =~= run.subrange(i + 1, e));
            assert forall|j: int| i < j < e - 1 implies #[trigger] u2[j] == (Unit::Slot { c }) by {
                assert(units[j] == Unit::Slot { c });
            }
            assert(work_served(r2, u2, i, k, c, e));
        }
    }
}

/// By the history as it was at the wait of unit `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_held_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        outs_as(led_of(run, units, k).0, ls),
        begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        fed(cfg, run[k].slots[c].q),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::never_out::never_excluded(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
    ensures
        none_owed(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    lemma_run_len(h, cfg, run, units);
    lemma_cut_polls(run, units, k);
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_flushed);
    }
    crate::settled::lemma_flushed_counted(run[k], c);
    lemma_done_at(q, run[k], c);
    assert(!quic::h3_server_api::h3s_flush_due(q.h3s) && !quic::h3_server_api::h3s_req_due(q.h3s)) by {
        reveal(crate::settled::slot_flushed);
        reveal(crate::units::work_due);
    }
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    assert(quictls::rested::pumped(q.h3s)) by {
        reveal(fed);
        reveal(idle);
    }
    lemma_begun(g, cfg, ls, r2, u2, k, c, x);
    reveal(none_owed);
    if may_go(g, cfg, l, a) {
        crate::home_crypto::lemma_empty_free(q.h3s.conn.ld.now_state().v);
        crate::home_crypto::lemma_hs_quiet(g, cfg, ls, r2, u2, k, c, x);
    }
    if hs_complete(g, cfg, l, a) && may_fly(g, cfg, l, a) && tracked(g, cfg, l, a) < MAX_RECORDS && !spent(g, cfg, l, a) {
        assert(quic::api_spec::conn_paths::tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)) by {
            reveal(fed);
        }
        lemma_home_owed(g, cfg, ls, r2, u2, k, c, x);
        lemma_done_kept(g, cfg, ls, r2, u2, k, c, x);
    }
    if hs_complete(g, cfg, l, a) && may_go(g, cfg, l, a) && !spent(g, cfg, l, a) {
        assert(quic::api_spec::conn_paths::tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)) by {
            reveal(fed);
        }
        lemma_home_owed(g, cfg, ls, r2, u2, k, c, x);
        assert forall|seq: u64| !#[trigger] owes_retire(g, cfg, a, seq) by {
            crate::home_retires::lemma_retires_kept(g, cfg, ls, r2, u2, k, c, x, seq);
        }
        lemma_streams_quiet(g, cfg, ls, r2, u2, k, c, x);
        lemma_bytes_quiet(g, cfg, ls, r2, u2, k, c, x);
        lemma_ends_quiet(g, cfg, ls, r2, u2, k, c, x);
        crate::home_new::lemma_news_quiet(g, cfg, ls, r2, u2, k, c, x);
        crate::home_reset::lemma_cuts_quiet(g, cfg, ls, r2, u2, k, c, x);
        crate::no_reply_lost::lemma_replies_flushed(h, cfg, run, units, k, c);
        crate::home_replies::lemma_cut_replies(cfg, run, units, r2, u2, k, c);
        crate::home_replies::lemma_replies_quiet(g, cfg, ls, r2, u2, k, c, x);
        crate::home_over::lemma_opens_quiet(g, cfg, ls, r2, u2, k, c, x);
    }
}

/// The part of `none_owed` that rests on recovery's queue being empty, not on the work left: what was sent once is out.
#[verifier::opaque]
pub open spec fn none_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& may_go(h, cfg, l, a) ==> crate::home_crypto::hs_crypto_quiet(h, cfg, l, a)
    &&& hs_complete(h, cfg, l, a) && may_fly(h, cfg, l, a) && tracked(h, cfg, l, a) < MAX_RECORDS && !spent(h, cfg, l, a) ==> !owes_done(h, cfg, l, a)
    &&& hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a) ==> {
        &&& forall|seq: u64| !#[trigger] owes_retire(h, cfg, a, seq)
        &&& forall|id: u64| !#[trigger] owes_stop(h, a, id)
        &&& bytes_quiet(h, a)
        &&& crate::home_reset::cuts_quiet(h, a)
    }
}

/// By the history as it was at clock read `k`, of a connection with work left or not.
#[verifier::spinoff_prover]
pub proof fn lemma_again_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        none_again(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        crate::id_quiet::id_still(run[k].slots[c].q, run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    lemma_run_len(h, cfg, run, units);
    lemma_cut_polls(run, units, k);
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    lemma_done_at(q, run[k], c);
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    reveal(none_again);
    reveal(crate::id_quiet::id_still);
    if may_go(g, cfg, l, a) {
        crate::home_crypto::lemma_empty_free(q.h3s.conn.ld.now_state().v);
        crate::home_crypto::lemma_hs_quiet(g, cfg, ls, r2, u2, k, c, x);
    }
    if hs_complete(g, cfg, l, a) && may_fly(g, cfg, l, a) && tracked(g, cfg, l, a) < MAX_RECORDS && !spent(g, cfg, l, a) {
        lemma_home_owed(g, cfg, ls, r2, u2, k, c, x);
        lemma_done_kept(g, cfg, ls, r2, u2, k, c, x);
    }
    if hs_complete(g, cfg, l, a) && may_go(g, cfg, l, a) && !spent(g, cfg, l, a) {
        assert(quic::api_spec::conn_paths::tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)) by {
            reveal(fed);
        }
        lemma_home_owed(g, cfg, ls, r2, u2, k, c, x);
        assert forall|seq: u64| !#[trigger] owes_retire(g, cfg, a, seq) by {
            crate::home_retires::lemma_retires_kept(g, cfg, ls, r2, u2, k, c, x, seq);
        }
        assert forall|id: u64| !#[trigger] owes_stop(g, a, id) by {
            lemma_stops_kept(g, cfg, ls, r2, u2, k, c, x, id);
        }
        lemma_bytes_quiet(g, cfg, ls, r2, u2, k, c, x);
        crate::home_reset::lemma_cuts_quiet(g, cfg, ls, r2, u2, k, c, x);
        if !quic::api_spec::conn_paths::v_wants_id(q.h3s.conn) {
            crate::home_road::lemma_view_phase(g, cfg, ls, r2, u2, k, c, x);
            assert(q.tls.hs.phase is Complete && q.h3s.conn.cids.local_cids.pending_spec().len() == 0) by {
                quic::api_spec::conn_vocab::unfold::lemma_unfold_v_owed_clear(q.h3s.conn);
                crate::home_road::lemma_slot_inv(q);
                quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(q.h3s.conn, quic::payload::PacketKind::OneRtt);
                reveal(quic::cid::cids_clear);
            }
            crate::id_quiet::lemma_unwanted(g, cfg, ls, r2, u2, k, c);
        }
    }
}

pub proof fn lemma_done_at(q: SpecQuicServer, s: SpecServer, c: ConnId)
    requires
        crate::settled::slot_counted(s, c),
        s.slots.contains_key(c) && s.slots[c].q == q,
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        slot_done(q),
        q.h3s.conn.v_crypto_out(),
        q.h3s.conn.rs == Some(q.h3s.conn.ld.now_state().v),
        q.h3s.conn.v_probes_out(),
        crate::settled::hs_numbers_left(q.h3s.conn),
{
    reveal(crate::settled::slot_counted);
    reveal(crate::settled::slot_sent);
    reveal(crate::settled::owes_none);
    assert(crate::settled::owes_none(q));
}

} // verus!
