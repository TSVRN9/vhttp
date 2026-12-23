//! `ConnApi`'s satisfiability lemmas (design §7.3; api/conn.rs `sat_ConnApi`). A child of the vocabulary module, so
//! its proofs see the vocabulary's closed bodies, which stay closed to every other caller. Proofs only: nothing here
//! defines vocabulary. The view `z` they start from is the one `sat_ConnApi` builds from the components' own
//! constructors; `sat_base` is what those constructors' ensures give of it.
use vstd::prelude::*;

use super::super::conn_view::*;
use super::*;
use crate::api::conn::*;
use crate::api_spec::conn_api::next_timeout_ok;
use crate::api_spec::conn_step::*;
use crate::api_spec::p10a::hs_deadline;
use crate::crypto_stream::{crypto_contiguous, lemma_backlog3, CryptoStream};
use crate::datagram::plain_wf;
use crate::lifecycle::Phase;
use crate::path::fresh_path;
use crate::payload::PacketKind;
use crate::send_stream::SendStream;
use crate::handshake::local_tp_ok;
use crate::tp::{peer_tp_wf, server_tp_wf, TransportParams};
use crate::amp::AmpEv;
use crate::api::recovery::{rec_has_backlog, rec_init, rec_measure, sat_v1, sat_v1b, sat_v2, sat_v3};
use crate::conn::{conn_limits_kept, conn_peer_step, conn_hist_step, conn_peer_step_by, one_rtt_frames, write_of, conn_release_step, conn_rec_step, streams_fresh, v_rec_backlog, v_rec_measure, write_fin, conn_peer_inv};
use crate::datagram::SpecPlain;
use crate::frame::{spec_frame_type, SpecFrame};
use crate::payload::frames_received;
use crate::crypto_count::plains_crypto;
use crate::conn::{recv_counted, HsDone};
use crate::path::SpecPath;
use crate::recv_stream::{SpecRecvIn, SpecStreamEvent, StreamEvent, counted, event_views, lemma_recv_push, recv_init, rfc_recv};
use crate::stream_id::{spec_stream_kind, StreamKind};
use crate::streams::*;

verus! {

/// A fresh CRYPTO receive stream: read nothing, holds nothing, its `lemma_wf` facts.
pub open spec fn sat_crx(s: CryptoStream) -> bool {
    &&& s.base_spec() == 0
    &&& crypto_contiguous(s) == 0
    &&& s.held_spec() == 0
    &&& s.td_nodes() == 0
    &&& s.end_spec() == 0
    &&& s.base_spec() <= crypto_contiguous(s) <= s.end_spec()
    &&& forall|p: nat| #[trigger] s.received(p) ==> p < s.end_spec()
    &&& s.end_spec() > 0 ==> s.received((s.end_spec() - 1) as nat)
}

/// A fresh CRYPTO send context: nothing written, held or in its teardown slot.
pub open spec fn sat_ctx(s: SendStream) -> bool {
    &&& s.td_nodes() == 0
    &&& s.ranges_held() == 0
    &&& s.flush_point() == 0
    &&& s.all_written().len() == 0
}

/// Our parameters are those of a connection accepted after a Retry (`conn_accept_tp`).
pub open spec fn sat_tp_retry(z: SpecConn) -> bool {
    &&& z.hs.local_tp@.original_destination_connection_id is Some
    &&& z.hs.local_tp@.retry_source_connection_id == Some(z.hs.ids@.odcid)
    &&& z.hs.local_tp@.initial_source_connection_id == Some(z.hs.ids@.local_scid)
}

/// What `sat_ConnApi`'s constructors give of its view `z` (Closing, as `enter_closing` leaves a new `Lifecycle`) and
/// of `zc` (`z`, Closed by `close_silently`).
pub open spec fn sat_base(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams) -> bool {
    &&& z.now == 0
    &&& z.hs.hs_dl == hs_deadline(0)
    &&& z.crypto.tls_left == crate::send_stream::CRYPTO_SEND_CAP
    &&& z.hs.local_tp == tp
    &&& sat_tp_retry(z)
    &&& z.hs.peer_tp is None
    &&& z.hs.ids@.odcid.len() == 8
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.path(0) == fresh_path(0)
    &&& z.paths.paths.drawn_spec() == Seq::<Seq<u8>>::empty()
    &&& z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& z.lc.lc.phase_spec() is Closing
    &&& z.lc.lc.deadline_spec() matches Some(d) && d > 0
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.recv_1.range_count() == 0
    &&& z.spaces.recv_i.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_1.received_pns() == Set::<u64>::empty()
    &&& !z.live.live_i && !z.live.live_h && !z.live.complete
    &&& z.streams.streams is None
    &&& z.streams.dead is None
    &&& z.streams.events.len() == 0
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& crate::conn::conn_cids_ok(z)
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.entries()[0].2 is None
    &&& z.out_log.len() == 0
    &&& z.rx_log.len() == 0
    &&& z.polled.len() == 0
    // CONN-IF: no budgeted-chain recovery (`conn_rec_step`, `conn_has_backlog`'s recovery term).
    &&& z.rs is None
    &&& zc == SpecConn { lc: SpecLifecycle { lc: zc.lc.lc, ..z.lc }, ..z }
    &&& zc.lc.lc.phase_spec() is Closed
    &&& server_tp_wf(tp@)
    &&& local_tp_ok(tp@)
    &&& peer_tp_wf(tp_peer@)
}

proof fn lemma_sat_crypto(z: SpecConn)
    requires
        sat_crx(z.crypto.crx_i),
        sat_crx(z.crypto.crx_h),
        sat_crx(z.crypto.crx_1),
    ensures
        forall|k: PacketKind| #[trigger] z.v_crypto_base_spec(k) == 0,
        forall|k: PacketKind| #[trigger] z.v_crypto_contiguous_spec(k) == 0,
        forall|k: PacketKind| #[trigger] z.v_crypto_held(k) == 0,
        forall|k: PacketKind| #[trigger] z.v_crypto_end_spec(k) == 0,
        forall|k: PacketKind| #[trigger] z.v_crypto_load(k) == 0,
        forall|k: PacketKind| #[trigger] v_crypto_read_bytes(z, k, 0) == Seq::<u8>::empty(),
        forall|k: PacketKind|
            #[trigger] z.v_crypto_base_spec(k) <= z.v_crypto_contiguous_spec(k) <= z.v_crypto_end_spec(k),
        forall|k: PacketKind, p: nat| #[trigger] z.v_crypto_received(k, p) ==> p < z.v_crypto_end_spec(k),
        forall|k: PacketKind| #[trigger]
            z.v_crypto_end_spec(k) > 0 ==> z.v_crypto_received(k, (z.v_crypto_end_spec(k) - 1) as nat),
        z.v_crypto_backlog() == 0,
        z.v_crypto_td_total() == 0,
{
    lemma_backlog3(z.crypto.crx_i, z.crypto.crx_h, z.crypto.crx_1);
    assert forall|k: PacketKind|
        #[trigger] z.v_crypto_base_spec(k) <= z.v_crypto_contiguous_spec(k) <= z.v_crypto_end_spec(k) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind, p: nat| #[trigger] z.v_crypto_received(k, p) implies p < z.v_crypto_end_spec(k) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind| #[trigger] z.v_crypto_end_spec(k) > 0 implies z.v_crypto_received(
        k,
        (z.v_crypto_end_spec(k) - 1) as nat,
    ) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind| #[trigger] z.v_crypto_held(k) == 0 by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind| #[trigger] z.v_crypto_end_spec(k) == 0 by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind| #[trigger] z.v_crypto_load(k) == 0 by {
        z.v_crx_spec(k).lemma_load();
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|k: PacketKind| #[trigger] v_crypto_read_bytes(z, k, 0) == Seq::<u8>::empty() by {
        assert(v_crypto_read_bytes(z, k, 0) =~= Seq::<u8>::empty());
    }
}

/// No 1-RTT packet received, or those of the log, at its times.
pub open spec fn sat_got_1(z: SpecConn) -> bool {
    z.spaces.recv_1.received_pns() == Set::<u64>::empty() || crate::rfc_acks::at_in(z.rx_log, z.spaces.recv_1.got_at())
}

/// No packet received but, at most, OneRtt packets of the log.
proof fn lemma_sat_got(z: SpecConn)
    requires
        z.spaces.recv_i.received_pns() == Set::<u64>::empty(),
        z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        sat_got_1(z),
    ensures
        crate::rfc_acks::conn_got_in(z),
{
    z.spaces.recv_1.lemma_got_at();
    assert forall|n: u64| #[trigger] z.spaces.recv_1.got_at().contains_key(n) implies z.spaces.recv_1.received_pns().contains(n) by {
        assert(z.spaces.recv_1.got_at().dom().contains(n));
    }
    assert forall|n: u64| #[trigger] z.spaces.recv_1.received_pns().contains(n) implies crate::rfc_acks::rx_has(z.rx_log, PacketKind::OneRtt, n) by {
        assert(z.spaces.recv_1.got_at().dom().contains(n));
        assert(z.spaces.recv_1.got_at().contains_key(n));
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(z, PacketKind::Initial);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(z, PacketKind::Handshake);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(z, PacketKind::OneRtt);
}

/// `conn_inv` of `z` and `zc`.
proof fn lemma_sat_inv(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_inv(z),
        conn_inv(zc),
{
    lemma_sat_got(z);
    lemma_sat_got(zc);
    assert(crate::rfc_acks::acks_after(z.out_log, z.rx_log, z.hs.local_tp.ack_delay_exponent)) by { reveal(crate::rfc_acks::acks_after); }
    crate::conn::lemma_cids_inv_polled(zc);
    crate::conn::lemma_cids_inv_polled(z);
    crate::api_spec::p6::lemma_resp_ratio_empty(z);
    crate::api_spec::p6::lemma_sends_none(z);
    crate::api_spec::cid_hist::lemma_cid_reuse_empty(z);
    crate::api_spec::sent_log::lemma_sent_none(z);
    crate::api_spec::p6::lemma_resp_ratio_empty(zc);
    crate::api_spec::p6::lemma_sends_none(zc);
    crate::api_spec::cid_hist::lemma_cid_reuse_empty(zc);
    crate::api_spec::sent_log::lemma_sent_none(zc);
    lemma_sat_crypto(z);
    lemma_sat_crypto(zc);
    crate::rfc_conn::lemma_lawful_new(z);
    crate::rfc_conn::lemma_lawful_new(zc);
    crate::api_spec::credit::lemma_credit_new(z);
    crate::api_spec::credit::lemma_credit_new(zc);
    super::trans::lemma_v_pto_pos(z);
    super::trans::lemma_v_pto_pos(zc);
}

/// A datagram that records no packet, adds no path, discards no space and validates no path but the handshake's, and
/// keeps `rs`: `on_datagram`'s recovery clause holds with no event (`lemma_rx_rec_steps_quiet`).
proof fn lemma_sat_rx_quiet(o: SpecConn, n: SpecConn, path: u64, packets: Seq<SpecPlain>, now: u64, tp: crate::api::recovery::AckTp)
    requires
        n.rs == o.rs,
        n.spaces == o.spaces,
        n.live == o.live,
        n.v_has_path(path) ==> o.v_has_path(path),
        forall|q: u64| #[trigger] o.v_has_path(q) && q != o.hs.hs_path
            ==> n.paths.paths.state_spec(q) == o.paths.paths.state_spec(q),
    ensures
        crate::conn::rx_rec_steps(o.rs, n.rs, path, packets, now, tp, n.v_rx_rec_req(o, path)),
{
    let req = n.v_rx_rec_req(o, path);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_rx_rec_req(n, o, path);
    assert forall|k: PacketKind| #[trigger] n.v_recv(k) == o.v_recv(k) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(n, k);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(o, k);
    }
    assert forall|x: (PacketKind, u64)| !#[trigger] (req.recorded)(x) by {
        assert(n.v_recv(x.0) == o.v_recv(x.0));
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(n, PacketKind::Initial);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(o, PacketKind::Initial);
    crate::conn::lemma_rx_rec_steps_quiet(o.rs, path, packets, now, tp, req);
}

/// A datagram none of whose packets is recorded and which leaves the paths' challenges and the streams: no frame taken.
proof fn lemma_sat_took(o: SpecConn, n: SpecConn, path: u64, packets: Seq<SpecPlain>)
    requires
        n.spaces == o.spaces,
        n.streams.streams == o.streams.streams,
        n.paths.paths.ids() == seq![0u64],
        o.paths.paths.ids() == seq![0u64],
        o.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        crate::conn::path_idle(o.paths.paths.path(0), n.paths.paths.path(0)),
        n.paths.paths.state_spec(0) == o.paths.paths.state_spec(0),
    ensures
        exists|took: Seq<bool>| took.len() == packets.len() && #[trigger] n.v_dgram_took(o, path, packets, took),
{
    let took = Seq::new(packets.len(), |i: int| false);
    super::unfold::lemma_unfold_v_dgram_took(n, o, path, packets, took);
    crate::conn::lemma_taken_none(packets, took);
    assert(o.paths.paths.ids()[0] == 0u64);
    assert forall|q: u64| #[trigger] o.paths.paths.has(q) implies q == 0 by {
        assert(o.paths.paths.ids().contains(q));
    }
    assert forall|q: u64| #[trigger] n.paths.paths.has(q) implies q == 0 by {
        assert(n.paths.paths.ids().contains(q));
    }
    crate::conn::lemma_took_idle_at(o.paths.paths, n.paths.paths, o.hs.hs_path, path);
    crate::streams::lemma_streams_took_same(o.streams.streams, Seq::empty());
    assert forall|k: PacketKind| #[trigger] n.v_recv(k) == o.v_recv(k) by {
        super::unfold::lemma_unfold_v_recv(n, k);
        super::unfold::lemma_unfold_v_recv(o, k);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] n.v_recv(k).received_pns().contains(pn) <==> o.v_recv(k).received_pns().contains(pn)
        || crate::conn::took_pn(packets, took, k, pn) by {
        assert(n.v_recv(k) == o.v_recv(k));
    }
    assert(n.v_dgram_took(o, path, packets, took));
}

/// The witness's datagram, its one 1-RTT packet taken: its number recorded, its STREAM frame its stream's
/// (`v_dgram_took`), one recovery event, the new burst allowance (`rx_rec_steps`, `rx_burst_step`).
proof fn lemma_sat_took_one(o: SpecConn, n: SpecConn, p: SpecPlain, now: u64, tp: crate::api::recovery::AckTp)
    requires
        p.kind is OneRtt,
        p.pn == 0,
        p.frames == seq![sat_frame()],
        n.spaces == (SpecSpaces { recv_1: n.spaces.recv_1, ..o.spaces }),
        o.spaces.recv_1.received_pns() == Set::<u64>::empty(),
        n.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0),
        o.streams.streams matches Some(s0) && n.streams.streams matches Some(s1) && rx_took(s0, s1, seq![sat_frame()]),
        n.paths.paths.ids() == seq![0u64],
        o.paths.paths.ids() == seq![0u64],
        o.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        crate::conn::path_idle(o.paths.paths.path(0), n.paths.paths.path(0)),
        n.paths.paths.state_spec(0) == o.paths.paths.state_spec(0),
        n.live == o.live,
        o.rs == Some(sat_v1()),
        n.rs == Some(sat_v1b()),
    ensures
        exists|took: Seq<bool>| took.len() == 1 && #[trigger] n.v_dgram_took(o, 0, seq![p], took),
        crate::conn::rx_rec_steps(o.rs, n.rs, 0, seq![p], now, tp, n.v_rx_rec_req(o, 0)),
        crate::conn::rx_burst_step(o.rs, n.rs, n.v_rx_rec_req(o, 0)),
{
    let ps = seq![p];
    let took = seq![true];
    let f = sat_frame();
    super::unfold::lemma_unfold_v_dgram_took(n, o, 0, ps, took);
    super::unfold::lemma_unfold_v_rx_rec_req(n, o, 0);
    super::unfold::lemma_unfold_v_live(n, PacketKind::Initial);
    super::unfold::lemma_unfold_v_live(o, PacketKind::Initial);
    super::unfold::lemma_unfold_v_has_path(o, 0);
    assert forall|k: PacketKind| #[trigger] n.v_recv(k).received_pns() == if k is OneRtt {
        o.v_recv(k).received_pns().insert(0)
    } else {
        o.v_recv(k).received_pns()
    } by {
        super::unfold::lemma_unfold_v_recv(n, k);
        super::unfold::lemma_unfold_v_recv(o, k);
    }
    super::unfold::lemma_unfold_v_recv(o, PacketKind::OneRtt);
    assert(took.drop_last() =~= Seq::<bool>::empty());
    assert(crate::conn::taken_frames(ps, took.drop_last()) =~= Seq::<SpecFrame>::empty());
    assert(took[0]);
    assert(crate::conn::taken_frames(ps, took) =~= seq![f]);
    assert(o.paths.paths.ids()[0] == 0u64 && n.paths.paths.ids()[0] == 0u64);
    assert forall|q: u64| #[trigger] o.paths.paths.has(q) implies q == 0 by {
        assert(o.paths.paths.ids().contains(q));
    }
    assert forall|q: u64| #[trigger] n.paths.paths.has(q) implies q == 0 by {
        assert(n.paths.paths.ids().contains(q));
    }
    crate::conn::lemma_took_idle_at(o.paths.paths, n.paths.paths, o.hs.hs_path, 0);
    crate::conn::lemma_took_other(o.paths.paths, n.paths.paths, o.hs.hs_path, 0, f);
    assert forall|k: PacketKind, pn: u64| #[trigger] n.v_recv(k).received_pns().contains(pn) <==> o.v_recv(k).received_pns().contains(pn)
        || crate::conn::took_pn(ps, took, k, pn) by {
        assert(n.v_recv(k).received_pns() == if k is OneRtt { o.v_recv(k).received_pns().insert(0) } else { o.v_recv(k).received_pns() });
        if crate::conn::took_pn(ps, took, k, pn) {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == k && ps[i].pn == pn;
            assert(i == 0);
        }
        if k is OneRtt && pn == 0 {
            assert(took[0] && ps[0].kind == k && ps[0].pn == pn);
        }
    }
    assert(n.v_dgram_took(o, 0, ps, took));
    // The recovery: one event, the packet's new allowance.
    crate::api::recovery::lemma_sat_rec_chain();
    let req = n.v_rx_rec_req(o, 0);
    let e = crate::conn::RxRecEv::Burst(0);
    let evs = seq![e];
    let t = seq![sat_v1(), sat_v1b()];
    assert forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (PacketKind::OneRtt, 0u64) by {
        assert(n.v_recv(x.0).received_pns().contains(x.1) == n.v_recv(x.0).received_pns().contains(x.1));
    }
    assert((req.recorded)((PacketKind::OneRtt, 0u64)));
    assert(evs[0] == e);
    assert(evs.contains(e));
    assert(crate::conn::rx_rec_ev_ok(t[0], t[1], evs[0], 0, ps, now, tp));
    assert(crate::conn::rx_rec_complete(evs, 0, ps, req)) by {
        assert forall|k: PacketKind, pn: u64| #[trigger] (req.recorded)((k, pn)) implies exists|i: int|
            {
                &&& 0 <= i < ps.len()
                &&& #[trigger] ps[i].kind == k
                &&& ps[i].pn == pn
                &&& forall|j: int| 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] is Ack
                    ==> evs.contains(crate::conn::RxRecEv::Ack(i as nat, j as nat))
                &&& evs.contains(crate::conn::RxRecEv::Burst(i as nat))
            } by {
            assert(ps[0].kind == k && ps[0].pn == pn);
        }
    }
    assert(crate::conn::rx_rec_chain(sat_v1(), sat_v1b(), evs, t, 0, ps, now, tp, req));
    reveal(crate::conn::rx_rec_steps);
}

/// The relations whose clauses read the timers and paths: `on_datagram`, `poll_transmit`, `next_timeout`,
/// `on_timeout`, `on_reset_candidate`.
proof fn lemma_sat_timers(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_step_on_datagram(z, z, 1, 0, Seq::empty(), None, 0, sat_rand()),
        conn_step_poll_transmit(z, z, 0, None),
        next_timeout_ok(z, z.lc.lc.deadline_spec()),
        conn_step_on_timeout(z, z, 0, sat_rand()),
        conn_step_on_reset_candidate(z, z, Seq::new(16, |_i: int| 0u8), 0),
{
    reveal(crate::api_spec::frame_fx::dgram_fx);
    crate::conn::lemma_cids_inv_polled(z);
    crate::conn::lemma_rec_kept_refl(z);
    crate::conn::lemma_credits_view_same(z);
    lemma_sat_rx_quiet(z, z, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec());
    crate::conn::lemma_judged_empty(z, z, 1, 0, None);
    crate::rfc_conn::lemma_lawful_none(z, z);
    crate::rfc_conn::lemma_logged_none(z, z, 1, 0, 0, Seq::empty(), None);
    lemma_sat_took(z, z, 1, Seq::empty());
    assert(!z.paths.paths.has(1));
    assert forall|q: u64| #[trigger] z.paths.paths.has(q) implies q == 0 by {
        assert(z.paths.paths.ids().contains(q));
    }
    // H34F-R3: nothing appended, the streams unchanged.
    let e = z.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
}

/// The TLS boundary's relations.
proof fn lemma_sat_tls(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        0 >= v_crypto_read_len(z, PacketKind::Initial, 0),
        conn_step_crypto_read(z, z, PacketKind::Initial, 0, Seq::empty(), Seq::empty()),
        conn_step_crypto_write(z, z, PacketKind::Initial, Seq::empty()),
        conn_step_crypto_drop(z, z),
        conn_step_on_peer_params(z, z, tp_peer, 0),
        conn_step_on_handshake_complete(z, z, Seq::empty(), 0, sat_rand()),
        conn_step_on_tls_alert(z, z, 0, 0),
{
    crate::conn::lemma_cids_inv_polled(z);
    crate::conn::lemma_rec_kept_refl(z);
    lemma_sat_crypto(z);
    reveal(SpecConn::v_read_same);
}

/// The application's relations and the polls.
proof fn lemma_sat_app(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_step_stream_write(z, z, 0, Seq::empty(), false, Err(())),
        conn_step_stream_reset(z, z, 0, 0),
        conn_step_stream_stop_sending(z, z, 0, 0),
        conn_step_stream_release(z, z, 0),
        conn_step_poll_stream_events(z, z, Seq::empty(), Seq::empty()),
        conn_step_poll_cid_updates(z, z, Seq::empty(), Seq::empty()),
        conn_step_close(z, z, 0, false, Seq::empty(), 0),
{
    crate::conn::lemma_rec_kept_refl(z);
    super::unfold::lemma_unfold_v_updates_spec(z);
    assert(z.cids.cid_updates =~= Seq::<crate::route::CidUpdate>::empty());
    crate::conn::lemma_fold_empty(z.cids.routed_g);
    assert(Seq::<crate::recv_stream::StreamEvent>::empty() + z.v_events_spec() =~= Seq::empty());
    assert(Seq::<crate::route::CidUpdate>::empty().skip(0) =~= Seq::<crate::route::CidUpdate>::empty());
    assert forall|t: [u8; 16]| !crate::cid::reset_match(z.cids.peer_cids.entries(), t@) by {
        let e = z.cids.peer_cids.entries();
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).3 || !crate::cid::tok_is(e[i].2, t@) by {
            assert(i == 0);
        }
    }
}

/// The teardown's relations and `drop_empty`'s requires.
proof fn lemma_sat_teardown(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_step_backlog_step(z, z),
        conn_step_discard_closed(z, z),
        conn_droppable(zc),
{
    crate::conn::lemma_cids_inv_polled(z);
    crate::conn::lemma_rec_kept_refl(z);
    lemma_sat_crypto(z);
    lemma_sat_crypto(zc);
}

/// `accept`'s N7 clause: a connection whose only path id is 0 holds exactly path 0.
proof fn lemma_sat_only_path0(z: SpecConn)
    requires
        z.paths.paths.ids() == seq![0u64],
    ensures
        forall|q: u64| #[trigger] z.paths.paths.has(q) == (q == 0),
{
    assert forall|q: u64| #[trigger] z.paths.paths.has(q) == (q == 0) by {
        if q == 0 {
            assert(z.paths.paths.ids()[0] == 0);
        }
        if z.paths.paths.has(q) {
            assert(z.paths.paths.ids().contains(q));
        }
    }
}

/// `accept`'s transport parameters: `z`'s own, already filled in for its original DCID (`sat_tp_retry`).
proof fn lemma_sat_accept_tp(z: SpecConn, tp: TransportParams)
    requires
        z.hs.local_tp == tp,
        sat_tp_retry(z),
        server_tp_wf(tp@),
    ensures
        crate::api_spec::conn_paths::conn_accept_tp(Some(z), z.hs.ids@.odcid, tp),
{
    let p = z.hs.local_tp@;
    assert(p.original_destination_connection_id == Some(crate::handshake::tp_odcid(tp@, z.hs.ids@.odcid)));
    assert(p.retry_source_connection_id == crate::handshake::tp_retry_scid(tp@, z.hs.ids@.odcid));
}

/// `accept`'s relation: a client Initial with `z`'s DCID accepted into `z`.
proof fn lemma_sat_accept(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        plain_wf(sat_first(z.v_odcid_spec())),
        conn_step_accept(sat_first(z.v_odcid_spec()), 1200, 0, 0, sat_rand(), tp, Some(z)),
{
    lemma_sat_only_path0(z);
    lemma_sat_crypto(z);
    assert(z.v_client_scid_spec() =~= Seq::<u8>::empty());
    assert(z.v_out_log() =~= Seq::<crate::datagram::SpecOutDatagram>::empty());
    lemma_sat_accept_tp(z, tp);
}

/// Every conjunct of `conn_sat`.
pub proof fn lemma_sat_conn(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_sat(z, zc, tp, tp_peer),
{
    lemma_sat_inv(z, zc, tp, tp_peer);
    lemma_sat_timers(z, zc, tp, tp_peer);
    lemma_sat_tls(z, zc, tp, tp_peer);
    lemma_sat_app(z, zc, tp, tp_peer);
    lemma_sat_teardown(z, zc, tp, tp_peer);
    lemma_sat_accept(z, zc, tp, tp_peer);
    assert(!(z.v_phase_spec() is Open));
}


// =====================================================================================================================
// SAT-OPEN: the Open witness (`sat_ConnApi_open`, `conn_sat_open`)
// =====================================================================================================================

/// The trace's streams and events, by the ops that made them (`sat_ConnApi_open`): `s0` from `Streams::new`, `s1`
/// after the STREAM frame (pushing `ev1`), `s2` after `release(0)`, `s3` after the delivery step (pushing `evb`), then
/// `flush(0)`, `reset(0, 0)` and `stop_sending(0, 0)`.
pub struct SatOpenParts {
    pub s0: Streams,
    pub s1: Streams,
    pub s2: Streams,
    pub se: Streams,
    pub s3: Streams,
    pub s4: Streams,
    pub s5: Streams,
    pub s6: Streams,
    pub ev1: Seq<StreamEvent>,
    pub evb: Seq<StreamEvent>,
}

/// The datagram's frame: one byte on peer stream 0 (a client-initiated bidirectional stream, RFC 9000 §2.1).
pub open spec fn sat_frame() -> SpecFrame {
    SpecFrame::Stream { stream_id: 0, offset: 0, data: seq![7u8], fin: false }
}

/// What the constructors give of `zp` (Open, as `Lifecycle::new` leaves it; Initial live, as `accept` leaves it) and
/// of the parameters.
pub open spec fn sat_open_zp(w: SatOpen) -> bool {
    let z = w.zp;
    &&& z.now == 0
    &&& z.hs.hs_path == 0
    &&& z.hs.hs_dl == hs_deadline(0)
    &&& z.crypto.tls_left == crate::send_stream::CRYPTO_SEND_CAP
    &&& z.hs.local_tp == w.tp
    &&& sat_tp_retry(z)
    &&& z.hs.peer_tp is None
    &&& z.hs.ids@.odcid.len() == 8
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.path(0) == fresh_path(0)
    &&& z.paths.paths.drawn_spec() == Seq::<Seq<u8>>::empty()
    &&& z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& z.lc.lc.phase_spec() is Open
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.sent_i.next_pn_spec() == 0
    &&& z.spaces.sent_h.next_pn_spec() == 0
    &&& z.spaces.sent_1.next_pn_spec() == 0
    &&& z.spaces.recv_i.eliciting_since_ack() == 0
    &&& z.spaces.recv_h.eliciting_since_ack() == 0
    &&& z.spaces.recv_1.eliciting_since_ack() == 0
    &&& z.spaces.recv_i.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& z.live == SpecLive { live_i: true, live_h: false, complete: false }
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_1.received_pns() == Set::<u64>::empty()
    &&& z.streams == SpecStreams { streams: None, dead: None, events: Seq::empty() }
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& crate::rfc_conn::conn_cids_fresh(z)
    &&& crate::rfc_conn::levels_fresh(crate::conn::rxq_of(z))
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.entries()[0].2 is None
    &&& z.out_log.len() == 0
    &&& z.rx_log.len() == 0
    &&& z.polled.len() == 0
    &&& z.rs == Some(rec_init(0))
    &&& server_tp_wf(w.tp@)
    &&& local_tp_ok(w.tp@)
    &&& peer_tp_wf(w.tp_peer@)
    &&& w.tp.max_idle_timeout == 0
    &&& w.tp_peer.max_idle_timeout == 0
    &&& w.tp_peer@.initial_source_connection_id == Some(Seq::<u8>::empty())
    &&& z.cids.local_cids.active_spec().len() > 0
    // To a connection ID of ours, as the gate asks (`v_gate_spec`).
    &&& w.pkt == SpecPlain {
        kind: PacketKind::OneRtt,
        dcid: z.cids.local_cids.active_spec()[0].1@,
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 0,
        frames: seq![sat_frame()],
    }
    // The packet passes the gate: sent to the connection ID `accept` chose, its packet number new.
    &&& crate::cid::local_has_cid(z.cids.local_cids.active_spec(), w.pkt.dcid)
    &&& !z.spaces.recv_1.is_duplicate_spec(0)
}

/// The trace's shape: each view is the one before it with the fields its op changed.
pub open spec fn sat_open_views(w: SatOpen, p: SatOpenParts) -> bool {
    &&& w.zq == SpecConn {
        hs: SpecHs { peer_tp: Some(w.tp_peer), ..w.zp.hs },
        streams: SpecStreams { streams: Some(p.s0), ..w.zp.streams },
        ..w.zp
    }
    &&& w.zx == SpecConn { lc: SpecLifecycle { lc: w.zx.lc.lc, ..w.zq.lc }, ..w.zq }
    // The call that completes owes a HANDSHAKE_DONE; path 0 has received nothing, so §8.1 lets no byte out and the poll
    // that sends nothing leaves it owed.
    &&& w.zo == SpecConn {
        live: SpecLive { live_i: false, live_h: false, complete: true },
        hs: SpecHs { hs_done: HsDone::Pending, ..w.zq.hs },
        ..w.zq
    }
    &&& w.zy == SpecConn { rs: Some(sat_v1()), ..w.zo }
    &&& w.zs == SpecConn {
        paths: SpecPaths { paths: w.zs.paths.paths, ..w.zy.paths },
        streams: SpecStreams { streams: Some(p.s1), dead: None, events: p.ev1 },
        // The packet recorded (RFC 9000 §13.1), and its new burst allowance (RFC 9002 §7.7).
        spaces: SpecSpaces { recv_1: w.zs.spaces.recv_1, ..w.zy.spaces },
        rs: Some(sat_v1b()),
        rx_log: w.zy.rx_log.push(crate::api_spec::conn_view::RxPkt { path: 0, now: 0, sent: w.zy.out_log.len(), p: w.pkt }),
        ..w.zy
    }
    &&& w.zs.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0)
    &&& w.zs.spaces.recv_1.eliciting_since_ack() == 0
    // The acknowledged batch the pump drains (`sat_v2`) arrives with the release: the datagram carries no ACK, so it
    // only opens a new burst allowance on `rs` (`rx_rec_steps`, CONN-ACK).
    &&& w.zr == SpecConn { streams: SpecStreams { streams: Some(p.s2), ..w.zs.streams }, rs: Some(sat_v2()), ..w.zs }
    &&& w.ze == SpecConn { streams: SpecStreams { streams: Some(p.se), events: Seq::empty(), ..w.zr.streams }, ..w.zr }
    &&& w.zb == SpecConn {
        streams: SpecStreams { streams: Some(p.s3), events: p.evb, ..w.ze.streams },
        rs: Some(sat_v3()),
        ..w.ze
    }
    &&& w.zw == SpecConn { streams: SpecStreams { streams: Some(p.s4), ..w.zb.streams }, ..w.zb }
    &&& w.zt == SpecConn { streams: SpecStreams { streams: Some(p.s5), ..w.zw.streams }, ..w.zw }
    &&& w.zu == SpecConn { streams: SpecStreams { streams: Some(p.s6), ..w.zt.streams }, ..w.zt }
    &&& w.zc == SpecConn { lc: SpecLifecycle { lc: w.zc.lc.lc, ..w.zu.lc }, ..w.zu }
    &&& w.za == SpecConn { lc: SpecLifecycle { lc: w.za.lc.lc, ..w.zu.lc }, ..w.zu }
}

/// What the stream ops' ensures give of the trace's streams.
pub open spec fn sat_open_streams(w: SatOpen, p: SatOpenParts) -> bool {
    sat_open_streams_of(w.tp, w.tp_peer, p)
}

/// `sat_open_streams` over the two sides' parameters alone (`sat_open_streams_run`).
pub open spec fn sat_open_streams_of(tp: TransportParams, tp_peer: TransportParams, p: SatOpenParts) -> bool {
    &&& streams_fresh(p.s0)
    &&& p.s0.tx_clear()
    &&& !p.s0.failed_spec()
    &&& p.s0.measure() == 0
    &&& forall|x: u64| !#[trigger] p.s0.is_released(x)
    &&& crate::rfc_close::streams_tied(tp@, Seq::empty(), Seq::empty(), p.s0)
    &&& p.s0.peer_limit(true) == tp.initial_max_streams_bidi
    &&& p.s0.peer_limit(false) == tp.initial_max_streams_uni
    &&& grants_from(p.s0.grants_spec(), tp_peer@)
    &&& p.s1.wf() && !p.s1.failed_spec() && p.s1.rx_live(0) && !p.s1.is_released(0)
    &&& peer_limits_kept(p.s0, p.s1)
    // T4: the frame breaks no rule, and its stream takes it.
    &&& crate::conn::stream_stop(p.s0, sat_frame()) is None
    &&& crate::conn::streams_move(p.s0, sat_frame(), p.s1)
    &&& peer_step(p.s0, p.s1, ev_pushed(Seq::<StreamEvent>::empty(), p.ev1))
    &&& hist_step(p.s0, p.s1, iset![sat_frame()], None)
    &&& rx_took(p.s0, p.s1, seq![sat_frame()])
    &&& ev_appended(Seq::<StreamEvent>::empty(), p.ev1)
    &&& frame_post(p.s0, p.s1, sat_frame(), event_views(Seq::<StreamEvent>::empty()), event_views(p.ev1), Ok(()))
    &&& h3s_events_load(ev_pushed(Seq::<StreamEvent>::empty(), p.ev1)) <= crate::crypto_count::frame_load(sat_frame())
    &&& p.s2.wf() && release_step(p.s1, p.s2, 0)
    &&& p.se.wf() && poll_steps(p.s2, p.se, event_views(p.ev1))
    &&& p.ev1.len() <= EV_CAP && p.evb.len() <= EV_CAP
    &&& p.s3.wf() && !p.s3.failed_spec()
    &&& peer_step(p.se, p.s3, ev_pushed(Seq::empty(), p.evb))
    &&& hist_quiet(p.se, p.s3)
    &&& ev_appended(Seq::empty(), p.evb)
    // QS-G (G9): the delivery's events weigh at most the pump's budget plus one.
    &&& h3s_events_load(ev_pushed(Seq::<StreamEvent>::empty(), p.evb)) <= crate::conn::B_PUMP as nat + 1
    &&& judges_kept(p.se, p.s3)
    &&& grants_kept(p.se, p.s3)
    &&& p.s3.measure() <= p.se.measure()
    &&& p.se.stream_backlog_spec() ==> p.s3.measure() < p.se.measure()
    &&& Streams::flush_ensures(p.s3, p.s4, 0) && peer_quiet(p.s3, p.s4)
    &&& Streams::reset_ensures(p.s4, p.s5, 0, 0) && peer_app(p.s4, p.s5, None, Some(0), None)
    &&& Streams::stop_sending_ensures(p.s5, p.s6, 0, 0) && peer_quiet(p.s5, p.s6)
}

/// What `enter_closing` and `Paths::on_recv` give of the closes' lifecycles and the datagram's path, and the recovery
/// pump's step (`sat_RecoveryApi`).
pub open spec fn sat_open_lcs(w: SatOpen) -> bool {
    &&& w.zx.lc.lc.phase_spec() is Closing
    &&& w.zx.lc.lc.close_spec() == Some((false, 0x178u64, Seq::<u8>::empty()))
    &&& w.zc.lc.lc.phase_spec() is Closing
    &&& w.zc.lc.lc.close_spec() == Some((true, 0x100u64, Seq::<u8>::empty()))
    &&& w.zc.lc.lc.deadline_spec() matches Some(d) && d > 0
    &&& w.za.lc.lc.phase_spec() is Closing
    &&& w.za.lc.lc.close_spec() == Some((false, 0x128u64, Seq::<u8>::empty()))
    &&& w.zp.spaces.recv_1.received_pns() == Set::<u64>::empty()
    &&& !w.zp.spaces.recv_1.is_duplicate_spec(0)
    &&& w.zs.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0)
    &&& w.zs.spaces.recv_1.got_at() == Map::<u64, u64>::empty().insert(0, 0)
    &&& w.zs.spaces.recv_1.eliciting_since_ack() == 0
    &&& w.zs.paths.paths.ids() == seq![0u64]
    &&& w.zs.paths.paths.active_spec() == 0
    &&& w.zs.paths.paths.drawn_spec() == Seq::<Seq<u8>>::empty()
    &&& w.zs.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& w.zs.paths.paths.path(0) == (SpecPath {
        amp_trace: seq![AmpEv::Recv(1200)],
        budget: w.zs.paths.paths.path(0).budget,
        ..fresh_path(0)
    })
    &&& rec_measure(sat_v3()) < rec_measure(sat_v2())
    &&& w.zs.paths.paths.path(0).budget > 0
}

pub open spec fn sat_open_base(w: SatOpen, p: SatOpenParts) -> bool {
    &&& sat_open_zp(w)
    &&& sat_open_views(w, p)
    &&& sat_open_streams(w, p)
    &&& sat_open_lcs(w)
}

/// H34F-R15: the witness's two event queues match the streams' pending events (`ev_match`), so each is within `EV_CAP`
/// (split from `sat_ConnApi_open` for the rlimit).
pub proof fn lemma_sat_ev_caps(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    se: Streams,
    s3: Streams,
    ev0: Seq<StreamEvent>,
    ev1: Seq<StreamEvent>,
    evb0: Seq<StreamEvent>,
    evb: Seq<StreamEvent>,
)
    requires
        s0.wf(),
        forall|x: u64| #[trigger] s0.rx_trace(x) == Seq::<SpecRecvIn>::empty(),
        forall|x: u64| !#[trigger] s0.send_reset(x),
        ev0.len() == 0,
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        s1.wf(),
        release_step(s1, s2, 0),
        s2.wf(),
        poll_steps(s2, se, event_views(ev1)),
        se.wf(),
        evb0.len() == 0,
        peer_step(se, s3, ev_pushed(evb0, evb)),
        s3.wf(),
    ensures
        ev1.len() <= EV_CAP,
        evb.len() <= EV_CAP,
{
    let q1 = event_views(ev1);
    let qb = event_views(evb);
    let e = Seq::<SpecStreamEvent>::empty();
    lemma_ev_match_fresh(s0);
    assert(event_views(ev0) =~= e);
    assert(e + ev_pushed(ev0, ev1) =~= q1);
    lemma_ev_match_peer(s0, s1, e, ev_pushed(ev0, ev1));
    lemma_ev_bound(s1, q1);
    lemma_ev_match_release(s1, s2, q1, 0);
    lemma_poll_steps_all(s2, se, q1);
    assert(event_views(evb0) =~= e);
    assert(e + ev_pushed(evb0, evb) =~= qb);
    lemma_ev_match_peer(se, s3, e, ev_pushed(evb0, evb));
    lemma_ev_bound(s3, qb);
    lemma_ev_cap();
}

/// The STREAM frame on a fresh table: accepted (RFC 9000 §4.6: stream 0 is under the limit of 1 we sent; §4.1: one
/// byte within both windows), so peer stream 0 is open and, nothing released yet, not released.
pub proof fn lemma_sat_open_frame(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    ev0: Seq<StreamEvent>,
    ev1: Seq<StreamEvent>,
    r: Result<(), u64>,
)
    requires
        s0.wf(),
        forall|x: u64| #[trigger] s0.rx_trace(x) == Seq::<SpecRecvIn>::empty(),
        forall|x: u64| !#[trigger] s0.is_released(x),
        s0.peer_limit(true) >= 1,
        s0.rx_window(0) >= 1,
        s0.conn_room() >= 1,
        f == sat_frame(),
        s1.wf(),
        r is Err <==> s1.failed_spec(),
        forall|x: u64| !#[trigger] s0.is_removed(x),
        frame_post(s0, s1, f, event_views(ev0), event_views(ev1), r),
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        peer_limits_kept(s0, s1),
        crate::streams::inits_kept(s0, s1),
        crate::streams::local_uni_kept(s0, s1),
    ensures
        crate::conn::stream_stop(s0, f) is None,
        crate::conn::streams_move(s0, f, s1),
        r is Ok,
        !s1.failed_spec(),
        s1.rx_live(0),
        !s1.is_released(0),
{
    let i = SpecRecvIn::Data { off: 0, data: seq![7u8], fin: false };
    assert(spec_stream_kind(0) is ClientBidi);
    assert(rfc_stream_frame_check(s0.ids_spec(), f) is None);
    lemma_recv_push(0, s0.rx_window(0), Seq::empty(), i);
    assert(s0.rx_trace(0).push(i) == Seq::<SpecRecvIn>::empty().push(i));
    assert(rfc_recv(0, s0.rx_window(0), Seq::<SpecRecvIn>::empty()) == recv_init(s0.rx_window(0)));
    assert(counted(s0.rx_spec(0)) == 0);
    assert(rx_outcome(s0, f) is Ok);
    if s0.fc_judged(f) {
        s0.theorem_stream_fc(f);
    }
    assert(r is Ok);
    assert(s1.rx_trace(0) == rx_trace_after(s0, f, r, 0));
    assert(s1.rx_trace(0).len() > 0);
    s1.lemma_rx_history();
    s1.lemma_removed_released();
    reveal(peer_step);
    assert(s1.is_released(0) == s0.is_released(0));
}

/// Every stream of the trace keeps the peer limits our parameters set (`conn_peer_inv`'s floor), and is well formed.
proof fn lemma_sat_open_limits(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_streams(w, p),
    ensures
        p.s0.wf() && p.s1.wf() && p.s2.wf() && p.se.wf() && p.s3.wf() && p.s4.wf() && p.s5.wf() && p.s6.wf(),
        forall|b: bool| #[trigger] p.s6.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.s5.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.s4.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.s3.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.s2.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.se.peer_limit(b) == p.s0.peer_limit(b),
        forall|b: bool| #[trigger] p.s1.peer_limit(b) == p.s0.peer_limit(b),
        peer_step(p.s3, p.s4, Seq::<SpecStreamEvent>::empty()),
        peer_step_by(p.s4, p.s5, Seq::<SpecStreamEvent>::empty(), None, Some(0)),
        peer_step(p.s5, p.s6, Seq::<SpecStreamEvent>::empty()),
        judges_kept(p.s3, p.s4),
        judges_kept(p.s4, p.s5),
        judges_kept(p.s5, p.s6),
        grants_kept(p.s3, p.s4),
        grants_kept(p.s4, p.s5),
        grants_kept(p.s5, p.s6),
        grants_from(p.s1.grants_spec(), w.tp_peer@),
{
    lemma_peer_quiet(p.s3, p.s4);
    lemma_peer_app(p.s4, p.s5, None, Some(0), None);
    lemma_peer_quiet(p.s5, p.s6);
}

/// `conn_inv` of a view whose CRYPTO state is fresh and whose streams, if any, keep the limits of `tp`.
proof fn lemma_sat_open_inv1(z: SpecConn, tp: TransportParams)
    requires
        sat_crx(z.crypto.crx_i),
        sat_crx(z.crypto.crx_h),
        sat_crx(z.crypto.crx_1),
        z.hs.ids@.client_scid.len() == 0,
        z.hs.local_tp == tp,
        server_tp_wf(tp@),
        local_tp_ok(tp@),
        z.streams.streams matches Some(s) ==> s.wf() && s.peer_limit(true) == tp.initial_max_streams_bidi
            && s.peer_limit(false) == tp.initial_max_streams_uni
            && (z.hs.peer_tp matches Some(q) && grants_from(s.grants_spec(), q@)),
        z.live.complete && z.lc.lc.phase_spec() is Open ==> z.streams.streams is Some,
        z.streams.events.len() <= EV_CAP,
        crate::streams::ev_bytes(z.streams.events) <= crate::streams::EV_DATA_CAP as nat,
        z.cids.cid_updates.len() <= crate::conn::CID_UPDATES_CAP,
        // QS-G (QSG-G1).
        z.live.complete ==> !z.live.live_i && !z.live.live_h,
        z.live.complete && z.lc.lc.phase_spec() is Open ==> z.hs.peer_tp is Some,
        z.live.live_i ==> z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        // QS-G (G10).
        z.streams.dead is None,
        sat_ctx(z.crypto.ctx_i),
        sat_ctx(z.crypto.ctx_h),
        z.cids.cid_updates.len() == 0,
        crate::conn::n9_polled(z),
        z.out_log.len() == 0,
        z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        z.spaces.recv_i.received_pns() == Set::<u64>::empty(),
        sat_got_1(z),
        z.paths.paths.ids().len() > 0,
        z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty(),
        forall|q: u64, i: int| #[trigger] z.paths.paths.has(q) && 0 <= i < z.paths.paths.path(q).amp_trace.len()
            ==> #[trigger] z.paths.paths.path(q).amp_trace[i] is Recv,
        // RFC 9002 §7.7: one packet sent at most, so the allowance has room.
        z.rs matches Some(v) ==> !crate::api::recovery::burst_spent(v),
        crate::rfc_conn::conn_tied(z),
    ensures
        conn_inv(z),
{
    reveal(crate::api::recovery::burst_ok);
    lemma_sat_got(z);
    crate::api_spec::p6::lemma_resp_ratio_empty(z);
    crate::api_spec::p6::lemma_sends_none(z);
    crate::api_spec::cid_hist::lemma_cid_reuse_empty(z);
    crate::api_spec::sent_log::lemma_sent_none(z);
    super::trans::lemma_v_pto_pos(z);
    crate::conn::lemma_cids_inv_polled(z);
    lemma_sat_crypto(z);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_sent(z, PacketKind::OneRtt);
    if let Some(s) = z.streams.streams {
        s.lemma_removed_released();
        // QS-G (G10): the streams' measure is within `rx_cap` (as `Connection::lemma_rx_measure`).
        s.lemma_measure();
        assert(crate::streams::max_entries() * (2058 * crate::streams::kw()) <= crate::streams::max_entries() * (1
            + 2058 * crate::streams::kw()) + 1) by (nonlinear_arith);
        assert(crate::streams::max_entries() * (1 + 2058 * crate::streams::kw()) + 1 >= 0) by (nonlinear_arith);
    }
}

/// N4's data bytes for the trace's two event queues: each weighs at most the pump's budget plus one (`h3s_events_load`),
/// which counts its payload bytes.
proof fn lemma_sat_ev_data(tp: TransportParams, tp_peer: TransportParams, p: SatOpenParts)
    requires
        sat_open_streams_of(tp, tp_peer, p),
    ensures
        crate::streams::ev_bytes(p.ev1) <= crate::streams::EV_DATA_CAP as nat,
        crate::streams::ev_bytes(p.evb) <= crate::streams::EV_DATA_CAP as nat,
        crate::streams::ev_bytes(Seq::<StreamEvent>::empty()) == 0,
{
    let e = Seq::<SpecStreamEvent>::empty();
    assert(event_views(Seq::<StreamEvent>::empty()) =~= e);
    assert(e + ev_pushed(Seq::<StreamEvent>::empty(), p.ev1) =~= ev_pushed(Seq::<StreamEvent>::empty(), p.ev1));
    assert(e + ev_pushed(Seq::<StreamEvent>::empty(), p.evb) =~= ev_pushed(Seq::<StreamEvent>::empty(), p.evb));
    crate::streams::lemma_events_load_eq(event_views(p.ev1));
    crate::streams::lemma_events_load_eq(event_views(p.evb));
    assert(crate::crypto_count::frame_load(sat_frame()) == 2);
    assert(crate::streams::EV_DATA_CAP == 0x10_0000);
    assert(crate::conn::B_PUMP == 4096);
}

/// Each view's streams judge the next frame by its logs (`conn_tied`): the first by what `Streams::new` made, each other
/// by the op that made it.
proof fn lemma_sat_open_tied(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_tied(w.zp),
        crate::rfc_conn::conn_tied(w.zq),
        crate::rfc_conn::conn_tied(w.zo),
        crate::rfc_conn::conn_tied(w.zy),
        crate::rfc_conn::conn_tied(w.zx),
        crate::rfc_conn::conn_tied(w.zs),
        crate::rfc_conn::conn_tied(w.zr),
        crate::rfc_conn::conn_tied(w.ze),
        crate::rfc_conn::conn_tied(w.zb),
        crate::rfc_conn::conn_tied(w.zw),
        crate::rfc_conn::conn_tied(w.zt),
        crate::rfc_conn::conn_tied(w.zu),
        crate::rfc_conn::conn_tied(w.zc),
        crate::rfc_conn::conn_tied(w.za),
        crate::rfc_conn::conn_frames_lawful(w.zy, w.zs, None),
{
    use crate::rfc_conn::*;
    // Every view has the first one's CRYPTO streams, all empty.
    assert forall|z: SpecConn| z.crypto == w.zp.crypto implies #[trigger] levels_fresh(crate::conn::rxq_of(z)) by {
        assert forall|k: PacketKind| (#[trigger] crate::conn::rxq_of(z).crx(k)).wf() && crate::conn::rxq_of(z).crx(k).inserted_frames().len() == 0 by {
            assert(crate::conn::rxq_of(z).crx(k) == crate::conn::rxq_of(w.zp).crx(k));
        }
    }
    assert(levels_fresh(crate::conn::rxq_of(w.zq)) && levels_fresh(crate::conn::rxq_of(w.zo)) && levels_fresh(crate::conn::rxq_of(w.zy)));
    assert(levels_fresh(crate::conn::rxq_of(w.zs)) && levels_fresh(crate::conn::rxq_of(w.zr)) && levels_fresh(crate::conn::rxq_of(w.ze)));
    assert(levels_fresh(crate::conn::rxq_of(w.zb)) && levels_fresh(crate::conn::rxq_of(w.zw)) && levels_fresh(crate::conn::rxq_of(w.zt)));
    assert(levels_fresh(crate::conn::rxq_of(w.zu)));
    lemma_fresh_tied(w.zp);
    lemma_fresh_tied(w.zq);
    lemma_fresh_tied(w.zo);
    lemma_fresh_tied(w.zy);
    lemma_sat_open_judged(w, p);
    let _ = lemma_dgram_tied(w.zy, w.zs, 0, 1200, 0, seq![w.pkt], None);
    lemma_sat_open_pump(w, p);
    lemma_sat_open_app(w, p);
    lemma_sat_open_limits(w, p);
    lemma_same_pns_tied(w.zs, w.zr);
    crate::conn::lemma_poll_judges(w.zr, w.ze);
    lemma_same_pns_tied(w.zr, w.ze);
    lemma_same_pns_tied(w.ze, w.zb);
    lemma_same_pns_tied(w.zb, w.zw);
    lemma_same_pns_tied(w.zw, w.zt);
    lemma_same_pns_tied(w.zt, w.zu);
    lemma_lawful_new(w.zx);
    crate::api_spec::credit::lemma_credit_new(w.zx);
    lemma_lawful_same(w.zu, w.zc);
    lemma_lawful_same(w.zu, w.za);
    assert(w.zu.rx_log.take(w.zu.rx_log.len() as int) =~= w.zu.rx_log);
    crate::api_spec::credit::lemma_credit_same(w.zu, w.zc);
    crate::api_spec::credit::lemma_credit_same(w.zu, w.za);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_inv(w),
{
    reveal(conn_sat_open_inv);
    lemma_sat_open_inv_a(w, p);
    lemma_sat_open_inv_b(w, p);
    lemma_sat_open_inv_c(w, p);
}

/// `lemma_sat_open_inv`'s first seven views (split for the rlimit: one seed in five ran out at fourteen).
proof fn lemma_sat_open_inv_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zp),
        conn_inv(w.zq),
        conn_inv(w.zo),
        conn_inv(w.zy),
        conn_inv(w.zx),
        conn_inv(w.zs),
        conn_inv(w.zr),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, w.tp_peer, p);
    lemma_sat_open_tied(w, p);
    let tp = w.tp;
    let l = w.zs.rx_log;
    assert(l[w.zy.rx_log.len() as int] == l.last() && crate::rfc_acks::rx_has(l, PacketKind::OneRtt, 0));
    lemma_sat_open_inv1(w.zp, tp);
    lemma_sat_open_inv1(w.zq, tp);
    lemma_sat_open_inv1(w.zo, tp);
    lemma_sat_open_inv1(w.zy, tp);
    lemma_sat_open_inv1(w.zx, tp);
    lemma_sat_open_inv1(w.zs, tp);
    lemma_sat_open_inv1(w.zr, tp);
}

/// `lemma_sat_open_inv`'s next four views.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.ze),
        conn_inv(w.zb),
        conn_inv(w.zw),
        conn_inv(w.zt),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, w.tp_peer, p);
    lemma_sat_open_tied(w, p);
    let tp = w.tp;
    let l = w.zs.rx_log;
    assert(l[w.zy.rx_log.len() as int] == l.last() && crate::rfc_acks::rx_has(l, PacketKind::OneRtt, 0));
    lemma_sat_open_inv1(w.ze, tp);
    lemma_sat_open_inv1(w.zb, tp);
    lemma_sat_open_inv1(w.zw, tp);
    lemma_sat_open_inv1(w.zt, tp);
}

/// The last three.
proof fn lemma_sat_open_inv_c(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zu),
        conn_inv(w.zc),
        conn_inv(w.za),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, w.tp_peer, p);
    lemma_sat_open_tied(w, p);
    let tp = w.tp;
    lemma_sat_open_inv1(w.zu, tp);
    lemma_sat_open_inv1(w.zc, tp);
    lemma_sat_open_inv1(w.za, tp);
}

proof fn lemma_sat_open_evidence(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_evidence(w),
{
    reveal(conn_sat_open_evidence);
    assert(p.s2.is_released(0));
}

/// A step that leaves the view as it is: the streams' step (`peer_step` with nothing pushed) and the peer limits.
proof fn lemma_sat_refl(z: SpecConn, s: Streams)
    requires
        z.streams.streams == Some(s),
        s.wf(),
    ensures
        conn_peer_step(z, z),
        forall|src: ISet<SpecFrame>| #[trigger] hist_step(s, s, src, None),
        conn_limits_kept(z, z),
{
    assert forall|src: ISet<SpecFrame>| #[trigger] hist_step(s, s, src, None) by {
        lemma_hist_same(s, s, src);
    }
    let e = z.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    lemma_peer_step_refl(s, ev_pushed(e, e));
}

/// An Open, complete view with fresh CRYPTO, spaces, timers and CIDs, and well-formed streams: what
/// `conn_sat_open_at`'s witnesses read.
pub open spec fn sat_open_ready(z: SpecConn, tp_peer: TransportParams) -> bool {
    &&& z.lc.lc.phase_spec() is Open
    &&& z.live == SpecLive { live_i: false, live_h: false, complete: true }
    &&& z.hs.peer_tp == Some(tp_peer)
    &&& z.hs.local_tp.max_idle_timeout == 0
    &&& tp_peer.max_idle_timeout == 0
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.sent_i.next_pn_spec() == 0
    &&& z.spaces.sent_h.next_pn_spec() == 0
    &&& z.spaces.sent_1.next_pn_spec() == 0
    &&& z.rs is Some
    &&& z.rs matches Some(v) ==> v.space_count[1] == 0 && v.space_count[2] == 0 && v.probes_owed == rec_init(0).probes_owed
        && v.loss_time == rec_init(0).loss_time && !crate::api::recovery::burst_spent(v)
        && crate::api::recovery::rec_limited(v, 0)
    &&& z.spaces.recv_i.eliciting_since_ack() == 0
    &&& z.spaces.recv_h.eliciting_since_ack() == 0
    &&& z.spaces.recv_1.eliciting_since_ack() == 0
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.path(0).challenge is None
    &&& z.paths.paths.path(0).responses.len() == 0
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.entries()[0].2 is None
    &&& z.streams.streams matches Some(s) && s.wf()
    &&& z.streams.dead is None
    &&& z.polled.len() == 0
}

/// No timer at all on a ready view: no idle timeout negotiated, no ACK owed, nothing in flight, no challenge.
proof fn lemma_sat_open_timers(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
    ensures
        z.v_idle_term() is None,
        forall|k: PacketKind| #[trigger] z.v_ack_term(k) is None,
        forall|k: PacketKind| #[trigger] z.v_rs_term(k) is None,
        forall|q: PathId| #[trigger] z.paths.paths.has(q) ==> !timed(z.paths.paths.path(q)),
        forall|t: u64| #[trigger] z.v_timers_later(t),
        forall|t: u64| #[trigger] z.v_acks_later(t),
        z.v_timers_cover(None),
        z.v_rec_armed(None),
        z.v_ld_alone(None),
        forall|t: u64| #[trigger] z.v_pto_timed(z, t),
{
    assert forall|q: PathId| #[trigger] z.paths.paths.has(q) implies q == 0 by {
        assert(z.paths.paths.ids().contains(q));
    }
    assert forall|k: PacketKind| #[trigger] z.v_ack_term(k) is None by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    // The recovery's timers: Initial and Handshake are not live, and 1-RTT has no record and no loss time.
    super::unfold::lemma_unfold_v_ld_env(z);
    assert forall|k: PacketKind| #[trigger] z.v_rs_term(k) is None by {
        super::unfold::lemma_unfold_v_rs_term(z, k);
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    // The one timer over them does not run, so no PTO fires at any time.
    super::unfold::lemma_unfold_v_ld_timer(z);
    assert forall|k: PacketKind| !#[trigger] z.v_rec_waits(k) by {
        super::unfold::lemma_unfold_v_rec_waits(z, k);
    }
    assert forall|k: PacketKind| !#[trigger] z.v_rec_due(k) by {
        super::unfold::lemma_unfold_v_rec_due(z, k);
    }
    assert forall|t: u64| #[trigger] z.v_pto_timed(z, t) by {
        if let Some(v) = z.rs {
            let u = if t > z.v_now_spec() { t } else { z.v_now_spec() };
            assert forall|k: PacketKind| crate::conn::later(#[trigger] crate::api::ld_timer::ld_term(v, z.v_ld_env(), k), u) by {
                super::unfold::lemma_unfold_v_rs_term(z, k);
                assert(z.v_rs_term(k) is None);
            }
            crate::api::ld_timer::lemma_pto_quiet(v, z.v_ld_env(), u);
        }
    }
}

/// A recovery with one 1-RTT record in flight and no probe owed.
pub open spec fn sat_rec_1rtt() -> crate::api_spec::conn_api::SpecRecovery {
    crate::api_spec::conn_api::SpecRecovery { space_count: seq![0, 0, 1], records_total: 1, ..rec_init(0) }
}

/// QC6-CUT4 (class C7): `next_timeout_ok`'s liveness clause is not vacuous. On the Open witness's last view on a path with room
/// (`sat_probe_paths`) with a 1-RTT record in flight on `rs`, the 1-RTT timer is due, and `None` (no timer) does not meet the relation.
pub proof fn lemma_rec_armed_nonvacuous(w: SatOpen, p: SatOpenParts, pp: crate::path::Paths)
    requires
        sat_open_base(w, p),
        sat_probe_paths_ok(pp),
    ensures
        ({
            let z = SpecConn { paths: SpecPaths { paths: pp, ..w.zu.paths }, rs: Some(sat_rec_1rtt()), ..w.zu };
            &&& z.v_rec_due(PacketKind::OneRtt)
            &&& !next_timeout_ok(z, None)
        }),
{
    let z = SpecConn { paths: SpecPaths { paths: pp, ..w.zu.paths }, rs: Some(sat_rec_1rtt()), ..w.zu };
    lemma_sat_open_evidence(w, p);
    assert(z.v_live(PacketKind::OneRtt) == w.zu.v_live(PacketKind::OneRtt));
    assert(z.v_phase_spec() == w.zu.v_phase_spec());
    let k = PacketKind::OneRtt;
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_active_dcid_spec(z);
    super::unfold::lemma_unfold_v_header_bytes_spec(z, k);
    super::unfold::lemma_unfold_v_room_spec(z, k, z.v_left_for_ack() as nat);
    super::unfold::lemma_unfold_v_pto_blocked_spec(z, k);
    assert(!z.v_pto_blocked_spec(k));
    assert(crate::api::recovery::bl_count(sat_rec_1rtt(), PacketKind::OneRtt) == 0);
    super::unfold::lemma_unfold_v_rec_due(z, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_rs_term(z, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_ld_env(z);
    assert(crate::api::ld_timer::rfc_loss_time_and_space(sat_rec_1rtt(), z.v_ld_env()) is None);
    assert(z.v_rec_due(PacketKind::OneRtt));
    assert(!z.v_rec_armed(None));
}

/// A recovery owing one 1-RTT probe (RFC 9002 §6.2.4), nothing recorded.
pub open spec fn sat_rec_probe() -> crate::api_spec::conn_api::SpecRecovery {
    crate::api_spec::conn_api::SpecRecovery { probes_owed: seq![0, 0, 1], ..rec_init(0) }
}

/// What `sat_probe_paths` gives: one path, active, that received a 1200-byte datagram (§8.1: a 3600-byte budget),
/// with an empty peer CID and no failed MTU check.
pub open spec fn sat_probe_paths_ok(pp: crate::path::Paths) -> bool {
    &&& pp.ids() == seq![0u64]
    &&& pp.active_spec() == 0
    &&& pp.path(0).budget == 3600
    &&& pp.path(0).dcid == Some(Seq::<u8>::empty())
    &&& !pp.path(0).mtu_failed
}

/// QC6CUT5-R1: `conn_step_poll_transmit`'s probe clause is not vacuous. The Open witness's last view, on a path with
/// room and owing a 1-RTT probe: the probe fits, so `poll_transmit` may not return `None` from it.
pub proof fn lemma_probes_out_nonvacuous(w: SatOpen, p: SatOpenParts, pp: crate::path::Paths)
    requires
        sat_open_base(w, p),
        sat_probe_paths_ok(pp),
    ensures
        ({
            let z = SpecConn { paths: SpecPaths { paths: pp, ..w.zu.paths }, rs: Some(sat_rec_probe()), ..w.zu };
            &&& z.lc.lc.phase_spec() is Open
            &&& z.v_probe_fits(PacketKind::OneRtt)
            &&& z.v_probe_owed_spec(PacketKind::OneRtt)
            &&& forall|o: SpecConn, now: u64| !conn_step_poll_transmit(o, z, now, None)
        }),
{
    let z = SpecConn { paths: SpecPaths { paths: pp, ..w.zu.paths }, rs: Some(sat_rec_probe()), ..w.zu };
    lemma_sat_open_evidence(w, p);
    let k = PacketKind::OneRtt;
    super::unfold::lemma_unfold_v_live(z, k);
    super::unfold::lemma_unfold_v_sent(z, k);
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_active_dcid_spec(z);
    super::unfold::lemma_unfold_v_header_bytes_spec(z, k);
    super::unfold::lemma_unfold_v_room_spec(z, k, z.v_left_for_ack() as nat);
    super::unfold::lemma_unfold_v_probe_fits(z, k);
    super::unfold::lemma_unfold_v_probe_owed_spec(z, k);
    super::unfold::lemma_unfold_v_probes_out(z);
    assert(z.spaces == w.zs.spaces);
    assert(z.spaces.sent_1 == w.zp.spaces.sent_1);
    assert(z.spaces == (SpecSpaces { recv_1: w.zs.spaces.recv_1, ..w.zp.spaces }));
    assert(z.live == w.zo.live);
    assert(z.v_left_for_ack() == 1200);
    assert(z.v_header_bytes_spec(k) == 1);
    assert(z.v_probe_fits(k));
    assert(!z.v_probes_out());
}

/// The witnesses that leave a ready view as it is.
proof fn lemma_sat_open_at(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
    ensures
        conn_sat_open_at(z, tp_peer),
{
    crate::conn::lemma_judged_empty(z, z, 1, 0, None);
    crate::rfc_conn::lemma_lawful_none(z, z);
    crate::rfc_conn::lemma_logged_none(z, z, 1, 0, 0, Seq::empty(), None);
    reveal(conn_sat_open_at);
    reveal(crate::api::recovery::burst_ok);
    reveal(crate::api_spec::frame_fx::dgram_fx);
    crate::conn::lemma_cids_inv_polled(z);
    super::unfold::lemma_unfold_v_updates_spec(z);
    assert(z.cids.cid_updates =~= Seq::<crate::route::CidUpdate>::empty());
    crate::conn::lemma_fold_empty(z.cids.routed_g);
    let s = z.streams.streams->0;
    crate::conn::lemma_rec_kept_refl(z);
    lemma_sat_rx_quiet(z, z, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec());
    lemma_sat_refl(z, s);
    lemma_sat_crypto(z);
    lemma_sat_open_timers(z, tp_peer);
    // QC6CUT5-R1: no probe is owed.
    super::unfold::lemma_unfold_v_probes_out(z);
    assert forall|k: PacketKind| !#[trigger] z.v_probe_owed_spec(k) by {
        super::unfold::lemma_unfold_v_probe_owed_spec(z, k);
    }
    reveal(SpecConn::v_read_same);
    lemma_sat_took(z, z, 1, Seq::empty());
    assert(!z.paths.paths.has(1));
    assert(Seq::<crate::route::CidUpdate>::empty().skip(0) =~= Seq::<crate::route::CidUpdate>::empty());
    assert forall|t: [u8; 16]| !crate::cid::reset_match(z.cids.peer_cids.entries(), t@) by {
        let e = z.cids.peer_cids.entries();
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).3 || !crate::cid::tok_is(e[i].2, t@) by {
            assert(i == 0);
        }
    }
}

/// `poll_transmit`'s witness that leaves a ready view as it is: ruling POLLC-R1, `None` only where no stream frame is
/// owed (the trace's last view owes a RESET_STREAM, so its witness is the first ready view's).
proof fn lemma_sat_open_tx(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
        z.paths.paths.path(0).budget == 0,
    ensures
        conn_step_poll_transmit(z, z, 0, None),
{
    // No byte may go, so no owed frame fits.
    let k1 = PacketKind::OneRtt;
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_room_spec(z, k1, z.v_left_for_ack() as nat);
    super::unfold::lemma_unfold_v_stream_fits(z);
    super::unfold::lemma_unfold_v_done_state(z);
    reveal(crate::api::recovery::burst_ok);
    super::unfold::lemma_unfold_v_streams_out(z);
    crate::conn::lemma_cids_inv_polled(z);
    super::unfold::lemma_unfold_v_stream_fits(z);
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_active_dcid_spec(z);
    super::unfold::lemma_unfold_v_header_bytes_spec(z, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_room_spec(z, PacketKind::OneRtt, z.v_left_for_ack() as nat);
    super::unfold::lemma_unfold_v_updates_spec(z);
    assert(z.cids.cid_updates =~= Seq::<crate::route::CidUpdate>::empty());
    crate::conn::lemma_fold_empty(z.cids.routed_g);
    let s = z.streams.streams->0;
    crate::conn::lemma_rec_kept_refl(z);
    crate::conn::lemma_credits_view_same(z);
    lemma_sat_rx_quiet(z, z, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec());
    lemma_sat_refl(z, s);
    lemma_sat_crypto(z);
    lemma_sat_open_timers(z, tp_peer);
    // QC6CUT5-R1: no probe is owed.
    super::unfold::lemma_unfold_v_probes_out(z);
    assert forall|k: PacketKind| !#[trigger] z.v_probe_owed_spec(k) by {
        super::unfold::lemma_unfold_v_probe_owed_spec(z, k);
    }
    reveal(SpecConn::v_read_same);
    assert(!z.paths.paths.has(1));
    assert(Seq::<crate::route::CidUpdate>::empty().skip(0) =~= Seq::<crate::route::CidUpdate>::empty());
    assert forall|t: [u8; 16]| !crate::cid::reset_match(z.cids.peer_cids.entries(), t@) by {
        let e = z.cids.peer_cids.entries();
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).3 || !crate::cid::tok_is(e[i].2, t@) by {
            assert(i == 0);
        }
    }
}

/// `accept`, then `on_peer_params` and `on_handshake_complete`'s Ok paths, and its close for an ALPN that is not h3.
proof fn lemma_sat_open_hs(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(sat_first(w.zp.v_odcid_spec())),
        conn_step_accept(sat_first(w.zp.v_odcid_spec()), 1200, 0, 0, sat_rand(), w.tp, Some(w.zp)),
        conn_step_on_peer_params(w.zp, w.zq, w.tp_peer, 0),
        conn_step_on_handshake_complete(w.zq, w.zo, sat_h3(), 0, sat_rand()),
        conn_step_on_handshake_complete(w.zq, w.zx, sat_h2(), 0, sat_rand()),
{
    lemma_sat_only_path0(w.zp);
    crate::conn::lemma_cids_inv_polled(w.zq);
    crate::conn::lemma_rec_kept_same(w.zp, w.zq);
    crate::conn::lemma_rec_kept_same(w.zq, w.zo);
    crate::conn::lemma_rec_kept_same(w.zq, w.zx);
    lemma_sat_crypto(w.zp);
    lemma_sat_crypto(w.zq);
    super::unfold::lemma_unfold_v_done_state(w.zq);
    super::unfold::lemma_unfold_v_done_state(w.zo);
    super::unfold::lemma_unfold_v_done_state(w.zx);
    let (zp, zq) = (w.zp, w.zq);
    assert(zp.v_client_scid_spec() =~= Seq::<u8>::empty());
    lemma_sat_accept_tp(zp, w.tp);
    assert(zp.v_out_log() =~= Seq::<crate::datagram::SpecOutDatagram>::empty());
    // on_peer_params: the fresh table is its own `streams_fresh` start.
    let s0 = p.s0;
    crate::conn::lemma_conn_peer_step_open(zp, zq);
    lemma_sat_refl(zq, s0);
    assert(sat_h2()[1] != sat_h3()[1]);
}

/// `on_datagram`'s recovery clause for the witness's one packet: recorded, so one event, its new burst allowance.
proof fn lemma_sat_rx_one(o: SpecConn, n: SpecConn, pkt: SpecPlain, now: u64, tp: crate::api::recovery::AckTp)
    requires
        o.rs == Some(sat_v1()),
        n.rs == Some(sat_v1b()),
        n.live == o.live,
        n.spaces == (SpecSpaces { recv_1: n.spaces.recv_1, ..o.spaces }),
        o.spaces.recv_1.received_pns() == Set::<u64>::empty(),
        n.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0),
        o.v_has_path(0),
        forall|q: u64| #[trigger] o.v_has_path(q) && q != o.hs.hs_path
            ==> n.paths.paths.state_spec(q) == o.paths.paths.state_spec(q),
        pkt.kind is OneRtt,
        pkt.pn == 0,
        pkt.frames == seq![sat_frame()],
    ensures
        crate::conn::rx_rec_steps(o.rs, n.rs, 0, seq![pkt], now, tp, n.v_rx_rec_req(o, 0)),
        crate::conn::rx_burst_step(o.rs, n.rs, n.v_rx_rec_req(o, 0)),
{
    use crate::conn::{lemma_rx_rec_steps_unfold, rx_ev_recorded, rx_evs_in_order, rx_rec_chain, rx_rec_complete, rx_rec_ev_ok, RxRecEv};
    let req = n.v_rx_rec_req(o, 0);
    let packets = seq![pkt];
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_rx_rec_req(n, o, 0);
    assert forall|k: PacketKind, pn: u64| #[trigger] (req.recorded)((k, pn)) <==> k is OneRtt && pn == 0 by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(n, k);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(o, k);
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(n, PacketKind::Initial);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(o, PacketKind::Initial);
    assert((req.recorded)((PacketKind::OneRtt, 0u64)));
    let (v, w) = (sat_v1(), sat_v1b());
    let evs = seq![RxRecEv::Burst(0nat)];
    let t = seq![v, w];
    assert(rx_rec_ev_ok(v, w, evs[0], 0, packets, now, tp));
    assert(rx_evs_in_order(packets, evs));
    assert(evs.contains(evs[0]));
    assert(rx_rec_complete(evs, 0, packets, req)) by {
        assert forall|k: PacketKind, pn: u64| #[trigger] (req.recorded)((k, pn)) implies exists|i: int| {
            &&& 0 <= i < packets.len()
            &&& #[trigger] packets[i].kind == k
            &&& packets[i].pn == pn
            &&& forall|j: int| 0 <= j < packets[i].frames.len() && #[trigger] packets[i].frames[j] is Ack
                ==> evs.contains(RxRecEv::Ack(i as nat, j as nat))
            &&& evs.contains(RxRecEv::Burst(i as nat))
        } by {
            assert(packets[0].kind == k);
        }
    }
    assert(rx_rec_chain(v, w, evs, t, 0, packets, now, tp, req));
    lemma_rx_rec_steps_unfold(o.rs, n.rs, 0, packets, now, tp, req);
}

/// The witness's datagram, frame by frame (api_spec/frame_fx.rs): counted, its STREAM frame processed, its packet
/// recorded.
proof fn lemma_sat_dgram_fx(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::api_spec::frame_fx::dgram_fx(w.zy, w.zs, 0, 1200, seq![w.pkt]),
{
    use crate::api_spec::frame_fx::*;
    let (o, n, k) = (w.zy, SpecConn { rx_log: w.zy.rx_log, ..w.zs }, w.pkt);
    // Counted (and the new allowance), then the frame, then the record.
    let a = SpecConn { paths: n.paths, rs: n.rs, ..o };
    let m = SpecConn { streams: n.streams, ..a };
    assert(o.streams.events =~= Seq::<StreamEvent>::empty());
    assert(path_only(o, a));
    assert(frame_fx(a, m, 0, k.dcid, sat_frame())) by { reveal(frame_fx); }
    lemma_frames_fx_nil(a, 0, k.dcid);
    lemma_frames_fx_push(a, a, m, 0, k.dcid, Seq::empty(), sat_frame());
    assert(Seq::<SpecFrame>::empty().push(sat_frame()) =~= k.frames);
    assert(k.frames.take(1) =~= k.frames);
    lemma_frames_done(a, m, 0, k.dcid, k.frames, 1);
    assert(packet_recorded(m, n, k)) by {
        reveal(packet_recorded);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(n, PacketKind::OneRtt);
        lemma_marks_refl(m.cids.peer_cids);
    }
    lemma_packet_fx(a, m, n, 0, k);
    assert(o.v_gate_spec(0, 1200, k)) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_gate_spec(o, 0, 1200, k);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(o, PacketKind::OneRtt);
        let l = o.cids.local_cids.active_spec();
        assert(l[0].1@ == k.dcid);
        reveal_with_fuel(crate::api_spec::conn_vocab::v_count_ch, 2);
        assert(o.paths.paths.path(0) == fresh_path(0));
    }
    lemma_one_fx(o, a, n, 0, 1200, k.dcid, k);
    let ps = seq![k];
    lemma_pkts_fx_nil(o, 0, 1200, k.dcid);
    lemma_pkts_fx_push(o, o, n, 0, 1200, k.dcid, Seq::empty(), k);
    assert(Seq::<SpecPlain>::empty().push(k) =~= ps);
    assert(ps.take(1) =~= ps);
    lemma_pkts_done(o, n, 0, 1200, ps, 1);
    reveal(dgram_fx);
}

/// The send of nothing before the datagram (split from `lemma_sat_open_dgram` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_send(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_poll_transmit(w.zo, w.zy, 0, None),
{
    reveal(crate::api::recovery::burst_ok);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    // The send is the recovery's alone: `zy` is `zo` but for `rs`, which no accessor of the relation reads.
    assert(sat_open_ready(w.zo, w.tp_peer));
    lemma_sat_open_at(w.zo, w.tp_peer);
    lemma_sat_open_tx(w.zo, w.tp_peer);
    super::unfold::lemma_unfold_v_done_state(w.zo);
    super::unfold::lemma_unfold_v_done_state(w.zy);
    assert(conn_step_poll_transmit(w.zo, w.zy, 0, None));
}

/// The datagram that opened stream 0: counted on path 0 (RFC 9000 §8.1), the connection still open.
proof fn lemma_sat_open_dgram(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(w.pkt),
        conn_step_on_datagram(w.zy, w.zs, 0, 1200, seq![w.pkt], None, 0, sat_rand()),
{
    reveal(crate::api::recovery::burst_ok);
    crate::conn::lemma_cids_inv_polled(w.zy);
    let (zo, zs) = (w.zy, w.zs);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    assert(crate::conn::conn_rec_kept(w.zy, w.zs));
    assert forall|q: u64| #[trigger] w.zy.v_has_path(q) && q != w.zy.hs.hs_path implies w.zs.paths.paths.state_spec(q)
        == w.zy.paths.paths.state_spec(q) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(w.zy, q);
        assert(w.zy.paths.paths.ids().contains(q));
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(w.zy, 0);
    assert(w.zy.paths.paths.ids()[0] == 0u64);
    lemma_sat_rx_one(w.zy, w.zs, w.pkt, w.zs.v_now_spec(), w.zy.v_peer_ack_tp_spec());
    lemma_sat_dgram_fx(w, p);
    lemma_sat_took_one(w.zy, w.zs, w.pkt, w.zs.v_now_spec(), w.zy.v_peer_ack_tp_spec());
    assert(spec_frame_type(sat_frame()) == 0x0a) by {
        assert(0x08u64 | 0u64 | 0x02u64 | 0u64 == 0x0au64) by (bit_vector);
    }
    assert(frames_received(w.pkt.frames, PacketKind::OneRtt)) by {
        assert forall|i: int| 0 <= i < w.pkt.frames.len() implies #[trigger] w.pkt.frames[i] == sat_frame() by {}
    }
    assert(zo.paths.paths.has(0)) by {
        assert(zo.paths.paths.ids()[0] == 0u64);
    }
    assert(zs.v_amp_trace(0).take(1) =~= seq![AmpEv::Recv(1200)]);
    assert(zo.v_amp_trace(0) =~= Seq::<AmpEv>::empty());
    assert(Seq::<AmpEv>::empty().push(AmpEv::Recv(1200)) =~= seq![AmpEv::Recv(1200)]);
    assert(zs.v_amp_trace(0) == seq![AmpEv::Recv(1200)]);
    assert(zs.v_amp_trace(0).len() > zo.v_amp_trace(0).len());
    assert(zs.v_amp_trace(0).take(zo.v_amp_trace(0).len() + 1 as int) == zo.v_amp_trace(0).push(AmpEv::Recv(1200)));
    reveal(recv_counted);
    assert(recv_counted(zo.v_amp_trace(0), zs.v_amp_trace(0), 1200));
    assert(zs.v_crypto_kept_g(zo, plains_crypto(seq![w.pkt])));
    assert(frame_on_datagram(zo, zs));
    // H34F-R3: the frame's step on stream 0, the peer limits kept.
    assert(zo.streams.events =~= Seq::<StreamEvent>::empty());
    assert(conn_peer_step(zo, zs));
    let src = one_rtt_frames(seq![w.pkt]);
    assert(src.contains(sat_frame())) by {
        assert(seq![w.pkt][0].frames[0] == sat_frame());
    }
    lemma_hist_more(p.s0, p.s1, iset![sat_frame()], src, None);
    assert(conn_limits_kept(zo, zs));
    // H34F-R14: the one STREAM frame's event, within the packet's load.
    assert(seq![w.pkt].drop_last() =~= Seq::<SpecPlain>::empty());
    assert(seq![w.pkt].last() == w.pkt);
    assert(crate::crypto_count::plains_load(Seq::<SpecPlain>::empty()) == 0);
    assert(w.pkt.frames.drop_last() =~= Seq::<SpecFrame>::empty());
    assert(w.pkt.frames.last() == sat_frame());
    assert(crate::crypto_count::frames_load(Seq::<SpecFrame>::empty()) == 0);
    assert(crate::crypto_count::frames_load(w.pkt.frames) == crate::crypto_count::frame_load(sat_frame()));
    assert(crate::crypto_count::plains_load(seq![w.pkt]) == 1 + crate::crypto_count::frame_load(sat_frame()));
    assert(h3s_events_load(ev_pushed(zo.streams.events, zs.streams.events)) <= crate::crypto_count::plains_load(seq![w.pkt]));
    assert(crate::conn::conn_rec_kept(zo, zs));
    lemma_sat_open_judged(w, p);
    lemma_sat_open_tied(w, p);
}

/// The datagram's packet passes the gate and its frame breaks no rule (conn/frame_stop.rs).
proof fn lemma_sat_open_judged(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_frames_judged(w.zy, w.zs, 0, 1200, seq![w.pkt], None),
        crate::rfc_conn::conn_rx_logged(w.zy, w.zs, 0, 1200, 0, seq![w.pkt], None),
{
    let (z, zs, k) = (w.zy, w.zs, w.pkt);
    super::unfold::lemma_unfold_v_gate_spec(z, 0, 1200, k);
    super::unfold::lemma_unfold_v_recv(z, k.kind);
    super::unfold::lemma_unfold_v_count_ch(k.frames);
    super::unfold::lemma_unfold_v_count_ch(k.frames.drop_last());
    assert(k.frames.last() == sat_frame());
    assert(z.v_gate_spec(0, 1200, k));
    assert(crate::conn::frame_runs(crate::conn::rxq_of(z), k.kind, k.dcid, k.frames[0], crate::conn::rxq_of(zs))) by {
        reveal(crate::conn::frame_stop);
        reveal(crate::conn::frame_moves);
    }
    super::unfold::lemma_unfold_v_recv(zs, k.kind);
    super::unfold::lemma_unfold_v_now_spec(z);
    super::unfold::lemma_unfold_v_now_spec(zs);
    z.spaces.recv_1.lemma_got_at();
    assert(z.spaces.recv_1.got_at() =~= Map::<u64, u64>::empty()) by {
        assert(z.spaces.recv_1.got_at().dom() =~= Set::<u64>::empty());
    }
    crate::rfc_conn::lemma_logged_one(z, zs, 0, 1200, 0, k);
}

/// The stream ops after the datagram: release, the events polled, one backlog step.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pump(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_release(w.zs, w.zr, 0),
        conn_step_poll_stream_events(w.zr, w.ze, Seq::empty(), w.zr.v_events_spec()),
        conn_step_backlog_step(w.ze, w.zb),
{
    reveal(crate::api::recovery::burst_ok);
    lemma_sat_open_limits(w, p);
    lemma_sat_crypto(w.zs);
    crate::conn::lemma_rec_kept_same(w.zr, w.ze);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    assert(Seq::<StreamEvent>::empty() + w.zr.v_events_spec() =~= w.zr.v_events_spec());
    // The record the pump reports carried no frame.
    super::unfold::lemma_unfold_v_done_state(w.ze);
    super::unfold::lemma_unfold_v_done_state(w.zb);
    reveal(done_rec_to);
}

/// Then an empty write, a reset and a STOP_SENDING.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_app(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_write(w.zb, w.zw, 0, Seq::empty(), false, Ok(0)),
        conn_step_stream_reset(w.zw, w.zt, 0, 0),
        conn_step_stream_stop_sending(w.zt, w.zu, 0, 0),
{
    reveal(crate::api::recovery::burst_ok);
    lemma_sat_open_limits(w, p);
    lemma_sat_crypto(w.zs);
    crate::conn::lemma_rec_kept_same(w.zb, w.zw);
    crate::conn::lemma_rec_kept_same(w.zw, w.zt);
    crate::conn::lemma_rec_kept_same(w.zt, w.zu);
    crate::api::recovery::lemma_sat_rec_chain();
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
    assert(write_fin(0, 0, false, Ok(0)) is None);
    lemma_peer_step_by(p.s3, p.s4, Seq::<SpecStreamEvent>::empty(), None, None);
    lemma_peer_quiet(p.s3, p.s4);
    lemma_peer_app(p.s4, p.s5, None, Some(0), None);
    lemma_peer_quiet(p.s5, p.s6);
    lemma_hist_empty_write(p.s3, p.s4, write_of(0, Seq::empty(), Ok(0)));
    lemma_peer_step_by(p.s5, p.s6, Seq::<SpecStreamEvent>::empty(), None, None);
}

/// The closes from `zu`: the application's (RFC 9000 §10.2) and a TLS alert's (RFC 9001 §4.8).
proof fn lemma_sat_open_close(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_close(w.zu, w.zc, 0x100, true, Seq::empty(), 0),
        conn_step_on_tls_alert(w.zu, w.za, 0x28, 0),
{
    lemma_sat_open_limits(w, p);
    crate::conn::lemma_rec_kept_same(w.zu, w.zc);
    crate::conn::lemma_rec_kept_same(w.zu, w.za);
    lemma_sat_refl(w.zu, p.s6);
    assert(crate::conn::reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    assert forall|q: PathId| #[trigger] w.zu.paths.paths.has(q) implies q == 0 by {
        assert(w.zu.paths.paths.ids().contains(q));
    }
}

/// `conn_sat_open`'s last view answers every op (split from `lemma_sat_open` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_last(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_at(w.zu, w.tp_peer),
{
    lemma_sat_open_inv(w, p);
    lemma_sat_open_limits(w, p);
    assert(sat_open_ready(w.zu, w.tp_peer));
    lemma_sat_open_at(w.zu, w.tp_peer);
}

/// The trace's steps, each from its own lemma.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_trace(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_trace(w),
{
    lemma_sat_open_hs(w, p);
    lemma_sat_open_dgram(w, p);
    lemma_sat_open_send(w, p);
    lemma_sat_open_pump(w, p);
    lemma_sat_open_app(w, p);
    lemma_sat_open_close(w, p);
    reveal(conn_sat_open_trace);
}

/// The trace's last open view is ready (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_zu(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_open_ready(w.zu, w.tp_peer),
{
    hide(conn_inv);
    lemma_sat_open_inv_b(w, p);
    lemma_sat_open_limits(w, p);
}

/// Every conjunct of `conn_sat_open`.
#[verifier::spinoff_prover]
pub proof fn lemma_sat_open(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open(w),
{
    hide(sat_open_base);
    hide(sat_open_ready);
    lemma_sat_open_evidence(w, p);
    lemma_sat_open_inv(w, p);
    lemma_sat_open_trace(w, p);
    lemma_sat_open_zu(w, p);
    lemma_sat_open_at(w.zu, w.tp_peer);
    lemma_sat_open_last(w, p);
}

/// `sat_probe_paths_ok`'s witness, built by `Paths`' own ops (as `sat_ConnApi_open`). Never called; compiled only
/// with `verus_keep_ghost`.
#[cfg(verus_keep_ghost)]
pub fn sat_probe_paths() -> (r: Ghost<crate::path::Paths>)
    ensures
        sat_probe_paths_ok(r@),
{
    let mut paths = crate::path::Paths::new(0);
    proof {
        assert(paths.ids()[0] == 0u64);
    }
    paths.on_recv(0, 1200);
    proof {
        let t = paths.path(0).amp_trace;
        assert(t =~= seq![AmpEv::Recv(1200)]);
        assert(t.drop_last() =~= Seq::<AmpEv>::empty());
        reveal_with_fuel(crate::amp::recv_sum, 2);
        reveal_with_fuel(crate::amp::sent_sum, 2);
        reveal_with_fuel(crate::amp::validated_in, 2);
        assert(crate::amp::recv_sum(t) == 1200);
        assert(crate::amp::sent_sum(t) == 0);
        assert(!crate::amp::validated_in(t));
        paths.lemma_budget_open(0);
        assert(paths.ids()[0] == 0u64);
    }
    let e: Vec<u8> = Vec::new();
    paths.set_dcid(0, Some(e.as_slice()), Ghost(true));
    proof {
        assert(paths.ids()[0] == 0u64);
        assert(e@ =~= Seq::<u8>::empty());
    }
    Ghost(paths)
}

} // verus!
