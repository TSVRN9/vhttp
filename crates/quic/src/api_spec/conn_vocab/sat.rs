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
use crate::crypto_stream::{crypto_contiguous, lemma_backlog3, CryptoStream};
use crate::datagram::plain_wf;
use crate::lifecycle::Phase;
use crate::path::fresh_path;
use crate::payload::PacketKind;
use crate::send_stream::SendStream;
use crate::handshake::local_tp_ok;
use crate::tp::{peer_tp_wf, server_tp_wf, TransportParams};

verus! {

/// A fresh CRYPTO receive stream: read nothing, holds nothing, its `lemma_wf` facts.
pub open spec fn sat_crx(s: CryptoStream) -> bool {
    &&& s.base_spec() == 0
    &&& crypto_contiguous(s) == 0
    &&& s.held_spec() == 0
    &&& s.td_nodes() == 0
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

/// What `sat_ConnApi`'s constructors give of its view `z` (Closing, as `enter_closing` leaves a new `Lifecycle`) and
/// of `zc` (`z`, Closed by `close_silently`).
pub open spec fn sat_base(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams) -> bool {
    &&& z.now == 0
    &&& z.hs.local_tp == tp
    &&& z.hs.peer_tp is None
    &&& z.hs.ids@.odcid.len() == 8
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.path(0) == fresh_path(0)
    &&& z.lc.lc.phase_spec() is Closing
    &&& z.lc.lc.deadline_spec() matches Some(d) && d > 0
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.sent_i.inflight_spec().len() == 0
    &&& z.spaces.sent_h.inflight_spec().len() == 0
    &&& z.spaces.sent_1.inflight_spec().len() == 0
    &&& !z.live.live_i && !z.live.live_h && !z.live.complete
    &&& z.streams.streams is None
    &&& z.streams.dead is None
    &&& z.streams.events.len() == 0
    &&& z.cids.cid_updates.len() == 0
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.entries()[0].2 is None
    &&& z.out_log.len() == 0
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
}

/// `conn_inv` of `z` and `zc`.
proof fn lemma_sat_inv(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_inv(z),
        conn_inv(zc),
{
    lemma_sat_crypto(z);
    lemma_sat_crypto(zc);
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
    crate::conn::lemma_rec_kept_refl(z);
    assert(!z.paths.paths.has(1));
    assert forall|q: u64| #[trigger] z.paths.paths.has(q) implies q == 0 by {
        assert(z.paths.paths.ids().contains(q));
    }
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
    crate::conn::lemma_rec_kept_refl(z);
    lemma_sat_crypto(z);
    lemma_sat_crypto(zc);
}

/// `accept`'s relation: a client Initial with `z`'s DCID accepted into `z`.
proof fn lemma_sat_accept(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        plain_wf(sat_first(z.v_odcid_spec())),
        conn_step_accept(sat_first(z.v_odcid_spec()), 1200, 0, 0, sat_rand(), tp, Some(z)),
{
    lemma_sat_crypto(z);
    assert(z.v_client_scid_spec() =~= Seq::<u8>::empty());
    assert(z.v_out_log() =~= Seq::<crate::datagram::SpecOutDatagram>::empty());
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

} // verus!
