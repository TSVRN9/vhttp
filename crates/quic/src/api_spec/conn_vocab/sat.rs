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
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_record::*;
use crate::api_spec::conn_paths::conn_chals_drawn;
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
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{sat_gone, sat_ldb, sat_ldg, sat_ldi, sat_d2, sat_d3, sat_ld0, sat_ld1, sat_ld2, sat_ld3, sents};
use crate::api_spec::ld_sent;
#[cfg(verus_keep_ghost)]
use crate::api_spec::path_heard::tr;
use crate::conn::RecSt;
use crate::api::recovery::{rec_has_backlog, rec_init, rec_measure, sat_v1};
use crate::conn::{conn_hist_step, conn_turn, conn_turn_served, conn_ld_pumped, conn_limits_kept, conn_peer_step, conn_peer_step_by, conn_release_step, conn_rec_step, packets_frames, streams_fresh, v_rec_backlog, v_rec_measure, write_fin, write_of, conn_peer_inv};
use crate::datagram::SpecPlain;
use crate::frame::{spec_frame_type, SpecFrame};
use crate::payload::frames_received;
use crate::crypto_count::plains_crypto;
use crate::conn::{recv_counted, HsDone};
use crate::path::SpecPath;
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::{is_top, largest_ok};
#[allow(unused_imports)]
use crate::recv_stream::{SpecRecvIn, SpecStreamEvent, StreamEvent, counted, event_views, lemma_recv_push, recv_init, rfc_recv};
use crate::stream_id::{spec_stream_kind, StreamKind};
use crate::streams::*;

verus! {

broadcast use crate::api_spec::ld_run::group_ld_grew;

/// A fresh CRYPTO receive stream: read nothing, holds nothing, its `lemma_wf` facts.
pub open spec fn sat_crx(s: CryptoStream) -> bool {
    &&& s.wf()
    &&& s.base_spec() == 0
    &&& crypto_contiguous(s) == 0
    &&& s.held_spec() == 0
    &&& s.td_nodes() == 0
    &&& s.end_spec() == 0
    &&& s.history() == Seq::<(nat, Seq<u8>)>::empty()
    &&& s.base_spec() <= crypto_contiguous(s) <= s.end_spec()
    &&& forall|p: nat| #[trigger] s.received(p) ==> p < s.end_spec()
    &&& s.end_spec() > 0 ==> s.received((s.end_spec() - 1) as nat)
}

/// A fresh CRYPTO send context: nothing written, held or in its teardown slot.
pub open spec fn sat_ctx(s: SendStream) -> bool {
    &&& s.td_nodes() == 0
    &&& s.ranges_held() == 0
    &&& s.flush_point() == 0
    &&& s.max_spec() == wire::varint::VARINT_MAX
    &&& s.all_written().len() == 0
    &&& forall|o: nat| !#[trigger] s.ackd(o)
    &&& s.wf() && s.reset_spec() is None && !s.fin_written_spec()
}

/// Our parameters are those of a connection accepted after a Retry (`conn_accept_tp`).
pub open spec fn sat_tp_retry(z: SpecConn) -> bool {
    &&& z.hs.local_tp@.original_destination_connection_id is Some
    &&& z.hs.local_tp@.retry_source_connection_id == Some(z.hs.ids@.odcid)
}

/// A lifecycle no close was sent from; a closing one owes its first, an open one records none.
pub open spec fn sat_unsent(l: crate::lifecycle::Lifecycle) -> bool {
    l.closes_spec() == 0 && (l.phase_spec() is Closing ==> l.owed_spec()) && (l.phase_spec() is Open ==> l.close_spec() is None)
}

/// What `sat_ConnApi`'s constructors give of its view `z` (Closing, as `enter_closing` leaves a new `Lifecycle`) and
/// of `zc` (`z`, Closed by `close_silently`, its keys gone).
pub open spec fn sat_base(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams) -> bool {
    &&& z.now == 0
    &&& z.hs.hs_path == 0
    &&& z.paths.paths.wf()
    &&& z.hs.hs_dl == hs_deadline(0)
    &&& z.crypto.tls_left == crate::send_stream::CRYPTO_SEND_CAP
    &&& z.hs.local_tp == tp
    &&& sat_tp_retry(z)
    &&& z.hs.peer_tp is None
    &&& z.hs.ids@.odcid.len() == 8
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.paths.paths.wf()
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& z.paths.paths.path(0) == fresh_path(0)
    &&& z.paths.paths.retired_spec() == Map::<crate::datagram::PathId, SpecPath>::empty()
    &&& z.paths.chal_used == 0
    &&& z.lc.lc.phase_spec() is Closing
    &&& sat_unsent(z.lc.lc) && sat_unsent(zc.lc.lc)
    &&& z.lc.lc.deadline_spec() matches Some(d) && d > 0
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.recv_1.range_count() == 0
    &&& z.spaces.recv_1.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_1.top() is None
    &&& z.spaces.recv_i.received_pns() == Set::<u64>::empty()
    &&& sat_tops(z)
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& z.spaces.sent_i == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.spaces.sent_h == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.spaces.sent_1 == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.live == SpecLive { live_i: true, live_h: true, complete: false }
    &&& z.streams.streams is None
    &&& z.streams.dead is None
    &&& z.streams.events.len() == 0
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& crate::conn::conn_cids_ok(z)
    &&& z.cids.local_cids.sent_spec().len() == 0 && z.cids.local_cids.active_spec().len() == 1
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.current_spec() == z.cids.peer_cids.entries()[0].0
    &&& z.cids.peer_cids.entries()[0].2 is None && z.cids.peer_cids.entries()[0].4 == 0
    &&& z.cids.peer_cids.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (z.hs.ids@.client_scid, None))
    &&& crate::rfc_given::floor_zero(z.cids.peer_cids)
    &&& z.spaces.sent_i.next_pn_spec() == 0
    &&& z.spaces.sent_h.next_pn_spec() == 0
    &&& z.spaces.sent_1.next_pn_spec() == 0
    &&& z.out_log.len() == 0
    &&& z.tls_out == crate::api_spec::crypto_log::SpecTlsOut::none(z.tls_out.key)
    &&& z.rx_log.len() == 0
    &&& z.polled.len() == 0
    // Loss recovery as `accept` starts it.
    &&& z.rs == Some(rec_init(0))
    &&& z.ld == sat_ld0()
    &&& zc == SpecConn {
        lc: SpecLifecycle { lc: zc.lc.lc, ..z.lc },
        live: SpecLive { live_i: false, live_h: false, complete: false },
        rs: Some(sat_gone(1, 1)),
        ld: sat_ldg(),
        ..z
    }
    &&& zc.lc.lc.phase_spec() is Closed
    &&& server_tp_wf(tp@)
    &&& local_tp_ok(tp@)
    &&& peer_tp_wf(tp_peer@)
}

/// None of the CRYPTO data counts as acknowledged, so none does without a packet that had it (`conn_crypt`).
proof fn lemma_sat_unheard(z: SpecConn)
    requires
        sat_ctx(z.crypto.ctx_i),
        sat_ctx(z.crypto.ctx_h),
    ensures
        crate::api_spec::conn_crypt::crypt(z.crypto.ctx_i, z.crypto.ctx_h, z.ld),
{
    crate::api_spec::conn_crypt::lemma_crypt_none(z.crypto.ctx_i, z.crypto.ctx_h, z.ld);
}

proof fn lemma_sat_crypto(z: SpecConn)
    requires
        sat_crx(z.crypto.crx_i),
        sat_crx(z.crypto.crx_h),
        sat_crx(z.crypto.crx_1),
    ensures
        forall|k: PacketKind| (#[trigger] z.v_crx_spec(k)).wf(),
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
        forall|k: PacketKind| #[trigger] z.v_crypto_frames(k) == Seq::<(nat, Seq<u8>)>::empty(),
{
    assert forall|k: PacketKind| #[trigger] z.v_crypto_frames(k) == Seq::<(nat, Seq<u8>)>::empty() by {
        super::unfold::lemma_unfold_v_crypto_frames(z, k);
        super::unfold::lemma_unfold_v_crx_spec(z, k);
    }
    lemma_backlog3(z.crypto.crx_i, z.crypto.crx_h, z.crypto.crx_1);
    assert forall|k: PacketKind| (#[trigger] z.v_crx_spec(k)).wf() by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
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

/// The packet numbers sent, of a view that sent nothing, or `sat_ping`, rise.
proof fn lemma_sat_pns(z: SpecConn)
    requires
        z.out_log.len() == 0 && z.spaces.sent_i.next_pn_spec() == 0 || z.out_log == seq![sat_ping()] && z.spaces.sent_i.next_pn_spec() == 1,
    ensures
        forall|k: PacketKind| #[trigger] crate::conn::pns_ok(crate::conn::log_pns(z.out_log, k), z.v_sent(k).next_pn_spec()),
{
    assert forall|k: PacketKind| #[trigger] crate::conn::pns_ok(crate::conn::log_pns(z.out_log, k), z.v_sent(k).next_pn_spec()) by {
        super::unfold::lemma_unfold_v_sent(z, k);
        reveal_with_fuel(crate::conn::log_pns, 2);
        reveal_with_fuel(crate::conn::packets_pns, 2);
        if z.out_log.len() > 0 {
            assert(z.out_log.drop_last() =~= Seq::<SpecOutDatagram>::empty());
            assert(sat_ping().packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
        }
    }
}

/// The witnesses' histories have the one controller, of slot 0.
proof fn lemma_sat_one_slot(r: crate::api_spec::ld_run::LdRun)
    requires
        crate::api_spec::ld_told::sat_run(r),
    ensures
        forall|x: PathId| #[trigger] r.now_state().v.cc.contains_key(x) <==> x == 0,
{
    reveal(crate::api_spec::ld_run::sat_d1);
    reveal(crate::api_spec::ld_run::sat_d2);
    reveal(crate::api_spec::ld_run::sat_d3);
}

/// The handshake's path is held, and each of the one controller's slots is a path's.
proof fn lemma_sat_rec_paths(z: SpecConn)
    requires
        z.paths.paths.ids() == seq![0u64],
        crate::api_spec::ld_told::sat_run(z.ld),
    ensures
        crate::api_spec::held::rec_paths(z),
{
    reveal(crate::api_spec::held::rec_paths);
    crate::api_spec::evict::lemma_slots(z.paths.paths.ids());
    let ids = z.paths.paths.ids();
    lemma_sat_one_slot(z.ld);
    assert(ids =~= seq![0u64]);
    assert(crate::api_spec::evict::slots(ids) =~= seq![0u64]);
    assert forall|s: PathId| #[trigger] crate::api_spec::evict::slots(ids).contains(s) <==> z.ld.now_state().v.cc.contains_key(s) by {
        assert(seq![0u64][0] == 0u64);
    }
}

/// With no Handshake packet received none is to be recorded, and the handshake's path is held.
#[verifier::spinoff_prover]
proof fn lemma_sat_held(z: SpecConn)
    requires
        z.rx_log.len() <= 1,
        z.rx_log.len() > 0 ==> !(z.rx_log[0].p.kind is Handshake),
        z.paths.paths.ids() == seq![0u64],
        z.hs.hs_path == 0,
        z.out_log.len() == 0 || z.out_log == seq![sat_ping()],
        z.v_phase_spec() is Closing ==> z.live.live_i || z.live.complete,
        crate::api_spec::ld_told::sat_run(z.ld),
    ensures
        crate::api_spec::held::hs_logged(z),
        crate::api_spec::held::one_path(z),
        z.paths.paths.has(z.hs.hs_path),
        crate::api_spec::held::rec_paths(z),
{
    hide(crate::api_spec::ld_told::sat_run);
    lemma_sat_rec_paths(z);
    lemma_sat_logged(z);
}

proof fn lemma_sat_logged(z: SpecConn)
    requires
        forall|j: int| 0 <= j < z.rx_log.len() ==> !((#[trigger] z.rx_log[j]).p.kind is Handshake),
        z.paths.paths.ids() == seq![0u64],
        z.hs.hs_path == 0,
        z.out_log.len() == 0 || z.out_log == seq![sat_ping()],
        z.v_phase_spec() is Closing ==> z.live.live_i || z.live.complete,
    ensures
        crate::api_spec::held::hs_logged(z),
        crate::api_spec::held::one_path(z),
        z.paths.paths.has(z.hs.hs_path),
{
    reveal(crate::api_spec::held::hs_logged);
    reveal(crate::api_spec::held::one_path);
    assert(z.paths.paths.ids()[0] == 0u64);
    assert(!crate::api_spec::held::has_close(z.out_log)) by {
        if z.out_log == seq![sat_ping()] {
            assert(sat_ping().packets.len() == 1);
        }
    }
}

/// Nor is a number passed over.
proof fn lemma_sat_numbered(z: SpecConn)
    requires
        z.out_log.len() == 0 && z.spaces.sent_i.next_pn_spec() == 0 || z.out_log == seq![sat_ping()] && z.spaces.sent_i.next_pn_spec() == 1,
        z.spaces.sent_h.next_pn_spec() == 0,
        z.spaces.sent_1.next_pn_spec() == 0,
    ensures
        crate::api_spec::numbered::numbered(z),
{
    reveal(crate::api_spec::numbered::numbered);
    assert forall|k: PacketKind| crate::conn::pns_built(#[trigger] crate::conn::log_pns(z.out_log, k), 0, z.v_sent(k).next_pn_spec()) by {
        super::unfold::lemma_unfold_v_sent(z, k);
        reveal_with_fuel(crate::conn::log_pns, 2);
        reveal_with_fuel(crate::conn::packets_pns, 2);
        if z.out_log.len() > 0 {
            assert(z.out_log.drop_last() =~= Seq::<SpecOutDatagram>::empty());
            assert(sat_ping().packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
        }
    }
}

/// `conn_inv`'s conjuncts over the packets sent and received, of a view that sent nothing, or `sat_ping`.
proof fn lemma_sat_quiet(z: SpecConn)
    requires
        sat_tops(z),
        z.out_log.len() == 0 && z.spaces.sent_i.next_pn_spec() == 0 || z.out_log == seq![sat_ping()] && z.spaces.sent_i.next_pn_spec() == 1,
        z.spaces.sent_h.next_pn_spec() == 0,
        z.spaces.sent_1.next_pn_spec() == 0,
    ensures
        largest_ok(z),
        crate::api_spec::crypto_log::log_crypto(z.out_log, z.tls_out),
        crate::api_spec::crypto_log::log_done(z.out_log, z.live.complete),
        crate::conn::hs_sealed_ok(z.out_log),
        crate::api_spec::p4d_pipe::pn_inv(z),
        crate::api_spec::numbered::numbered(z),
        crate::api_spec::p6::resp_ratio_ok(z),
        crate::api_spec::cid_hist::cid_reuse_ok(z),
        forall|k: PacketKind| #[trigger] crate::conn::pns_ok(crate::conn::log_pns(z.out_log, k), z.v_sent(k).next_pn_spec()),
{
    lemma_sat_pns(z);
    lemma_sat_numbered(z);
    assert(largest_ok(z)) by {
        reveal(largest_ok);
        assert forall|k: PacketKind| #[trigger] z.v_live(k) implies is_top(z.v_recv(k).received_pns(), z.v_recv(k).largest_spec()) by {
            super::unfold::lemma_unfold_v_recv(z, k);
        }
    }
    assert(crate::api_spec::p4d_pipe::pn_inv(z)) by {
        reveal(crate::api_spec::p4d_pipe::pn_inv);
        assert forall|k: PacketKind| #[trigger] z.v_sent(k).next_pn_spec() <= crate::conn::pn_end(k) by {
            super::unfold::lemma_unfold_v_sent(z, k);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        super::unfold::lemma_unfold_v_out_log(z);
        reveal_with_fuel(crate::conn::log_pns, 2);
        reveal_with_fuel(crate::conn::packets_pns, 2);
        if z.out_log.len() > 0 {
            assert(z.out_log.drop_last() =~= Seq::<SpecOutDatagram>::empty());
            assert(sat_ping().packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
        }
    }
    lemma_sat_log(z);
}

/// A datagram that records no packet, adds no path, discards no space and validates no path but the handshake's, and
/// keeps `rs`: `on_datagram`'s recovery clause holds with no event (`lemma_rx_rec_steps_quiet`). Of
/// at most one packet, on the one path 0, it took no frame, of CRYPTO or of PATH.
proof fn lemma_sat_rx_quiet(o: SpecConn, n: SpecConn, path: u64, packets: Seq<SpecPlain>, now: u64, tp: crate::api::recovery::AckTp, len: nat, rand: Seq<u8>, first: bool)
    requires
        // What the paths did, with no packet's work.
        crate::api_spec::path_heard::paths_heard(o.paths.paths, n.paths.paths, Seq::empty(), o.hs.hs_path,
            crate::conn::RxCx { path, packets, now, tp, at: o.paths.paths.active_spec(), len, rand }, first),
        n.rs == o.rs,
        n.ld == o.ld,
        n.spaces == o.spaces,
        n.live == o.live,
        n.v_has_path(path) ==> o.v_has_path(path),
        forall|q: u64| #[trigger] o.v_has_path(q) && q != o.hs.hs_path
            ==> n.paths.paths.state_spec(q) == o.paths.paths.state_spec(q),
        !(o.v_phase_spec() is Open && n.v_phase_spec() is Closing),
        n.streams.streams == o.streams.streams,
        n.paths.paths.ids() == seq![0u64],
        o.paths.paths.ids() == seq![0u64],
        o.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        o.paths.paths.wf() ==> n.paths.paths.wf(),
        crate::conn::path_idle(o.paths.paths.path(0), n.paths.paths.path(0)),
        n.paths.paths.state_spec(0) == o.paths.paths.state_spec(0),
        n.paths.paths.retired_spec() == o.paths.paths.retired_spec(),
        n.paths.paths.active_spec() == o.paths.paths.active_spec(),
        n.crypto == o.crypto,
        n.rx_log == o.rx_log,
        n.lc.idle == o.lc.idle,
        n.hs.ids == o.hs.ids,
        packets.len() == 0,
    ensures
        crate::conn::rx_rec_steps(o.rs, n.rs, o.ld, n.ld, path, packets, now, tp, n.v_rx_rec_req(o, path), crate::conn::paths_in(n.v_rx_paths(o, len, rand), first)),
        n.v_crypto_came(o, packets),
        exists|took: Seq<bool>| took.len() == packets.len() && #[trigger] n.v_dgram_in(o, packets, took, None) && (n.v_phase_spec() is Open
            ==> n.v_dgram_took(o, path, packets, took)) && crate::rfc_conn::conn_took_logged(o, n, path, len as usize, 0, packets, None, took),
{
    assert forall|q: u64| #[trigger] n.paths.paths.ever(q) implies o.paths.paths.ever(q) by {
        assert(n.paths.paths.has(q) == o.paths.paths.has(q));
    }
    crate::api_spec::path_by::lemma_by_none(o.paths.paths, n.paths.paths, Seq::empty(), o.hs.hs_path, crate::conn::RxCx { path, packets, now, tp, at: o.paths.paths.active_spec(), len, rand }, first, path, ISet::empty());
    crate::rfc_conn::lemma_logged_none(o, n, path, len as usize, 0, packets, None);
    assert(Seq::new(packets.len(), |i: int| false) =~= Seq::<bool>::empty());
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
    let w = crate::conn::paths_in(n.v_rx_paths(o, len, rand), first);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_rx_paths(n, o, len, rand);
    crate::conn::lemma_rx_rec_steps_quiet(o.rs, o.ld, path, packets, now, tp, req, w);
    let took = Seq::<bool>::empty();
    super::unfold::lemma_unfold_v_dgram_took(n, o, path, packets, took);
    assert(crate::conn::taken_frames(packets, took) == Seq::<SpecFrame>::empty()) by {
        reveal_with_fuel(crate::conn::taken_frames, 2);
    }
    super::unfold::lemma_unfold_v_crypto_came(n, o, packets);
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
    crate::api_spec::ld_frames::lemma_idle_refl(o.ld);
    crate::api_spec::ld_frames::lemma_frames_nil(o.ld, n.ld, crate::api_spec::ld_frames::taken_kinds(packets, took), n.v_now_spec(), n.v_peer_ack_tp_spec());
    crate::api_spec::ld_resp::lemma_dgram_quiet(o.ld, n.ld, o.paths.paths, n.paths.paths, o.hs.hs_path, path, packets, took, n.v_now_spec(), n.v_peer_ack_tp_spec());
    assert(n.v_dgram_took(o, path, packets, took));
    super::unfold::lemma_unfold_v_dgram_in(n, o, packets, took, None);
    super::unfold::lemma_unfold_v_odcid_spec(n);
    super::unfold::lemma_unfold_v_client_scid_spec(n);
    super::unfold::lemma_unfold_v_odcid_spec(o);
    super::unfold::lemma_unfold_v_client_scid_spec(o);
    assert forall|k: PacketKind| crate::conn::carries_also(
        o.v_crypto_frames(k),
        #[trigger] n.v_crypto_frames(k),
        crate::conn::taken_crypto(packets, took, k),
    ) by {
        super::unfold::lemma_unfold_v_crypto_frames(n, k);
        super::unfold::lemma_unfold_v_crypto_frames(o, k);
        super::unfold::lemma_unfold_v_crx_spec(n, k);
        super::unfold::lemma_unfold_v_crx_spec(o, k);
        crate::conn::lemma_also_nil(o.v_crypto_frames(k));
        crate::conn::lemma_taken_crypto_none(packets, took, k);
    }
    assert forall|k: PacketKind| crate::conn::came(o.v_crypto_frames(k), #[trigger] n.v_crypto_frames(k), k, packets) by {
        super::unfold::lemma_unfold_v_crypto_frames(n, k);
        super::unfold::lemma_unfold_v_crypto_frames(o, k);
        super::unfold::lemma_unfold_v_crx_spec(n, k);
        super::unfold::lemma_unfold_v_crx_spec(o, k);
        crate::conn::lemma_came_nil(o.v_crypto_frames(k), k, packets);
    }
}

/// `lemma_sat_rx_quiet` for a datagram that changes nothing, of a view whose one path is 0.
proof fn lemma_sat_rx_none(z: SpecConn, first: bool)
    requires
        z.paths.paths.ids() == seq![0u64],
        z.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        crate::conn::path_idle(z.paths.paths.path(0), z.paths.paths.path(0)),
    ensures
        crate::conn::rx_rec_steps(z.rs, z.rs, z.ld, z.ld, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec(), z.v_rx_rec_req(z, 1),
            z.v_rx_paths(z, 0, sat_rand())),
        // And for a further pass.
        crate::conn::rx_rec_steps(z.rs, z.rs, z.ld, z.ld, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec(), z.v_rx_rec_req(z, 1),
            crate::conn::paths_in(z.v_rx_paths(z, 0, sat_rand()), false)),
        z.v_crypto_came(z, Seq::empty()),
        exists|took: Seq<bool>| took.len() == 0 && #[trigger] z.v_dgram_in(z, Seq::empty(), took, None) && (z.v_phase_spec() is Open
            ==> z.v_dgram_took(z, 1, Seq::empty(), took)) && crate::rfc_conn::conn_took_logged(z, z, 1, 0, 0, Seq::empty(), None, took),
{
    let cx = crate::conn::RxCx { path: 1, packets: Seq::empty(), now: z.v_now_spec(), tp: z.v_peer_ack_tp_spec(), at: z.paths.paths.active_spec(), len: 0, rand: sat_rand() };
    crate::api_spec::path_heard::lemma_tr_refl(z.paths.paths);
    crate::api_spec::path_heard::lemma_heard_same(z.paths.paths, z.paths.paths, Seq::empty(), z.hs.hs_path, cx, true);
    lemma_sat_rx_quiet(z, z, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec(), 0, sat_rand(), true);
    crate::api_spec::path_heard::lemma_heard_same(z.paths.paths, z.paths.paths, Seq::empty(), z.hs.hs_path, cx, false);
    lemma_sat_rx_quiet(z, z, 1, Seq::empty(), z.v_now_spec(), z.v_peer_ack_tp_spec(), 0, sat_rand(), false);
    assert(crate::conn::paths_in(z.v_rx_paths(z, 0, sat_rand()), true) == z.v_rx_paths(z, 0, sat_rand()));
}

/// The receive spaces' largest numbers are their sets' (`largest_ok`'s premise).
pub open spec fn sat_tops(z: SpecConn) -> bool {
    &&& sat_rec(z.spaces.recv_i) && sat_rec(z.spaces.recv_h) && sat_rec(z.spaces.recv_1)
    &&& is_top(z.spaces.recv_i.received_pns(), z.spaces.recv_i.largest_spec())
    &&& is_top(z.spaces.recv_h.received_pns(), z.spaces.recv_h.largest_spec())
    &&& is_top(z.spaces.recv_1.received_pns(), z.spaces.recv_1.largest_spec())
}

/// A record with room refuses what it has, and no more.
pub open spec fn sat_rec(r: crate::ack_track::RecvPns) -> bool {
    &&& r.wf() && crate::api_spec::refusals::rec_plain(r)
    &&& r.received_pns() == Set::<u64>::empty() ==> r.unreported() == Set::<u64>::empty() && r.min_kept() == 0
}

/// The records of `z` refuse what they say, and one that had no packet is a new one's.
proof fn lemma_sat_recs(z: SpecConn)
    requires
        sat_tops(z),
    ensures
        crate::api_spec::refusals::recs_plain(z),
        forall|k: PacketKind| (#[trigger] z.v_recv(k)).received_pns() == Set::<u64>::empty() ==> z.v_recv(k).min_kept() == 0 && z.v_recv(k).unreported()
            == Set::<u64>::empty(),
{
    crate::api_spec::refusals::lemma_recs_plain(z);
    assert forall|k: PacketKind| (#[trigger] z.v_recv(k)).received_pns() == Set::<u64>::empty() implies z.v_recv(k).min_kept() == 0 && z.v_recv(k).unreported()
        == Set::<u64>::empty() by {
        super::unfold::lemma_unfold_v_recv(z, k);
    }
}

/// The packet's STREAM frame does nothing to the recovery, its new allowance no frame's.
proof fn lemma_sat_frames_one(p: SpecPlain, now: u64, tp: crate::api::recovery::AckTp)
    requires
        p.kind is OneRtt,
        p.frames == seq![sat_frame()],
    ensures
        crate::api_spec::ld_frames::ld_frames(sat_ld2(), sat_ldb(), crate::api_spec::ld_frames::taken_kinds(seq![p], seq![true]), now, tp),
{
    let (o, n, x) = (sat_ld2(), sat_ldb(), (p.kind, sat_frame()));
    let e = Seq::<(PacketKind, SpecFrame)>::empty();
    assert(crate::api_spec::ld_heard::did_one(o, n, crate::api_spec::ld_run::LdAct::Burst)) by {
        crate::api_spec::ld_run::lemma_sat_ld();
    }
    crate::api_spec::ld_frames::lemma_idle_one(o, n, crate::api_spec::ld_run::LdAct::Burst);
    crate::api_spec::ld_frames::lemma_frames_one(o, o, x, now, tp);
    crate::api_spec::ld_frames::lemma_frames_nil(o, n, e, now, tp);
    crate::api_spec::ld_frames::lemma_frames_cat(o, o, n, seq![x], e, now, tp);
    assert(seq![x] + e =~= seq![x]);
    assert(crate::api_spec::ld_frames::taken_kinds(seq![p], seq![true]) =~= seq![x]) by {
        reveal_with_fuel(crate::api_spec::ld_frames::taken_kinds, 2);
    }
}

/// ... and its STREAM frame moves neither recovery nor the paths (`ld_resp::dgram_moved`).
proof fn lemma_sat_moved_one(o: SpecConn, n: SpecConn, p: SpecPlain, now: u64, tp: crate::api::recovery::AckTp)
    requires
        p.kind is OneRtt,
        p.frames == seq![sat_frame()],
        crate::payload::frames_received(p.frames, p.kind),
        o.ld == sat_ld2(),
        n.ld == sat_ldb(),
        o.paths.paths.ids() == seq![0u64],
        n.paths.paths.ids() == seq![0u64],
        o.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        crate::conn::path_idle(o.paths.paths.path(0), n.paths.paths.path(0)),
        n.paths.paths.state_spec(0) == o.paths.paths.state_spec(0),
        o.hs.hs_path == 0,
        o.paths.paths.wf() ==> n.paths.paths.wf(),
    ensures
        crate::api_spec::ld_resp::dgram_moved(o.ld, n.ld, o.paths.paths, n.paths.paths, o.hs.hs_path, 0, seq![p], seq![true], now, tp),
{
    let (a, b, x, f) = (o.paths.paths, n.paths.paths, (p.kind, sat_frame()), sat_frame());
    assert forall|q: u64| #[trigger] a.has(q) implies q == 0 by {
        assert(a.ids().contains(q));
    }
    assert forall|q: u64| #[trigger] b.has(q) implies q == 0 by {
        assert(b.ids().contains(q));
    }
    assert(crate::api_spec::ld_resp::bounded(a));
    assert(crate::api_spec::ld_resp::bounded(b)) by {
        assert(b.path(0).responses == a.path(0).responses);
    }
    crate::api_spec::ld_resp::lemma_gap_refl(o.ld, a, 0, 0);
    assert(a.has(0)) by {
        assert(a.ids()[0] == 0u64);
    }
    crate::conn::lemma_took_other(a, a, 0, 0, f);
    assert(crate::api_spec::ld_frames::ld_frame(o.ld, o.ld, x, now, tp));
    crate::api_spec::ld_resp::lemma_moved_still(o.ld, a, 0, 0, p.kind, f, now, tp);
    crate::conn::lemma_took_idle_at(a, b, 0, 0);
    assert(crate::api_spec::ld_heard::did_one(o.ld, n.ld, crate::api_spec::ld_run::LdAct::Burst)) by {
        crate::api_spec::ld_run::lemma_sat_ld();
    }
    crate::api_spec::ld_frames::lemma_idle_one(o.ld, n.ld, crate::api_spec::ld_run::LdAct::Burst);
    crate::api_spec::ld_resp::lemma_pkt_moved(o.ld, o.ld, n.ld, a, a, b, 0, 0, p.kind, p.frames, now, tp);
    crate::api_spec::ld_resp::lemma_end_of(o.ld, n.ld, a, b, 0, 0, p, true, now, tp);
    crate::api_spec::ld_resp::lemma_dgram_one(o.ld, n.ld, a, b, 0, 0, p, now, tp);
}

/// The witness's datagram, its one 1-RTT packet taken: its number recorded, its STREAM frame its stream's
/// (`v_dgram_took`), one recovery event, the new burst allowance (`rx_rec_steps`, `rx_burst_step`).
#[verifier::spinoff_prover]
proof fn lemma_sat_took_one(o: SpecConn, n: SpecConn, p: SpecPlain, now: u64, tp: crate::api::recovery::AckTp)
    requires
        p.kind is OneRtt,
        p.pn == 0,
        p.frames == seq![sat_frame()],
        crate::payload::frames_received(p.frames, p.kind),
        n.spaces == (SpecSpaces { recv_1: n.spaces.recv_1, ..o.spaces }),
        o.spaces.recv_1.received_pns() == Set::<u64>::empty(),
        n.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0),
        o.streams.streams matches Some(s0) && n.streams.streams matches Some(s1) && rx_took(s0, s1, seq![sat_frame()]),
        n.paths.paths.active_spec() == o.paths.paths.active_spec(),
        n.paths.paths.ids() == seq![0u64],
        o.paths.paths.ids() == seq![0u64],
        o.paths.paths.path(0).responses.len() <= crate::path::MAX_RESPONSES,
        crate::conn::path_idle(o.paths.paths.path(0), n.paths.paths.path(0)),
        n.paths.paths.state_spec(0) == o.paths.paths.state_spec(0),
        n.live == o.live,
        o.paths.paths.wf() ==> n.paths.paths.wf(),
        o.live.complete,
        p.dcid == o.hs.ids@.odcid,
        n.hs.ids == o.hs.ids,
        n.crypto == o.crypto,
        o.v_phase_spec() is Open,
        !(o.v_phase_spec() is Open && n.v_phase_spec() is Closing),
        o.rs == Some(sat_d2()),
        n.rs == Some(sat_d2()),
        o.ld == sat_ld2(),
        n.ld == sat_ldb(),
        n.lc.idle == idle_after(o.lc.idle, true, n.now),
        tr(n.paths.paths, 0) == tr(o.paths.paths, 0).push(AmpEv::Recv(1200)),
        n.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty(),
        o.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty(),
        o.hs.hs_path == 0,
        crate::rfc_conn::conn_took_logged(o, n, 0, 1200, 0, seq![p], None, seq![true]),
    ensures
        n.v_crypto_came(o, seq![p]),
        exists|took: Seq<bool>| took.len() == 1 && #[trigger] n.v_dgram_in(o, seq![p], took, None) && (n.v_phase_spec() is Open
            ==> n.v_dgram_took(o, 0, seq![p], took)) && crate::rfc_conn::conn_took_logged(o, n, 0, 1200, 0, seq![p], None, took),
        crate::conn::rx_rec_steps(o.rs, n.rs, o.ld, n.ld, 0, seq![p], now, tp, n.v_rx_rec_req(o, 0), n.v_rx_paths(o, 1200, sat_rand())),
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
    lemma_sat_frames_one(p, n.v_now_spec(), n.v_peer_ack_tp_spec());
    lemma_sat_moved_one(o, n, p, n.v_now_spec(), n.v_peer_ack_tp_spec());
    assert(n.v_dgram_took(o, 0, ps, took));
    // No CRYPTO byte came, and the packet, sent to the first connection ID, was new to a live space.
    super::unfold::lemma_unfold_v_dgram_in(n, o, ps, took, None);
    super::unfold::lemma_unfold_v_crypto_came(n, o, ps);
    super::unfold::lemma_unfold_v_live(o, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_recv(o, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_odcid_spec(o);
    super::unfold::lemma_unfold_v_client_scid_spec(o);
    super::unfold::lemma_unfold_v_odcid_spec(n);
    super::unfold::lemma_unfold_v_client_scid_spec(n);
    assert forall|k: PacketKind| #[trigger] n.v_crypto_frames(k) == o.v_crypto_frames(k) by {
        super::unfold::lemma_unfold_v_crypto_frames(n, k);
        super::unfold::lemma_unfold_v_crypto_frames(o, k);
        super::unfold::lemma_unfold_v_crx_spec(n, k);
        super::unfold::lemma_unfold_v_crx_spec(o, k);
    }
    assert forall|k: PacketKind| crate::conn::carries_also(
        o.v_crypto_frames(k),
        #[trigger] n.v_crypto_frames(k),
        crate::conn::taken_crypto(ps, took, k),
    ) by {
        assert(crate::conn::crypto_chunks(p.frames) =~= Seq::empty()) by {
            reveal_with_fuel(crate::conn::crypto_chunks, 2);
        }
        assert(crate::conn::taken_crypto(ps, took, k) =~= Seq::empty()) by {
            reveal_with_fuel(crate::conn::taken_crypto, 2);
        }
        crate::conn::lemma_also_nil(o.v_crypto_frames(k));
    }
    assert forall|k: PacketKind| crate::conn::came(o.v_crypto_frames(k), #[trigger] n.v_crypto_frames(k), k, ps) by {
        crate::conn::lemma_came_nil(o.v_crypto_frames(k), k, ps);
    }
    // The recovery: one event, the packet's new allowance.
    crate::api_spec::ld_run::lemma_sat_ld();
    let req = n.v_rx_rec_req(o, 0);
    let e = crate::conn::RxRecEv::Burst(0);
    let evs = seq![e];
    let act = n.v_rx_paths(o, 1200, sat_rand()).a.active_spec();
    let (ra, rb) = (RecSt { v: sat_d2(), ld: sat_ld2(), active: act }, RecSt { v: sat_d2(), ld: sat_ldb(), active: act });
    let t = seq![ra, rb];
    assert forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (PacketKind::OneRtt, 0u64) by {
        assert(n.v_recv(x.0).received_pns().contains(x.1) == n.v_recv(x.0).received_pns().contains(x.1));
    }
    assert((req.recorded)((PacketKind::OneRtt, 0u64)));
    assert(evs[0] == e);
    assert(evs.contains(e));
    assert(crate::conn::rx_rec_ev_ok(t[0], t[1], evs[0], 0, ps, now, tp, act));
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
    assert(crate::conn::rx_rec_chain(ra, rb, evs, t, 0, ps, now, tp, act, req));
    let cx = crate::conn::RxCx { path: 0, packets: ps, now, tp, at: act, len: 1200, rand: sat_rand() };
    super::unfold::lemma_unfold_v_rx_paths(n, o, 1200, sat_rand());
    crate::api_spec::path_heard::lemma_ev_chals_none(evs, ps);
    crate::api_spec::path_heard::lemma_heard_one(o.paths.paths, n.paths.paths, 0, AmpEv::Recv(1200), evs, o.hs.hs_path, cx, true);
    assert(crate::conn::rx_paths_ok(n.v_rx_paths(o, 1200, sat_rand()), evs, 0, ps, now, tp));
    reveal(crate::conn::rx_rec_steps);
}

/// The relations whose clauses read the timers and paths: `on_datagram`, `poll_transmit`, `next_timeout`,
/// `on_timeout`, `on_reset_candidate`.
#[verifier::spinoff_prover]
proof fn lemma_sat_timers(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        conn_step_on_datagram(z, z, 1, 0, Seq::empty(), None, 0, sat_rand()),
        crate::api_spec::conn_step::conn_step_pass(z, z, 1, 0, Seq::empty(), None, 0, sat_rand(), false),
        conn_step_poll_transmit(z, z, 0, None),
        next_timeout_ok(z, z.lc.lc.deadline_spec()),
        conn_step_on_timeout(z, z, 0, sat_rand()),
        conn_step_on_reset_candidate(z, z, Seq::new(16, |_i: int| 0u8), 0),
{
    reveal(crate::conn::log_spun);
    super::unfold::lemma_unfold_v_peer_ids(z);
    super::unfold::lemma_unfold_v_local_ids(z);
    crate::conn::lemma_ids_idle(z.rs, z.cids.peer_cids, z.cids.local_cids, None);
    reveal(crate::api_spec::acks::conn_acks_told);
    crate::conn::lemma_cids_inv_polled(z);
    crate::conn::lemma_rec_kept_refl(z);
    crate::api_spec::path_heard::lemma_sent_none(z.paths.paths, z.now);
    crate::api_spec::echoes::lemma_echoes_still(z, z, None);
    crate::api_spec::ld_run::lemma_sent_refl(z.ld, z.v_peer_mad_spec());
    crate::api_spec::ld_run::lemma_polled_some(z.ld, z.ld, z.ld, z.v_peer_mad_spec(), true);
    crate::api_spec::path_heard::lemma_tr_refl(z.paths.paths);
    crate::api_spec::path_heard::lemma_step_same(z.paths.paths, z.paths.paths, crate::api_spec::path_heard::PathWhy::Timer(z.v_pto_spec()), z.now, Seq::empty());
    lemma_sat_rx_none(z, true);
    lemma_sat_rx_none(z, false);
    crate::conn::lemma_chals_kept(z.paths.paths, z.paths.paths, sat_rand(), 0);
    crate::conn::lemma_chals_kept(z.paths.paths, z.paths.paths, sat_rand(), z.paths.chal_used as int);
    crate::api_spec::conn_paths::lemma_kept_timer(z, z, sat_rand());
    crate::conn::lemma_credits_view_same(z);
    crate::conn::lemma_judged_empty(z, z, 1, 0, None);
    crate::rfc_conn::lemma_lawful_none(z, z);
    crate::api_spec::path_by::lemma_by_self(z.paths.paths, 1, ISet::empty());
    crate::rfc_conn::lemma_logged_none(z, z, 1, 0, 0, Seq::empty(), None);
    crate::rfc_conn::lemma_ends_last(z, z, 1, 0, 0, Seq::empty(), None);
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
        conn_step_on_peer_params(z, z, tp_peer, None, 0),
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
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).4 == 0 || !crate::cid::tok_is(e[i].2, t@) by {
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
    super::unfold::lemma_unfold_v_peer_ids(z);
    super::unfold::lemma_unfold_v_local_ids(z);
    crate::conn::lemma_ids_idle(z.rs, z.cids.peer_cids, z.cids.local_cids, None);
    crate::conn::lemma_told_idle(z.streams.streams, z.streams.streams);
    crate::conn::lemma_cids_inv_polled(z);
    crate::conn::lemma_rec_kept_refl(z);
    crate::conn::lemma_ld_unpumped(z, z);
    lemma_sat_crypto(z);
    lemma_sat_crypto(zc);
}

/// `accept`'s N7 clause: a connection whose only path id is 0 holds exactly path 0; and its fresh send contexts wrote nothing.
proof fn lemma_sat_only_path0(z: SpecConn)
    requires
        z.paths.paths.ids() == seq![0u64],
        sat_ctx(z.crypto.ctx_i),
        sat_ctx(z.crypto.ctx_h),
    ensures
        forall|q: u64| #[trigger] z.paths.paths.has(q) == (q == 0),
        forall|k: PacketKind| #[trigger] z.v_crypto_written_spec(k) == Seq::<u8>::empty(),
{
    assert forall|k: PacketKind| #[trigger] z.v_crypto_written_spec(k) == Seq::<u8>::empty() by {
        super::unfold::lemma_unfold_v_crypto_written_spec(z, k);
        assert(z.v_crypto_written_spec(k) =~= Seq::<u8>::empty());
    }
    assert forall|q: u64| #[trigger] z.paths.paths.has(q) == (q == 0) by {
        if q == 0 {
            assert(z.paths.paths.ids()[0] == 0);
        }
        if z.paths.paths.has(q) {
            assert(z.paths.paths.ids().contains(q));
        }
    }
}

/// `accept`'s relation: a datagram too short for a client Initial, refused.
proof fn lemma_sat_accept(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams)
    requires
        sat_base(z, zc, tp, tp_peer),
    ensures
        plain_wf(sat_first(z.v_odcid_spec())),
        conn_step_accept(sat_first(z.v_odcid_spec()), 0, 0, 0, sat_rand(), tp, None),
{
    lemma_sat_only_path0(z);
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
    assert(conn_inv(z) && conn_inv(zc)) by {
        assert(z.tls_out.h =~= z.crypto.ctx_h.all_written());
        assert(zc.tls_out.h =~= zc.crypto.ctx_h.all_written());
        crate::cid_went::lemma_unsent();
        reveal(crate::rfc_resets::used_sent);
        reveal(crate::rfc_dcids::dcids_theirs);
        crate::api_spec::ids_held::lemma_allowed_new(z.cids.local_cids, z.hs.peer_tp);
        crate::api_spec::ids_held::lemma_allowed_new(zc.cids.local_cids, zc.hs.peer_tp);
        lemma_sat_held(z);
        lemma_sat_held(zc);
        crate::api_spec::p10a::lemma_ids_logged_new(z.paths.paths, z.cids.peer_cids.received_cids(), z.v_phase_spec() is Closed, z.out_log);
        crate::api_spec::p10a::lemma_ids_logged_new(zc.paths.paths, zc.cids.peer_cids.received_cids(), zc.v_phase_spec() is Closed, zc.out_log);
        z.crypto.ctx_i.lemma_wf();
        z.crypto.ctx_h.lemma_wf();
        crate::api_spec::conn_flown::lemma_flown_none(z);
        crate::api_spec::conn_crypt::lemma_crypt_none(z.crypto.ctx_i, z.crypto.ctx_h, z.ld);
        zc.crypto.ctx_i.lemma_wf();
        zc.crypto.ctx_h.lemma_wf();
        crate::api_spec::conn_flown::lemma_flown_none(zc);
        crate::api_spec::conn_crypt::lemma_crypt_none(zc.crypto.ctx_i, zc.crypto.ctx_h, zc.ld);
        crate::conn::lemma_cids_inv_polled(zc);
        crate::conn::lemma_cids_inv_polled(z);
        lemma_sat_quiet(z);
        lemma_sat_quiet(zc);
        lemma_sat_crypto(z);
        lemma_sat_crypto(zc);
        // Neither has sent or received, which ties its judge to its logs.
        assert forall|v: SpecConn| v == z || v == zc implies #[trigger] crate::rfc_conn::conn_tied(v) by {
            lemma_sat_recs(v);
            crate::rfc_conn::lemma_lawful_new(v);
            crate::api_spec::credit::lemma_credit_new(v);
            crate::rfc_tokens::lemma_tokens_new(v);
            reveal(crate::rfc_conn::ids_logged);
            assert(v.cids.local_cids.sent_spec() =~= crate::conn::ids_of(crate::rfc_conn::log_frames(v.out_log)));
        }
        super::trans::lemma_v_pto_pos(z);
        super::trans::lemma_v_pto_pos(zc);
        super::unfold::lemma_unfold_v_closes(z);
        super::unfold::lemma_unfold_v_closes(zc);
        reveal(crate::conn::conn_left_ok);
        reveal(crate::conn::conn_ld_ok);
        reveal(crate::api::recovery::burst_ok);
        crate::api_spec::ld_run::lemma_sat_ld();
        crate::api_spec::ld_run::lemma_sat_ldg();
        crate::api_spec::ld_told::lemma_sat_told(z);
        crate::api_spec::ld_told::lemma_sat_told(zc);
        crate::api_spec::ld_acked::lemma_acked_new(z);
        crate::api_spec::ld_acked::lemma_acked_new(zc);
        lemma_sat_trs(z);
        lemma_sat_trs(zc);
    }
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
    &&& z.redraw_at == u64::MAX
    &&& z.hs.hs_path == 0
    // `sat_rand`'s first draw is the handshake's ID again: a short connection has been refused one.
    &&& crate::cid::draw_refused(z.cids.local_cids, sat_rand(), 4)
    &&& z.paths.paths.wf()
    &&& z.hs.hs_dl == hs_deadline(0)
    &&& z.hs.hs_done is No
    &&& crate::api_spec::conn_held::none_marked(z)
    &&& z.crypto.tls_left == crate::send_stream::CRYPTO_SEND_CAP
    &&& z.hs.local_tp == w.tp
    &&& sat_tp_retry(z)
    &&& z.hs.peer_tp is None
    &&& z.hs.ids@.odcid.len() == 8
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.paths.paths.wf()
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& z.paths.paths.path(0) == fresh_path(0)
    &&& z.paths.paths.retired_spec() == Map::<crate::datagram::PathId, SpecPath>::empty()
    &&& z.paths.chal_used == 0
    &&& z.lc.lc.phase_spec() is Open
    &&& sat_unsent(z.lc.lc)
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.sent_i == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.spaces.sent_h == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.spaces.sent_1 == (SpecPns { next_pn: 0, largest_acked: None })
    &&& z.ld == sat_ld0()
    &&& z.lc.idle == IdleTimer { last: 0, eliciting_since_rx: false }
    &&& z.spaces.recv_i.eliciting_since_ack() == 0
    &&& z.spaces.recv_h.eliciting_since_ack() == 0
    &&& z.spaces.recv_1.eliciting_since_ack() == 0
    &&& sat_owes_none(z.spaces.recv_i) && sat_owes_none(z.spaces.recv_h) && sat_owes_none(z.spaces.recv_1)
    &&& sat_tops(z)
    &&& z.live == SpecLive { live_i: true, live_h: true, complete: false }
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_i.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_1.received_pns() == Set::<u64>::empty()
    &&& z.spaces.recv_1.top() is None
    &&& z.streams == SpecStreams { streams: None, dead: None, events: Seq::empty() }
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& crate::rfc_conn::conn_cids_fresh(z)
    &&& crate::rfc_conn::levels_fresh(crate::conn::rxq_of(z))
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.current_spec() == z.cids.peer_cids.entries()[0].0
    &&& z.cids.peer_cids.entries()[0].2 is None && z.cids.peer_cids.entries()[0].4 == 0
    &&& z.out_log.len() == 0
    &&& z.tls_out == crate::api_spec::crypto_log::SpecTlsOut::none(z.tls_out.key)
    &&& z.rx_log.len() == 0
    &&& z.polled.len() == 0
    &&& z.rs == Some(rec_init(0))
    &&& server_tp_wf(w.tp@)
    &&& local_tp_ok(w.tp@)
    &&& peer_tp_wf(w.tp_peer@)
    // The client gives no credit: nothing is sent on a stream.
    &&& w.tp_peer@.initial_max_data == 0
    &&& w.tp.max_idle_timeout == 0
    &&& w.tp_peer.max_idle_timeout == 0
    &&& w.tp_peer.max_ack_delay == 25
    &&& z.hs.local_tp.max_ack_delay == 25
    &&& w.tp_peer@.initial_source_connection_id == Some(Seq::<u8>::empty())
    &&& w.pkt == SpecPlain {
        kind: PacketKind::OneRtt,
        dcid: Seq::new(8, |_i: int| 0u8),
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 0,
        frames: seq![sat_frame()],
    }
    // The packet passes the gate: sent to the connection ID `accept` chose, its packet number new.
    &&& crate::cid::local_has_cid(z.cids.local_cids.active_spec(), w.pkt.dcid) && z.cids.local_cids.active_spec().len() == 1
    &&& !z.spaces.recv_1.is_duplicate_spec(0)
    &&& forall|pn: u64| !#[trigger] z.spaces.recv_i.is_duplicate_spec(pn)
    &&& w.pkt.dcid == z.hs.ids@.odcid
    &&& z.cids.issued_g[0] == sat_ping().packets[0].scid
    &&& z.cids.issued_g.len() > 0 && z.hs.local_tp@.initial_source_connection_id == Some(z.cids.issued_g[0])
}

/// The trace's shape: each view is the one before it with the fields its op changed.
pub open spec fn sat_open_views(w: SatOpen, p: SatOpenParts) -> bool {
    &&& w.zq == SpecConn {
        hs: SpecHs { peer_tp: Some(w.tp_peer), ..w.zp.hs },
        streams: SpecStreams { streams: Some(p.s0), ..w.zp.streams },
        ..w.zp
    }
    // short of IDs, so the call that completes leaves the redraw due at once
    &&& w.zx == SpecConn { lc: SpecLifecycle { lc: w.zx.lc.lc, ..w.zq.lc }, redraw_at: w.zq.now, ..w.zq }
    // A datagram of 400 bytes with no packet for us: room for one datagram of 1200 (RFC 9000 §8.1).
    &&& w.zd == SpecConn { paths: SpecPaths { paths: w.zd.paths.paths, ..w.zq.paths }, ..w.zq }
    &&& w.zy == SpecConn {
        paths: SpecPaths { paths: w.zy.paths.paths, ..w.zq.paths },
        spaces: SpecSpaces { sent_i: SpecPns { next_pn: 1, largest_acked: None }, ..w.zq.spaces },
        rs: Some(sat_v1()),
        ld: sat_ld1(),
        out_log: seq![sat_ping()],
        lc: SpecLifecycle { idle: IdleTimer { last: w.zq.now, eliciting_since_rx: true }, ..w.zq.lc },
        ..w.zq
    }
    // The call that completes owes a HANDSHAKE_DONE and discards the Initial space (`sat_d2`), whose record's node the pump frees.
    &&& w.zo == SpecConn {
        live: SpecLive { live_i: false, live_h: false, complete: true },
        hs: SpecHs { hs_done: HsDone::Pending, ..w.zy.hs },
        rs: Some(sat_d2()),
        ld: sat_ld2(),
        redraw_at: w.zy.now,
        ..w.zy
    }
    // The datagram carries no ACK: its packet's number recorded, its frame the stream's, a new burst allowance, which
    // the discard had opened already (`rx_rec_steps`, CONN-ACK).
    &&& w.zs == SpecConn {
        paths: SpecPaths { paths: w.zs.paths.paths, ..w.zo.paths },
        spaces: SpecSpaces { recv_1: w.zs.spaces.recv_1, ..w.zo.spaces },
        ld: sat_ldb(),
        lc: SpecLifecycle { idle: IdleTimer { last: w.zo.now, eliciting_since_rx: false }, ..w.zo.lc },
        streams: SpecStreams { streams: Some(p.s1), dead: None, events: p.ev1 },
        rx_log: w.zo.rx_log.push(crate::api_spec::conn_view::RxPkt { path: 0, now: 0, sent: w.zo.out_log.len(), p: w.pkt }),
        // RFC 9000 §5.1.1: the connection is short of IDs, so the datagram leaves the redraw due at once.
        redraw_at: w.zo.now,
        ..w.zo
    }
    &&& w.zs.spaces.recv_1.received_pns() == Set::<u64>::empty().insert(0)
    &&& w.zs.spaces.recv_1.largest_spec() == Some(0u64)
    &&& sat_owed(w.zs.spaces.recv_1)
    &&& w.zs.spaces.recv_1.wf()
    &&& w.zs.spaces.recv_1.noted(w.zo.spaces.recv_1, 0, 0, true)
    &&& w.zs.spaces.recv_1.grew_by(w.zo.spaces.recv_1, 0, 0)
    &&& crate::api_spec::refusals::rec_plain(w.zs.spaces.recv_1)
    &&& w.zr == SpecConn { streams: SpecStreams { streams: Some(p.s2), ..w.zs.streams }, ..w.zs }
    &&& w.ze == SpecConn { streams: SpecStreams { streams: Some(p.se), events: Seq::empty(), ..w.zr.streams }, ..w.zr }
    &&& w.zb == SpecConn {
        streams: SpecStreams { streams: Some(p.s3), events: p.evb, ..w.ze.streams },
        rs: Some(sat_d3()),
        ld: sat_ld3(),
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
    &&& sat_open_streams_of(w.tp, p)
    // §4: the streams start from the client's transport parameters.
    &&& grants_from(p.s0.grants_spec(), w.tp_peer@)
}

/// `sat_open_streams` over the local parameters alone (`sat_open_streams_run`).
pub open spec fn sat_open_streams_of(tp: TransportParams, p: SatOpenParts) -> bool {
    &&& streams_fresh(p.s0)
    &&& p.s0.tx_clear()
    &&& !p.s0.failed_spec()
    &&& p.s0.measure() == 0
    &&& forall|x: u64| #[trigger] p.s0.rx_trace(x) == Seq::<SpecRecvIn>::empty()
    &&& forall|x: u64| !#[trigger] p.s0.send_reset(x)
    &&& forall|x: u64| !#[trigger] p.s0.is_released(x)
    &&& crate::rfc_close::streams_tied(tp@, Seq::empty(), Seq::empty(), p.s0)
    &&& p.s0.peer_limit(true) == tp.initial_max_streams_bidi
    &&& p.s0.peer_limit(false) == tp.initial_max_streams_uni
    &&& p.s1.wf() && !p.s1.failed_spec() && p.s1.rx_live(0) && !p.s1.is_released(0)
    &&& peer_limits_kept(p.s0, p.s1)
    // T4: the frame breaks no rule, and its stream takes it.
    &&& crate::conn::stream_stop(p.s0, sat_frame()) is None
    &&& crate::conn::streams_move(p.s0, sat_frame(), p.s1)
    &&& peer_step(p.s0, p.s1, ev_pushed(Seq::<StreamEvent>::empty(), p.ev1))
    &&& hist_step(p.s0, p.s1, iset![sat_frame()], None)
    &&& rx_took(p.s0, p.s1, seq![sat_frame()])
    &&& ev_appended(Seq::<StreamEvent>::empty(), p.ev1)
    &&& h3s_events_load(ev_pushed(Seq::<StreamEvent>::empty(), p.ev1)) <= crate::crypto_count::frame_load(sat_frame())
    &&& p.s2.wf() && release_step(p.s1, p.s2, 0)
    &&& p.se.wf() && poll_steps(p.s2, p.se, event_views(p.ev1))
    &&& p.ev1.len() <= EV_CAP && p.evb.len() <= EV_CAP
    &&& p.s3.wf() && !p.s3.failed_spec()
    &&& peer_step(p.se, p.s3, ev_pushed(Seq::empty(), p.evb))
    &&& crate::streams::told_same(p.se, p.s3)
    &&& hist_served(p.se, p.s3) && turn_served(p.se, p.s3)
    &&& ev_appended(Seq::empty(), p.evb)
    // QS-G (G9): the delivery's events weigh at most the pump's budget plus one.
    &&& h3s_events_load(ev_pushed(Seq::<StreamEvent>::empty(), p.evb)) <= crate::conn::B_PUMP as nat + 1
    &&& judges_kept(p.se, p.s3)
    &&& p.s3.measure() <= p.se.measure()
    &&& p.se.stream_backlog_spec() ==> p.s3.measure() < p.se.measure()
    &&& Streams::flush_ensures(p.s3, p.s4, 0) && peer_quiet(p.s3, p.s4) && crate::streams::told_same(p.s3, p.s4)
    &&& Streams::reset_ensures(p.s4, p.s5, 0, 0) && peer_app(p.s4, p.s5, None, Some(0), None)
    &&& Streams::stop_sending_ensures(p.s5, p.s6, 0, 0) && peer_stopped(p.s5, p.s6, 0)
}

/// What `enter_closing` and `Paths::on_recv` give of the closes' lifecycles and the datagram's path, and the recovery
/// pump's step (`sat_RecoveryApi`).
/// The trace's path table: path 0 alone, with history `t` and `b` bytes it may still send, else as it started.
pub open spec fn sat_open_path(ps: crate::path::Paths, t: Seq<AmpEv>, b: u64) -> bool {
    &&& ps.wf()
    &&& ps.ids() == seq![0u64]
    &&& ps.active_spec() == 0
    &&& ps.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& ps.path(0) == (SpecPath { amp_trace: t, budget: b, ..fresh_path(0) })
}

pub open spec fn sat_open_lcs(w: SatOpen) -> bool {
    &&& sat_unsent(w.zx.lc.lc) && sat_unsent(w.zc.lc.lc) && sat_unsent(w.za.lc.lc)
    &&& w.zx.lc.lc.phase_spec() is Closing
    &&& w.zx.lc.lc.close_spec() == Some((false, 0x178u64, Seq::<u8>::empty()))
    &&& w.zx.lc.lc.deadline_spec() == Some(3_072_000u64)
    &&& w.zc.lc.lc.phase_spec() is Closing
    &&& w.zc.lc.lc.close_spec() == Some((true, 0x100u64, Seq::<u8>::empty()))
    &&& w.zc.lc.lc.deadline_spec() == Some(3_072_000u64)
    &&& w.za.lc.lc.phase_spec() is Closing
    &&& w.za.lc.lc.close_spec() == Some((false, 0x128u64, Seq::<u8>::empty()))
    &&& w.za.lc.lc.deadline_spec() == Some(3_072_000u64)
    &&& sat_open_path(w.zd.paths.paths, seq![AmpEv::Recv(400)], 1200)
    &&& sat_open_path(w.zy.paths.paths, seq![AmpEv::Recv(400), AmpEv::Sent(1200)], 0)
    &&& sat_open_path(w.zs.paths.paths, seq![AmpEv::Recv(400), AmpEv::Sent(1200), AmpEv::Recv(1200)], w.zs.paths.paths.path(0).budget)
    &&& rec_measure(sat_d3()) < rec_measure(sat_d2())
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
        crate::streams::told_same(s0, s1),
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
/// The witness's streams sent nothing.
spec fn sat_untold(p: SatOpenParts) -> bool {
    let m = crate::streams::Marks::none();
    &&& p.s0.marks_spec() == m && p.s1.marks_spec() == m && p.s2.marks_spec() == m && p.se.marks_spec() == m
    &&& p.s3.marks_spec() == m && p.s4.marks_spec() == m && p.s5.marks_spec() == m && p.s6.marks_spec() == m
    &&& tidy(p.s0) && tidy(p.s1) && tidy(p.s2) && tidy(p.se) && tidy(p.s3) && tidy(p.s4) && tidy(p.s5) && tidy(p.s6)
}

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
        sat_untold(p),
        grants_from(p.s0.grants_spec(), w.tp_peer@) && p.s0.grants_spec().fs.len() == 0,
        grants_from(p.s1.grants_spec(), w.tp_peer@) && p.s1.grants_spec().fs.len() == 0,
        grants_from(p.s2.grants_spec(), w.tp_peer@) && p.s2.grants_spec().fs.len() == 0,
        grants_from(p.se.grants_spec(), w.tp_peer@) && p.se.grants_spec().fs.len() == 0,
        grants_from(p.s3.grants_spec(), w.tp_peer@) && p.s3.grants_spec().fs.len() == 0,
        grants_from(p.s4.grants_spec(), w.tp_peer@) && p.s4.grants_spec().fs.len() == 0,
        grants_from(p.s5.grants_spec(), w.tp_peer@) && p.s5.grants_spec().fs.len() == 0,
        grants_from(p.s6.grants_spec(), w.tp_peer@) && p.s6.grants_spec().fs.len() == 0,
{
    assert(p.s0.grants_spec().fs.len() == 0) by {
        reveal(crate::rfc_close::streams_tied);
    }
    assert(grants_after(p.s0.grants_spec(), sat_frame()) == p.s0.grants_spec());
    lemma_peer_quiet(p.s3, p.s4);
    lemma_peer_app(p.s4, p.s5, None, Some(0), None);
    lemma_peer_stopped(p.s5, p.s6, 0);
    lemma_tidy_on(p.s0, p.s1);
    lemma_tidy_on(p.s1, p.s2);
    lemma_tidy_on(p.s2, p.se);
    lemma_tidy_on(p.se, p.s3);
    lemma_tidy_on(p.s3, p.s4);
    lemma_tidy_on(p.s4, p.s5);
    lemma_tidy_on(p.s5, p.s6);
}

/// What `conn_inv` says of the datagrams sent, over none or `sat_ping`.
proof fn lemma_sat_log(z: SpecConn)
    requires
        z.out_log.len() == 0 || z.out_log == seq![sat_ping()],
    ensures
        crate::api_spec::p6::resp_ratio_ok(z),
        crate::api_spec::cid_hist::cid_reuse_ok(z),
        crate::api_spec::crypto_log::log_crypto(z.out_log, z.tls_out),
        crate::api_spec::crypto_log::log_done(z.out_log, z.live.complete),
        crate::conn::hs_sealed_ok(z.out_log),
{
    if z.out_log.len() == 0 {
        reveal(crate::api_spec::p6::resp_ratio_ok);
        reveal(crate::api_spec::cid_hist::cid_reuse_ok);
    } else {
        let d = sat_ping();
        assert(z.out_log.drop_last() =~= Seq::<SpecOutDatagram>::empty());
        assert(z.out_log.last() == d);
        assert(!crate::api_spec::p6::has_response(d));
        reveal(crate::api_spec::p6::resp_ratio_ok);
        reveal(crate::api_spec::cid_hist::cid_reuse_ok);
        reveal_with_fuel(crate::api_spec::p6::resp_count, 2);
    }
    lemma_sat_sealed(z.out_log);
    lemma_sat_no_done(z.out_log, z.live.complete);
}

/// `sat_ping` has no HANDSHAKE_DONE frame.
proof fn lemma_sat_no_done(log: Seq<SpecOutDatagram>, done: bool)
    requires
        log.len() == 0 || log == seq![sat_ping()],
    ensures
        crate::api_spec::crypto_log::log_done(log, done),
{
    reveal(crate::api_spec::crypto_log::log_done);
    reveal(crate::api_spec::crypto_log::dgram_done);
}

/// One Initial packet is within the AEAD's limit.
proof fn lemma_sat_sealed(log: Seq<SpecOutDatagram>)
    requires
        log.len() == 0 || log == seq![sat_ping()],
    ensures
        crate::conn::hs_sealed_ok(log),
{
    reveal_with_fuel(crate::conn::log_pns, 2);
    reveal_with_fuel(crate::conn::packets_pns, 2);
    if log.len() > 0 {
        assert(log.drop_last() =~= Seq::<SpecOutDatagram>::empty());
        assert(sat_ping().packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
    }
}

/// `sat_ping`'s size, and that its one packet is in flight.
proof fn lemma_sat_ping()
    ensures
        crate::datagram::out_datagram_len(sat_ping()) == 1200,
        crate::datagram::out_packet_len(sat_ping().packets[0]) == 1200,
        crate::datagram::out_packet_wf(sat_ping().packets[0], None),
        ld_sent::elic(sat_ping().packets[0]),
        ld_sent::sent_more(sents(sat_ld0().steps), sents(sat_ld1().steps), sat_ping().packets, 0, 0),
{
    let s = sat_ping().packets;
    let p = s[0];
    assert(p.frames.drop_last() =~= Seq::<SpecFrame>::empty());
    reveal_with_fuel(crate::payload::spec_frames_bytes, 2);
    assert(crate::datagram::frames_len(p) == 1);
    vstd::arithmetic::power2::lemma2_to64();
    reveal_with_fuel(crate::datagram::packets_len, 2);
    assert(s.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
    assert(spec_frame_type(p.frames[0]) == 1);
    assert(crate::payload::ack_eliciting(spec_frame_type(p.frames[0])));
    reveal_with_fuel(sents, 3);
    let (a, b) = (sents(sat_ld0().steps), sents(sat_ld1().steps));
    let r = (PacketKind::Initial, crate::api::recovery::sat_rec());
    assert(b =~= a.push(r));
    assert(s.take(0) =~= Seq::<crate::datagram::SpecOutPacket>::empty());
    assert(s.take(1) =~= s);
    ld_sent::lemma_more_none(a, 0, 0);
    reveal_with_fuel(crate::rec_frames::descs, 2);
    assert(crate::api::recovery::sat_rec().frames =~= crate::rec_frames::descs(p.frames));
    ld_sent::lemma_more_step(a, a, b, s, 0, 0, 0);
}

/// The histories the witnesses' path 0 has.
pub open spec fn sat_trace(t: Seq<AmpEv>) -> bool {
    ||| t == Seq::<AmpEv>::empty()
    ||| t == seq![AmpEv::Recv(400)]
    ||| t == seq![AmpEv::Recv(400), AmpEv::Sent(1200)]
    ||| t == seq![AmpEv::Recv(400), AmpEv::Sent(1200), AmpEv::Recv(1200)]
}

/// Each is within the limit, and none is validated.
proof fn lemma_sat_trs(z: SpecConn)
    requires
        z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        crate::conn::conn_ld_ok(z),
        z.paths.paths.wf(),
        crate::api_spec::ld_told::sat_run(z.ld),
        z.paths.paths.ids() == seq![0u64],
        z.paths.paths.active_spec() == 0,
        z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty(),
        sat_trace(z.paths.paths.path(0).amp_trace),
        z.paths.paths.path(0).chals.len() == 0,
    ensures
        crate::api_spec::conn_fed::trs_lawful(z),
        crate::api_spec::road::road_ok(z),
        crate::api_spec::home_ids::home_ok(z),
{
    use crate::amp::{amp_ok, lemma_amp_push, recv_sum, sent_sum};
    use crate::api_spec::path_run::run_may;
    reveal(crate::conn::conn_ld_ok);
    reveal(crate::api_spec::conn_fed::trs_lawful);
    crate::api_spec::conn_fed::lemma_lawful_none();
    let t0 = Seq::<AmpEv>::empty();
    let t1 = t0.push(AmpEv::Recv(400));
    let t2 = t1.push(AmpEv::Sent(1200));
    let t3 = t2.push(AmpEv::Recv(1200));
    assert(t1.drop_last() =~= t0 && t2.drop_last() =~= t1 && t3.drop_last() =~= t2);
    assert(recv_sum(t1) == 400 && sent_sum(t1) == 0) by {
        assert(recv_sum(t0) == 0 && sent_sum(t0) == 0);
    }
    assert(recv_sum(t2) == 400 && sent_sum(t2) == 1200);
    assert(recv_sum(t3) == 1600 && sent_sum(t3) == 1200);
    lemma_amp_push(t0, AmpEv::Recv(400));
    lemma_amp_push(t1, AmpEv::Sent(1200));
    lemma_amp_push(t2, AmpEv::Recv(1200));
    assert(run_may(t1));
    assert(run_may(t2));
    assert(run_may(t3));
    let t = z.paths.paths.path(0).amp_trace;
    assert(crate::api_spec::home_ids::home_ok(z)) by {
        use crate::api_spec::home_ids::{home_ok, hs_in, lemma_hs_push};
        reveal(home_ok);
        lemma_hs_push(t0, AmpEv::Recv(400));
        lemma_hs_push(t1, AmpEv::Sent(1200));
        lemma_hs_push(t2, AmpEv::Recv(1200));
        assert(!hs_in(t0));
        assert(t =~= t0 || t =~= t1 || t =~= t2 || t =~= t3);
        assert forall|q: u64| #[trigger] z.paths.paths.has(q) implies q == 0 by {
            assert(z.paths.paths.ids().contains(q));
        }
    }
    assert(t =~= t0 || t =~= t1 || t =~= t2 || t =~= t3);
    assert forall|q: u64| amp_ok(#[trigger] crate::api_spec::path_heard::tr(z.paths.paths, q)) && run_may(crate::api_spec::path_heard::tr(z.paths.paths, q)) by {
        if z.paths.paths.has(q) {
            assert(z.paths.paths.ids().contains(q));
        }
    }
    use crate::api_spec::path_run::{started_n, starts_kept};
    assert forall|q: u64| starts_kept(#[trigger] crate::api_spec::path_heard::tr(z.paths.paths, q), z.paths.paths.chals(q)) by {
        if z.paths.paths.has(q) {
            assert(z.paths.paths.ids().contains(q));
        }
        assert forall|y: Seq<u8>| #[trigger] started_n(crate::api_spec::path_heard::tr(z.paths.paths, q), y) == crate::api_spec::path_run::drew_n(z.paths.paths.chals(q), y) by {
            assert(started_n(t0, y) == 0);
            assert(started_n(t1, y) == 0);
            assert(started_n(t2, y) == 0);
            assert(started_n(t3, y) == 0);
        }
    }
    assert forall|q: u64| !crate::amp::validated_in(#[trigger] crate::api_spec::path_heard::tr(z.paths.paths, q)) by {
        assert(!crate::amp::validated_in(t0));
        assert(!crate::amp::validated_in(t1));
        assert(!crate::amp::validated_in(t2));
        assert(!crate::amp::validated_in(t3));
        if z.paths.paths.has(q) {
            assert(z.paths.paths.ids().contains(q));
        }
    }
    assert(z.paths.paths.ids()[0] == 0);
    assert(z.paths.paths.has(0));
    crate::api_spec::ld_told::lemma_sat_exact(z.ld);
    crate::api_spec::road::lemma_road_none(z);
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
            && s.peer_limit(false) == tp.initial_max_streams_uni,
        z.streams.streams matches Some(s) ==> (z.hs.peer_tp matches Some(q) && grants_from(s.grants_spec(), q@) && s.grants_spec().fs.len() == 0),
        z.live.complete && z.lc.lc.phase_spec() is Open ==> z.streams.streams is Some,
        z.streams.events.len() <= EV_CAP,
        crate::streams::ev_bytes(z.streams.events) <= crate::streams::EV_DATA_CAP as nat,
        z.streams.streams matches Some(s) ==> ev_match(s, event_views(z.streams.events)),
        z.cids.cid_updates.len() <= crate::conn::CID_UPDATES_CAP,
        // QS-G (QSG-G1).
        z.live.complete ==> !z.live.live_i && !z.live.live_h,
        z.live.complete && z.lc.lc.phase_spec() is Open ==> z.hs.peer_tp is Some,
        z.live.live_i ==> z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        sat_tops(z),
        // QS-G (G10).
        z.streams.dead is None,
        sat_ctx(z.crypto.ctx_i),
        sat_ctx(z.crypto.ctx_h),
        z.cids.cid_updates.len() == 0,
        crate::conn::n9_polled(z),
        z.out_log.len() == 0 && z.spaces.sent_i.next_pn_spec() == 0 || z.out_log == seq![sat_ping()] && z.spaces.sent_i.next_pn_spec() == 1,
        z.spaces.sent_h.next_pn_spec() == 0,
        z.spaces.sent_1.next_pn_spec() == 0,
        z.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        // RFC 9001 §4.9: open or closing and not complete, both handshake spaces are live.
        (z.lc.lc.phase_spec() is Open || z.lc.lc.phase_spec() is Closing) && !z.live.complete ==> z.live.live_i && z.live.live_h,
        z.paths.paths.wf(),
        z.paths.paths.active_spec() == 0,
        z.paths.paths.ids() == seq![0u64],
        z.paths.paths.path(0).dcid is None,
        z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty(),
        sat_trace(z.paths.paths.path(0).amp_trace),
        z.paths.paths.path(0).chals.len() == 0,
        // RFC 9002 §7.7: one packet sent at most, so the allowance has room.
        z.rs matches Some(v) ==> !crate::api::recovery::burst_spent(v),
        crate::conn::conn_ld_ok(z),
        crate::api_spec::ld_told::sat_run(z.ld),
        crate::api_spec::ld_acked::ackless(z.rx_log),
        // A Closed witness still has a space or its streams (RFC 9000 §10.2, `conn_left_ok`).
        z.lc.lc.phase_spec() is Closed ==> z.live.live_i || z.streams.streams is Some,
        crate::rfc_conn::conn_tied(z),
        z.paths.paths.wf(),
        z.hs.hs_path == 0,
        z.rx_log.len() <= 1,
        z.rx_log.len() > 0 ==> !(z.rx_log[0].p.kind is Handshake),
        z.cids.peer_cids.entries().len() == 1 && z.cids.peer_cids.entries()[0].4 == 0 && z.cids.peer_cids.current_spec() == z.cids.peer_cids.entries()[0].0,
        sat_unsent(z.lc.lc),
        z.cids.local_cids.active_spec().len() == 1,
        !(z.hs.hs_done is Sent) && !(z.hs.hs_done is Acked) && (z.live.complete ==> z.hs.hs_done is Pending),
        z.lc.lc.phase_spec() is Open ==> crate::api_spec::conn_held::none_marked(z),
        z.hs.peer_tp matches Some(q) ==> q@.initial_max_data == 0,
        z.rx_log.len() > 0 ==> z.rx_log[0].p.kind is OneRtt,
        z.tls_out.h == z.crypto.ctx_h.all_written(),
    ensures
        conn_inv(z),
{
    reveal(crate::api_spec::conn_fed::hs_validated);
    if let Some(s) = z.streams.streams {
        s.lemma_grounded();
    }
    z.crypto.ctx_i.lemma_wf();
    z.crypto.ctx_h.lemma_wf();
    crate::api_spec::conn_flown::lemma_flown_none(z);
    crate::api_spec::conn_crypt::lemma_crypt_none(z.crypto.ctx_i, z.crypto.ctx_h, z.ld);
    crate::cid_went::lemma_unsent();
    reveal(crate::rfc_resets::used_sent);
    crate::api_spec::ids_held::lemma_allowed_new(z.cids.local_cids, z.hs.peer_tp);
    assert(crate::rfc_dcids::dcids_theirs(z)) by {
        reveal(crate::rfc_dcids::dcids_theirs);
        assert forall|q: u64| #[trigger] z.paths.paths.has(q) implies z.paths.paths.path(q).dcid is None by {
            assert(z.paths.paths.ids().contains(q));
        }
    }
    lemma_sat_held(z);
    lemma_sat_quiet(z);
    crate::api_spec::p10a::lemma_ids_logged_new(z.paths.paths, z.cids.peer_cids.received_cids(), z.v_phase_spec() is Closed, z.out_log);
    super::unfold::lemma_unfold_v_closes(z);
    super::unfold::lemma_unfold_v_close_spec(z);
    lemma_sat_trs(z);
    reveal(crate::conn::conn_left_ok);
    reveal(crate::api::recovery::burst_ok);
    super::trans::lemma_v_pto_pos(z);
    crate::api_spec::ld_told::lemma_sat_told(z);
    crate::api_spec::ld_acked::lemma_acked_new(z);
    crate::api_spec::conn_held::lemma_sat_held(z);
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

/// The first half of what `lemma_sat_open_inv1` takes: the CRYPTO state, the streams and the events.
#[verifier::opaque]
spec fn sat_half_a(z: SpecConn, tp: TransportParams) -> bool {
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& z.hs.ids@.client_scid.len() == 0
    &&& z.hs.local_tp == tp
    &&& server_tp_wf(tp@)
    &&& local_tp_ok(tp@)
    &&& z.streams.streams matches Some(s) ==> s.wf() && s.peer_limit(true) == tp.initial_max_streams_bidi
        && s.peer_limit(false) == tp.initial_max_streams_uni
    &&& z.streams.streams matches Some(s) ==> (z.hs.peer_tp matches Some(q) && grants_from(s.grants_spec(), q@)) && s.grants_spec().fs.len() == 0
    &&& z.hs.peer_tp matches Some(q) ==> q@.initial_max_data == 0
    &&& z.live.complete && z.lc.lc.phase_spec() is Open ==> z.streams.streams is Some
    &&& z.streams.events.len() <= EV_CAP
    &&& crate::streams::ev_bytes(z.streams.events) <= crate::streams::EV_DATA_CAP as nat
    &&& z.streams.streams matches Some(s) ==> ev_match(s, event_views(z.streams.events))
    &&& z.cids.cid_updates.len() <= crate::conn::CID_UPDATES_CAP
    // QS-G (QSG-G1).
    &&& z.live.complete ==> !z.live.live_i && !z.live.live_h
    &&& z.live.complete && z.lc.lc.phase_spec() is Open ==> z.hs.peer_tp is Some
    &&& z.live.live_i ==> z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    &&& sat_tops(z)
}

/// ... and the rest: the logs, the packet numbers, the paths and recovery.
#[verifier::opaque]
spec fn sat_half_b(z: SpecConn) -> bool {
    // QS-G (G10).
    &&& z.streams.dead is None
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& z.out_log.len() == 0 && z.spaces.sent_i.next_pn_spec() == 0 || z.out_log == seq![sat_ping()] && z.spaces.sent_i.next_pn_spec() == 1
    &&& z.spaces.sent_h.next_pn_spec() == 0
    &&& z.spaces.sent_1.next_pn_spec() == 0
    &&& z.spaces.recv_h.received_pns() == Set::<u64>::empty()
    // RFC 9001 §4.9: open or closing and not complete, both handshake spaces are live.
    &&& (z.lc.lc.phase_spec() is Open || z.lc.lc.phase_spec() is Closing) && !z.live.complete ==> z.live.live_i && z.live.live_h
    &&& z.paths.paths.active_spec() == 0
    &&& !(z.hs.hs_done is Sent) && !(z.hs.hs_done is Acked) && (z.live.complete ==> z.hs.hs_done is Pending)
    &&& z.lc.lc.phase_spec() is Open ==> crate::api_spec::conn_held::none_marked(z)
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.path(0).dcid is None
    &&& z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
    &&& sat_trace(z.paths.paths.path(0).amp_trace) && z.paths.paths.path(0).chals.len() == 0
    // RFC 9002 §7.7: one packet sent at most, so the allowance has room.
    &&& z.rs matches Some(v) ==> !crate::api::recovery::burst_spent(v)
    &&& crate::conn::conn_ld_ok(z)
    &&& crate::api_spec::ld_told::sat_run(z.ld)
    &&& crate::api_spec::ld_acked::ackless(z.rx_log)
    // A Closed witness still has a space or its streams (RFC 9000 §10.2, `conn_left_ok`).
    &&& z.lc.lc.phase_spec() is Closed ==> z.live.live_i || z.streams.streams is Some
    &&& crate::rfc_conn::conn_tied(z)
    &&& z.paths.paths.wf()
    &&& z.hs.hs_path == 0
    &&& z.rx_log.len() <= 1
    &&& z.cids.peer_cids.entries().len() == 1 && z.cids.peer_cids.entries()[0].4 == 0 && z.cids.peer_cids.current_spec() == z.cids.peer_cids.entries()[0].0
    &&& z.rx_log.len() > 0 ==> z.rx_log[0].p.kind is OneRtt
    &&& sat_unsent(z.lc.lc) && z.cids.local_cids.active_spec().len() == 1
    &&& !(z.hs.hs_done is Sent) && !(z.hs.hs_done is Acked) && (z.live.complete ==> z.hs.hs_done is Pending)
    &&& z.lc.lc.phase_spec() is Open ==> crate::api_spec::conn_held::none_marked(z)
    &&& z.hs.peer_tp matches Some(q) ==> q@.initial_max_data == 0
    &&& z.paths.paths.active_spec() == 0
    &&& z.tls_out.h == z.crypto.ctx_h.all_written()
}

/// `lemma_sat_open_inv1` from the two halves (split: 12M on seed 3 with all of it in one query).
proof fn lemma_sat_halves(z: SpecConn, tp: TransportParams)
    requires
        sat_half_a(z, tp),
        sat_half_b(z),
        z.rx_log.len() > 0 ==> !(z.rx_log[0].p.kind is Handshake),
    ensures
        conn_inv(z),
{
    reveal(sat_half_a);
    reveal(sat_half_b);
    lemma_sat_open_inv1(z, tp);
}

/// The events the trace's views hold are their streams' (`conn_inv`).
spec fn sat_ev_queues(p: SatOpenParts) -> bool {
    let (none, q1, qb) = (event_views(Seq::<StreamEvent>::empty()), event_views(p.ev1), event_views(p.evb));
    &&& ev_match(p.s0, none)
    &&& ev_match(p.s1, q1) && ev_match(p.s2, q1)
    &&& ev_match(p.se, none)
    &&& ev_match(p.s3, qb) && ev_match(p.s4, qb) && ev_match(p.s5, qb) && ev_match(p.s6, qb)
}

proof fn lemma_sat_ev_queues(tp: TransportParams, p: SatOpenParts)
    requires
        sat_open_streams_of(tp, p),
    ensures
        sat_ev_queues(p),
{
    let (q1, qb) = (event_views(p.ev1), event_views(p.evb));
    let e = Seq::<SpecStreamEvent>::empty();
    assert(event_views(Seq::<StreamEvent>::empty()) =~= e);
    lemma_ev_match_fresh(p.s0);
    let n1 = ev_pushed(Seq::<StreamEvent>::empty(), p.ev1);
    assert(e + n1 =~= q1);
    lemma_ev_match_peer(p.s0, p.s1, e, n1);
    lemma_ev_match_release(p.s1, p.s2, q1, 0);
    lemma_poll_steps_all(p.s2, p.se, q1);
    let nb = ev_pushed(Seq::<StreamEvent>::empty(), p.evb);
    assert(e + nb =~= qb);
    lemma_ev_match_peer(p.se, p.s3, e, nb);
    assert(qb + e =~= qb);
    lemma_peer_quiet(p.s3, p.s4);
    lemma_peer_app(p.s4, p.s5, None, Some(0), None);
    lemma_peer_stopped(p.s5, p.s6, 0);
    lemma_ev_match_peer(p.s3, p.s4, qb, e);
    crate::streams::lemma_ev_match_step(p.s4, p.s5, qb, e, None, Some(0));
    lemma_ev_match_peer(p.s5, p.s6, qb, e);
}

/// N4's data bytes for the trace's two event queues: each weighs at most the pump's budget plus one (`h3s_events_load`),
/// which counts its payload bytes.
proof fn lemma_sat_ev_data(tp: TransportParams, p: SatOpenParts)
    requires
        sat_open_streams_of(tp, p),
    ensures
        crate::streams::ev_bytes(p.ev1) <= crate::streams::EV_DATA_CAP as nat,
        crate::streams::ev_bytes(p.evb) <= crate::streams::EV_DATA_CAP as nat,
        crate::streams::ev_bytes(Seq::<StreamEvent>::empty()) == 0,
        sat_ev_queues(p),
{
    lemma_sat_ev_queues(tp, p);
    let e = Seq::<SpecStreamEvent>::empty();
    assert(event_views(Seq::<StreamEvent>::empty()) =~= e);
    assert(e + ev_pushed(Seq::<StreamEvent>::empty(), p.ev1) =~= ev_pushed(Seq::<StreamEvent>::empty(), p.ev1));
    assert(e + ev_pushed(Seq::<StreamEvent>::empty(), p.evb) =~= ev_pushed(Seq::<StreamEvent>::empty(), p.evb));
    crate::streams::lemma_events_load_eq(event_views(p.ev1));
    crate::streams::lemma_events_load_eq(event_views(p.evb));
    assert(crate::crypto_count::frame_load(sat_frame()) == 2);
    assert(crate::streams::EV_DATA_CAP == 0x10_0000);
    assert(crate::conn::B_PUMP == 8192);
}

/// Each view of the trace has the history of its recovery (`sat_ld0` to `sat_ld3`).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_ld(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_zp(w),
        sat_open_views(w, p),
    ensures
        crate::conn::conn_ld_ok(w.zd),
        crate::conn::conn_ld_ok(w.zp) && crate::conn::conn_ld_ok(w.zq) && crate::conn::conn_ld_ok(w.zo) && crate::conn::conn_ld_ok(w.zy),
        crate::conn::conn_ld_ok(w.zx) && crate::conn::conn_ld_ok(w.zs) && crate::conn::conn_ld_ok(w.zr) && crate::conn::conn_ld_ok(w.ze),
        crate::conn::conn_ld_ok(w.zb) && crate::conn::conn_ld_ok(w.zw) && crate::conn::conn_ld_ok(w.zt) && crate::conn::conn_ld_ok(w.zu),
        crate::conn::conn_ld_ok(w.zc) && crate::conn::conn_ld_ok(w.za),
{
    reveal(crate::conn::conn_ld_ok);
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// `sat_ping`, sent on a connection that sent nothing: the logs still say what the next frame is judged by.
proof fn lemma_sat_ping_tied(o: SpecConn, n: SpecConn)
    requires
        crate::rfc_conn::conn_tied(o),
        o.v_phase_spec() is Open,
        crate::conn::conn_peer_inv(o),
        o.polled.len() == 0,
        o.out_log.len() == 0,
        crate::rfc_conn::levels_fresh(crate::conn::rxq_of(o)),
        o.spaces.sent_i == (SpecPns { next_pn: 0, largest_acked: None }),
        o.streams.streams matches Some(s) ==> s.wf(),
        sat_tops(o),
        // The client's one ID is empty, and the PING goes under it.
        o.cids.peer_cids.received_cids().dom().contains(0u64) && o.cids.peer_cids.received_cids()[0u64].0.len() == 0,
        o.cids.peer_cids.entries().len() == 1 && o.cids.peer_cids.entries()[0].2 is None,
        n == (SpecConn {
            paths: n.paths,
            spaces: SpecSpaces { sent_i: SpecPns { next_pn: 1, largest_acked: None }, ..o.spaces },
            rs: n.rs,
            ld: n.ld,
            out_log: seq![sat_ping()],
            lc: SpecLifecycle { idle: n.lc.idle, ..o.lc },
            ..o
        }),
        sat_owes_none(o.spaces.recv_i) && sat_owes_none(o.spaces.recv_h) && sat_owes_none(o.spaces.recv_1),
    ensures
        crate::rfc_conn::conn_tied(n),
{
    broadcast use crate::cid::lemma_stay_same;
    use crate::conn::*;
    let d = sat_ping();
    assert forall|k: PacketKind| (#[trigger] n.v_recv(k)).wf() && n.v_recv(k) == o.v_recv(k) by {
        super::unfold::lemma_unfold_v_recv(o, k);
        super::unfold::lemma_unfold_v_recv(n, k);
    }
    super::unfold::lemma_unfold_v_now_spec(o);
    super::unfold::lemma_unfold_v_now_spec(n);
    assert forall|k: PacketKind| #[trigger] acks_told(o.v_recv(k), n.v_recv(k), k, d.packets) by {
        assert(d.packets[0].frames[0] is Ping);
        lemma_told_same(o.v_recv(k), k, d.packets);
    }
    crate::conn::lemma_credits_view_same(n);
    assert(n.out_log =~= o.out_log.push(d));
    assert forall|k: PacketKind| pns_built(#[trigger] packets_pns(d.packets, k), o.v_sent(k).next_pn_spec(), n.v_sent(k).next_pn_spec()) by {
        super::unfold::lemma_unfold_v_sent(o, k);
        super::unfold::lemma_unfold_v_sent(n, k);
        reveal_with_fuel(packets_pns, 2);
        assert(d.packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
    }
    let fs = sent_frames(d.packets);
    assert(ids_of(fs) =~= Seq::<(u64, Seq<u8>)>::empty()) by {
        reveal_with_fuel(sent_frames, 2);
        assert(d.packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
        crate::conn::lemma_ids_none(fs);
    }
    assert(o.cids.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= o.cids.local_cids.sent_spec());
    assert(polled_placed(n.polled, d)) by {
        assert(polled_streams(n.polled) =~= Seq::<SpecFrame>::empty());
        assert(d.packets[0].frames.skip(d.packets[0].frames.len() as int) =~= Seq::<SpecFrame>::empty());
    }
    assert(crate::rfc_conn::levels_kept(rxq_of(o), rxq_of(n))) by {
        assert forall|k: PacketKind| rxq_of(n).opens(k) implies rxq_of(o).opens(k) && #[trigger] rxq_of(n).crx(k).wf()
            && rxq_of(n).crx(k).inserted_frames() == rxq_of(o).crx(k).inserted_frames() by {
            assert(rxq_of(n).crx(k) == rxq_of(o).crx(k) && rxq_of(o).crx(k).wf());
        }
    }
    lemma_ids_idle(o.rs, o.cids.peer_cids, o.cids.local_cids, Some(d));
    lemma_sat_recs(n);
    assert(crate::api_spec::acks::conn_acks_told(o, n, Some(d))) by {
        reveal(crate::api_spec::acks::conn_acks_told);
    }
    assert forall|k: PacketKind| #[trigger] crate::conn::acks_told(o.v_recv(k), n.v_recv(k), k, d.packets) by {
        super::unfold::lemma_unfold_v_recv(o, k);
        super::unfold::lemma_unfold_v_recv(n, k);
        assert(d.packets[0].frames[0] is Ping);
        crate::conn::lemma_told_same(o.v_recv(k), k, d.packets);
    }
    assert(crate::api_spec::acks::frames_retire(sent_frames(d.packets), o.cids.peer_cids)) by {
        reveal(crate::api_spec::acks::frames_retire);
        reveal_with_fuel(sent_frames, 2);
    }
    assert(crate::cid_went::cid_given(n.cids.peer_cids.received_cids(), d.packets[0].dcid)) by {
        assert(n.cids.peer_cids.received_cids()[0u64].0 =~= d.packets[0].dcid);
    }
    assert(crate::conn::sent_marked(n, Some(d)));
    crate::rfc_conn::lemma_sent_tied(o, n, d);
}

/// The streams `Streams::new` made judge the next frame by the logs.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_fresh(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_tied(w.zp),
        crate::rfc_conn::conn_tied(w.zq),
        crate::rfc_conn::conn_tied(w.zd),
{
    use crate::rfc_conn::*;
    reveal(ids_logged);
    // Every view has the first one's CRYPTO streams, all empty.
    assert forall|z: SpecConn| z.crypto == w.zp.crypto implies #[trigger] levels_fresh(crate::conn::rxq_of(z)) by {
        assert forall|k: PacketKind| (#[trigger] crate::conn::rxq_of(z).crx(k)).wf() && crate::conn::rxq_of(z).crx(k).inserted_frames().len() == 0 by {
            assert(crate::conn::rxq_of(z).crx(k) == crate::conn::rxq_of(w.zp).crx(k));
        }
    }
    assert(levels_fresh(crate::conn::rxq_of(w.zq)) && levels_fresh(crate::conn::rxq_of(w.zd)));
    assert forall|z: SpecConn, k: PacketKind| z.spaces == w.zp.spaces implies (#[trigger] z.v_recv(k)).first_unacked() is None by {
        super::unfold::lemma_unfold_v_recv(z, k);
    }
    assert forall|z: SpecConn| sat_tops(z) implies #[trigger] crate::api_spec::refusals::recs_plain(z) by {
        lemma_sat_recs(z);
    }
    assert(crate::api_spec::refusals::recs_plain(w.zs) && crate::api_spec::refusals::recs_plain(w.zo));
    lemma_sat_recs(w.zp);
    lemma_sat_recs(w.zq);
    lemma_sat_recs(w.zd);
    lemma_fresh_tied(w.zp);
    lemma_fresh_tied(w.zq);
    lemma_fresh_tied(w.zd);
}

/// ... the two closed ones, from the last open one's.
proof fn lemma_sat_open_tied_ends(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
        crate::rfc_conn::conn_tied(w.zu),
    ensures
        crate::rfc_conn::conn_tied(w.zc),
        crate::rfc_conn::conn_tied(w.za),
{
    use crate::rfc_conn::*;
    reveal(ids_logged);
    // Every view has the first one's CRYPTO streams, all empty.
    assert forall|z: SpecConn| z.crypto == w.zp.crypto implies #[trigger] levels_fresh(crate::conn::rxq_of(z)) by {
        assert forall|k: PacketKind| (#[trigger] crate::conn::rxq_of(z).crx(k)).wf() && crate::conn::rxq_of(z).crx(k).inserted_frames().len() == 0 by {
            assert(crate::conn::rxq_of(z).crx(k) == crate::conn::rxq_of(w.zp).crx(k));
        }
    }
    assert(levels_fresh(crate::conn::rxq_of(w.zc)) && levels_fresh(crate::conn::rxq_of(w.za)));
    assert forall|z: SpecConn, k: PacketKind| z.spaces == w.zp.spaces implies (#[trigger] z.v_recv(k)).first_unacked() is None by {
        super::unfold::lemma_unfold_v_recv(z, k);
    }
    assert forall|z: SpecConn| sat_tops(z) implies #[trigger] crate::api_spec::refusals::recs_plain(z) by {
        lemma_sat_recs(z);
    }
    lemma_sat_open_limits(w, p);
    crate::rfc_conn::lemma_rets_below(w.zu);
    crate::rfc_tokens::lemma_tokens_kept(w.zu, w.zc);
    crate::rfc_tokens::lemma_tokens_kept(w.zu, w.za);
    lemma_lawful_same(w.zu, w.zc);
    lemma_lawful_same(w.zu, w.za);
    assert(w.zu.rx_log.take(w.zu.rx_log.len() as int) =~= w.zu.rx_log);
    crate::api_spec::credit::lemma_credit_same(w.zu, w.zc);
    crate::api_spec::credit::lemma_credit_same(w.zu, w.za);
}

/// Each view's streams judge the next frame by its logs (`conn_tied`), up to the packet: the first by what `Streams::new` made, each other
/// by the op that made it.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_tied_first(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_tied(w.zp),
        crate::rfc_conn::conn_tied(w.zq),
        crate::rfc_conn::conn_tied(w.zd),
        crate::rfc_conn::conn_tied(w.zy),
        crate::rfc_conn::conn_tied(w.zo),
        crate::rfc_conn::conn_tied(w.zx),
        crate::rfc_conn::conn_tied(w.zs),
        crate::rfc_conn::conn_frames_lawful(w.zo, w.zs, None),
{
    broadcast use crate::cid::lemma_stay_same;
    use crate::rfc_conn::*;
    reveal(ids_logged);
    // Every view has the first one's CRYPTO streams, all empty.
    assert forall|z: SpecConn| z.crypto == w.zp.crypto implies #[trigger] levels_fresh(crate::conn::rxq_of(z)) by {
        assert forall|k: PacketKind| (#[trigger] crate::conn::rxq_of(z).crx(k)).wf() && crate::conn::rxq_of(z).crx(k).inserted_frames().len() == 0 by {
            assert(crate::conn::rxq_of(z).crx(k) == crate::conn::rxq_of(w.zp).crx(k));
        }
    }
    assert(levels_fresh(crate::conn::rxq_of(w.zq)) && levels_fresh(crate::conn::rxq_of(w.zd)) && levels_fresh(crate::conn::rxq_of(w.zo)) && levels_fresh(crate::conn::rxq_of(w.zy)));
    assert(levels_fresh(crate::conn::rxq_of(w.zs)));
    assert forall|z: SpecConn, k: PacketKind| z.spaces == w.zp.spaces implies (#[trigger] z.v_recv(k)).first_unacked() is None by {
        super::unfold::lemma_unfold_v_recv(z, k);
    }
    assert forall|z: SpecConn| sat_tops(z) implies #[trigger] crate::api_spec::refusals::recs_plain(z) by {
        lemma_sat_recs(z);
    }
    assert(crate::api_spec::refusals::recs_plain(w.zs) && crate::api_spec::refusals::recs_plain(w.zo));
    lemma_sat_open_fresh(w, p);
    lemma_sat_open_limits(w, p);
    p.s0.lemma_removed_released();
    lemma_sat_ping_tied(w.zd, w.zy);
    lemma_tidy_refl(p.s0);
    lemma_same_pns_tied(w.zy, w.zo);
    lemma_sat_open_judged(w, p);
    lemma_sat_pkt_wf(w, p);
    assert(seq![w.pkt][0] == w.pkt);
    let _ = lemma_dgram_tied(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None);
    lemma_lawful_new(w.zx);
    crate::api_spec::credit::lemma_credit_new(w.zx);
    crate::rfc_given::lemma_floor_zero(w.zx.cids.peer_cids);
    crate::rfc_tokens::lemma_tokens_new(w.zx);
}

/// ... those after the packet, from its own.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_tied_rest(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
        crate::rfc_conn::conn_tied(w.zs),
    ensures
        crate::rfc_conn::conn_tied(w.zr),
        crate::rfc_conn::conn_tied(w.ze),
        crate::rfc_conn::conn_tied(w.zb),
        crate::rfc_conn::conn_tied(w.zw),
        crate::rfc_conn::conn_tied(w.zt),
        crate::rfc_conn::conn_tied(w.zu),
{
    broadcast use crate::cid::lemma_stay_same;
    use crate::rfc_conn::*;
    reveal(ids_logged);
    // Every view has the first one's CRYPTO streams, all empty.
    assert forall|z: SpecConn| z.crypto == w.zp.crypto implies #[trigger] levels_fresh(crate::conn::rxq_of(z)) by {
        assert forall|k: PacketKind| (#[trigger] crate::conn::rxq_of(z).crx(k)).wf() && crate::conn::rxq_of(z).crx(k).inserted_frames().len() == 0 by {
            assert(crate::conn::rxq_of(z).crx(k) == crate::conn::rxq_of(w.zp).crx(k));
        }
    }
    assert(levels_fresh(crate::conn::rxq_of(w.zs)) && levels_fresh(crate::conn::rxq_of(w.zr)) && levels_fresh(crate::conn::rxq_of(w.ze)));
    assert(levels_fresh(crate::conn::rxq_of(w.zb)) && levels_fresh(crate::conn::rxq_of(w.zw)) && levels_fresh(crate::conn::rxq_of(w.zt)));
    assert(levels_fresh(crate::conn::rxq_of(w.zu)));
    assert forall|z: SpecConn, k: PacketKind| z.spaces == w.zp.spaces implies (#[trigger] z.v_recv(k)).first_unacked() is None by {
        super::unfold::lemma_unfold_v_recv(z, k);
    }
    assert forall|z: SpecConn| sat_tops(z) implies #[trigger] crate::api_spec::refusals::recs_plain(z) by {
        lemma_sat_recs(z);
    }
    lemma_sat_open_limits(w, p);
    lemma_sat_open_app_a(w, p);
    lemma_sat_open_app_b(w, p);
    lemma_same_pns_tied(w.zs, w.zr);
    crate::conn::lemma_poll_judges(w.zr, w.ze);
    lemma_same_pns_tied(w.zr, w.ze);
    lemma_same_pns_tied(w.ze, w.zb);
    lemma_same_pns_tied(w.zb, w.zw);
    lemma_same_pns_tied(w.zw, w.zt);
    lemma_same_pns_tied(w.zt, w.zu);
}

/// Each view's streams judge the next frame by its logs (`conn_tied`).
proof fn lemma_sat_open_tied(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_tied(w.zp),
        crate::rfc_conn::conn_tied(w.zq),
        crate::rfc_conn::conn_tied(w.zd),
        crate::rfc_conn::conn_tied(w.zy),
        crate::rfc_conn::conn_tied(w.zo),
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
        crate::rfc_conn::conn_frames_lawful(w.zo, w.zs, None),
{
    lemma_sat_open_tied_first(w, p);
    lemma_sat_open_tied_rest(w, p);
    lemma_sat_open_tied_ends(w, p);
}

proof fn lemma_sat_open_inv(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_inv(w),
{
    reveal(conn_sat_open_inv);
    lemma_sat_open_inv_a(w, p);
    lemma_sat_open_inv_b(w, p);
    lemma_sat_open_inv_zs(w, p);
    lemma_sat_open_inv_zr(w, p);
    lemma_sat_open_inv_c(w, p);
    lemma_sat_open_inv_zw(w, p);
    lemma_sat_open_inv_zt(w, p);
    lemma_sat_open_inv_zu(w, p);
    lemma_sat_open_inv_zc(w, p);
    lemma_sat_open_inv_za(w, p);
}

/// From the stop to the closes.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_zu_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zu, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zu_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zu),
{
    assert(w.zu.tls_out.h =~= w.zu.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_tied(w, p);
    lemma_sat_open_limits(w, p);
    reveal(sat_half_b);
}

proof fn lemma_sat_open_inv_zu(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zu),
{
    lemma_sat_open_zu_a(w, p);
    lemma_sat_open_zu_b(w, p);
    lemma_sat_halves(w.zu, w.tp);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zc_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zc, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zc_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zc),
{
    assert(w.zc.tls_out.h =~= w.zc.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_tied(w, p);
    reveal(sat_half_b);
}

proof fn lemma_sat_open_inv_zc(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zc),
{
    lemma_sat_open_zc_a(w, p);
    lemma_sat_open_zc_b(w, p);
    lemma_sat_halves(w.zc, w.tp);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_za_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.za, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_za_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.za),
{
    assert(w.za.tls_out.h =~= w.za.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_tied(w, p);
    reveal(sat_half_b);
}

proof fn lemma_sat_open_inv_za(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.za),
{
    lemma_sat_open_za_a(w, p);
    lemma_sat_open_za_b(w, p);
    lemma_sat_halves(w.za, w.tp);
}

/// `lemma_sat_open_inv`'s views before the send (split for the rlimit).
proof fn lemma_sat_open_inv_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zp),
        conn_inv(w.zq),
        conn_inv(w.zd),
        conn_inv(w.zx),
{
    hide(sat_open_base);
    lemma_sat_open_inv_a1(w, p);
    lemma_sat_open_inv_a2(w, p);
    lemma_sat_open_inv_a3(w, p);
    lemma_sat_open_inv_a4(w, p);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_a1(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zp),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.zp.tls_out.h =~= w.zp.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zp, w.tp);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_a4(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zq),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.zq.tls_out.h =~= w.zq.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zq, w.tp);
}

proof fn lemma_sat_open_inv_a2(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zd),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    // What `zd` takes of `lemma_sat_open_inv1`'s preconditions, in groups: left to the call, Z3's search is seed-unstable.
    let z = w.zd;
    assert(sat_crx(z.crypto.crx_i) && sat_crx(z.crypto.crx_h) && sat_crx(z.crypto.crx_1) && sat_ctx(z.crypto.ctx_i) && sat_ctx(z.crypto.ctx_h));
    assert(z.hs.ids@.client_scid.len() == 0 && z.hs.local_tp == w.tp && server_tp_wf(w.tp@) && local_tp_ok(w.tp@) && z.hs.hs_path == 0);
    assert(z.streams.dead is None && z.streams.events.len() <= EV_CAP && crate::streams::ev_bytes(z.streams.events) <= crate::streams::EV_DATA_CAP as nat);
    assert(z.streams.streams matches Some(s) ==> s.wf() && s.peer_limit(true) == w.tp.initial_max_streams_bidi
        && s.peer_limit(false) == w.tp.initial_max_streams_uni && ev_match(s, event_views(z.streams.events)));
    assert(z.streams.streams matches Some(s) ==> (z.hs.peer_tp matches Some(q) && grants_from(s.grants_spec(), q@) && s.grants_spec().fs.len() == 0));
    assert(sat_tops(z));
    assert(crate::conn::n9_polled(z));
    assert(z.paths.paths.wf() && z.paths.paths.active_spec() == 0 && z.paths.paths.ids() == seq![0u64]);
    assert(z.paths.paths.path(0).dcid is None && z.paths.paths.retired_spec() == Map::<u64, SpecPath>::empty()
        && sat_trace(z.paths.paths.path(0).amp_trace) && z.paths.paths.path(0).chals.len() == 0);
    assert(crate::conn::conn_ld_ok(z));
    assert(crate::api_spec::ld_told::sat_run(z.ld) && crate::api_spec::ld_acked::ackless(z.rx_log));
    assert(crate::rfc_conn::conn_tied(z));
    assert(sat_unsent(z.lc.lc) && z.cids.local_cids.active_spec().len() == 1 && z.cids.cid_updates.len() == 0);
    assert(z.lc.lc.phase_spec() is Open ==> crate::api_spec::conn_held::none_marked(z));
    assert(w.zd.tls_out.h =~= w.zd.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zd, w.tp);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_a3(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zx),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.zx.tls_out.h =~= w.zx.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zx, w.tp);
}

/// From the send to the release.
proof fn lemma_sat_open_inv_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zy),
        conn_inv(w.zo),
{
    hide(sat_open_base);
    lemma_sat_open_inv_sent(w, p);
    lemma_sat_open_inv_done(w, p);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zy_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zy, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zy_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zy),
{
    assert(w.zy.tls_out.h =~= w.zy.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_open_tied(w, p);
    reveal(sat_half_b);
}

/// After the send.
proof fn lemma_sat_open_inv_sent(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zy),
{
    lemma_sat_open_zy_a(w, p);
    lemma_sat_open_zy_b(w, p);
    lemma_sat_halves(w.zy, w.tp);
}

/// `lemma_sat_open_tied` of the view after the handshake alone (for the rlimit of its user).
proof fn lemma_sat_zo_tied(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_tied(w.zo),
{
    lemma_sat_open_tied(w, p);
}

/// `lemma_sat_open_limits` of the first streams.
proof fn lemma_sat_zo_limits(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zo.streams.streams matches Some(s) ==> ev_match(s, event_views(w.zo.streams.events)),
        p.s0.wf(),
        p.s0.marks_spec() == crate::streams::Marks::none(),
        tidy(p.s0),
        grants_from(p.s0.grants_spec(), w.tp_peer@) && p.s0.grants_spec().fs.len() == 0,
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
}

/// After the handshake.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_done(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zo),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_zo_limits(w, p);
    lemma_sat_zo_tied(w, p);
    assert(w.zo.tls_out.h =~= w.zo.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zo, w.tp);
}

/// The datagram and the release.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_zs(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zs),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.zs.tls_out.h =~= w.zs.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zs, w.tp);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zr_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zr, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zr_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zr),
{
    assert(w.zr.tls_out.h =~= w.zr.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_tied(w, p);
    lemma_sat_open_limits(w, p);
    reveal(sat_half_b);
}

proof fn lemma_sat_open_inv_zr(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zr),
{
    lemma_sat_open_zr_a(w, p);
    lemma_sat_open_zr_b(w, p);
    lemma_sat_halves(w.zr, w.tp);
}

/// The events polled.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_ze(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.ze),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.ze.tls_out.h =~= w.ze.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.ze, w.tp);
}

/// The backlog step.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_zb(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zb),
{
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    lemma_sat_open_tied(w, p);
    assert(w.zb.tls_out.h =~= w.zb.crypto.ctx_h.all_written());
    lemma_sat_open_inv1(w.zb, w.tp);
}

proof fn lemma_sat_open_inv_c(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.ze),
        conn_inv(w.zb),
{
    lemma_sat_open_inv_ze(w, p);
    lemma_sat_open_inv_zb(w, p);
}

/// The write.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_zw_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zw, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zw_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zw),
{
    assert(w.zw.tls_out.h =~= w.zw.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_open_tied(w, p);
    reveal(sat_half_b);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_zw(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zw),
{
    lemma_sat_open_zw_a(w, p);
    lemma_sat_open_zw_b(w, p);
    lemma_sat_halves(w.zw, w.tp);
}

/// The reset.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_zt_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_a(w.zt, w.tp),
{
    lemma_sat_open_limits(w, p);
    lemma_sat_ev_data(w.tp, p);
    reveal(sat_half_a);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_zt_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_half_b(w.zt),
{
    assert(w.zt.tls_out.h =~= w.zt.crypto.ctx_h.all_written());
    lemma_sat_open_ld(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_limits(w, p);
    lemma_sat_open_tied(w, p);
    reveal(sat_half_b);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_inv_zt(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_inv(w.zt),
{
    lemma_sat_open_zt_a(w, p);
    lemma_sat_open_zt_b(w, p);
    lemma_sat_halves(w.zt, w.tp);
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
        forall|src: ISet<SpecFrame>, stp: Option<u64>| #[trigger] hist_core(s, s, src, None, ISet::empty(), stp),
        conn_limits_kept(z, z),
        conn_turn(z, z),
{
    lemma_turn_refl(s);
    assert forall|src: ISet<SpecFrame>, stp: Option<u64>| #[trigger] hist_core(s, s, src, None, ISet::empty(), stp) by {
        lemma_hist_refl(s, src);
        reveal(hist_core);
        assert forall|x: u64| stop_moved(s.rx_spec(x).stop, (#[trigger] s.rx_spec(x)).stop, stp == Some(x)) by {}
    }
    let e = z.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    lemma_peer_step_refl(s, ev_pushed(e, e));
}

/// The receive state of a space with no packet processed.
pub open spec fn sat_owes_none(r: crate::ack_track::RecvPns) -> bool {
    r.wf() && r.first_unacked() is None
}

/// One ack-eliciting packet taken at time 0 and no ACK sent since.
#[verifier::opaque]
pub open spec fn sat_owed(r: crate::ack_track::RecvPns) -> bool {
    &&& r.eliciting_since_ack() == 1
    &&& r.first_unacked() == Some(0u64)
    &&& !r.ack_blocked()
}

/// An Open, complete view with fresh CRYPTO, spaces, timers and CIDs, and well-formed streams: what
/// `conn_sat_open_at`'s witnesses read.
pub open spec fn sat_open_ready(z: SpecConn, tp_peer: TransportParams) -> bool {
    &&& z.lc.lc.phase_spec() is Open
    &&& z.cids.local_cids.issued() == z.cids.issued_g
    &&& z.lc.lc.close_spec() is None
    &&& z.live == SpecLive { live_i: false, live_h: false, complete: true }
    &&& z.hs.peer_tp == Some(tp_peer)
    &&& z.hs.local_tp.max_idle_timeout == 0
    &&& tp_peer.max_idle_timeout == 0
    &&& sat_crx(z.crypto.crx_i)
    &&& sat_crx(z.crypto.crx_h)
    &&& sat_crx(z.crypto.crx_1)
    &&& sat_ctx(z.crypto.ctx_i)
    &&& sat_ctx(z.crypto.ctx_h)
    &&& z.spaces.sent_i.next_pn_spec() <= 1
    &&& z.spaces.sent_h.next_pn_spec() == 0
    &&& z.spaces.sent_1.next_pn_spec() == 0
    &&& z.rs is Some
    &&& z.rs matches Some(v) ==> v.space_count[1] == 0 && v.space_count[2] == 0 && v.probes_owed == rec_init(0).probes_owed
        && v.loss_time == rec_init(0).loss_time && !crate::api::recovery::burst_spent(v)
        && crate::api::recovery::rec_limited(v, 0) && crate::api_spec::conn_paths::others_limited(v, 0)
    &&& z.ld.now_state().v.rtt.contains_key(0)
    &&& z.rs == Some(z.ld.now_state().v)
    &&& z.spaces.recv_i.eliciting_since_ack() == 0
    &&& z.spaces.recv_h.eliciting_since_ack() == 0
    &&& z.spaces.recv_1.eliciting_since_ack() == 0 || sat_owed(z.spaces.recv_1) && z.hs.local_tp.max_ack_delay == 25
    &&& sat_tops(z)
    &&& z.paths.paths.wf()
    &&& z.paths.paths.ids() == seq![0u64]
    &&& z.paths.paths.active_spec() == 0
    &&& z.paths.paths.path(0).challenge is None
    &&& z.paths.paths.path(0).responses.len() == 0
    &&& z.paths.chal_used == 0
    &&& z.cids.cid_updates.len() == 0
    &&& crate::conn::n9_polled(z)
    &&& z.cids.tokens_registered.len() == 0
    &&& z.cids.peer_cids.entries().len() == 1
    &&& z.cids.peer_cids.current_spec() == z.cids.peer_cids.entries()[0].0
    &&& z.cids.peer_cids.entries()[0].2 is None && z.cids.peer_cids.entries()[0].4 == 0
    &&& z.streams.streams matches Some(s) && s.wf()
    &&& z.streams.dead is None
    &&& z.polled.len() == 0
    // `sat_rand`'s first draw is the handshake's ID again: a short connection has been refused one.
    &&& crate::cid::draw_refused(z.cids.local_cids, sat_rand(), 4)
    // none armed, or one since the completing call
    &&& z.redraw_at == u64::MAX || z.redraw_at == crate::api_spec::conn_paths::v_at_once(z.now)
}

/// No timer on a ready view but that of the one ACK owed, `max_ack_delay` after its packet came at time 0: no idle timeout
/// negotiated, nothing in flight, no challenge.
proof fn lemma_sat_open_timers(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
    ensures
        z.v_idle_term() is None,
        forall|k: PacketKind| k != PacketKind::OneRtt ==> #[trigger] z.v_ack_term(k) is None,
        z.v_ack_term(PacketKind::OneRtt) matches Some(t) ==> t == 25_000,
        forall|k: PacketKind| #[trigger] z.v_rs_term(k) is None,
        forall|q: PathId| #[trigger] z.paths.paths.has(q) ==> !timed(z.paths.paths.path(q)),
        z.redraw_at == u64::MAX ==> forall|t: u64| #[trigger] z.v_timers_later(t),
        z.v_acks_later(0),
        z.redraw_at == u64::MAX ==> z.v_timers_cover(z.v_ack_term(PacketKind::OneRtt)),
        z.v_rec_armed(z.v_ack_term(PacketKind::OneRtt)),
        z.v_ld_alone(z.v_ack_term(PacketKind::OneRtt)),
        forall|t: u64| #[trigger] z.v_pto_timed(z, t),
{
    reveal(sat_owed);
    assert forall|q: PathId| #[trigger] z.paths.paths.has(q) implies q == 0 by {
        assert(z.paths.paths.ids().contains(q));
    }
    assert forall|k: PacketKind| k != PacketKind::OneRtt implies #[trigger] z.v_ack_term(k) is None by {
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
        // The view is the last of a trace that every op of `ConnApi` allows, from `accept` on.
        conn_sat_open(w),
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
    assert(z.spaces.sent_1 == w.zp.spaces.sent_1);
    assert(z.spaces.recv_1 == w.zs.spaces.recv_1);
    assert(z.live == w.zo.live);
    assert(z.v_left_for_ack() == 1200);
    assert(z.v_header_bytes_spec(k) == 1);
    assert(z.v_probe_fits(k));
    assert(!z.v_probes_out());
    lemma_sat_open(w, p);
}

/// The address is not validated and its budget is spent: nothing goes from the view after completion.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_quiet(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_poll_transmit(w.zo, w.zo, 0, None),
{
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_evidence(w, p);
    lemma_sat_open_limits(w, p);
    reveal(crate::api_spec::ld_run::sat_d1);
    reveal(crate::api_spec::ld_run::sat_d2);
    reveal(crate::api_spec::ld_run::sat_d3);
    assert(crate::api::recovery::rec_limited(w.zo.rs->0, 0));
    assert(sat_open_ready(w.zo, w.tp_peer));
    assert(crate::conn::log_spun(w.zo.v_out_log(), w.zo.paths.spin)) by {
        super::unfold::lemma_unfold_v_out_log(w.zo);
        reveal(crate::conn::log_spun);
    }
    lemma_sat_open_tx(w.zo, w.tp_peer);
}

/// RFC 9000 §8.1: the client sent 1600 bytes and got 1200, so a probe has room on the witness's one path.
proof fn lemma_sat_room(z: SpecConn)
    requires
        z.paths.paths.ids() == seq![0u64],
        z.paths.paths.active_spec() == 0,
        z.paths.paths.path(0).amp_trace == seq![AmpEv::Recv(400), AmpEv::Sent(1200), AmpEv::Recv(1200)],
    ensures
        crate::conn::let_out(z, z.v_ld_env()),
{
    use crate::amp::{has_room, recv_sum, sent_sum};
    use crate::api_spec::path_run::run_may;
    reveal(crate::conn::let_out);
    super::unfold::lemma_unfold_v_ld_env(z);
    let t0 = Seq::<AmpEv>::empty();
    let t1 = t0.push(AmpEv::Recv(400));
    let t2 = t1.push(AmpEv::Sent(1200));
    let t3 = t2.push(AmpEv::Recv(1200));
    assert(t1.drop_last() =~= t0 && t2.drop_last() =~= t1 && t3.drop_last() =~= t2);
    assert(recv_sum(t0) == 0 && sent_sum(t0) == 0);
    assert(recv_sum(t1) == 400 && sent_sum(t1) == 0);
    assert(recv_sum(t2) == 400 && sent_sum(t2) == 1200);
    assert(recv_sum(t3) == 1600 && sent_sum(t3) == 1200);
    assert(run_may(t0));
    assert(run_may(t1));
    assert(run_may(t2));
    assert(run_may(t3));
    assert(z.paths.paths.path(0).amp_trace =~= t3);
    assert(z.paths.paths.ids().contains(0u64)) by {
        assert(z.paths.paths.ids()[0] == 0u64);
    }
    assert(z.paths.paths.has(0));
    assert(has_room(tr(z.paths.paths, 0)));
}

/// The timer goes by path 0's slot.
proof fn lemma_sat_slot(z: SpecConn)
    requires
        z.paths.paths.active_spec() == 0,
    ensures
        z.v_ld_env().active == 0,
{
    super::unfold::lemma_unfold_v_ld_env(z);
    assert(crate::api_spec::evict::path_slot(0) == 0);
}

/// The witnesses that leave a ready view as it is.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_at(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
        // the witness `on_timeout` leaves as it is has nothing due
        z.redraw_at == u64::MAX,
        crate::conn::let_out(z, z.v_ld_env()),
    ensures
        conn_sat_open_at(z, tp_peer),
{
    crate::cid::lemma_refused_repeated(z.cids.local_cids, sat_rand());
    crate::conn::lemma_judged_empty(z, z, 1, 0, None);
    crate::rfc_conn::lemma_lawful_none(z, z);
    crate::api_spec::path_by::lemma_by_self(z.paths.paths, 1, ISet::empty());
    crate::rfc_conn::lemma_logged_none(z, z, 1, 0, 0, Seq::empty(), None);
    crate::rfc_conn::lemma_ends_last(z, z, 1, 0, 0, Seq::empty(), None);
    crate::api_spec::echoes::lemma_echoes_still(z, z, None);
    reveal(conn_sat_open_at);
    reveal(crate::api::recovery::burst_ok);
    crate::conn::lemma_cids_inv_polled(z);
    super::unfold::lemma_unfold_v_updates_spec(z);
    assert(z.cids.cid_updates =~= Seq::<crate::route::CidUpdate>::empty());
    crate::conn::lemma_fold_empty(z.cids.routed_g);
    let s = z.streams.streams->0;
    crate::conn::lemma_rec_kept_refl(z);
    crate::api_spec::path_heard::lemma_tr_refl(z.paths.paths);
    crate::api_spec::path_heard::lemma_step_same(z.paths.paths, z.paths.paths, crate::api_spec::path_heard::PathWhy::Timer(z.v_pto_spec()), z.now, Seq::empty());
    lemma_sat_rx_none(z, true);
    lemma_sat_rx_none(z, false);
    lemma_sat_refl(z, s);
    lemma_sat_crypto(z);
    lemma_sat_open_timers(z, tp_peer);
    // QC6CUT5-R1: no probe is owed.
    super::unfold::lemma_unfold_v_probes_out(z);
    assert forall|k: PacketKind| !#[trigger] z.v_probe_owed_spec(k) by {
        super::unfold::lemma_unfold_v_probe_owed_spec(z, k);
    }
    reveal(SpecConn::v_read_same);
    super::unfold::lemma_unfold_v_ld_env(z);
    crate::conn::lemma_chals_kept(z.paths.paths, z.paths.paths, sat_rand(), 0);
    crate::api_spec::conn_paths::lemma_kept_timer(z, z, sat_rand());
    assert(!z.paths.paths.has(1));
    assert(Seq::<crate::route::CidUpdate>::empty().skip(0) =~= Seq::<crate::route::CidUpdate>::empty());
    assert forall|t: [u8; 16]| !crate::cid::reset_match(z.cids.peer_cids.entries(), t@) by {
        let e = z.cids.peer_cids.entries();
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).4 == 0 || !crate::cid::tok_is(e[i].2, t@) by {
            assert(i == 0);
        }
    }
    assert(crate::conn::conn_ld_timed(z, z)) by {
        reveal(crate::api_spec::ld_out::ran_out);
        lemma_sat_slot(z);
    }
}

/// A ready view has a packet number left: its one space in use, 1-RTT, has numbered no packet.
proof fn lemma_sat_numbers(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
    ensures
        !z.v_pn_out(),
{
    super::unfold::lemma_unfold_v_pn_out(z);
    if z.v_pn_out() {
        let k = choose|k: PacketKind| #[trigger] z.v_tx_live(k) && z.v_pn_spent(k);
        super::unfold::lemma_unfold_v_tx_live(z, k);
        super::unfold::lemma_unfold_v_live(z, k);
        super::unfold::lemma_unfold_v_pn_spent(z, k);
        super::unfold::lemma_unfold_v_sent(z, k);
        vstd::arithmetic::power2::lemma2_to64();
        assert(k is OneRtt);
    }
}

/// `poll_transmit`'s witness that leaves a ready view as it is: ruling POLLC-R1, `None` only where no stream frame is
/// owed (the trace's last view owes a RESET_STREAM, so its witness is the first ready view's).
proof fn lemma_sat_open_tx(z: SpecConn, tp_peer: TransportParams)
    requires
        sat_open_ready(z, tp_peer),
        z.paths.paths.path(0).budget == 0,
        crate::conn::log_spun(z.v_out_log(), z.paths.spin),
    ensures
        conn_step_poll_transmit(z, z, 0, None),
{
    reveal(crate::api_spec::acks::conn_acks_told);
    super::unfold::lemma_unfold_v_peer_ids(z);
    lemma_sat_numbers(z, tp_peer);
    crate::conn::lemma_ids_idle(z.rs, z.cids.peer_cids, z.cids.local_cids, None);
    // No byte may go, so no owed frame fits.
    let k1 = PacketKind::OneRtt;
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_room_spec(z, k1, z.v_left_for_ack() as nat);
    super::unfold::lemma_unfold_v_stream_fits(z);
    super::unfold::lemma_unfold_v_done_state(z);
    reveal(crate::api::recovery::burst_ok);
    super::unfold::lemma_unfold_v_streams_out(z);
    super::unfold::lemma_unfold_v_stream_fits(z);
    super::unfold::lemma_unfold_v_left_for_ack(z);
    super::unfold::lemma_unfold_v_active_dcid_spec(z);
    super::unfold::lemma_unfold_v_header_bytes_spec(z, PacketKind::OneRtt);
    super::unfold::lemma_unfold_v_room_spec(z, PacketKind::OneRtt, z.v_left_for_ack() as nat);
    crate::conn::lemma_cids_inv_polled(z);
    super::unfold::lemma_unfold_v_updates_spec(z);
    assert(z.cids.cid_updates =~= Seq::<crate::route::CidUpdate>::empty());
    crate::conn::lemma_fold_empty(z.cids.routed_g);
    let s = z.streams.streams->0;
    crate::conn::lemma_rec_kept_refl(z);
    crate::api_spec::path_heard::lemma_sent_none(z.paths.paths, z.now);
    crate::api_spec::echoes::lemma_echoes_still(z, z, None);
    crate::api_spec::ld_run::lemma_sent_refl(z.ld, z.v_peer_mad_spec());
    crate::api_spec::ld_run::lemma_polled_some(z.ld, z.ld, z.ld, z.v_peer_mad_spec(), true);
    crate::conn::lemma_credits_view_same(z);
    lemma_sat_rx_none(z, true);
    lemma_sat_rx_none(z, false);
    lemma_sat_refl(z, s);
    super::unfold::lemma_unfold_v_polled(z);
    crate::streams::lemma_frame_set_empty();
    assert(z.v_polled() =~= Seq::<SpecFrame>::empty());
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
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i]).4 == 0 || !crate::cid::tok_is(e[i].2, t@) by {
            assert(i == 0);
        }
    }
}

/// `accept`, then `on_peer_params`' Ok path.
proof fn lemma_sat_open_hs(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(sat_first(w.zp.v_odcid_spec())),
        conn_step_accept(sat_first(w.zp.v_odcid_spec()), 1200, 0, 0, sat_rand(), w.tp, Some(w.zp)),
        conn_step_on_peer_params(w.zp, w.zq, w.tp_peer, None, 0),
{
    lemma_sat_only_path0(w.zp);
    lemma_sat_recs(w.zp);
    crate::api_spec::refusals::lemma_rec_new(w.zp);
    crate::conn::lemma_cids_inv_polled(w.zq);
    crate::conn::lemma_rec_kept_same(w.zp, w.zq);
    lemma_sat_crypto(w.zp);
    lemma_sat_crypto(w.zq);
    super::unfold::lemma_unfold_v_phase_spec(w.zp);
    assert forall|k: PacketKind| (#[trigger] w.zp.v_recv(k)).received_pns() == Set::<u64>::empty() && w.zp.v_recv(k).largest_spec() is None by {
        super::unfold::lemma_unfold_v_recv(w.zp, k);
    }
    let (zp, zq) = (w.zp, w.zq);
    assert(zp.v_client_scid_spec() =~= Seq::<u8>::empty());
    assert(zp.v_out_log() =~= Seq::<crate::datagram::SpecOutDatagram>::empty());
    // on_peer_params: the fresh table is its own `streams_fresh` start.
    crate::conn::lemma_conn_peer_step_open(zp, zq);
}

/// `on_handshake_complete`'s Ok path, and its close for an ALPN that is not h3.
proof fn lemma_sat_open_done(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_on_handshake_complete(w.zy, w.zo, sat_h3(), 0, sat_rand()),
        conn_step_on_handshake_complete(w.zq, w.zx, sat_h2(), 0, sat_rand()),
{
    lemma_sat_open_done_h3(w, p);
    lemma_sat_open_done_h2(w, p);
}

/// The recovery's side of the completion with `h3`.
#[verifier::spinoff_prover]
proof fn lemma_sat_done_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_rec_kept(w.zy, w.zo),
        conn_ld_completed(w.zy, w.zo),
        crate::api::recovery::rec_completed(w.zy.rs->0, w.zo.rs->0, w.zy.v_live(PacketKind::Initial), w.zy.v_live(PacketKind::Handshake)),
{
    reveal(crate::api::recovery::burst_ok);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    crate::api_spec::ld_run::lemma_sat_ld();
    assert(crate::conn::ld_drops(sat_ld1(), sat_ldi(), PacketKind::Initial, true));
    assert(crate::conn::ld_drops(sat_ldi(), sat_ld2(), PacketKind::Handshake, true));
}

/// The completion with `h3`.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_done_h3(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_on_handshake_complete(w.zy, w.zo, sat_h3(), 0, sat_rand()),
{
    hide(crate::conn::conn_ld_completed);
    reveal(crate::api_spec::conn_paths::v_armed);
    reveal(crate::api_spec::conn_paths::v_due);
    lemma_sat_unheard(w.zo);
    lemma_sat_only_path0(w.zp);
    lemma_sat_done_rec(w, p);
    crate::conn::lemma_cids_inv_polled(w.zy);
    lemma_sat_crypto(w.zy);
    super::unfold::lemma_unfold_v_done_state(w.zy);
    lemma_sat_crypto(w.zp);
    super::unfold::lemma_unfold_v_done_state(w.zo);
    lemma_sat_refl(w.zy, p.s0);
    assert(sat_h2()[1] != sat_h3()[1]);
}

/// `lemma_sat_open_done_h2`'s clauses about recovery (split from it: 7.6M on one seed).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_h2_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_rec_kept(w.zq, w.zx),
        conn_ld_completed(w.zq, w.zx),
{
    lemma_sat_only_path0(w.zp);
    reveal(crate::api::recovery::burst_ok);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    crate::api_spec::ld_run::lemma_sat_ld();
    crate::conn::lemma_rec_kept_same(w.zq, w.zx);
}

/// The completion with another protocol, which closes.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_done_h2(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_on_handshake_complete(w.zq, w.zx, sat_h2(), 0, sat_rand()),
{
    super::unfold::lemma_unfold_v_pto_spec(w.zx);
    reveal(crate::api_spec::ld_run::sat_d1);
    reveal(crate::api_spec::ld_run::sat_d2);
    reveal(crate::api_spec::ld_run::sat_d3);
    reveal_with_fuel(crate::conn::pto_max, 3);
    assert(crate::api_spec::evict::slots(w.zx.paths.paths.ids()) =~= seq![0u64]);
    assert(w.zx.rs->0.rtt[0] == crate::api::recovery::rtt_init());
    assert(w.zx.v_pto_spec() == 1_024_000);
    reveal(crate::api_spec::conn_paths::v_armed);
    reveal(crate::api_spec::conn_paths::v_due);
    lemma_sat_only_path0(w.zp);
    lemma_sat_open_h2_rec(w, p);
    crate::conn::lemma_cids_inv_polled(w.zq);
    lemma_sat_crypto(w.zp);
    lemma_sat_crypto(w.zq);
    super::unfold::lemma_unfold_v_done_state(w.zq);
    super::unfold::lemma_unfold_v_done_state(w.zx);
    lemma_sat_refl(w.zq, p.s0);
    assert(sat_h2()[1] != sat_h3()[1]);
}

/// What the two views of the send say by themselves (split from `lemma_sat_open_send` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_send_facts(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zd.paths.paths.ids()[0] == 0u64,
        w.zd.v_out_log().push(sat_ping()) =~= w.zy.v_out_log(),
        conn_tx_ended(w.zd, w.zy),
        w.zy.hs.ids@.client_scid =~= Seq::<u8>::empty(),
        crate::api_spec::ld_caught::all_low(w.zy.ld),
        crate::conn::log_spun(w.zd.v_out_log(), w.zd.paths.spin),
{
    let (o, n) = (w.zd, w.zy);
    crate::api_spec::ld_run::lemma_sat_ld();
    super::unfold::lemma_unfold_v_done_state(o);
    super::unfold::lemma_unfold_v_done_state(n);
    assert(o.paths.paths.ids()[0] == 0u64);
    assert(o.v_out_log().push(sat_ping()) =~= n.v_out_log());
    assert(conn_tx_ended(o, n)) by {
        super::unfold::lemma_unfold_v_phase_spec(n);
    }
    assert(n.hs.ids@.client_scid =~= Seq::<u8>::empty());
    assert(crate::api_spec::ld_caught::all_low(n.ld)) by {
        reveal(crate::api_spec::ld_caught::all_low);
        assert(n.ld.steps =~= crate::api_spec::ld_run::sat_ld1().steps);
        assert(crate::api::recovery::sat_rec().frames =~= Seq::empty());
    }
    assert(crate::conn::log_spun(o.v_out_log(), o.paths.spin)) by {
        super::unfold::lemma_unfold_v_out_log(o);
        reveal(crate::conn::log_spun);
    }
}

/// The send of `sat_ping` before completion.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_send(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_poll_transmit(w.zd, w.zy, 0, Some(sat_ping())),
{
    let (o, n) = (w.zd, w.zy);
    lemma_sat_open_rec(w, p);
    lemma_sat_open_rest(w, p);
    lemma_sat_ping_ok(o, n);
    lemma_sat_blocked(n);
    lemma_sat_open_sent(w, p);
    super::unfold::lemma_unfold_v_done_state(o);
    super::unfold::lemma_unfold_v_done_state(n);
    lemma_sat_open_send_facts(w, p);
    lemma_sat_send_step(o, n);
}

/// What `sat_ping` itself is, sent from `o` to `n` (split from `lemma_sat_send_step` for the rlimit).
proof fn lemma_sat_send_ping(o: SpecConn, n: SpecConn)
    requires
        n.v_done_state() == o.v_done_state(),
        n.hs.ids@.client_scid == Seq::<u8>::empty(),
        o.paths.paths.has(0),
        !o.paths.paths.path(0).mtu_failed,
        o.lc.lc.phase_spec() is Open,
        o.live == (SpecLive { live_i: true, live_h: true, complete: false }),
        o.spaces.sent_i.next_pn == 0,
        o.spaces.sent_h.next_pn == 0,
        o.spaces.sent_1.next_pn == 0,
    ensures
        ({
            let d = sat_ping();
            &&& initial_padded(d)
            &&& v_same_dcid(d)
            &&& o.v_mtu_failed_at(d.path) ==> mtu_failed_frames(d)
            &&& n.v_responses_echoed(o, d)
            &&& o.v_challenges_recorded(d)
            &&& path_expanded(d, o.v_budget_at(d.path), o.v_sent_at(d.path))
            &&& n.v_dcid_unshared(d)
            &&& done_sent(o.v_done_state(), n.v_done_state(), d)
            &&& done_polled(o.rs, o.v_done_state(), n.v_done_state(), d)
            &&& forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).pn < PN_MAX
            &&& conn_sent_held(o, Some(d))
            &&& conn_limited(n, Some(d))
            &&& close_tx_ok(o, Some(d))
            &&& forall|k: PacketKind| !(#[trigger] o.v_live(k) && o.v_sent(k).next_pn_spec() == pn_end(k))
        }),
{
    lemma_sat_ping();
    assert forall|k: PacketKind| !(#[trigger] o.v_no_pn(k)) by {
        super::unfold::lemma_unfold_v_no_pn(o, k);
        super::unfold::lemma_unfold_v_sent(o, k);
        vstd::arithmetic::power2::lemma_pow2_pos(32);
    }
}

/// `sat_ping` gives and retires no connection ID (split from `lemma_sat_send_step` for the rlimit).
proof fn lemma_sat_send_ids(o: SpecConn, n: SpecConn)
    requires
        n.cids == o.cids,
    ensures
        crate::conn::rets_acked(o.rs, o.v_peer_ids(), n.v_peer_ids()),
        crate::api_spec::ids_held::ids_live(n, sat_ping()),
{
    super::unfold::lemma_unfold_v_peer_ids(o);
    super::unfold::lemma_unfold_v_peer_ids(n);
    crate::conn::lemma_ids_idle(o.rs, o.cids.peer_cids, o.cids.local_cids, Some(sat_ping()));
    assert(crate::conn::ids_of(crate::conn::sent_frames(sat_ping().packets)) =~= Seq::<(u64, Seq<u8>)>::empty()) by {
        reveal_with_fuel(crate::conn::sent_frames, 2);
        assert(sat_ping().packets.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
        crate::conn::lemma_ids_none(crate::conn::sent_frames(sat_ping().packets));
    }
    assert(crate::api_spec::ids_held::ids_live(n, sat_ping())) by {
        reveal(crate::api_spec::ids_held::ids_live);
    }
    assert(o.cids.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= o.cids.local_cids.sent_spec());
}

/// The streams gave it no frame (split from `lemma_sat_send_step` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_send_polled(o: SpecConn, n: SpecConn)
    requires
        n.streams == o.streams,
        n.polled.len() == 0,
        n.v_polled().len() == 0,
        conn_hist_step(o, n, ISet::empty(), None),
    ensures
        crate::conn::polled_placed(n.v_polled(), sat_ping()),
        conn_credits_sent(o, n),
        conn_hist_sent(o, n, ISet::empty(), None, crate::streams::frame_set(n.v_polled())),
        crate::streams::frames_held(n.v_streams_view(), n.v_polled()),
{
    crate::conn::lemma_credits_view_same(n);
    assert(crate::conn::polled_placed(n.v_polled(), sat_ping())) by {
        assert(crate::conn::polled_streams(n.v_polled()) =~= Seq::<SpecFrame>::empty());
        let f = sat_ping().packets[0].frames;
        assert(f.skip(f.len() as int) =~= Seq::<SpecFrame>::empty());
    }
    crate::streams::lemma_frame_set_empty();
    super::unfold::lemma_unfold_v_polled(n);
    assert(n.v_polled() =~= Seq::<SpecFrame>::empty());
}

/// `conn_step_poll_transmit` from its parts, over the two views alone (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_send_step(o: SpecConn, n: SpecConn)
    requires
        n.cids == o.cids,
        n.streams == o.streams,
        o.streams.streams matches Some(s) ==> s.wf(),
        n.v_phase_spec() is Open,
        n.v_polled().len() == 0,
        crate::conn::conn_ld_sent(o, n, false),
        ld_sent::conn_sent_counted(o, n, Some(sat_ping())),
        n.v_poll_left() < o.v_poll_left(),
        n.v_burst_live(),
        n.v_crypto_kept(o),
        v_drained_kept(n, o),
        conn_peer_step(o, n),
        conn_hist_step(o, n, ISet::empty(), None),
        conn_turn(o, n),
        frame_poll_transmit(o, n),
        v_transmit_ok(o, n, sat_ping()),
        n.v_timers_later(0),
        n.v_done_state() == o.v_done_state(),
        n.v_out_log() == o.v_out_log().push(sat_ping()),
        n.polled.len() == 0,
        n.now == 0,
        o.now == 0,
        conn_paths_sent(o, n, Some(sat_ping())),
        crate::api_spec::echoes::echoes_out(o, n, Some(sat_ping())),
        conn_paths_kept(o, n),
        conn_tx_ended(o, n),
        n.hs.ids@.client_scid == Seq::<u8>::empty(),
        o.paths.paths.has(0),
        !o.paths.paths.path(0).mtu_failed,
        o.lc.lc.phase_spec() is Open,
        o.live == (SpecLive { live_i: true, live_h: true, complete: false }),
        o.spaces.sent_i.next_pn == 0,
        o.spaces.sent_h.next_pn == 0,
        o.spaces.sent_1.next_pn == 0,
        sat_ctx(o.crypto.ctx_h),
        o.cids.peer_cids.entries().len() == 1,
        o.cids.peer_cids.entries()[0].2 is None,
        crate::api_spec::ld_caught::all_low(n.ld),
        crate::conn::log_spun(o.v_out_log(), o.paths.spin),
        n.paths.spin == o.paths.spin,
    ensures
        conn_step_poll_transmit(o, n, 0, Some(sat_ping())),
{
    hide(v_transmit_ok);
    assert(crate::api_spec::ld_reported::dgram_anew(n.ld, sat_ping())) by {
        reveal(crate::api_spec::ld_reported::dgram_anew);
    }
    assert(sat_ping().packets[0].kind is Initial);
    crate::conn::lemma_spun_push(o.v_out_log(), o.paths.spin, sat_ping());
    lemma_sat_ping_told(o, n);
    lemma_sat_send_ids(o, n);
    lemma_sat_send_polled(o, n);
    super::unfold::lemma_unfold_v_half_opened(n, o);
    super::unfold::lemma_unfold_v_flight_sent(o);
    lemma_sat_send_ping(o, n);
    lemma_sat_ping_log(o.out_log, o.tls_out);
    super::unfold::lemma_unfold_v_out_log(o);
    super::unfold::lemma_unfold_v_out_log(n);
}

/// What the send does to path 0: the datagram's bytes counted, and no PATH frame out.
proof fn lemma_sat_open_sent(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_paths_sent(w.zd, w.zy, Some(sat_ping())),
        crate::api_spec::echoes::echoes_out(w.zd, w.zy, Some(sat_ping())),
        conn_paths_kept(w.zd, w.zy),
{
    lemma_sat_ping();
    let (a, b) = (w.zd.paths.paths, w.zy.paths.paths);
    reveal(crate::api_spec::path_heard::paths_sent);
    assert(a.ids()[0] == 0u64);
    assert(a.amp_trace(0).push(AmpEv::Sent(1200)) =~= b.amp_trace(0));
    assert forall|q: PathId| #[trigger] a.has(q) == b.has(q) && (b.has(q) ==> q == 0) by {
        if a.ids().contains(q) {}
    }
    assert(!crate::api_spec::path_heard::path_frame(sat_ping().packets[0].frames[0]));
    crate::api_spec::path_heard::lemma_asked_plain(a, b, sat_ping(), w.zy.now, crate::api_spec::conn_paths::conn_chal_pto(w.zd, sat_ping().path));
    crate::api_spec::echoes::lemma_echoes_still(w.zd, w.zy, Some(sat_ping()));
}

/// `lemma_sat_open_first`'s logs and judges (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_first_logs(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::gate_reads(w.zq, w.zd, 0),
        crate::conn::conn_frames_judged(w.zq, w.zd, 0, 400, Seq::empty(), None),
        crate::rfc_conn::conn_frames_lawful(w.zq, w.zd, None),
        crate::rfc_conn::conn_closed_why(w.zq, w.zd, 0, 400, 0, Seq::empty(), None),
        crate::api_spec::path_by::paths_by(w.zq.paths.paths, w.zd.paths.paths, 0, ISet::empty()),
        crate::rfc_conn::conn_rx_logged(w.zq, w.zd, 0, 400, 0, Seq::empty(), None),
        crate::rfc_conn::conn_took_logged(w.zq, w.zd, 0, 400, 0, Seq::empty(), None, Seq::new(0, |i: int| false)),
        crate::rfc_conn::conn_ends_last(w.zq, w.zd),
{
    let (o, n) = (w.zq, w.zd);
    assert(o.paths.paths.ids()[0] == 0u64);
    reveal(recv_counted);
    crate::conn::lemma_gate_kept(o, n, 0, 400);
    crate::conn::lemma_judged_empty(o, n, 0, 400, None);
    crate::rfc_conn::lemma_lawful_none(o, n);
    crate::api_spec::path_by::lemma_by_one(o.paths.paths, n.paths.paths, 0, AmpEv::Recv(400), 0, ISet::empty());
    crate::rfc_conn::lemma_logged_none(o, n, 0, 400, 0, Seq::empty(), None);
    crate::rfc_conn::lemma_ends_last(o, n, 0, 400, 0, Seq::empty(), None);
}

/// The 400-byte datagram: its bytes counted on path 0 and nothing else.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_first(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_on_datagram(w.zq, w.zd, 0, 400, Seq::empty(), None, 0, sat_rand()),
{
    let (o, n) = (w.zq, w.zd);
    crate::conn::lemma_cids_inv_polled(o);
    crate::conn::lemma_rec_kept_same(o, n);
    lemma_sat_crypto(o);
    lemma_sat_crypto(n);
    lemma_sat_refl(o, p.s0);
    lemma_sat_refl(n, p.s0);
    super::unfold::lemma_unfold_v_done_state(o);
    super::unfold::lemma_unfold_v_done_state(n);
    assert(o.paths.paths.ids()[0] == 0u64);
    super::unfold::lemma_unfold_v_has_path(o, 0);
    super::unfold::lemma_unfold_v_has_path(n, 0);
    assert forall|q: u64| #[trigger] o.v_has_path(q) && q != o.hs.hs_path implies n.paths.paths.state_spec(q) == o.paths.paths.state_spec(q) by {
        super::unfold::lemma_unfold_v_has_path(o, q);
        assert(o.paths.paths.ids().contains(q));
    }
    let cx = crate::conn::RxCx { path: 0, packets: Seq::empty(), now: n.v_now_spec(), tp: o.v_peer_ack_tp_spec(), at: o.paths.paths.active_spec(), len: 400, rand: sat_rand() };
    assert(o.v_amp_trace(0).push(AmpEv::Recv(400)) =~= n.v_amp_trace(0));
    crate::api_spec::path_heard::lemma_heard_one(o.paths.paths, n.paths.paths, 0, AmpEv::Recv(400), Seq::empty(), o.hs.hs_path, cx, true);
    assert forall|q: u64| #[trigger] n.paths.paths.chals(q) == o.paths.paths.chals(q) by {
        assert(n.paths.paths.ever(q) == o.paths.paths.ever(q));
    }
    crate::conn::lemma_chals_kept(o.paths.paths, n.paths.paths, sat_rand(), 0);
    lemma_sat_rx_quiet(o, n, 0, Seq::empty(), n.v_now_spec(), o.v_peer_ack_tp_spec(), 400, sat_rand(), true);
    assert(n.v_amp_trace(0).take(1) =~= n.v_amp_trace(0));
    reveal(recv_counted);
    lemma_sat_first_logs(w, p);
    let e = o.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
}

/// `sat_ping` has no CRYPTO or NEW_CONNECTION_ID frame, so a log keeps what it says of them.
proof fn lemma_sat_ping_log(log: Seq<SpecOutDatagram>, w: crate::api_spec::crypto_log::SpecTlsOut)
    ensures
        crate::api_spec::crypto_log::log_crypto(log, w) ==> crate::api_spec::crypto_log::log_crypto(log.push(sat_ping()), w),
{
    if crate::api_spec::crypto_log::log_crypto(log, w) {
        crate::api_spec::crypto_log::lemma_log_push(log, w, sat_ping());
    }
}

/// What the send does to loss recovery: `sat_ping` is what its history sent.
proof fn lemma_sat_open_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_ld_sent(w.zd, w.zy, false),
        ld_sent::conn_sent_counted(w.zd, w.zy, Some(sat_ping())),
        w.zy.v_poll_left() < w.zd.v_poll_left(),
        w.zy.v_burst_live(),
{
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::api::recovery::burst_ok);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_ping();
    reveal(crate::conn::rec_left);
    let (a, b) = (rec_init(0), sat_v1());
    assert(a.burst_sent == 0 && b.burst_sent == 1200);
    assert(b.probes_owed == a.probes_owed);
    assert(a.probes_owed[0] == 0 && a.probes_owed[1] == 0 && a.probes_owed[2] == 0);
    assert(crate::api::recovery::sub0(crate::api::recovery::BURST, 0) == 12000 && crate::api::recovery::sub0(crate::api::recovery::BURST, 1200) == 10800);
    assert(ld_sent::flying(sat_ping().packets).len() > 0) by {
        assert(ld_sent::elic(sat_ping().packets[0])) by { assert(sat_ping().packets[0].frames[0] is Ping); }
        reveal_with_fuel(ld_sent::flying, 2);
    }
    assert(crate::conn::MIN_PACKET == 18);
    assert(crate::conn::rec_left(a) == 666 && crate::conn::rec_left(b) == 600);
}

/// What the send leaves: the CRYPTO state, the streams and the paths.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_rest(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zy.v_crypto_kept(w.zd),
        v_drained_kept(w.zy, w.zd),
        conn_peer_step(w.zd, w.zy),
        conn_hist_step(w.zd, w.zy, ISet::empty(), None),
        conn_turn(w.zd, w.zy),
        frame_poll_transmit(w.zd, w.zy),
{
    lemma_sat_crypto(w.zd);
    lemma_sat_crypto(w.zy);
    lemma_sat_unheard(w.zy);
    lemma_sat_refl(w.zd, p.s0);
}

/// `sat_ping` acknowledges and retires nothing.
proof fn lemma_sat_ping_told(o: SpecConn, n: SpecConn)
    ensures
        crate::api_spec::acks::conn_acks_told(o, n, Some(sat_ping())),
{
    reveal(crate::api_spec::acks::conn_acks_told);
    lemma_sat_ping();
}

/// `sat_ping` leaves `n` as `v_transmit_ok` has it.
proof fn lemma_sat_ping_ok(o: SpecConn, n: SpecConn)
    requires
        o.cids.issued_g[0] == sat_ping().packets[0].scid,
        o.live.live_i,
        o.spaces.sent_i == (SpecPns { next_pn: 0, largest_acked: None }),
        n.spaces.sent_i == (SpecPns { next_pn: 1, largest_acked: None }),
        n.spaces.sent_h == o.spaces.sent_h,
        n.spaces.sent_1 == o.spaces.sent_1,
        n.spaces.recv_i == o.spaces.recv_i && n.spaces.recv_h == o.spaces.recv_h && n.spaces.recv_1 == o.spaces.recv_1,
    ensures
        v_transmit_ok(o, n, sat_ping()),
{
    let s = sat_ping().packets;
    lemma_sat_ping();
    super::unfold::lemma_unfold_v_tx_keyed(o, s[0].kind);
    assert(crate::conn::one_a_level(s)) by {
        reveal(crate::conn::one_a_level);
    }
    assert(s.drop_last() =~= Seq::<crate::datagram::SpecOutPacket>::empty());
    assert(n.v_packet_said(o, s[0])) by {
        super::unfold::lemma_unfold_v_packet_said(n, o, s[0]);
        reveal(crate::api_spec::acks::frames_timed);
        reveal(crate::api_spec::acks::frames_retire);
        reveal(crate::api_spec::acks::retires_other);
    }
    assert forall|k: PacketKind| crate::conn::pns_built(#[trigger] crate::conn::packets_pns(s, k), o.v_sent(k).next_pn_spec(), n.v_sent(k).next_pn_spec()) by {
        super::unfold::lemma_unfold_v_sent(o, k);
        super::unfold::lemma_unfold_v_sent(n, k);
        reveal_with_fuel(crate::conn::packets_pns, 2);
    }
    assert forall|k: PacketKind| #[trigger] crate::conn::acks_told(o.v_recv(k), n.v_recv(k), k, s) by {
        super::unfold::lemma_unfold_v_recv(o, k);
        super::unfold::lemma_unfold_v_recv(n, k);
        assert(s[0].frames[0] is Ping);
        crate::conn::lemma_told_same(o.v_recv(k), k, s);
    }
    reveal_with_fuel(crate::conn::packets_pns, 2);
}

/// Path 0 has nothing left to send, so §8.1 lets no probe out and loss recovery has no timer; none other runs either.
proof fn lemma_sat_blocked(z: SpecConn)
    requires
        z.paths.paths.ids() == seq![0u64],
        z.paths.paths.active_spec() == 0,
        z.paths.paths.path(0) == (SpecPath { amp_trace: z.paths.paths.path(0).amp_trace, ..fresh_path(0) }),
        z.rs matches Some(v) && v.loss_time == rec_init(0).loss_time,
        z.hs.local_tp.max_idle_timeout == 0,
        z.hs.peer_tp matches Some(t) && t.max_idle_timeout == 0,
        z.spaces.recv_i.eliciting_since_ack() == 0,
        z.spaces.recv_h.eliciting_since_ack() == 0,
        z.spaces.recv_1.eliciting_since_ack() == 0,
        z.hs.hs_dl > 0,
        z.lc.lc.phase_spec() is Open,
        z.redraw_at == u64::MAX,
    ensures
        z.v_timers_later(0),
{
    assert forall|q: PathId| #[trigger] z.paths.paths.has(q) implies q == 0 by {
        assert(z.paths.paths.ids().contains(q));
    }
    assert forall|k: PacketKind| #[trigger] z.v_ack_term(k) is None by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    super::unfold::lemma_unfold_v_ld_env(z);
    super::unfold::lemma_unfold_v_left_for_ack(z);
    assert forall|k: PacketKind| #[trigger] z.v_rs_term(k) is None by {
        super::unfold::lemma_unfold_v_rs_term(z, k);
        super::unfold::lemma_unfold_v_room_spec(z, k, z.v_left_for_ack() as nat);
        super::unfold::lemma_unfold_v_pto_blocked_spec(z, k);
        assert(z.v_pto_blocked_spec(k));
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    assert(z.v_idle_term() is None);
    assert(z.v_hs_term() is None || z.v_hs_term()->0 > 0);
    assert(!timed(z.paths.paths.path(0)));
}

/// H34F-R14: the event of the datagram's one frame, within the packet's load.
proof fn lemma_sat_open_load(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        h3s_events_load(ev_pushed(w.zo.streams.events, w.zs.streams.events)) <= crate::crypto_count::plains_load(seq![w.pkt]),
{
    let (zo, zs) = (w.zo, w.zs);
    assert(zo.streams.events =~= Seq::<StreamEvent>::empty());
    assert(spec_frame_type(sat_frame()) == 0x0a) by {
        assert(0x08u64 | 0u64 | 0x02u64 | 0u64 == 0x0au64) by (bit_vector);
    }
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
}

/// What `lemma_sat_open_dgram` says of the paths: none but path 0, its challenges and state kept.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_paths(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::chals_from(w.zo.paths.paths, w.zs.paths.paths, sat_rand(), 0, 0),
        forall|q: u64| #[trigger] w.zo.v_has_path(q) && q != w.zo.hs.hs_path ==> w.zs.paths.paths.state_spec(q) == w.zo.paths.paths.state_spec(q),
{
    let (zo, zs) = (w.zo, w.zs);
    assert(zo.paths.paths.ids()[0] == 0u64 && zs.paths.paths.ids()[0] == 0u64);
    assert forall|q: u64| #[trigger] zs.paths.paths.chals(q) == zo.paths.paths.chals(q) by {
        lemma_sat_only_path0(zo);
        lemma_sat_only_path0(zs);
    }
    crate::conn::lemma_chals_kept(zo.paths.paths, zs.paths.paths, sat_rand(), 0);
    assert forall|q: u64| #[trigger] w.zo.v_has_path(q) && q != w.zo.hs.hs_path implies w.zs.paths.paths.state_spec(q)
        == w.zo.paths.paths.state_spec(q) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(w.zo, q);
        assert(w.zo.paths.paths.ids().contains(q));
    }
}

/// The one packet of `lemma_sat_open_dgram` taken.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_took(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zs.v_crypto_came(w.zo, seq![w.pkt]),
        exists|took: Seq<bool>| took.len() == 1 && #[trigger] w.zs.v_dgram_in(w.zo, seq![w.pkt], took, None) && (w.zs.v_phase_spec() is Open
            ==> w.zs.v_dgram_took(w.zo, 0, seq![w.pkt], took)) && crate::rfc_conn::conn_took_logged(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None, took),
        crate::conn::rx_rec_steps(w.zo.rs, w.zs.rs, w.zo.ld, w.zs.ld, 0, seq![w.pkt], w.zs.v_now_spec(), w.zo.v_peer_ack_tp_spec(),
            w.zs.v_rx_rec_req(w.zo, 0), w.zs.v_rx_paths(w.zo, 1200, sat_rand())),
        crate::conn::rx_burst_step(w.zo.rs, w.zs.rs, w.zs.v_rx_rec_req(w.zo, 0)),
{
    assert(w.zo.paths.paths.ids()[0] == 0u64 && w.zs.paths.paths.ids()[0] == 0u64);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(w.zo, 0);
    // The datagram's bytes counted on path 0.
    assert(w.zo.paths.paths.amp_trace(0).push(AmpEv::Recv(1200)) =~= w.zs.paths.paths.amp_trace(0));
    lemma_sat_open_judged(w, p);
    lemma_sat_pkt_wf(w, p);
    lemma_sat_took_one(w.zo, w.zs, w.pkt, w.zs.v_now_spec(), w.zo.v_peer_ack_tp_spec());
}

/// The recovery's side of `lemma_sat_open_dgram`.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_rec_kept(w.zo, w.zs),
{
    reveal(crate::api::recovery::burst_ok);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    crate::api_spec::ld_run::lemma_sat_ld();
    assert(crate::conn::conn_rec_kept(w.zo, w.zs));
}

/// The datagram that opened stream 0: counted on path 0 (RFC 9000 §8.1), the connection still open.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_dgram(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(w.pkt),
        conn_step_on_datagram(w.zo, w.zs, 0, 1200, seq![w.pkt], None, 0, sat_rand()),
{
    crate::conn::lemma_cids_inv_polled(w.zo);
    let (zo, zs) = (w.zo, w.zs);
    lemma_sat_dgram_rec(w, p);
    lemma_sat_open_judged(w, p);
    lemma_sat_dgram_took(w, p);
    lemma_sat_dgram_counted(w, p);
    lemma_sat_dgram_shut(w, p);
    lemma_sat_dgram_same(w, p);
    lemma_sat_dgram_streams(w, p);
    lemma_sat_open_load(w, p);
    lemma_sat_open_tied(w, p);
}

/// Its packet is well-formed.
#[verifier::spinoff_prover]
proof fn lemma_sat_pkt_wf(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(w.pkt),
{
    assert(spec_frame_type(sat_frame()) == 0x0a) by {
        assert(0x08u64 | 0u64 | 0x02u64 | 0u64 == 0x0au64) by (bit_vector);
    }
    assert(frames_received(w.pkt.frames, PacketKind::OneRtt)) by {
        assert forall|i: int| 0 <= i < w.pkt.frames.len() implies #[trigger] w.pkt.frames[i] == sat_frame() by {}
    }
}

/// What it leaves as it was: the CRYPTO bytes held, the fields it never writes, the paths and the connection IDs.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_same(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        plain_wf(w.pkt),
        w.zs.v_crypto_kept_g(w.zo, plains_crypto(seq![w.pkt])),
        frame_on_datagram(w.zo, w.zs),
        conn_paths_within(w.zo, w.zs, 0),
        conn_chals_drawn(w.zo, w.zs, sat_rand()),
        conn_spin_kept(w.zo, w.zs),
        conn_issued_by(w.zo, w.zs, rand_cids(sat_rand())),
{
    let (zo, zs) = (w.zo, w.zs);
    crate::conn::lemma_cids_inv_polled(zo);
    lemma_sat_unheard(w.zs);
    lemma_sat_dgram_paths(w, p);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(zo, 0);
    assert(zo.paths.paths.ids()[0] == 0u64);
    assert(zo.paths.paths.has(0));
    lemma_sat_pkt_wf(w, p);
}

/// It ends nothing: no close to refuse, no error, the handshake's spaces as they were.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_shut(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_close_refused(w.zo, w.zs, seq![w.pkt], crate::conn::error_code_v(None)),
        crate::conn::conn_error_ends(w.zs, 0, 1200, seq![w.pkt], None),
        crate::api_spec::crypto_log::hs_moved_by(w.zo, w.zs, seq![w.pkt]),
        conn_rx_ended(w.zo, w.zs),
        conn_moved_asked(w.zo, w.zs),
{
}

/// Its bytes are counted on path 0.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_counted(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        recv_counted(w.zo.v_amp_trace(0), w.zs.v_amp_trace(0), 1200),
{
    let (zo, zs) = (w.zo, w.zs);
    assert(w.zo.paths.paths.amp_trace(0).push(AmpEv::Recv(1200)) =~= w.zs.paths.paths.amp_trace(0));
    assert(zs.v_amp_trace(0) =~= zo.v_amp_trace(0).push(AmpEv::Recv(1200)));
    assert(zs.v_amp_trace(0).take(3) =~= zs.v_amp_trace(0));
    assert(zs.v_amp_trace(0).len() > zo.v_amp_trace(0).len());
    assert(zs.v_amp_trace(0).take(zo.v_amp_trace(0).len() + 1 as int) == zo.v_amp_trace(0).push(AmpEv::Recv(1200)));
    reveal(recv_counted);
    assert(recv_counted(zo.v_amp_trace(0), zs.v_amp_trace(0), 1200));
}

/// Its frame's step on stream 0, the peer limits kept.
#[verifier::spinoff_prover]
proof fn lemma_sat_dgram_streams(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zo.streams.events == Seq::<StreamEvent>::empty(),
        conn_peer_step(w.zo, w.zs),
        conn_hist_step(w.zo, w.zs, packets_frames(seq![w.pkt]), None),
        conn_turn(w.zo, w.zs),
        conn_limits_kept(w.zo, w.zs),
{
    let (zo, zs) = (w.zo, w.zs);
    // H34F-R3: the frame's step on stream 0, the peer limits kept.
    assert(zo.streams.events =~= Seq::<StreamEvent>::empty());
    assert(conn_peer_step(zo, zs));
    let src = packets_frames(seq![w.pkt]);
    assert(src.contains(sat_frame())) by {
        assert(seq![w.pkt][0].frames[0] == sat_frame());
    }
    lemma_hist_more(p.s0, p.s1, iset![sat_frame()], src, None);
    assert(conn_limits_kept(zo, zs));
}

/// The datagram's packet passes the gate and its frame runs, one that elicits an ACK.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_gated(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::rfc_conn::conn_closed_why(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None),
        w.zo.v_gate_spec(0, 1200, w.pkt),
        crate::conn::frame_runs(crate::conn::rxq_of(w.zo), w.pkt.kind, w.pkt.dcid, w.pkt.frames[0], crate::conn::rxq_of(w.zs)),
        crate::payload::frames_elicit(w.pkt.frames),
        crate::conn::gate_moves(w.zo, 0, w.pkt, w.zs),
        crate::conn::gate_follows(w.zo, 0, w.pkt, w.zs),
{
    let (z, zs, k) = (w.zo, w.zs, w.pkt);
    super::unfold::lemma_unfold_v_gate_spec(z, 0, 1200, k);
    assert(crate::rfc_conn::conn_closed_why(z, zs, 0, 1200, 0, seq![k], None)) by {
        reveal(crate::rfc_conn::conn_closed_why);
        super::unfold::lemma_unfold_v_phase_spec(zs);
    }
    super::unfold::lemma_unfold_v_recv(z, k.kind);
    super::unfold::lemma_unfold_v_count_ch(k.frames);
    super::unfold::lemma_unfold_v_count_ch(k.frames.drop_last());
    assert(k.frames.last() == sat_frame());
    assert(z.v_gate_spec(0, 1200, k));
    assert(crate::conn::frame_runs(crate::conn::rxq_of(z), k.kind, k.dcid, k.frames[0], crate::conn::rxq_of(zs))) by {
        reveal(crate::conn::frame_stop);
        reveal(crate::conn::frame_moves);
    }
    // A STREAM frame elicits an ACK.
    assert(crate::payload::frames_elicit(k.frames)) by {
        assert(0x08u64 | 0u64 | 0x02u64 | 0u64 == 0x0au64) by (bit_vector);
        assert(crate::payload::ack_eliciting(spec_frame_type(k.frames[0])));
    }
    assert(crate::conn::gate_moves(z, 0, k, zs)) by {
        reveal(crate::conn::gate_moves);
        assert forall|j: PacketKind| #[trigger] zs.v_recv(j) == if j is OneRtt { zs.spaces.recv_1 } else { z.v_recv(j) } by {
            super::unfold::lemma_unfold_v_recv(z, j);
            super::unfold::lemma_unfold_v_recv(zs, j);
        }
        super::unfold::lemma_unfold_v_has_path(z, 0);
        super::unfold::lemma_unfold_v_has_path(zs, 0);
        assert(z.paths.paths.ids()[0] == 0u64 && zs.paths.paths.ids()[0] == 0u64);
    }
    assert(crate::conn::gate_follows(z, 0, k, zs)) by {
        reveal(crate::conn::gate_follows);
        super::unfold::lemma_unfold_v_recv(zs, k.kind);
    }
}

/// The datagram's packet passes the gate and its frame breaks no rule (conn/frame_stop.rs).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_judged(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_frames_judged(w.zo, w.zs, 0, 1200, seq![w.pkt], None),
        crate::rfc_conn::conn_rx_logged(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None),
        crate::rfc_conn::conn_ends_last(w.zo, w.zs),
        crate::rfc_conn::conn_closed_why(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None),
        crate::rfc_conn::conn_took_logged(w.zo, w.zs, 0, 1200, 0, seq![w.pkt], None, seq![true]),
{
    let (z, zs, k) = (w.zo, w.zs, w.pkt);
    lemma_sat_open_gated(w, p);
    assert(k.frames.last() == sat_frame());
    crate::api_spec::ld_run::lemma_sat_ld();
    assert(z.ld == sat_ld2());
    crate::api_spec::ld_from::lemma_from_one(z.ld, zs.ld, crate::api_spec::ld_run::LdAct::Burst, crate::api_spec::ld_from::took_set(seq![k], seq![true]));
    lemma_sat_recs(zs);
    lemma_sat_frames_one(k, zs.now, zs.v_peer_ack_tp_spec());
    crate::api_spec::ld_frames::lemma_kinds_all(z.ld, zs.ld, seq![k], seq![true], zs.now, zs.v_peer_ack_tp_spec());
    assert(z.paths.paths.ids()[0] == 0u64 && zs.paths.paths.ids()[0] == 0u64);
    assert(z.paths.paths.amp_trace(0).push(AmpEv::Recv(1200)) =~= zs.paths.paths.amp_trace(0));
    crate::api_spec::path_by::lemma_by_one(z.paths.paths, zs.paths.paths, 0, AmpEv::Recv(1200), 0, crate::api_spec::path_by::taken_set(seq![k], seq![true]));
    crate::api_spec::chals_by::lemma_chals_recv(z.paths.paths, zs.paths.paths, 0, 1200, seq![k], seq![true]);
    crate::rfc_conn::lemma_logged_one(z, zs, 0, 1200, 0, k);
    crate::rfc_conn::lemma_ends_last(z, zs, 0, 1200, 0, seq![k], None);
}

/// The pump in loss recovery's log.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pump_ld(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_ld_pumped(w.ze, w.zb),
{
    lemma_sat_open_limits(w, p);
    crate::api::recovery::lemma_sat_rec_chain();
    crate::api_spec::ld_run::lemma_sat_ld();
    reveal(conn_ld_pumped);
    super::unfold::lemma_unfold_v_peer_mad_spec(w.ze);
    assert(sat_ldb().now_state().clock == 0);
    assert(crate::api_spec::ld_heard::did_one(sat_ldb(), sat_ld3(), crate::api_spec::ld_run::LdAct::Pump { mad: 25_000, now: 0 }));
}

/// The record the pump reports carried no frame.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pump_told(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        done_kept(w.ze.v_done_state(), w.zb.v_done_state()),
        w.ze.rs matches Some(v) ==> w.zb.v_done_state() == done_report(w.ze.v_done_state(), crate::api::recovery::pump_report(v)),
        w.ze.rs matches Some(v) ==> ids_report(w.ze.v_peer_ids(), w.ze.v_local_ids(), crate::api::recovery::pump_report(v), w.zb.v_peer_ids(), w.zb.v_local_ids()),
{
    lemma_sat_open_limits(w, p);
    crate::api::recovery::lemma_sat_rec_chain();
    crate::api_spec::ld_run::lemma_sat_ld();
    super::unfold::lemma_unfold_v_peer_ids(w.ze);
    super::unfold::lemma_unfold_v_peer_ids(w.zb);
    crate::conn::lemma_ids_idle(w.ze.rs, w.ze.cids.peer_cids, w.ze.cids.local_cids, None);
    super::unfold::lemma_unfold_v_local_ids(w.ze);
    super::unfold::lemma_unfold_v_local_ids(w.zb);
    super::unfold::lemma_unfold_v_done_state(w.ze);
    super::unfold::lemma_unfold_v_done_state(w.zb);
    reveal(done_rec_to);
}

/// The pump leaves the streams alone.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pump_streams(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_peer_step(w.ze, w.zb),
        conn_hist_step(w.ze, w.zb, ISet::empty(), None),
        conn_turn_served(w.ze, w.zb),
        conn_judges_kept(w.ze, w.zb),
        h3s_events_load(ev_pushed(w.ze.streams.events, w.zb.streams.events)) <= crate::conn::B_PUMP as nat + 1,
{
    lemma_sat_open_limits(w, p);
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
}

/// The pump's progress in loss recovery.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pump_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_rec_step(w.ze, w.zb),
{
    reveal(crate::api::recovery::burst_ok);
    lemma_sat_open_limits(w, p);
    crate::api::recovery::lemma_sat_rec_chain();
    reveal(crate::conn::conn_rec_kept);
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// What `lemma_sat_open_counted` reads of `zu` (split from it for the rlimit).
proof fn lemma_sat_open_zu_parts(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        sat_ctx(w.zu.crypto.ctx_i),
        sat_ctx(w.zu.crypto.ctx_h),
        w.zu.streams.streams == Some(p.s6),
        p.s6.wf(),
{
}

/// `count_record` with no record left.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_counted(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_counted(SpecConn { rs: None, ..w.zu }, SpecConn { rs: None, ..w.zu }),
{
    lemma_sat_open_zu_parts(w, p);
    lemma_sat_open_limits(w, p);
    lemma_sat_counted_of(SpecConn { rs: None, ..w.zu }, p.s6);
}

/// Of any such connection with no recovery state: of the witness only its streams and Initial and Handshake keys count
/// (split from `lemma_sat_open_counted` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_counted_of(z: SpecConn, s: Streams)
    requires
        sat_ctx(z.crypto.ctx_i),
        sat_ctx(z.crypto.ctx_h),
        z.streams.streams == Some(s),
        s.wf(),
        z.rs is None,
    ensures
        conn_step_counted(z, z),
{
    lemma_sat_unheard(z);
    lemma_sat_refl(z, s);
    reveal(crate::conn::conn_ld_pumped);
    reveal(crate::api::recovery::burst_ok);
    reveal(crate::conn::conn_rec_kept);
    crate::api::recovery::lemma_sat_rec_chain();
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// `lemma_sat_open_app_a`'s last step.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_pumped(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_backlog_step(w.ze, w.zb),
{
    hide(conn_rec_step);
    reveal(crate::conn::conn_rec_kept);
    lemma_sat_open_limits(w, p);
    crate::api::recovery::lemma_sat_rec_chain();
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_pump_rec(w, p);
    lemma_sat_open_pump_ld(w, p);
    lemma_sat_open_pump_told(w, p);
    lemma_sat_open_pump_streams(w, p);
    lemma_sat_unheard(w.zb);
    crate::conn::lemma_told_idle(w.ze.streams.streams, w.zb.streams.streams);
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
}

/// What the release did to the streams and to loss recovery.
#[verifier::spinoff_prover]
proof fn lemma_sat_released_parts(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_release_step(w.zs, w.zr, 0),
        crate::conn::conn_rec_kept(w.zs, w.zr),
{
    lemma_sat_open_limits(w, p);
    crate::conn::lemma_rec_kept_same(w.zs, w.zr);
}

/// Two connections with the same deadlines are as late.
proof fn lemma_timers_same(a: SpecConn, b: SpecConn, t: u64)
    requires
        a.lc == b.lc,
        a.paths == b.paths,
        a.v_idle_term() == b.v_idle_term(),
        a.v_hs_term() == b.v_hs_term(),
        a.v_pto_spec() == b.v_pto_spec(),
        a.redraw_at == b.redraw_at,
        forall|k: PacketKind| #[trigger] a.v_rs_term(k) == b.v_rs_term(k),
        a.v_timers_later(t),
    ensures
        b.v_timers_later(t),
{
    assert forall|k: PacketKind| a.lc.lc.phase_spec() is Open implies later(#[trigger] b.v_rs_term(k), t) by {
        assert(a.v_rs_term(k) == b.v_rs_term(k));
    }
}

/// The release moves no deadline.
#[verifier::spinoff_prover]
proof fn lemma_sat_released_terms(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zs.lc == w.zr.lc,
        w.zs.redraw_at == w.zr.redraw_at,
        w.zs.paths == w.zr.paths,
        w.zs.v_idle_term() == w.zr.v_idle_term(),
        w.zs.v_hs_term() == w.zr.v_hs_term(),
        w.zs.v_pto_spec() == w.zr.v_pto_spec(),
        forall|k: PacketKind| #[trigger] w.zs.v_rs_term(k) == w.zr.v_rs_term(k),
{
    lemma_sat_open_limits(w, p);
}

/// The release leaves the timers as late as they were.
proof fn lemma_sat_released_timers(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        forall|t: u64| #[trigger] w.zs.v_timers_later(t) ==> w.zr.v_timers_later(t),
{
    lemma_sat_released_terms(w, p);
    assert forall|t: u64| #[trigger] w.zs.v_timers_later(t) implies w.zr.v_timers_later(t) by {
        lemma_timers_same(w.zs, w.zr, t);
    }
}

/// So nothing it had is lost.
#[verifier::spinoff_prover]
proof fn lemma_sat_released_later(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zr.v_keeps_later(w.zs),
{
    hide(SpecConn::v_timers_later);
    lemma_sat_released_timers(w, p);
}

/// Nor is anything else of the connection touched.
#[verifier::spinoff_prover]
proof fn lemma_sat_released_rest(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zr.v_out_log() == w.zs.v_out_log(),
        w.zr.v_events_spec() == w.zs.v_events_spec(),
        crate::api_spec::conn_step::frame_stream_release(w.zs, w.zr),
        crate::conn::conn_judges_kept(w.zs, w.zr),
        crate::conn::conn_rec_same(w.zs, w.zr),
        crate::conn::conn_rx_ended(w.zs, w.zr),
{
    lemma_sat_open_limits(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// `conn_step_stream_release` from its parts.
proof fn lemma_release_is(a: SpecConn, b: SpecConn)
    requires
        b.v_out_log() == a.v_out_log(),
        b.v_events_spec() == a.v_events_spec(),
        b.v_keeps_later(a),
        crate::api_spec::conn_step::frame_stream_release(a, b),
        crate::conn::conn_release_step(a, b, 0),
        crate::conn::conn_judges_kept(a, b),
        crate::conn::conn_rec_kept(a, b),
        crate::conn::conn_rec_same(a, b),
        crate::conn::conn_rx_ended(a, b),
    ensures
        conn_step_stream_release(a, b, 0),
{
}

/// `lemma_sat_open_app_a`'s first step.
proof fn lemma_sat_open_released(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_release(w.zs, w.zr, 0),
{
    lemma_sat_released_later(w, p);
    lemma_sat_released_parts(w, p);
    lemma_sat_released_rest(w, p);
    lemma_release_is(w.zs, w.zr);
    lemma_sat_crypto(w.zs);
}

/// And its second.
#[verifier::spinoff_prover]
proof fn lemma_sat_open_events(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_poll_stream_events(w.zr, w.ze, Seq::empty(), w.zr.v_events_spec()),
{
    lemma_sat_events_streams(w, p);
    crate::conn::lemma_rec_kept_same(w.zr, w.ze);
    assert(Seq::<StreamEvent>::empty() + w.zr.v_events_spec() =~= w.zr.v_events_spec());
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// What the streams did in it.
#[verifier::spinoff_prover]
proof fn lemma_sat_events_streams(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_poll_step(w.zr, w.ze),
{
    lemma_sat_open_limits(w, p);
}

/// The stream ops after the datagram: the release, the events polled, one backlog step (each its own lemma, for the rlimit).
proof fn lemma_sat_open_app_a(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_release(w.zs, w.zr, 0),
        conn_step_poll_stream_events(w.zr, w.ze, Seq::empty(), w.zr.v_events_spec()),
        conn_step_backlog_step(w.ze, w.zb),
        conn_step_counted(SpecConn { rs: None, ..w.zu }, SpecConn { rs: None, ..w.zu }),
{
    lemma_sat_open_released(w, p);
    lemma_sat_open_events(w, p);
    lemma_sat_open_pumped(w, p);
    lemma_sat_open_counted(w, p);
}

/// The stream ops after those: an empty write, a reset and a STOP_SENDING.
proof fn lemma_sat_open_app_b(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_write(w.zb, w.zw, 0, Seq::empty(), false, Ok(0)),
        conn_step_stream_reset(w.zw, w.zt, 0, 0),
        conn_step_stream_stop_sending(w.zt, w.zu, 0, 0),
{
    hide(sat_open_base);
    hide(conn_step_stream_write);
    hide(conn_step_stream_reset);
    hide(conn_step_stream_stop_sending);
    lemma_sat_open_write0(w, p);
    lemma_sat_open_reset(w, p);
    lemma_sat_open_stop(w, p);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_write0(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_write(w.zb, w.zw, 0, Seq::empty(), false, Ok(0)),
{
    lemma_sat_crypto(w.zs);
    lemma_sat_write_rec(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_write_streams(w, p);
}

proof fn lemma_sat_write_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_rec_kept(w.zb, w.zw),
{
    reveal(crate::api::recovery::burst_ok);
    crate::conn::lemma_rec_kept_same(w.zb, w.zw);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_write_streams(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_peer_step_by(w.zb, w.zw, write_fin(0, 0, false, Ok(0)), None),
        conn_hist_step(w.zb, w.zw, ISet::empty(), write_of(0, Seq::empty(), Ok(0))),
        conn_turn(w.zb, w.zw),
        conn_judges_kept(w.zb, w.zw),
{
    lemma_sat_open_limits(w, p);
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
    assert(write_fin(0, 0, false, Ok(0)) is None);
    lemma_peer_step_by(p.s3, p.s4, Seq::<SpecStreamEvent>::empty(), None, None);
    lemma_peer_quiet(p.s3, p.s4);
    lemma_hist_empty_write(p.s3, p.s4, write_of(0, Seq::empty(), Ok(0)));
}

proof fn lemma_sat_reset_rec(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_rec_kept(w.zw, w.zt),
{
    crate::conn::lemma_rec_kept_same(w.zw, w.zt);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_reset_streams(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_peer_step_by(w.zw, w.zt, None, Some(0)),
        conn_hist_step(w.zw, w.zt, ISet::empty(), None),
        conn_turn(w.zw, w.zt),
        conn_judges_kept(w.zw, w.zt),
{
    lemma_sat_open_limits(w, p);
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
    lemma_peer_app(p.s4, p.s5, None, Some(0), None);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_reset(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_reset(w.zw, w.zt, 0, 0),
{
    lemma_sat_crypto(w.zs);
    lemma_sat_reset_rec(w, p);
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_reset_streams(w, p);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_open_stop(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_stream_stop_sending(w.zt, w.zu, 0, 0),
{
    lemma_sat_open_stop_r(w, p);
    lemma_sat_open_stop_s(w, p);
}

/// `lemma_sat_open_stop`'s recovery (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_stop_r(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        w.zu.v_keeps_later(w.zt),
        crate::conn::conn_rec_kept(w.zt, w.zu),
        crate::conn::conn_rec_same(w.zt, w.zu),
        crate::conn::conn_rx_ended(w.zt, w.zu),
{
    reveal(crate::api::recovery::burst_ok);
    lemma_sat_crypto(w.zs);
    crate::conn::lemma_rec_kept_same(w.zt, w.zu);
    crate::api_spec::ld_run::lemma_sat_ld();
}

/// `lemma_sat_open_stop`'s streams (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_stop_s(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        crate::conn::conn_peer_step(w.zt, w.zu),
        crate::conn::conn_hist_by(w.zt, w.zu, ISet::empty(), None, ISet::empty(), Some(0u64)),
        conn_turn(w.zt, w.zu),
        crate::conn::conn_judges_kept(w.zt, w.zu),
        crate::conn::conn_stop_recorded(w.zt, w.zu, 0, 0),
        crate::conn::conn_stop_queued(w.zt, w.zu, 0, 0),
        crate::conn::conn_stop_kept(w.zt, w.zu, 0),
{
    lemma_sat_open_limits(w, p);
    let eb = p.evb;
    assert(ev_pushed(eb, eb) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(eb) + ev_pushed(eb, eb) =~= event_views(eb));
    lemma_peer_stopped(p.s5, p.s6, 0);
    lemma_peer_step_by(p.s5, p.s6, Seq::<SpecStreamEvent>::empty(), None, None);
}

/// The application's close from `zu` (RFC 9000 §10.2).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_close(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_close(w.zu, w.zc, 0x100, true, Seq::empty(), 0),
{
    super::unfold::lemma_unfold_v_pto_spec(w.zc);
    reveal(crate::api_spec::ld_run::sat_d1);
    reveal(crate::api_spec::ld_run::sat_d2);
    reveal(crate::api_spec::ld_run::sat_d3);
    reveal_with_fuel(crate::conn::pto_max, 3);
    assert(crate::api_spec::evict::slots(w.zc.paths.paths.ids()) =~= seq![0u64]);
    assert(w.zc.rs->0.rtt[0] == crate::api::recovery::rtt_init());
    assert(w.zc.v_pto_spec() == 1_024_000);
    lemma_sat_open_limits(w, p);
    crate::conn::lemma_rec_kept_same(w.zu, w.zc);
    lemma_sat_refl(w.zu, p.s6);
    assert(crate::conn::reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    assert forall|q: PathId| #[trigger] w.zu.paths.paths.has(q) implies q == 0 by {
        assert(w.zu.paths.paths.ids().contains(q));
    }
}

/// A TLS alert's close from `zu` (RFC 9001 §4.8).
#[verifier::spinoff_prover]
proof fn lemma_sat_open_alert(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_step_on_tls_alert(w.zu, w.za, 0x28, 0),
{
    super::unfold::lemma_unfold_v_pto_spec(w.za);
    reveal(crate::api_spec::ld_run::sat_d1);
    reveal(crate::api_spec::ld_run::sat_d2);
    reveal(crate::api_spec::ld_run::sat_d3);
    reveal_with_fuel(crate::conn::pto_max, 3);
    assert(crate::api_spec::evict::slots(w.za.paths.paths.ids()) =~= seq![0u64]);
    assert(w.za.rs->0.rtt[0] == crate::api::recovery::rtt_init());
    assert(w.za.v_pto_spec() == 1_024_000);
    lemma_sat_open_limits(w, p);
    crate::conn::lemma_rec_kept_same(w.zu, w.za);
    lemma_sat_refl(w.zu, p.s6);
    assert(crate::conn::reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    assert forall|q: PathId| #[trigger] w.zu.paths.paths.has(q) implies q == 0 by {
        assert(w.zu.paths.paths.ids().contains(q));
    }
}

/// The trace's steps, each from its own lemma.
proof fn lemma_sat_open_trace(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open_trace(w),
{
    lemma_sat_open_hs(w, p);
    lemma_sat_open_done(w, p);
    lemma_sat_open_first(w, p);
    lemma_sat_open_dgram(w, p);
    lemma_sat_open_send(w, p);
    lemma_sat_open_quiet(w, p);
    lemma_sat_open_app_a(w, p);
    lemma_sat_open_app_b(w, p);
    lemma_sat_open_close(w, p);
    lemma_sat_open_alert(w, p);
    reveal(conn_sat_open_trace);
}

/// Every conjunct of `conn_sat_open`.
#[verifier::spinoff_prover]
pub proof fn lemma_sat_open(w: SatOpen, p: SatOpenParts)
    requires
        sat_open_base(w, p),
    ensures
        conn_sat_open(w),
{
    crate::api_spec::ld_run::lemma_sat_ld();
    lemma_sat_open_evidence(w, p);
    assert(conn_sat_open_inv(w)) by {
        lemma_sat_open_inv(w, p);
    }
    lemma_sat_open_trace(w, p);
    lemma_sat_open_limits(w, p);
    let zu = SpecConn { redraw_at: u64::MAX, ..w.zu };
    assert(conn_sat_open_at(zu, w.tp_peer)) by {
        lemma_sat_open_inv(w, p);
        assert(sat_open_ready(zu, w.tp_peer));
        lemma_sat_room(zu);
        lemma_sat_open_at(zu, w.tp_peer);
    }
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
