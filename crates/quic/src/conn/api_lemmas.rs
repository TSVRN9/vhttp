//! What `ConnApi`'s fill (QC-9) proves of a `Connection` over its view `view_spec`: `lemma_wf`'s `conn_inv` (G4).
//! A child of conn, so it sees the fields; the vocabulary is reached through the bridge (conn/bridge.rs).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::bridge::*;
use crate::api_spec::conn_view::*;
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::conn_inv;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// Level `k`'s CRYPTO receive facts (`crypto_end`'s ensures): read <= in order <= end, nothing received at or past the
/// end, the last byte before the end received.
proof fn lemma_crypto_facts(c: Connection, k: PacketKind)
    requires
        c.wf(),
    ensures
        c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k) <= c.crypto_end_spec(k),
        forall|p: nat| #[trigger] c.crypto_received(k, p) ==> p < c.crypto_end_spec(k),
        c.crypto_end_spec(k) > 0 ==> c.crypto_received(k, (c.crypto_end_spec(k) - 1) as nat),
        c.crx_spec(k).wf(),
{
    reveal(parts::wf_parts);
    reveal(crate::crx::crx_ok);
    match k {
        PacketKind::Initial => c.crx_i.lemma_wf(),
        PacketKind::Handshake => c.crx_h.lemma_wf(),
        PacketKind::OneRtt => c.crx_1.lemma_wf(),
    }
}

/// `held` after a call that neither reports nor sends.
pub(super) proof fn lemma_held_op(o: Connection, c: Connection)
    requires
        o.wf(),
        c.wf(),
        crate::api_spec::conn_held::held(o.view_spec()),
        c.view_spec().v_phase_spec() is Open ==> o.view_spec().v_phase_spec() is Open,
        c.view_spec().v_phase_spec() is Open ==> crate::conn::conn_ids_kept(o.view_spec(), c.view_spec()) || c.view_spec().cids == o.view_spec().cids,
        c.view_spec().v_phase_spec() is Open ==> c.streams == o.streams || super::streams_told(o.streams, c.streams),
        c.view_spec().v_phase_spec() is Open && o.streams is Some ==> c.streams is Some,
        c.hs_done is Sent ==> o.hs_done is Sent,
        c.hs_done is Acked ==> o.hs_done is Acked,
        c.hs_done == o.hs_done && c.complete == o.complete || c.hs_done is Pending && c.complete && !o.complete,
        ({
            let (a, b) = (o.view_spec(), c.view_spec());
            ||| b.ld == a.ld
            ||| conn_rec_same(a, b)
            ||| conn_ld_completed(a, b)
            ||| conn_ld_closed(a, b)
            ||| conn_ld_timed(a, b)
        }),
    ensures
        crate::api_spec::conn_held::held(c.view_spec()),
{
    if let Some(s) = o.streams {
        crate::streams::lemma_tidy_refl(s);
    }
    lemma_conn_ld_ok(o);
    lemma_conn_ld_ok(c);
    crate::api_spec::conn_held::lemma_held_kept(o.view_spec(), c.view_spec());
}

/// `ConnApi::lemma_wf`'s view invariant (§9.1): what `wf` gives callers of the view (G4).
/// `held::hs_logged`'s step of a poll: the closes it sends are the closing connection's (`p9c::close_carries`), with one in an Initial packet
/// while that space is in use and the handshake not complete.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_hs_polled(o: Connection, c: Connection, r: Option<crate::datagram::SpecOutDatagram>, now: u64)
    requires
        o.wf() && c.wf() && c.settled(),
        c.hs_path == o.hs_path,
        crate::api_spec::path_heard::paths_sent(o.view_spec().paths.paths, c.view_spec().paths.paths, r, c.view_spec().now),
        crate::api::conn::conn_inv(o.view_spec()),
        crate::api_spec::conn_step::conn_step_poll_transmit(o.view_spec(), c.view_spec(), now, r),
        crate::api_spec::p9c::close_tx_ok(o.view_spec(), r),
        o.view_spec().live.complete ==> c.view_spec().live.complete,
        o.view_spec().rx_log.is_prefix_of(c.view_spec().rx_log),
        !(o.view_spec().v_phase_spec() is Open) ==> !(c.view_spec().v_phase_spec() is Open) && (crate::conn::keys_shown(c.view_spec())
            ==> crate::conn::keys_shown(o.view_spec())),
        crate::conn::keys_shown(o.view_spec()) ==> crate::conn::keys_shown(c.view_spec()),
        c.view_spec().v_phase_spec() is Closing ==> {
            &&& o.view_spec().v_phase_spec() is Open || o.view_spec().v_phase_spec() is Closing
            &&& c.view_spec().rx_log == o.view_spec().rx_log
            &&& c.view_spec().spaces.recv_h.received_pns() == o.view_spec().spaces.recv_h.received_pns()
            &&& !c.view_spec().live.complete ==> (o.view_spec().live.live_i ==> c.view_spec().live.live_i)
        },
    ensures
        crate::api_spec::held::hs_logged(c.view_spec()),
{
    let (a, b) = (o.view_spec(), c.view_spec());
    Connection::lemma_hs_sent(o, c, r, c.view_spec().now);
    lemma_polled_closes(a, b, now, r);
    assert(crate::api_spec::crypto_log::spaces_kept(a) && crate::api_spec::held::hs_logged(a) && (a.v_phase_spec() is Open
        ==> crate::api_spec::refusals::rec_tied(a)));
    crate::api_spec::held::lemma_hs_kept(a, b);
}

/// The closes a poll sends.
#[verifier::spinoff_prover]
proof fn lemma_polled_closes(a: SpecConn, b: SpecConn, now: u64, r: Option<crate::datagram::SpecOutDatagram>)
    requires
        crate::api_spec::crypto_log::spaces_kept(a),
        crate::api_spec::held::hs_logged(a),
        crate::api_spec::conn_step::conn_step_poll_transmit(a, b, now, r),
        crate::api_spec::p9c::close_tx_ok(a, r),
    ensures
        crate::api_spec::held::initial_closed(a.out_log) ==> crate::api_spec::held::initial_closed(b.out_log),
        crate::api_spec::held::has_close(b.out_log) ==> crate::api_spec::held::has_close(a.out_log)
            || crate::api_spec::held::initial_closed(b.out_log) || a.live.complete || a.v_phase_spec() is Closing && !a.live.live_i,
        crate::api_spec::held::handshake_closed(a.out_log) ==> crate::api_spec::held::handshake_closed(b.out_log),
        crate::api_spec::held::onertt_closed(a.out_log) ==> crate::api_spec::held::onertt_closed(b.out_log),
        crate::api_spec::held::has_close(b.out_log) && !crate::api_spec::held::has_close(a.out_log) && b.live.complete
            ==> crate::api_spec::held::onertt_closed(b.out_log),
        crate::api_spec::held::has_close(b.out_log) ==> crate::api_spec::held::has_close(a.out_log) || a.v_phase_spec() is Closing && (
            crate::api_spec::held::handshake_closed(b.out_log) || a.live.complete || !crate::conn::keys_shown(a)
            && !crate::api_spec::held::handshake_sent(b.out_log)),
        crate::api_spec::held::handshake_sent(b.out_log) ==> crate::api_spec::held::handshake_sent(a.out_log)
            || crate::conn::keys_shown(a) || !a.live.live_i,
        !(a.v_phase_spec() is Open) && crate::api_spec::held::handshake_sent(b.out_log)
            ==> crate::api_spec::held::handshake_sent(a.out_log) || crate::api_spec::held::handshake_closed(b.out_log),
{
    use crate::api_spec::held::{handshake_closed, handshake_sent, has_close, initial_closed};
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(a);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(b);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a, PacketKind::Initial);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a, PacketKind::OneRtt);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a, PacketKind::Handshake);
    let (x, y) = (a.out_log, b.out_log);
    assert(x.is_prefix_of(y));
    if initial_closed(x) {
        let (n, j, m) = choose|n: int, j: int, m: int| #![trigger x[n].packets[j].frames[m]]
            0 <= n < x.len() && 0 <= j < x[n].packets.len() && x[n].packets[j].kind is Initial && 0 <= m < x[n].packets[j].frames.len()
                && x[n].packets[j].frames[m] is ConnectionClose;
        assert(y[n] == x[n]);
        assert(y[n].packets[j].frames[m] is ConnectionClose);
    }
    assert(crate::api_spec::held::hs_sent(a)) by {
        reveal(crate::api_spec::held::hs_logged);
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_keyed(a);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
    if handshake_sent(y) && !handshake_sent(x) {
        let (n, j) = choose|n: int, j: int| #![trigger y[n].packets[j]]
            0 <= n < y.len() && 0 <= j < y[n].packets.len() && y[n].packets[j].kind is Handshake;
        if n < x.len() {
            assert(y[n] == x[n]);
            assert(x[n].packets[j].kind is Handshake);
        }
        assert(r is Some && n == x.len() && y[n] == r->0);
        assert(a.v_tx_keyed(r->0.packets[j].kind) || (r->0.packets[j].kind is OneRtt && b.v_tx_open()));
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(a, PacketKind::Handshake);
        if !(a.v_phase_spec() is Open) {
            let d = r->0;
            assert(crate::api_spec::p9c::close_carries(a, d));
            let c = a.v_close_spec()->0;
            assert(d.packets[j].frames.len() > 0);
            assert(d.packets[j].frames[0] == crate::api_spec::p9c::close_frame_spec(c.0, c.1, c.2, d.packets[j].kind));
            assert(y[n].packets[j].frames[0] is ConnectionClose);
        }
    }
    if handshake_closed(x) {
        let (n, j, m) = choose|n: int, j: int, m: int| #![trigger x[n].packets[j].frames[m]]
            0 <= n < x.len() && 0 <= j < x[n].packets.len() && x[n].packets[j].kind is Handshake && 0 <= m < x[n].packets[j].frames.len()
                && x[n].packets[j].frames[m] is ConnectionClose;
        assert(y[n] == x[n]);
        assert(y[n].packets[j].frames[m] is ConnectionClose);
    }
    if crate::api_spec::held::onertt_closed(x) {
        let (n, j, m) = choose|n: int, j: int, m: int| #![trigger x[n].packets[j].frames[m]]
            0 <= n < x.len() && 0 <= j < x[n].packets.len() && x[n].packets[j].kind is OneRtt && 0 <= m < x[n].packets[j].frames.len()
                && x[n].packets[j].frames[m] is ConnectionClose;
        assert(y[n] == x[n]);
        assert(y[n].packets[j].frames[m] is ConnectionClose);
    }
    if has_close(y) && !has_close(x) {
        let (n, j, m) = choose|n: int, j: int, m: int| #![trigger y[n].packets[j].frames[m]]
            0 <= n < y.len() && 0 <= j < y[n].packets.len() && 0 <= m < y[n].packets[j].frames.len() && y[n].packets[j].frames[m] is ConnectionClose;
        if n < x.len() {
            assert(y[n] == x[n]);
            assert(x[n].packets[j].frames[m] is ConnectionClose);
        }
        let d = r->0;
        assert(r is Some && n == x.len() && y[n] == d);
        assert(!(a.v_phase_spec() is Open)) by {
            if a.v_phase_spec() is Open {
                assert(crate::conn::no_close(d));
            }
        }
        assert(a.v_phase_spec() is Closing);
        assert(crate::api_spec::held::hs_sent(a)) by {
            reveal(crate::api_spec::held::hs_logged);
        }
        // RFC 9000 §10.2.3: once complete, in a 1-RTT packet.
        if b.live.complete {
            assert(a.live.complete);
            assert(a.v_live(PacketKind::OneRtt));
            assert(crate::api_spec::p9c::close_carries(a, d));
            let c = a.v_close_spec()->0;
            let i = choose|i: int| 0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind == crate::api_spec::p9c::top_live(
                a.v_live(PacketKind::Initial), a.v_hs_keyed(), a.v_live(PacketKind::OneRtt));
            assert(d.packets[i].kind is OneRtt);
            assert(d.packets[i].frames.len() > 0);
            assert(d.packets[i].frames[0] == crate::api_spec::p9c::close_frame_spec(c.0, c.1, c.2, d.packets[i].kind));
            assert(y[n].packets[i].frames[0] is ConnectionClose);
        }
        if a.live.live_i && !a.live.complete {
            assert(crate::api_spec::p9c::close_carries(a, d));
            let c = a.v_close_spec()->0;
            let i = choose|i: int| 0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind is Initial;
            assert(d.packets[i].frames.len() > 0);
            assert(d.packets[i].frames[0] == crate::api_spec::p9c::close_frame_spec(c.0, c.1, c.2, d.packets[i].kind));
            assert(y[n].packets[i].frames[0] is ConnectionClose);
        }
        if crate::conn::keys_shown(a) && !a.live.complete {
            assert(a.v_hs_keyed()) by {
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_keyed(a);
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
                assert(crate::api_spec::crypto_log::spaces_kept(a));
            }
            assert(crate::api_spec::p9c::close_carries(a, d));
            let c = a.v_close_spec()->0;
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_keyed(a);
            let i = choose|i: int| 0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind == crate::api_spec::p9c::top_live(
                a.v_live(PacketKind::Initial), a.v_hs_keyed(), a.v_live(PacketKind::OneRtt));
            assert(d.packets[i].kind is Handshake);
            assert(d.packets[i].frames.len() > 0);
            assert(d.packets[i].frames[0] == crate::api_spec::p9c::close_frame_spec(c.0, c.1, c.2, d.packets[i].kind));
            assert(y[n].packets[i].frames[0] is ConnectionClose);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_conn_inv(c: Connection)
    requires
        c.wf(),
        c.settled(),
        c.burst_live(),
        crate::rfc_conn::conn_tied(c.view_spec()),
        crate::api_spec::ld_told::named_told(c.view_spec()),
        crate::api_spec::numbered::numbered(c.view_spec()),
        crate::api_spec::held::hs_logged(c.view_spec()),

        crate::api_spec::ld_acked::acks_named(c.view_spec()),
        crate::api_spec::conn_held::held(c.view_spec()),
        conn_crypt(c.view_spec()),
    ensures
        conn_inv(c.view_spec()),
{
    assert(c.rs.wf()) by {
        reveal(super::parts::wf_parts);
        reveal(super::parts::wf_pn);
    }
    lemma_conn_ld_ok(c);
    if c.view_spec().v_phase_spec() !is Closed {
        lemma_bridge_phase_spec();
        c.lemma_view_held();
    }
    assert(crate::api_spec::p10a::ids_logged(c.view_spec().paths.paths, c.view_spec().cids.peer_cids.received_cids(),
        c.view_spec().v_phase_spec() is Closed, c.view_spec().out_log)) by {
        lemma_bridge_phase_spec();
        c.lemma_view_logged();
    }
    c.lemma_road();
    crate::api_spec::conn_fed::lemma_hs_validated(c.view_spec());
    assert(crate::api_spec::held::one_path(c.view_spec())) by {
        reveal(crate::api_spec::held::one_path);
        reveal(super::parts::wf_parts);
        reveal(super::parts::wf_solo);
        assert(c.wf_solo());
        assert forall|q: crate::datagram::PathId| #[trigger] c.paths.has(q) && !c.complete implies q == c.hs_path by {
            assert(c.paths.ever(q));
        }
    }
    assert(crate::api_spec::held::rec_paths(c.view_spec())) by {
        reveal(crate::api_spec::held::rec_paths);
        reveal(super::rec_view::conn_ld_ok);
        reveal(super::parts::wf_parts);
        reveal(super::parts::wf_pn);
        assert(c.wf_pn());
        assert(c.view_spec().ld.now_state().v == c.rs.view());
        assert(c.view_spec().paths.paths == c.paths);
    }
    c.lemma_flown();
    lemma_bridge_burst_live();
    lemma_bridge_crypto_base_spec();
    lemma_bridge_crypto_contiguous_spec();
    lemma_bridge_crypto_end_spec();
    lemma_bridge_crypto_received();
    lemma_bridge_client_scid_spec();
    lemma_bridge_live();
    lemma_bridge_phase_spec();
    let v = c.view_spec();
    assert(crate::rfc_resets::used_sent(v)) by {
        reveal(crate::rfc_resets::used_sent);
        reveal(super::parts::wf_went);
        assert(c.wf_went());
    }
    assert(crate::rfc_dcids::dcids_theirs(v)) by {
        c.lemma_settled_unmarked();
        c.lemma_dcids_theirs();
    }
    assert(v.streams.streams matches Some(s) ==> crate::streams::ev_match(s, crate::recv_stream::event_views(v.streams.events))) by {
        reveal(super::parts::wf_ev);
    }
    assert forall|k: PacketKind| #[trigger]
        v.v_crypto_base_spec(k) <= v.v_crypto_contiguous_spec(k) <= v.v_crypto_end_spec(k) by {
        lemma_crypto_facts(c, k);
    }
    assert forall|k: PacketKind, p: nat| #[trigger] v.v_crypto_received(k, p) implies p < v.v_crypto_end_spec(k) by {
        lemma_crypto_facts(c, k);
    }
    assert forall|k: PacketKind| #[trigger] v.v_crypto_end_spec(k) > 0 implies v.v_crypto_received(
        k,
        (v.v_crypto_end_spec(k) - 1) as nat,
    ) by {
        lemma_crypto_facts(c, k);
    }
    lemma_bridge_crx_spec();
    assert forall|k: PacketKind| (#[trigger] v.v_crx_spec(k)).wf() by {
        lemma_crypto_facts(c, k);
        assert(v.v_crx_spec(k) == c.crx_spec(k));
    }
    Connection::lemma_parts_facts(c);
    reveal(parts::wf_parts);
    lemma_bridge_closes();
    lemma_bridge_close_spec();
    assert(crate::api_spec::conn_crypt::ctx_sound(v)) by {
        super::helpers::lemma_ctx_both(c);
    }
    c.lc.lemma_close_owed();
    c.lc.lemma_open_no_close();
    c.lemma_conn_peer_inv();
    c.lemma_ev_len();
    c.lemma_ev_bytes();
    lemma_bridge_updates_spec();
    c.lemma_cid_upd_len();
    c.lemma_cids_inv();
    // QS-G (QSG-G1).
    lemma_bridge_crypto_drained();
    lemma_bridge_crypto_held();
    lemma_bridge_crypto_load();
    lemma_bridge_peer_tp_known_spec();
    lemma_bridge_streams_known_spec();
    Connection::lemma_dead_drained(c);
    lemma_bridge_recv();
    Connection::lemma_held_facts(c);
    Connection::lemma_complete_known(c);
    // QS-G (G10).
    lemma_bridge_rx_measure();
    c.lemma_rx_measure();
    c.lemma_left_ok();
    c.lemma_resp_ratio();
    c.lemma_road();
    c.lemma_cid_reuse();
    c.lemma_pn_inv();
    assert(crate::api_spec::pipe_step::largest_ok(v)) by {
        reveal(crate::api_spec::pipe_step::largest_ok);
        assert forall|k: PacketKind| v.v_phase_spec() is Open && #[trigger] v.v_live(k) implies crate::api_spec::pipe_step::is_top(
            v.v_recv(k).received_pns(),
            v.v_recv(k).largest_spec(),
        ) by {
            assert(c.live(k));
            c.recv(k).lemma_wf();
            assert(c.recv(k).whole());
        }
    }
    reveal(parts::wf_written);
    assert(c.wf_written());
    reveal(parts::wf_pn);
    assert(c.wf_pn());
    lemma_pns_len(log_pns(c.out_log@, PacketKind::Initial), c.rs.store(PacketKind::Initial).next_pn_spec());
    lemma_pns_len(log_pns(c.out_log@, PacketKind::Handshake), c.rs.store(PacketKind::Handshake).next_pn_spec());
    lemma_bridge_pto_spec();
    c.lemma_pto_spec_pos();
    assert forall|k: PacketKind| !v.v_live(k) implies #[trigger] v_crypto_drained(v, k) by {
        assert(!c.live(k));
    }
    lemma_bridge_sent();
    assert forall|k: PacketKind| #[trigger] pns_ok(log_pns(v.out_log, k), v.v_sent(k).next_pn_spec()) by {
        assert(v.v_sent(k).next_pn_spec() == c.sent(k).next_pn_spec());
    }
    assert forall|k: PacketKind| #[trigger] v.v_crypto_held(k) <= v.v_crypto_load(k) by {
        assert(c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k));
    }
    assert forall|k: PacketKind|
        v.v_phase_spec() is Open && (k is OneRtt || v.v_live(k)) implies #[trigger] v.v_crypto_load(k) == v.v_crypto_held(k) by {
        assert(crypto_open_level(c, k));
        assert(c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k));
    }
}

/// The connection's view (`view_spec`, which only conn sees), for callers outside conn.
pub closed spec fn view_of(c: Connection) -> SpecConn {
    c.view_spec()
}

/// The budgeted twins' cost constants fit `ConnApi`'s bounds (api/cost.rs `x_conn`): what each method's twin requires
/// is within what the trait gives it, so the forwarding impl (conn/api_impl.rs) meets the twin's requires and the
/// trait's cost ensures.
pub proof fn lemma_api_costs()
    ensures
        c_accept() <= crate::api::cost::x_conn(0),
        c_timeout() <= crate::api::cost::x_conn(0),
        2 * c_disc() <= crate::api::cost::x_conn(0),
        c_complete() <= crate::api::cost::x_conn(0),
        crate::streams::c_release() <= crate::api::cost::x_conn(0),
        forall|d: nat| #[trigger] crate::api::cost::x_conn(d) >= 2 * d + 2 * (crate::send_stream::STREAM_SEND_CAP as nat) + 1
            + super::app::c_wmap(),
        forall|d: nat| d <= #[trigger] crate::api::cost::x_conn(d),
        // The polls' moves (`vec_into_cap`: three units an element, one a call).
        forall|d: nat| 3 * d + 1 <= #[trigger] crate::api::cost::x_conn(d),
{
    crate::api::cost::lemma_conn_cost_values();
    crate::api::cost::lemma_rec_cost_values();
    crate::sent_store::lemma_st_costs();
    assert(c_timeout() <= 0x4_0000) by (compute);
    assert(2 * c_disc() <= 0x4_0000) by (compute);
    assert(c_complete() <= 0x4_0000) by (compute);
    assert(crate::streams::c_release() <= 0x4_0000) by (compute);
    assert(2 * (crate::send_stream::STREAM_SEND_CAP as nat) + 1 + super::app::c_wmap() <= 0x4_0000) by (compute);
    assert forall|d: nat| #[trigger] crate::api::cost::x_conn(d) >= 2 * d + 2 * (crate::send_stream::STREAM_SEND_CAP as nat)
        + 1 + super::app::c_wmap() && d <= crate::api::cost::x_conn(d) by {
        assert(0x4_0000 * d >= 2 * d) by (nonlinear_arith);
    }
    assert forall|d: nat| 3 * d + 1 <= #[trigger] crate::api::cost::x_conn(d) by {
        assert(0x4_0000 * d >= 3 * d) by (nonlinear_arith);
    }
}

/// What `poll_transmit` acknowledges and retires is in the log of the packets processed.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_acks_polled(o: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
    requires
        o.wf(),
        c.wf(),
        crate::rfc_conn::conn_tied(o.view_spec()),
        Connection::poll_transmit_ensures(o, c, now, r),
        crate::api_spec::conn_step::frame_poll_transmit(o.view_spec(), c.view_spec()),
        crate::api_spec::p9c::close_tx_ok(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
    ensures
        crate::api_spec::acks::conn_acks_told(o.view_spec(), c.view_spec(), match r { Some(d) => Some(d@), None => None }),
        r matches Some(d) ==> o.phase_spec() is Open ==> forall|k: PacketKind| #[trigger] crate::conn::acks_told(o.view_spec().v_recv(k), c.view_spec().v_recv(k), k, d@.packets),
        r matches Some(d) ==> o.phase_spec() is Open ==> crate::api_spec::acks::frames_retire(crate::conn::sent_frames(d@.packets), o.view_spec().cids.peer_cids),
{
    let (v, w) = (o.view_spec(), c.view_spec());
    lemma_bridge_phase_spec();
    if let Some(d) = r {
        if o.phase_spec() is Open {
            assert(c.phase_spec() is Open);
            lemma_bridge_transmit_ok();
            lemma_bridge_crypto_kept();
            lemma_bridge_recv();
            crate::api_spec::acks::lemma_kept_pns(v, w);
            crate::api_spec::acks::lemma_got_same(v, w);
            reveal(crate::rfc_conn::q_tied);
            assert forall|k: PacketKind| (#[trigger] w.v_recv(k)).wf() && w.v_recv(k).kind_spec() == k by {
                reveal(super::parts::wf_parts);
                assert(w.v_recv(k) == c.recv(k));
            }
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(v, w, d@);
            let p = crate::rfc_conn::ends_of(v);
            crate::rfc_resets::lemma_retires_sent(v, w, d@);
            crate::api_spec::acks::lemma_acks_sent(v, w, d@, p.cs, crate::conn::rxq_of(v).cid_limit);
        } else {
            crate::api_spec::acks::lemma_acks_closing(v, w, d@);
        }
    } else {
        reveal(crate::api_spec::acks::conn_acks_told);
    }
}

/// `poll_transmit` that sends nothing keeps every ACK owed.
pub(super) proof fn lemma_debts_unsent(o: Connection, c: Connection, now: u64)
    requires
        crate::api_spec::conn_step::conn_step_poll_transmit(o.view_spec(), c.view_spec(), now, None),
        c.view_spec().v_phase_spec() is Open ==> crate::rfc_conn::levels_kept(crate::conn::rxq_of(o.view_spec()), crate::conn::rxq_of(c.view_spec())),
    ensures
        c.view_spec().v_phase_spec() is Open ==> crate::api_spec::owed::debts_kept(o.view_spec(), c.view_spec()),
{
    let (v, w) = (crate::conn::rxq_of(o.view_spec()), crate::conn::rxq_of(c.view_spec()));
    assert forall|k: PacketKind| c.view_spec().v_phase_spec() is Open && w.opens(k) implies v.opens(k) && #[trigger] c.view_spec().v_recv(k) == o.view_spec().v_recv(k) by {
        assert(w.crx(k).wf());
    }
}

/// `poll_transmit` that sends `d` tells what it forgets it owed (`acks_told`).
pub(super) proof fn lemma_debts_sent(o: Connection, c: Connection, now: u64, d: SpecOutDatagram)
    requires
        c.wf(),
        crate::api_spec::conn_step::conn_step_poll_transmit(o.view_spec(), c.view_spec(), now, Some(d)),
    ensures
        o.view_spec().v_now_spec() <= c.view_spec().v_now_spec(),
        forall|k: PacketKind| (#[trigger] c.view_spec().v_recv(k)).wf(),
        forall|k: PacketKind| #[trigger] acks_told(o.view_spec().v_recv(k), c.view_spec().v_recv(k), k, d.packets),
{
    lemma_bridge_recv();
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(o.view_spec(), c.view_spec(), d);
    assert forall|k: PacketKind| (#[trigger] c.view_spec().v_recv(k)).wf() by {
        reveal(super::parts::wf_parts);
        assert(c.view_spec().v_recv(k) == c.recv(k));
    }
}

} // verus!
