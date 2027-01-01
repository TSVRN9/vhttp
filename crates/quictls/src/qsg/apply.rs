//! TLS's events applied to the connection (legacy `QuicServer::apply_b` and its handlers): `Send` to the CRYPTO
//! stream, `Secrets` to the key slots, `PeerParams` to the connection, `Complete` to the handshake's end; and `shut`,
//! the glue's transport close. Each over `H3ServerApi`, carrying
//! `qsg_batch_ok`.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_held::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
#[allow(unused_imports)]
use quic::api_spec::p4d::*;
use quic::key_phase::KeyPhase;
#[allow(unused_imports)]
use quic::api::p4d::KeyPhaseApi;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
use super::kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::{h3s_moved, qs_rand_cids};

use super::cost::*;
use super::feed::kind;
#[cfg(verus_keep_ghost)]
use super::feed::lemma_log_installed;
use super::inv::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use byteq::wipe::*;
use crate::keys::key_pair_b;
#[cfg(verus_keep_ghost)]
use crate::keys::x_packet_keys;
use crate::glue::Rand;
#[cfg(verus_keep_ghost)]
use crate::glue::{level_kind, level_rank};
use byteq::budget::Budget;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx_run, lemma_rx_run_op, lemma_rx_run_same};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::codes::{PROTOCOL_VIOLATION, TRANSPORT_PARAMETER_ERROR};
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::tp::{lemma_tp_err_allowed, theorem_peer_tp_wf, rfc_transport_params, allowed_tp_err};
#[cfg(verus_keep_ghost)]
use quic::conn::reason_cap;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_rec_kept;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::lemma_on_kept;
#[cfg(verus_keep_ghost)]
use tls::server::{secrets_of_flight, spec_rank};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// A glue call with `d` bytes at the glue's largest size.
pub open spec fn k_bytes(d: nat) -> nat {
    0x10_0000 * (d + 1) + k_h3s()
}

/// A step that keeps the CRYPTO state, does not reopen, keeps every drained level and the STREAM measure keeps the
/// fed bound (`v_fed_kept`).
pub proof fn lemma_fed_kept_of(c: SpecConn, o: SpecConn)
    requires
        o.now <= c.now,
        quic::api_spec::conn_rx::conn_turned(o, c),
        c.v_crypto_kept(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        quic::conn::conn_rec_same(o, c) || quic::conn::conn_ld_completed(o, c),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
        conn_rx_run(o, c, Seq::empty()),
        c.paths.paths == o.paths.paths,
        c.out_log == o.out_log,
        c.v_phase_spec() is Open ==> c.hs.hs_path == o.hs.hs_path,
        v_done_step(c, o),
        c.v_phase_spec() is Open ==> c.now == o.now,
        quic::conn::conn_owed_kept(o, c),
        c.cids.peer_cids.zero_len_spec() == o.cids.peer_cids.zero_len_spec(),
        quic::api_spec::conn_paths::ids_stand(c.cids.peer_cids, o.cids.peer_cids) && c.hs.hs_path == o.hs.hs_path,
    ensures
        v_fed_kept(c, o),
{
    lemma_kept_elim(c, o);
    lemma_on_kept(o, c);
    quic::api_spec::ld_frames::lemma_shed_op(o, c);
    quic::api_spec::numbered::lemma_shut_kept(o, c);
    reveal(quic::conn::conn_rec_kept);
    quic::api_spec::conn_fed::lemma_fed_kept(o, c, None, 0);
    reveal(conn_rec_kept);
}

/// `lemma_fed_kept_of` from a CRYPTO write's frame (`v_crypto_kept_sent`).
pub proof fn lemma_fed_kept_sent(c: SpecConn, o: SpecConn)
    requires
        o.now <= c.now,
        quic::api_spec::conn_rx::conn_turned(o, c),
        c.v_crypto_kept_sent(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        quic::conn::conn_rec_same(o, c) || quic::conn::conn_ld_completed(o, c),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
        conn_rx_run(o, c, Seq::empty()),
        c.paths.paths == o.paths.paths,
        c.out_log == o.out_log,
        c.v_phase_spec() is Open ==> c.hs.hs_path == o.hs.hs_path,
        v_done_step(c, o),
        c.v_phase_spec() is Open ==> c.now == o.now,
        quic::conn::conn_owed_kept(o, c),
        c.cids.peer_cids.zero_len_spec() == o.cids.peer_cids.zero_len_spec(),
        quic::api_spec::conn_paths::ids_stand(c.cids.peer_cids, o.cids.peer_cids) && c.hs.hs_path == o.hs.hs_path,
    ensures
        v_fed_kept(c, o),
{
    lemma_sent_elim(c, o);
    lemma_on_kept(o, c);
    quic::api_spec::ld_frames::lemma_shed_op(o, c);
    quic::api_spec::numbered::lemma_shut_kept(o, c);
    reveal(quic::conn::conn_rec_kept);
    quic::api_spec::conn_fed::lemma_fed_kept(o, c, None, 0);
    reveal(conn_rec_kept);
}

/// `lemma_fed_kept_of` from `v_crypto_kept_base`.
pub proof fn lemma_fed_kept_base(c: SpecConn, o: SpecConn)
    requires
        o.now <= c.now,
        quic::api_spec::conn_rx::conn_turned(o, c),
        c.v_crypto_kept_base(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        quic::conn::conn_rec_same(o, c) || quic::conn::conn_ld_completed(o, c),
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
        conn_rx_run(o, c, Seq::empty()),
        c.paths.paths == o.paths.paths,
        c.out_log == o.out_log,
        c.v_phase_spec() is Open ==> c.hs.hs_path == o.hs.hs_path,
        v_done_step(c, o),
        c.v_phase_spec() is Open ==> c.now == o.now,
        quic::conn::conn_owed_kept(o, c),
        c.cids.peer_cids.zero_len_spec() == o.cids.peer_cids.zero_len_spec(),
        quic::api_spec::conn_paths::ids_stand(c.cids.peer_cids, o.cids.peer_cids) && c.hs.hs_path == o.hs.hs_path,
    ensures
        v_fed_kept(c, o),
{
    lemma_base_elim(c, o);
    lemma_on_kept(o, c);
    quic::api_spec::ld_frames::lemma_shed_op(o, c);
    quic::api_spec::numbered::lemma_shut_kept(o, c);
    reveal(quic::conn::conn_rec_kept);
    quic::api_spec::conn_fed::lemma_fed_kept(o, c, None, 0);
    reveal(conn_rec_kept);
}

/// What `shut` reads of `conn_step_close` with an empty reason.
pub proof fn lemma_close_step(o: SpecConn, c: SpecConn, code: u64, now: u64)
    requires
        conn_step_close(o, c, code, false, Seq::empty(), now),
    ensures
        c.v_crypto_kept(o),
        v_fed_kept(c, o),
        c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        o.v_phase_spec() is Open ==> c.v_phase_spec() is Closing && c.v_close_spec() == Some(
            (false, code, Seq::<u8>::empty()),
        ),
        !(o.v_phase_spec() is Open) ==> c.v_phase_spec() == o.v_phase_spec() && c.v_close_spec() == o.v_close_spec(),
        !(c.v_phase_spec() is Open),
        c.now == quic::api_spec::ld_run::clamped(now, o.now),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(o);
    lemma_keeps_later_crypto_kept(c, o);
    lemma_keeps_later_live_drained(c, o);
    lemma_unfold_v_keeps_later(c, o);
    assert(reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_events_spec(o);
    lemma_done_same(c, o);
    reveal(conn_rx_run);
    quic::api_spec::conn_rx::lemma_turned_same(o, c);
    lemma_fed_kept_of(c, o);
    lemma_kept_elim(c, o);
}

/// `crypto_write` on the open `o` queued `data` at level `k` if live, and nothing anywhere else.
pub open spec fn written_by(c: SpecConn, o: SpecConn, k: PacketKind, data: Seq<u8>) -> bool {
    &&& c.v_crypto_written_spec(k) == if o.v_live(k) {
        o.v_crypto_written_spec(k) + data
    } else {
        o.v_crypto_written_spec(k)
    }
    &&& forall|j: PacketKind| j != k ==> #[trigger] c.v_crypto_written_spec(j) == o.v_crypto_written_spec(j)
}

/// The packet keys of the secrets `client` and `server`.
pub(super) open spec fn pair_of(client: Seq<u8>, server: Seq<u8>) -> SpecKeyPair {
    SpecKeyPair { rx: crate::keys::rfc_packet_keys(client), tx: crate::keys::rfc_packet_keys(server) }
}

/// `v` is `v0` with the keys of level `l`'s secrets in their slot, and at 1-RTT the key phase that starts from them, unless one is
/// held.
pub(super) open spec fn placed(v0: SpecQuicServer, v: SpecQuicServer, l: Level, client: Seq<u8>, server: Seq<u8>) -> bool {
    let k = pair_of(client, server);
    &&& v.keys.len() == 3
    &&& v.keys[0] == v0.keys[0]
    &&& v.keys[1] == if l is Handshake { Some(k) } else { v0.keys[1] }
    &&& if l is OneRtt && v0.kp is None {
        &&& v.keys[2] == Some(k)
        &&& v.sec == Some(sec_next((client, server)))
        &&& v.kp == Some(kp_at_install(k, sec_next((client, server))))
    } else {
        v.keys[2] == v0.keys[2] && v.kp == v0.kp && v.sec == v0.sec
    }
}

/// The keys held stay the log's as `Installed` joins it.
proof fn lemma_installed_held(v0: SpecQuicServer, v: SpecQuicServer, l: Level, client: Seq<u8>, server: Seq<u8>)
    requires
        !installed(v0.log, l),
        !(l is Initial),
        v0.v_conn_spec().v_phase_spec() is Open,
        secrets_of_flight(v0.tls.cfg, v0.tls.tp, l, client, server),
        l is Handshake ==> v0.tls.wire.hs == Some((client, server)),
        l is OneRtt ==> v0.tls.wire.ap == Some((client, server)),
        v.log == v0.log.push(TlsCall::Installed { level: l, client, server }),
        v.tls == v0.tls,
        v.h3s == v0.h3s,
        placed(v0, v, l, client, server),
        kp_held(v0),
        l is OneRtt ==> v0.kp is None,
    ensures
        kp_held(v),
        l is OneRtt ==> one_rtt_from(v.log, v.keys[2]->Some_0, v.sec->Some_0),
{
    hide(crate::keys::rfc_packet_keys);
    let e = TlsCall::Installed { level: l, client, server };
    assert(entry_keys(e) == pair_of(client, server));
    lemma_install(v0.log, v0.keys, l, client, server, v.keys, v0.tls.cfg, v0.tls.tp);
    lemma_ext_push(v0.log, e);
    let s = (client, server);
    assert(pair_of(client, server) == crate::api_spec::qs_kp::pair_of_sec(s)) by {
        reveal(crate::api_spec::qs_kp::pair_of_sec);
    }
    if l is OneRtt {
        super::kp::lemma_slots_ap(v0, v, s);
        quic::api_spec::p4d_order::lemma_hist_init(pair_of(client, server), keys_of_sec(sec_next(s), pair_of(client, server)));
        quic::api_spec::p4d_order::lemma_logged_none(v.h3s.conn.v_out_log(), v.kp);
        crate::api_spec::qs_gen::lemma_gen_install(v.log, v.keys[2]->Some_0, v.sec->Some_0);
        assert(hp_same(pair_of(client, server), keys_of_sec(v.sec->Some_0, pair_of(client, server)))) by {
            reveal(keys_of_sec);
        }
    } else {
        super::kp::lemma_slots_hs(v0, v, s);
        if v0.kp is Some {
            crate::api_spec::qs_gen::lemma_gen_ext(v0.log, v.log, v0.kp, v0.sec);
        }
    }
    crate::api_spec::qs_keyed::lemma_keyed_install(v0, v, l);
}

/// `Installed` joins the log with its keys placed: a step of the key phase.
#[verifier::spinoff_prover]
proof fn lemma_installed_step(v0: SpecQuicServer, v: SpecQuicServer, l: Level, client: Seq<u8>, server: Seq<u8>)
    requires
        !installed(v0.log, l),
        !(l is Initial),
        v0.v_conn_spec().v_phase_spec() is Open,
        gave(v0.tls.cfg, v0.tls.tp, v0.log, l, client, server),
        secrets_of_flight(v0.tls.cfg, v0.tls.tp, l, client, server),
        l is Handshake ==> v0.tls.wire.hs == Some((client, server)),
        l is OneRtt ==> v0.tls.wire.ap == Some((client, server)),
        v.log == v0.log.push(TlsCall::Installed { level: l, client, server }),
        v.tls == v0.tls,
        v.h3s == v0.h3s,
        v.failed_lh == v0.failed_lh,
        placed(v0, v, l, client, server),
    ensures
        kp_step(v0, v),
{
    hide(crate::keys::rfc_packet_keys);
    hide(kp_held);
    hide(link_ok);
    if kp_ok(v0) {
        let e = TlsCall::Installed { level: l, client, server };
        // No key phase before the install (`kp_ok`).
        if l is OneRtt {
            lemma_no_phase(v0);
        }
        lemma_installed_held(v0, v, l, client, server);
        lemma_frames_refl(v0.h3s.conn);
        lemma_no_rx_push(v0.log, e);
        lemma_ext_push(v0.log, e);
        lemma_link_tls(v0, v, e);
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The glue's transport close: `code`, no reason (RFC 9000 §10.2).
    #[verifier::spinoff_prover]
    pub(super) fn shut(&mut self, code: u64, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            code <= 0x3fff_ffff_ffff_ffff,
            old(self).view().tls.hs.phase is Complete ==> old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete || old(self).view().tls.hs.phase is Failed,
            // TLS's own code, if it ended the handshake.
            if old(self).view().h3s.conn.v_phase_spec() is Open {
                old(self).view().tls.wire.out matches tls::rfc8446::SpecHsOut::Alert(e) ==> code == v_report_code(e)
            } else {
                alert_closed(old(self).view().h3s.conn, old(self).view().tls.wire) && crate::api_spec::qs_credit::app_done(
                    old(self).view().h3s.conn, old(self).view().tls)
            },
            // Once TLS has failed, the parameters it read are the connection's too.
            crate::api_spec::qs_view::failed_heard(old(self).view().h3s.conn, old(self).view().tls),
            old(b).n() >= k_bytes(0),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_calls_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt) == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            crate::api_spec::tls_broke::uncalled(old(self).view(), final(self).view()),
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.v_phase_spec() is Closing
                && final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            !(final(self).view().h3s.conn.v_phase_spec() is Open),
            old(b).n() - final(b).n() <= k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
        }
        let e: [u8; 0] = [];
        self.s.close(code, false, &e, now, Tracked(b));
        proof {
            self.s.lemma_wf();
            assert(e@ =~= Seq::<u8>::empty());
            lemma_close_step(v0.h3s.conn, self.view().h3s.conn, code, now);
            lemma_batch_kept(v0, self.view());
            reveal(qsg_known_ok);
            reveal(qsg_done_ok);
        }
    }

    /// `Send`: TLS's bytes for `l` to that level's CRYPTO stream.
    #[verifier::spinoff_prover]
    pub(super) fn on_send(&mut self, l: Level, data: &Vec<u8>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            !(l is OneRtt),
            // Written under keys TLS gave (RFC 9001 §4.1.4).
            l is Handshake ==> installed(old(self).view().log, Level::Handshake),
            // The bytes are TLS's next at `l`, whose level is live, so none is dropped (out.rs).
            old(self).view().h3s.conn.v_phase_spec() is Open && old(self).view().h3s.conn.v_live(level_kind(l)),
            super::out::out_prefix(
                old(self).view().h3s.conn.v_tls_out().wrote(level_kind(l), data@),
                tls_out_of(old(self).view().tls.wire, old(self).view().h3s.conn.v_tls_out().key),
            ),
            // The connection has room for these bytes and what TLS may still send.
            data@.len() + tls::send_bound::send_pot(old(self).view().tls.hs.phase)
                <= old(self).view().h3s.conn.v_tls_left_spec(),
            old(b).n() >= k_bytes(data@.len() as nat),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_batch_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept_sent(old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_tls_left_spec() == old(self).view().h3s.conn.v_tls_left_spec() - data@.len(),
            // The bytes are queued, on an open connection's live level; no other level moves.
            final(self).view().h3s.conn.live == old(self).view().h3s.conn.live,
            old(self).view().h3s.conn.v_phase_spec() is Open ==> written_by(
                final(self).view().h3s.conn,
                old(self).view().h3s.conn,
                level_kind(l),
                data@,
            ),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) == old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            final(self).view().h3s.conn.v_hs_known_same(old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt) == old(self).view().h3s.conn.v_live(
                PacketKind::OneRtt,
            ),
            final(self).view().h3s.conn.v_phase_spec() == old(self).view().h3s.conn.v_phase_spec(),
            quiet_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            done_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            // RFC 9001 §4.9: to `l`'s stream and no other, whole while the connection is open and the level live, else not at all.
            final(self).view().h3s.conn.v_tls_out() == if old(self).view().h3s.conn.v_phase_spec() is Open
                && old(self).view().h3s.conn.v_live(level_kind(l)) {
                old(self).view().h3s.conn.v_tls_out().wrote(level_kind(l), data@)
            } else {
                old(self).view().h3s.conn.v_tls_out()
            },
            old(b).n() - final(b).n() <= k_bytes(data@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_write(data@.len() as nat),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
        }
        self.s.crypto_write(kind(l), data.as_slice(), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_done_same(self.view().h3s.conn, v0.h3s.conn);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tls_out(v0.h3s.conn);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tls_out(self.view().h3s.conn);
            lemma_rx_run_same(v0.h3s.conn, self.view().h3s.conn);
            quic::api_spec::conn_rx::lemma_turned_same(v0.h3s.conn, self.view().h3s.conn);
            lemma_fed_kept_sent(self.view().h3s.conn, v0.h3s.conn);
            reveal(super::out::qsg_out_ok);
            assert(crate::api_spec::qs_keyed::wrote_ok(self.view().h3s.conn, v0.log)) by {
                reveal(crate::api_spec::qs_keyed::wrote_ok);
            }
            lemma_batch_sent(v0, self.view());
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
    //# An endpoint MUST treat receipt of a transport parameter with an
    //# invalid value as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
    //# An endpoint MUST treat the absence of the
    //# initial_source_connection_id transport parameter from either endpoint
    //# or the absence of the original_destination_connection_id transport
    //# parameter from the server as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR.
    /// `PeerParams`: the client's transport parameters `tp`, parsed as they arrived (`TlsTp`). No keys are installed on a connection they closed.
    #[verifier::spinoff_prover]
    pub(super) fn on_params(&mut self, Ghost(tp): Ghost<Seq<u8>>, now: u64, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            !old(self).view().h3s.conn.v_peer_tp_known_spec(),
            old(self).view().tls.hs.phase is WaitFinished,
            old(self).tls.got matches Some(r) && super::tls_tp::tp_parsed(r, tp),
            old(self).view().tls.wire.peer_tp == Some(tp),
            old(self).view().h3s.conn.v_phase_spec() is Open && !(old(self).view().tls.wire.out is Alert),
            old(b).n() >= 2 * k_bytes(0),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_batch_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept_base(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            ok ==> final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                == old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial),
            ok == (final(self).view().h3s.conn.v_phase_spec() is Open),
            final(self).view().h3s.conn.v_tls_out() == old(self).view().h3s.conn.v_tls_out(),
            quiet_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            done_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            // Nothing written, no level discarded.
            ok ==> final(self).view().h3s.conn.live == old(self).view().h3s.conn.live
                && final(self).view().h3s.conn.crypto == old(self).view().h3s.conn.crypto,
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt) == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            ok && old(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.v_peer_tp_known_spec()
                && final(self).view().h3s.conn.v_streams_known_spec(),
            // Acceptance (rule 5) and its converse (rule 6, RFC 9000 §7.3, §7.4: MUST close).
            !ok && old(self).view().h3s.conn.v_phase_spec() is Open ==> {
                &&& allowed_qs_tp_err(old(self).view().h3s.conn, tp)
                &&& final(self).view().h3s.conn.v_phase_spec() is Closing
                &&& final(self).view().h3s.conn.v_close_spec() == Some(
                    (false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()),
                )
            },
            old(self).view().h3s.conn.v_phase_spec() is Open && allowed_qs_tp_err(old(self).view().h3s.conn, tp) ==> !ok,
            old(b).n() - final(b).n() <= 2 * k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_params() + m_h3s_close(0),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            lemma_tp_err_allowed(tp);
            theorem_peer_tp_wf(tp);
        }
        match &self.tls.got {
            None | Some(Err(_)) => {
                self.shut(TRANSPORT_PARAMETER_ERROR, now, Tracked(b));
                proof {
                    lemma_kept_base_of(self.view().h3s.conn, c0);
                    lemma_kept_elim(self.view().h3s.conn, c0);
                }
                false
            },
            Some(Ok(t)) => {
                self.s.on_peer_params(t, None, now, Tracked(b));
                proof {
                    // TLS has not completed (`WaitFinished`), so no ID is owed yet.
                    reveal(quic::api_spec::conn_paths::v_armed);
                    reveal(quic::api_spec::conn_paths::v_due);
                    lemma_unfold_v_live(c0, PacketKind::OneRtt);
                    lemma_unfold_v_live(self.view().h3s.conn, PacketKind::OneRtt);
                    assert(!c0.live.complete);
                    self.s.lemma_wf();
                    lemma_cost_floor(self.s.mem_len(), 0, 0);
                }
                let ph = self.s.phase(Tracked(b));
                proof {
                    let c = self.view().h3s.conn;
                    lemma_done_same(c, c0);
                    lemma_rx_run_op(c0, c, None, None, None);
                    lemma_unfold_v_now_spec(c);
                    lemma_unfold_v_now_spec(c0);
                    quic::api_spec::conn_rx::lemma_turned_op(c0, c);
                    lemma_fed_kept_base(c, c0);
                    lemma_base_elim(c, c0);
                    crate::api_spec::tls_broke::lemma_scid_same(c, c0);
                    lemma_unfold_v_peer_tp_known_spec(c0);
                    super::out::lemma_tp_taken(c, c0, v0.tls, tp, t@);
                    lemma_batch_kept_base(v0, self.view());
                }
                matches!(ph, Phase::Open)
            },
        }
    }

    /// `Secrets`: the packet keys of level `l`; at Handshake, TLS now receives there.
    #[verifier::spinoff_prover]
    pub(super) fn on_secrets(&mut self, l: Level, client: &[u8; 32], server: &[u8; 32], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            l is Handshake && old(self).view().level is Initial ==> old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ) <= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= old(self).view().fed_i,
            old(self).view().h3s.conn.v_phase_spec() is Open,
            // `theorem_secrets_once`: level `l`'s first secrets.
            spec_rank(old(self).view().tls.hs.phase) <= 1,
            !installed(old(self).view().log, l),
            !(l is Initial),
            gave(old(self).view().tls.cfg, old(self).view().tls.tp, old(self).view().log, l, client@, server@),
            secrets_of_flight(old(self).view().tls.cfg, old(self).view().tls.tp, l, client@, server@),
            // the secrets on TLS's record
            l is Handshake ==> old(self).view().tls.wire.hs == Some((client@, server@)),
            l is OneRtt ==> old(self).view().tls.wire.ap == Some((client@, server@)),
            old(b).n() >= k_h3s() + 2 * x_packet_keys() + x_kp_keys(),
        ensures
            kp_step(old(self).view(), final(self).view()),
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            final(self).view().log == old(self).view().log.push(
                TlsCall::Installed { level: l, client: client@, server: server@ },
            ),
            forall|m: Level| #[trigger] installed(final(self).view().log, m) ==> m == l || installed(
                old(self).view().log, m),
            !(l is Handshake) ==> final(self).view().level == old(self).view().level,
            l is Handshake ==> final(self).view().level is Handshake,
            !(l is OneRtt) ==> final(self).view().keys[2] == old(self).view().keys[2],
            old(b).n() - final(b).n() <= k_h3s() + 2 * x_packet_keys() + x_kp_keys(),
            final(b).asked() <= old(b).asked(),
    {
        hide(crate::keys::rfc_packet_keys);
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let mut kp = key_pair_b(client, server, Tracked(b));
        self.log = Ghost(self.log@.push(TlsCall::Installed { level: l, client: client@, server: server@ }));
        proof {
            lemma_log_installed(v0.log, l, client@, server@);
            lemma_new_data_push(v0.log, v0.tls, v0.tls, TlsCall::Installed { level: l, client: client@, server: server@ });
            reveal(unkeyed_ok);
            lemma_ext_push(v0.log, TlsCall::Installed { level: l, client: client@, server: server@ });
            lemma_wrote_log(v0.h3s.conn, v0.log, self.view().log);
        }
        self.place_keys(l, &kp, client, server, Tracked(b));
        // the slots hold the keys now
        kp.wipe();
        assert(kp@.rx.key == zeroed(16) && kp@.tx.key == zeroed(16));
        proof {
            lemma_installed_step(v0, self.view(), l, client@, server@);
            let e = TlsCall::Installed { level: l, client: client@, server: server@ };
            let kg = v0.keys.update(if l is OneRtt { 2 } else { 1 }, Some(entry_keys(e)));
            lemma_install(v0.log, v0.keys, l, client@, server@, kg, v0.tls.cfg, v0.tls.tp);
        }
    }

    /// Level `l`'s keys into their slot.
    #[verifier::spinoff_prover]
    fn place_keys(&mut self, l: Level, kp: &KeyPair, client: &[u8; 32], server: &[u8; 32], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            !(l is Initial),
            kp@ == pair_of(client@, server@),
            l is Handshake ==> old(self).view().tls.wire.hs is Some,
            l is Handshake && old(self).view().level is Initial ==> old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ) <= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= old(self).view().fed_i,
            old(b).n() >= k_h3s() + x_kp_keys(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                init_rx: final(self).view().init_rx,
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            placed(old(self).view(), final(self).view(), l, client@, server@),
            final(self).view().level == if l is Handshake { l } else { old(self).view().level },
            old(b).n() - final(b).n() <= k_h3s() + x_kp_keys(),
            final(b).asked() <= old(b).asked(),
    {
        hide(crate::keys::rfc_packet_keys);
        let ghost v0 = self.view();
        match l {
            Level::Initial => {},
            Level::Handshake => {
                self.to_handshake(Tracked(b));
                self.keys[1] = Some(*kp);
            },
            // The key phase is installed with the 1-RTT keys, which stay the installed pair (RFC 9001 §6).
            Level::OneRtt => self.install_1rtt(kp, client, server, Tracked(b)),
        }
        proof {
            assert(v0.keys[0] == old(self).keys@[0].deep_view());
            assert(v0.keys[1] == old(self).keys@[1].deep_view());
            assert(v0.keys[2] == old(self).keys@[2].deep_view());
            assert(self.view().keys[0] == self.keys@[0].deep_view());
            assert(self.view().keys[1] == self.keys@[1].deep_view());
            assert(self.view().keys[2] == self.keys@[2].deep_view());
        }
    }

    /// The 1-RTT keys `kp` of TLS's secrets, with the key phase and the secrets of its first update, unless a key phase is held.
    #[verifier::spinoff_prover]
    fn install_1rtt(&mut self, kp: &KeyPair, client: &[u8; 32], server: &[u8; 32], Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= x_kp_keys(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys,
                kp: final(self).view().kp,
                sec: final(self).view().sec,
                ..old(self).view()
            }),
            old(self).view().kp is Some ==> final(self).view() == old(self).view(),
            old(self).view().kp is None ==> {
                let v = final(self).view();
                &&& v.keys =~= old(self).view().keys.update(2, Some(kp@))
                &&& v.sec == Some(sec_next((client@, server@)))
                &&& v.kp == Some(kp_at_install(kp@, sec_next((client@, server@))))
            },
            old(b).n() - final(b).n() <= x_kp_keys(),
            final(b).asked() <= old(b).asked(),
    {
        if self.kp.is_some() {
            return;
        }
        let ghost v0 = self.view();
        let (mut sn, mut next) = derive_next(client, server, kp, Tracked(b));
        self.keys[2] = Some(*kp);
        self.sec = Some(sn);
        self.kp = Some(<KeyPhase as KeyPhaseApi>::new(*kp, next));
        wipe32(&mut sn.0);
        wipe32(&mut sn.1);
        next.wipe();
        proof {
            assert(sn.0@ == zeroed(32) && sn.1@ == zeroed(32) && next@.rx.key == zeroed(16));
            let v = self.view();
            assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
            assert(v.keys =~= v0.keys.update(2, Some(kp@)));
        }
    }

    /// TLS receives at Handshake: leaving Initial, `init_end` and `init_rx` record what the connection received there.
    #[verifier::spinoff_prover]
    fn to_handshake(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            old(self).view().tls.wire.hs is Some,
            old(self).view().level is Initial ==> old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                <= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= old(self).view().fed_i,
            old(b).n() >= k_h3s(),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer {
                level: Level::Handshake,
                init_end: final(self).view().init_end,
                init_rx: final(self).view().init_rx,
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            old(b).n() - final(b).n() <= k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        if matches!(self.level, Level::Initial) {
            self.init_end = self.s.crypto_end(PacketKind::Initial, Tracked(b));
            self.init_rx = Ghost(self.s.view().conn);
            self.level = Level::Handshake;
            proof {
                lemma_leave_initial(v0, self.view(), Level::Handshake);
            }
        } else {
            self.level = Level::Handshake;
            proof {
                reveal(qsg_init_ok);
            }
        }
    }

    /// The connection told that TLS's handshake is complete (`h3`, the only ALPN TLS negotiates): it discards the Initial and
    /// Handshake levels, and does not close, for it holds the client's transport parameters and its streams.
    #[verifier::spinoff_prover]
    pub(super) fn tell_complete(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            tp_known(old(self).view().h3s.conn),
            // TLS completes past its 1-RTT keys.
            installed(old(self).view().log, Level::OneRtt),
            old(b).n() >= k_bytes(2),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).level == old(self).level,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_batch_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) == old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            final(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                >= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial),
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            // No stop: `v_complete_close_ok`'s two refusals need another ALPN or missing parameters.
            final(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() - final(b).n() <= k_bytes(2),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_complete(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
        }
        let h3: [u8; 2] = [0x68, 0x33];
        assert(h3@ =~= seq![0x68u8, 0x33u8]);
        self.s.on_handshake_complete(&h3, now, &r.complete, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_rx_run_op(v0.h3s.conn, self.view().h3s.conn, None, None, None);
            lemma_unfold_v_now_spec(v0.h3s.conn);
            lemma_unfold_v_now_spec(self.view().h3s.conn);
            quic::api_spec::conn_rx::lemma_turned_op(v0.h3s.conn, self.view().h3s.conn);
            lemma_fed_kept_of(self.view().h3s.conn, v0.h3s.conn);
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
            lemma_batch_kept(v0, self.view());
            crate::cids::lemma_cids_by_rand(v0.h3s.conn, self.view().h3s.conn, r.complete@, qs_rand(*r));
        }
    }

    /// `Complete`: the handshake's end (`h3`, the only ALPN TLS negotiates). The connection holds the client's transport
    /// parameters and its streams (`qsg_known_ok`), so it does not close here.
    #[verifier::spinoff_prover]
    pub(super) fn on_complete(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            old(self).view().level is Initial ==> old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                <= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= old(self).view().fed_i,
            old(self).view().h3s.conn.v_phase_spec() is Open,
            tp_known(old(self).view().h3s.conn),
            // TLS completes past its 1-RTT keys.
            installed(old(self).view().log, Level::OneRtt),
            old(b).n() >= k_bytes(2) + 2 * k_h3s(),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                init_rx: final(self).view().init_rx,
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) == old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            final(self).view().level is OneRtt && final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            // No stop: `v_complete_close_ok`'s two refusals need another ALPN or missing parameters.
            final(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() - final(b).n() <= k_bytes(2) + 2 * k_h3s(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_complete(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
        }
        self.tell_complete(now, r, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ghost v1 = self.view();
        if matches!(self.level, Level::Initial) {
            self.init_end = self.s.crypto_end(PacketKind::Initial, Tracked(b));
            self.init_rx = Ghost(self.s.view().conn);
            self.level = Level::OneRtt;
            proof {
                lemma_leave_initial(v1, self.view(), Level::OneRtt);
            }
        } else {
            self.level = Level::OneRtt;
            proof {
                lemma_level_up(v1, self.view());
            }
        }
    }
}

} // verus!
