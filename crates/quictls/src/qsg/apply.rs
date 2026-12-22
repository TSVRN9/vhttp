//! TLS's events applied to the connection (legacy `QuicServer::apply_b` and its handlers): `Send` to the CRYPTO
//! stream, `Secrets` to the key slots, `PeerParams` to the connection, `Complete` to the handshake's end; and `shut`,
//! the glue's transport close. Each over `H3ServerApi`, carrying
//! `qsg_batch_ok`.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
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
use super::kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::{h3s_moved, qs_rand_cids};

use super::cost::*;
use super::feed::kind;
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
use tls::server::spec_rank;

verus! {

/// A glue call with `d` bytes at the glue's largest size.
pub open spec fn k_bytes(d: nat) -> nat {
    0x10_0000 * (d + 1) + k_h3s()
}

/// A step that keeps the CRYPTO state, does not reopen, keeps every drained level and the STREAM measure keeps the
/// fed bound (`v_fed_kept`).
pub proof fn lemma_fed_kept_of(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
    ensures
        v_fed_kept(c, o),
{
    lemma_kept_elim(c, o);
    reveal(conn_rec_kept);
}

/// `lemma_fed_kept_of` from a CRYPTO write's frame (`v_crypto_kept_sent`).
pub proof fn lemma_fed_kept_sent(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_sent(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
    ensures
        v_fed_kept(c, o),
{
    lemma_sent_elim(c, o);
    reveal(conn_rec_kept);
}

/// `lemma_fed_kept_of` from `v_crypto_kept_base`.
pub proof fn lemma_fed_kept_base(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_base(o),
        c.v_rx_measure() <= o.v_rx_measure(),
        v_drained_kept(c, o),
        conn_rec_kept(o, c),
        c.streams.events == o.streams.events,
        quic::api_spec::conn_paths::conn_paths_kept(o, c),
    ensures
        v_fed_kept(c, o),
{
    lemma_base_elim(c, o);
    reveal(conn_rec_kept);
}

/// What `shut` reads of `conn_step_close` with an empty reason.
pub proof fn lemma_close_step(o: SpecConn, c: SpecConn, code: u64, now: u64)
    requires
        conn_step_close(o, c, code, false, Seq::empty(), now),
    ensures
        c.v_crypto_kept(o),
        v_fed_kept(c, o),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        o.v_phase_spec() is Open ==> c.v_phase_spec() is Closing && c.v_close_spec() == Some(
            (false, code, Seq::<u8>::empty()),
        ),
        !(o.v_phase_spec() is Open) ==> c.v_phase_spec() == o.v_phase_spec() && c.v_close_spec() == o.v_close_spec(),
        !(c.v_phase_spec() is Open),
{
    lemma_keeps_later_crypto_kept(c, o);
    lemma_keeps_later_live_drained(c, o);
    lemma_unfold_v_keeps_later(c, o);
    assert(reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_events_spec(o);
    lemma_fed_kept_of(c, o);
    lemma_kept_elim(c, o);
}

/// The packet keys of TLS's secrets.
fn pair_b(client: &[u8; 32], server: &[u8; 32], Tracked(b): Tracked<&mut Budget>) -> (r: KeyPair)
    requires
        old(b).n() >= 2 * x_packet_keys(),
    ensures
        r@ == pair_of_sec((client@, server@)),
        old(b).n() - final(b).n() <= 2 * x_packet_keys(),
{
    proof {
        reveal(pair_of_sec);
    }
    key_pair_b(client, server, Tracked(b))
}

/// `on_secrets` on the key phase: level `l`'s keys are those of TLS's secrets `x`.
#[verifier::spinoff_prover]
proof fn lemma_secrets_ok(v0: SpecQuicServer, v: SpecQuicServer, l: Level, x: (Seq<u8>, Seq<u8>))
    requires
        kp_ok(v0),
        v0.h3s.conn.v_phase_spec() is Open,
        v.tls == v0.tls,
        v.h3s == v0.h3s,
        v.failed_lh == v0.failed_lh,
        match l {
            Level::Initial => false,
            Level::Handshake => v.tls.wire.hs == Some(x) && v.keys[1] == Some(pair_of_sec(x)) && v.keys[2] == v0.keys[2]
                && v.kp == v0.kp && v.sec == v0.sec,
            Level::OneRtt => v.tls.wire.ap == Some(x) && v.keys[1] == v0.keys[1] && if v0.kp is None {
                &&& v.keys[2] == Some(pair_of_sec(x))
                &&& v.sec == Some(sec_next(x))
                &&& v.kp == Some(kp_at_install(pair_of_sec(x), sec_next(x)))
            } else {
                v.keys[2] == v0.keys[2] && v.kp == v0.kp && v.sec == v0.sec
            },
        },
    ensures
        kp_step(v0, v),
{
    if l is Handshake {
        lemma_slots_hs(v0, v, x);
    } else if v0.kp is None {
        reveal(keys_of_sec);
        lemma_slots_ap(v0, v, x);
        lemma_hist_init(pair_of_sec(x), keys_of_sec(sec_next(x), pair_of_sec(x)));
        lemma_logged_none(v.h3s.conn.v_out_log(), v.kp);
    } else {
        lemma_kp_same(v0, v);
    }
}

/// `crypto_write` on the open `o` queued `data` at the live level `k`, and nothing anywhere else.
pub open spec fn written_by(c: SpecConn, o: SpecConn, k: PacketKind, data: Seq<u8>) -> bool {
    &&& o.v_live(k) ==> c.v_crypto_written_spec(k) == o.v_crypto_written_spec(k) + data
    &&& forall|j: PacketKind| j != k ==> #[trigger] c.v_crypto_written_spec(j) == o.v_crypto_written_spec(j)
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The glue's transport close: `code`, no reason (RFC 9000 §10.2).
    #[verifier::spinoff_prover]
    pub(super) fn shut(&mut self, code: u64, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            code <= 0x3fff_ffff_ffff_ffff,
            // TLS's own code, if it ended the handshake.
            if old(self).view().h3s.conn.v_phase_spec() is Open {
                old(self).view().tls.wire.out matches tls::rfc8446::SpecHsOut::Alert(e) ==> code == v_report_code(e)
            } else {
                alert_closed(old(self).view().h3s.conn, old(self).view().tls.wire)
            },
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
            qsg_core_ok(final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.v_phase_spec() is Closing
                && final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            !(final(self).view().h3s.conn.v_phase_spec() is Open),
            old(b).n() - final(b).n() <= k_bytes(0),
    {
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
        }
    }

    /// `Send`: TLS's bytes for `l` to that level's CRYPTO stream.
    #[verifier::spinoff_prover]
    pub(super) fn on_send(&mut self, l: Level, data: &Vec<u8>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            !(l is OneRtt),
            // The bytes are TLS's next at `l`, whose level is live, so none is dropped (out.rs).
            old(self).view().h3s.conn.v_phase_spec() is Open && old(self).view().h3s.conn.v_live(level_kind(l)),
            super::out::out_prefix(
                old(self).view().h3s.conn.v_tls_out().wrote(level_kind(l), data@),
                tls_out_of(old(self).view().tls.wire),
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
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) == old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            final(self).view().h3s.conn.v_hs_known_same(old(self).view().h3s.conn),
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
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
        }
        self.s.crypto_write(kind(l), data.as_slice(), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_fed_kept_sent(self.view().h3s.conn, v0.h3s.conn);
            reveal(super::out::qsg_out_ok);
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
    {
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
                self.s.on_peer_params(t, now, Tracked(b));
                proof {
                    self.s.lemma_wf();
                    lemma_cost_floor(self.s.mem_len(), 0, 0);
                }
                let ph = self.s.phase(Tracked(b));
                proof {
                    let c = self.view().h3s.conn;
                    lemma_fed_kept_base(c, c0);
                    lemma_base_elim(c, c0);
                    super::out::lemma_tp_taken(c, c0, v0.tls, tp, t@);
                    lemma_batch_kept_base(v0, self.view());
                }
                matches!(ph, Phase::Open)
            },
        }
    }

    /// The 1-RTT keys `kp` and the key phase installed with them, which stay the installed pair (RFC 9001 §6).
    #[verifier::spinoff_prover]
    fn install_ap(&mut self, kp: &KeyPair, client: &[u8; 32], server: &[u8; 32], Tracked(b): Tracked<&mut Budget>)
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
            final(self).view().keys[0] == old(self).view().keys[0],
            final(self).view().keys[1] == old(self).view().keys[1],
            old(self).view().kp is Some ==> final(self).view() == old(self).view(),
            old(self).view().kp is None ==> {
                &&& final(self).view().keys[2] == Some(kp@)
                &&& final(self).view().sec == Some(sec_next((client@, server@)))
                &&& final(self).view().kp == Some(kp_at_install(kp@, sec_next((client@, server@))))
            },
            old(b).n() - final(b).n() <= x_kp_keys(),
    {
        if self.kp.is_none() {
            let (mut sn, mut next) = derive_next(client, server, kp, Tracked(b));
            self.keys[2] = Some(*kp);
            self.sec = Some(sn);
            self.kp = Some(<KeyPhase as KeyPhaseApi>::new(*kp, next));
            wipe32(&mut sn.0);
            wipe32(&mut sn.1);
            next.wipe();
            assert(sn.0@ == zeroed(32) && sn.1@ == zeroed(32) && next@.rx.key == zeroed(16));
        }
        proof {
            assert(self.keys.deep_view()[0] == self.keys@[0].deep_view());
            assert(self.keys.deep_view()[1] == self.keys@[1].deep_view());
            assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
            assert(old(self).view().keys[0] == old(self).keys@[0].deep_view());
            assert(old(self).view().keys[1] == old(self).keys@[1].deep_view());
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
            // the secrets on TLS's record
            !(l is Initial),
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
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            !(l is Handshake) ==> final(self).view().level == old(self).view().level,
            l is Handshake ==> final(self).view().level is Handshake,
            !(l is OneRtt) ==> final(self).view().keys[2] == old(self).view().keys[2],
            old(b).n() - final(b).n() <= k_h3s() + 2 * x_packet_keys() + x_kp_keys(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let mut kp = pair_b(client, server, Tracked(b));
        match l {
            Level::Initial => self.keys[0] = Some(kp),
            Level::Handshake => {
                self.to_handshake(Tracked(b));
                self.keys[1] = Some(kp);
            },
            Level::OneRtt => self.install_ap(&kp, client, server, Tracked(b)),
        }
        // the slots hold the keys now
        kp.wipe();
        assert(kp@.rx.key == zeroed(16) && kp@.tx.key == zeroed(16));
        proof {
            assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
            assert(v0.keys[2] == old(self).keys@[2].deep_view());
            let v = self.view();
            if kp_ok(v0) {
                assert(self.keys.deep_view()[1] == self.keys@[1].deep_view());
                assert(v0.keys[1] == old(self).keys@[1].deep_view());
                lemma_secrets_ok(v0, v, l, (client@, server@));
            }
        }
    }

    /// TLS receives at Handshake: leaving Initial, `init_end` and `init_rx` record what the connection received there.
    #[verifier::spinoff_prover]
    fn to_handshake(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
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

    /// `Complete`: the handshake's end (`h3`, the only ALPN TLS negotiates). The connection holds the client's transport
    /// parameters and its streams (`qsg_known_ok`), so it does not close here.
    #[verifier::spinoff_prover]
    pub(super) fn on_complete(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            old(self).view().level is Initial ==> old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                <= old(self).view().h3s.conn.v_crypto_base_spec(PacketKind::Initial)
                && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= old(self).view().fed_i,
            old(self).view().h3s.conn.v_phase_spec() is Open,
            tp_known(old(self).view().h3s.conn),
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
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial) == old(self).view().h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            final(self).view().level is OneRtt && final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            // No stop: `v_complete_close_ok`'s two refusals need another ALPN or missing parameters.
            final(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() - final(b).n() <= k_bytes(2) + 2 * k_h3s(),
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
            lemma_fed_kept_of(self.view().h3s.conn, v0.h3s.conn);
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
            lemma_batch_kept(v0, self.view());
            crate::cids::lemma_cids_by_rand(v0.h3s.conn, self.view().h3s.conn, r.complete@, qs_rand(*r));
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
