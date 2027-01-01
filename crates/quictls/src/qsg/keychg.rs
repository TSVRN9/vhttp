//! RFC 9001 §4.1.3 at a key change (legacy `key_changes`, `unconsumed`, `key_events`): none of TLS's events are
//! applied if they give keys above a level with data TLS has not consumed.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use super::events::{lemma_only_push, lemma_only_refl, lemma_only_trans, tls_only};
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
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

use super::apply::*;
use super::cost::*;
use super::inv::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::glue::{Rand, TlsCall};
use byteq::budget::Budget;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::codes::PROTOCOL_VIOLATION;
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_on_peer_params;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, theorem_peer_tp_wf, SpecTp};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::spec_ms_to_us;
use quic::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use super::events::u_ev;
use tls::hs_exec::EV_CAP;
use super::tls_tp::TlsTp;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::lemma_told_kept;
#[cfg(verus_keep_ghost)]
use super::apply::lemma_fed_kept_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::lemma_rx_run_op;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::api::tls_events;
use tls::api_spec::SpecTls;
use tls::flight::{SpecTlsEvent, TlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::{spec_reader, spec_secrets_level};
#[cfg(verus_keep_ghost)]
use crate::glue::level_rank;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// Whether `ev` holds `Secrets { Handshake }`, and whether it holds `Complete`.
pub fn key_events(ev: &CapVec<TlsEvent>) -> (r: (bool, bool))
    requires
        ev.wf(),
    ensures
        r == v_spec_key_events(tls_events(ev@)),
{
    let mut hs = false;
    let mut done = false;
    let mut i: usize = 0;
    while i < ev.len()
        invariant
            ev.wf(),
            i <= ev@.len(),
            hs == exists|j: int| 0 <= j < i && #[trigger] spec_secrets_level(tls_events(ev@)[j], Level::Handshake),
            done == exists|j: int| #![trigger tls_events(ev@)[j]] 0 <= j < i && tls_events(ev@)[j] is Complete,
        decreases ev@.len() - i,
    {
        let ghost dv = tls_events(ev@);
        assert(dv[i as int] == ev@[i as int].deep_view());
        match ev.index(i) {
            TlsEvent::Secrets { level: Level::Handshake, .. } => hs = true,
            TlsEvent::Complete => done = true,
            _ => {},
        }
        i += 1;
        proof {
            let k = i - 1;
            if spec_secrets_level(dv[k], Level::Handshake) {
                assert(0 <= k < i && spec_secrets_level(dv[k], Level::Handshake));
            }
            if dv[k] is Complete {
                assert(0 <= k < i && dv[k] is Complete);
            }
        }
    }
    proof {
        assert(i == tls_events(ev@).len());
    }
    (hs, done)
}

/// A key change with nothing unread keeps the log's §4.1.3 clause.
pub proof fn lemma_log_key_change(log: Seq<TlsCall>, lower: Level)
    requires
        qsg_log_ok(log),
    ensures
        qsg_log_ok(log.push(TlsCall::KeyChange { lower, unread: 0 })),
{
    reveal(qsg_log_ok);
    let l2 = log.push(TlsCall::KeyChange { lower, unread: 0 });
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::Fed { level, current, .. }
        ==> level_rank(level) >= level_rank(current)) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::KeyChange { unread, .. }
        ==> unread == 0) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
}

/// Initial's data all consumed, on an open connection: its end is at the read offset, which is what TLS was handed.
pub proof fn lemma_consumed_initial(v: SpecQuicServer)
    requires
        qsg_batch_ok(v),
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        !v_tls_unconsumed(v, Level::Initial, PacketKind::Initial),
    ensures
        v.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v.h3s.conn.v_crypto_base_spec(PacketKind::Initial),
        v.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v.fed_i,
{
    reveal(qsg_fed_ok);
    let c = v.h3s.conn;
    let e = c.v_crypto_end_spec(PacketKind::Initial);
    if e > 0 {
        assert(c.v_crypto_received(PacketKind::Initial, (e - 1) as nat));
        if e - 1 >= v.fed_i {
            assert(v_past_received(c, PacketKind::Initial, v.v_fed_spec(Level::Initial)));
        }
    }
}

/// `close_unread`'s last step, `shut` from `v1` to `v2`, after what came before it (split from it).
proof fn lemma_unread_shut(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, m: int, ks: Seq<Seq<u8>>)
    requires
        kp_step(v0, v1),
        conn_cids_by(v0.h3s.conn, v1.h3s.conn, ks),
        v1.h3s.conn.v_crypto_kept_base(v0.h3s.conn),
        v_fed_kept(v1.h3s.conn, v0.h3s.conn),
        crate::api_spec::qs_tls::told_upto(v1, Level::Initial, Seq::empty(), m),
        // `shut`
        quic::conn::cids_kept(v1.h3s.conn, v2.h3s.conn),
        v2 == (SpecQuicServer { h3s: h3s_moved(v1.h3s, v2.h3s), ..v1 }),
        v2.h3s.conn.v_crypto_kept_base(v1.h3s.conn),
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        v2.h3s.conn.v_live(PacketKind::OneRtt) == v1.h3s.conn.v_live(PacketKind::OneRtt),
        v2.h3s.conn.v_out_log() == v1.h3s.conn.v_out_log(),
        v1.h3s.conn.v_phase_spec() is Open,
    ensures
        kp_step(v0, v2),
        conn_cids_by(v0.h3s.conn, v2.h3s.conn, ks),
        v2.h3s.conn.v_crypto_kept_base(v0.h3s.conn),
        v_fed_kept(v2.h3s.conn, v0.h3s.conn),
        crate::api_spec::qs_tls::told_upto(v2, Level::Initial, Seq::empty(), m),
{
    let (c0, c1, c2) = (v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    lemma_kp_same(v1, v2);
    lemma_kp_step_trans(v0, v1, v2);
    lemma_unfold_v_crypto_kept_base(c2, c1);
    lemma_unfold_v_crypto_kept_but(c2, c1, None);
    lemma_kept_told(c2, c1, None, 0);
    lemma_told_kept(v1, v2, Level::Initial, Seq::empty(), m);
    quic::api_spec::conn_vocab::trans::lemma_crypto_kept_base_trans(c2, c1, c0);
    super::events::lemma_fed_kept_trans(c2, c1, c0);
    lemma_cids_by_trans(c0, c1, c2, ks);
}

/// `c`'s PTO is of the max_ack_delay that the parameters `b` name (RFC 9000 §18.2).
pub open spec fn mad_of(c: SpecConn, b: Seq<u8>) -> bool {
    rfc_transport_params(b, true) matches Ok(t) ==> c.v_peer_mad_spec() == spec_ms_to_us(t.max_ack_delay)
}

/// A connection closed while TLS waits for the client's Finished owes nothing to TLS.
proof fn lemma_closed_known(c: SpecConn, o: SpecConn, t: SpecTls)
    requires
        !(c.v_phase_spec() is Open),
        c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
        !o.v_live(PacketKind::OneRtt),
        t.hs.phase is WaitFinished,
        !(t.wire.out is Alert),
        super::inv::tp_applied(c, t),
    ensures
        qsg_known_ok(c, t),
        qsg_done_ok(c, t),
{
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
}

/// No parameters that parse came: `tp_pending` is `tp_applied`.
proof fn lemma_unparsed(c: SpecConn, t: SpecTls, got: Option<Result<TransportParams, u64>>, dv: Seq<SpecTlsEvent>)
    requires
        super::inv::tp_pending(c, t, dv),
        tls::rfc8446_run::params_all(t.wire, dv),
        forall|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams ==> (got matches Some(r) && super::tls_tp::tp_parsed(
            r,
            dv[i]->PeerParams_0,
        )),
        (exists|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams) ==> !(got matches Some(Ok(_))),
    ensures
        super::inv::tp_applied(c, t),
{
    if exists|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams {
        let i = choose|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams;
        reveal(tls::rfc8446_run::params_all);
        assert(t.wire.peer_tp == Some(dv[i]->PeerParams_0));
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// RFC 9001 §4.1.3's unconsumed data at `l` (space `k`): TLS's reader, or bytes past what TLS was handed.
    fn unconsumed(&self, l: Level, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.s.wf(),
            self.tls.wf(),
            !(l is OneRtt),
            k == crate::glue::level_kind(l),
            old(b).n() >= k_h3s(),
        ensures
            r == v_tls_unconsumed(self.view(), l, k),
            old(b).n() - final(b).n() <= k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let e = self.s.crypto_end(k, Tracked(b));
        let f = match l {
            Level::Initial => self.fed_i,
            _ => self.fed_h,
        };
        proof {
            let c = self.view().h3s.conn;
            if e > f {
                assert(c.v_crypto_received(k, (e - 1) as nat));
            }
            if v_past_received(c, k, self.view().v_fed_spec(l)) {
                let p = choose|p: nat| p >= self.view().v_fed_spec(l) && #[trigger] c.v_crypto_received(k, p);
                assert(p < e);
            }
        }
        self.tls.pending(l) || e > f
    }

    /// The key change past `lower`, whose bytes TLS has all read, in the log.
    fn log_change(&mut self, lower: Level, Ghost(dv): Ghost<Seq<SpecTlsEvent>>)
        requires
            qsg_batch_ok(old(self).view()),
            crate::api_spec::qs_tls::told_at(old(self).view(), dv, 0),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { log: final(self).view().log, ..old(self).view() }),
            qsg_batch_ok(final(self).view()),
            crate::api_spec::qs_tls::told_at(final(self).view(), dv, 0),
            kp_step(old(self).view(), final(self).view()),
            tls_only(old(self).view().log, final(self).view().log),
            forall|t: SpecTls, x: Seq<SpecTlsEvent>| #[trigger]
                secrets_new(old(self).view().log, t, x) ==> secrets_new(final(self).view().log, t, x),
            log_no_secrets(old(self).view().log) ==> log_no_secrets(final(self).view().log),
    {
        let ghost va = self.view();
        let ghost e = TlsCall::KeyChange { lower, unread: 0 };
        self.log = Ghost(self.log@.push(e));
        proof {
            lemma_log_key_change(va.log, lower);
            lemma_new_data_push(va.log, va.tls, va.tls, e);
            crate::api_spec::qs_tls::lemma_told_change(va, self.view(), dv, 0, lower);
            lemma_kp_logged(va, self.view(), e);
            lemma_only_refl(va.log);
            lemma_only_push(va.log, va.log, e);
            lemma_other_kept(va.log, e, va.keys, va.tls.cfg, va.tls.tp);
            reveal(crate::api_spec::qs_keyed::wrote_ok);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
    //# After the handshake is confirmed (see Section 4.1.2 of [QUIC-TLS]),
    //# an endpoint MUST send any CONNECTION_CLOSE frames in a 1-RTT packet.
    /// `key_changes`' close on unread bytes: nothing of the batch `ev` is applied but the handshake's end (`done`), which
    /// comes first, so the Handshake keys are gone and the close goes out under the 1-RTT ones; and the client's
    /// parameters, if the batch brings them, which the connection keeps for the closing period's PTO (RFC 9000 §10.2).
    #[verifier::spinoff_prover]
    fn close_unread(&mut self, code: u64, done: bool, ev: &CapVec<TlsEvent>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            dv == tls_events(ev@),
            old(self).tls.ready(dv),
            tls::rfc8446_run::params_all(old(self).view().tls.wire, dv),
            // `events_ok`: the parameters come while TLS waits for the client's Finished.
            forall|k: int| 0 <= k < dv.len() && (#[trigger] dv[k]) is PeerParams ==> old(self).view().tls.hs.phase is WaitFinished,
            qsg_batch_ok(old(self).view()),
            crate::api_spec::qs_tls::told_at(old(self).view(), dv, 0),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            !(old(self).view().tls.wire.out is Alert),
            code <= 0x3fff_ffff_ffff_ffff,
            done == v_spec_key_events(dv).1,
            done ==> tp_known(old(self).view().h3s.conn) && installed(old(self).view().log, Level::OneRtt),
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, dv),
            old(self).view().tls.hs.phase is Complete ==> done || old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            done || old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            old(b).n() >= k_bytes(0) + (if done { k_bytes(2) } else { 2 * k_bytes(0) }),
        ensures
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_calls_ok(final(self).view()),
            crate::api_spec::qs_tls::told_at(final(self).view(), dv, 0),
            kp_step(old(self).view(), final(self).view()),
            final(self).view().h3s.conn.v_crypto_kept_base(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_phase_spec() is Closing,
            done ==> final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            old(b).n() - final(b).n() <= k_bytes(0) + (if done { k_bytes(2) } else { 2 * k_bytes(0) }),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0) + (if done { m_h3s_complete() } else { m_h3s_params() }),
            // The closing period is of the client's max_ack_delay (RFC 9000 §10.2), where the batch brings it.
            forall|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams && !old(self).view().h3s.conn.v_peer_tp_known_spec()
                ==> mad_of(final(self).view().h3s.conn, dv[i]->PeerParams_0),
    {
        hide(qsg_calls_ok);
        let ghost v0 = self.view();
        let ghost m = crate::api_spec::qs_tls::answers(v0.log).len() - dv.len();
        proof {
            lemma_kept_refl(v0.h3s.conn);
            lemma_kp_same(v0, v0);
        }
        if done {
            self.tell_complete(now, r, Tracked(b));
            proof {
                let j = choose|j: int| 0 <= j < dv.len() && #[trigger] dv[j] is Complete;
                assert(crate::api_spec::qs_tls::answers(v0.log)[m + j] == dv[j]);
                lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
                lemma_kp_same(v0, self.view());
                lemma_upto_kept(v0, self.view(), m);
                lemma_unfold_v_peer_tp_known_spec(self.view().h3s.conn);
            }
        }
        let ghost v1 = self.view();
        proof {
            lemma_kept_base_of(v1.h3s.conn, v0.h3s.conn);
        }
        self.close_told(code, done, ev, Ghost(dv), Ghost(v0), Ghost(m), Ghost(qs_rand_cids(qs_rand(*r))), now, Tracked(b));
    }

    /// `close_unread` past the handshake's end: from `v1`, which `v0` became by it, the parameters are kept and the
    /// connection closed.
    #[verifier::spinoff_prover]
    fn close_told(&mut self, code: u64, done: bool, ev: &CapVec<TlsEvent>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Ghost(v0): Ghost<SpecQuicServer>, Ghost(m): Ghost<int>, Ghost(ks): Ghost<Seq<Seq<u8>>>, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            dv == tls_events(ev@),
            old(self).tls.ready(dv),
            tls::rfc8446_run::params_all(old(self).view().tls.wire, dv),
            forall|k: int| 0 <= k < dv.len() && (#[trigger] dv[k]) is PeerParams ==> old(self).view().tls.hs.phase is WaitFinished,
            qsg_batch_ok(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open && !(old(self).view().tls.wire.out is Alert),
            code <= 0x3fff_ffff_ffff_ffff,
            old(self).view().tls.hs.phase is Complete ==> old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, dv),
            done ==> super::inv::tp_applied(old(self).view().h3s.conn, old(self).view().tls),
            // `lemma_unread_shut` of the steps so far
            kp_step(v0, old(self).view()),
            conn_cids_by(v0.h3s.conn, old(self).view().h3s.conn, ks),
            old(self).view().h3s.conn.v_crypto_kept_base(v0.h3s.conn),
            v_fed_kept(old(self).view().h3s.conn, v0.h3s.conn),
            crate::api_spec::qs_tls::told_upto(old(self).view(), Level::Initial, Seq::empty(), m),
            old(b).n() >= k_bytes(0) + (if done { 0 } else { 2 * k_bytes(0) }),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_calls_ok(final(self).view()),
            kp_step(v0, final(self).view()),
            conn_cids_by(v0.h3s.conn, final(self).view().h3s.conn, ks),
            final(self).view().h3s.conn.v_crypto_kept_base(v0.h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, v0.h3s.conn),
            crate::api_spec::qs_tls::told_upto(final(self).view(), Level::Initial, Seq::empty(), m),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt) == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            final(self).view().h3s.conn.v_phase_spec() is Closing,
            final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            !done ==> forall|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams && !old(self).view().h3s.conn.v_peer_tp_known_spec()
                ==> mad_of(final(self).view().h3s.conn, dv[i]->PeerParams_0),
            old(b).n() - final(b).n() <= k_bytes(0) + (if done { 0 } else { 2 * k_bytes(0) }),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0) + (if done { 0 } else { m_h3s_params() }),
    {
        hide(qsg_calls_ok);
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let mut open = true;
        if !done {
            open = self.keep_params(code, ev, Ghost(dv), now, Tracked(b));
            proof {
                lemma_unread_shut(v0, v1, self.view(), m, ks);
            }
        }
        let ghost v2 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        if open {
            self.shut(code, now, Tracked(b));
            proof {
                lemma_kept_base_of(self.view().h3s.conn, v2.h3s.conn);
                lemma_unread_shut(v0, v2, self.view(), m, ks);
            }
        }
    }

    /// The client's parameters, where the batch `ev` brings them, to a connection that closes over it for `code`: it closes
    /// with that code, and its closing period is of their max_ack_delay (RFC 9000 §10.2).
    #[verifier::spinoff_prover]
    fn keep_params(&mut self, code: u64, ev: &CapVec<TlsEvent>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>, now: u64,
        Tracked(b): Tracked<&mut Budget>) -> (open: bool)
        requires
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            dv == tls_events(ev@),
            old(self).tls.ready(dv),
            tls::rfc8446_run::params_all(old(self).view().tls.wire, dv),
            forall|k: int| 0 <= k < dv.len() && (#[trigger] dv[k]) is PeerParams ==> old(self).view().tls.hs.phase is WaitFinished,
            qsg_batch_ok(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open && !(old(self).view().tls.wire.out is Alert),
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, dv),
            code <= 0x3fff_ffff_ffff_ffff,
            old(b).n() >= 2 * k_bytes(0),
        ensures
            super::inv::tp_applied(final(self).view().h3s.conn, final(self).view().tls),
            open == (final(self).view().h3s.conn.v_phase_spec() is Open),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_batch_ok(final(self).view()),
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).view().h3s.conn.v_crypto_kept_base(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_live(PacketKind::OneRtt) == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            old(self).view().h3s.conn.now == final(self).view().h3s.conn.now,
            !(final(self).view().h3s.conn.v_phase_spec() is Open) ==> qsg_calls_ok(final(self).view())
                && final(self).view().h3s.conn.v_phase_spec() is Closing
                && final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            forall|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams && !old(self).view().h3s.conn.v_peer_tp_known_spec()
                ==> mad_of(final(self).view().h3s.conn, dv[i]->PeerParams_0),
            // Parameters that parse close it here.
            forall|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams && !old(self).view().h3s.conn.v_peer_tp_known_spec() && open
                ==> rfc_transport_params(dv[i]->PeerParams_0, true) is Err,
            old(b).n() - final(b).n() <= 2 * k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_params(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            lemma_kept_refl(c0);
            lemma_kept_base_of(c0, c0);
        }
        if TlsTp::<T>::find(ev, Tracked(b)).is_some() {
            if let Some(Ok(t)) = &self.tls.got {
                let ghost i = choose|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams;
                let ghost tp = dv[i]->PeerParams_0;
                proof {
                    theorem_peer_tp_wf(tp);
                    reveal(tls::rfc8446_run::params_all);
                    assert(v0.tls.wire.peer_tp == Some(tp));
                }
                self.s.on_peer_params(t, Some(code), now, Tracked(b));
                proof {
                    self.s.lemma_wf();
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
                    lemma_unfold_v_peer_tp_known_spec(c);
                    super::out::lemma_tp_taken(c, c0, v0.tls, tp, t@);
                    // TLS still waits for the Finished, so no ID is owed yet (`v_armed`).
                    reveal(quic::api_spec::conn_paths::v_armed);
                    assert(dv[i] is PeerParams);
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c0, quic::payload::PacketKind::OneRtt);
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c, quic::payload::PacketKind::OneRtt);
                    lemma_batch_kept_base(v0, self.view());
                    if !(c.v_phase_spec() is Open) {
                        lemma_closed_known(c, c0, v0.tls);
                    }
                }
                proof {
                    self.s.lemma_wf();
                    lemma_cost_floor(self.s.mem_len(), 0, 0);
                    lemma_h3s_cost_values();
                }
                let ph = self.s.phase(Tracked(b));
                return matches!(ph, Phase::Open);
            }
        }
        proof {
            lemma_unparsed(c0, v0.tls, self.tls.got, dv);
        }
        true
    }

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# When TLS
    //# provides keys for a higher encryption level, if there is data from
    //# a previous encryption level that TLS has not consumed, this MUST
    //# be treated as a connection error of type PROTOCOL_VIOLATION.
    // scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: the unread bytes came in such frames.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
    //# - Handshake messages MUST NOT span key changes.
    /// The pre-checks: none of `ev` is applied if TLS moves past a level with bytes unread there.
    #[verifier::spinoff_prover]
    pub(super) fn key_changes(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (ok:
        bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            old(self).tls.ready(tls_events(ev@)),
            tls::rfc8446_run::params_all(old(self).view().tls.wire, tls_events(ev@)),
            forall|k: int| 0 <= k < tls_events(ev@).len() && (#[trigger] tls_events(ev@)[k]) is PeerParams
                ==> old(self).view().tls.hs.phase is WaitFinished,
            qsg_batch_ok(old(self).view()),
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, tls_events(ev@)),
            crate::api_spec::qs_tls::told_at(old(self).view(), tls_events(ev@), 0),
            old(self).view().h3s.conn.v_phase_spec() is Open && !(old(self).view().tls.wire.out is Alert),
            v_spec_key_events(tls_events(ev@)).1 ==> tp_known(old(self).view().h3s.conn) && installed(old(self).view().log, Level::OneRtt),
            old(self).view().tls.hs.phase is Complete ==> v_spec_key_events(tls_events(ev@)).1
                || old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            v_spec_key_events(tls_events(ev@)).1 || old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            old(b).n() >= 2 * k_h3s() + k_bytes(0) + (if v_spec_key_events(tls_events(ev@)).1 { k_bytes(2) } else if v_spec_key_events(tls_events(ev@)).0 { 2 * k_bytes(0) } else { 0 }),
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
                log: final(self).view().log,
                ..old(self).view()
            }),
            qsg_batch_ok(final(self).view()),
            ok ==> final(self).s == old(self).s,
            !ok ==> final(self).view().log == old(self).view().log,
            !ok ==> qsg_calls_ok(final(self).view()),
            crate::api_spec::qs_tls::told_at(final(self).view(), tls_events(ev@), 0),
            // Nothing is installed yet, whatever the batch gives.
            kp_step(old(self).view(), final(self).view()),
            tls_only(old(self).view().log, final(self).view().log),
            forall|t: SpecTls, dv: Seq<SpecTlsEvent>| #[trigger]
                secrets_new(old(self).view().log, t, dv) ==> secrets_new(final(self).view().log, t, dv),
            log_no_secrets(old(self).view().log) ==> log_no_secrets(final(self).view().log),
            ok && (v_spec_key_events(tls_events(ev@)).0 || v_spec_key_events(tls_events(ev@)).1) ==> !v_tls_unconsumed(
                old(self).view(),
                Level::Initial,
                PacketKind::Initial,
            ),
            final(self).view().h3s.conn.v_crypto_kept_base(old(self).view().h3s.conn),
            ok ==> final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            !ok ==> !(final(self).view().h3s.conn.v_phase_spec() is Open),
            !ok && v_spec_key_events(tls_events(ev@)).1 ==> final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            // Acceptance (rule 5) and its converse (rule 6: RFC 9001 §4.1.3's MUST).
            !ok && old(self).view().h3s.conn.v_phase_spec() is Open ==> {
                &&& allowed_qs_key_changes_err(old(self).view(), tls_events(ev@))
                &&& final(self).view().h3s.conn.v_phase_spec() is Closing
                &&& final(self).view().h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            old(self).view().h3s.conn.v_phase_spec() is Open && allowed_qs_key_changes_err(old(self).view(), tls_events(ev@))
                ==> !ok,
            old(b).n() - final(b).n() <= 2 * k_h3s() + k_bytes(0) + (if v_spec_key_events(tls_events(ev@)).1 { k_bytes(2) } else if v_spec_key_events(tls_events(ev@)).0 { 2 * k_bytes(0) } else { 0 }),
            ok ==> old(b).n() - final(b).n() <= 2 * k_h3s() + k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0) + (if v_spec_key_events(tls_events(ev@)).1 { m_h3s_complete() } else if v_spec_key_events(tls_events(ev@)).0 { m_h3s_params() } else { 0 }),
            // The closing period is of the client's max_ack_delay (RFC 9000 §10.2), where the refused batch brings it.
            !ok ==> forall|i: int| 0 <= i < tls_events(ev@).len() && (#[trigger] tls_events(ev@)[i]) is PeerParams
                && !old(self).view().h3s.conn.v_peer_tp_known_spec() ==> mad_of(final(self).view().h3s.conn, tls_events(ev@)[i]->PeerParams_0),
            ok && sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        let (to_hs, done) = key_events(ev);
        if (to_hs || done) && self.unconsumed(Level::Initial, PacketKind::Initial, Tracked(b)) {
            self.close_unread(PROTOCOL_VIOLATION, done, ev, Ghost(tls_events(ev@)), now, r, Tracked(b));
            proof {
                lemma_only_refl(v0.log);
            }
            return false;
        }
        if done && self.unconsumed(Level::Handshake, PacketKind::Handshake, Tracked(b)) {
            self.close_unread(PROTOCOL_VIOLATION, done, ev, Ghost(tls_events(ev@)), now, r, Tracked(b));
            proof {
                lemma_only_refl(v0.log);
            }
            return false;
        }
        proof {
            lemma_kept_refl(v0.h3s.conn);
            lemma_kept_base_of(v0.h3s.conn, v0.h3s.conn);
            lemma_kp_same(v0, v0);
            lemma_only_refl(v0.log);
        }
        if to_hs || done {
            self.log_change(Level::Initial, Ghost(tls_events(ev@)));
            proof {
                lemma_kp_step_trans(v0, v0, self.view());
            }
        }
        if done {
            let ghost va = self.view();
            self.log_change(Level::Handshake, Ghost(tls_events(ev@)));
            proof {
                lemma_kp_step_trans(v0, va, self.view());
                lemma_only_trans(v0.log, va.log, self.view().log);
            }
        }
        true
    }
}

} // verus!
