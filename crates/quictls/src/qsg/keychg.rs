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
use quic::conn::{conn_cids_by, lemma_cids_by_trans};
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

/// `close_unread`'s two steps in one: from `v0` the handshake's end or nothing, to `v1`, and `shut` from there.
#[verifier::spinoff_prover]
proof fn lemma_unread_closed(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, dv: Seq<SpecTlsEvent>, m: int, ks: Seq<Seq<u8>>)
    requires
        m == crate::api_spec::qs_tls::answers(v0.log).len() - dv.len(),
        crate::api_spec::qs_tls::told_at(v0, dv, 0),
        crate::api_spec::qs_tls::told_upto(v1, Level::Initial, Seq::empty(), m),
        v1 == (SpecQuicServer { h3s: v1.h3s, ..v0 }),
        kp_step(v0, v1),
        v1.h3s.conn.v_crypto_kept(v0.h3s.conn),
        v_fed_kept(v1.h3s.conn, v0.h3s.conn),
        conn_cids_by(v0.h3s.conn, v1.h3s.conn, ks),
        quic::conn::cids_kept(v1.h3s.conn, v2.h3s.conn),
        v2 == (SpecQuicServer { h3s: v2.h3s, ..v1 }),
        v2.h3s.conn.v_crypto_kept(v1.h3s.conn),
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        v2.h3s.conn.v_live(PacketKind::OneRtt) == v1.h3s.conn.v_live(PacketKind::OneRtt),
        v2.h3s.conn.v_out_log() == v1.h3s.conn.v_out_log(),
        v1.h3s.conn.v_phase_spec() is Open,
        !(v2.h3s.conn.v_phase_spec() is Open),
    ensures
        kp_step(v0, v2),
        crate::api_spec::qs_tls::told_at(v2, dv, 0),
        v2.h3s.conn.v_crypto_kept(v0.h3s.conn),
        v_fed_kept(v2.h3s.conn, v0.h3s.conn),
        conn_cids_by(v0.h3s.conn, v2.h3s.conn, ks),
{
    let (c0, c1, c2) = (v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    lemma_kept_elim(c2, c1);
    lemma_kp_same(v1, v2);
    lemma_kp_step_trans(v0, v1, v2);
    lemma_upto_kept(v1, v2, m);
    quic::api_spec::conn_vocab::trans::lemma_crypto_kept_trans(c2, c1, c0);
    super::events::lemma_fed_kept_trans(c2, c1, c0);
    lemma_cids_by_trans(c0, c1, c2, ks);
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
    /// `key_changes`' close on unread bytes: nothing of the batch `dv` is applied but the handshake's end (`done`), which
    /// comes first, so the Handshake keys are gone and the close goes out under the 1-RTT ones.
    #[verifier::spinoff_prover]
    fn close_unread(&mut self, code: u64, done: bool, Ghost(dv): Ghost<Seq<SpecTlsEvent>>, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            crate::api_spec::qs_tls::told_at(old(self).view(), dv, 0),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            !(old(self).view().tls.wire.out is Alert),
            code <= 0x3fff_ffff_ffff_ffff,
            done == v_spec_key_events(dv).1,
            done ==> tp_known(old(self).view().h3s.conn) && installed(old(self).view().log, Level::OneRtt),
            old(self).view().tls.hs.phase is Complete ==> done || old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            done || old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            old(b).n() >= k_bytes(0) + (if done { k_bytes(2) } else { 0 }),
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
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_phase_spec() is Closing,
            final(self).view().h3s.conn.v_close_spec() == Some((false, code, Seq::<u8>::empty())),
            old(b).n() - final(b).n() <= k_bytes(0) + (if done { k_bytes(2) } else { 0 }),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0) + (if done { m_h3s_complete() } else { 0 }),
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
            }
        }
        let ghost v1 = self.view();
        self.shut(code, now, Tracked(b));
        proof {
            lemma_unread_closed(v0, v1, self.view(), dv, m, qs_rand_cids(qs_rand(*r)));
        }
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
            qsg_batch_ok(old(self).view()),
            crate::api_spec::qs_tls::told_at(old(self).view(), tls_events(ev@), 0),
            old(self).view().h3s.conn.v_phase_spec() is Open && !(old(self).view().tls.wire.out is Alert),
            v_spec_key_events(tls_events(ev@)).1 ==> tp_known(old(self).view().h3s.conn) && installed(old(self).view().log, Level::OneRtt),
            old(self).view().tls.hs.phase is Complete ==> v_spec_key_events(tls_events(ev@)).1
                || old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            v_spec_key_events(tls_events(ev@)).1 || old(self).view().h3s.conn.v_live(PacketKind::OneRtt) ==> old(self).view().tls.hs.phase is Complete,
            old(b).n() >= 2 * k_h3s() + k_bytes(0) + (if v_spec_key_events(tls_events(ev@)).1 { k_bytes(2) } else { 0 }),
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
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            !ok ==> !(final(self).view().h3s.conn.v_phase_spec() is Open),
            // Acceptance (rule 5) and its converse (rule 6: RFC 9001 §4.1.3's MUST).
            !ok && old(self).view().h3s.conn.v_phase_spec() is Open ==> {
                &&& allowed_qs_key_changes_err(old(self).view(), tls_events(ev@))
                &&& final(self).view().h3s.conn.v_phase_spec() is Closing
                &&& final(self).view().h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            old(self).view().h3s.conn.v_phase_spec() is Open && allowed_qs_key_changes_err(old(self).view(), tls_events(ev@))
                ==> !ok,
            old(b).n() - final(b).n() <= 2 * k_h3s() + k_bytes(0) + (if v_spec_key_events(tls_events(ev@)).1 { k_bytes(2) } else { 0 }),
            ok ==> old(b).n() - final(b).n() <= 2 * k_h3s() + k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0) + (if v_spec_key_events(tls_events(ev@)).1 { m_h3s_complete() } else { 0 }),
            ok && sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        let (to_hs, done) = key_events(ev);
        if (to_hs || done) && self.unconsumed(Level::Initial, PacketKind::Initial, Tracked(b)) {
            self.close_unread(PROTOCOL_VIOLATION, done, Ghost(tls_events(ev@)), now, r, Tracked(b));
            proof {
                lemma_only_refl(v0.log);
            }
            return false;
        }
        if done && self.unconsumed(Level::Handshake, PacketKind::Handshake, Tracked(b)) {
            self.close_unread(PROTOCOL_VIOLATION, done, Ghost(tls_events(ev@)), now, r, Tracked(b));
            proof {
                lemma_only_refl(v0.log);
            }
            return false;
        }
        proof {
            lemma_kept_refl(v0.h3s.conn);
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
