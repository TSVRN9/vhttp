//! TLS's events applied in order (legacy `apply_b`'s loop), one event per method, each carrying `apply_inv` from the
//! state `s` the batch started from to its next index, or stopping with `apply_stop`: closed for a refusal
//! `v_apply_refusal` names on `s`.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::apply::*;
use super::cost::*;
use super::inv::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::server::Rand;
use byteq::budget::Budget;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::codes::{INTERNAL_ERROR, TRANSPORT_PARAMETER_ERROR};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::api::tls_events;
use tls::flight::{SpecTlsEvent, TlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::{spec_send_level, spec_secrets_level};

verus! {

/// One event's charge, less its bytes: at most `on_complete`'s.
pub open spec fn u_ev() -> nat {
    k_bytes(2) + 2 * k_h3s()
}

/// The bytes a `Send` event carries.
pub open spec fn send_len(e: SpecTlsEvent) -> nat {
    match e {
        SpecTlsEvent::Send { data, .. } => data.len(),
        _ => 0,
    }
}

pub open spec fn no_pp_before(dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams)
}

/// What the batch needs of TLS (`theorem_event_discipline`): no 1-RTT `Send`, and one `PeerParams` at most, from a
/// call that left the ClientHello phases while the peer's parameters were unknown.
pub open spec fn events_ok(s: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
    &&& forall|k: int| 0 <= k < dv.len() ==> !spec_send_level(#[trigger] dv[k], Level::OneRtt)
    &&& forall|k: int|
        0 <= k < dv.len() && #[trigger] dv[k] is PeerParams ==> !s.h3s.conn.v_peer_tp_known_spec()
            && s.tls.hs.phase is WaitFinished
    &&& forall|k: int, j: int|
        0 <= k < dv.len() && 0 <= j < dv.len() && #[trigger] dv[k] is PeerParams && #[trigger] dv[j] is PeerParams
            ==> k == j
}

/// The connection facts `v_apply_refusal` reads, carried from `s`: the client's Source Connection ID and the peer's
/// parameters, while 1-RTT is not complete.
pub open spec fn ids_kept(c: SpecConn, o: SpecConn) -> bool {
    &&& c.v_client_scid_spec() == o.v_client_scid_spec()
    &&& c.v_peer_tp_known_spec() == o.v_peer_tp_known_spec()
    &&& c.v_streams_known_spec() == o.v_streams_known_spec()
}

/// The batch from `s` applied up to index `i`.
#[verifier::opaque]
pub open spec fn apply_inv(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    let c = v.h3s.conn;
    let o = s.h3s.conn;
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: v.h3s,
        keys: v.keys,
        level: v.level,
        init_end: v.init_end,
        init_rx: v.init_rx,
        ..s
    })
    &&& c.v_phase_spec() is Open
    &&& v_fed_kept(c, o)
    &&& c.v_out_log() == o.v_out_log()
    &&& (v_spec_key_events(dv).0 || v_spec_key_events(dv).1) ==> c.v_crypto_end_spec(PacketKind::Initial)
        <= c.v_crypto_base_spec(PacketKind::Initial) && c.v_crypto_end_spec(PacketKind::Initial) <= v.fed_i
    &&& no_pp_before(dv, i) ==> (c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec())
    &&& no_pp_before(dv, i) && !c.v_live(PacketKind::OneRtt) ==> ids_kept(c, o)
    &&& !c.v_live(PacketKind::OneRtt) && !no_pp_before(dv, i) ==> c.v_peer_tp_known_spec()
        && c.v_streams_known_spec()
}

/// The batch from `s` stopped: closed for a refusal it names.
pub open spec fn apply_stop(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
    let c = v.h3s.conn;
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: v.h3s,
        keys: v.keys,
        level: v.level,
        init_end: v.init_end,
        init_rx: v.init_rx,
        ..s
    })
    &&& v_fed_kept(c, s.h3s.conn)
    &&& c.v_out_log() == s.h3s.conn.v_out_log()
    &&& c.v_phase_spec() is Closing
    &&& c.v_close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty() && v_apply_refusal(s, dv, code)
}

/// `v_fed_kept` composes.
pub proof fn lemma_fed_kept_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        v_fed_kept(c, b),
        v_fed_kept(b, a),
    ensures
        v_fed_kept(c, a),
{
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= a.v_crypto_held(k) by {
        assert(b.v_crypto_held(k) <= a.v_crypto_held(k));
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= a.v_crypto_load(k) by {
        assert(b.v_crypto_load(k) <= a.v_crypto_load(k));
    }
    if c.v_phase_spec() is Open {
        assert forall|k: PacketKind| #[trigger] v_crypto_drained(a, k) implies v_crypto_drained(c, k) by {
            assert(v_crypto_drained(b, k));
        }
    }
}

/// `v_hs_known_same` opened to the facts `ids_kept` reads.
pub proof fn lemma_hs_known_ids(c: SpecConn, o: SpecConn)
    requires
        c.v_hs_known_same(o),
    ensures
        ids_kept(c, o),
{
    lemma_unfold_v_hs_known_same(c, o);
    lemma_unfold_v_client_scid_spec(c);
    lemma_unfold_v_client_scid_spec(o);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_streams_known_spec(c);
    lemma_unfold_v_streams_known_spec(o);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    /// `Send` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_send(&mut self, l: Level, data: &Vec<u8>, Ghost(s): Ghost<SpecQuicServer>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == (SpecTlsEvent::Send { level: l, data: data@ }),
            !(l is OneRtt),
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev() + 0x10_0000 * send_len(dv[i]),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            apply_inv(s, final(self).view(), dv, i + 1),
            old(b).n() - final(b).n() <= u_ev() + 0x10_0000 * send_len(dv[i]),
    {
        let ghost v0 = self.view();
        proof {
            reveal(apply_inv);
            lemma_h3s_cost_values();
        }
        self.on_send(l, data, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            let c0 = v0.h3s.conn;
            self.s.lemma_wf();
            lemma_kept_elim(c, c0);
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            lemma_hs_known_ids(c, c0);
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            reveal(apply_inv);
        }
    }

    /// `Secrets` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_secrets(&mut self, l: Level, client: &[u8; 32], server: &[u8; 32], Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == (SpecTlsEvent::Secrets { level: l, client: client@, server: server@ }),
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            apply_inv(s, final(self).view(), dv, i + 1),
            old(b).n() - final(b).n() <= u_ev(),
    {
        proof {
            reveal(apply_inv);
            if l is Handshake {
                assert(spec_secrets_level(dv[i], Level::Handshake));
                assert(v_spec_key_events(dv).0);
            }
        }
        self.on_secrets(l, client, server, Tracked(b));
        proof {
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            reveal(apply_inv);
        }
    }

    /// `PeerParams` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_params(&mut self, tp: &Vec<u8>, now: u64, Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == SpecTlsEvent::PeerParams(tp@),
            events_ok(s, dv),
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            ok ==> apply_inv(s, final(self).view(), dv, i + 1),
            !ok ==> apply_stop(s, final(self).view(), dv),
            old(b).n() - final(b).n() <= u_ev(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            reveal(apply_inv);
            lemma_h3s_cost_values();
            self.s.lemma_wf();
            assert forall|j: int| 0 <= j < i implies !(#[trigger] dv[j] is PeerParams) by {
                if dv[j] is PeerParams {
                    assert(dv[i] is PeerParams);
                }
            }
            assert(no_pp_before(dv, i));
            assert(dv[i] is PeerParams);
            assert(!c0.v_peer_tp_known_spec());
            // Open and not known: not complete (`conn_inv`), so the identities are `s`'s.
            assert(!c0.v_live(PacketKind::OneRtt));
            assert(ids_kept(c0, s.h3s.conn));
        }
        let ok = self.on_params(tp, now, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            self.s.lemma_wf();
            lemma_base_elim(c, c0);
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            assert(!no_pp_before(dv, i + 1)) by {
                assert(0 <= i < i + 1 && dv[i] is PeerParams);
            }
            if !ok {
                lemma_unfold_v_client_scid_spec(c0);
                lemma_unfold_v_client_scid_spec(s.h3s.conn);
                assert(v_tp_refusal(c0, tp@) == v_tp_refusal(s.h3s.conn, tp@));
                assert(0 <= i < dv.len() && dv[i] is PeerParams && v_tp_refusal(s.h3s.conn, dv[i]->PeerParams_0));
                assert(v_apply_refusal(s, dv, TRANSPORT_PARAMETER_ERROR));
            }
            reveal(apply_inv);
        }
        ok
    }

    /// `Complete` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_complete(&mut self, now: u64, r: &Rand, Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] is Complete,
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            ok ==> apply_inv(s, final(self).view(), dv, i + 1),
            !ok ==> apply_stop(s, final(self).view(), dv),
            old(b).n() - final(b).n() <= u_ev(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            reveal(apply_inv);
            self.s.lemma_wf();
            assert(v_spec_key_events(dv).1);
        }
        let ok = self.on_complete(now, r, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            self.s.lemma_wf();
            lemma_kept_elim(c, c0);
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            if !ok {
                // Not complete and lacking the parameters: no `PeerParams` came before, so the facts are `s`'s.
                assert(no_pp_before(dv, i));
                assert(ids_kept(c0, s.h3s.conn));
                assert(v_complete_refusal(s.h3s.conn));
                assert(0 <= i < dv.len() && dv[i] is Complete && (forall|j: int| 0 <= j < i ==> !(dv[j] is PeerParams))
                    && v_complete_refusal(s.h3s.conn));
                assert(v_apply_refusal(s, dv, INTERNAL_ERROR));
            }
            reveal(apply_inv);
        }
        ok
    }
}

} // verus!
