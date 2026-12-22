//! `QuicServerG`'s calls that are one `H3ServerApi` call and the key sync (each with `QuicServerApi`'s signature and
//! ensures): `transmit` (and the protection under the held keys), `on_timeout`, `send_response`, `send_body`,
//! `poll_cid_updates`, `on_reset_candidate`, `next_timeout`, `has_backlog`.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
use super::inv::*;
use super::steps::*;
#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use crate::compose::*;
use byteq::budget::{tick, Budget};
use h3::message::Response;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_droppable;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_crypto_kept_trans;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::{lemma_keeps_later_crypto_kept, lemma_keeps_later_live_drained, lemma_keeps_later_refl};
#[cfg(verus_keep_ghost)]
use quic::conn::v_rec_measure;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::next_timeout_ok;
use quic::conn::{B_PUMP, RAND_LEN};
use quic::datagram::{OutDatagram, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
use quic::aead::KeyPair;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_req_due;
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::protect::*;
use quic::protect_b::protect_datagram_b;
use quic::route::CidUpdate;
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;

verus! {

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    /// After an `H3ServerApi` call that kept the CRYPTO state: the glue's invariant back, the key slots synced.
    #[verifier::spinoff_prover]
    fn settle_keys(&mut self, Ghost(v0): Ghost<SpecQuicServer>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            old(self).stash matches Some((v, _)) ==> v.wf(),
            qsg_conn_ok(v0),
            old(self).view() == (SpecQuicServer { h3s: old(self).view().h3s, ..v0 }),
            old(self).view().h3s.conn.v_crypto_kept(v0.h3s.conn),
            old(b).n() >= 4 * k_h3s(),
        ensures
            final(self).wf(),
            final(self).s == old(self).s,
            final(self).view() == (SpecQuicServer { keys: final(self).view().keys, ..old(self).view() }),
            qs_h3s_only(v0, final(self).view()),
            keys_synced(final(self).view()),
            old(b).n() - final(b).n() <= 4 * k_h3s(),
    {
        proof {
            self.s.lemma_wf();
            lemma_conn_ok_kept(v0, self.view());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        self.sync_keys(Tracked(b));
    }

    /// `d` protected under `keys` (`rfc_protect_datagram`, `protect_datagram_b`) into a `CapVec` reserved for a whole
    /// datagram.
    fn protect_copy(d: &OutDatagram, keys: &[Option<KeyPair>; 3], Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<u8>)
        requires
            out_datagram_len(d@) <= MAX_DATAGRAM,
            forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
            old(b).n() >= x_protect_copy(),
        ensures
            out.wf(),
            out@ == rfc_protect_datagram(d@, keys.deep_view()),
            out@.len() <= out_datagram_len(d@),
            old(b).n() - final(b).n() <= x_protect_copy(),
    {
        // The buffer's slot writes (ruling R8).
        tick(Tracked(b), (MAX_DATAGRAM + 1) as u64);
        let mut out: CapVec<u8> = CapVec::new(MAX_DATAGRAM);
        proof {
            lemma_protect_le(d@);
        }
        protect_datagram_b(d, keys, &mut out, Tracked(b));
        assert(out@ =~= rfc_protect_datagram(d@, keys.deep_view()));
        out
    }

    /// The next datagram, protected under the keys held before the sync (`rfc_protect_datagram`), copied into its
    /// `CapVec`.
    #[verifier::spinoff_prover]
    pub fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            old(b).n() - final(b).n() <= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_transmit(self.s.mem_len(), self.mem_len());
        }
        let dg = self.s.transmit(now, Tracked(b));
        let ghost dv = quic::h3_server_api::h3s_out_view(dg);
        proof {
            lemma_transmit_facts(v0.h3s, self.view().h3s, now, dv);
        }
        let (r, out) = match dg {
            Some(d) => {
                let out = Self::protect_copy(&d, &self.keys, Tracked(b));
                (Some(d.path), out)
            },
            None => {
                tick(Tracked(b), 1);
                (None, CapVec::new(0))
            },
        };
        let ghost v1 = self.view();
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(self.view().h3s == v1.h3s);
            if r is None {
                assert(out@ =~= Seq::<u8>::empty());
            }
            assert(qs_ensures_transmit(v0, self.view(), now, Seq::empty(), out@, r));
            lemma_transmit_composes(v0, now, self.view(), dv, r, out@);
        }
        (r, out)
    }

    #[verifier::spinoff_prover]
    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            timeout_step(old(self).view(), now, rand@, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_timeout(qs_events(v0), self.s.mem_len(), self.mem_len());
        }
        let ev = self.s.on_timeout(now, rand, Tracked(b));
        proof {
            lemma_timeout_kept(v0.h3s, self.view().h3s, now, rand@, Seq::empty(), ev@);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_timeout_composes(v0, now, rand@, self.view(), ev@);
        }
        ev
    }

    #[verifier::spinoff_prover]
    pub fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_respond(resp@, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            respond_step(old(self).view(), id, resp@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_send_err(old(self).view(), id, resp@, fin, e),
            old(b).n() - final(b).n() <= x_qs_respond(resp@, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_respond(resp@, self.s.mem_len(), self.mem_len());
        }
        let res = self.s.send_response(id, resp, fin, Tracked(b));
        proof {
            lemma_respond_kept(v0.h3s, self.view().h3s, id, resp@, fin, Seq::empty(), res.1@, res.0);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_respond_composes(v0, id, resp@, fin, self.view(), res.1@, res.0);
        }
        res
    }

    #[verifier::spinoff_prover]
    pub fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(data@.len() as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            send_body_step(old(self).view(), id, data@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_body_err(old(self).view(), id, data@, e),
            old(b).n() - final(b).n() <= x_qs_body(data@.len() as nat, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_body(data@.len() as nat, self.s.mem_len(), self.mem_len());
        }
        let res = self.s.send_body(id, data, fin, Tracked(b));
        proof {
            lemma_body_kept(v0.h3s, self.view().h3s, id, data@, fin, Seq::empty(), res.1@, res.0);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_send_body_composes(v0, id, data@, fin, self.view(), res.1@, res.0);
        }
        res
    }

    #[verifier::spinoff_prover]
    pub fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            final(self).wf(),
            out.wf(),
            qs_poll_cids_step(old(self).view(), final(self).view(), out@),
            old(b).n() - final(b).n() <= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_cids(v0.v_conn_spec().v_updates_spec().len(), self.s.mem_len(), self.mem_len());
        }
        let out = self.s.poll_cid_updates(Tracked(b));
        proof {
            lemma_keeps_later_crypto_kept(self.view().h3s.conn, v0.h3s.conn);
            lemma_keeps_later_live_drained(self.view().h3s.conn, v0.h3s.conn);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(qs_ensures_poll_cid_updates(v0, self.view(), Seq::empty(), out@));
        }
        out
    }

    #[verifier::spinoff_prover]
    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], now: u64, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), ev@),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_reset(qs_events(v0), self.s.mem_len(), self.mem_len());
        }
        self.s.on_reset_candidate(tail, now, Tracked(b));
        let ghost m = self.view().h3s;
        proof {
            lemma_unfold_v_events_spec(m.conn);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            assert(h3s_pending_events(m) == h3s_pending_events(v0.h3s));
            self.s.lemma_wf();
            lemma_pump_le(qs_events(v0), self.s.mem_len());
        }
        let ev = self.s.pump(Tracked(b));
        proof {
            lemma_pump_kept(m, self.view().h3s, Seq::empty(), ev@);
            lemma_crypto_kept_trans(self.view().h3s.conn, m.conn, v0.h3s.conn);
            assert(v_drained_kept(self.view().h3s.conn, v0.h3s.conn));
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(qs_ensures_on_reset_candidate(v0, self.view(), tail@, now, Seq::empty(), ev@));
            assert(conn_step_on_reset_candidate(v0.h3s.conn, m.conn, tail@, now) && h3s_conn_only(v0.h3s, m)
                && h3s_step_pump(m, self.view().h3s, Seq::empty(), ev@));
            reveal(qs_reset_step);
        }
        ev
    }

    pub fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            next_timeout_ok(self.view().v_conn_spec(), r),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.next_timeout(Tracked(b))
    }

    /// N3: nothing backlogged and the connection `conn_droppable`.
    pub fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (!self.view().v_has_backlog_spec() && conn_droppable(self.view().v_conn_spec())),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        // Cheaper than `has_backlog`: a droppable connection is Closed, so only the recovery's backlog and h3's tables
        // can remain (`v_has_backlog_spec`); three getters in all.
        if !self.s.conn_droppable(Tracked(b)) {
            return false;
        }
        if self.s.has_backlog(Tracked(b)) {
            return false;
        }
        self.s.h3_droppable(Tracked(b))
    }

    /// N1: the connection's phase is Closed.
    pub fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        let ph = self.s.phase(Tracked(b));
        matches!(ph, Phase::Closed)
    }

    /// N2: 1-RTT keys are live.
    pub fn is_established(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.is_live(PacketKind::OneRtt, Tracked(b))
    }

    /// D13's backlog: the connection's (`H3ServerApi::has_backlog`), or, while open, unread CRYPTO bytes at a level at
    /// or above TLS's.
    #[verifier::spinoff_prover]
    pub fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_has_backlog_spec() || h3s_req_due(self.view().h3s)),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        if self.s.has_backlog(Tracked(b)) {
            return true;
        }
        let ph = self.s.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            // Ruling QSG-R3: h3's tables drain once the connection has left Open.
            return !self.s.h3_droppable(Tracked(b));
        }
        let r = (matches!(self.level, Level::Initial) && self.s.crypto_unread(PacketKind::Initial, Tracked(b)) > 0)
            || (!matches!(self.level, Level::OneRtt) && self.s.crypto_unread(PacketKind::Handshake, Tracked(b)) > 0)
            || self.s.crypto_unread(PacketKind::OneRtt, Tracked(b)) > 0;
        r
    }

    /// C34 (ruling COORD-R6): the glue's held request of least stream ID, when one is due.
    pub fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &h3::head::SecRequest)>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            (r is Some) == h3s_req_due(self.view().h3s),
            r matches Some(p) ==> self.view().h3s.held.contains_key(p.0) && self.view().h3s.held[p.0] == p.1@
                && p.1.wf(),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.next_request(Tracked(b))
    }

    /// A Closed connection's CRYPTO stores and its Initial and Handshake send contexts to their teardown slots
    /// (`crypto_drop`, then `discard_closed`), then the key sync. A no-op on the connection unless Closed.
    #[verifier::spinoff_prover]
    pub fn retire(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_call(old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_retire_step(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_qs_call(old(self).mem_len()),
    {
        let ghost v0 = self.view();
        let ghost b0 = b.n();
        proof {
            self.s.lemma_wf();
            lemma_ledger_retire(self.mem_len());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        if matches!(ph, Phase::Closed) {
            proof {
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.crypto_drop(Tracked(b));
            let ghost c1 = self.s.view().conn;
            proof {
                self.s.lemma_wf();
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.discard_closed(Tracked(b));
            proof {
                lemma_crypto_kept_trans(self.s.view().conn, c1, v0.h3s.conn);
                quic::conn::lemma_cids_by_trans(v0.h3s.conn, c1, self.s.view().conn, Seq::empty());
            }
        } else {
            proof {
                lemma_keeps_later_refl(v0.h3s.conn);
                lemma_keeps_later_crypto_kept(v0.h3s.conn, v0.h3s.conn);
            }
        }
        let ghost c2 = self.s.view().conn;
        proof {
            lemma_kept_elim(c2, v0.h3s.conn);
            reveal(quic::conn::conn_rec_kept);
            assert(v_rec_measure(c2) <= v_rec_measure(v0.h3s.conn));
            assert(c2.v_rx_measure() <= v0.h3s.conn.v_rx_measure());
            assert(c2.v_phase_spec() == v0.h3s.conn.v_phase_spec());
            assert(self.s.view().h3 == v0.h3s.h3);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(qs_ensures_retire_closed(v0, self.view()));
            assert(self.view().h3s.conn.paths == v0.h3s.conn.paths);
        }
    }

    /// The glue's own `drop_empty` (its connection and h3 hold nothing to free), TLS's (`c_tls_drop`, a constant), then
    /// the stash, charged by the bytes it may hold (one UDP payload), as the glue charges its queue (ruling QSG-R4).
    pub fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            !self.view().v_has_backlog_spec(),
            quic::api::conn::conn_droppable(self.view().v_conn_spec()),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
            quic::h3_server_api::lemma_h3s_cost_values();
            tls::api::lemma_tls_cost_values();
        }
        let QuicServerG { s, tls, .. } = self;
        s.drop_empty(Tracked(b));
        tls.drop_empty(Tracked(b));
        // The stash (one UDP payload) drops at the end of this fn.
        tick(Tracked(b), quic::aead::MAX_UDP_PAYLOAD as u64 + 1);
    }
}

} // verus!
