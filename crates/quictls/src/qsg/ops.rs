//! `QuicServerG`'s calls that are one `H3ServerApi` call and the key sync (each with `QuicServerApi`'s signature and
//! ensures): `transmit` (and the protection under the held keys), `on_timeout`, `send_response`, `send_body`,
//! `poll_cid_updates`, `on_reset_candidate`, `next_timeout`, `has_backlog`.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi, KeyPhaseApi};
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;

use super::cost::*;
#[cfg(verus_keep_ghost)]
use super::receive::x_aead;
use super::inv::*;
use super::steps::*;
#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use h3::codes::H3_NO_ERROR;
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
use quic::datagram::{OutDatagram, PathId, MAX_DATAGRAM};
use quic::path::{HELD_OPS, MAX_PATHS};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::qs_paths;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
use quic::aead::KeyPair;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_next_req, h3s_req_due, h3s_start_ok, lemma_due_step, lemma_pump_rests};
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::protect::*;
use quic::route::CidUpdate;
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;

verus! {

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// After an `H3ServerApi` call that kept the CRYPTO state: the glue's invariant back, the key slots synced.
    #[verifier::spinoff_prover]
    fn settle_keys(&mut self, Ghost(v0): Ghost<SpecQuicServer>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            qsg_conn_ok(v0),
            qsg_rest(old(self).view()),
            old(self).view() == (SpecQuicServer { h3s: old(self).view().h3s, kp: old(self).view().kp, ..v0 }),
            old(self).view().h3s.conn.v_crypto_kept(v0.h3s.conn),
            tp_kept(old(self).view().h3s.conn, v0.h3s.conn),
            opt_kp_wf(old(self).kp),
            kp_pre(SpecQuicServer { kp: old(self).view().kp, ..v0 }),
            old(b).n() >= 4 * k_h3s(),
        ensures
            final(self).wf(),
            final(self).s == old(self).s,
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys,
                kp: kp_synced(final(self).view().keys, old(self).view().kp),
                sec: sec_synced(final(self).view().keys, old(self).view().sec),
                ..old(self).view()
            }),
            old(self).view().kp == v0.kp ==> qs_h3s_only(v0, final(self).view()),
            keys_synced(final(self).view()),
            old(b).n() - final(b).n() <= 4 * k_h3s(),
    {
        proof {
            self.s.lemma_wf();
            lemma_conn_ok_kept(SpecQuicServer { kp: self.view().kp, ..v0 }, self.view());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
        }
        let ghost v1 = self.view();
        self.sync_keys(Tracked(b));
        proof {
            self.s.lemma_wf();
            let u = SpecQuicServer { kp: v1.kp, ..v0 };
            lemma_kp_same(u, v1);
            lemma_kp_step_trans(u, v1, self.view());
            lemma_kp_step_pre(u, self.view());
            lemma_kp_inv_of(self.view());
        }
    }

    /// `d` protected under the keys and key phase held (`rfc_protect_datagram_kp`, `H3sKpApi::protect_kp`) into a
    /// `CapVec` reserved for a whole datagram.
    fn protect_copy(&mut self, d: &OutDatagram, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<u8>)
        requires
            out_datagram_len(d@) <= MAX_DATAGRAM,
            d@.packets.len() <= PKTS_MAX,
            forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
            old(self).s.wf(),
            opt_kp_wf(old(self).kp),
            old(b).n() >= x_protect_copy(),
        ensures
            out.wf(),
            out@ == rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).0,
            out@.len() <= out_datagram_len(d@),
            opt_kp_wf(final(self).kp),
            *final(self) == (QuicServerG { kp: final(self).kp, ..*old(self) }),
            final(self).view() == (SpecQuicServer {
                kp: rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).1,
                ..old(self).view()
            }),
            old(b).n() - final(b).n() <= x_protect_copy(),
    {
        // The buffer's slot writes (ruling R8).
        let mut out: CapVec<u8> = CapVec::with_slots_b(MAX_DATAGRAM, Tracked(b));
        proof {
            lemma_protect_le(d@);
        }
        S::protect_kp(d, &self.keys, &mut self.kp, &mut out, Tracked(b));
        proof {
            assert(self.keys.deep_view() == old(self).view().keys);
            assert(out@ =~= rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).0);
            lemma_protect_kp_len(d@, old(self).view().keys, old(self).view().kp);
        }
        out
    }

    /// The key update when due and permitted (RFC 9001 §6.1, §6.5; `qs_initiate`).
    #[verifier::spinoff_prover]
    fn initiate_kp(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).s.mem_len()) + x_kp_keys() + quic::api::cost::x_conn(0) + x_adv(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(final(self).kp),
            kp_ok(final(self).view()),
            qsg_core_ok(final(self).view()),
            final(self).view() == qs_initiate(old(self).view(), now),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).s.mem_len()) + x_kp_keys() + quic::api::cost::x_conn(0)
                + x_adv(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            assert(kp_ok(v0));
        }
        let (confirmed, acked, pto) = self.s.kp_inputs(Tracked(b));
        let p0 = self.kp_phase();
        let mut nn = self.next_pair(Tracked(b));
        match self.kp.take() {
            Some(mut k) => {
                let ghost k0 = k.view();
                proof {
                    assert(hp_same(k0.next, nn@));
                }
                let did = k.initiate(&nn, confirmed, acked, now, pto, Tracked(b));
                proof {
                    quic::key_phase::KeyPhase::lemma_wf(&k);
                    assert(did == (ku_due(k0) && qs_may(v0, k0, now)));
                }
                self.kp = Some(k);
            },
            None => {},
        }
        wipe_pair(&mut nn, Tracked(b));
        assert(nn@.rx.key == zeroed(16) && nn@.tx.key == zeroed(16));
        self.advance_sec(p0, Ghost(v0.kp), Tracked(b));
        proof {
            let v = self.view();
            if v0.kp is Some {
                assert(v.kp == qs_initiate(v0, now).kp);
            }
            assert(v =~= qs_initiate(v0, now));
            if v0.kp is Some {
                assert(kp_shifted(v0.kp, v.kp, qs_nn(v0)));
            }
            lemma_moved_ok(v0, v, qs_nn(v0));
        }
    }

    /// `transmit` up to the poll: the key update when due, then AEAD_LIMIT_REACHED when due.
    #[verifier::spinoff_prover]
    fn pre_transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_pre(),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            stash_wf(final(self).stash),
            opt_kp_wf(final(self).kp),
            qsg_conn_ok(final(self).view()),
            qsg_rest(final(self).view()),
            kp_pre(final(self).view()),
            tx_pre(old(self).view(), final(self).view(), now),
            old(b).n() - final(b).n() <= x_pre(),
    {
        proof {
            self.s.lemma_wf();
            lemma_dgram_le(self.s.mem_len());
        }
        self.initiate_kp(now, Tracked(b));
        let ghost v1 = self.view();
        self.aead_close(now, Tracked(b));
        proof {
            self.s.lemma_wf();
            super::pump::lemma_held_fed(self.view().h3s.conn, v1.h3s.conn);
            super::pipe::lemma_ev_fed(self.view().h3s.conn, v1.h3s.conn);
            super::pipe::lemma_ev_due(v1.h3s, self.view().h3s, 0);
            reveal(tx_pre);
        }
    }

    /// `transmit` past `H3ServerApi::transmit`: the datagram protected under the keys and key phase held, then the
    /// key sync (`qs_tx_kp`).
    #[verifier::spinoff_prover]
    fn seal(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            opt_kp_wf(old(self).kp),
            qsg_conn_ok(old(self).view()),
            qsg_rest(old(self).view()),
            kp_pre(old(self).view()),
            old(b).n() >= x_seal(),
        ensures
            final(self).wf(),
            r.1.wf(),
            qs_tx_kp(old(self).view(), now, final(self).view(), r.0, r.1@),
            old(b).n() - final(b).n() <= x_seal(),
    {
        hide(rfc_protect_datagram_kp);
        let ghost m = self.view();
        proof {
            self.s.lemma_wf();
            lemma_dgram_le(self.s.mem_len());
        }
        let dg = self.s.transmit(now, Tracked(b));
        let ghost mm = self.view();
        let ghost dv = quic::h3_server_api::h3s_out_view(dg);
        proof {
            lemma_transmit_facts(m.h3s, mm.h3s, now, dv);
            lemma_unfold_v_events_spec(mm.h3s.conn);
            lemma_unfold_v_events_spec(m.h3s.conn);
            lemma_rest_kept(m, mm);
            self.s.lemma_wf();
        }
        let (r, out) = match dg {
            Some(d) => {
                let out = self.protect_copy(&d, Tracked(b));
                proof {
                    lemma_protect_keeps(d@, m.keys, m.kp);
                }
                let path = d.path;
                d.free(Tracked(b));
                (Some(path), out)
            },
            None => {
                tick(Tracked(b), 1);
                (None, CapVec::empty())
            },
        };
        let ghost v1 = self.view();
        proof {
            if let Some(k) = &self.kp {
                k.lemma_wf();
            }
            let u = SpecQuicServer { kp: v1.kp, ..m };
            assert(kp_pre(u));
        }
        self.settle_keys(Ghost(m), Tracked(b));
        proof {
            let v = self.view();
            assert(v.h3s == v1.h3s);
            if r is None {
                assert(out@ =~= Seq::<u8>::empty());
            }
            reveal(qs_tx_kp);
            assert(qs_tx_kp(m, now, v, r, out@));
        }
        (r, out)
    }

    /// `transmit` within its parts' charges.
    #[verifier::spinoff_prover]
    fn transmit_run(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_pre() + x_seal(),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            old(b).n() - final(b).n() <= x_pre() + x_seal(),
    {
        hide(qsg_conn_ok);
        hide(kp_pre);
        hide(qsg_inv);
        hide(x_seal);
        hide(x_pre);
        let ghost v0 = self.view();
        self.pre_transmit(now, Tracked(b));
        let ghost m = self.view();
        let (r, out) = self.seal(now, Tracked(b));
        proof {
            lemma_transmit_composes(v0, now, m, self.view(), r, out@);
        }
        (r, out)
    }

    /// The next datagram, protected under the keys and key phase held (`rfc_protect_datagram_kp`), copied into its
    /// `CapVec`.
    #[verifier::spinoff_prover]
    pub fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_tx(old(self).mem_len()),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            old(b).n() - final(b).n() <= x_qs_tx(old(self).mem_len()),
    {
        hide(qsg_inv);
        hide(x_seal);
        hide(x_pre);
        proof {
            self.s.lemma_wf();
            lemma_ledger_transmit(self.s.mem_len(), self.mem_len());
        }
        self.transmit_run(now, Tracked(b))
    }

    #[verifier::spinoff_prover]
    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_call(old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            timeout_step(old(self).view(), now, rand@, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_call(old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_timeout(self.s.mem_len(), self.mem_len());
        }
        let ev = self.s.on_timeout(now, rand, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_timeout_kept(v0.h3s, self.view().h3s, now, rand@, Seq::empty(), ev@);
            let m = choose|m: SpecH3Server|
                #[trigger] conn_step_on_timeout(v0.h3s.conn, m.conn, now, rand@) && h3s_conn_only(v0.h3s, m)
                    && h3s_start_ok(m, self.view().h3s) && h3s_step_pump(m, self.view().h3s, Seq::empty(), ev@);
            lemma_pump_rests(m, self.view().h3s, Seq::empty(), ev@);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        let ghost v1 = self.view();
        match self.kp.take() {
            Some(mut k) => {
                let ghost k0 = k.view();
                proof {
                    k.lemma_wf();
                }
                k.on_timeout(now, Tracked(b));
                proof {
                    k.lemma_wf();
                    lemma_kp_timeout_next(k0, k.view(), now);
                }
                self.kp = Some(k);
            },
            None => {},
        }
        proof {
            self.s.lemma_wf();
            let v = self.view();
            assert(qs_kp_timeout(v0, v, now));
            assert(kp_pre(v));
            lemma_kp_inv_of(v);
            lemma_timeout_composes(v0, now, rand@, v, ev@);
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
            lemma_rest_kept(v0, self.view());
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
            lemma_rest_kept(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_send_body_composes(v0, id, data@, fin, self.view(), res.1@, res.0);
        }
        res
    }

    /// GOAWAY (RFC 9114 §5.2), through `H3ServerApi::shutdown`: a started h3's client is told that no further request is
    /// accepted. Before h3 starts there is nothing to send it on.
    #[verifier::spinoff_prover]
    pub fn goaway(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() == 0,
            qs_goaway_step(old(self).view(), final(self).view(), ev@),
            old(self).view().h3s.started ==> qs_told(final(self).view()),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_body(0, self.s.mem_len(), self.mem_len());
        }
        let ev = self.s.shutdown(Tracked(b));
        proof {
            lemma_shutdown_kept(v0.h3s, self.view().h3s, Seq::empty(), ev@);
            lemma_rest_kept(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
        }
        ev
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# An endpoint that completes a
    //# graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
    //# the connection.
    /// The server's own end of the connection: CONNECTION_CLOSE with H3_NO_ERROR (RFC 9114 §5.2, §8.1).
    #[verifier::spinoff_prover]
    pub fn end(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_end_step(old(self).view(), final(self).view(), now),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_end(self.s.mem_len(), self.mem_len());
        }
        let e: [u8; 0] = [];
        self.s.close(H3_NO_ERROR, true, &e, now, Tracked(b));
        proof {
            assert(e@ =~= Seq::<u8>::empty());
            let c = self.view().h3s.conn;
            lemma_keeps_later_crypto_kept(c, v0.h3s.conn);
            lemma_keeps_later_live_drained(c, v0.h3s.conn);
            lemma_kept_elim(c, v0.h3s.conn);
            lemma_tp_kept_of(c, v0.h3s.conn);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
        }
    }

    #[verifier::spinoff_prover]
    pub fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_copy(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            final(self).wf(),
            out.wf(),
            qs_poll_cids_step(old(self).view(), final(self).view(), out@),
            old(b).n() - final(b).n() <= x_qs_copy(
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
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
            lemma_tp_kept_same(self.view().h3s.conn, v0.h3s.conn);
            lemma_unfold_v_events_spec(self.view().h3s.conn);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            lemma_rest_kept(v0, self.view());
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
            old(b).n() >= x_qs_call(old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), ev@),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_call(old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_reset(self.s.mem_len(), self.mem_len());
        }
        self.s.on_reset_candidate(tail, now, Tracked(b));
        let ghost m = self.view().h3s;
        proof {
            lemma_unfold_v_events_spec(m.conn);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            lemma_due_step(v0.h3s, m, 0);
            self.s.lemma_wf();
            lemma_pump_le(0, self.s.mem_len());
        }
        let ev = self.s.pump(Tracked(b));
        proof {
            self.s.lemma_wf();
            crate::told::lemma_told_conn(v0.h3s, m);
            crate::told::lemma_told_pump(m, self.view().h3s, Seq::empty(), ev@);
            crate::told::lemma_told_trans(v0.h3s, m, self.view().h3s);
            lemma_pump_kept(m, self.view().h3s, Seq::empty(), ev@);
            lemma_pump_rests(m, self.view().h3s, Seq::empty(), ev@);
            lemma_tp_kept_of(m.conn, v0.h3s.conn);
            lemma_crypto_kept_trans(self.view().h3s.conn, m.conn, v0.h3s.conn);
            assert(v_drained_kept(self.view().h3s.conn, v0.h3s.conn));
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            crate::told::lemma_told_of(v0, self.view());
            crate::talked::lemma_quiet_pump(v0.h3s, m, self.view().h3s, ev@);
            crate::cids::lemma_reset_ended(v0.h3s.conn, m, self.view().h3s, ev@);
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
            qs_next_timeout_kp(self.view(), r),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_next_timeout(self.s.mem_len(), self.mem_len());
        }
        let a = self.s.next_timeout(Tracked(b));
        let ph = self.s.phase(Tracked(b));
        let r = if matches!(ph, Phase::Closed) {
            a
        } else {
            let d = match &self.kp {
                Some(k) => {
                    proof {
                        k.lemma_wf();
                    }
                    k.deadline(Tracked(b))
                },
                None => None,
            };
            match (a, d) {
                (Some(x), Some(y)) => Some(if x <= y {
                    x
                } else {
                    y
                }),
                (None, _) => d,
                (_, None) => a,
            }
        };
        proof {
            lemma_next_timeout_kp(self.view(), a, r);
        }
        r
    }

    /// Which of the first `MAX_PATHS` path IDs the connection or the stash holds.
    pub fn paths_held(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [bool; MAX_PATHS])
        requires
            self.wf(),
            old(b).n() >= HELD_OPS,
        ensures
            forall|p: PathId| p < MAX_PATHS ==> r@[p as int] == #[trigger] qs_paths(self.view()).contains(p),
            old(b).n() - final(b).n() <= HELD_OPS,
    {
        proof {
            quic::api_spec::conn_paths::lemma_conn_paths(self.view().v_conn_spec());
        }
        let mut r = self.s.paths_held(Tracked(b));
        if let Some((_, p)) = &self.stash {
            if *p < MAX_PATHS as u64 {
                r[*p as usize] = true;
            }
        }
        r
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

    /// Whether h3 has started, so that `goaway` can tell the client.
    #[verifier::spinoff_prover]
    pub fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().h3s.started,
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.h3_started(Tracked(b))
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
            r matches Some(p) ==> h3s_next_req(self.view().h3s, p.0),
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
            lemma_unfold_v_events_spec(c2);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            if v0.h3s.conn.v_phase_spec() is Closed {
                assert(quic::recv_stream::event_views(c2.v_events_spec()) =~= Seq::empty());
            } else {
                lemma_rest_kept(v0, self.view());
            }
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(qs_ensures_retire_closed(v0, self.view()));
            assert(self.view().h3s.conn.paths == v0.h3s.conn.paths);
        }
    }

    /// The glue's own `drop_empty` (its connection and h3 hold nothing to free), TLS's (`c_tls_drop`, a constant), then
    /// the stash, charged by the bytes it may hold (at most `QS_STASH_MAX` bytes), as the glue charges its queue (ruling QSG-R4).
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
            quic::h3s_held::lemma_held_values();
            tls::api::lemma_tls_cost_values();
        }
        // The packet keys and 1-RTT secrets go zeroed (RFC 8446 §6, tr-43); the key phase zeroes its own (`KeyPhase`'s Drop).
        let mut g = self;
        forget_pair(&mut g.keys[0], Tracked(b));
        forget_pair(&mut g.keys[1], Tracked(b));
        forget_pair(&mut g.keys[2], Tracked(b));
        forget_sec(&mut g.sec, Tracked(b));
        let QuicServerG { s, tls, .. } = g;
        s.drop_empty(Tracked(b));
        tls.drop_empty(Tracked(b));
        // The stash (at most `QS_STASH_MAX` bytes) drops at the end of this fn.
        tick(Tracked(b), crate::api_spec::qs_step::QS_STASH_MAX as u64 + 1);
    }
}

} // verus!
