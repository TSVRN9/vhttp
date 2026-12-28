//! `settle` (legacy `QuicServer::settle`): h3's pump, a connection no longer Open has its CRYPTO bytes dropped
//! (`crypto_drop`), and the key slots synced. The last step of `receive`, `accept` and `pump_backlog`.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;

use super::cost::*;
use super::inv::*;
use super::steps::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use byteq::budget::Budget;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_crypto_kept_trans;
use quic::h3s_event::AppEvent;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_pump};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_start_ok;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_step_crypto_drop;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// `settle`'s charge: the pump at its load, the phase getter, `crypto_drop`, and the sync.
pub open spec fn x_settle(load: nat) -> nat {
    pump_cap(load) + k_h3s() + (0x10_0000 * (quic::conn::B_PUMP as nat + 1) + k_h3s()) + 4 * k_h3s()
}

/// `settle`'s pump and `crypto_drop` take no CRYPTO frame in.
proof fn lemma_settle_frames(v0: SpecQuicServer, v1: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        exists|m: SpecH3Server| #[trigger] h3s_step_pump(v0.h3s, m, Seq::empty(), ev) && h3s_start_ok(v0.h3s, m) && (v1.h3s == m
            || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, v1.h3s.conn) && h3s_conn_only(m, v1.h3s)),
    ensures
        v1.h3s.conn.v_frames_same(v0.h3s.conn),
        v1.h3s.conn.v_pns_keyed(v0.h3s.conn),
        v1.h3s.conn.v_live(PacketKind::Initial) ==> v0.h3s.conn.v_live(PacketKind::Initial),
        v1.h3s.conn.rx_log == v0.h3s.conn.rx_log,
        v1.h3s.conn.hs.local_tp == v0.h3s.conn.hs.local_tp,
        quic::conn::conn_close_kept(v0.h3s.conn, v1.h3s.conn),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(v0.h3s, m, Seq::empty(), ev) && h3s_start_ok(v0.h3s, m) && (v1.h3s
        == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, v1.h3s.conn) && h3s_conn_only(m, v1.h3s));
    reveal(h3s_step_pump);
    lemma_kept_elim(m.conn, v0.h3s.conn);
    if v1.h3s != m {
        lemma_kept_elim(v1.h3s.conn, m.conn);
        super::events::lemma_frames_same_trans(v1.h3s.conn, m.conn, v0.h3s.conn);
    }
}

/// The pump `v0` to `v1`, and `crypto_drop` to `v2` of a connection that is over.
proof fn lemma_h3_on_settled(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qsg_core_ok(v0),
        qsg_core_ok(v1),
        h3s_step_pump(v0.h3s, v1.h3s, Seq::empty(), ev),
        h3s_start_ok(v0.h3s, v1.h3s),
        v1.tls == v0.tls,
        v1.h3s.conn.v_phase_spec() is Open ==> v0.h3s.conn.v_phase_spec() is Open,
        v2 == v1 || !(v1.h3s.conn.v_phase_spec() is Open) && !(v2.h3s.conn.v_phase_spec() is Open),
    ensures
        h3_on(v2),
{
    assert(v0.h3s.started ==> v1.h3s.started) by { crate::told::lemma_told_pump(v0.h3s, v1.h3s, Seq::empty(), ev) }
    lemma_pump_kept(v0.h3s, v1.h3s, Seq::empty(), ev);
    lemma_h3_on_pumped(v0, v1);
    reveal(h3_on);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// `settle`'s connection half: the pump, then `crypto_drop` unless open.
    #[verifier::spinoff_prover]
    fn settle_conn(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            ended_ok(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= x_settle(qs_events(old(self).view())),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            ev.wf(),
            ev@.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
            ev.cap() <= quic::h3_server_api::h3s_pump_ev_cap(),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..old(self).view() }),
            qsg_conn_ok(final(self).view()),
            h3_on(final(self).view()),
            quic::h3s_event::app_grew(Seq::empty(), ev@),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            final(self).view().h3s.conn.v_crypto_backlog() <= old(self).view().h3s.conn.v_crypto_backlog(),
            final(self).view().h3s.conn.v_rx_measure() <= old(self).view().h3s.conn.v_rx_measure(),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> old(self).view().h3s.conn.v_phase_spec() is Open,
            exists|m: SpecH3Server| #[trigger] h3s_step_pump(old(self).view().h3s, m, Seq::empty(), ev@)
                && h3s_start_ok(old(self).view().h3s, m) && (final(self).view().h3s == m || !(m.conn.v_phase_spec() is Open)
                && conn_step_crypto_drop(m.conn, final(self).view().h3s.conn) && h3s_conn_only(m, final(self).view().h3s)),
            old(b).n() - final(b).n() <= x_settle(qs_events(old(self).view())) - 4 * k_h3s(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump() + m_h3s_small(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_pump_le(qs_events(v0), self.s.mem_len());
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v0.h3s.conn);
        }
        let ev = self.s.pump(Tracked(b));
        let ghost v1 = self.view();
        proof {
            lemma_pump_kept(v0.h3s, v1.h3s, Seq::empty(), ev@);
            self.s.lemma_wf();
            lemma_core_kept(v0, v1);
            lemma_kept_elim(v1.h3s.conn, v0.h3s.conn);
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            proof {
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.crypto_drop(Tracked(b));
            proof {
                let v2 = self.view();
                self.s.lemma_wf();
                lemma_crypto_kept_trans(v2.h3s.conn, v1.h3s.conn, v0.h3s.conn);
                lemma_core_kept(v0, v2);
            }
        }
        let ghost v2 = self.view();
        proof {
            lemma_h3_on_settled(v0, v1, v2, ev@);
            assert(h3s_step_pump(v0.h3s, v1.h3s, Seq::empty(), ev@));
            self.s.lemma_wf();
            lemma_settle_held(v2.h3s.conn, v0.h3s.conn);
            assert(ended_ok(v2)) by {
                lemma_kept_elim(v2.h3s.conn, v0.h3s.conn);
                reveal(ended_ok);
            }
            lemma_kept_backlog(v2.h3s.conn, v0.h3s.conn);
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        ev
    }

    #[verifier::spinoff_prover]
    pub(super) fn settle(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            qsg_core_ok(old(self).view()),
            ended_ok(old(self).view()),
            old(self).view().keys.len() == 3,
            opt_kp_wf(old(self).kp),
            kp_pre(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= x_settle(qs_events(old(self).view())),
        ensures
            final(self).wf(),
            ev.wf(),
            ev@.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
            ev.cap() <= quic::h3_server_api::h3s_pump_ev_cap(),
            qs_ensures_settle(old(self).view(), final(self).view(), Seq::empty(), ev@),
            kp_step(old(self).view(), final(self).view()),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec, ..old(self).view() }),
            old(b).n() - final(b).n() <= x_settle(qs_events(old(self).view())),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump() + m_h3s_small(),
    {
        let ghost v0 = self.view();
        let ev = self.settle_conn(Tracked(b));
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        self.sync_keys(Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_settle_frames(v0, v1, ev@);
            lemma_kp_same(v0, v1);
            lemma_kp_step_trans(v0, v1, self.view());
            lemma_kp_step_pre(v0, self.view());
            lemma_kp_inv_of(self.view());
            lemma_ended_same(self.view(), v1);
            lemma_told_all(v1, self.view());
            lemma_h3_on_kept(v1, self.view());
        }
        ev
    }
}

} // verus!
