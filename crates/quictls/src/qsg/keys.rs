//! The key sync after every `H3ServerApi` call (legacy `forget_failed` and `sync_keys`): a slot whose space the
//! connection has discarded is emptied, and a connection that closed before completion forgets its 1-RTT keys.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;

use super::inv::*;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_held::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_kp::{kp_synced, sec_synced};
use super::*;
use byteq::budget::Budget;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;

verus! {

/// The sync's four getters.
pub open spec fn x_sync(n: nat) -> nat {
    4 * x_h3s_call(n)
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
    //# Thus, a client MUST discard Initial keys when it first sends a
    //# Handshake packet and a server MUST discard Initial keys when it first
    //# successfully processes a Handshake packet.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
    //# An endpoint MUST discard its Handshake keys when the TLS handshake is
    //# confirmed (Section 4.1.2).
    /// Empties each key slot whose space the connection has discarded, and the 1-RTT slot of a connection that is
    /// neither complete nor open. §4.9.1: that no Initial packet follows the first Handshake packet
    /// processed is the connection's (`initial_ended`).
    #[verifier::spinoff_prover]
    pub fn sync_keys(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            old(self).view().keys.len() == 3,
            old(b).n() >= x_sync(old(self).s.mem_len()),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys,
                kp: kp_synced(final(self).view().keys, old(self).view().kp),
                sec: sec_synced(final(self).view().keys, old(self).view().sec),
                ..old(self).view()
            }),
            kp_step(old(self).view(), final(self).view()),
            qsg_keys_ok(final(self).view()),
            forall|i: int| 0 <= i < 3 ==> #[trigger] final(self).view().keys[i] == old(self).view().keys[i]
                || final(self).view().keys[i] is None,
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt) || old(self).view().h3s.conn.v_phase_spec() is Open
                ==> final(self).view().keys[2] == old(self).view().keys[2],
            old(b).n() - final(b).n() <= x_sync(old(self).s.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        let ghost k0 = self.keys.deep_view();
        let live1 = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        let ph = self.s.phase(Tracked(b));
        if !live1 && !matches!(ph, Phase::Open) {
            forget_pair(&mut self.keys[2]);
        }
        if !self.s.is_live(PacketKind::Initial, Tracked(b)) {
            forget_pair(&mut self.keys[0]);
        }
        if !self.s.is_live(PacketKind::Handshake, Tracked(b)) {
            forget_pair(&mut self.keys[1]);
        }
        // RFC 8446 §6, RFC 9001 §6: the key phase goes with the 1-RTT keys.
        if self.keys[2].is_none() {
            self.kp = None;
            forget_sec(&mut self.sec);
        }
        proof {
            let k1 = self.keys.deep_view();
            assert(k1.len() == 3);
            assert(k1[0] == self.keys@[0].deep_view());
            assert(k1[1] == self.keys@[1].deep_view());
            assert(k1[2] == self.keys@[2].deep_view());
            assert(k0[0] == old(self).keys@[0].deep_view());
            assert(k0[1] == old(self).keys@[1].deep_view());
            assert(k0[2] == old(self).keys@[2].deep_view());
            assert(k1[2] is None <==> self.keys@[2] is None);
            let v0 = old(self).view();
            lemma_ext_refl(v0.log);
            lemma_no_rx_refl(v0.log);
            super::kp::lemma_frames_refl(v0.h3s.conn);
            if kp_ok(v0) {
                lemma_held_forget(v0.log, k0, k1, v0.tls.cfg, v0.tls.tp);
                lemma_slots_forget(v0, self.view());
                crate::api_spec::qs_keyed::lemma_keyed_forget(v0, self.view());
                lemma_logged_same(self.view().h3s.conn.v_out_log(), v0.kp, self.view().kp);
            }
        }
    }
}

} // verus!
