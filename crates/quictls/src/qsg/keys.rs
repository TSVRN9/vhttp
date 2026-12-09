//! The key sync after every `H3ServerApi` call (legacy `forget_failed` and `sync_keys`): a slot whose space the
//! connection has discarded is emptied, and a connection that closed before completion forgets its 1-RTT keys.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::*;
use super::*;
use byteq::budget::Budget;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;

verus! {

/// The sync's four getters.
pub open spec fn x_sync(n: nat) -> nat {
    4 * x_h3s_call(n)
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
    //# Thus, a client MUST discard Initial keys when it first sends a
    //# Handshake packet and a server MUST discard Initial keys when it first
    //# successfully processes a Handshake packet.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
    //# An endpoint MUST discard its Handshake keys when the TLS handshake is
    //# confirmed (Section 4.1.2).
    /// Empties each key slot whose space the connection has discarded, and the 1-RTT slot of a connection that is
    /// neither complete nor open.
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
            final(self).view() == (SpecQuicServer { keys: final(self).view().keys, ..old(self).view() }),
            qsg_keys_ok(final(self).view()),
            forall|i: int| 0 <= i < 3 ==> #[trigger] final(self).view().keys[i] == old(self).view().keys[i]
                || final(self).view().keys[i] is None,
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt) || old(self).view().h3s.conn.v_phase_spec() is Open
                ==> final(self).view().keys[2] == old(self).view().keys[2],
            old(b).n() - final(b).n() <= x_sync(old(self).s.mem_len()),
    {
        let ghost k0 = self.keys.deep_view();
        let live1 = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        let ph = self.s.phase(Tracked(b));
        if !live1 && !matches!(ph, Phase::Open) {
            self.keys[2] = None;
        }
        if !self.s.is_live(PacketKind::Initial, Tracked(b)) {
            self.keys[0] = None;
        }
        if !self.s.is_live(PacketKind::Handshake, Tracked(b)) {
            self.keys[1] = None;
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
        }
    }
}

} // verus!
