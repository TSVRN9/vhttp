//! TLS's step after a datagram (legacy `tls_step_b`): §4.1.3's check on Initial data past TLS's level
//! (`superseded`), then the CRYPTO bytes of each level TLS still reads, to TLS (`feed`), then the key sync.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::apply::*;
use super::cost::*;
use super::events::*;
use super::feed::*;
use super::inv::*;
#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use super::*;
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api::qs_rand;
use crate::server::{Rand, MAX_FEED};
#[cfg(verus_keep_ghost)]
use crate::server::{level_kind, level_rank};
use byteq::budget::Budget;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::aead::MAX_UDP_PAYLOAD;
use quic::codes::PROTOCOL_VIOLATION;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::payload::PacketKind;

verus! {

/// `tls_step`'s charge: the completion getter, `superseded`, two feeds and the sync.
pub open spec fn x_tls_step(max: nat) -> nat {
    k_h3s() + (k_h3s() + k_bytes(0)) + 2 * x_feed(max) + 4 * k_h3s()
}

/// Every level holds at most `x` positions more than `v_crypto_held_ok` allows: what a datagram of `x` bytes adds.
pub open spec fn held_ok_plus(c: SpecConn, x: nat) -> bool {
    forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER + x
}

/// D6's induction, closed: each level is back within `MAX_CRYPTO_BUFFER` or drained.
pub proof fn lemma_held_ok_of(c: SpecConn)
    requires
        conn_inv(c),
        v_loads_ok(c),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, k),
    ensures
        v_crypto_held_ok(c),
{
    assert forall|k: PacketKind|
        #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k) <= c.v_crypto_contiguous_spec(k)
            && c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        if v_crypto_drained(c, k) {
            assert(c.v_crypto_held(k) <= c.v_crypto_contiguous_spec(k) - c.v_crypto_base_spec(k) + MAX_CRYPTO_BUFFER);
        }
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# *  If the packet is from a previously installed encryption level, it
    //# MUST NOT contain data that extends past the end of previously
    //# received data in that flow.
    /// §4.1.3 on Initial once TLS has left it: data past what it had then closes with PROTOCOL_VIOLATION.
    #[verifier::spinoff_prover]
    pub(super) fn superseded(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (cont: bool)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            old(b).n() >= k_h3s() + k_bytes(0),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..old(self).view() }),
            qsg_core_ok(final(self).view()),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            cont ==> final(self).s == old(self).s,
            cont && !(old(self).view().level is Initial) ==> v_crypto_drained(final(self).view().h3s.conn, PacketKind::Initial),
            !cont ==> !(final(self).view().h3s.conn.v_phase_spec() is Open),
            !cont ==> !(old(self).view().level is Initial) && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                > old(self).view().init_end,
            // Acceptance (rule 5) and its converse (rule 6).
            !cont && old(self).view().h3s.conn.v_phase_spec() is Open ==> {
                &&& v_past_received(old(self).view().h3s.conn, PacketKind::Initial, old(self).view().init_end as nat)
                &&& final(self).view().h3s.conn.v_phase_spec() is Closing
                &&& final(self).view().h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            !(old(self).view().level is Initial) && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                > old(self).view().init_end ==> !cont,
            old(b).n() - final(b).n() <= k_h3s() + k_bytes(0),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_kept_refl(c0);
        }
        if matches!(self.level, Level::Initial) {
            return true;
        }
        let e = self.s.crypto_end(PacketKind::Initial, Tracked(b));
        if e > self.init_end {
            proof {
                assert(c0.v_crypto_received(PacketKind::Initial, (e - 1) as nat));
            }
            self.shut(PROTOCOL_VIOLATION, now, Tracked(b));
            return false;
        }
        proof {
            reveal(qsg_init_ok);
            if v_past_received(c0, PacketKind::Initial, v0.init_end as nat) {
                let p = choose|p: nat| p >= v0.init_end && #[trigger] c0.v_crypto_received(PacketKind::Initial, p);
                assert(p < e);
            }
        }
        true
    }
}

} // verus!
