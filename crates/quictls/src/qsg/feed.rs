//! `feed` (legacy `QuicServer::feed_b`): a level's next in-order CRYPTO bytes to TLS. `feed_read` reads them through
//! `H3ServerApi::crypto_read` and counts them; `feed_tls` hands them to `TlsApi::on_crypto` and applies its events.
use vstd::prelude::*;

use super::cost::*;
use super::inv::*;
use super::*;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use crate::server::{level_kind, level_rank};
use crate::server::MAX_FEED;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_crypto_read;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
use quic::payload::PacketKind;
use quic::api_spec::conn_vocab::*;

verus! {

/// `level_kind`, executable.
pub fn kind(l: Level) -> (k: PacketKind)
    ensures
        k == level_kind(l),
{
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

/// `feed_read`'s charge: the read of at most `max` bytes, and the end getter that bounds the count, at the glue's
/// largest size.
pub open spec fn x_feed_read(max: nat) -> nat {
    0x10_0000 * (max + 1) + 2 * k_h3s()
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    /// At most `max` of level `l`'s in-order CRYPTO bytes, by move, counted in the fed counts.
    #[verifier::spinoff_prover]
    pub(super) fn feed_read(&mut self, l: Level, max: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            level_rank(l) >= level_rank(old(self).view().level),
            max <= MAX_FEED,
            old(b).n() >= x_feed_read(max as nat),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer {
                h3s: final(self).view().h3s,
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                ..old(self).view()
            }),
            conn_step_crypto_read(
                old(self).view().h3s.conn,
                final(self).view().h3s.conn,
                level_kind(l),
                max as u64,
                Seq::empty(),
                r@,
            ),
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().v_fed_spec(l) == old(self).view().v_fed_spec(l) + (if l is OneRtt { 0 } else { r@.len() }),
            qsg_core_ok(final(self).view()),
            r.wf(),
            r@.len() <= max,
            old(b).n() - final(b).n() <= x_feed_read(max as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            assert(v_crypto_read_len(v0.h3s.conn, level_kind(l), max as u64) <= max);
        }
        let k = kind(l);
        let r = self.s.crypto_read(k, max as u64, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        // Bounds the count: what TLS has been handed is the stream up to the read offset.
        let _ = self.s.crypto_end(k, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            let o = v0.h3s.conn;
            lemma_read_elim(c, o, Some(k));
            reveal(qsg_fed_ok);
            if r@.len() > 0 {
                assert(o.v_phase_spec() is Open);
                if !o.v_live(k) {
                    assert(v_crypto_drained(o, k));
                }
                assert(c.v_crypto_base_spec(k) <= c.v_crypto_end_spec(k));
            }
        }
        if r.len() > 0 {
            match l {
                Level::Initial => self.fed_i = self.fed_i + r.len() as u64,
                Level::Handshake => self.fed_h = self.fed_h + r.len() as u64,
                Level::OneRtt => {},
            }
        }
        proof {
            lemma_core_read(v0, self.view(), l, r@.len());
        }
        r
    }
}

} // verus!
