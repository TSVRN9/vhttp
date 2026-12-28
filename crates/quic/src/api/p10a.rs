//! CONN-IF-2, Phase 10a's exec and proof contracts (specs in api_spec/p10a.rs):
//! - `AdmissionApi` (bind-maxconns, cat-C10): admission and the Retry packet;
//! - `PathEvictApi` (aud-s6, sc-cf-path-evict): eviction of the oldest evictable path for a new one.
//! Each is O(d + 1) per call in the bytes it is given. A method carrying the stub marker is an unfilled interface
//! (rule 8): verify.sh fails main until 10a's fills implement the traits and remove the markers. `PathEvictApi` is
//! filled (path.rs) but nothing calls it yet (carryover sc-cf-path-evict).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
use crate::api_spec::p10a::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use crate::datagram::PathId;
use crate::path::Paths;
use byteq::budget::Budget;
use byteq::capvec::CapVec;

verus! {

/// The server's admission state: its Retry token key (32 random bytes drawn at start).
pub trait AdmissionApi: Sized {
    spec fn key(&self) -> Seq<u8>;

    spec fn wf(&self) -> bool;

    /// Whether each call keeps its cap of `mem_ask` in the bytes it asks the allocator for. An implementation
    /// whose calls are proved to says `mem_ask::sized()`; `false` claims nothing.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            crate::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.key().len() == 32,
    ;

    /// A client Initial that matches no connection, carrying `token`, from `addr` (the address bytes the token binds):
    /// `hs` of the `live` slots out of `cap` mid-handshake. The decision is `admission_spec`'s; what the token is
    /// (`token_check`) is returned with it, a valid one with its original DCID for the transport parameters (RFC 9000
    /// §7.3: original_destination_connection_id).
    fn decide(
        &self,
        hs: u64,
        live: u64,
        cap: u64,
        token: &[u8],
        addr: &[u8],
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Admission, Token<Vec<u8>>))
        requires
            self.wf(),
            token.len() <= crate::aead::MAX_UDP_PAYLOAD,
            addr.len() <= 32,
            old(b).n() >= x_conn((token.len() + addr.len()) as nat),
        ensures
            r.0 == admission_spec(hs as nat, live as nat, cap as nat, token_check(self.key(), token@, addr@, now)),
            token_view(r.1) == token_check(self.key(), token@, addr@, now),
            old(b).n() - final(b).n() <= x_conn((token.len() + addr.len()) as nat),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_decide(),
    ;

    /// The Retry packet for a client Initial (RFC 9000 §17.2.5, RFC 9001 §5.8), appended to `out`'s free slots: to
    /// the client's SCID `dcid`, from our new `scid`, its token binding `addr` and the original DCID `odcid` (not `scid`:
    /// `retry_token`) for `retry_ttl_us`.
    fn retry(
        &self,
        dcid: &[u8],
        scid: &[u8],
        odcid: &[u8],
        addr: &[u8],
        now: u64,
        out: &mut CapVec<u8>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            self.wf(),
            dcid.len() <= 20,
            scid.len() <= 20,
            odcid.len() <= 20,
            addr.len() <= 32,
            now <= u64::MAX - retry_ttl_us(),
            old(out).wf(),
            old(out)@.len() + retry_packet_len(dcid@, scid@, odcid@, addr@) <= old(out).cap(),
            old(b).n() >= x_conn(256),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + rfc_retry_packet(
                dcid@,
                scid@,
                retry_token(self.key(), (now + retry_ttl_us()) as u64, addr@, odcid@),
                odcid@,
            ),
            old(b).n() - final(b).n() <= x_conn(256),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_retry(),
    ;
}

/// A path table that evicts (implemented for `quic::path::Paths`).
pub trait PathEvictApi: Sized {
    spec fn paths(&self) -> Paths;

    /// Room for a new path in a full table: the victim (`victim`) removed, every other path
    /// and the active one unchanged; none when no path is evictable (the caller drops the new path's datagram and
    /// counts it). O(MAX_PATHS).
    fn evict_for_new(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(self).paths().wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).paths().wf(),
            r == victim(old(self).paths()),
            // a table of three paths or more always has one: the active path and the last one validated are two
            old(self).paths().ids().len() >= 3 ==> r is Some,
            r matches Some(q) ==> {
                &&& !final(self).paths().has(q)
                &&& final(self).paths().active_spec() == old(self).paths().active_spec()
                &&& forall|p: PathId|
                    p != q ==> (#[trigger] final(self).paths().has(p) == old(self).paths().has(p) && (old(
                        self,
                    ).paths().has(p) ==> final(self).paths().path(p) == old(self).paths().path(p)))
            },
            r is None ==> final(self).paths() == old(self).paths(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;
}

} // verus!
