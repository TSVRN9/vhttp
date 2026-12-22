//! CONN-IF-2, Phase 10a's exec and proof contracts (specs in api_spec/p10a.rs):
//! - `PollMeasureApi` (transmit termination): a measure every datagram `poll_transmit` returns decreases, so
//!   the shell's poll loop ends without its cap (filled: `ConnApi::poll_transmit` states the decrease too);
//! - `AdmissionApi` (bind-maxconns, bind-retry, cat-C10): admission and the Retry packet;
//! - `PathEvictApi` (aud-s6, sc-cf-path-evict): eviction of the oldest evictable path for a new one.
//! Each is O(d + 1) per call in the bytes it is given. A method carrying the stub marker is an unfilled interface
//! (rule 8): verify.sh fails main until 10a's fills implement the traits and remove the markers. `PathEvictApi` is
//! filled (path.rs) but nothing calls it yet (carryover sc-cf-path-evict).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn::ConnApi;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::conn::conn_inv;
use super::cost::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::conn_step_poll_transmit;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::p10a::*;
use crate::datagram::{PathId, SpecOutDatagram};
use crate::path::Paths;
use byteq::budget::Budget;
use byteq::capvec::CapVec;

verus! {

/// `poll_transmit` with a measure that every datagram it returns decreases, so the shell's loop of polls ends
/// (`conn_step_poll_transmit` carries the same clause, which the shell's loop reads through `transmit_step`). A
/// strict decrease of a `nat` proves termination whatever the measure is, so the fill's choice of measure cannot make
/// the guarantee vacuous (unlike `mem_len`, RCA C31).
///
/// Not a subtrait of `ConnApi` (a `ConnApi` subtrait put `route::table::RouteTable::add_cid_commit` over the rlimit:
/// CONN-IF-2 roadblock); the implementation for `Connection` gives `view` and `wf` as its `ConnApi` impl does.
pub trait PollMeasureApi: Sized {
    spec fn view(&self) -> SpecConn;

    spec fn wf(&self) -> bool;

    spec fn poll_measure(&self) -> nat;

    fn poll_transmit_measured(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<
        crate::datagram::OutDatagram,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(crate::datagram::MAX_DATAGRAM as nat),
        ensures
            final(self).wf(),
            conn_step_poll_transmit(
                old(self).view(),
                final(self).view(),
                now,
                match r {
                    Some(d) => Some(d@),
                    None => None,
                },
            ),
            r is Some ==> final(self).poll_measure() < old(self).poll_measure(),
            old(self).poll_measure() <= crate::conn::MAX_POLL_DGRAMS,
            old(b).n() - final(b).n() <= x_conn(crate::datagram::MAX_DATAGRAM as nat),
    ;
}

/// The server's admission state: its Retry token key (32 random bytes drawn at start).
pub trait AdmissionApi: Sized {
    spec fn key(&self) -> Seq<u8>;

    spec fn wf(&self) -> bool;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.key().len() == 32,
    ;

    /// A client Initial that matches no connection, carrying `token`, from `addr` (the address bytes the token binds):
    /// `hs` of the `live` slots out of `cap` mid-handshake. The decision is `admission_spec`'s; a valid token's original
    /// DCID is returned for the transport parameters (RFC 9000 §7.3: original_destination_connection_id).
    fn decide(
        &self,
        hs: u64,
        live: u64,
        cap: u64,
        token: &[u8],
        addr: &[u8],
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Admission, Option<Vec<u8>>))
        requires
            self.wf(),
            token.len() <= crate::aead::MAX_UDP_PAYLOAD,
            addr.len() <= 32,
            old(b).n() >= x_conn((token.len() + addr.len()) as nat),
        ensures
            r.0 == admission_spec(
                hs as nat,
                live as nat,
                cap as nat,
                token_valid(self.key(), token@, addr@, now) is Some,
            ),
            match r.1 {
                Some(o) => token_valid(self.key(), token@, addr@, now) == Some(o@),
                None => token_valid(self.key(), token@, addr@, now) is None,
            },
            old(b).n() - final(b).n() <= x_conn((token.len() + addr.len()) as nat),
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
            old(out)@.len() + retry_packet_len(dcid@, scid@, odcid@) <= old(out).cap(),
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
    ;
}

/// A path table that evicts (implemented for `quic::path::Paths`).
pub trait PathEvictApi: Sized {
    spec fn paths(&self) -> Paths;

    /// Room for a new path in a full table: the first evictable path (`first_evictable`) removed, every other path
    /// and the active one unchanged; none when no path is evictable (the caller drops the new path's datagram and
    /// counts it). O(MAX_PATHS).
    fn evict_for_new(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(self).paths().wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(self).paths().wf(),
            r == first_evictable(old(self).paths().ids(), old(self).paths()),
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
