//! CONN-IF-2, Phase 4d's exec contract: `KeyPhaseApi`, the 1-RTT key-phase state (specs in api_spec/p4d.rs). The fill
//! implements it for a new `quic::key_phase::KeyPhase` and quictls's `QuicServerG` holds one per connection in place
//! of `keys[2]` (ruling CONN-IF2-R1). Every method is O(d) in the bytes it is given (one packet) or O(1): no
//! amortization, no state that grows. Implemented by `crate::key_phase::KeyPhase`.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
use crate::aead::{KeyPair, MAX_UDP_PAYLOAD};
use crate::api_spec::p4d::*;
use crate::codes::KEY_UPDATE_ERROR;
use crate::datagram::OutPacket;
use crate::frame::Frame;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use crate::aead::MAX_UDP_PAYLOAD as UDP_MAX;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::v_crypto_room;
#[allow(unused_imports)]
use crate::api_spec::p4d_pipe::*;
#[allow(unused_imports)]
use crate::api_spec::pipe_step::*;
use crate::conn::RAND_LEN;
use crate::datagram::PathId;
use crate::h3_server_api::*;
use crate::key_phase::KeyPhase;
use crate::payload::PacketKind;
use crate::tp::TransportParams;

verus! {

pub trait KeyPhaseApi: Sized {
    spec fn view(&self) -> SpecKeyPhase;

    spec fn wf(&self) -> bool;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            kp_inv(self.view()),
    ;

    /// The state at the handshake's end (RFC 9001 §6: phase 0): the first 1-RTT keys and the next phase's, both
    /// derived by quictls (`next_secret`).
        fn new(cur: KeyPair, next: KeyPair) -> (r: Self)
        requires
            hp_same(cur@, next@),
        ensures
            r.wf(),
            r.view() == kp_init(cur@, next@),
    ;

    /// One 1-RTT packet `pkt` (Packet Number field at `o`) opened under key update (`rfc_open_1rtt`): `Ok(None)` a
    /// drop, `Ok(Some((pn, frames)))` a packet, `Err((pn, code))` a connection error; `nn` the keys of the phase after next (used only by a rotation). The pipeline (`rfc_unprotect_at`'s 1-RTT case) calls
    /// it; a failure is counted here, so §6.6's integrity count covers 1-RTT, and `on_auth_failures` the long headers.
        fn open_1rtt(
        &mut self,
        pkt: &[u8],
        o: usize,
        largest: Option<u64>,
        nn: &KeyPair,
        now: u64,
        pto: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<Option<(u64, Vec<Frame>)>, (u64, u64)>, KeySel))
        requires
            old(self).wf(),
            pkt.len() <= MAX_UDP_PAYLOAD,
            o >= 1,
            o + 20 <= pkt.len(),
            !crate::protect::pn_exhausted(largest),
            hp_same(old(self).view().next, nn@),
            old(b).n() >= crate::protect::c_open_pkt(pkt.len() as nat),
        ensures
            crate::api_spec::mem_ask::sized() ==> final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_open_pkt(pkt@.len()),
            final(self).wf(),
            ({
                let s = rfc_open_1rtt(pkt@, o as nat, old(self).view(), largest);
                &&& match s {
                    None => r.0 matches Ok(None),
                    Some((pn, Ok(fs), sel)) => r.0 matches Ok(Some((p, v))) && p == pn && crate::payload::frames_view(v@)
                        == fs && r.1 == sel,
                    Some((pn, Err(c), sel)) => r.0 matches Err((p, e)) && p == pn && e == c && r.1 == sel,
                }
                &&& kp_rx_step(old(self).view(), final(self).view(), s, nn@, now, pto)
            }),
            r.0 matches Err(e) ==> allowed_open_1rtt_err(
                e.1,
                match crate::protect::rfc_open(
                    pkt@,
                    crate::payload::PacketKind::OneRtt,
                    o as nat,
                    sel_keys(old(self).view(), r.1),
                    largest,
                ) {
                    Some((_, Err(e))) => Some(e),
                    _ => None,
                },
                old(self).view().unacked_update is Some,
                r.1 is Next,
                r.0 matches Err(e) && kp_late(old(self).view(), r.1, e.0),
            ),
            old(b).n() - final(b).n() <= crate::protect::x_open_datagram(pkt.len() as nat),
            // the CT root and the payload's parse (tr-51), which leaves `x_open_datagram` room for the packet's header
            old(b).n() - final(b).n() <= crate::protect::c_open_pkt(pkt.len() as nat),
    ;

    /// Whether one more packet may be protected with the current keys (§6.6: never past the confidentiality limit).
        fn can_seal(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (self.view().sent + 1 < conf_limit()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// One 1-RTT packet protected with the current keys and Key Phase bit, appended to `out` (RFC 9001 §6.1, §6.4:
    /// "Only the current keys are used").
        fn seal_1rtt(&mut self, p: &OutPacket, out: &mut CapVec<u8>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            p@.kind is OneRtt,
            crate::protect::protect_ok(p@),
            crate::datagram::out_packet_len(p@) <= crate::datagram::MAX_DATAGRAM,
            old(out).wf(),
            old(out)@.len() + crate::datagram::out_packet_len(p@) <= old(out).cap(),
            old(self).view().sent + 1 < conf_limit(),
            old(b).n() >= crate::protect_b::c_protect_pkt() + crate::protect_b::c_protect_byte()
                * crate::datagram::plaintext_len(p@),
        ensures
            final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_seal_pkt(crate::datagram::out_packet_len(p@)),
            final(self).wf(),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + rfc_protect_kp(p@, old(self).view().cur.tx, old(self).view().phase),
            kp_tx_step(old(self).view(), final(self).view(), p@),
            // RFC 9001 §6.2's own acknowledgment, of the packet that initiated the update, ends the wait too
            old(self).view().unacked_update matches Some(t) && acks_through(p@.frames, t)
                ==> final(self).view().unacked_update is None,
            old(b).n() - final(b).n() <= crate::protect_b::c_protect_pkt() + crate::protect_b::c_protect_byte()
                * crate::datagram::plaintext_len(p@),
    ;

    /// Our own key update when due and permitted (§6.1, §6.6; ruling CONN-IF2-R2); `acked` the 1-RTT space's largest
    /// acknowledged packet number, `confirmed` the handshake's confirmation (a server's: complete).
        fn initiate(
        &mut self,
        nn: &KeyPair,
        confirmed: bool,
        acked: Option<u64>,
        now: u64,
        pto: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: bool)
        requires
            old(self).wf(),
            hp_same(old(self).view().next, nn@),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            r == (ku_due(old(self).view()) && may_initiate(old(self).view(), confirmed, acked, now)),
            r ==> final(self).view() == rotated(old(self).view(), nn@, now, pto),
            !r ==> final(self).view() == old(self).view(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// `n` long-header packets of a datagram failed authentication (§6.6 counts across all keys).
        fn on_auth_failures(&mut self, n: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            final(self).view() == (SpecKeyPhase { failed: old(self).view().failed + n as nat, ..old(self).view() }),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Whether AEAD_LIMIT_REACHED is due (§6.6); the caller closes with it and processes no more packets.
        fn close_due(&self, confirmed: bool, acked: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == aead_close_due(self.view(), may_initiate(self.view(), confirmed, acked, now)),
            r ==> allowed_aead_limit_err(
                self.view().failed,
                self.view().sent,
                may_initiate(self.view(), confirmed, acked, now),
            ),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The previous receive keys dropped at their deadline (§6.5).
        fn on_timeout(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            kp_timeout_step(old(self).view(), final(self).view(), now),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The current Key Phase bit, so the glue can tell a peer's rotation happened (to advance its secrets).
    fn phase(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().phase,
    ;

    /// The failed-authentication count (saturating), for the receive walk's RFC 9001 §6.6 stop across all keys
    /// (`rx_over`; ruling P4D-PIPE-R1).
    fn failed(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == crate::key_phase::sat_u64(self.view().failed),
    ;

    /// The packets protected with the current keys, for the seal's RFC 9001 §6.6 check of a whole datagram
    /// (`rfc_protect_datagram_kp`'s `k.sent + count_1rtt(..) < conf_limit()`; ruling P4D-PIPE2-R1).
    fn sent(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as nat == self.view().sent,
    ;

    /// The key state's deadline, for `next_timeout`.
        fn deadline(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == kp_deadline(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;
}

/// The key phase a `QuicServerG` holds (`None` until its 1-RTT keys are installed), as a view.
pub open spec fn opt_kp_view(k: Option<KeyPhase>) -> Option<SpecKeyPhase> {
    match k {
        Some(x) => Some(x.view()),
        None => None,
    }
}

pub open spec fn opt_kp_wf(k: Option<KeyPhase>) -> bool {
    k matches Some(x) ==> x.wf()
}

/// P4D-IF3: the connection's reads the key phase needs (`H3sKpApi::kp_inputs` on `H3ServerG<C, H>`), a `ConnApi`
/// subtrait so today's `Connection` impl stands until fill P4D-PIPE implements it.
pub trait ConnKpApi: crate::api::conn::ConnApi {
    /// The 1-RTT space's largest acknowledged packet number (RFC 9001 §6.1's "received an acknowledgment for a packet
    /// that was sent protected with keys from the current key phase").
    fn largest_acked_1rtt(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_sent(PacketKind::OneRtt).largest_acked,
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The PTO period (§6.5's three PTO for the previous keys).
    fn pto(&self, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_pto_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;
    /// Whether no packet record is free and a PATH_RESPONSE or HANDSHAKE_DONE is owed (`conn_table_stuck`).
    fn table_stuck(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
        ensures
            final(b).asked() <= old(b).asked(),
            r == crate::conn::conn_table_stuck(self.view()),
            old(b).n() == final(b).n(),
    ;
}

/// P4D-IF3: the h3-over-QUIC glue's pipeline with the 1-RTT key phase (`api_spec::p4d_pipe`). `QuicServerG` holds the
/// key phase (ruling CONN-IF2-R1) and reaches the connection only through the glue, so the glue opens the datagram
/// with it: `receive_kp`/`refeed_kp` replace `receive`/`refeed` in `QuicServerG` (fill P4D-PIPE implements this trait
/// for `H3Server`, fill P4D-QSG adds the bound to `QuicServerG`'s `S`). `f` is the count of failed packets the key
/// phase does not hold (RFC 9001 §6.6: all keys; `rx_failed`). Each call is O(d) (one datagram's opening, twice the
/// opening's allowance for the per-packet key-phase steps) plus today's.
pub trait H3sKpApi: H3ServerApi {
    /// `H3ServerApi::accept`, and the accepting datagram's authentication failures (`accept_failed`).
    fn accept_kp(
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        tp: &TransportParams,
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<(Self, u64)>)
        requires
            old(b).n() >= x_h3s_accept(d@.len() as nat) + crate::protect::x_open_datagram(d@.len() as nat),
        ensures
            crate::api_spec::mem_ask::sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_h3s_accept(d@.len()),
            r matches Some((s, n)) ==> s.wf() && h3s_fresh(s.view()) && accept_datagram_step(
                d@,
                path,
                now,
                rand@,
                *tp,
                keys.deep_view(),
                Some(s.view().conn),
            ) && crate::api_spec::pipe_step::accept_counted(d@, path, now, rand@, *tp, keys.deep_view(), s.view().conn, n as nat),
            r is None ==> accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), None),
            old(b).n() - final(b).n() <= x_h3s_accept(d@.len() as nat) + crate::protect::x_open_datagram(
                d@.len() as nat,
            ),
    ;

    /// `H3ServerApi::receive` with the key phase: the datagram opened by `rx_of_kp` (1-RTT through
    /// `KeyPhaseApi::open_1rtt`, every failure counted), to `on_datagram`, its reset tail to `on_reset_candidate`.
    /// `nn`: the keys of the phase after next (used only by a rotation; one per datagram, since a short-header packet
    /// ends its datagram).
    fn receive_kp(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        f: &mut u64,
        nn: &KeyPair,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, UDP_MAX as nat),
            opt_kp_wf(*old(kp)),
            opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()) + crate::protect::x_open_datagram(
                d@.len() as nat,
            ),
        ensures
            crate::api_spec::mem_ask::sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_h3s_receive(d@.len()),
            final(self).wf(),
            opt_kp_wf(*final(kp)),
            h3s_step_receive_kp(
                old(self).view(),
                keys.deep_view(),
                opt_kp_view(*old(kp)),
                *old(f) as nat,
                nn@,
                d@,
                path,
                now,
                rand@,
                final(self).view(),
                opt_kp_view(*final(kp)),
                *final(f) as nat,
            ),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len())
                + crate::protect::x_open_datagram(d@.len() as nat),
    ;

    /// `H3ServerApi::refeed` with the key phase.
    fn refeed_kp(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        f: &mut u64,
        nn: &KeyPair,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, UDP_MAX as nat),
            opt_kp_wf(*old(kp)),
            opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()) + crate::protect::x_open_datagram(
                d@.len() as nat,
            ),
        ensures
            crate::api_spec::mem_ask::sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_h3s_receive(d@.len()),
            final(self).wf(),
            opt_kp_wf(*final(kp)),
            h3s_step_refeed_kp(
                old(self).view(),
                keys.deep_view(),
                opt_kp_view(*old(kp)),
                *old(f) as nat,
                nn@,
                d@,
                path,
                now,
                rand@,
                final(self).view(),
                opt_kp_view(*final(kp)),
                *final(f) as nat,
            ),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len())
                + crate::protect::x_open_datagram(d@.len() as nat),
    ;

    /// `protect_datagram_b` with the key phase (`rfc_protect_datagram_kp`): each keyed 1-RTT packet through
    /// `KeyPhaseApi::seal_1rtt` while `can_seal`; a packet's constant (`c_protect_pkt`) on top of the bytes' cost.
    fn protect_kp(
        d: &crate::datagram::OutDatagram,
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        out: &mut CapVec<u8>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            forall|i: int| 0 <= i < d@.packets.len() ==> crate::protect::protect_ok(#[trigger] d@.packets[i]),
            crate::datagram::out_datagram_len(d@) <= crate::datagram::MAX_DATAGRAM,
            old(out).wf(),
            old(out)@.len() + crate::datagram::out_datagram_len(d@) <= old(out).cap(),
            opt_kp_wf(*old(kp)),
            old(b).n() >= crate::protect_b::x_protect_datagram(d@) + crate::protect_b::c_protect_pkt()
                * d@.packets.len(),
        ensures
            final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_seal(d@.packets.len(), crate::datagram::out_datagram_len(d@)),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).0,
            opt_kp_view(*final(kp)) == rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).1,
            opt_kp_wf(*final(kp)),
            final(out)@.len() <= old(out)@.len() + crate::datagram::out_datagram_len(d@),
            old(b).n() - final(b).n() <= crate::protect_b::x_protect_datagram(d@) + crate::protect_b::c_protect_pkt()
                * d@.packets.len(),
    ;

    /// Whether no packet record is free and a PATH_RESPONSE or HANDSHAKE_DONE is owed (`conn_table_stuck`).
    fn table_stuck(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
        ensures
            final(b).asked() <= old(b).asked(),
            r == crate::conn::conn_table_stuck(self.view().conn),
            old(b).n() == final(b).n(),
    ;

    /// The key phase's inputs from the connection: the handshake confirmed (a server's: complete, RFC 9001 §4.1.2; the
    /// 1-RTT gate's `live(OneRtt)`), the 1-RTT space's largest acknowledged packet number (§6.1) and the PTO (§6.5).
    fn kp_inputs(&self, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, Option<u64>, u64))
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (
                self.view().conn.v_live(PacketKind::OneRtt),
                self.view().conn.v_sent(PacketKind::OneRtt).largest_acked,
                self.view().conn.v_pto_spec(),
            ),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    ;
}

} // verus!
