//! Which TLS bytes a connection sends at which encryption level, over every datagram it ever sent (RFC
//! 9001 §4, §4.9, §4.9.1). `tls_out` is a ghost of the bytes TLS wrote per level: only `crypto_write` moves it (every other
//! op's frame keeps it), so the log's claim is about TLS's own bytes, not about a buffer another op could edit. It also holds
//! the static key the connection was accepted with, for the reset token each NEW_CONNECTION_ID frame carries (RFC 9000 §10.3).
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecOutDatagram;
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use crate::stateless::rfc_reset_token;
use vstd::prelude::*;

verus! {

/// The bytes TLS wrote at each encryption level, in order (this server's TLS writes none at 1-RTT), and the static key
/// the connection's reset tokens are made with (`quic::stateless`), fixed at accept.
pub struct SpecTlsOut {
    pub i: Seq<u8>,
    pub h: Seq<u8>,
    pub key: Seq<u8>,
}

impl SpecTlsOut {
    /// Nothing written.
    pub open spec fn none(key: Seq<u8>) -> SpecTlsOut {
        SpecTlsOut { i: Seq::empty(), h: Seq::empty(), key }
    }

    /// The bytes written at `k`'s level.
    pub open spec fn at(&self, k: PacketKind) -> Seq<u8> {
        match k {
            PacketKind::Initial => self.i,
            PacketKind::Handshake => self.h,
            PacketKind::OneRtt => Seq::empty(),
        }
    }

    /// `data` written at `k`'s level.
    pub open spec fn wrote(&self, k: PacketKind, data: Seq<u8>) -> SpecTlsOut {
        match k {
            PacketKind::Initial => SpecTlsOut { i: self.i + data, ..*self },
            PacketKind::Handshake => SpecTlsOut { h: self.h + data, ..*self },
            PacketKind::OneRtt => *self,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# An endpoint issues a stateless reset token by including the value in
//# the Stateless Reset Token field of a NEW_CONNECTION_ID frame.
/// A CRYPTO frame in a packet of kind `k` is what TLS wrote at `k`'s level, at the frame's offset, and a 1-RTT packet has
/// none; a NEW_CONNECTION_ID frame carries the token its connection ID has under the connection's static key, the one a
/// Stateless Reset for that ID carries (`rfc_reset_answer`).
pub open spec fn frame_of(f: SpecFrame, k: PacketKind, w: SpecTlsOut) -> bool {
    match f {
        SpecFrame::Crypto { offset, data } => {
            &&& !(k is OneRtt)
            &&& offset + data.len() <= w.at(k).len()
            &&& data == w.at(k).subrange(offset as int, offset + data.len())
        },
        SpecFrame::NewConnectionId { cid, reset_token, .. } => reset_token == rfc_reset_token(w.key, cid),
        _ => true,
    }
}

/// `frame_of` each frame of `fs`, in a packet of kind `k`.
pub open spec fn crypto_of(fs: Seq<SpecFrame>, k: PacketKind, w: SpecTlsOut) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> frame_of(#[trigger] fs[j], k, w)
}

/// `crypto_of` each packet of `d`.
pub open spec fn dgram_crypto(d: SpecOutDatagram, w: SpecTlsOut) -> bool {
    forall|a: int| 0 <= a < d.packets.len() ==> crypto_of((#[trigger] d.packets[a]).frames, d.packets[a].kind, w)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4
//# If QUIC needs to retransmit that data, it MUST use
//# the same keys even if TLS has already updated to newer keys.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# If packets from a lower encryption level contain
//# CRYPTO frames, frames that retransmit that data MUST be sent at the
//# same encryption level.
/// The theorem (`conn_inv` holds it of every reachable view): in every datagram ever sent, first copy or retransmission,
/// a CRYPTO frame carries the bytes TLS wrote at its own packet's encryption level, and a NEW_CONNECTION_ID frame the reset
/// token of its connection ID.
pub open spec fn log_crypto(log: Seq<SpecOutDatagram>, w: SpecTlsOut) -> bool {
    forall|i: int| 0 <= i < log.len() ==> dgram_crypto(#[trigger] log[i], w)
}

/// Each CRYPTO frame of `fs` that has bytes ends at or before `end`.
pub open spec fn frames_below(fs: Seq<SpecFrame>, end: nat) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j] matches SpecFrame::Crypto { offset, data } ==> (data.len() > 0 ==> offset + data.len() <= end))
}

/// `frames_below` each Initial packet of `d` of `end_i`, and each Handshake packet of `end_h`.
pub open spec fn dgram_below(d: SpecOutDatagram, end_i: nat, end_h: nat) -> bool {
    forall|a: int| 0 <= a < d.packets.len() ==> {
        &&& (#[trigger] d.packets[a]).kind is Initial ==> frames_below(d.packets[a].frames, end_i)
        &&& d.packets[a].kind is Handshake ==> frames_below(d.packets[a].frames, end_h)
    }
}

/// No CRYPTO frame of the handshake ever sent goes past the bytes its level's context counts as sent, `end_i` for Initial and
/// `end_h` for Handshake (`conn_inv`): so a byte that was sent and lost is told from one never sent.
pub open spec fn crypto_below(log: Seq<SpecOutDatagram>, end_i: nat, end_h: nat) -> bool {
    forall|i: int| 0 <= i < log.len() ==> dgram_below(#[trigger] log[i], end_i, end_h)
}

/// A later end of each, and one more datagram within them.
pub proof fn lemma_below_push(log: Seq<SpecOutDatagram>, end_i: nat, end_h: nat, d: SpecOutDatagram, end_i2: nat, end_h2: nat)
    requires
        crypto_below(log, end_i, end_h),
        end_i <= end_i2,
        end_h <= end_h2,
        dgram_below(d, end_i2, end_h2),
    ensures
        crypto_below(log.push(d), end_i2, end_h2),
{
    lemma_below_grew(log, end_i, end_h, end_i2, end_h2);
    assert forall|i: int| 0 <= i < log.push(d).len() implies dgram_below(#[trigger] log.push(d)[i], end_i2, end_h2) by {
        if i < log.len() {
            assert(dgram_below(log[i], end_i2, end_h2));
        }
    }
}

pub proof fn lemma_below_grew(log: Seq<SpecOutDatagram>, end_i: nat, end_h: nat, end_i2: nat, end_h2: nat)
    requires
        crypto_below(log, end_i, end_h),
        end_i <= end_i2,
        end_h <= end_h2,
    ensures
        crypto_below(log, end_i2, end_h2),
{
    assert forall|i: int| 0 <= i < log.len() implies dgram_below(#[trigger] log[i], end_i2, end_h2) by {
        let d = log[i];
        assert(dgram_below(d, end_i, end_h));
        assert forall|a: int| 0 <= a < d.packets.len() implies {
            &&& (#[trigger] d.packets[a]).kind is Initial ==> frames_below(d.packets[a].frames, end_i2)
            &&& d.packets[a].kind is Handshake ==> frames_below(d.packets[a].frames, end_h2)
        } by {
            assert(d.packets[a].kind is Initial ==> frames_below(d.packets[a].frames, end_i));
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.  Endpoints MUST NOT send
//# Initial packets after this point.
/// Once a Handshake packet was processed (`received_pns`: every number ever recorded, kept past the space's discard),
/// the Initial space is not live. With `sent_live` (each packet sent is of a live space), no Initial packet follows.
pub open spec fn initial_ended(v: SpecConn) -> bool {
    v.spaces.recv_h.received_pns() == Set::<u64>::empty() || !v.live.live_i
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# In particular, receipt of a packet protected with Handshake keys
//# confirms that the peer successfully processed an Initial packet.
//# Once an endpoint has successfully processed a Handshake packet from
//# the peer, it can consider the peer address to have been validated.
/// Once a Handshake packet is processed the handshake's path is validated, and it stays so: no close is held back there by §8.1's limit.
pub open spec fn hs_proved(v: SpecConn) -> bool {
    v.spaces.recv_h.received_pns() == Set::<u64>::empty() || v.paths.paths.state_spec(v.hs.hs_path) is Validated
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# An endpoint cannot discard keys for a given encryption level unless
//# it has received all the cryptographic handshake messages from its
//# peer at that encryption level and its peer has done the same.
/// Nothing else ends a space: a connection open or closing whose handshake is not complete has its Handshake space, and, open, its
/// Initial space until a Handshake packet was processed. So TLS's flight is never handed to a level that is gone, and a close always has
/// one to go at (`v_hs_keyed`). One closing may have lost Initial to the Handshake packet that closed it, which is not recorded:
/// `v_dgram_in` says that nothing but a Handshake packet processed ends the Initial space.
pub open spec fn spaces_kept(v: SpecConn) -> bool {
    (v.lc.lc.phase_spec() is Open || v.lc.lc.phase_spec() is Closing) && !v.live.complete ==> v.live.live_h && (v.lc.lc.phase_spec() is Open
        ==> v.live.live_i || v.spaces.recv_h.received_pns() != Set::<u64>::empty())
}

/// The handshake is where it was in `old`: not newly complete, and no Handshake packet processed since, by a connection
/// closing either, whose close goes under a level's keys. A draining or closed one sends nothing.
pub open spec fn hs_same(old: SpecConn, new: SpecConn) -> bool {
    &&& new.lc.lc.phase_spec() is Open ==> new.live.complete == old.live.complete
    &&& new.lc.lc.phase_spec() is Open || new.lc.lc.phase_spec() is Closing ==> new.spaces.recv_h.received_pns()
        == old.spaces.recv_h.received_pns()
}

/// A send opens no space of the handshake anew (RFC 9001 §4.9).
pub open spec fn spaces_unrevived(old: SpecConn, new: SpecConn) -> bool {
    &&& new.live.live_i ==> old.live.live_i
    &&& new.live.live_h ==> old.live.live_h
}

/// `hs_same` but for a Handshake packet among `packets`: without one, none is newly processed, by a connection it closes either, and
/// the Initial space stays as it was.
pub open spec fn hs_moved_by(old: SpecConn, new: SpecConn, packets: Seq<SpecPlain>) -> bool {
    &&& new.lc.lc.phase_spec() is Open ==> new.live.complete == old.live.complete
    &&& new.lc.lc.phase_spec() is Open || new.lc.lc.phase_spec() is Closing ==> {
        (forall|i: int| 0 <= i < packets.len() ==> !((#[trigger] packets[i]).kind is Handshake)) ==> new.spaces.recv_h.received_pns().subset_of(
            old.spaces.recv_h.received_pns(),
        ) && new.live.live_i == old.live.live_i
    }
}

/// A connection just accepted: TLS wrote nothing yet, and no Handshake packet was processed.
pub open spec fn hs_fresh(r: Option<SpecConn>) -> bool {
    r matches Some(c) ==> {
        &&& c.tls_out == SpecTlsOut::none(c.tls_out.key)
        &&& !c.live.complete
        // both handshake spaces are there (RFC 9001 §4.9)
        &&& c.live.live_i && c.live.live_h
        &&& c.spaces.recv_h.received_pns() == Set::<u64>::empty()
    }
}

/// `w` grew at one level by `data`: what was sent before is still what TLS wrote.
pub proof fn lemma_log_wrote(log: Seq<SpecOutDatagram>, w: SpecTlsOut, k: PacketKind, data: Seq<u8>)
    requires
        log_crypto(log, w),
    ensures
        log_crypto(log, w.wrote(k, data)),
{
    let w2 = w.wrote(k, data);
    assert forall|i: int| 0 <= i < log.len() implies dgram_crypto(#[trigger] log[i], w2) by {
        let d = log[i];
        assert(dgram_crypto(d, w));
        assert forall|a: int| 0 <= a < d.packets.len() implies crypto_of((#[trigger] d.packets[a]).frames, d.packets[a].kind, w2) by {
            let p = d.packets[a];
            assert(crypto_of(p.frames, p.kind, w));
            assert forall|j: int| 0 <= j < p.frames.len() implies frame_of(#[trigger] p.frames[j], p.kind, w2) by {
                assert(frame_of(p.frames[j], p.kind, w));
                if let SpecFrame::Crypto { offset, data } = p.frames[j] {
                    let e = offset + data.len();
                    assert(w2.at(p.kind).subrange(offset as int, e) =~= w.at(p.kind).subrange(offset as int, e));
                }
            }
        }
    }
}

/// What was sent out of `w` is out of any `z` that `w` begins, level by level.
pub proof fn lemma_log_prefix(log: Seq<SpecOutDatagram>, w: SpecTlsOut, z: SpecTlsOut)
    requires
        log_crypto(log, w),
        w.i.is_prefix_of(z.i),
        w.h.is_prefix_of(z.h),
        w.key == z.key,
    ensures
        log_crypto(log, z),
{
    let zi = z.i.skip(w.i.len() as int);
    let zh = z.h.skip(w.h.len() as int);
    lemma_log_wrote(log, w, PacketKind::Initial, zi);
    lemma_log_wrote(log, w.wrote(PacketKind::Initial, zi), PacketKind::Handshake, zh);
    assert(w.i + zi =~= z.i);
    assert(w.h + zh =~= z.h);
}

/// `d` joins the log.
pub proof fn lemma_log_push(log: Seq<SpecOutDatagram>, w: SpecTlsOut, d: SpecOutDatagram)
    requires
        log_crypto(log, w),
        dgram_crypto(d, w),
    ensures
        log_crypto(log.push(d), w),
{
    let l2 = log.push(d);
    assert forall|i: int| 0 <= i < l2.len() implies dgram_crypto(#[trigger] l2[i], w) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a HANDSHAKE_DONE
//# frame as soon as the handshake is complete.
/// Not before: `d` has no HANDSHAKE_DONE frame unless the handshake is complete (`done`).
#[verifier::opaque]
pub open spec fn dgram_done(d: SpecOutDatagram, done: bool) -> bool {
    !done ==> forall|a: int, j: int|
        0 <= a < d.packets.len() && 0 <= j < d.packets[a].frames.len() ==> !(#[trigger] d.packets[a].frames[j] is HandshakeDone)
}

/// `dgram_done` of every datagram sent.
#[verifier::opaque]
pub open spec fn log_done(log: Seq<SpecOutDatagram>, done: bool) -> bool {
    !done ==> forall|i: int| 0 <= i < log.len() ==> dgram_done(#[trigger] log[i], false)
}

pub proof fn lemma_done_push(log: Seq<SpecOutDatagram>, done: bool, d: SpecOutDatagram)
    requires
        log_done(log, done),
        dgram_done(d, done),
    ensures
        log_done(log.push(d), done),
{
    reveal(log_done);
}

/// A datagram with a HANDSHAKE_DONE frame says that the handshake was complete.
pub proof fn lemma_done_said(log: Seq<SpecOutDatagram>, done: bool, i: int, a: int, j: int)
    requires
        log_done(log, done),
        0 <= i < log.len(),
        0 <= a < log[i].packets.len(),
        0 <= j < log[i].packets[a].frames.len(),
        log[i].packets[a].frames[j] is HandshakeDone,
    ensures
        done,
{
    reveal(log_done);
    reveal(dgram_done);
}

/// `log_crypto` in use, and its non-vacuity: bytes TLS wrote only at the Handshake level are in no Initial packet's CRYPTO
/// frame, nor any CRYPTO frame in a 1-RTT packet.
pub proof fn lemma_log_crypto_rejects(log: Seq<SpecOutDatagram>, w: SpecTlsOut, i: int, a: int, j: int)
    requires
        0 <= i < log.len(),
        0 <= a < log[i].packets.len(),
        0 <= j < log[i].packets[a].frames.len(),
        log[i].packets[a].frames[j] matches SpecFrame::Crypto { offset, data } && data.len() > 0 && (log[i].packets[a].kind is OneRtt
            || log[i].packets[a].kind is Initial && w.i.len() == 0),
    ensures
        !log_crypto(log, w),
{
    if log_crypto(log, w) {
        assert(dgram_crypto(log[i], w));
        assert(crypto_of(log[i].packets[a].frames, log[i].packets[a].kind, w));
        assert(frame_of(log[i].packets[a].frames[j], log[i].packets[a].kind, w));
    }
}

/// What the log says of one NEW_CONNECTION_ID frame ever sent: its token is its connection ID's under the static key. So
/// a log with a frame whose token is any other is refused.
pub proof fn lemma_log_token(log: Seq<SpecOutDatagram>, w: SpecTlsOut, i: int, a: int, j: int)
    requires
        log_crypto(log, w),
        0 <= i < log.len(),
        0 <= a < log[i].packets.len(),
        0 <= j < log[i].packets[a].frames.len(),
    ensures
        log[i].packets[a].frames[j] matches SpecFrame::NewConnectionId { cid, reset_token, .. } ==> reset_token
            == rfc_reset_token(w.key, cid),
{
    assert(dgram_crypto(log[i], w));
    assert(crypto_of(log[i].packets[a].frames, log[i].packets[a].kind, w));
    assert(frame_of(log[i].packets[a].frames[j], log[i].packets[a].kind, w));
}

} // verus!
