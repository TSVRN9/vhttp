//! Which TLS bytes a connection sends at which encryption level, over every datagram it ever sent (RFC
//! 9001 §4, §4.9, §4.9.1). `tls_out` is a ghost of the bytes TLS wrote per level: only `crypto_write` moves it (every other
//! op's frame keeps it), so the log's claim is about TLS's own bytes, not about a buffer another op could edit.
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
use vstd::prelude::*;

verus! {

/// The bytes TLS wrote at each encryption level, in order. This server's TLS writes none at 1-RTT.
pub struct SpecTlsOut {
    pub i: Seq<u8>,
    pub h: Seq<u8>,
}

impl SpecTlsOut {
    /// Nothing written.
    pub open spec fn none() -> SpecTlsOut {
        SpecTlsOut { i: Seq::empty(), h: Seq::empty() }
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

/// Each CRYPTO frame of `fs`, in a packet of kind `k`, is what TLS wrote at `k`'s level, at the frame's offset; a 1-RTT
/// packet has none.
pub open spec fn crypto_of(fs: Seq<SpecFrame>, k: PacketKind, w: SpecTlsOut) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j] matches SpecFrame::Crypto { offset, data } ==> {
        &&& !(k is OneRtt)
        &&& offset + data.len() <= w.at(k).len()
        &&& data == w.at(k).subrange(offset as int, offset + data.len())
    })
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
/// a CRYPTO frame carries the bytes TLS wrote at its own packet's encryption level.
pub open spec fn log_crypto(log: Seq<SpecOutDatagram>, w: SpecTlsOut) -> bool {
    forall|i: int| 0 <= i < log.len() ==> dgram_crypto(#[trigger] log[i], w)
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

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# An endpoint cannot discard keys for a given encryption level unless
//# it has received all the cryptographic handshake messages from its
//# peer at that encryption level and its peer has done the same.
/// Nothing else ends a space: an open connection whose handshake is not complete has its Handshake space, and its Initial
/// space until a Handshake packet was processed. So TLS's flight is never handed to a level that is gone.
pub open spec fn spaces_kept(v: SpecConn) -> bool {
    v.lc.lc.phase_spec() is Open && !v.live.complete ==> v.live.live_h && (v.live.live_i || v.spaces.recv_h.received_pns()
        != Set::<u64>::empty())
}

/// The handshake is where it was in `old`: not newly complete, and no Handshake packet processed since. Said of an open
/// connection only: a closed one sends no CRYPTO.
pub open spec fn hs_same(old: SpecConn, new: SpecConn) -> bool {
    new.lc.lc.phase_spec() is Open ==> {
        &&& new.live.complete == old.live.complete
        &&& new.spaces.recv_h.received_pns() == old.spaces.recv_h.received_pns()
    }
}

/// `hs_same` but for a Handshake packet among `packets`: without one, none is newly processed.
pub open spec fn hs_moved_by(old: SpecConn, new: SpecConn, packets: Seq<SpecPlain>) -> bool {
    new.lc.lc.phase_spec() is Open ==> {
        &&& new.live.complete == old.live.complete
        &&& (forall|i: int| 0 <= i < packets.len() ==> !((#[trigger] packets[i]).kind is Handshake)) ==> new.spaces.recv_h.received_pns().subset_of(
            old.spaces.recv_h.received_pns(),
        )
    }
}

/// A connection just accepted: TLS wrote nothing yet, and no Handshake packet was processed.
pub open spec fn hs_fresh(r: Option<SpecConn>) -> bool {
    r matches Some(c) ==> {
        &&& c.tls_out == SpecTlsOut::none()
        &&& !c.live.complete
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
            assert forall|j: int| 0 <= j < p.frames.len() implies (#[trigger] p.frames[j] matches SpecFrame::Crypto { offset, data } ==> {
                &&& !(p.kind is OneRtt)
                &&& offset + data.len() <= w2.at(p.kind).len()
                &&& data == w2.at(p.kind).subrange(offset as int, offset + data.len())
            }) by {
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
    }
}

} // verus!
