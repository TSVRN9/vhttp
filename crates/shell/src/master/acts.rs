//! What the acts of a life say was received and sent: folds over them.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_packet_len;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[allow(unused_imports)]
use quic::payload::PacketKind;

verus! {

/// A frame that crossed the wire: its packet, the time, and the client's address.
pub struct Fr {
    pub k: PacketKind,
    pub pn: u64,
    pub now: u64,
    pub peer: Addr,
    pub f: SpecFrame,
}

pub open spec fn frs(k: PacketKind, pn: u64, now: u64, peer: Addr, fs: Seq<SpecFrame>) -> Seq<Fr> {
    fs.map_values(|f: SpecFrame| Fr { k, pn, now, peer, f })
}

pub open spec fn ev_now(e: Ev) -> u64 {
    match e {
        Ev::Recv { now, .. } => now,
        Ev::Sent { now, .. } => now,
        Ev::Clock { now, .. } => now,
        _ => 0,
    }
}

/// The client's address of a received or sent datagram.
pub open spec fn ev_peer(e: Ev) -> Addr {
    match e {
        Ev::Recv { from, .. } => from,
        Ev::Sent { to, .. } => to,
        _ => arbitrary(),
    }
}

pub open spec fn ev_data(e: Ev) -> Seq<u8> {
    match e {
        Ev::Recv { bytes, .. } => bytes,
        Ev::Sent { bytes, .. } => bytes,
        _ => Seq::empty(),
    }
}

/// The time at which the act after `a` happens: the last clock read's, or the first datagram's.
pub open spec fn time_of(h: Seq<Ev>, a: Seq<Act>) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Tick { at } => ev_now(h[at]),
            Act::Opened { at, .. } if a.len() == 1 => ev_now(h[at]),
            Act::Refused { at, .. } if a.len() == 1 => ev_now(h[at]),
            _ => time_of(h, a.drop_last()),
        }
    }
}

/// The frames received, in order.
pub open spec fn frames_in(h: Seq<Ev>, a: Seq<Act>) -> Seq<Fr>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        frames_in(h, a.drop_last()) + match a.last() {
            Act::Opened { at, p, .. } => frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames),
            _ => Seq::empty(),
        }
    }
}

/// The frames of a sent datagram's packets.
pub open spec fn frames_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> Seq<Fr>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        frames_of(now, to, ps.drop_last()) + frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames)
    }
}

/// The frames sent, in order.
pub open spec fn frames_out(h: Seq<Ev>, a: Seq<Act>) -> Seq<Fr>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        frames_out(h, a.drop_last()) + match a.last() {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::empty(),
        }
    }
}

/// A sent packet, as loss detection and congestion control see it (RFC 9002 §2, A.1): `eliciting` it holds a frame
/// other than ACK, PADDING and CONNECTION_CLOSE; `counts` it is in flight, that is ack-eliciting or padded (`padding` has all of it: `pads_counted`); `probe` it
/// only validates a path.
pub struct Pkt {
    pub k: PacketKind,
    pub pn: u64,
    pub to: Addr,
    pub time: u64,
    pub size: nat,
    pub eliciting: bool,
    pub counts: bool,
    pub probe: bool,
}

pub open spec fn eliciting(fs: Seq<SpecFrame>) -> bool {
    exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]))
}

/// PATH_CHALLENGE and PATH_RESPONSE frames, with or without PADDING, and nothing else.
pub open spec fn path_probe(fs: Seq<SpecFrame>) -> bool {
    eliciting(fs) && forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]) is PathChallenge || fs[i] is PathResponse || fs[i] is Padding
}

pub open spec fn pkt_of(now: u64, to: Addr, p: SpecOutPacket) -> Pkt {
    Pkt {
        k: p.kind,
        pn: p.pn,
        to,
        time: now,
        size: out_packet_len(p),
        eliciting: eliciting(p.frames),
        counts: eliciting(p.frames) || p.padding > 0,
        probe: path_probe(p.frames),
    }
}

/// The packets sent, in order.
pub open spec fn pkts(h: Seq<Ev>, a: Seq<Act>) -> Seq<Pkt>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        pkts(h, a.drop_last()) + match a.last() {
            Act::Sent { at, ps, .. } => ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p)),
            _ => Seq::empty(),
        }
    }
}

/// None of the packets `s` is of kind `k`.
pub open spec fn none_of(s: Seq<Pkt>, k: PacketKind) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).k != k
}

/// The first of the packets `s` of each kind has the number 0.
#[verifier::opaque]
pub open spec fn firsts_zero(s: Seq<Pkt>) -> bool {
    forall|j: int| 0 <= j < s.len() && none_of(s.take(j), (#[trigger] s[j]).k) ==> s[j].pn == 0
}

/// The chunks of CRYPTO data in packets of kind `k`.
pub open spec fn crypto_chunks(fs: Seq<Fr>, k: PacketKind) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        let r = crypto_chunks(fs.drop_last(), k);
        match fs.last().f {
            SpecFrame::Crypto { offset, data } if fs.last().k == k => r.push((offset as nat, data)),
            _ => r,
        }
    }
}

/// The chunks of stream `id`.
pub open spec fn stream_chunks(fs: Seq<Fr>, id: u64) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        let r = stream_chunks(fs.drop_last(), id);
        match fs.last().f {
            SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => r.push((offset as nat, data)),
            _ => r,
        }
    }
}

/// The bytes delivered in order: all up to the first one missing (RFC 9000 §2.2, §7.5).
pub open spec fn in_order_of(chunks: Seq<(nat, Seq<u8>)>) -> Seq<u8> {
    let m = rfc_received(chunks);
    rfc_prefix(m, rfc_contiguous(m))
}

/// The bytes of stream `id` received in order.
pub open spec fn bytes_in(g: Seq<Fr>, id: u64) -> Seq<u8> {
    in_order_of(stream_chunks(g, id))
}

/// Stream `id` ended at `n` bytes (RFC 9000 §4.5), and was not reset.
pub open spec fn ended_at(g: Seq<Fr>, id: u64, n: nat) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::Stream { stream_id, offset, data, fin }
        && stream_id == id && fin && offset + data.len() == n)
}

} // verus!
