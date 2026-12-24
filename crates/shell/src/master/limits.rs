//! B. The wire: anti-amplification (RFC 9000 §8) and flow control (§4).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use tls::flight::SpecTlsEvent;

verus! {

/// The bytes received from `from`, in the first `n` events, in datagrams that name this connection.
pub open spec fn bytes_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: nat, from: Addr) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        bytes_from(h, cfg, l, (n - 1) as nat, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && (n - 1 == born(l) || (dcid_of(bytes) matches Some(c) && names(
                h,
                cfg,
                l,
                n - 1,
                c,
            ))) => bytes.len(),
            _ => 0,
        }
    }
}

pub open spec fn bytes_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        bytes_to(h, a.drop_last(), to) + match a.last() {
            Act::Sent { at, .. } if ev_peer(h[at]) == to => ev_data(h[at]).len(),
            _ => 0,
        }
    }
}

/// The client's address `to` is validated: a Handshake packet came from it (RFC 9000 §8.1), or the data of a PATH_CHALLENGE
/// sent to it came back on any path (§8.2.3).
pub open spec fn validated(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
        && ev_peer(h[at]) == to)
    ||| answered_in(h, since_drop(a, to), to)
}

/// The acts since the path to `to` was last forgotten: a challenge sent before that is forgotten too.
pub open spec fn since_drop(a: Seq<Act>, to: Addr) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 || a.last() == (Act::Dropped { to }) {
        Seq::empty()
    } else {
        since_drop(a.drop_last(), to).push(a.last())
    }
}

pub open spec fn answered_in(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    exists|i: int, j: int| #![trigger frames_out(h, a)[i], frames_in(h, a)[j]]
        0 <= i < frames_out(h, a).len() && 0 <= j < frames_in(h, a).len() && frames_out(h, a)[i].peer == to && (frames_out(h, a)[i].f matches
            SpecFrame::PathChallenge(x) && frames_in(h, a)[j].f == SpecFrame::PathResponse(x))
}

/// The largest `max` of the frames `g` gives connection-level credit with, from `m`.
pub open spec fn max_data(fs: Seq<Fr>, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_data(fs.drop_last(), m);
        match fs.last().f {
            SpecFrame::MaxData(x) if x > r => x,
            _ => r,
        }
    }
}

pub open spec fn max_stream_data(fs: Seq<Fr>, id: u64, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_stream_data(fs.drop_last(), id, m);
        match fs.last().f {
            SpecFrame::MaxStreamData { stream_id, max } if stream_id == id && max > r => max,
            _ => r,
        }
    }
}

pub open spec fn max_streams(fs: Seq<Fr>, two_way: bool, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_streams(fs.drop_last(), two_way, m);
        match fs.last().f {
            SpecFrame::MaxStreams { bidi, max } if bidi == two_way && max > r => max,
            _ => r,
        }
    }
}

/// The end of the data a frame carries or declares for stream `id` (RFC 9000 §4.5's final size included).
pub open spec fn end_on(f: SpecFrame, id: u64) -> nat {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => (offset + data.len()) as nat,
        SpecFrame::ResetStream { stream_id, final_size, .. } if stream_id == id => final_size as nat,
        _ => 0,
    }
}

pub open spec fn stream_of(f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Stream { stream_id, .. } => Some(stream_id),
        SpecFrame::ResetStream { stream_id, .. } => Some(stream_id),
        _ => None,
    }
}

/// The largest offset of stream `id` in `fs`.
pub open spec fn high(fs: Seq<Fr>, id: u64) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let r = high(fs.drop_last(), id);
        let e = end_on(fs.last().f, id);
        if e > r {
            e
        } else {
            r
        }
    }
}

/// The sum over all streams of their largest offsets: what connection flow control counts (RFC 9000 §4.1).
pub open spec fn high_all(fs: Seq<Fr>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let q = fs.drop_last();
        high_all(q) + match stream_of(fs.last().f) {
            Some(id) => (high(fs, id) - high(q, id)) as nat,
            None => 0,
        }
    }
}

/// What the client lets us send on stream `id`, and in all.
pub open spec fn may_send(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, id: u64) -> u64 {
    let t = their_tp(ev);
    max_stream_data(
        g,
        id,
        if id % 4 == 0 {
            t.initial_max_stream_data_bidi_local
        } else {
            t.initial_max_stream_data_uni
        },
    )
}

pub open spec fn may_send_all(ev: Seq<SpecTlsEvent>, g: Seq<Fr>) -> u64 {
    max_data(g, their_tp(ev).initial_max_data)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
/// STREAM frame `x`, sent after the frames `s`, is within the credit that the client's frames `g` and its parameters gave: its stream's,
/// that of all streams together, and for a stream we opened their number (RFC 9000 §4.1, §4.6).
pub open spec fn frame_within(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, s: Seq<Fr>, x: Fr) -> bool {
    x.f matches SpecFrame::Stream { stream_id, offset, data, .. } ==> {
        &&& stream_id % 4 == 3 ==> stream_id / 4 < max_streams(g, false, their_tp(ev).initial_max_streams_uni)
        &&& offset + data.len() <= may_send(ev, g, stream_id)
        &&& high_all(s.push(x)) <= may_send_all(ev, g)
    }
}

/// Frame `i` of packet `j` of the datagram `ps`, as `frame_ok` is asked of it.
pub open spec fn fr_at(ps: Seq<SpecOutPacket>, j: int, i: int) -> Fr {
    Fr { k: ps[j].kind, pn: ps[j].pn, now: 0, peer: arbitrary(), f: ps[j].frames[i] }
}

/// The frames sent before that one: those of the acts `a`, then those of its own datagram, sent at `now` to `to`.
pub open spec fn sent_before(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int) -> Seq<Fr> {
    frames_out(h, a) + frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i))
}

/// Each STREAM frame of the datagram `ps`, sent after the acts `a`, is within the credit those acts say the client gave.
pub open spec fn dgram_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> frame_within(
        tls(h, cfg, l, a).1,
        frames_in(h, a),
        sent_before(h, a, now, to, ps, j, i),
        #[trigger] fr_at(ps, j, i),
    )
}

/// All the stream data a life sent was within the client's credit when it was sent.
pub open spec fn credit_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_within(
        h,
        cfg,
        l,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    ))
}

} // verus!
