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

/// The event from which what came from `from` counts again, by the acts `a`: the clock read of the turn that last forgot its path, 0 if
/// none did.
pub open spec fn forgot_at(a: Seq<Act>, from: Addr) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else if a.last() == (Act::Dropped { to: from }) {
        match last_tick(a) {
            Some(t) if t >= 0 => t as nat,
            _ => 0,
        }
    } else {
        forgot_at(a.drop_last(), from)
    }
}

/// `bytes_from` since the path to `from` was last forgotten (`Act::Dropped`), as `challenges_to` counts: a server that no longer has the
/// path knows nothing of what came on it (RFC 9000 §9.3 leaves the number of paths kept to it), and §8.1 is a limit, not a duty to send.
pub open spec fn bytes_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, from: Addr) -> nat {
    let all = bytes_from(h, cfg, l, n, from);
    let k = forgot_at(a, from);
    let before = bytes_from(h, cfg, l, if k < n { k } else { n }, from);
    if before <= all {
        (all - before) as nat
    } else {
        0
    }
}

/// By the acts `a` a packet of the datagram `h[k]`, which came from `from`, was opened.
pub open spec fn opened_from(h: Seq<Ev>, a: Seq<Act>, from: Addr, k: int) -> bool {
    &&& 0 <= k < h.len() && h[k] is Recv && ev_peer(h[k]) == from
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == k)
}

/// The first such datagram at `k` or later, `n` if there is none before it.
pub open spec fn first_opened(h: Seq<Ev>, a: Seq<Act>, from: Addr, k: nat, n: nat) -> nat
    decreases n - k,
{
    if k >= n {
        n
    } else if opened_from(h, a, from, k as int) {
        k
    } else {
        first_opened(h, a, from, k + 1, n)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
/// What `close_fits`, and no other clause, counts as received from `from`. From the address the life began at: `bytes_since`. From any
/// other: what came from the first datagram of it in which the connection opened a packet (that datagram whole), after the path there
/// was last forgotten. §8.1 counts every datagram attributed to the connection, those before that one too; a server that has no path to
/// an address has nowhere to count them, and this follows quinn and ngtcp2, which count a new path from the datagram that makes it. The
/// limit itself, three times what was received, is the same: a close that fits by this smaller count fits by §8.1's too, and only of
/// such a one does the statement say that it may not be left unsaid.
pub open spec fn bytes_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, from: Addr) -> nat {
    if from == ev_peer(h[born(l)]) {
        bytes_since(h, cfg, l, a, n, from)
    } else {
        let k = forgot_at(a, from);
        let q = first_opened(h, a, from, if k < n { k } else { n }, n);
        let (all, before) = (bytes_from(h, cfg, l, n, from), bytes_from(h, cfg, l, q, from));
        if before <= all {
            (all - before) as nat
        } else {
            0
        }
    }
}

/// The bytes received from `from`, in the first `n` events, in the datagrams of which the connection opened a packet by `a`: they are the
/// connection's beyond doubt, and from an address the client has used.
pub open spec fn bytes_opened(h: Seq<Ev>, a: Seq<Act>, n: nat, from: Addr) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        bytes_opened(h, a, (n - 1) as nat, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at
                == n - 1) => bytes.len(),
            _ => 0,
        }
    }
}

/// An ID drawn for the connection, by its place in `l.ids`, before `h[at]`: whether the client was told of it, and whether it retired
/// it since, is no matter, for the ID leads to this connection and to no other.
pub open spec fn id_drawn_by(h: Seq<Ev>, l: Life, at: int, c: Seq<u8>) -> bool {
    exists|n: u64, o: int| l.ids.contains_key(n) && #[trigger] drawn_at(h, at, Use::Id, c, l.ids[n].0, o)
}

/// No packet was opened after a Handshake packet.
pub open spec fn hs_ends(a: Seq<Act>) -> bool {
    forall|i: int, j: int| 0 <= i < j < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake) ==> !((
    #[trigger] a[j]) is Opened)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
/// The ID `c` attributes the datagram `h[at]` to connection `l`: one drawn for it, or the client's first, by which the connection may
/// be found until it goes on from a Handshake packet (that packet may be the one that ended it).
pub open spec fn attributed(h: Seq<Ev>, l: Life, at: int, c: Seq<u8>) -> bool {
    id_drawn_by(h, l, at, c) || c == l.odcid && match until_tick(l, tick_of(h, at)) {
        Some(a) => hs_ends(a),
        None => tick_of(h, at) < born(l) < at,
    }
}

/// The datagram `h[at]` is `l`'s: it began the connection, or its Destination Connection ID says so.
pub open spec fn came_for(h: Seq<Ev>, l: Life, at: int) -> bool {
    at == born(l) || (dcid_of(ev_data(h[at])) matches Some(c) && attributed(h, l, at, c))
}

/// The bytes received from `from`, in the first `n` events, in datagrams attributed to this connection: what the amplification limit
/// counts. `bytes_from` counts less, those whose ID the client may use, and is what an excuse for silence may rest on.
pub open spec fn bytes_for(h: Seq<Ev>, l: Life, n: nat, from: Addr) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        bytes_for(h, l, (n - 1) as nat, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && came_for(h, l, n - 1) => bytes.len(),
            _ => 0,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// B6, of the datagram `h[at]`, after `a`.
pub open spec fn amp_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    let to = ev_peer(h[at]);
    validated(h, a, to) || token_from(h, cfg, l, to) || bytes_to(h, a, to) + ev_data(h[at]).len() <= 3 * bytes_for(h, l, at as nat, to)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# token for its own address (see Section 8.1.4) and the client is able
//# to return that token, it proves to the server that it received the
//# token.
/// The client's first datagram came from `to` with a token that a Retry of ours had given that address, so that it reads what is sent there.
/// The limit does not hold then. A server may keep to it all the same: what excuses it from sending (`validated`, `probe_let`) does not read this.
pub open spec fn token_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, to: Addr) -> bool {
    token_in(h, cfg, born(l)) is Valid && ev_peer(h[born(l)]) == to
}

/// B6: every datagram of the connection's is within the limit. `sent_allowed` asks it of each (`critic::amp`).
pub open spec fn amp_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> amp_ok(h, cfg, l, l.acts.take(i), at))
}

/// The server's address in `x`, a path's two ends, is the one the connection began at: where the first datagram of `a` came to.
pub open spec fn at_home(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    a.len() > 0 ==> x.local == ev_peer(h[match a[0] {
        Act::Opened { at, .. } => at,
        Act::Refused { at, .. } => at,
        _ => 0,
    }]).local
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9
//# If the peer sent the disable_active_migration transport parameter, an
//# endpoint also MUST NOT send packets (including probing packets; see
//# Section 9.1) from a different local address to the address the peer
//# used during the handshake, unless the endpoint has acted on a
//# preferred_address transport parameter from the peer.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# An endpoint that receives this transport
//# parameter MUST NOT use a new local address when sending to the
//# address that the peer used during the handshake.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6
//# Migrating a connection to a new server address mid-connection is not
//# supported by the version of QUIC specified in this document.
/// Every datagram of the connection's leaves from the server's address that it began at, whatever the client's parameters say.
/// `sent_allowed` asks it of each (`critic::homes`).
pub open spec fn stays_home(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> at_home(h, l.acts, ev_peer(h[at])))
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
    ||| answered_in(h, since_drop(h, a, to), to, false)
}

/// `a` without the datagrams it sent `to`.
#[verifier::opaque]
pub open spec fn unsent_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        match a.last() {
            Act::Sent { at, .. } if ev_peer(h[at]) == to => unsent_to(h, a.drop_last(), to),
            _ => unsent_to(h, a.drop_last(), to).push(a.last()),
        }
    }
}

/// `a` as the path to `to` has it since it was last forgotten: a challenge sent `to` before that is forgotten too. What went
/// to another address stays: that one's challenges are forgotten with its own path only.
pub open spec fn since_drop(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else if a.last() == (Act::Dropped { to }) {
        unsent_to(h, a.drop_last(), to)
    } else {
        since_drop(h, a.drop_last(), to).push(a.last())
    }
}

/// The data of the PATH_CHALLENGE frames of `fs`, in order, each with `full`.
pub open spec fn asks_in(fs: Seq<Fr>, full: bool) -> Seq<(Seq<u8>, bool)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        asks_in(fs.drop_last(), full) + match fs.last().f {
            SpecFrame::PathChallenge(d) => seq![(d, full)],
            _ => Seq::empty(),
        }
    }
}

/// The PATH_CHALLENGEs that `a` sent `to`, oldest first: the data of each, and whether its datagram had 1200 bytes.
pub open spec fn asks_sent_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> Seq<(Seq<u8>, bool)>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        asks_sent_to(h, a.drop_last(), to) + match a.last() {
            Act::Sent { at, ps, .. } if ev_peer(h[at]) == to => asks_in(frames_of(ev_now(h[at]), to, ps), ev_data(h[at]).len() >= 1200),
            _ => Seq::empty(),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// `d` is of the newest PATH_CHALLENGE that `a` sent `to`, or of one of the `quic::path::MAX_PAST` before it; with `full`, of
/// one of those that went in 1200 bytes. An answer to an older one is to a validation abandoned long since.
pub open spec fn counted_at(h: Seq<Ev>, a: Seq<Act>, to: Addr, d: Seq<u8>, full: bool) -> bool {
    let s = asks_sent_to(h, a, to);
    exists|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && (#[trigger] s[k]).0 == d && (full ==> s[k].1)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE frame
//# so that it can associate the peer's response with the corresponding
//# PATH_CHALLENGE.
/// An address other than `to` has a challenge with the data `d` that still counts.
#[verifier::opaque]
pub open spec fn counted_elsewhere(h: Seq<Ev>, a: Seq<Act>, to: Addr, d: Seq<u8>) -> bool {
    exists|x: Addr| x != to && #[trigger] counted_at(h, since_drop(h, a, x), x, d, false)
}

/// An answer with the data `d` counts for `to` after `a`: `to` was sent it among its newest (`counted_at`), and no other
/// address was. One whose data two addresses were sent cannot be associated with one challenge, so it counts for neither.
pub open spec fn answer_counts(h: Seq<Ev>, a: Seq<Act>, to: Addr, d: Seq<u8>, full: bool) -> bool {
    &&& counted_at(h, a, to, d, full)
    &&& !counted_elsewhere(h, a, to, d)
}

/// A packet `a` opened answered a challenge that still counted then (`answer_counts`, of the acts before it).
#[verifier::opaque]
pub open spec fn answered_in(h: Seq<Ev>, a: Seq<Act>, to: Addr, full: bool) -> bool {
    exists|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h, a.take(i), to, d, full)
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
