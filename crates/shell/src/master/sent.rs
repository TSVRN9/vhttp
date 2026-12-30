//! B. The wire, sent side: which datagrams may be sent (`sent_allowed`, `frame_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_abort;
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]
use h3::conn::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[allow(unused_imports)]
use quic::api::recovery::BURST;
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::pn::pn_len_ok;
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g};
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[allow(unused_imports)]
use quic::payload::PacketKind;

verus! {

/// Act `i` is a datagram whose packet `k` is a 1-RTT packet.
pub open spec fn one_rtt_at(a: Seq<Act>, i: int, k: int) -> bool {
    0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() && a[i]->Sent_ps[k].kind is OneRtt
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# Even when the spin bit is not disabled by
//# the administrator, endpoints MUST disable their use of the spin bit
//# for a random selection of at least one in every 16 network paths, or
//# for one in every 16 connection IDs,
/// The 1-RTT packets a life sent to one destination connection ID have one spin bit: what it says on a path is not the client's
/// bit reflected, nor anything else that changes (the RECOMMENDED way: a random value chosen independently for each ID).
#[verifier::opaque]
pub open spec fn dgrams_spun(l: Life) -> bool {
    forall|i: int, k: int, j: int, n: int|
        #[trigger] one_rtt_at(l.acts, i, k) && #[trigger] one_rtt_at(l.acts, j, n) && l.acts[i]->Sent_ps[k].dcid == l.acts[j]->Sent_ps[n].dcid ==> l.acts[i]->Sent_ps[k].spin
            == l.acts[j]->Sent_ps[n].spin
}

/// No frame of `ps` is a RESET_STREAM with H3_REQUEST_REJECTED on a stream that the acts `a` replied on.
#[verifier::opaque]
pub open spec fn unreplied(a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|k: int, n: int|
        0 <= k < ps.len() && 0 <= n < ps[k].frames.len() ==> ((#[trigger] ps[k].frames[n]) matches SpecFrame::ResetStream { stream_id, error_code, .. }
            ==> error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(a, stream_id))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// A stream that a life ever reset with H3_REQUEST_REJECTED is one that it never replied on, neither before the reset (which `frame_ok` asks)
/// nor after it.
#[verifier::opaque]
pub open spec fn resets_unreplied(l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> unreplied(l.acts, ps))
}

/// The same of datagrams by their packets.
#[verifier::opaque]
pub open spec fn spins_agree(s: Seq<Seq<SpecOutPacket>>) -> bool {
    forall|i: int, k: int, j: int, n: int|
        0 <= i < s.len() && 0 <= k < s[i].len() && 0 <= j < s.len() && 0 <= n < s[j].len() && (#[trigger] s[i][k]).kind is OneRtt && (#[trigger] s[j][n]).kind is OneRtt
            && s[i][k].dcid == s[j][n].dcid ==> s[i][k].spin == s[j][n].spin
}

/// The bytes `ps` protect to (RFC 9001 §5.3, §5.4), one after another (RFC 9000 §12.2).
pub open spec fn wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 || gens.len() != ps.len() {
        Seq::empty()
    } else {
        wire(h, cfg, l, a, ps.drop_last(), gens.drop_last()) + rfc_protect_g(
            ps.last(),
            keys_of(h, cfg, l, a, ps.last().kind, gens.last())->0.tx,
            gens.last() % 2 == 1,
        )
    }
}

/// `piece` is what `whole` holds from `offset`.
pub open spec fn is_piece(piece: Seq<u8>, whole: Seq<u8>, offset: u64) -> bool {
    offset + piece.len() <= whole.len() && piece == whole.subrange(offset as int, offset + piece.len())
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.4
//# A server that receives a request header field line, field value, or set of fields larger than it wishes to
//# process MUST respond with an appropriate 4xx (Client Error) status code.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// Of the reasons `rfc_h3_abort` has to stop reading request `id` with `c`, one to give up our answer too: the request's stream error; a GOAWAY
/// that excluded it; or, for a head HTTP/3 answers itself (431, 421, 501), H3_REQUEST_REJECTED when no response was written and the client's
/// SETTINGS allow none. H3_NO_ERROR only stops the client's sending, behind a whole answer.
pub open spec fn cuts_answer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, c: u64) -> bool {
    let t = h3_seen(h, l, a);
    ||| rfc_request_stream(t.req[id], h3_read(a, id).1).1 == Some(ReqError::Stream(c))
    ||| c == h3::codes::H3_REQUEST_REJECTED && t.goaways.len() > 0 && id >= t.goaways.last()
    ||| c == h3::codes::H3_REQUEST_REJECTED && !was_replied(a, id) && over_their_limit(h, cfg, l, a, id)
}

/// Frame `f` may be sent in a packet of kind `k`; `s` holds the frames sent before it, its own datagram's included.
pub open spec fn frame_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr,
    f: SpecFrame) -> bool {
    let g = frames_in(h, a);
    let (_, ev, _) = tls(h, cfg, l, a);
    match f {
        SpecFrame::Padding | SpecFrame::Ping => true,
        // C: the messages TLS wrote for this level, at their offsets
        SpecFrame::Crypto { offset, data } => is_piece(data, tls_messages(ev, level_of(k)), offset),
        // A, within the client's limits
        SpecFrame::Stream { stream_id, offset, data, fin } => {
            &&& answered(h, cfg, l, a, stream_id)
            //= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
            //# A sender MUST NOT send a STREAM or
            //# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
            //# any terminal state -- that is, after sending a RESET_STREAM frame.
            &&& !reset_by(s, stream_id)
            // nor in "Data Recvd", from the moment the last acknowledgment for it was read
            &&& !all_through(h, a, stream_id)
            &&& !told_first(h, a, f)
            &&& is_piece(data, l.out[stream_id], offset)
            &&& fin ==> stream_id % 4 == 0 && offset + data.len() == l.out[stream_id].len()
            // the control stream goes on past its SETTINGS, with a GOAWAY, only once the server was asked to stop
            &&& stream_id == 3 && offset + data.len() > ctrl_preamble().len() ==> (last_tick(a) matches Some(t) && stopped(h, t))
            &&& frame_within(ev, g, s, Fr { k, pn, now: 0, peer: arbitrary(), f })
        },
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
        //# A packet MUST NOT be acknowledged until packet protection has been
        //# successfully removed and all frames contained in the packet have been
        //# processed.
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.5
        //# An endpoint MUST NOT include delays that it
        //# does not control when populating the ACK Delay field in an ACK frame.
        SpecFrame::Ack(x) => {
            &&& frame_caused(a, g, k, f)
            // an Initial or Handshake packet is acknowledged at once (§13.2.1): no delay of ours
            &&& x.delay == if k is OneRtt {
                ack_delay_field(time_of(h, a), opened_time(h, a, k, x.largest), cfg.params@.ack_delay_exponent)
            } else {
                0
            }
        },
        // the client asked (STOP_SENDING, RFC 9000 §3.5), the request is one RFC 9114 has us abort, a GOAWAY that waits to be sent, or goes
        // with it, turns it away, the client reset it, or its SETTINGS allow no answer
        SpecFrame::ResetStream { stream_id, error_code, final_size } => {
            &&& stream_id % 4 == 0 && final_size == high(s, stream_id) && !all_through(h, a, stream_id)
            //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
            //# The content of a RESET_STREAM frame MUST NOT change when it is
            //# sent again.
            &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::ResetStream { stream_id: d, error_code: e, .. }
                ==> d == stream_id ==> e == error_code)
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
            //# If a client-initiated
            //# stream terminates without enough of the HTTP message to provide a
            //# complete response, the server SHOULD abort its response stream with
            //# the error code H3_REQUEST_INCOMPLETE.
            // (HTTP/3 judges what it has read of: a stream it read nothing of has no request to abort or to turn away)
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
            //# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
            //# that were partially or fully processed.
            &&& error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(a, stream_id)
            &&& echoes_stop(g, stream_id, error_code) || read_ids(a).contains(stream_id) && (rfc_h3_abort(
                h3_seen(h, l, a),
                stream_id,
                h3_read(a, stream_id).1,
                error_code,
            ) && cuts_answer(h, cfg, l, a, stream_id, error_code) || error_code == h3::codes::H3_REQUEST_REJECTED && turns_away(h, l, a, stream_id)) || reset_by(g, stream_id) && (error_code == h3::codes::H3_REQUEST_INCOMPLETE || error_code
                == h3::codes::H3_REQUEST_CANCELLED) || error_code == h3::codes::H3_REQUEST_CANCELLED && !was_replied(a, stream_id)
                && over_their_limit(h, cfg, l, a, stream_id)
        },
        SpecFrame::StopSending { stream_id, error_code } => stream_id % 4 == 0 && h3_read(a, stream_id).0 > 0 && (
        error_code == h3::codes::H3_NO_ERROR && answered(h, cfg, l, a, stream_id) || rfc_h3_abort(
            h3_seen(h, l, a),
            stream_id,
            h3_read(a, stream_id).1,
            error_code,
        ) || error_code == h3::codes::H3_REQUEST_REJECTED && turns_away(h, l, a, stream_id) || error_code == h3::codes::H3_REQUEST_CANCELLED && !was_replied(a, stream_id) && over_their_limit(h, cfg, l, a, stream_id)),
        // credit never shrinks (RFC 9000 §4.1); what we grant is ours to choose, and `asleep_ok` has it granted in time
        SpecFrame::MaxData(m) => m >= max_data(s, cfg.params@.initial_max_data),
        // the client has opened the stream, by a frame that names it or a later one of its type (RFC 9000 §3.2)
        SpecFrame::MaxStreamData { stream_id, max } => stream_id % 2 == 0 && !past_streams(cfg, s, stream_id) && max
            >= max_stream_data(s, stream_id, 0) && exists|i: int| 0 <= i < g.len() && (stream_of((#[trigger] g[i]).f) matches Some(x)
            && x % 4 == stream_id % 4 && x >= stream_id),
        SpecFrame::MaxStreams { bidi, max } => max >= max_streams(
            s,
            bidi,
            if bidi { cfg.params@.initial_max_streams_bidi } else { cfg.params@.initial_max_streams_uni },
        ),
        SpecFrame::DataBlocked(m) => m == may_send_all(ev, g),
        SpecFrame::StreamDataBlocked { stream_id, max } => !reset_by(s, stream_id) && !all_through(h, a, stream_id) && l.out.contains_key(stream_id) && max == may_send(ev, g, stream_id) && (
        stream_id % 4 == 3 ==> stream_id / 4 < max_streams(g, false, their_tp(ev).initial_max_streams_uni)),
        SpecFrame::StreamsBlocked { bidi, max } => !bidi && max == max_streams(g, false, their_tp(ev).initial_max_streams_uni),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
        //# The sequence number on
        //# each newly issued connection ID MUST increase by 1.
        // it names one ID, and the client holds no more than it allows
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, .. } => {
            &&& id_numbered(s, seq, cid)
            &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. }
                ==> (q == seq) == (d == cid))
            //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
            //# As a trivial example, this means the same connection ID
            //# MUST NOT be issued more than once on the same connection.
            // nor is it number 0, the one our long headers carry (those of this datagram too: our transport parameters name it)
            &&& !our_id(h, a, 0, cid) && !names_id(l.tp, cid)
            //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
            //# An endpoint MAY
            //# send connection IDs that temporarily exceed a peer's limit if the
            //# NEW_CONNECTION_ID frame also requires the retirement of any excess,
            //# by including a sufficiently large value in the Retire Prior To field.
            &&& our_seqs(s, g).insert(seq).filter(|q: u64| q >= retire_prior_to).len() <= their_tp(ev).active_connection_id_limit
        },
        SpecFrame::RetireConnectionId(_) => frame_caused(a, g, k, f),
        // eight bytes drawn at random, and anew each time: `fresh_ok`, `asks_anew`
        SpecFrame::PathChallenge(_) => true,
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# An endpoint MUST NOT send more than one PATH_RESPONSE frame in
        //# response to one PATH_CHALLENGE frame; see Section 13.3.
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# A PATH_RESPONSE frame MUST be sent on the network path where the
        //# PATH_CHALLENGE frame was received.
        SpecFrame::PathResponse(x) => times_at(s, f, to) < times_at(g, SpecFrame::PathChallenge(x), to),
        // the reason phrase tells nothing, and no more bytes than the client may see
        SpecFrame::ConnectionClose { app, error_code, frame_type, reason } => close_ok(h, cfg, l, a, k, app, error_code)
            && frame_type == 0 && reason.len() == 0,
        SpecFrame::HandshakeDone => k is OneRtt && hs_complete(h, cfg, l, a),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint SHOULD copy the error
//# code from the STOP_SENDING frame to the RESET_STREAM frame it sends,
//# but it can use any application error code.
/// The client stopped stream `id` and `c` answers its code: the same one, but H3_REQUEST_CANCELLED for H3_REQUEST_REJECTED,
/// which of an answered request would be a lie (RFC 9114 §4.1.1, quoted at `frame_ok`).
pub open spec fn echoes_stop(g: Seq<Fr>, id: u64, c: u64) -> bool {
    ||| c != h3::codes::H3_REQUEST_REJECTED && times_in(g, SpecFrame::StopSending { stream_id: id, error_code: c }) > 0
    ||| c == h3::codes::H3_REQUEST_CANCELLED && times_in(g, SpecFrame::StopSending { stream_id: id, error_code: h3::codes::H3_REQUEST_REJECTED }) > 0
}

/// ID `cid` may go out as number `seq` after the frames `s`: a number sent before, for the same ID, or the next.
pub open spec fn id_numbered(s: Seq<Fr>, seq: u64, cid: Seq<u8>) -> bool {
    &&& seq > 0 && (seqs_issued(s).contains(seq) || seq == seqs_issued(s).len())
    &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. } ==> q == seq
        ==> d == cid)
}

/// Every NEW_CONNECTION_ID frame of the packets `ps`, sent at `now` to `to` after the acts `a`, is `id_numbered`.
pub open spec fn dgram_numbered(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> ((#[trigger] fr_at(ps, j, i)).f matches
        SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(sent_before(h, a, now, to, ps, j, i), seq, cid))
}

/// B10 of the numbers of the connection IDs a life issued.
pub open spec fn ids_numbered(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_numbered(
        h,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    ))
}

/// What frame `f` of a packet of space `k` tells the client of its own packets, they said: `a` holds the acts before, `g` their frames.
/// A 1-RTT ACK's delay is `frame_ok`'s.
pub open spec fn frame_caused(a: Seq<Act>, g: Seq<Fr>, k: PacketKind, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Ack(x) => {
            &&& forall|n: u64| #[trigger] ack_contains(x, n) ==> was_opened(a, k, n)
            // the history has no ECN marks to report (RFC 9000 §13.4.1)
            &&& x.ecn is None
            // an Initial or Handshake packet is acknowledged at once (§13.2.1)
            &&& k is OneRtt || x.delay == 0
        },
        // an ID the client gave, or told us to retire (the frame that gave it may be lost: RFC 9000 §19.15)
        SpecFrame::RetireConnectionId(q) => q == 0 || told_to_retire(g, q) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches
            SpecFrame::NewConnectionId { seq, .. } && seq == q),
        _ => true,
    }
}

/// Every frame of the packets `ps`, sent after the acts `a`, is `frame_caused`.
pub open spec fn dgram_caused(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> frame_caused(a, frames_in(h, a), ps[j].kind, #[trigger] ps[j].frames[i])
}

/// B10 of the ACK and RETIRE_CONNECTION_ID frames of a life, but for a 1-RTT ACK's delay.
pub open spec fn causes_kept(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_caused(h, l.acts.take(n), ps))
}

/// Each PATH_RESPONSE of the act `x`, after `a`, answers a challenge from its address that nothing sent there before did.
#[verifier::opaque]
pub open spec fn echoes_ok(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { at, ps, .. } ==> forall|j: int, i: int|
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> ((#[trigger] ps[j].frames[i]) matches SpecFrame::PathResponse(y) ==> times_at(
            sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), SpecFrame::PathResponse(y), ev_peer(h[at])) < times_at(
            frames_in(h, a), SpecFrame::PathChallenge(y), ev_peer(h[at])))
}

/// B10 of the PATH_RESPONSE frames of a life.
pub open spec fn echoes_kept(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> echoes_ok(h, l.acts.take(i), #[trigger] l.acts[i])
}

/// Frame `x` carries byte `o` of stream `id`, or its end, at `o`.
pub open spec fn covers(x: Fr, id: u64, o: nat) -> bool {
    x.f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && offset <= o && (o < offset + data.len() || fin
        && o == offset + data.len())
}

/// A packet counted acknowledged carries what `carries` looks for.
pub open spec fn reached_them(h: Seq<Ev>, a: Seq<Act>, carries: spec_fn(Fr) -> bool) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && carries(#[trigger] frames_out(h, a)[i]) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send any of these frames from a terminal state
//# ("Data Recvd" or "Reset Recvd").
/// The client acknowledged our reset of stream `id`, or all we send on it with its end.
pub open spec fn all_through(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    ||| reached_them(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
    ||| exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n) && forall|o: nat| o <= n ==> #[trigger] byte_reached(h, a, id, o)
}

/// Frame `x` carries the first byte of the STREAM frame `f`, or, if `f` has no data, the end of its stream.
pub open spec fn says_first(x: Fr, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, .. } && (x.f matches SpecFrame::Stream { stream_id: d, offset: o, data: b, fin } && d == stream_id
        && if data.len() > 0 {
        o <= offset < o + b.len()
    } else {
        fin
    })
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A sender SHOULD avoid retransmitting information from packets once
//# they are acknowledged.
/// A packet that carried how `f` begins is acknowledged, and loss recovery took that in (`Counted`): an acknowledgment waits its turn for
/// that, one packet at a time, and what is sent until then may repeat.
pub open spec fn told_first(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame) -> bool {
    exists|i: int|
        0 <= i < frames_out(h, a).len() && says_first(#[trigger] frames_out(h, a)[i], f) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
            && is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

/// Byte `o` of stream `id`, or its end there, is acknowledged.
pub open spec fn byte_reached(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    reached_them(h, a, |x: Fr| covers(x, id, o))
}

pub open spec fn times_in(fs: Seq<Fr>, f: SpecFrame) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        times_in(fs.drop_last(), f) + if fs.last().f == f { 1nat } else { 0 }
    }
}

/// The frames equal to `f` on the path to the client's address `x`.
pub open spec fn times_at(fs: Seq<Fr>, f: SpecFrame, x: Addr) -> nat {
    times_in(fs.filter(|y: Fr| y.peer == x), f)
}

/// The sequence numbers of the IDs we issued and the client has not retired.
pub open spec fn our_seqs(s: Seq<Fr>, g: Seq<Fr>) -> Set<u64> {
    seqs_issued(s).filter(|q: u64| !(exists|i: int| 0 <= i < g.len() && (#[trigger] g[i]).f == SpecFrame::RetireConnectionId(q)))
}

/// Every sequence number issued: 0, the ID of our first packets, and NEW_CONNECTION_ID's.
pub open spec fn seqs_issued(s: Seq<Fr>) -> Set<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        set![0u64]
    } else {
        match s.last().f {
            SpecFrame::NewConnectionId { seq, .. } => seqs_issued(s.drop_last()).insert(seq),
            _ => seqs_issued(s.drop_last()),
        }
    }
}

/// The client's connection ID in our headers: the one its first packet carried, or one it issued.
pub open spec fn theirs(g: Seq<Fr>, a: Seq<Act>, c: Seq<u8>) -> bool {
    c == first_scid(a) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { cid, .. }
        && cid == c)
}

/// The client gave us ID `c` as its number `q`.
pub open spec fn is_seq(g: Seq<Fr>, a: Seq<Act>, q: u64, c: Seq<u8>) -> bool {
    q == 0 && c == first_scid(a) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. }
        && seq == q && cid == c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# If an endpoint receives a NEW_CONNECTION_ID frame that repeats a
//# previously issued connection ID with a different Stateless Reset
//# Token field value or a different Sequence Number field value, or if a
//# sequence number is used for different connection IDs, the endpoint
//# MAY treat that receipt as a connection error of type
//# PROTOCOL_VIOLATION.
/// The client gave the ID `c` under two numbers, which no client may (§5.1). A server need not notice.
pub open spec fn twice_given(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>) -> bool {
    exists|x: u64, y: u64| x != y && #[trigger] is_seq(frames_in(h, a), a, x, c) && #[trigger] is_seq(frames_in(h, a), a, y, c)
}

/// The client gave the ID of packet `p` as its number `s`, not retired by the acts `a`, nor by `p`.
pub open spec fn held_id(h: Seq<Ev>, a: Seq<Act>, p: SpecOutPacket, s: u64) -> bool {
    &&& is_seq(frames_in(h, a), a, s, p.dcid) && !we_retired(h, a, s)
    &&& forall|x: int| 0 <= x < p.frames.len() ==> #[trigger] p.frames[x] != SpecFrame::RetireConnectionId(s)
}

/// No frame of `p` retires the ID it goes under.
pub open spec fn retires_other(h: Seq<Ev>, a: Seq<Act>, p: SpecOutPacket) -> bool {
    forall|i: int| 0 <= i < p.frames.len() ==> ((#[trigger] p.frames[i]) matches SpecFrame::RetireConnectionId(q) ==> !is_seq(
        frames_in(h, a),
        a,
        q,
        p.dcid,
    ))
}

/// Packet `j` of `ps` is well-formed and may be sent.
pub open spec fn packet_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>, j: int) -> bool {
    let p = ps[j];
    let s = frames_out(h, a) + frames_of(now, to, ps.take(j));
    &&& protect_ok(p)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
    //# After an acknowledgment is received for a packet number space, the
    //# sender MUST use a packet number size able to represent more than
    //# twice as large a range as the difference between the largest
    //# acknowledged packet number and the packet number being sent.
    &&& pn_len_ok(p.pn, top_named(frames_in(h, a), p.kind), p.pn_len as nat)
    // the keys are ones the client has, or gets from the handshake bytes sent before
    // (nor ones of a space that the handshake's end took for good, whatever TLS refused since)
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !space_done(h, cfg, l, a, p.kind)
    &&& gen_ok(h, cfg, l, a, p, gens[j])
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
    //# If the total number of encrypted packets with the same key
    //# exceeds the confidentiality limit for the selected AEAD, the endpoint
    //# MUST stop using those keys.
    &&& sealed(a, p.kind, gens[j]) < conf_limit()
    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# A QUIC endpoint MUST NOT reuse a packet number within the same packet
    //# number space in one connection.
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == p.kind ==> pkts(h, a)[i].pn < p.pn
    &&& forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != p.kind && ps[i].dcid == p.dcid
    // a short header has no length, so nothing can follow it (RFC 9000 §12.2)
    &&& forall|i: int| 0 <= i < j ==> !((#[trigger] ps[i]).kind is OneRtt)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
    //# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
    //# NOT refer to the Destination Connection ID field of the packet in
    //# which the frame is contained.
    // an ID that the client gave under two numbers may go by the other one, if that is not retired, be it by this packet
    &&& retires_other(h, a, p) || exists|s: u64| #[trigger] held_id(h, a, p, s)
    // a close may still go out with an ID the client took back, but to no other address than any packet might (§9.5)
    &&& cid_for(h, a, p.dcid, to) || theirs(frames_in(h, a), a, p.dcid) && id_goes(h, a, p.dcid, to) && forall|i: int| 0 <= i < p.frames.len() ==> (
    #[trigger] p.frames[i]) is ConnectionClose
    &&& p.kind is OneRtt || tp_ok(h, cfg, l, p.scid)
    &&& forall|i: int| 0 <= i < p.frames.len() ==> frame_ok(
        h,
        cfg,
        l,
        a,
        s + frs(p.kind, p.pn, now, to, p.frames.take(i)),
        p.kind,
        p.pn,
        to,
        #[trigger] p.frames[i],
    )
}

/// The highest key generation used on 1-RTT packets sent, and opened.
pub open spec fn gen_sent(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let r = gen_sent(a.drop_last());
        match a.last() {
            Act::Sent { ps, gens, .. } if ps.len() > 0 && gens.len() == ps.len() && ps.last().kind is OneRtt && gens.last() > r => gens.last(),
            _ => r,
        }
    }
}

pub open spec fn gen_got(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let r = gen_got(a.drop_last());
        match a.last() {
            Act::Opened { gen, p, .. } if p.kind is OneRtt && gen > r => gen,
            _ => r,
        }
    }
}

/// A packet sent with key generation `n` is acknowledged.
pub open spec fn gen_acked(h: Seq<Ev>, a: Seq<Act>, n: nat) -> bool {
    exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
            && a[i]->Sent_gens[j] == n && ack_got(h, a, PacketKind::OneRtt, a[i]->Sent_ps[j].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# If a packet is successfully processed using the next key and IV, then
//# the peer has initiated a key update.
/// The key generation of a 1-RTT packet: the last one used or opened, or the next when it may be begun or the client began it.
pub open spec fn gen_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecOutPacket, g: nat) -> bool {
    p.kind is OneRtt ==> {
        let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
        g == n || g == n + 1 && (hs_complete(h, cfg, l, a) && gen_acked(h, a, n) || exists|at: int, off: nat, seen: nat| #[trigger]
            authentic(h, cfg, l, a, at, off, seen, g))
    }
}

/// The highest key generation used on 1-RTT packets, sent or opened.
pub open spec fn gen_used(a: Seq<Act>) -> nat {
    if gen_got(a) > gen_sent(a) {
        gen_got(a)
    } else {
        gen_sent(a)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a length,
//# so it can only be the last packet included in a UDP datagram.
/// The datagram holds a packet, and a 1-RTT packet only as its last: `sent_allowed` asks it of each.
pub open spec fn shape_ok(ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    ps.len() > 0 && gens.len() == ps.len() && forall|j: int| 0 <= j < ps.len() - 1 ==> !((#[trigger] ps[j]).kind is OneRtt)
}

/// So every datagram sent.
pub open spec fn shaped(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, gens, .. } ==> shape_ok(ps, gens))
}

/// B4 of the datagram `ps`, and its shape (`shape_ok`).
pub open spec fn gens_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& shape_ok(ps, gens)
    &&& forall|j: int| 0 <= j < ps.len() ==> gen_ok(h, cfg, l, a, #[trigger] ps[j], gens[j])
}

/// The 1-RTT packet at `off` of the datagram `h[at]`, received by now, was protected with the keys of generation `g`; it need not
/// have been taken: it may be a duplicate, or an error.
pub open spec fn authentic(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, seen: nat, g: nat) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv && ev_now(h[at]) <= time_of(h, a)
    &&& packet_at(ev_data(h[at]), off)
    &&& seen <= a.len()
    &&& match unprotected(h, cfg, l, a, ev_data(h[at]), off, PacketKind::OneRtt, g, largest_opened(a.take(seen as int), PacketKind::OneRtt)) {
        Ok((p, _)) => p is Some,
        Err(_) => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address and MUST initiate path validation
//# (Section 8.2) to verify the peer's ownership of the address if
//# validation is not already underway.
/// `ps` only closes, for a frame of the packet that act `n` opened (`frame_closed`), and `to` is where the connection was before that packet: the server
/// permitted no migration for it. Since then it did nothing but close.
#[verifier::opaque]
pub open spec fn stays_to_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    &&& only_closes(ps)
    &&& exists|n: int, i: int, c: u64| #[trigger] frame_closed(h, cfg, l, a, n, i, c) && 0 < n && !works_on(a, n + 1) && to == current_path(h, cfg, l, a.take(n))
        && closes_with(ps, c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// `ps` only closes, and `to` is the address validated last, the one an earlier close went to having since failed its validation: a closing connection
/// reverts like any other, and says its CONNECTION_CLOSE there.
#[verifier::opaque]
pub open spec fn reverts_to_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    &&& only_closes(ps)
    &&& Some(to) == last_valid(h, cfg, l, a, a.len())
    &&& exists|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) matches Act::Sent { at, ps: qs, .. } && only_closes(qs) && path_failed(h, cfg, l, a, ev_peer(h[at])))
}

/// Each CONNECTION_CLOSE in `ps` has the transport's code `c`.
pub open spec fn closes_with(ps: Seq<SpecOutPacket>, c: u64) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> (#[trigger] ps[m].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app
        && error_code == c)
}

/// B: the datagram `h[at]` is these packets, and may be sent.
pub open spec fn sent_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    let to = ev_peer(h[at]);
    let now = ev_now(h[at]);
    let d = ev_data(h[at]);
    let some = exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames);
    let counts = exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(now, to, ps[i])).counts;
    let ends = ending(h, cfg, l, a);
    &&& 0 <= at < h.len() && h[at] is Sent && now == time_of(h, a)
    &&& ps.len() > 0 && gens.len() == ps.len()
    &&& d == wire(h, cfg, l, a, ps, gens)
    // everything the account rests on happened before
    &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    &&& forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, now, to, ps, #[trigger] gens_at(gens, j), j)
    &&& forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[j])
    &&& asks_anew(h, l, a, at, ps)
    // sizes (RFC 9000 §14.1)
    &&& d.len() <= quic::datagram::MAX_DATAGRAM && d.len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size
    &&& (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> d.len()
        >= MIN_INITIAL_DATAGRAM
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
    //# to at least the smallest allowed maximum datagram size of 1200 bytes,
    //# unless the anti-amplification limit for the path does not permit
    //# sending a datagram of this size.
    // and §8.2.2 the same of a PATH_RESPONSE
    &&& (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> d.len() >= MIN_INITIAL_DATAGRAM || !(validated(h, a, to) || full_fits(h, a, at as nat, to))
    // only to an address the client has used, and to one not validated at most three times what came from it
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to || a[i]
        is Refused && ev_peer(h[a[i]->Refused_at]) == to)
    // and from the server's address the connection began at (`stays_home`)
    &&& at_home(h, a, to)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
    //# If the recipient permits the migration, it MUST send subsequent
    //# packets to the new peer address and MUST initiate path validation
    //# (Section 8.2) to verify the peer's ownership of the address if
    //# validation is not already underway.
    // "if": one that closes for the packet that would have moved it permits none (`stays_to_close`)
    // nor does a close for a failed address stop the revert (`reverts_to_close`)
    &&& to == current_path(h, cfg, l, a) || stays_to_close(h, cfg, l, a, to, ps) || reverts_to_close(h, cfg, l, a, to, ps) || forall|i: int|
        0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
    &&& amp_ok(h, cfg, l, a, at)
    //= https://www.rfc-editor.org/rfc/rfc9002#section-7
    //# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
    //# (see Appendix B.2) to be larger than the congestion window, unless
    //# the packet is sent on a PTO timer expiration (see Section 6.2) or
    //# when entering recovery (see Section 7.3.2).
    &&& counts ==> losses_counted(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd || probes(h, a) > 0 && can_probe(ps)
    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
    //# Senders MUST either use pacing or limit such bursts.
    &&& counts ==> burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
    //# All probe packets sent on a PTO MUST be ack-eliciting.
    // so what a PTO lets past the window and the burst limit is (`can_probe`)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
    //# An endpoint MUST NOT send a non-ack-eliciting packet in response to a
    //# non-ack-eliciting packet, even if there are packet gaps that precede
    //# the received packet.
    // a CONNECTION_CLOSE answers nothing: it has a reason of its own (`close_ok`)
    &&& some || only_closes(ps) || acks_news(a, ps)
    // D: once it is ending, only its close, and at most one if the client closed, but for an error that came first (RFC 9000 §10.2.2)
    &&& ends ==> forall|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose
    &&& closed_by_them(h, a) ==> after_theirs(h, cfg, l, a, ps)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# An endpoint in the closing state sends a packet containing a
    //# CONNECTION_CLOSE frame in response to any incoming packet that it
    //# attributes to the connection.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# An endpoint SHOULD limit the rate at which it generates packets in
    //# the closing state.
    &&& closed_by_us(h, a) is Some ==> heard_since(h, l, a, at)
    &&& !was_reset(a) && !spent(h, cfg, l, a)
}

/// `ps` acknowledges packets of a kind of which an ack-eliciting one came since the last ACK frame we sent for that kind.
pub open spec fn acks_news(a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int, j: int| #[trigger] news_at(a, ps, i, j)
}

/// Packet `j` of `ps` acknowledges the ack-eliciting packet act `i` opened, by number, and no packet of its kind since held an ACK frame.
pub open spec fn news_at(a: Seq<Act>, ps: Seq<SpecOutPacket>, i: int, j: int) -> bool {
    &&& 0 <= i < a.len() && 0 <= j < ps.len()
    &&& a[i] matches Act::Opened { p, .. } && p.kind == ps[j].kind && eliciting(p.frames) && acks_number(ps[j], p.pn)
    &&& forall|n: int, m: int| #![trigger a[n]->Sent_ps[m]]
        i < n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len() && a[n]->Sent_ps[m].kind == ps[j].kind ==> !holds_ack(
            a[n]->Sent_ps[m],
        )
}

pub open spec fn acks_number(p: SpecOutPacket, pn: u64) -> bool {
    exists|i: int| 0 <= i < p.frames.len() && ((#[trigger] p.frames[i]) matches SpecFrame::Ack(x) && ack_contains(x, pn))
}

pub open spec fn holds_ack(p: SpecOutPacket) -> bool {
    exists|i: int| 0 <= i < p.frames.len() && (#[trigger] p.frames[i]) is Ack
}

/// A datagram attributed to the connection came after the last one it sent, before `h[at]`.
pub open spec fn heard_since(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|r: int| last_sent(a) < r < at && (#[trigger] h[r]) is Recv && came_for(h, l, r)
}

/// `sent_allowed`'s clause of a close said again, over the whole life.
pub open spec fn closes_kept(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> closed_by_us(h, l.acts.take(i)) is Some
        ==> heard_since(h, l, l.acts.take(i), at))
}

/// The position of the last datagram sent.
pub open spec fn last_sent(a: Seq<Act>) -> int
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Sent { at, .. } => at,
            _ => last_sent(a.drop_last()),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// A probe may go to the client: its address is validated, or was sent less than three times what came from it by the end of this turn. What
/// came is all that is the connection's (`bytes_for`), as in the limit itself (`amp_ok`): a datagram to an ID drawn for it and not told yet, too.
pub open spec fn probe_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let to = current_path(h, cfg, l, a);
    validated(h, a, to) || bytes_to(h, a, to) < 3 * bytes_for(h, l, turn_end(h, a), to)
}

/// No probe timeout of the connection expired while the amplification limit let nothing go (RFC 9002 §6.2.2.1).
#[verifier::opaque]
pub open spec fn probes_let(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Pto ==> probe_let(h, cfg, l, l.acts.take(i))
}

/// Where the turn that the connection is in after `a` ends in the history.
pub open spec fn turn_end(h: Seq<Ev>, a: Seq<Act>) -> nat {
    match last_tick(a) {
        Some(t) => next_clock(h, t) as nat,
        None => h.len(),
    }
}

/// The amplification limit lets a datagram of 1200 bytes go to `to`, as of the first `n` events.
pub open spec fn roomy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, to: Addr) -> bool {
    validated(h, a, to) || bytes_to(h, a, to) + MIN_INITIAL_DATAGRAM <= 3 * bytes_from(h, cfg, l, n, to)
}

/// The limit lets a datagram of 1200 bytes go to `to` though it is not validated: what came from there by the first `n` events in datagrams
/// that opened (`bytes_opened`) is enough for it. No more than 2^64 bytes go to an address that is not validated.
pub open spec fn full_fits(h: Seq<Ev>, a: Seq<Act>, n: nat, to: Addr) -> bool {
    let b = bytes_to(h, a, to) + MIN_INITIAL_DATAGRAM;
    b <= 3 * bytes_opened(h, a, n, to) && b <= u64::MAX
}

/// What each byte of a pool of random bytes is for, by its offset: no two uses share a byte, and none of what is sent is
/// what TLS makes its secrets from (`tls_rand`).
pub enum Use {
    /// A connection ID: 8 bytes, a draw or a spare.
    Id,
    /// PATH_CHALLENGE data.
    Challenge,
}

/// Where in a draw's bytes a value for use `u` may start: in the first of its two pools, or in the second.
pub open spec fn spot(u: Use, o: int) -> bool {
    pool_spot(u, o) || pool_spot(u, o - crate::io::RAND_POOL)
}

/// The same within one pool.
pub open spec fn pool_spot(u: Use, o: int) -> bool {
    match u {
        Use::Id => exists|c: int| 0 <= c < n_cands() && #[trigger] cand_off(c) == o,
        Use::Challenge => exists|i: int, j: int| 0 <= i < 3 && 0 <= j < 4 && o == #[trigger] chal_off(i, j),
    }
}

pub open spec fn chal_off(i: int, j: int) -> int {
    quic::conn::RAND_LEN * i + 96 + 8 * j
}

/// `x` is what `h[q]` drew at offset `o` for use `u`, before `h[at]`.
pub open spec fn drawn_at(h: Seq<Ev>, at: int, u: Use, x: Seq<u8>, q: int, o: int) -> bool {
    // the draw of a turn: the one before every clock read makes the server's own keys (`Server::boot`)
    &&& 0 <= q < at && tick_of(h, q) > 0
    &&& spot(u, o) && 0 <= o && o + x.len() <= ev_rand(h[q]).len()
    &&& x.len() == 8
    &&& x == ev_rand(h[q]).subrange(o, o + x.len())
}

/// `x` was drawn by the operating system's random source for use `u`, before `h[at]`.
pub open spec fn was_drawn(h: Seq<Ev>, at: int, u: Use, x: Seq<u8>) -> bool {
    exists|q: int, o: int| #[trigger] drawn_at(h, at, u, x, q, o)
}

/// The same, by the draw of the turn that `h[at]` is in.
pub open spec fn drawn_now(h: Seq<Ev>, at: int, u: Use, x: Seq<u8>) -> bool {
    exists|q: int, o: int| #[trigger] drawn_at(h, at, u, x, q, o) && tick_of(h, q) == tick_of(h, at)
}

pub open spec fn ev_rand(e: Ev) -> Seq<u8> {
    match e {
        Ev::Rand { bytes } => bytes,
        _ => Seq::empty(),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// Connection IDs (RFC 9000 §5.1) and path challenges are random; a connection ID goes out with the reset token our static
/// key gives it (§10.3.2); and each draw of challenge data is for one address (`l.chals`), so that only what that address
/// received can validate it.
pub open spec fn fresh_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecOutPacket) -> bool {
    &&& p.kind is OneRtt || was_drawn(h, at, Use::Id, p.scid)
    &&& forall|i: int| 0 <= i < p.frames.len() ==> match #[trigger] p.frames[i] {
        SpecFrame::NewConnectionId { cid, reset_token, .. } => was_drawn(h, at, Use::Id, cid) && reset_token == rfc_reset_token(cfg.reset_key, cid),
        SpecFrame::PathChallenge(x) => exists|q: int, o: int| #[trigger] drawn_at(h, at, Use::Challenge, x, q, o) && l.chals.contains_pair(
            (q, o),
            ev_peer(h[at]),
        ),
        _ => true,
    }
}

/// `ds` are draws of the data `x` for a challenge to the address `to`, each at a place of its own, before `h[at]`.
pub open spec fn draws_for(h: Seq<Ev>, l: Life, at: int, x: Seq<u8>, to: Addr, ds: Seq<(int, int)>) -> bool {
    &&& ds.no_duplicates()
    &&& forall|i: int| 0 <= i < ds.len() ==> l.chals.contains_pair(#[trigger] ds[i], to) && drawn_at(h, at, Use::Challenge, x, ds[i].0, ds[i].1)
}

/// The data `x` was drawn for a challenge to `to` more than `n` times.
pub open spec fn drawn_past(h: Seq<Ev>, l: Life, at: int, x: Seq<u8>, to: Addr, n: nat) -> bool {
    exists|ds: Seq<(int, int)>| #[trigger] draws_for(h, l, at, x, to, ds) && ds.len() > n
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# PATH_CHALLENGE frames include a different
//# payload each time they are sent.
/// Each PATH_CHALLENGE of the datagram `h[at]`, the packets `ps` sent after the acts `a`, has data drawn for it: fewer with the same data
/// went to its address before than were drawn for it. Two draws may give the same eight bytes by chance (one in 2^64), and then both go.
pub open spec fn asks_anew(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> ((#[trigger] ps[j].frames[i]) matches SpecFrame::PathChallenge(x)
        ==> drawn_past(h, l, at, x, to, times_at(sent_before(h, a, now, to, ps, j, i), ps[j].frames[i], to)))
}

/// Act `x` rests on nothing after `h[at]`.
pub open spec fn before(x: Act, at: int) -> bool {
    match x {
        Act::Tick { at: b } => b < at,
        Act::Opened { at: b, .. } => b < at,
        Act::Refused { at: b, .. } => b < at,
        Act::Reset { at: b } => b < at,
        Act::Tls { rand, .. } => rand < at,
        Act::Sent { at: b, .. } => b < at,
        _ => true,
    }
}

pub open spec fn gens_at(gens: Seq<nat>, j: int) -> Seq<nat> {
    gens
}

} // verus!
