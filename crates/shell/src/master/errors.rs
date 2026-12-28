//! D. Errors: when a connection must end, may end, and with what code (`broken`, `close_ok`, `spent`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[cfg(verus_keep_ghost)]
use h3::conn::critical;
#[cfg(verus_keep_ghost)]
use h3::conn::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::goaway_frames;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_requests::no_internal;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;
#[cfg(verus_keep_ghost)]
use h3::uni::kind_of_bytes;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::{conf_limit, integ_limit, ku_close_at};
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecPlain;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The connection IDs the client has issued and we have neither been told to retire, by any frame, nor retired (`s`: the
/// frames sent): their sequence numbers.
pub open spec fn their_seqs(g: Seq<Fr>, s: Seq<Fr>) -> Set<u64> {
    seqs_issued(g).filter(
        |q: u64| !told_to_retire(g, q) && !(exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).f == SpecFrame::RetireConnectionId(q)),
    )
}

pub open spec fn told_to_retire(g: Seq<Fr>, q: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && q
        < retire_prior_to)
}

/// The sequence numbers of the client's IDs that it told us to retire in `g`. They go up by 1 (RFC 9000 §5.1.1), so each number below a
/// Retire Prior To is one it issued, though the frame that did may not have come yet.
pub open spec fn told_seqs(g: Seq<Fr>) -> Set<int> {
    vstd::set_lib::set_int_range(0, u64::MAX + 1).filter(|q: int| told_to_retire(g, q as u64))
}

/// The client reset stream `id`.
pub open spec fn reset_by(g: Seq<Fr>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
}

pub open spec fn stopped_by(g: Seq<Fr>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
}

/// We have opened no stream with this server-initiated ID.
pub open spec fn never_opened(s: Seq<Fr>, id: u64) -> bool {
    forall|i: int| 0 <= i < s.len() ==> stream_of((#[trigger] s[i]).f) != Some(id)
}

/// The client may open no stream with this ID: it is at or past the limit we gave (RFC 9000 §4.6).
pub open spec fn past_streams(cfg: SpecConfig, s: Seq<Fr>, id: u64) -> bool {
    ||| id % 4 == 0 && id / 4 >= max_streams(s, true, cfg.params@.initial_max_streams_bidi)
    ||| id % 4 == 2 && id / 4 >= max_streams(s, false, cfg.params@.initial_max_streams_uni)
}

/// The final size of stream `id` is known to be `n`.
pub open spec fn final_size(g: Seq<Fr>, id: u64, n: nat) -> bool {
    ended_at(g, id, n) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::ResetStream {
        stream_id,
        final_size,
        ..
    } && stream_id == id && final_size == n)
}

/// The credit the client has on its stream `id` from our transport parameters.
pub open spec fn first_window(cfg: SpecConfig, id: u64) -> u64 {
    if id % 4 == 0 {
        cfg.params@.initial_max_stream_data_bidi_remote
    } else {
        cfg.params@.initial_max_stream_data_uni
    }
}

/// Data, or a final size, up to `e` on stream `id` breaks a rule with code `c`; `last`: it is the final size.
pub open spec fn data_broken(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, id: u64, e: nat, last: bool, c: u64) -> bool {
    let window = first_window(cfg, id);
    let more: nat = if e > high(g, id) { (e - high(g, id)) as nat } else { 0 };
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
    //# An endpoint MUST terminate the connection with error
    //# STREAM_STATE_ERROR if it receives a STREAM frame for a locally
    //# initiated stream that has not yet been created, or for a send-only
    //# stream.
    ||| c == STREAM_STATE_ERROR && (id % 4 == 3 || id % 4 == 1 && never_opened(s, id))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
    //# An endpoint
    //# that receives a frame with a stream ID exceeding the limit it has
    //# sent MUST treat this as a connection error of type
    //# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
    ||| c == STREAM_LIMIT_ERROR && past_streams(cfg, s, id)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
    //# A receiver MUST close the connection with an error of type
    //# FLOW_CONTROL_ERROR if the sender violates the advertised connection
    //# or stream data limits; see Section 11 for details on error handling.
    ||| c == FLOW_CONTROL_ERROR && id % 2 == 0 && (e > max_stream_data(s, id, window) || high_all(g) + more > max_data(
        s,
        cfg.params@.initial_max_data,
    ))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
    //# Once a final size for a stream is known, it cannot change.  If a
    //# RESET_STREAM or STREAM frame is received indicating a change in the
    //# final size for the stream, an endpoint SHOULD respond with an error
    //# of type FINAL_SIZE_ERROR; see Section 11 for details on error
    //# handling.
    ||| c == FINAL_SIZE_ERROR && size_against(g, id, e, last)
}

/// Data, or a final size (`last`), up to `e` on stream `id` goes against the final size known, or against the data received.
pub open spec fn size_against(g: Seq<Fr>, id: u64, e: nat, last: bool) -> bool {
    (exists|n: nat| #[trigger] final_size(g, id, n) && (e > n || last && e != n)) || last && e < high(g, id)
}

/// A frame that names stream `id` without data: a stream of ours not created, one of the wrong direction, or past the limit.
pub open spec fn named_broken(cfg: SpecConfig, s: Seq<Fr>, id: u64, wrong_way: u64, c: u64) -> bool {
    ||| c == STREAM_STATE_ERROR && (id % 4 == wrong_way || id % 2 == 1 && never_opened(s, id))
    ||| c == STREAM_LIMIT_ERROR && past_streams(cfg, s, id)
}

/// Frame `x`, received after `g` when `s` had been sent, breaks a rule that ends the connection with `c`. What a
/// frame's own bytes break is `Act::Refused`'s. `no_id`: the client's connection IDs are empty.
pub open spec fn frame_broken(cfg: SpecConfig, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64) -> bool {
    match x.f {
        SpecFrame::Stream { stream_id, offset, data, fin } => data_broken(
            cfg,
            g,
            s,
            stream_id,
            (offset + data.len()) as nat,
            fin,
            c,
        ),
        SpecFrame::ResetStream { stream_id, final_size, .. } => data_broken(cfg, g, s, stream_id, final_size as nat, true, c),
        SpecFrame::StopSending { stream_id, .. } => named_broken(cfg, s, stream_id, 2, c),
        SpecFrame::MaxStreamData { stream_id, .. } => named_broken(cfg, s, stream_id, 2, c),
        SpecFrame::StreamDataBlocked { stream_id, .. } => named_broken(cfg, s, stream_id, 3, c),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
        //# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
        //# did not send as a connection error of type PROTOCOL_VIOLATION, if it
        //# is able to detect the condition.
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && exists|pn: u64| #[trigger] ack_contains(a, pn) && !(exists|i: int|
            0 <= i < s.len() && (#[trigger] s[i]).k == x.k && s[i].pn == pn),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
        //# Receipt of the same frame multiple times MUST NOT be treated as a
        //# connection error.
        SpecFrame::NewConnectionId { .. } => {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
            //# An endpoint that is sending packets with a zero-length Destination
            //# Connection ID MUST treat receipt of a NEW_CONNECTION_ID frame as a
            //# connection error of type PROTOCOL_VIOLATION.
            ||| c == PROTOCOL_VIOLATION && no_id
            ||| c == CONNECTION_ID_LIMIT_ERROR && their_seqs(g.push(x), s).len() > cfg.params@.active_connection_id_limit
        },
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
        //# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
        //# greater than any previously sent to the peer MUST be treated as a
        //# connection error of type PROTOCOL_VIOLATION.
        SpecFrame::RetireConnectionId(q) => c == PROTOCOL_VIOLATION && q > 0 && !(exists|i: int| 0 <= i < s.len() && ((
        #[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, .. } && seq >= q)),
        _ => false,
    }
}

/// One of the frames opened by act `n` breaks a rule with code `c`.
pub open spec fn act_broken(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: int, c: u64) -> bool {
    0 <= n < a.len() && a[n] is Opened && {
        let q = a.take(n);
        let all = frames_in(h, a.take(n + 1));
        let g = frames_in(h, q);
        exists|i: int| g.len() <= i < all.len() && frame_broken(cfg, first_scid(a).len() == 0, all.take(i), frames_out(h, q), #[trigger] all[i], c)
    }
}

/// A frame that breaks a rule with `c` as `frame_broken` has it, received after `g` when `s` had been sent, and does not have to end the
/// connection for it.
pub open spec fn may_pass(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64) -> bool {
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
    //# Generating these errors is not mandatory, because
    //# requiring that an endpoint generate these errors also means that the
    //# endpoint needs to maintain the final size state for closed streams,
    //# which could mean a significant state commitment.
    ||| c == FINAL_SIZE_ERROR
    // §13.1's SHOULD, "if it is able to detect the condition"
    ||| x.f is Ack
    // one of the few streams we open may be created though nothing went out on it yet: what is sent does not show it (RFC 9000 §19.5,
    // §19.10)
    ||| c == STREAM_STATE_ERROR && (x.f matches SpecFrame::StopSending { stream_id, .. } && may_be_ours(stream_id))
    ||| c == STREAM_STATE_ERROR && (x.f matches SpecFrame::MaxStreamData { stream_id, .. } && may_be_ours(stream_id))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
    //# The final size is the amount of flow control credit that is consumed
    //# by a stream.
    // so what a client sends on a stream past its final size, or against it, is that other error; and once it did so, what is left of the
    // connection's credit is no longer said. The limit of any other stream still is
    ||| c == FLOW_CONTROL_ERROR && (stream_of(x.f) matches Some(id) && ((exists|n: nat| #[trigger] final_size(g, id, n)) || !sizes_kept(g)
        && end_on(x.f, id) <= max_stream_data(s, id, first_window(cfg, id))))
}

/// `id` is that of a unidirectional stream a server of ours may open; past `MAX_OWN_UNI` it opens none.
pub open spec fn may_be_ours(id: u64) -> bool {
    id % 4 == 3 && id / 4 < quic::stream_id::MAX_OWN_UNI
}

/// No frame of `g` went against a final size.
pub open spec fn sizes_kept(g: Seq<Fr>) -> bool {
    forall|i: int| 0 <= i < g.len() ==> !size_broken(g.take(i), #[trigger] g[i])
}

/// The frame `x`, received after `g`, goes against the final size of its stream.
pub open spec fn size_broken(g: Seq<Fr>, x: Fr) -> bool {
    match x.f {
        SpecFrame::Stream { stream_id, offset, data, fin } => size_against(g, stream_id, (offset + data.len()) as nat, fin),
        SpecFrame::ResetStream { stream_id, final_size, .. } => size_against(g, stream_id, final_size as nat, true),
        _ => false,
    }
}

/// `frame_broken`, but for what may pass.
pub open spec fn frame_ends(cfg: SpecConfig, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, x: Fr) -> bool {
    exists|c: u64| #[trigger] frame_broken(cfg, no_id, g, s, x, c) && !may_pass(cfg, g, s, x, c)
}

/// What may end the connection at a RETIRE_CONNECTION_ID frame for the ID its own packet went to, `dcid`: `s` are the frames sent, `tp` our
/// transport parameters.
pub open spec fn retires_own(tp: Seq<u8>, s: Seq<Fr>, dcid: Seq<u8>, q: u64) -> bool {
    ||| q == 0 && names_id(tp, dcid)
    ||| exists|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && seq == q && cid == dcid)
}

/// A NEW_CONNECTION_ID frame among `g` contradicts another, or the ID `cs` of the client's first packet.
pub open spec fn ids_contradict(cs: Seq<u8>, g: Seq<Fr>) -> bool {
    ||| exists|i: int, j: int| 0 <= i < j < g.len() && (#[trigger] g[i].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && (
    #[trigger] g[j].f matches SpecFrame::NewConnectionId { seq: q, cid: d, reset_token: t, .. } && !(seq == q && cid == d && reset_token == t) && (
    seq == q || cid == d || reset_token == t)))
    ||| exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid == cs))
}

/// Why frame `x` of a packet sent to `dcid`, received after `g` when `s` had been sent, ends the connection with `c`: it breaks a rule, or
/// an RFC permits it (`may_close`, but for IDs to be retired that pile up: a permission our server does not use). `cs`: the client's first ID; `tp`: our
/// transport parameters.
pub open spec fn frame_why(cfg: SpecConfig, tp: Seq<u8>, cs: Seq<u8>, dcid: Seq<u8>, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64) -> bool {
    ||| frame_broken(cfg, cs.len() == 0, g, s, x, c)
    ||| c == PROTOCOL_VIOLATION && x.f is RetireConnectionId && retires_own(tp, s, dcid, x.f->RetireConnectionId_0)
    ||| c == PROTOCOL_VIOLATION && ids_contradict(cs, g.push(x))
    ||| c == CRYPTO_BUFFER_EXCEEDED && exists|k: PacketKind, i: int| #[trigger] past_buffer(g.push(x), k, i)
}

/// Frame `i` of those received by the acts `a`, one of act `n`'s packet, the last to be opened, ended the connection with `c`, and no frame
/// before it had to end it. The rest of the packet was not processed.
pub open spec fn frame_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, i: int, c: u64) -> bool {
    let (g, all, s) = (frames_in(h, a.take(n)), frames_in(h, a), frames_out(h, a.take(n)));
    &&& 0 <= n < a.len() && a[n] is Opened && g.len() <= i < all.len()
    &&& frame_why(cfg, l.tp, first_scid(a), a[n]->Opened_p.dcid, all.take(i), s, all[i], c)
    &&& forall|k: int| k != n ==> !#[trigger] act_ends(h, cfg, a, k)
    &&& forall|m: int| g.len() <= m < i ==> !frame_ends(cfg, first_scid(a).len() == 0, all.take(m), s, #[trigger] all[m])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// D1's "never passed over for a milder code", of the frames: a close with code `c` after `a`, HTTP/3's if `app`, is for the first frame
/// that had to end the connection or for one before it, or no frame received had to.
pub open spec fn first_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    ||| forall|n: int| !#[trigger] act_ends(h, cfg, a, n)
    ||| !app && exists|n: int, i: int| #[trigger] frame_closed(h, cfg, l, a, n, i, c)
}

/// One of the frames opened by act `n` must end the connection.
pub open spec fn act_ends(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: int) -> bool {
    0 <= n < a.len() && a[n] is Opened && {
        let q = a.take(n);
        let all = frames_in(h, a.take(n + 1));
        let g = frames_in(h, q);
        exists|i: int| g.len() <= i < all.len() && frame_ends(cfg, first_scid(a).len() == 0, all.take(i), frames_out(h, q), #[trigger] all[i])
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
/// The client reset its control stream or a QPACK stream (RFC 9204 §4.2), or refuses ours, of which something was sent.
pub open spec fn critical_closed(h: Seq<Ev>, a: Seq<Act>, c: u64) -> bool {
    c == h3::codes::H3_CLOSED_CRITICAL_STREAM && {
        ||| exists|id: u64| id % 4 == 2 && #[trigger] reset_by(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id)))
        ||| stopped_by(frames_in(h, a), 3) && !never_opened(frames_out(h, a), 3)
    }
}

/// All bytes of the client's stream `id` came, to its end ("Data Recvd", RFC 9000 §3.2).
pub open spec fn whole_in(g: Seq<Fr>, id: u64) -> bool {
    exists|n: nat| #[trigger] ended_at(g, id, n) && n <= bytes_in(g, id).len()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# It is possible that all stream data has already been received when a
//# RESET_STREAM is received (that is, in the "Data Recvd" state).
//# Similarly, it is possible for remaining stream data to arrive after
//# receiving a RESET_STREAM frame (the "Reset Recvd" state).  An
//# implementation is free to manage this situation as it chooses.
/// A RESET_STREAM closed the client's stream `id` before all its bytes were here. One that comes later may be ignored: the bytes are read to
/// the stream's end (`Duty::Read`, `Duty::Fin`), and that end closes a critical stream (`uni_ends`).
pub open spec fn reset_early(g: Seq<Fr>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id) && !whole_in(
        g.take(i), id)
}

/// The client closed a critical stream with a frame, and the connection must end: it cut its own short, or refuses ours, of which something
/// was sent. (`critical_closed` has also the reset that may be ignored: a code to end it with, and no more.)
pub open spec fn critical_ends(h: Seq<Ev>, a: Seq<Act>) -> bool {
    ||| exists|id: u64| id % 4 == 2 && #[trigger] reset_early(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id)))
    ||| stopped_by(frames_in(h, a), 3) && !never_opened(frames_out(h, a), 3)
}

/// D: a violation that ends the connection, with the code it ends with; `app`: an HTTP/3 or QPACK error.
pub open spec fn broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    if app {
        ||| exists|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
        ||| critical_closed(h, a, c)
    } else {
        let (_, ev, stop) = tls(h, cfg, l, a);
        ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Refused { code, .. } && code == c)
        ||| exists|n: int| #[trigger] act_broken(h, cfg, a, n, c)
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
        //# A TLS alert is converted into a QUIC connection error.
        // `spec_on_crypto`'s errors are the converted codes, 0x0100 plus the alert.
        ||| stop == Some(c)
        ||| c == PROTOCOL_VIOLATION && left_behind(h, cfg, l, a)
        //= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
        //# An endpoint MUST treat receipt of a transport parameter with an
        //# invalid value as a connection error of type
        //# TRANSPORT_PARAMETER_ERROR.
        ||| peer_params(ev) matches Some(b) && match rfc_transport_params(b, true) {
            Err(e) => e == c,
            //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
            //# An endpoint MUST treat the following as a connection error of type
            //# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
            Ok(t) => c == TRANSPORT_PARAMETER_ERROR && t.initial_source_connection_id != Some(first_scid(a)),
        }
    }
}

/// The Source Connection ID of the client's first packet.
pub open spec fn first_scid(a: Seq<Act>) -> Seq<u8> {
    match a[0] {
        Act::Opened { p, .. } => p.scid,
        Act::Refused { p, .. } => p.scid,
        _ => Seq::empty(),
    }
}

/// An error an RFC lets us, but does not make us, end the connection with.
pub open spec fn may_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
    //# Endpoints are not required to compare new values
    //# against all previous values, but a duplicate value MAY be treated as
    //# a connection error of type PROTOCOL_VIOLATION.
    ||| !app && c == PROTOCOL_VIOLATION && exists|i: int, j: int| 0 <= i < j < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[i].f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && (#[trigger] frames_in(h, a)[j].f matches SpecFrame::NewConnectionId {
        seq: q,
        cid: d,
        reset_token: t,
        ..
    } && !(seq == q && cid == d && reset_token == t) && (seq == q || cid == d || reset_token == t)))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
    //# An endpoint MUST
    //# NOT forget a connection ID without retiring it, though it MAY choose
    //# to treat having connection IDs in need of retirement that exceed this
    //# limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
    // "at least twice" our active_connection_id_limit
    ||| !app && c == CONNECTION_ID_LIMIT_ERROR && told_seqs(frames_in(h, a)).filter(|q: int| !retire_acked(h, a, q as u64)).len() > 2
        * cfg.params@.active_connection_id_limit
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# If an endpoint receives a NEW_CONNECTION_ID frame that repeats a
    //# previously issued connection ID with a different Stateless Reset
    //# Token field value or a different Sequence Number field value, or if a
    //# sequence number is used for different connection IDs, the endpoint
    //# MAY treat that receipt as a connection error of type
    //# PROTOCOL_VIOLATION.
    ||| !app && c == PROTOCOL_VIOLATION && exists|i: int, j: int| #![trigger frames_in(h, a)[i], frames_in(h, a)[j]]
        0 <= i < j < frames_in(h, a).len() && ids_clash(frames_in(h, a)[i].f, frames_in(h, a)[j].f)
    // the ID the client's first packet carried is its number 0, and had no token (RFC 9000 §5.1.1)
    ||| !app && c == PROTOCOL_VIOLATION && exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid == first_scid(a)))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
    //# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
    //# NOT refer to the Destination Connection ID field of the packet in
    //# which the frame is contained.  The peer MAY treat this as a
    //# connection error of type PROTOCOL_VIOLATION.
    ||| !app && c == PROTOCOL_VIOLATION && exists|i: int, j: int| #![trigger a[i]->Opened_p.frames[j]]
        0 <= i < a.len() && a[i] is Opened && 0 <= j < a[i]->Opened_p.frames.len() && (a[i]->Opened_p.frames[j] matches
            SpecFrame::RetireConnectionId(q) && (our_id(h, a, q, a[i]->Opened_p.dcid) || q == 0 && names_id(l.tp, a[i]->Opened_p.dcid)))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    // when frame `n` came: later ones may fill the gap
    ||| !app && c == CRYPTO_BUFFER_EXCEEDED && exists|n: int, k: PacketKind, i: int|
        0 <= n <= frames_in(h, a).len() && #[trigger] past_buffer(frames_in(h, a).take(n), k, i)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
    //# If the total number of received packets that fail
    //# authentication within the connection, across all keys, exceeds the
    //# integrity limit for the selected AEAD, the endpoint MUST immediately
    //# close the connection with a connection error of type
    //# AEAD_LIMIT_REACHED and not process any more packets.
    ||| !app && c == AEAD_LIMIT_REACHED && (packets_for(h, l, turn_end(h, a)) > integ_limit() + packets_opened(a) || {
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
        //# It is RECOMMENDED that endpoints immediately close the
        //# connection with a connection error of type AEAD_LIMIT_REACHED before
        //# reaching a state where key updates are not possible.
        &&& sealed(a, PacketKind::OneRtt, gen_sent(a)) >= ku_close_at()
        &&& !(hs_complete(h, cfg, l, a) && gen_acked(h, a, gen_sent(a))) || {
            //= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
            //# An endpoint MUST retain old keys until it has successfully
            //# unprotected a packet sent using the new keys.
            // nor is an update possible while no packet under the last keys came: it would drop the keys before them
            gen_got(a) < gen_sent(a)
        }
    })
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
    //# An
    //# endpoint MAY treat such consecutive key updates as a connection error
    //# of type KEY_UPDATE_ERROR.
    ||| !app && c == KEY_UPDATE_ERROR && update_early(h, cfg, l, a)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
    //# An endpoint that successfully removes protection with old
    //# keys when newer keys were used for packets with lower packet numbers
    //# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
    // allowed here and not demanded: a server that picks the keys by the packet number never removes that protection
    ||| !app && c == KEY_UPDATE_ERROR && keys_crossed(h, cfg, l, a)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
    //# An endpoint that receives an acknowledgment that is carried in a
    //# packet protected with old keys where any acknowledged packet was
    //# protected with newer keys MAY treat that as a connection error of
    //# type KEY_UPDATE_ERROR.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
    //# Instead, the
    //# server SHOULD immediately close (Section 10.2) the connection with an
    //# INVALID_TOKEN error.
    // the token of the client's first datagram is a Retry's of ours, and expired or another address's; "immediately": nothing went out before
    // the close, which may itself be sent again. A server that let the client proceed has made the other choice that §8.1.2 gives it.
    ||| !app && c == INVALID_TOKEN && token_in(h, cfg, born(l)) is Stale && (frames_out(h, a).len() == 0 || closed_by_us(h, a) == Some((false, INVALID_TOKEN)))
    ||| !app && c == KEY_UPDATE_ERROR && old_ack(a)
    ||| app && app_may(h, cfg, l, a, c)
}

/// Such an error of HTTP/3's.
pub open spec fn app_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# The
    //# sender MUST NOT close the control stream, and the receiver MUST NOT
    //# request that the sender close the control stream.
    // the client asks that of ours, which is open though nothing of it was sent yet: what is sent does not show it. Once something was,
    // `broken` has it, and it must end the connection
    ||| c == h3::codes::H3_CLOSED_CRITICAL_STREAM && stopped_by(frames_in(h, a), 3) && l.out.contains_key(3)
    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
    //# Therefore, the transport parameters sent by both clients
    //# and servers MUST allow the peer to create at least three
    //# unidirectional streams.
    ||| c == h3::codes::H3_GENERAL_PROTOCOL_ERROR && hs_complete(h, cfg, l, a) && {
        let ev = tls(h, cfg, l, a).1;
        max_streams(frames_in(h, a), false, their_tp(ev).initial_max_streams_uni) < 3
    }
    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# An endpoint that completes a
    //# graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
    //# the connection.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# Endpoints initiate the graceful shutdown of an HTTP/3 connection by
    //# sending a GOAWAY frame.
    // the operator asked the server to stop, and the GOAWAY is written (if the client's credit let nothing more out, it waits), or no
    // request is left for it to name
    ||| c == h3::codes::H3_NO_ERROR && (last_tick(a) matches Some(t) && stopped(h, t)) && (!hs_complete(h, cfg, l, a)
        || l.out.contains_key(3) && l.out[3].len() > ctrl_preamble().len() || last_used(a))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.1
//# A stream ID is a 62-bit integer (0 to
//# 2^62-1) that is unique for all streams on a connection.
/// HTTP/3 has read of the last request stream there can be: the one after it, which a GOAWAY would name, has no number.
pub open spec fn last_used(a: Seq<Act>) -> bool {
    exists|id: u64| id % 4 == 0 && id + 4 > h3::frame::VARINT_MAX && #[trigger] h3_read(a, id) != (0nat, false)
}

/// An ACK came in a 1-RTT packet under older keys than a packet it acknowledges was sent with.
pub open spec fn old_ack(a: Seq<Act>) -> bool {
    exists|i: int, j: int, r: int, m: int| #![trigger a[i]->Sent_ps[j], a[r]->Opened_p.frames[m]]
        0 <= i < r < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[r] is Opened
            && a[r]->Opened_p.kind is OneRtt && a[r]->Opened_gen < a[i]->Sent_gens[j] && 0 <= m < a[r]->Opened_p.frames.len() && (
        a[r]->Opened_p.frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[i]->Sent_ps[j].pn))
}

/// We had acknowledged, in a packet of key generation `n` sent before `h[at]`, a packet of that generation (`update_acked`).
pub open spec fn acked_before(a: Seq<Act>, n: nat, at: int) -> bool {
    exists|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
        0 <= i < a.len() && a[i] is Sent && a[i]->Sent_at < at && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
            && a[i]->Sent_gens[j] == n && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
            && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn))
}

/// The 1-RTT packet of the datagram `h[at]`, received by now, has the number `pn` and was protected with the keys of generation `g`; it need
/// not have been taken (`authentic`), and its payload may be in error.
pub open spec fn came_under(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, pn: u64) -> bool {
    exists|off: nat, seen: nat| #[trigger] came_there(h, cfg, l, a, at, off, seen, g, pn)
}

pub open spec fn came_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, seen: nat, g: nat, pn: u64) -> bool {
    &&& authentic(h, cfg, l, a, at, off, seen, g)
    &&& match unprotected(h, cfg, l, a, ev_data(h[at]), off, PacketKind::OneRtt, g, largest_opened(a.take(seen as int), PacketKind::OneRtt)) {
        Ok((Some(p), _)) => p.pn == pn,
        Ok((None, _)) => false,
        Err((_, p)) => p.pn == pn,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# If an endpoint detects a second update before it has
//# sent any packets with updated keys containing an acknowledgment for
//# the packet that initiated the key update, it indicates that its peer
//# has updated keys twice without awaiting confirmation.  An endpoint
//# MAY treat such consecutive key updates as a connection error of type
//# KEY_UPDATE_ERROR.
/// The client updated its keys twice: a packet of one generation came, and then one of the next, before we had acknowledged any of the first
/// under its own keys.
pub open spec fn update_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|at: int, g: nat, pn: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && g > 1 && !acked_before(a, (g - 1) as nat, at) && exists|
        x: int,
        off: nat,
        seen: nat,
    | #[trigger] authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// Two packets came, whichever first, the one with the higher number under the older keys.
pub open spec fn keys_crossed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|at: int, g: nat, pn: u64, x: int, f: nat, n: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && #[trigger] came_under(h, cfg, l, a, x, f, n)
        && f < g && n > pn
}

/// The packets of `d` from its `n`-th on.
pub open spec fn packets_from(d: Seq<u8>, n: nat) -> nat
    decreases d.len() - n,
{
    if n >= d.len() || nth_off(d, n) >= d.len() {
        0
    } else {
        1 + packets_from(d, n + 1)
    }
}

/// The packets that opened.
pub open spec fn packets_opened(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        packets_opened(a.drop_last()) + if a.last() is Opened { 1nat } else { 0 }
    }
}

/// The packets in the datagrams attributed to this connection (`came_for`) among the first `n` events. Those that did not open failed, or were none
/// it had keys for.
pub open spec fn packets_for(h: Seq<Ev>, l: Life, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        packets_for(h, l, (n - 1) as nat) + match h[n - 1] {
            Ev::Recv { bytes, .. } if came_for(h, l, n - 1) => packets_from(bytes, 0),
            _ => 0,
        }
    }
}

/// Two NEW_CONNECTION_ID frames that share an ID or a sequence number and are not the same.
pub open spec fn ids_clash(x: SpecFrame, y: SpecFrame) -> bool {
    x matches SpecFrame::NewConnectionId { seq: m, cid: c, reset_token: s, .. } && (y matches SpecFrame::NewConnectionId {
        seq: n,
        cid: d,
        reset_token: t,
        ..
    } && ((m == n) != (c == d) || c == d && s != t))
}

/// Our RETIRE_CONNECTION_ID for the client's ID number `q` was acknowledged.
pub open spec fn retire_acked(h: Seq<Ev>, a: Seq<Act>, q: u64) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f == SpecFrame::RetireConnectionId(q) && is_acked(
        a,
        frames_out(h, a)[i].k,
        frames_out(h, a)[i].pn,
    )
}

/// CRYPTO chunk `i` of `g` in packets of kind `k` ends more than 4096 bytes past what came in order.
pub open spec fn past_buffer(g: Seq<Fr>, k: PacketKind, i: int) -> bool {
    let x = crypto_chunks(g, k);
    0 <= i < x.len() && x[i].0 + x[i].1.len() > in_order_of(x).len() + 4096
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# Each endpoint includes the value of the Source Connection ID field
//# from the first Initial packet it sent in the
//# initial_source_connection_id transport parameter; see Section 18.2.
/// Our transport parameters `tp` name `c` as the ID of our long headers, number 0.
pub open spec fn names_id(tp: Seq<u8>, c: Seq<u8>) -> bool {
    rfc_transport_params(tp, false) matches Ok(t) && t.initial_source_connection_id == Some(c)
}

/// `c` is our connection ID number `q`: 0 is the one in our long headers.
pub open spec fn our_id(h: Seq<Ev>, a: Seq<Act>, q: u64, c: Seq<u8>) -> bool {
    ||| q == 0 && exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt)
            && a[i]->Sent_ps[j].scid == c
    ||| exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
        seq,
        cid,
        ..
    } && seq == q && cid == c)
}

/// The operator asked the server to stop before `h[at]`.
pub open spec fn stopped(h: Seq<Ev>, at: int) -> bool {
    exists|i: int| 0 <= i < at && i < h.len() && #[trigger] h[i] is Stop
}

/// We acknowledged, in a packet of key generation `n`, a packet of that generation.
pub open spec fn update_acked(a: Seq<Act>, n: nat) -> bool {
    exists|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[i]->Sent_gens[j] == n
            && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
            && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn))
}

/// The connection is ending: a CONNECTION_CLOSE was sent, one was received, or its state is gone.
pub open spec fn closed_by_us(h: Seq<Ev>, a: Seq<Act>) -> Option<(bool, u64)>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match closed_by_us(h, a.drop_last()) {
            Some(x) => Some(x),
            None => match a.last() {
                Act::Sent { ps, .. } => last_close(frames_of(0, arbitrary(), ps)),
                _ => None,
            },
        }
    }
}

/// A CONNECTION_CLOSE went out in a packet of kind `k`.
pub open spec fn close_in(a: Seq<Act>, k: PacketKind) -> bool {
    exists|i: int, j: int, m: int| #![trigger a[i]->Sent_ps[j].frames[m]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind == k && 0 <= m
            < a[i]->Sent_ps[j].frames.len() && a[i]->Sent_ps[j].frames[m] is ConnectionClose
}

/// The last CONNECTION_CLOSE in `fs`: of a datagram that repeats one close per level, the highest level's.
pub open spec fn last_close(fs: Seq<Fr>) -> Option<(bool, u64)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else {
        match fs.last().f {
            SpecFrame::ConnectionClose { app, error_code, .. } => Some((app, error_code)),
            _ => last_close(fs.drop_last()),
        }
    }
}

/// The client closed the connection, or reset it.
pub open spec fn closed_by_them(h: Seq<Ev>, a: Seq<Act>) -> bool {
    last_close(frames_in(h, a)) is Some || was_reset(a)
}

pub open spec fn was_reset(a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Reset
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// `d` ends with the reset token of an ID the client issued, which we have sent to (`to`) and have not retired.
pub open spec fn is_reset_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    d.len() >= 21 && exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a, seq)
        && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to))
}

/// Act `x` sent a packet with Destination Connection ID `cid` to `to`.
pub open spec fn sent_with(h: Seq<Ev>, x: Act, cid: Seq<u8>, to: Addr) -> bool {
    x matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == to && ps.len() > 0 && ps[0].dcid == cid
}

/// The client's ID number `seq` is retired: we said so, or it told us to.
pub open spec fn we_retired(h: Seq<Ev>, a: Seq<Act>, seq: u64) -> bool {
    ||| times_in(frames_out(h, a), SpecFrame::RetireConnectionId(seq)) > 0
    ||| exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId {
        retire_prior_to,
        ..
    } && seq < retire_prior_to)
}

/// The client's ID number `seq` was retired before a connection with the acts `a` ended: we said so, or a packet told us to
/// that another processed packet followed. (The frames of the last one processed may be the ones behind the error that ended
/// the connection, which were not acted on.)
pub open spec fn retired_by_end(h: Seq<Ev>, a: Seq<Act>, seq: u64) -> bool {
    ||| times_in(frames_out(h, a), SpecFrame::RetireConnectionId(seq)) > 0
    ||| exists|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Opened && told_below(h, a.take(n), seq)
}

/// A NEW_CONNECTION_ID frame of the acts `a` asked for the ID number `seq` to be retired (RFC 9000 §19.15).
pub open spec fn told_below(h: Seq<Ev>, a: Seq<Act>, seq: u64) -> bool {
    exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId {
        retire_prior_to,
        ..
    } && seq < retire_prior_to)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// `is_reset_to` for a connection that has ended with the acts `a`: the ID was not retired before the end (`retired_by_end`).
pub open spec fn is_held_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    d.len() >= 21 && exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !retired_by_end(h, a, seq)
        && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to))
}

pub open spec fn reset_ok(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    0 <= at < h.len() && h[at] is Recv && exists|to: Addr| #[trigger] is_reset_to(h, a, ev_data(h[at]), to)
}

/// Packets sent under the key of kind `k` and generation `g`.
pub open spec fn sealed(a: Seq<Act>, k: PacketKind, g: nat) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        sealed(a.drop_last(), k, g) + match a.last() {
            Act::Sent { ps, gens, .. } if exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && gens[j] == g => 1nat,
            _ => 0,
        }
    }
}

/// Packets sent in the space of `k`.
pub open spec fn count_of(xs: Seq<Pkt>, k: PacketKind) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        count_of(xs.drop_last(), k) + if xs.last().k == k { 1nat } else { 0 }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// Nothing more may be sent: the Initial or the Handshake key, which have no update, sealed all it may, or the 1-RTT
/// packets are as many as there are packet numbers. Packets are counted, not numbers, so skipping numbers wins nothing.
pub open spec fn spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| !discarded(h, cfg, l, a, PacketKind::Initial) && sealed(a, PacketKind::Initial, 0) >= conf_limit()
    ||| !discarded(h, cfg, l, a, PacketKind::Handshake) && sealed(a, PacketKind::Handshake, 0) >= conf_limit()
    ||| count_of(pkts(h, a), PacketKind::OneRtt) >= PN_MAX
    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
    //# After an acknowledgment is received for a packet number space, the
    //# sender MUST use a packet number size able to represent more than
    //# twice as large a range as the difference between the largest
    //# acknowledged packet number and the packet number being sent.
    // no size (4 bytes at most) can: 2^31 packets went since the last one acknowledged
    ||| exists|k: PacketKind| !#[trigger] discarded(h, cfg, l, a, k) && sent_since_ack(h, a, k) + 1 >= pow2(31)
}

/// The packets of `k` sent with a number past every acknowledged one.
pub open spec fn sent_since_ack(h: Seq<Ev>, a: Seq<Act>, k: PacketKind) -> nat {
    pkts(h, a).filter(|x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn)).len()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# STREAM frames received after sending a STOP_SENDING frame are still
//# counted toward connection and stream flow control, even though these
//# frames can be discarded upon receipt.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# When the server does
//# not need to receive the remainder of the request, it MAY abort
//# reading the request stream, send a complete response, and cleanly
//# close the sending part of the stream.
/// The server needs no more of request stream `id`: it answered, gave the stream up, or was asked to stop before anything of it was read and
/// has a GOAWAY that turns it away (RFC 9114 §5.2).
pub open spec fn unneeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    ||| was_replied(a, id)
    ||| reset_by(frames_out(h, a), id) || stopped_by(frames_out(h, a), id)
    ||| kept_out_by(l, id) && exists|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && stopped(h, t)) && h3_read(
        a.take(n),
        id,
    ).0 == 0
}

/// A GOAWAY on our control stream says that request `id` is not processed. (Of the bytes written, not sent: it may wait for the client's credit.)
pub open spec fn kept_out_by(l: Life, id: u64) -> bool {
    l.out.contains_key(3) && exists|gs: Seq<u64>, i: int| #![trigger goaway_frames(gs), gs[i]] l.out[3] == ctrl_preamble() + goaway_frames(gs)
        && varints(gs) && 0 <= i < gs.len() && gs[i] <= id
}

/// The bytes of request stream `id` that HTTP/3 had read, and whether to its end, when it needed no more of it.
pub open spec fn heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> (nat, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (0, false)
    } else {
        match a.last() {
            Act::Read { id: i, n, fin } if i == id && !unneeded(h, l, a.drop_last(), id) => (n, fin),
            _ => heeded(h, l, a.drop_last(), id),
        }
    }
}

/// Those bytes hold a connection error, and no head of a request that HTTP/3 answers itself (a CONNECT, or a scheme that is not served): behind
/// such a head it needs nothing.
pub open spec fn request_ends(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    let r = heeded(h, l, a, id);
    let s = rfc_request_stream(bytes_in(frames_in(h, a), id).take(r.0 as int), r.1);
    s.1 is Some && s.1->0 is Connection && no_internal(s.0)
}

/// What the client sent HTTP/3 must end the connection, with `c`. Of what `broken` allows, an error in the bytes of a request stream only if it is
/// in those that the server still needed, and a critical stream's reset only if it cut the stream short.
pub open spec fn app_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    ||| exists|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) && (id % 4 == 0
        ==> request_ends(h, l, a, id))
    ||| c == h3::codes::H3_CLOSED_CRITICAL_STREAM && critical_ends(h, a)
}

/// Something received must end the connection. (`broken` has also what the RFC says SHOULD end it: a code to end it with, and no more.)
pub open spec fn must_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    must_end(h, cfg, l, a) || exists|c: u64| #[trigger] app_ends(h, cfg, l, a, c)
}

pub open spec fn ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    closed_by_us(h, a) is Some || closed_by_them(h, a) || must_close(h, cfg, l, a) || spent(h, cfg, l, a)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# If an endpoint receives a NEW_CONNECTION_ID frame that repeats a
//# previously issued connection ID with a different Stateless Reset
//# Token field value or a different Sequence Number field value, or if a
//# sequence number is used for different connection IDs, the endpoint
//# MAY treat that receipt as a connection error of type
//# PROTOCOL_VIOLATION.
/// The server closes for an error that it need not close for (`may_close`), and does nothing else from act `x` on, the next after `a`: it opens no
/// packet, sends CONNECTION_CLOSE alone, and has no more to do with loss recovery. It read no further than that error, so
/// what an ACK frame behind it in the packet decided is not done.
#[verifier::opaque]
pub open spec fn shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    &&& x is Tick || (x matches Act::Sent { ps, .. } && only_closes(ps))
    &&& exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a, app, c)
    &&& quits(l.acts, a.len() as int) && !works_on(l.acts, a.len() as int)
}

/// Code `y`, HTTP/3's if `x`, is a reason an RFC gives to close now, and the one given before.
pub open spec fn reason_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: bool, y: u64) -> bool {
    &&& broken(h, cfg, l, a, x, y) || may_close(h, cfg, l, a, x, y) || closed_by_them(h, a) && !x && y == NO_ERROR
    &&& closed_by_us(h, a) matches Some(z) ==> z == (x, y) || !z.0 && z.1 == APPLICATION_ERROR && x
    &&& not_milder(h, cfg, l, a, x, y)
}

/// The datagram that act `x` took a packet of.
pub open spec fn dgram_of(x: Act) -> Option<int> {
    match x {
        Act::Opened { at, .. } | Act::Refused { at, .. } => Some(at),
        _ => None,
    }
}

/// Act `x` takes in something of the client's: a packet, or what a packet brought, handed to TLS or read by HTTP/3.
pub open spec fn takes_in(x: Act) -> bool {
    x is Opened || x is Refused || x is Tls || x is Read
}

/// What the acts from `n` on took in came at once: packets of one datagram, with no reading of the clock before them.
pub open spec fn at_once(a: Seq<Act>, n: int) -> bool {
    &&& forall|i: int, j: int| #![trigger a[i], a[j]] n <= i < a.len() && n <= j < a.len() && dgram_of(a[i]) is Some && dgram_of(a[j]) is Some
        ==> dgram_of(a[i]) == dgram_of(a[j])
    &&& forall|i: int, j: int| #![trigger a[i], a[j]] n <= i < j < a.len() && a[i] is Tick ==> !takes_in(a[j])
}

/// Nothing received before the last datagram had to end the connection.
pub open spec fn closed_promptly(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|n: int| 0 <= n <= a.len() && !must_close(h, cfg, l, #[trigger] a.take(n)) && at_once(a, n)
}

/// A violation is not passed over for a milder code: the code `y` is that of a violation, or the connection closed as soon as there was one.
/// Of what one datagram brings, no RFC says which error a server finds first, and it need not read on behind the one that it closes for:
/// the violation may lie there. Once it sent a close, that is the one to repeat (RFC 9000 §10.2.1).
pub open spec fn not_milder(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: bool, y: u64) -> bool {
    must_close(h, cfg, l, a) && !closed_by_them(h, a) ==> broken(h, cfg, l, a, x, y) || closed_promptly(h, cfg, l, a) || closed_by_us(h, a) == Some((x, y))
}

/// D: a CONNECTION_CLOSE carries a reason an RFC gives, and the same one each time.
pub open spec fn close_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    if app {
        k is OneRtt && reason_ok(h, cfg, l, a, true, c)
    } else {
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
        //# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a CONNECTION_CLOSE
        //# of type 0x1c when sending the frame in Initial or Handshake packets.
        ||| reason_ok(h, cfg, l, a, false, c)
        ||| !(k is OneRtt) && c == APPLICATION_ERROR && exists|y: u64| #[trigger] reason_ok(h, cfg, l, a, true, y)
    }
}

/// D1 for a close of HTTP/3's with code `c`: it is one an RFC gives for what HTTP/3 had read by the acts `a`.
pub open spec fn app_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    ||| broken(h, cfg, l, a, true, c)
    ||| may_close(h, cfg, l, a, true, c)
}

/// D1, as far as the server's lives are proved to keep it: code `c` of a CONNECTION_CLOSE sent after the acts `a` in a packet of kind `k`
/// is one an RFC gives. For IDs to be retired that pile up it never closes, though it may (RFC 9000 §5.1.2).
pub open spec fn close_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    if app {
        k is OneRtt && app_known(h, cfg, l, a, c)
    } else {
        ||| broken(h, cfg, l, a, false, c)
        ||| c != CONNECTION_ID_LIMIT_ERROR && may_close(h, cfg, l, a, false, c)
        ||| closed_by_them(h, a) && c == NO_ERROR
        // which error of HTTP/3's stands behind it (RFC 9000 §10.2.3)
        ||| !(k is OneRtt) && c == APPLICATION_ERROR && exists|y: u64| #[trigger] app_known(h, cfg, l, a, y)
    }
}

/// Each CONNECTION_CLOSE among `ps`, sent after the acts `a`, is `close_known`, and names no frame type.
pub open spec fn dgram_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> (#[trigger] ps[j].frames[i] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        frame_type,
        ..
    } ==> frame_type == 0 && close_known(h, cfg, l, a, ps[j].kind, app, error_code))
}

/// Of every datagram of the life.
pub open spec fn closes_known(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_closes(h, cfg, l, l.acts.take(n), ps))
}

/// The same of the packets refused: one that arrived among `a` ended the connection, so a close after it has its code and is no
/// HTTP/3 error.
pub open spec fn refused_first(a: Seq<Act>, app: bool, c: u64) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Refused { code, .. } ==> !app && code == c)
}

/// Each CONNECTION_CLOSE among `ps`, sent after the acts `a`, is `first_ended` and `refused_first`.
pub open spec fn dgram_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> (#[trigger] ps[j].frames[i] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } ==> first_ended(h, cfg, l, a, app, error_code) && refused_first(a, app, error_code))
}

/// No close of the life passes over a frame that had to end the connection for a later one, nor over a packet refused.
pub open spec fn closes_first(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_first(h, cfg, l, l.acts.take(n), ps))
}

/// The close with code `c` in a packet of kind `k`, sent after the acts `a`, does not pass over a violation; an APPLICATION_ERROR stands for a
/// code of HTTP/3's that does not.
pub open spec fn close_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    ||| not_milder(h, cfg, l, a, app, c)
    ||| !app && !(k is OneRtt) && c == APPLICATION_ERROR && exists|y: u64| #[trigger] app_known(h, cfg, l, a, y) && not_milder(h, cfg, l, a, true, y)
}

/// Of each CONNECTION_CLOSE among `ps`.
pub open spec fn dgram_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> (#[trigger] ps[j].frames[i] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } ==> close_timely(h, cfg, l, a, ps[j].kind, app, error_code))
}

/// Some packet of `ps` says H3_NO_ERROR.
#[verifier::opaque]
pub open spec fn says_no_error(ps: Seq<SpecOutPacket>) -> bool {
    exists|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && (#[trigger] ps[m].frames[x] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } && app && error_code == h3::codes::H3_NO_ERROR)
}

/// By the acts `a` there had been a point, after a clock read that followed the request to stop, with nothing to end the connection.
#[verifier::opaque]
pub open spec fn quiet_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|n: int, t: int| 0 <= t < n <= a.len() && (#[trigger] a[t] matches Act::Tick { at } && stopped(h, at)) && !must_close(h, cfg, l, #[trigger] a.take(n))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# An endpoint that completes a
//# graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
//# the connection.
/// H3_NO_ERROR is not the code for an error (RFC 9000 §11): a server that says it had, since it was asked to stop, a moment with nothing to end
/// the connection. One that found its violation before it was asked has none. A violation that arrives once the server has closed the
/// connection, before the close goes out, is not told from one behind the close, and is accepted.
#[verifier::opaque]
pub open spec fn closes_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> says_no_error(ps) ==> quiet_once(h, cfg, l,
        l.acts.take(n)))
}

/// Of every datagram of the life.
pub open spec fn closes_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_timely(h, cfg, l, l.acts.take(n), ps))
    &&& closes_quiet(h, cfg, l)
}

/// The bytes that HTTP/3 has read by the acts `a` of a unidirectional stream of the client's are in error: its control stream or a QPACK
/// stream breaks a rule or ends, is the second of its type, or the stream is a push stream.
pub open spec fn uni_ends(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    exists|id: u64, c: u64| id % 4 == 2 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
}

/// The bytes of a request stream that HTTP/3 had read by the acts `a` are in error, and so are those that it needed (`request_ends`).
pub open spec fn req_ends(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    exists|id: u64, c: u64| id % 4 == 0 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) && request_ends(
        h, l, a, id)
}

/// D2: by the acts `a` the connection must end, for a packet refused, for a frame that breaks a rule, for what TLS or the client's
/// transport parameters are, for a unidirectional stream of HTTP/3's, for a request stream while the server needed it, or for a
/// critical stream that a frame closed.
pub open spec fn must_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let (_, ev, stop) = tls(h, cfg, l, a);
    ||| exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused
    ||| exists|n: int| #[trigger] act_ends(h, cfg, a, n)
    ||| stop is Some
    ||| uni_ends(h, l, a)
    ||| req_ends(h, l, a)
    ||| critical_ends(h, a)
    ||| left_behind(h, cfg, l, a)
    ||| peer_params(ev) matches Some(b) && match rfc_transport_params(b, true) {
        Err(_) => true,
        Ok(t) => t.initial_source_connection_id != Some(first_scid(a)),
    }
}

/// From then on every datagram of the life has only its CONNECTION_CLOSE: the violation is not passed over. `sent_allowed` asks it of each
/// (`ending`); that the close does go out is `Duty::Close`.
pub open spec fn errors_end(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (must_end(h, cfg, l, l.acts.take(n))
        ==> only_closes(ps)))
}

/// Every CONNECTION_CLOSE among `ps` is a transport close for an error: a violation, or what an RFC permits a close for; not NO_ERROR, and
/// no application's.
pub open spec fn in_error(ps: Seq<SpecOutPacket>) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> (#[trigger] ps[m].frames[x] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } ==> !app && error_code != NO_ERROR && error_code != APPLICATION_ERROR)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
//# An endpoint that receives a CONNECTION_CLOSE frame MAY send a single
//# packet containing a CONNECTION_CLOSE frame before entering the
//# draining state, using a NO_ERROR code if appropriate.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint in the closing state sends a packet containing a
//# CONNECTION_CLOSE frame in response to any incoming packet that it
//# attributes to the connection.
/// What `ps` may be once the client closed: one close; and that again only for an error in the packet that brought the client's close, in front
/// of it: the server had closed before it came to the client's, so it is closing, not draining. An error in a later packet, or behind the
/// client's close, is no reason: the connection is draining by then.
pub open spec fn after_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    closed_by_us(h, a) is Some ==> ours_first(h, cfg, l, a, ps)
}

/// Each CONNECTION_CLOSE among `ps` has the code of an error that came before the client's close.
pub open spec fn ours_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> (#[trigger] ps[m].frames[x] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } ==> close_in_front(h, cfg, l, a, ps[m].kind, app, error_code))
}

/// A close with code `c`, HTTP/3's if `app`, in a packet of kind `k`, is for an error in front of the client's close: a frame that breaks a rule,
/// what TLS finds in CRYPTO bytes, or what HTTP/3 finds in stream bytes. A server may hand those on as it reads each frame, so TLS and HTTP/3 may
/// stop before it comes to the client's CONNECTION_CLOSE. Never NO_ERROR nor H3_NO_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a CONNECTION_CLOSE
//# of type 0x1c when sending the frame in Initial or Handshake packets.
pub open spec fn close_in_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    if app {
        h3_stopped_first(h, l, a, c)
    } else {
        ||| c != NO_ERROR && c != APPLICATION_ERROR && (broke_first(h, cfg, l, a, c) || tls_stopped_first(h, cfg, l, a, c))
        ||| !(k is OneRtt) && c == APPLICATION_ERROR && exists|y: u64| #[trigger] h3_stopped_first(h, l, a, y)
    }
}

/// The client's first CONNECTION_CLOSE is frame `j` of those received by the acts up to `n`, in the packet of act `n`. What is in front of it is
/// `frames_in(h, a.take(n + 1)).take(j)`.
pub open spec fn theirs_at(h: Seq<Ev>, a: Seq<Act>, n: int, j: int) -> bool {
    &&& 0 <= n < a.len() && a[n] is Opened
    &&& frames_in(h, a.take(n)).len() <= j < frames_in(h, a.take(n + 1)).len()
    &&& frames_in(h, a.take(n + 1))[j].f is ConnectionClose
    &&& last_close(frames_in(h, a.take(n + 1)).take(j)) is None
}

/// Acts `n` to `m` of `a` are of one turn: no clock read among them.
pub open spec fn same_turn(a: Seq<Act>, n: int, m: int) -> bool {
    n < m <= a.len() && forall|i: int| n <= i < m ==> !((#[trigger] a[i]) is Tick)
}

/// TLS stopped with `c` for CRYPTO bytes of the packet that brought the client's close, in front of it: it had not stopped before that packet, it
/// was handed no byte that is not in front of the close, and some that the packets before had not brought. It stopped in the turn that took
/// that packet in: a server that hands the bytes on later is draining, and answers nothing.
pub open spec fn tls_stop_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, j: int, c: u64) -> bool {
    let (old, front) = (frames_in(h, a.take(n)), frames_in(h, a.take(n + 1)).take(j));
    &&& theirs_at(h, a, n, j)
    &&& tls(h, cfg, l, a.take(n)).2 is None && tls(h, cfg, l, a).2 == Some(c)
    &&& exists|m: int| #[trigger] same_turn(a, n, m) && tls(h, cfg, l, a.take(m)).2 == Some(c)
    &&& forall|lv: Level| #[trigger] tls_fed(a, lv) <= in_order_of(crypto_chunks(front, kind_at(lv))).len()
    &&& exists|lv: Level| #[trigger] tls_fed(a, lv) > in_order_of(crypto_chunks(old, kind_at(lv))).len()
}

#[verifier::opaque]
pub open spec fn tls_stopped_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    exists|n: int, j: int| #[trigger] tls_stop_at(h, cfg, l, a, n, j, c)
}

/// HTTP/3 stopped with `c` for bytes of stream `id` in the packet that brought the client's close, in front of it: it read no byte and no end that is
/// not in front of the close, and of `id` something that the packets before had not brought. It read `id` so far in the turn that took that
/// packet in.
pub open spec fn h3_stop_at(h: Seq<Ev>, l: Life, a: Seq<Act>, n: int, j: int, id: u64, c: u64) -> bool {
    let (old, front) = (frames_in(h, a.take(n)), frames_in(h, a.take(n + 1)).take(j));
    let (m, fin) = h3_read(a, id);
    &&& theirs_at(h, a, n, j)
    &&& exists|k: int| #[trigger] same_turn(a, n, k) && h3_read(a.take(k), id) == (m, fin)
    &&& forall|i: u64| #[trigger] h3_read(a, i).0 <= bytes_in(front, i).len() && (h3_read(a, i).1 ==> ended_at(front, i, h3_read(a, i).0))
    &&& m > bytes_in(old, id).len() || fin && !ended_at(old, id, m)
    &&& m > 0 && rfc_h3_close(h3_seen(h, l, a), id, fin, c)
}

#[verifier::opaque]
pub open spec fn h3_stopped_first(h: Seq<Ev>, l: Life, a: Seq<Act>, c: u64) -> bool {
    c != h3::codes::H3_NO_ERROR && exists|n: int, j: int, id: u64| #[trigger] h3_stop_at(h, l, a, n, j, id, c)
}

pub open spec fn broke_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    exists|n: int, i: int| #[trigger] before_theirs(h, cfg, l, a, n, i, c)
}

/// Frame `i` of those received by the acts `a` ended the connection with `c` (`frame_closed`). It came in the packet of act `n`, and so did the
/// client's first CONNECTION_CLOSE, behind it.
pub open spec fn before_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, i: int, c: u64) -> bool {
    &&& frame_closed(h, cfg, l, a, n, i, c)
    &&& i < frames_in(h, a.take(n + 1)).len()
    &&& last_close(frames_in(h, a).take(i + 1)) is None
    &&& last_close(frames_in(h, a.take(n + 1))) is Some
}

/// D3: once a packet with the client's CONNECTION_CLOSE opened, a life sends only its close, and that `after_theirs`. `sent_allowed` asks it
/// of each datagram.
pub open spec fn theirs_last(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, l.acts.take(n))) is Some
        ==> only_closes(ps) && after_theirs(h, cfg, l, l.acts.take(n), ps)))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// D5: once the client reset the connection, a life sends nothing. `sent_allowed` asks it of each datagram.
pub open spec fn resets_last(l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Sent ==> !was_reset(l.acts.take(n))
}

} // verus!
