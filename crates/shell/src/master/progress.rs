//! E. Progress: the server never sleeps while it owes something it may send, nor past a time at which it must act
//! (`asleep_ok`), and drops a connection only at its end (`gone_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::critical;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use h3::uni::kind_of_bytes;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, rtt_base};
#[allow(unused_imports)]
use quic::api::recovery::{BURST, N_DATA};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecPlain;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::Level;

#[allow(unused_imports)]
use h3::request::ReqError;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// The path the connection is on: the address the newest 1-RTT packet that is no probe came from, else the first's. Where it cannot go
/// there, or has to leave because the client did not show that it is there (§9.3.2), `Act::Path` says where it is.
pub open spec fn current_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> Addr
    decreases a.len(), 1nat, 0nat, 0nat,
{
    on_path(h, a)
}

/// `current_path`, of the acts alone.
pub open spec fn on_path(h: Seq<Ev>, a: Seq<Act>) -> Addr
    decreases a.len(),
{
    if a.len() == 0 {
        arbitrary()
    } else {
        match a.last() {
            Act::Opened { at, p, .. } if a.len() == 1 || p.kind is OneRtt && !probing(p.frames) && largest_opened(a, p.kind) == Some(
                p.pn,
            ) => ev_peer(h[at]),
            Act::Refused { at, .. } if a.len() == 1 => ev_peer(h[at]),
            Act::Path { to } => to,
            _ => on_path(h, a.drop_last()),
        }
    }
}

/// `Act::Path`: the last packet opened would have the connection on a path that it cannot use (`path_kept`), or the validation of the
/// path it is on has just failed (`path_back`).
#[verifier::opaque]
pub open spec fn path_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    path_kept(h, cfg, l, a, to) || path_back(h, a, to)
}

/// The packet just opened would have the connection on a path that it cannot use: it stays where it was; or, if it cannot use that one
/// either (the packet retired the ID it had there, say), it goes on at an address that was validated.
pub open spec fn path_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    let x = current_path(h, cfg, l, a);
    let was = current_path(h, cfg, l, a.drop_last());
    &&& a.len() > 1 && a.last() is Opened && to != x
    &&& unusable(h, cfg, l, a, x)
    &&& to == was || validated(h, a, to) && unusable(h, cfg, l, a, was)
}

/// The validation of the path the connection is on has just failed: it goes back to the address validated last, of those that carry a
/// QUIC packet.
pub open spec fn path_back(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    may_leave(h, a) && to != on_path(h, a) && back_to(h, a, to)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint that is closing is not required to process any received
//# frame.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# While in the closing state, an endpoint could receive packets from a
//# new source address, possibly indicating a connection migration; see
//# Section 9.  An endpoint in the closing state MUST either discard
//# packets received from an unvalidated address or limit the cumulative
//# size of packets it sends to an unvalidated address to three times the
//# size of packets it receives from that address.
/// Since some datagram came, the connection only closes: that one, or one after it, may have ended it, and the server need not follow the
/// client from then on. (Where else the close may go is as ever an address the client used, within `amp_ok`.)
#[verifier::opaque]
pub open spec fn shut_since(a: Seq<Act>) -> bool {
    exists|n: int| 0 <= n < a.len() && quits(a, n) && ((#[trigger] a[n]) is Opened || a[n] is Refused)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The server waits for an answer from where the connection is, and the client showed that it is at `to`: a connection that ended itself, whose
/// close waits still (for `amp_ok`, say), may give that validation up and go back to `to`. No act tells of it, since `Act::Lapsed` and `Act::Path`
/// are of a connection that goes on; and no time is asked, since the timer of a validation is a SHOULD (§8.2.4, quoted at `lapse_ok`).
#[verifier::opaque]
pub open spec fn waited_out(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    proven(h, a, to) && exists|i: int, d: Seq<u8>| #[trigger] out_at(h, a, i, d, on_path(h, a))
}

/// The last act gave up the validation of the address the connection is on, and it has to leave: the address was not validated before, or
/// was found to carry no QUIC packet (`small_sure`).
#[verifier::opaque]
pub open spec fn left_stranded(h: Seq<Ev>, a: Seq<Act>) -> bool {
    a.len() > 0 && (a.last() matches Act::Lapsed { of } && of.contains(on_path(h, a))) && !usable_at(h, a, on_path(h, a))
}

/// ... and it may leave: the server need not have taken the address for validated, or found that it carries no QUIC packet (`too_small`).
#[verifier::opaque]
pub open spec fn may_leave(h: Seq<Ev>, a: Seq<Act>) -> bool {
    a.len() > 0 && (a.last() matches Act::Lapsed { of } && of.contains(on_path(h, a))) && !usable_sure(h, a, on_path(h, a))
}

/// The server may take it that the client is at `x` (`proven`), and that the path there carries a QUIC packet.
pub open spec fn usable_at(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    proven(h, a, x) && !small_sure(h, a, x)
}

/// It has to take it so.
pub open spec fn usable_sure(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    proven_sure(h, a, x) && !too_small(h, a, x)
}

/// Act `n` validated `to`, and none since another that carries a QUIC packet.
pub open spec fn back_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    exists|n: int| #[trigger] proves_at(h, a, n, to) && usable_at(h, a, to) && forall|m: int, y: Addr|
        n < m && #[trigger] proves_sure(h, a, m, y) && y != to ==> !usable_sure(h, a, y)
}

/// The client showed that it is at `x`, and the server took note (`validated` holds of an answer that came too late as well).
pub open spec fn proven(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| #[trigger] proves_at(h, a, n, x)
}

/// Act `n` opened a Handshake packet from `x` (RFC 9000 §8.1), or the answer to a challenge that was still out there (§8.2.3).
pub open spec fn proves_at(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    0 <= n < a.len() && (a[n] matches Act::Opened { at, p, .. } && (p.kind is Handshake && ev_peer(h[at]) == x || exists|i: int, d: Seq<u8>|
        #[trigger] out_at(h, a.take(n), i, d, x) && p.frames.contains(SpecFrame::PathResponse(d))))
}

/// The client showed that it is at `x`, and the server had to take note.
pub open spec fn proven_sure(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| #[trigger] proves_sure(h, a, n, x)
}

/// Act `n` opened a Handshake packet from `x`, or the answer to a challenge that the server still had to wait for (`sure_answer`), and the
/// address was not forgotten since.
pub open spec fn proves_sure(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len()
    &&& (a[n] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) || exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, a, n, i, d, x)
    &&& forall|m: int| n < m < a.len() ==> #[trigger] a[m] != (Act::Dropped { to: x })
}

/// Act `n` opened the answer to the challenge with the data `d` that act `i` sent to `x`, and the server had to wait for it still. (The packet
/// that brings it may itself take the connection away from `x`: RFC 9000 does not say which of the two is handled first.)
pub open spec fn sure_answer(h: Seq<Ev>, a: Seq<Act>, n: int, i: int, d: Seq<u8>, x: Addr) -> bool {
    &&& 0 <= n < a.len() && answered_by(a[n], d) && sure_out(h, a.take(n), i, d, x)
    &&& !moves_off(h, a, n, x)
    &&& n + 1 < a.len() && a[n + 1] is Path ==> !moves_off(h, a, n + 1, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# A path validation might be abandoned for other reasons besides
//# failure.  Primarily, this happens if a connection migration to a new
//# path is initiated while a path validation on the old path is in
//# progress.
/// The challenge that act `i` sent to `x` is out (`out_at`), its data went to no other address, and the connection did not move away from `x`
/// since: the validation goes on.
pub open spec fn sure_out(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> bool {
    out_at(h, a, i, d, x) && !asks_else(h, a, d, x) && forall|m: int| i < m < a.len() ==> !#[trigger] moves_off(h, a, m, x)
}

/// Act `m` takes the connection from `x` to another address.
pub open spec fn moves_off(h: Seq<Ev>, a: Seq<Act>, m: int, x: Addr) -> bool {
    on_path(h, a.take(m)) == x && on_path(h, a.take(m + 1)) != x
}

/// The challenge with the data `d` that act `i` sent to `x` is out: no answer came, and the server waits for one.
pub open spec fn out_at(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> bool {
    asks_open(h, a, i, d, x) && forall|m: int| i < m < a.len() ==> !ends_wait(#[trigger] a[m], x)
}

/// Act `y` ends the wait for what `x` was asked.
pub open spec fn ends_wait(y: Act, x: Addr) -> bool {
    y == (Act::Dropped { to: x }) || (y matches Act::Lapsed { of } && of.contains(x))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.  When
//# setting this timer, implementations are cautioned that the new path
//# could have a longer round-trip time than the original.  A value of
//# three times the larger of the current PTO or the PTO for the new path
//# (using kInitialRtt, as defined in [QUIC-RECOVERY]) is RECOMMENDED.
/// A challenge is out to `x`, and three PTOs have gone by since, of the path the connection is on or of the one to `x`, whichever is longer.
pub open spec fn lapse_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|i: int, d: Seq<u8>| #[trigger] out_at(h, a, i, d, x) && waits_until(h, cfg, l, a, ev_now(h[a[i]->Sent_at]), x) <= time_of(h, a)
}

/// So of each address of `of`.
#[verifier::opaque]
pub open spec fn all_lapse(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, of: ISet<Addr>) -> bool {
    forall|y: Addr| #[trigger] of.contains(y) ==> lapse_ok(h, cfg, l, a, y)
}

/// The connection can send nothing of use to `x`.
pub open spec fn unusable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    no_id_for(h, a, x) || too_small(h, a, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// No connection ID of the client's is left to send to `x` with: those that the server has for it are set aside for other addresses.
pub open spec fn no_id_for(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|m: Map<Seq<u8>, Addr>| #[trigger] set_aside(h, a, x, m)
}

/// Each ID that the server has for `x` is kept by `m` for another address the client came from, that has none: no two for one address.
pub open spec fn set_aside(h: Seq<Ev>, a: Seq<Act>, x: Addr, m: Map<Seq<u8>, Addr>) -> bool {
    &&& m.is_injective()
    &&& forall|c: Seq<u8>| #[trigger] own_id(h, a, c, x) ==> c.len() > 0 && m.contains_key(c) && m[c] != x && addrs(h, a).contains(m[c])
        && without_id(h, a, m[c])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value,
//# in which case it MAY continue to use the current connection ID with
//# the new remote address while still sending from the same local
//# address.
/// The server has the client's ID `c` for `x`, whatever it made of that MAY: given under one number, which is that of no other ID (§19.15), not
/// retired, and gone to no other address. Another one that `cid_for` lets go to `x` it need not use there.
pub open spec fn own_id(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    &&& !twice_given(h, a, c) && exists|s: u64| #[trigger] is_num(h, a, s, c) && !we_retired(h, a, s)
    &&& forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) ==> y == x || c.len() == 0
}

/// The client gave `c`, and no other ID, as its number `s`.
pub open spec fn is_num(h: Seq<Ev>, a: Seq<Act>, s: u64, c: Seq<u8>) -> bool {
    is_seq(frames_in(h, a), a, s, c) && forall|d: Seq<u8>| #[trigger] is_seq(frames_in(h, a), a, s, d) ==> d == c
}

/// No ID that was used to send to `y` is one the server has for it still; or `y` shared an ID with another address by that MAY, and may have
/// had to give it up when the client used IDs of ours that tell the two apart.
pub open spec fn without_id(h: Seq<Ev>, a: Seq<Act>, y: Addr) -> bool {
    forall|n: int, d: Seq<u8>| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], d, y) ==> !own_id(h, a, d, y) || shares_id(h, a, y)
}

/// The client used one ID of ours from `y` and from another address.
pub open spec fn shares_id(h: Seq<Ev>, a: Seq<Act>, y: Addr) -> bool {
    exists|z: Addr| z != y && #[trigger] one_id(h, a, y, z)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// The path to `x` was found to carry no 1200 bytes: the client answered a challenge there, and one in a datagram of that size timed out.
/// Not one that the server saw carry as much before: a challenge to the path a client left has no answer either (§9.3.3), and says nothing of
/// its size.
pub open spec fn too_small(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    validated(h, a, x) && !carried_sure(h, a, x) && exists|n: int| #[trigger] small_at(h, a, n, x)
}

/// The path to `x` was found to carry no 1200 bytes, and the server had to see it.
pub open spec fn small_sure(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| #[trigger] small_sure_at(h, a, n, x)
}

/// Act `n` gave up the wait for the answer to a challenge in 1200 bytes, `x` validated before; none such was answered, and the client did not
/// show itself at `x` since.
pub open spec fn small_sure_at(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && (a[n] matches Act::Lapsed { of } && of.contains(x)) && proven_sure(h, a.take(n), x)
    &&& exists|i: int, d: Seq<u8>| #[trigger] sure_out(h, a.take(n), i, d, x) && full_dgram(h, a[i])
    &&& !carried_full(h, a, x) && forall|m: int| n < m ==> !#[trigger] proves_at(h, a, m, x)
}

/// Act `y` sent a datagram of 1200 bytes or more.
pub open spec fn full_dgram(h: Seq<Ev>, y: Act) -> bool {
    y matches Act::Sent { at, .. } && ev_data(h[at]).len() >= 1200
}

/// Datagrams of 1200 bytes went to `x`, and the server had to see it: the handshake was there, or a challenge in one was answered while the
/// server had to wait for that, and the path was not forgotten since.
pub open spec fn carried_sure(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| #[trigger] proves_sure(h, a, n, x) && (a[n]->Opened_p.kind is Handshake && ev_peer(h[a[n]->Opened_at]) == x || exists|i: int, d: Seq<u8>| #[trigger]
        sure_answer(h, a, n, i, d, x) && full_dgram(h, a[i]))
}

/// Datagrams of 1200 bytes went to `x`: the handshake was there (RFC 9000 §14.1), or a challenge in one was answered, and the path was not
/// forgotten since.
pub open spec fn carried_full(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x)
    ||| exists|i: int| 0 <= i < a.len() && #[trigger] challenged(h, a, i, x, true) && ev_data(h[a[i]->Sent_at]).len() >= 1200
        && forall|m: int| i < m < a.len() ==> #[trigger] a[m] != (Act::Dropped { to: x })
}

/// Act `n` gave up the wait for the answer to a challenge in 1200 bytes, `x` validated before.
pub open spec fn small_at(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && (a[n] matches Act::Lapsed { of } && of.contains(x)) && proven(h, a.take(n), x)
    &&& exists|i: int, d: Seq<u8>| #[trigger] out_at(h, a.take(n), i, d, x) && ev_data(h[a[i]->Sent_at]).len() >= 1200
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.1
//# PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
//# are "probing frames", and all other frames are "non-probing frames".
pub open spec fn probing(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]) is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId
        || fs[i] is Padding
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient has no unused
//# connection IDs from the peer, it will not be able to send anything on
//# the new path until the peer provides one; see Section 9.5.
/// The client left us no connection ID to send with to where it is now.
pub open spec fn mute(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, current_path(h, cfg, l, a))
}

/// Nothing but the client's silence keeps a full datagram from going out: there is room for it (`room_on`) and a connection ID to send it
/// with, and the path carries 1200 bytes (RFC 9000 §14.2, quoted at `too_small`).
pub open spec fn may_fly(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let to = current_path(h, cfg, l, a);
    room_on(h, cfg, l, a, to) && !mute(h, cfg, l, a) && !too_small(h, a, to)
}

/// The window of the path to `to`, the burst limit and the amplification limit all have room for a full datagram.
pub open spec fn room_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    &&& flight_bytes(h, cfg, l, a, to) + MIN_INITIAL_DATAGRAM <= cc(h, a, to).cwnd
    // (a probe's datagrams among them, which the connection counts too: RFC 9002 §7.7)
    &&& burst_most(h, a) + MIN_INITIAL_DATAGRAM <= BURST
    &&& roomy(h, cfg, l, a, h.len(), to)
}

/// And the server has room to remember one more packet: a client that acknowledges nothing could else have us remember any number.
/// No excuse where an RFC has the frame sent at once: `able` asks this neither of a PATH_RESPONSE nor of a HANDSHAKE_DONE.
pub open spec fn may_go(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    may_fly(h, cfg, l, a) && tracked(h, cfg, l, a) < N_DATA
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.1
//# To correctly implement congestion control, a QUIC sender tracks every
//# ack-eliciting packet until the packet is acknowledged or lost
/// How many packets the server has to remember: those in flight and neither acknowledged nor lost. One that has `N_DATA` may wait until
/// the client or the loss timer frees one. The number is our own, no RFC gives one: a table of `MAX_RECORDS`, whose last `R_P` places are
/// kept for the probes, which must go whatever is in flight (RFC 9002 §6.2.4, §7.5; `Duty::Probe`).
#[verifier::opaque]
pub open spec fn tracked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> nat {
    pkts(h, a).filter(|x: Pkt| x.counts && outstanding(h, cfg, l, a, x)).len()
}

/// A packet that is not `missing` carries what `carries` looks for.
pub open spec fn carried_by(h: Seq<Ev>, a: Seq<Act>, carries: spec_fn(Fr) -> bool) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && carries(#[trigger] frames_out(h, a)[i]) && !missing(
        h,
        a,
        frames_out(h, a)[i].k,
        frames_out(h, a)[i].pn,
    )
}

/// Byte `o` of stream `id` (or its end) is owed: never sent, or sent only in packets that were lost.
#[verifier::opaque]
pub open spec fn owes_stream(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, l: Life, id: u64, o: nat) -> bool {
    &&& answered(h, cfg, l, a, id) && !stream_stopped(h, a, id)
    &&& if id == 3 { o < ctrl_preamble().len() } else { o <= l.out[id].len() }
    &&& !carried_by(h, a, |x: Fr| covers(x, id, o))
}

/// We reset stream `id`, or the client asked us to stop.
pub open spec fn stream_stopped(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    reset_by(frames_out(h, a), id) || stopped_by(frames_in(h, a), id)
}

/// The client's flow control lets byte `o` of stream `id` go.
pub open spec fn has_credit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat) -> bool {
    let ev = tls(h, cfg, l, a).1;
    let s = frames_out(h, a);
    ||| o < high(s, id)
    ||| o < may_send(ev, frames_in(h, a), id) && high_all(s) < may_send_all(ev, frames_in(h, a)) && (id % 4 == 3 ==> id / 4 < max_streams(
        frames_in(h, a),
        false,
        their_tp(ev).initial_max_streams_uni,
    ))
    // the end alone needs no credit
    ||| o == l.out[id].len() && o == high(s, id)
}

/// Byte `o` of stream `id` is on its way: a packet not `missing` carries it, and none that does is acknowledged.
pub open spec fn on_way(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    carried_by(h, a, |x: Fr| covers(x, id, o)) && !byte_reached(h, a, id, o)
}

/// `x` is a STREAM frame of `id` with fewer than `FLOOR` bytes, and with some.
pub open spec fn short_piece(x: Fr, id: u64) -> bool {
    x.f matches SpecFrame::Stream { stream_id, data, .. } && stream_id == id && 0 < data.len() < quic::ranges::FLOOR
}

/// The frames `s` of those sent are `MAX_FLUSH` short pieces of stream `id`, each begun where or after the one before it ended, and all end
/// past byte `o`, which is on its way.
pub open spec fn short_run(h: Seq<Ev>, a: Seq<Act>, id: u64, s: Seq<int>, o: nat) -> bool {
    let f = frames_out(h, a);
    &&& s.len() == quic::ranges::MAX_FLUSH && on_way(h, a, id, o)
    &&& forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < f.len() && short_piece(f[s[i]], id) && o < end_on(f[s[i]].f, id)
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> end_on(f[#[trigger] s[i]].f, id) <= f[#[trigger] s[j]].f->Stream_offset
}

/// Each of `s` begins a run of acknowledged bytes of stream `id`: `MAX_SEND_RANGES` runs, behind byte `o`, which is on its way.
pub open spec fn gap_run(h: Seq<Ev>, a: Seq<Act>, id: u64, s: Seq<nat>, o: nat) -> bool {
    &&& s.len() == quic::send_stream::MAX_SEND_RANGES && on_way(h, a, id, o)
    &&& forall|i: int| 0 <= i < s.len() ==> o < #[trigger] s[i] < high(frames_out(h, a), id) && byte_reached(h, a, id, s[i]) && !byte_reached(
        h,
        a,
        id,
        (s[i] - 1) as nat,
    )
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

/// How many bytes of stream `id` never sent before the client's credit lets go.
pub open spec fn new_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> int {
    let ev = tls(h, cfg, l, a).1;
    let (s, g) = (frames_out(h, a), frames_in(h, a));
    let x = l.out[id].len() - high(s, id);
    let y = may_send(ev, g, id) - high(s, id);
    let z = may_send_all(ev, g) - high_all(s);
    if x <= y && x <= z { x } else if y <= z { y } else { z }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13
//# A sender
//# MAY wait for a short period of time to collect multiple frames before
//# sending a packet that is not maximally packed, to avoid sending out
//# large numbers of small packets.
/// The server may keep the next new bytes of stream `id` until the client acknowledges more of it: they would make one more short piece
/// behind `MAX_FLUSH` others, or its record of what was acknowledged out of order has `MAX_SEND_RANGES` runs. No sentence of an RFC has a
/// byte leave at once; both counts keep what a client can make a server remember small, and both rest on a byte on its way, so that an
/// acknowledgement or a loss ends the wait.
#[verifier::opaque]
pub open spec fn kept_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    ||| new_left(h, cfg, l, a, id) < quic::ranges::FLOOR && exists|s: Seq<int>, o: nat| #[trigger] short_run(h, a, id, s, o)
    ||| exists|s: Seq<nat>, o: nat| #[trigger] gap_run(h, a, id, s, o)
}

/// Byte `o` of stream `id`, or its end there, waits behind bytes never sent, or is one.
pub open spec fn is_new(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64, o: nat) -> bool {
    high(frames_out(h, a), id) <= o && high(frames_out(h, a), id) < l.out[id].len()
}

pub open spec fn owes_crypto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, o: nat) -> bool {
    &&& o < tls_messages(tls(h, cfg, l, a).1, level_of(k)).len() && !discarded(h, cfg, l, a, k)
    &&& !carried_by(h, a, |x: Fr| x.k == k && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len()))
}

/// HANDSHAKE_DONE is owed until a packet not lost carries it (RFC 9001 §4.1.2).
pub open spec fn owes_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    hs_complete(h, cfg, l, a) && !carried_by(h, a, |x: Fr| x.f is HandshakeDone)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint that receives a STOP_SENDING frame
//# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
//# "Send" state.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Cancellation of stream transmission, as carried in a RESET_STREAM
//# frame, is sent until acknowledged or until all stream data is
//# acknowledged by the peer (that is, either the "Reset Recvd" or
//# "Data Recvd" state is reached on the sending part of the stream).
/// Stream `id` is owed a RESET_STREAM: we reset it, in packets all lost; or it has not sent its end, and the client asked us to
/// stop, its request is one that ends in a stream error, it reset the request and there is no response to it, its SETTINGS
/// allow no response, or the request came after our GOAWAY (which may wait to be sent).
pub open spec fn owes_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    &&& id % 4 == 0 && !all_through(h, a, id)
    &&& reset_by(frames_out(h, a), id) || !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)) && {
        ||| stopped_by(frames_in(h, a), id)
        ||| rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_))
        ||| reset_by(frames_in(h, a), id) && h3_read(a, id).0 > 0 && !answered(h, cfg, l, a, id)
        ||| over_their_limit(h, cfg, l, a, id) && !was_replied(a, id)
        ||| (turned_away(h, l, a, id) || turns_away(h, l, a, id)) && h3_read(a, id).0 > 0
    }
    &&& !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# Upon receipt of an increased Retire Prior To field, the peer MUST
//# stop using the corresponding connection IDs and retire them with
//# RETIRE_CONNECTION_ID frames before adding the newly provided
//# connection ID to the set of active connection IDs.
/// The client told us to retire its ID number `seq`, and no packet not lost says that we did; enough others are not on their way.
pub open spec fn owes_retire(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, seq: u64) -> bool {
    let g = frames_in(h, a);
    &&& seq == 0 || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq: q, .. } && q == seq)
    &&& exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq
        < retire_prior_to)
    &&& !carried_by(h, a, |x: Fr| x.f == SpecFrame::RetireConnectionId(seq))
    &&& !retires_out(h, cfg, a)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# An endpoint SHOULD allow for sending and tracking a number of
//# RETIRE_CONNECTION_ID frames of at least twice the value of the
//# active_connection_id_limit transport parameter.
/// That many are on their way: the next may wait, as we SHOULD limit those not acknowledged (§5.1.2).
#[verifier::opaque]
pub open spec fn retires_out(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    told_seqs(frames_in(h, a)).filter(|q: int| in_air(h, a, SpecFrame::RetireConnectionId(q as u64))).len() >= 2 * cfg.params@.active_connection_id_limit
}

/// Frame `f` is in a packet of ours neither acknowledged nor lost.
pub open spec fn in_air(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f == f && !is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
        && !is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Similarly, a request to cancel stream transmission, as encoded in
//# a STOP_SENDING frame, is sent until the receiving part of the
//# stream enters either a "Data Recvd" or "Reset Recvd" state; see
//# Section 3.5.
/// We asked the client to stop sending on `id`, in packets all lost, and do not know where the stream ends.
pub open spec fn owes_stop(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    &&& stopped_by(frames_out(h, a), id) && !(exists|n: nat| #[trigger] final_size(frames_in(h, a), id, n))
    &&& !carried_by(h, a, |x: Fr| x.f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint SHOULD supply a new connection ID when the peer retires a
//# connection ID.
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An
//# endpoint MAY limit the total number of connection IDs issued for each
//# connection to avoid the risk of running out of connection IDs; see
//# Section 10.3.2.
/// The client holds fewer of our IDs than it allows, by the packets not lost, and than `ISSUE_CAP_ACTIVE`; and the connection has
/// not issued `ISSUE_CAP_LIFETIME`.
pub open spec fn owes_id(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let n = our_seqs(kept_out(h, a), frames_in(h, a)).len();
    &&& n < their_tp(tls(h, cfg, l, a).1).active_connection_id_limit && n < quic::cid::ISSUE_CAP_ACTIVE
    &&& seqs_issued(kept_out(h, a)).len() < quic::cid::ISSUE_CAP_LIFETIME
}

/// Act `n` opened a packet that challenges the address it came from with `x`, and no answer went there since.
pub open spec fn owes_echo(h: Seq<Ev>, a: Seq<Act>, n: int, x: Seq<u8>) -> bool {
    &&& 0 <= n < a.len() && (a[n] matches Act::Opened { p, .. } && p.frames.contains(SpecFrame::PathChallenge(x)))
    &&& forall|m: int| n < m < a.len() ==> ((#[trigger] a[m]) matches Act::Sent { at, ps, .. } ==> ev_peer(h[at]) != ev_peer(
        h[a[n]->Opened_at],
    ) || times_in(frames_of(0, ev_peer(h[at]), ps), SpecFrame::PathResponse(x)) == 0)
}

/// The client moved to an address not validated, and no challenge to it is out (RFC 9000 §9.3, quoted at `sent_allowed`).
pub open spec fn owes_challenge(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let to = current_path(h, cfg, l, a);
    !validated(h, a, to) && !challenge_out(h, cfg, l, a, to)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# To ensure that the path MTU is large enough, the endpoint
//# MUST perform a second path validation by sending a PATH_CHALLENGE
//# frame in a datagram of at least 1200 bytes.
/// The client answered a challenge that went to `x` in a datagram of less than 1200 bytes, none went there in one of 1200, and none is out; and the client
/// has sent more from there since the answer (`came_after`).
#[verifier::opaque]
pub open spec fn owes_wide(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& exists|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, true) && ev_data(h[a[n]->Sent_at]).len() < MIN_INITIAL_DATAGRAM && exists|i: int|
        n < i < a.len() && #[trigger] came_after(h, a, n, i, x)
    &&& forall|n: int, b: bool| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, b) ==> ev_data(h[a[n]->Sent_at]).len() < MIN_INITIAL_DATAGRAM
    &&& !challenge_out(h, cfg, l, a, x)
}

/// Act `i` opened a 1-RTT packet from `x`, itself no answer to a challenge, when one that act `n` sent there was answered already. (A packet may answer
/// several paths' challenges at once, and a server may start the second validations one packet after another.)
pub open spec fn came_after(h: Seq<Ev>, a: Seq<Act>, n: int, i: int, x: Addr) -> bool {
    &&& a[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && forall|j: int| 0 <= j < p.frames.len() ==> !((
    #[trigger] p.frames[j]) is PathResponse)
    &&& challenged(h, a.take(i), n, x, true)
}

/// A challenge to `x` waits for its answer, neither `missing` nor given up.
pub open spec fn challenge_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && time_of(h, a) < waits_until(
        h,
        cfg,
        l,
        a.take(n),
        ev_now(h[a[n]->Sent_at]),
        x,
    ) && exists|j: int| 0 <= j < a[n]->Sent_ps.len() && !missing(h, a, (#[trigger] a[n]->Sent_ps[j]).kind, a[n]->Sent_ps[j].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
/// The client seems to have left `x`, by act `m`, and `x` was sent no challenge since, nor waits for the answer to an earlier one.
/// (One is asked for, not a second when it is lost: §9.3.3 has the validation time out then.)
pub open spec fn owes_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& x != current_path(h, cfg, l, a) && !challenge_out(h, cfg, l, a, x)
    &&& exists|m: int| #[trigger] left_by(h, cfg, l, a, m, x) && forall|n: int, b: bool| m < n < a.len() ==> !#[trigger] challenged(h, a, n, x, b)
}

/// The packet act `m` opened came from elsewhere than `x`, the path until then, and moved the connection there; it did not stay on `x`.
pub open spec fn left_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, x: Addr) -> bool {
    &&& 0 < m < a.len() && a[m] is Opened && !(m + 1 < a.len() && a[m + 1] == (Act::Path { to: x }))
    &&& current_path(h, cfg, l, a.take(m)) == x && current_path(h, cfg, l, a.take(m + 1)) != x
}

/// The frames sent in packets not `missing`.
pub open spec fn kept_out(h: Seq<Ev>, a: Seq<Act>) -> Seq<Fr> {
    frames_out(h, a).filter(|x: Fr| !missing(h, a, x.k, x.pn))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.2
//# Therefore, a receiver MUST NOT wait for a
//# STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
//# MAX_STREAM_DATA or MAX_DATA frame; doing so could result in the
//# sender being blocked for the rest of the connection.
/// What the client may send, by the packets not lost, is `n`, and it sent it all, with no byte missing before it: on the
/// connection, if it sent nothing past the end of a stream (§4.5: what is past it uses no credit); and there is a larger limit to give
/// (`VARINT_MAX` is the largest a frame can say, §16);
pub open spec fn owes_data(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: u64) -> bool {
    let g = frames_in(h, a);
    &&& n == max_data(kept_out(h, a), cfg.params@.initial_max_data) && high_all(g) >= n
    &&& forall|k: u64| #[trigger] bytes_in(g, k).len() == high(g, k) || reset_by(g, k)
    &&& forall|k: u64, m: nat| #[trigger] final_size(g, k, m) ==> high(g, k) <= m
    &&& n < h3::frame::VARINT_MAX
}

/// on its stream `id`, whose end has not come and which we did not stop;
pub open spec fn owes_stream_data(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, id: u64, n: u64) -> bool {
    let g = frames_in(h, a);
    let s = kept_out(h, a);
    &&& id % 2 == 0 && high(g, id) > 0
    &&& n == max_stream_data(
        s,
        id,
        if id % 4 == 0 { cfg.params@.initial_max_stream_data_bidi_remote } else { cfg.params@.initial_max_stream_data_uni },
    ) && bytes_in(g, id).len() >= n && n < h3::frame::VARINT_MAX
    &&& !(exists|m: nat| #[trigger] final_size(g, id, m)) && !stopped_by(s, id)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# An endpoint MUST NOT wait
//# to receive this signal before advertising additional credit, since
//# doing so will mean that the peer will be blocked for at least an
//# entire round trip, and potentially indefinitely if the peer chooses
//# not to send STREAMS_BLOCKED frames.
/// or request streams: it opened all it may, and fewer than half as many as it might at first, or none, are not over yet. One request
/// that takes long keeps no other from being made.
pub open spec fn owes_streams(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64) -> bool {
    let c = streams_open(h, l, a, n);
    &&& n == max_streams(kept_out(h, a), true, cfg.params@.initial_max_streams_bidi) && n < pow2(60)
    &&& n > 0 ==> opened_up_to(frames_in(h, a), (4 * (n - 1)) as u64)
    &&& c == 0 || 2 * c < cfg.params@.initial_max_streams_bidi
}

/// The client opened request stream `id`, by a frame of it or of a later one (RFC 9000 §3.2).
pub open spec fn opened_up_to(g: Seq<Fr>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && (stream_of((#[trigger] g[i]).f) matches Some(x) && x % 4 == 0 && x >= id)
}

/// How many of the first `n` request streams are not over.
pub open spec fn streams_open(h: Seq<Ev>, l: Life, a: Seq<Act>, n: u64) -> nat {
    vstd::set_lib::set_int_range(0, n as int).filter(|k: int| !stream_over(h, l, a, (4 * k) as u64)).len()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# In either case, the endpoint sends a
//# RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
//# state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# Once a packet containing a RESET_STREAM has been acknowledged, the
//# sending part of the stream enters the "Reset Recvd" state, which is a
//# terminal state.
/// Request stream `id` is over, in both directions (RFC 9000 §3.1, §3.2): the client reset it or all it sent there is here, and it
/// acknowledged our end, or, of one we reset, the reset. (One we reset is not counted while bytes of another response wait to be sent: its
/// own response may wait behind them, `clogged`.)
pub open spec fn stream_over(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    let g = frames_in(h, a);
    &&& reset_by(g, id) || exists|n: nat| #[trigger] ended_at(g, id, n) && bytes_in(g, id).len() == n
    &&& all_through(h, a, id)
    &&& reset_by(frames_out(h, a), id) ==> !clogged(h, l, a) && reached_them(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. }
        && stream_id == id)
}

/// The ack-eliciting packet opened by act `i` is in no ACK frame sent, though the server must remember it.
pub open spec fn unacked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    a[i] matches Act::Opened { p, .. } && eliciting(p.frames) && !discarded(h, cfg, l, a, p.kind) && !let_go(a, p.kind, p.pn) && !(exists|j: int|
        0 <= j < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[j]).k == p.kind && (frames_out(h, a)[j].f matches SpecFrame::Ack(x)
            && ack_contains(x, p.pn)))
}

/// The most bytes of a datagram that is one packet of nothing but an ACK of `n` ranges: 61 of the packet's header and tag, 26 of a frame with
/// one range, 16 for each more.
pub open spec fn ack_datagram(n: nat) -> int {
    71 + 16 * if n == 0 { 1 } else { n as int }
}

/// `s` rises, and each of it begins a run of packet numbers of `k` opened: an ACK of them all has a range for each run.
pub open spec fn run_starts(a: Seq<Act>, k: PacketKind, s: Seq<u64>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    &&& forall|i: int| 0 <= i < s.len() ==> was_opened(a, k, #[trigger] s[i]) && (s[i] == 0 || !was_opened(a, k, (s[i] - 1) as u64))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8
//# Therefore, after receiving packets from an address that is not yet
//# validated, an endpoint MUST limit the amount of data it sends to the
//# unvalidated address to three times the amount of data received from
//# that address.
/// The amplification limit lets an acknowledgement of `k`'s packets go to where the client is: one of every run opened, or of the
/// `MAX_ACK_RANGES` a server need remember (`forgotten`). On a path that carries no 1200 bytes none goes (§14.2, quoted at `too_small`).
#[verifier::opaque]
pub open spec fn ack_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    let to = current_path(h, cfg, l, a);
    &&& !too_small(h, a, to)
    &&& validated(h, a, to) || forall|s: Seq<u64>| #[trigger] run_starts(a, k, s) && s.len() <= quic::ack_track::MAX_ACK_RANGES ==> bytes_to(h, a, to)
        + ack_datagram(s.len()) <= 3 * bytes_from(h, cfg, l, h.len(), to)
}

/// Everything the connection may be waiting for with the client silent, and when: `t` is a time by which it must act.
pub open spec fn due_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    if ending(h, cfg, l, a) {
        end_at(h, cfg, l, a, true) == Some(t)
    } else {
        // the probe timeout (RFC 9002 §6.2), not set while the amplification limit leaves nothing to send
        ||| exists|k: PacketKind| #[trigger] pto_at(h, cfg, l, a, k) == Some(t) && !mute(h, cfg, l, a) && (validated(h, a, current_path(h, cfg, l, a))
            || may_answer(h, cfg, l, a))
        ||| lost_at(h, cfg, l, a, t)
        // an acknowledgement goes out within our max_ack_delay, at once before the handshake is confirmed (RFC 9000 §13.2.1)
        // unless the amplification limit leaves no room for one
        ||| !mute(h, cfg, l, a) && exists|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && ack_room(h, cfg, l, a, a[i]->Opened_p.kind) && t == time_of(h, a.take(i)) + if a[i]->Opened_p.kind
            is OneRtt { cfg.params@.max_ack_delay * 1000 } else { 0 }
        // the idle timeout (RFC 9000 §10.1)
        ||| idle_at(h, cfg, l, a, true) == Some(t)
        // the end of the wait for the answer to a challenge (RFC 9000 §8.2.4): the connection may have to leave that path (§9.3.2)
        ||| lapse_by(h, cfg, l, a, t)
    }
}

/// A challenge is out, and three times the longest PTO of the connection's paths after it is `t`.
pub open spec fn lapse_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    exists|i: int, d: Seq<u8>, x: Addr| #[trigger] out_at(h, a, i, d, x) && t == ev_now(h[a[i]->Sent_at]) + longest_ptos(h, cfg, l, a, a.len())
}

/// Three times the current PTO, the closing and draining periods (RFC 9000 §10.2).
pub open spec fn three_ptos(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> int
    decreases a.len(), 2nat, 0nat, 0nat,
{
    3 * rtt_base(rtt(h, cfg, l, a, current_path(h, cfg, l, a)), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt)
}

/// The same by the longest PTO of the first `n` acts' addresses.
pub open spec fn longest_ptos(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat) -> int
    decreases n,
{
    if n == 0 || n > a.len() {
        0
    } else {
        let r = longest_ptos(h, cfg, l, a, (n - 1) as nat);
        match a[n - 1] {
            Act::Opened { at, .. } | Act::Refused { at, .. } => {
                let p = 3 * rtt_base(rtt(h, cfg, l, a, ev_peer(h[at])), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt);
                if p > r { p } else { r }
            },
            _ => r,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When a PTO timer expires, the PTO backoff MUST be increased, resulting
//# in the PTO period being set to twice its current value.
/// How long a connection that ends, or is idle, is kept: at least three times the PTO of its path, and with `long` at most
/// three times the longest of its paths. The current PTO is the one with its backoff: each that expired since the last
/// acknowledgement doubled it.
pub open spec fn kept_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> int {
    let p = if long {
        longest_ptos(h, cfg, l, a, a.len())
    } else {
        three_ptos(h, cfg, l, a)
    };
    p * pow2(pto_count(h, cfg, l, a))
}

/// Three times the PTO of the path to `x`, without its backoff.
pub open spec fn ptos_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> int {
    3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO backoff factor is reset when an acknowledgment is received,
//# except in the following case.
/// `pto_count` once the first `n` frames of the packet that `o` opened after `q` were taken.
pub open spec fn count_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int) -> nat {
    if exists|i: int| 0 <= i < n && #[trigger] news(h, cfg, l, q, o, i) { 0 } else { pto_count(h, cfg, l, q) }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2
//# When Initial or Handshake keys are discarded, the PTO and loss
//# detection timers MUST be reset, because discarding keys indicates
//# forward progress and the loss detection timer might have been set for a
//# now- discarded packet number space.
/// The packet that `o` opened after `q` ends the Initial space, whichever of its frames were taken, and the backoff with it.
pub open spec fn ends_initial(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act) -> bool {
    o->Opened_p.kind is Handshake && !discarded(h, cfg, l, q, PacketKind::Initial)
}

/// `kept_for` of a connection that ended within the packet the last act of `a` opened, once `n` of its frames were taken: they alone gave
/// the round trip a sample and ended the backoff. The path is the one before the packet or after it: which it is may not be settled yet.
#[verifier::opaque]
pub open spec fn kept_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, long: bool) -> int {
    let (q, o) = (a.drop_last(), a.last());
    let b = q.push(cut_to(o, n));
    let x = ptos_to(h, cfg, l, b, current_path(h, cfg, l, a));
    let y = if q.len() == 0 { x } else { ptos_to(h, cfg, l, b, current_path(h, cfg, l, q)) };
    let c = if !long && ends_initial(h, cfg, l, q, o) { 0 } else { count_cut(h, cfg, l, q, o, n) };
    (if long { longest_ptos(h, cfg, l, b, b.len()) } else if y < x { y } else { x }) * pow2(c)
}

/// The least of `kept_for` and the first `n + 1` of `kept_cut`; with `long` the most.
pub open spec fn kept_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, long: bool) -> int
    decreases n,
{
    let p = kept_cut(h, cfg, l, a, n as int, long);
    let r = if n == 0 { kept_for(h, cfg, l, a, long) } else { kept_upto(h, cfg, l, a, (n - 1) as nat, long) };
    if long && r < p || !long && p < r { p } else { r }
}

/// How long a connection that ended with the last act of `a` is kept. A packet that ends it does so at one of its frames, and what a server
/// makes of the frames behind that one, or before it, is its own: the PTO is current as any number of them left it.
pub open spec fn ended_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> int {
    match a.last() {
        Act::Opened { p, .. } => kept_upto(h, cfg, l, a, p.frames.len(), long),
        _ => kept_for(h, cfg, l, a, long),
    }
}

/// When the end is over that began with the first act after which the connection is ending.
pub open spec fn end_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match end_at(h, cfg, l, a.drop_last(), long) {
            Some(t) => Some(t),
            None => if ending(h, cfg, l, a) {
                Some(time_of(h, a) + ended_for(h, cfg, l, a, long))
            } else {
                None
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# An endpoint restarts its idle timer when a packet from its peer is
//# received and processed successfully.  An endpoint also restarts its
//# idle timer when sending an ack-eliciting packet if no other ack-
//# eliciting packets have been sent since last receiving and processing
//# a packet.
pub open spec fn last_active(h: Seq<Ev>, a: Seq<Act>) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let q = a.drop_last();
        match a.last() {
            Act::Opened { .. } => time_of(h, a),
            Act::Sent { at, ps, .. } if (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames))
                && !eliciting_since(q) => ev_now(h[at]),
            _ => last_active(h, q),
        }
    }
}

/// An ack-eliciting datagram was sent since the last packet opened.
pub open spec fn eliciting_since(a: Seq<Act>) -> bool
    decreases a.len(),
{
    a.len() > 0 && match a.last() {
        Act::Opened { .. } => false,
        Act::Sent { ps, .. } => (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames)) || eliciting_since(
            a.drop_last(),
        ),
        _ => eliciting_since(a.drop_last()),
    }
}

/// The idle timeout: the smaller of the two advertised, a zero standing for none, but at least three of the
/// current PTO, backoff and all (`kept_for`). With `long`, the latest a server may take it to be.
pub open spec fn idle_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> Option<int> {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, a).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    let p = kept_for(h, cfg, l, a, long);
    if m == 0 {
        None
    } else {
        Some(last_active(h, a) + if m * 1000 < p { p } else { m * 1000 })
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// How long the answer to a challenge sent to `x` at time `t`, after `q`, is waited for: three PTOs, of the current path or
/// of `x` as it was, whichever is longer.
pub open spec fn waits_until(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, t: u64, x: Addr) -> int
    decreases q.len(), 3nat, 0nat, 0nat,
{
    let p = 3 * rtt_base(rtt(h, cfg, l, q, x), their_mad(tls(h, cfg, l, q).1), PacketKind::OneRtt);
    t + if p < three_ptos(h, cfg, l, q) { three_ptos(h, cfg, l, q) } else { p }
}

/// A challenge sent to `x` stayed without its answer for that long; none sent to it since was answered, and the client
/// did not go on using `x`.
pub open spec fn given_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool
    decreases a.len(), 0nat, 0nat, 0nat,
{
    exists|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& t <= time_of(h, a)
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
    }
}

/// Act `i` opened a 1-RTT packet from `x`, no probe, at time `t` or later.
pub open spec fn came_from(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr, t: int) -> bool {
    a[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames) && t <= time_of(h, a.take(i + 1))
}

/// Act `n` sent `x` a PATH_CHALLENGE whose answer has come (`answered`), or has not.
pub open spec fn challenged(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, answered: bool) -> bool {
    a[n] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && exists|i: int| 0 <= i < frames_of(0, x, ps).len() && ((
    #[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d) && (times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0)
        == answered)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.  Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value,
//# in which case it MAY continue to use the current connection ID with
//# the new remote address while still sending from the same local
//# address.
/// The client's ID `c` may be used to send to `x`: not retired, and it may go there (`id_goes`).
pub open spec fn cid_for(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    &&& c == first_scid(a) && !we_retired(h, a, 0) || exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, .. } && cid == c && !we_retired(h, a, seq))
    &&& id_goes(h, a, c, x)
}

/// Unless `c` is empty (§5.1), it was used to another address only if the client's own packets lead from there to `x` (`same_id`), or if the
/// client gave the ID twice, so that one use is of the one number and one of the other (`twice_given`).
pub open spec fn id_goes(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) ==> y == x || c.len() == 0 || same_id(h, a, x, y) || twice_given(h, a, c)
}

/// The client moved from the one address to the other, or back, under one ID of ours at each step: a server that kept its ID at the first step
/// uses it at the second too, for that is the current one then.
pub open spec fn same_id(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr) -> bool {
    exists|s: Seq<Addr>| #[trigger] id_chain(h, a, s) && s[0] == x && s.last() == y
}

/// Each address of `s` and the next one are `one_id`.
pub open spec fn id_chain(h: Seq<Ev>, a: Seq<Act>, s: Seq<Addr>) -> bool {
    &&& s.len() > 0
    &&& forall|i: int, j: int| 0 <= i && j == i + 1 && j < s.len() ==> one_id(h, a, #[trigger] s[i], #[trigger] s[j])
}

/// Packets came from `x` and from `y` with the same Destination Connection ID.
pub open spec fn one_id(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr) -> bool {
    exists|i: int, j: int| #![trigger a[i]->Opened_p, a[j]->Opened_p]
        0 <= i < a.len() && 0 <= j < a.len() && a[i] is Opened && a[j] is Opened && ev_peer(h[a[i]->Opened_at]) == x && ev_peer(
            h[a[j]->Opened_at],
        ) == y && a[i]->Opened_p.dcid == a[j]->Opened_p.dcid
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10
//# An endpoint MAY discard connection state if it does not have a
//# validated path on which it can send packets; see Section 8.2.
/// Every validated address was given up, or the client left us no connection ID to send to it with.
pub open spec fn no_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    hs_complete(h, cfg, l, a) && forall|x: Addr| #[trigger] validated(h, a, x) ==> given_up(h, cfg, l, a, x) || forall|c: Seq<u8>|
        !#[trigger] cid_for(h, a, c, x)
}

/// The state is dropped only once the connection's end is over, it has been idle too long, or it can send nothing.
pub open spec fn gone_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)
    ||| idle_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)
    ||| spent(h, cfg, l, a) || no_path(h, cfg, l, a)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-21.6
    //# imposing restrictions on the minimum
    //# transfer speed a connection is allowed to have, and restricting the
    //# length of time an endpoint is allowed to stay connected.
    // a handshake not complete in `hs_timeout_us()`
    ||| !hs_complete(h, cfg, l, a) && hs_deadline(time_of(h, a.take(1))) <= time_of(h, a)
}

/// `x` was known when the turn that drew the pool `h[at]` began: drawn as an ID in an earlier turn, or a client's first choice,
/// the one the turn's datagram brings included. What the server does later has no say.
pub open spec fn id_known(h: Seq<Ev>, ls: Seq<Life>, at: int, x: Seq<u8>) -> bool {
    ||| was_drawn(h, tick_of(h, at), Use::Id, x)
    ||| exists|j: int| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], tick_of(h, at)) is Some && ls[j].odcid == x
    ||| exists|q: int| #[trigger] brings(h, q, x) && tick_of(h, q) == tick_of(h, at)
}

/// The datagram `h[q]` is a client's first, to the connection ID `x`.
pub open spec fn brings(h: Seq<Ev>, q: int, x: Seq<u8>) -> bool {
    0 <= q < h.len() && h[q] is Recv && (initial_of(ev_data(h[q])) matches Some((dcid, _, _)) && dcid == x)
}

/// Pool `p` of the draw `h[at]` held too few fresh connection IDs (`starved`): more than `DRAW_K` of its 8-byte draws were known
/// already or equal one another.
#[verifier::opaque]
pub open spec fn few_fresh(h: Seq<Ev>, ls: Seq<Life>, at: int, p: Seq<u8>) -> bool {
    vstd::set_lib::set_int_range(0, n_cands()).filter(
        |c: int| id_known(h, ls, at, cand(p, c)) || exists|c2: int|
            0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c),
    ).len() > DRAW_K
}

/// The turn's draw `h[at]` left its timer or its work without connection IDs: one of the two pools held too few fresh ones, or
/// both held the same.
pub open spec fn unlucky(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    h[at] matches Ev::Rand { bytes } && {
        let (p, q) = (crate::io::first_of(bytes), crate::io::second_of(bytes));
        few_fresh(h, ls, at, p) || few_fresh(h, ls, at, q) || pools_clash(p, q)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// The keys a server must try on the 1-RTT packet `pn`: the newest generation; the next, if the client may have begun it with that packet
/// (`may_update`); and the one before, until a packet under the newest was opened and three PTOs
/// went by after the first packet of the newest, received or sent: "no more than" lets it count from its own update.
pub open spec fn tries_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, g: nat, pn: u64) -> bool {
    let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
    ||| !(k is OneRtt) || g == n || g == n + 1 && may_update(a, n, pn)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
    //# An endpoint MUST retain old keys until it has successfully
    //# unprotected a packet sent using the new keys.
    ||| g + 1 == n && gen_got(a) < n
    ||| g + 1 == n && forall|i: int| 0 <= i < a.len() && has_gen(#[trigger] a[i], n) ==> time_of(h, a) < time_of(h, a.take(i + 1))
        + three_ptos(h, cfg, l, a.take(i + 1))
}

/// A client that keeps to RFC 9001 §6.1 may have sent the packet `pn` under the generation after `n`: `n` is the first; or a packet of `n` with a lower
/// number was opened, for it had one of those acknowledged before it updated its keys again.
pub open spec fn may_update(a: Seq<Act>, n: nat, pn: u64) -> bool {
    n == 0 || exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } && p.kind is OneRtt && gen == n && p.pn <= pn)
}

/// Act `x` received or sent a 1-RTT packet of key generation `g`.
pub open spec fn has_gen(x: Act, g: nat) -> bool {
    match x {
        Act::Opened { gen, p, .. } => p.kind is OneRtt && gen == g,
        Act::Sent { ps, gens, .. } => exists|j: int| 0 <= j < ps.len() && j < gens.len() && (#[trigger] ps[j]).kind is OneRtt && gens[j] == g,
        _ => false,
    }
}

/// What a server may pass over like a packet lost on the way, with no acknowledgement: a packet with more PATH_CHALLENGEs than
/// `MAX_RESPONSES` with those its address waits to have answered already; one of the handshake from elsewhere than its path; one that is
/// not sent as a client sends (`misplaced`), after the packets before it; and one
/// whose number the record of its space, full as the packets before it left it, cannot take (`full_record`).
pub open spec fn passed_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain) -> bool {
    let x = ev_peer(h[at]);
    ||| exists|n: int| a.len() <= n <= b.len() && #[trigger] echoes_due(h, b.take(n), x) + p.frames.filter(|f: SpecFrame| f is PathChallenge).len()
        > quic::path::MAX_RESPONSES
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //# The design of QUIC relies on endpoints retaining a stable address for
    //# the duration of the handshake.
    ||| !(p.kind is OneRtt) && x != current_path(h, cfg, l, a)
    ||| exists|n: int| a.len() <= n <= b.len() && #[trigger] misplaced(h, cfg, l, b.take(n), at, p) && opened_before(b.take(n), at, off)
    ||| exists|n: int| a.len() <= n <= b.len() && #[trigger] full_record(h, b.take(n), p.kind, p.pn) && in_order_at(b, n, at, off)
}

/// `a` has opened no packet that came behind the one at offset `off` of the datagram `h[at]`, there or in a later datagram.
pub open spec fn opened_before(a: Seq<Act>, at: int, off: nat) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: m, off: o, .. } ==> m < at || m == at && o < off)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers
//# SHOULD ignore any subsequent packets with a different Destination
//# Connection ID than the first packet in the datagram.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# Sending a
//# RETIRE_CONNECTION_ID frame indicates that the connection ID will not
//# be used again and requests that the peer replace it with a new
//# connection ID using a NEW_CONNECTION_ID frame.
/// A packet `p` of the datagram `h[at]` that no client which keeps to RFC 9000 sends after `a`: to another connection ID than the first
/// packet of its datagram (§12.2); to one that is not in use, retired say (§5.1.2, §19.16), or, past the Initial packets, to the one the
/// client chose itself (§7.2); or with keys that went as the client's next were used (RFC 9001 §4.9).
pub open spec fn misplaced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain) -> bool {
    ||| dcid_of(ev_data(h[at])) != Some(p.dcid)
    ||| !(if p.kind is Initial { in_use(h, cfg, l, a, p.dcid) } else { given_in_use(h, a, p.dcid) })
    ||| discarded(h, cfg, l, a, p.kind)
}

/// The packet at offset `off` of the datagram `h[at]` had its turn after the first `n` acts of `b`: they opened what came before it, no
/// packet behind it, and the acts after them none in front of it.
pub open spec fn in_order_at(b: Seq<Act>, n: int, at: int, off: nat) -> bool {
    &&& forall|i: int| 0 <= i < n ==> ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m < at || m == at && o < off)
    &&& forall|i: int| n <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m > at || m == at && o >= off)
}

/// After `a`, the record of the packets opened of `k` is full, and either `pn` lies below what it keeps, or its lowest run waits for an ACK
/// and `pn` would begin one run more. One that lengthens a run or joins two needs no room: it is owed (§13.2.1).
pub open spec fn full_record(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    ||| forgotten(a, k, pn)
    ||| begins_run(a, k, pn) && exists|s: Seq<u64>, i: int| #[trigger] ack_awaited(h, a, k, s, i)
}

/// No packet of `k` was opened whose number is next to `pn`.
pub open spec fn begins_run(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    (pn == 0 || !was_opened(a, k, (pn - 1) as u64)) && (pn == u64::MAX || !was_opened(a, k, (pn + 1) as u64))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Every packet SHOULD be acknowledged at least once, and ack-eliciting
//# packets MUST be acknowledged at least once within the maximum delay
//# an endpoint communicated using the max_ack_delay transport parameter;
//# see Section 18.2.
/// `s` begins `MAX_ACK_RANGES` separate runs of opened packets of `k`, and the lowest holds the ack-eliciting packet of act `i`, which
/// no ACK frame sent acknowledges. No more runs lie above that packet: the server did not `let_go` of it, its ACK is still owed (`unacked`), and
/// one that did has no excuse here. A record of `MAX_ACK_RANGES` runs has no room for one more without forgetting that
/// packet before its one acknowledgement; so a number that begins one, until the ACK leaves, which is due (`due_at`), may be dropped.
pub open spec fn ack_awaited(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, s: Seq<u64>, i: int) -> bool {
    &&& s.len() == quic::ack_track::MAX_ACK_RANGES
    &&& forall|x: int, y: int| 0 <= x < y < s.len() ==> #[trigger] s[x] < #[trigger] s[y]
    &&& forall|x: int| 0 <= x < s.len() ==> was_opened(a, k, #[trigger] s[x]) && (s[x] == 0 || !was_opened(a, k, (s[x] - 1) as u64))
    &&& 0 <= i < a.len()
    &&& a[i] matches Act::Opened { p, .. } && p.kind == k && eliciting(p.frames) && s[0] <= p.pn && !let_go(a, k, p.pn) && !acked_out(h, a, k, p.pn) && forall|q: u64|
        s[0] <= q <= p.pn ==> #[trigger] was_opened(a, k, q)
}

/// An ACK frame sent acknowledges packet `pn` of `k`.
pub open spec fn acked_out(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|j: int| 0 <= j < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[j]).k == k && (frames_out(h, a)[j].f matches SpecFrame::Ack(x)
        && ack_contains(x, pn))
}

/// The PATH_CHALLENGE frames that came from `x` and have no answer yet.
pub open spec fn echoes_due(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> int {
    frames_in(h, a).filter(|y: Fr| y.peer == x && y.f is PathChallenge).len() - frames_out(h, a).filter(
        |y: Fr| y.peer == x && y.f is PathResponse,
    ).len()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers
//# SHOULD ignore any subsequent packets with a different Destination
//# Connection ID than the first packet in the datagram.
/// The packet `p` of the datagram `h[at]` is one the connection has to look at: it has the connection ID the datagram begins with, and
/// that one names the connection when the datagram comes (`names`): an ID the client retired, or its own first choice once the
/// Initial keys are gone, may have been forgotten. The datagram a connection begins with has no name to go by yet.
pub open spec fn addressed(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecPlain) -> bool {
    dcid_of(ev_data(h[at])) == Some(p.dcid) && (at == born(l) || names(h, cfg, l, at, p.dcid))
}

/// The packets of the datagram `h[at]` that open were opened. The acts done before it was taken up are `a`, those by the end
/// of its turn `b`.
pub open spec fn all_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, k: PacketKind, g: nat, p: SpecPlain|
        #![trigger unprotected(h, cfg, l, a, ev_data(h[at]), off, k, g, largest_opened(a, k)), taken_ok(h, cfg, l, a, at, off, g, a.len(), p)]
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p) && p.kind == k && tries_gen(h, cfg, l, a, k, g, p.pn) && (unprotected(
            h,
            cfg,
            l,
            a,
            ev_data(h[at]),
            off,
            k,
            g,
            largest_opened(a, k),
        ) matches Ok((Some(q), _)) && q == p) ==> was_opened(b, k, p.pn) || forgotten(a, k, p.pn) || ending(h, cfg, l, b) || passed_over(
            h,
            cfg,
            l,
            a,
            b,
            at,
            off,
            p,
        )
}

/// A packet of the datagram `h[at]` that opens to a connection error ends the connection.
pub open spec fn errors_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, g: nat, p: SpecPlain, c: u64| #[trigger] refused_ok(h, cfg, l, a, at, off, g, a.len(), p, c) && addressed(h, cfg, l, at, p) && tries_gen(
        h,
        cfg,
        l,
        a,
        p.kind,
        g,
        p.pn,
    ) ==> forgotten(a, p.kind, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// A stateless reset ends the connection, unless a packet of its datagram opened.
pub open spec fn reset_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    is_reset_to(h, a, ev_data(h[at]), ev_peer(h[at])) ==> ending(h, cfg, l, b) || exists|i: int|
        0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: n, .. } && n == at)
}

/// The amplification limit lets a datagram go to the client, and there is a connection ID to send it with.
pub open spec fn may_answer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    roomy(h, cfg, l, a, h.len(), current_path(h, cfg, l, a)) && !mute(h, cfg, l, a)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// The probe timeout of `k` expired and no ack-eliciting packet of `k` went out since.
pub open spec fn owes_probe(a: Seq<Act>, k: PacketKind) -> bool
    decreases a.len(),
{
    a.len() > 0 && match a.last() {
        Act::Pto { k: j } if j == k => true,
        Act::Sent { ps, .. } => owes_probe(a.drop_last(), k) && !(exists|i: int|
            0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames)),
        _ => owes_probe(a.drop_last(), k),
    }
}

/// The probe timeouts of `k` that expired.
pub open spec fn ptos(a: Seq<Act>, k: PacketKind) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        ptos(a.drop_last(), k) + if a.last() == (Act::Pto { k }) { 1nat } else { 0 }
    }
}

/// The addresses the connection opened packets from, but for those it forgot since (`Act::Dropped`).
pub open spec fn addrs(h: Seq<Ev>, a: Seq<Act>) -> Set<Addr>
    decreases a.len(),
{
    if a.len() == 0 {
        Set::empty()
    } else {
        match a.last() {
            Act::Opened { at, .. } => addrs(h, a.drop_last()).insert(ev_peer(h[at])),
            Act::Dropped { to } => addrs(h, a.drop_last()).remove(to),
            _ => addrs(h, a.drop_last()),
        }
    }
}

/// The connection takes datagrams from `x`: they come to the server's address that it began at, and it knows the client's, or knows
/// fewer than it keeps, `MAX_PATHS`.
pub open spec fn takes_from(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    at_home(h, a, x) && (addrs(h, a).contains(x) || addrs(h, a).len() < quic::path::MAX_PATHS)
}

/// Bytes of request stream `id` were sent and are not acknowledged, so that the server holds them still.
pub open spec fn bytes_kept(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && !stream_stopped(h, a, id) && exists|o: nat| o < high(frames_out(h, a), id) && !#[trigger] byte_reached(h, a, id, o)
}

/// A GOAWAY we wrote is not sent, and the memory for what we send is all taken: by as many responses not acknowledged as there is room for. (It
/// needs a buffer of its own; an acknowledgement of one of them gives it that.)
#[verifier::opaque]
pub open spec fn goaway_held(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    &&& last_tick(a) matches Some(t) && stopped(h, t)
    &&& l.out.contains_key(3) && high(frames_out(h, a), 3) < l.out[3].len()
    &&& exists|ids: Seq<u64>| #[trigger] ids.no_duplicates() && ids.len() >= send_buffers() && forall|i: int| 0 <= i < ids.len() ==> bytes_kept(h, a, #[trigger] ids[i])
}

/// How many streams may hold bytes to send at once.
pub open spec fn send_buffers() -> nat {
    quic::streams::MAX_SEND_BUFFER as nat / quic::send_stream::res_of(quic::send_stream::STREAM_SEND_CAP as nat)
}

/// Bytes of a response written wait to be sent for the first time, for the client's credit or a window's; or a GOAWAY does, for memory.
pub open spec fn clogged(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    goaway_held(h, l, a) || exists|id: u64| #[trigger] was_replied(a, id) && !stream_stopped(h, a, id) && high(frames_out(h, a), id) < l.out[id].len()
}

/// Something a connection may owe: one thing to do. What comes back (a probe, credit, an answer to a challenge) is a new duty each
/// time, so that a server which did it is not held to what it did.
pub enum Duty {
    /// To act by time `t` (`due_at`).
    Wake(int),
    /// A CONNECTION_CLOSE in a packet of this kind.
    Close(PacketKind),
    /// To hand TLS byte `n` of a level's CRYPTO stream.
    Tls(Level, nat),
    /// To read byte `n` of a stream; to read its end.
    Read(u64, nat),
    Fin(u64),
    /// To count the packet `pkts(..)[i]`, acknowledged or lost, as no longer in flight.
    Settle(int),
    /// To act on persistent congestion, shown by two packets lost.
    Persist(Addr, int, int),
    /// The response to a request.
    Reply(u64),
    /// Our control stream.
    Control,
    /// To send: the `n`-th probe of a kind, byte `o` of a stream (or its end), byte `o` of a CRYPTO stream, HANDSHAKE_DONE, a
    /// PATH_CHALLENGE to an address, a RESET_STREAM, a STOP_SENDING, a RETIRE_CONNECTION_ID, a connection ID (one more than the `n`
    /// issued in packets not lost: the same one again is no progress), the answer to the challenge `x` that act `n` opened.
    Probe(PacketKind, nat),
    Stream(u64, nat),
    Crypto(PacketKind, nat),
    Done,
    Challenge(Addr),
    Reset(u64),
    Stop(u64),
    Retire(u64),
    NewId(nat),
    Echo(int, Seq<u8>),
    /// To send credit past what the client has: for the connection, a stream, new streams.
    Data(u64),
    StreamData(u64, u64),
    Streams(u64),
}

/// The client reset stream `id`, and its bytes may go unread (RFC 9000 §3.2).
pub open spec fn dropped(g: Seq<Fr>, id: u64) -> bool {
    reset_by(g, id) && (id % 4 == 2 && critical(kind_of_bytes(bytes_in(g, id))) ==> reset_early(g, id))
}

/// `d` is still to be done after `a`, if the connection does nothing more until time `until` (`None`: with no limit). `h` is the
/// history so far.
pub open spec fn debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    let g = frames_in(h, a);
    let ev = tls(h, cfg, l, a).1;
    let live = !ending(h, cfg, l, a) && !no_path(h, cfg, l, a);
    let up = live && hs_complete(h, cfg, l, a);
    match d {
        // it wakes in time
        Duty::Wake(t) => due_at(h, cfg, l, a, t) && !(until matches Some(u) && u <= t),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
        //# Errors that result in the connection being unusable, such as an
        //# obvious violation of protocol semantics or corruption of state that
        //# affects an entire connection, MUST be signaled using a
        //# CONNECTION_CLOSE frame (Section 19.19).
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
        //# A
        //# server SHOULD also send a CONNECTION_CLOSE frame in an Initial
        //# packet.
        // in every space whose keys there are
        Duty::Close(k) => must_close(h, cfg, l, a) && !closed_by_them(h, a) && !spent(h, cfg, l, a) && !close_in(a, k) && keys_of(
            h,
            cfg,
            l,
            a,
            k,
            0,
        ) is Some && !discarded(h, cfg, l, a, k) && (k is OneRtt ==> hs_complete(h, cfg, l, a)),
        // everything received is used: by TLS, by HTTP/3, by loss detection
        Duty::Tls(lv, n) => live && tls_fed(a, lv) <= n < in_order_of(crypto_chunks(g, kind_at(lv))).len() && tls(h, cfg, l, a).2 is None,
        // (what the client reset, or we asked it to stop, may be dropped: RFC 9000 §3.2, §3.5; not so a critical stream that was whole when
        // the reset came, whose end HTTP/3 must hear of; and once the end was read, what comes past it: §4.5 leaves it to the server to
        // close for that)
        Duty::Read(id, n) => live && id % 2 == 0 && !dropped(g, id) && !stopped_by(frames_out(h, a), id) && !h3_read(a, id).1 && h3_read(a, id).0 <= n
            < bytes_in(g, id).len(),
        Duty::Fin(id) => live && id % 2 == 0 && !dropped(g, id) && !stopped_by(frames_out(h, a), id) && ended_at(g, id, h3_read(a, id).0)
            && !h3_read(a, id).1,
        Duty::Settle(i) => live && 0 <= i < pkts(h, a).len() && uncounted(h, cfg, l, a, pkts(h, a)[i]),
        Duty::Persist(to, i, j) => live && persistent_seen(h, cfg, l, a, to, i, j) && !persisted(h, a, to, i, j),
        // every request that is here has its response, unless RFC 9114 has the stream aborted (`Duty::Reset`)
        Duty::Reply(id) => live && owed_reply(h, cfg, a, id) is Some && !stream_stopped(h, a, id) && !reset_by(g, id) && !answered(h, cfg, l, a, id)
            && !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id),
        //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
        //# Each side MUST initiate a single control stream at the beginning of
        //# the connection and send its SETTINGS frame as the first frame on this
        //# stream.
        Duty::Control => up && !answered(h, cfg, l, a, 3),
        Duty::Probe(k, n) => live && !discarded(h, cfg, l, a, k) && owes_probe(a, k) && n == ptos(a, k),
        Duty::Stream(id, o) => up && owes_stream(h, cfg, a, l, id, o),
        Duty::Crypto(k, o) => live && owes_crypto(h, cfg, l, a, k, o),
        Duty::Done => up && owes_done(h, cfg, l, a),
        Duty::Challenge(x) => up && (x == current_path(h, cfg, l, a) && (owes_challenge(h, cfg, l, a) || owes_wide(h, cfg, l, a, x)) || owes_left(h, cfg, l, a, x)),
        Duty::Reset(id) => up && owes_reset(h, cfg, l, a, id),
        Duty::Stop(id) => up && owes_stop(h, a, id),
        Duty::Retire(seq) => up && owes_retire(h, cfg, a, seq),
        Duty::NewId(n) => up && owes_id(h, cfg, l, a) && n == seqs_issued(kept_out(h, a)).len(),
        Duty::Echo(n, x) => up && owes_echo(h, a, n, x),
        Duty::Data(n) => up && owes_data(h, cfg, a, n),
        Duty::StreamData(id, n) => up && owes_stream_data(h, cfg, a, id, n),
        Duty::Streams(n) => up && owes_streams(h, cfg, l, a, n),
    }
}

/// Doing `d` sends a packet, other than one that closes (`debt` of `Duty::Close` says when that may go).
pub open spec fn puts_out(d: Duty) -> bool {
    !(d is Wake || d is Tls || d is Read || d is Fin || d is Settle || d is Persist || d is Control || d is Reply || d is Close)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// Nothing but the server itself keeps it from doing `d`: the client's credit and the limits on sending leave room, and what sends a packet has
/// a key and a number for it.
pub open spec fn able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    (puts_out(d) ==> !spent(h, cfg, l, a)) && match d {
        Duty::Wake(_) | Duty::Tls(..) | Duty::Read(..) | Duty::Fin(_) | Duty::Settle(_) | Duty::Persist(..) | Duty::Control => true,
        // a response may wait while bytes of another wait to be sent: a client that takes no response in could else have us
        // hold any number of them
        Duty::Reply(_) => !clogged(h, l, a),
        // the window does not hold these back, nor a path too small a close (RFC 9000 §14.2)
        Duty::Close(_) => may_answer(h, cfg, l, a),
        Duty::Probe(..) => may_answer(h, cfg, l, a) && !too_small(h, a, current_path(h, cfg, l, a)),
        Duty::Stream(id, o) => may_go(h, cfg, l, a) && has_credit(h, cfg, l, a, id, o) && !(is_new(h, l, a, id, o) && kept_back(h, cfg, l, a, id)),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# An endpoint MUST NOT delay transmission of a
        //# packet containing a PATH_RESPONSE frame unless constrained by
        //# congestion control.
        // so a full table of packets sent is no excuse; it goes where the challenge came from
        Duty::Echo(n, _) => may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
        // to the path the client is on, or the one it left
        Duty::Challenge(x) => may_reach(h, cfg, l, a, x) && tracked(h, cfg, l, a) < N_DATA,
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
        //# The server MUST send a
        //# HANDSHAKE_DONE frame as soon as the handshake is complete.
        Duty::Done => may_fly(h, cfg, l, a),
        _ => may_go(h, cfg, l, a),
    }
}

/// A full datagram may go to `y`, whatever holds back the path the connection is on, under an ID that may be used there (RFC 9000 §9.5). One
/// of 1200 bytes with nothing but what validates a path may go to one too small, too (§14.2).
pub open spec fn may_reach(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr) -> bool {
    room_on(h, cfg, l, a, y) && exists|c: Seq<u8>| #[trigger] cid_for(h, a, c, y)
}

/// E: the connection has something to do now, `d`, and can do it.
pub open spec fn owes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    debt(h, cfg, l, a, until, d) && able(h, cfg, l, a, d)
}

/// E: a server that, having done `a` for this connection, waits for a datagram until `until` owes nothing.
pub open spec fn asleep_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    forall|d: Duty| !#[trigger] owes(h, cfg, l, a, until, d)
}

} // verus!
