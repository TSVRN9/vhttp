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
use quic::api::recovery::{loss_delay_spec, rtt_base, rtt_init};
#[allow(unused_imports)]
use quic::api::recovery::{BURST, N_DATA};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::conn::CLOSE_DATAGRAM_MAX;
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// The path the connection is on: the address the newest 1-RTT packet came from (RFC 9000 §9.3), else the first's; and
/// once validating that one failed, the last validated. An address that was validated is no new one: that a challenge there has no answer (the client
/// had left when it went out, §9.3.3, and came back) takes the connection away only if it was the check that the path carries 1200 bytes
/// (`path_failed`). Where it cannot go there, `Act::Path` says where it is.
pub open spec fn current_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> Addr
    decreases a.len(), 1nat, 0nat, 0nat,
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
            _ => {
                let x = current_path(h, cfg, l, a.drop_last());
                if path_failed(h, cfg, l, a, x) {
                    match last_valid(h, cfg, l, a, a.len()) {
                        Some(y) => y,
                        None => x,
                    }
                } else {
                    x
                }
            },
        }
    }
}

/// The packet just opened would have the connection on a path that it cannot use: it stays where it was; or, if it cannot use that one
/// either (the packet retired the ID it had there, say), it goes on at an address that was validated and that it can use. Or the path
/// failed and the last validated one has no ID (`reverts_past`).
#[verifier::opaque]
pub open spec fn path_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    let x = current_path(h, cfg, l, a);
    let was = current_path(h, cfg, l, a.drop_last());
    &&& a.len() > 1 && to != x
    &&& {
        ||| a.last() is Opened && unusable(h, cfg, l, a, x) && (to == was || validated(h, a, to) && !unusable(h, cfg, l, a, to)
            && unusable(h, cfg, l, a, was))
        ||| reverts_past(h, cfg, l, a, to)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// Validating the connection's path failed, and no ID is left to send to the last validated address with, so it cannot revert there: it goes
/// to the newest validated address that it has an ID for (`last_homed`), and to no other.
pub open spec fn reverts_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    let x = current_path(h, cfg, l, a);
    &&& a.len() > 0 && !(a.last() is Opened) && !(a.last() is Gone)
    &&& reverted_to(h, cfg, l, a, x)
    &&& last_valid(h, cfg, l, a, a.len()) == Some(x)
    &&& no_id_for(h, a, x)
    &&& validated(h, a, to)
    &&& last_homed(h, cfg, l, a, a.len()) == Some(to)
}

/// The connection is at `x` since a path it was on failed.
pub open spec fn reverted_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| 1 < n <= a.len() && path_failed(h, cfg, l, #[trigger] a.take(n), current_path(h, cfg, l, a.take(n - 1)))
        && forall|m: int| n <= m <= a.len() ==> current_path(h, cfg, l, #[trigger] a.take(m)) == x
}

/// The address `x` has not failed, and there is an ID to send to it with.
pub open spec fn revertible(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    !path_failed(h, cfg, l, a, x) && !no_id_for(h, a, x)
}

/// `last_valid` among the addresses that there is an ID for.
pub open spec fn last_homed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat) -> Option<Addr>
    decreases n,
{
    if n == 0 || n > a.len() {
        None
    } else if exists|x: Addr| #[trigger] heard_at(h, a, n, x) && revertible(h, cfg, l, a, x) {
        Some(choose|x: Addr| #[trigger] heard_at(h, a, n, x) && revertible(h, cfg, l, a, x))
    } else if exists|x: Addr| #[trigger] validated_by(h, a, n, x) && revertible(h, cfg, l, a, x) {
        Some(choose|x: Addr| #[trigger] validated_by(h, a, n, x) && revertible(h, cfg, l, a, x))
    } else {
        last_homed(h, cfg, l, a, (n - 1) as nat)
    }
}

/// The connection can send nothing of use to `x`.
pub open spec fn unusable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    no_id_for(h, a, x) || too_small(h, cfg, l, a, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// No connection ID of the client's is left to send to `x` with: those that could still go there are set aside for other addresses.
pub open spec fn no_id_for(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|m: Map<Seq<u8>, Addr>| #[trigger] set_aside(h, a, x, m)
}

/// Each ID that may be used to send to `x`, and that counts against `x` (`counts_for`), is kept by `m` for another address the client
/// came from, that has none: no two for one address.
pub open spec fn set_aside(h: Seq<Ev>, a: Seq<Act>, x: Addr, m: Map<Seq<u8>, Addr>) -> bool {
    &&& m.is_injective()
    &&& forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) && counts_for(h, a, c, x) ==> c.len() > 0 && m.contains_key(c) && m[c] != x
        && addrs(h, a).contains(m[c]) && without_id(h, a, m[c])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.  Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value,
//# in which case it MAY continue to use the current connection ID with
//# the new remote address while still sending from the same local
//# address.
/// An ID that may go to `x` leaves `x` with none unless it went nowhere yet, is empty or was given twice, or the address it went to
/// last is `x`, or one from which packets came with the same Destination Connection ID as from `x`. One that went on from there, or
/// only further along a chain of such addresses (`same_id`), may still be sent to `x`, but need not be.
pub open spec fn counts_for(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    ||| c.len() == 0
    ||| twice_given(h, a, c)
    ||| forall|n: int, y: Addr| 0 <= n < a.len() ==> !#[trigger] sent_with(h, a[n], c, y)
    ||| exists|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) && (y == x || one_id(h, a, x, y))
}

/// No datagram after that of act `n` went under `c`.
pub open spec fn last_with(h: Seq<Ev>, a: Seq<Act>, n: int, c: Seq<u8>) -> bool {
    forall|m: int, z: Addr| n < m < a.len() ==> !#[trigger] sent_with(h, a[m], c, z)
}

/// No ID that was used to send to `y` may be used there any more.
pub open spec fn without_id(h: Seq<Ev>, a: Seq<Act>, y: Addr) -> bool {
    forall|n: int, d: Seq<u8>| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], d, y) ==> !cid_for(h, a, d, y)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// The path to `x` was found to carry no 1200 bytes: the client answered a challenge there, and one in a datagram of that size timed out.
/// Not one that carried as much before: a challenge to the path a client left has no answer either (§9.3.3), and says nothing of its size.
pub open spec fn too_small(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    validated(h, a, x) && !carried_full(h, a, x) && exists|n: int| #[trigger] small_at(h, cfg, l, a, n, x)
}

/// Datagrams of 1200 bytes went to `x`: the handshake was there (RFC 9000 §14.1), or a challenge in one was answered, and the path was not
/// forgotten since (`answered_in`: the answer counted when it came).
pub open spec fn carried_full(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x)
    ||| answered_in(h, since_drop(h, a, x), x, true)
}

pub open spec fn small_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && ask_met(h, a, n, x, false) && ev_data(h[a[n]->Sent_at]).len() >= 1200
    &&& waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a)
}

/// The address validated last by the first `n` acts, given up since or not: a client that is gone answers no challenge, neither where it went nor
/// where it was (§9.3.3), and the server reverts all the same. Not one that is `path_failed`: it carries no 1200 bytes, or was forgotten.
/// A client that comes back to an address validated before has that one be the last (`heard_at`), not one validated since, which it has left.
pub open spec fn last_valid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat) -> Option<Addr>
    decreases a.len(), 0nat, n, 1nat,
{
    if n == 0 || n > a.len() {
        None
    } else if exists|x: Addr| #[trigger] heard_at(h, a, n, x) && !path_failed(h, cfg, l, a, x) {
        Some(choose|x: Addr| #[trigger] heard_at(h, a, n, x) && !path_failed(h, cfg, l, a, x))
    } else if exists|x: Addr| #[trigger] validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x) {
        Some(last_answered(h, cfg, l, a, n))
    } else {
        last_valid(h, cfg, l, a, (n - 1) as nat)
    }
}

/// Of the addresses that act `n - 1` validated and that have not failed: where one packet validated several, the one of the last
/// PATH_RESPONSE frame in it.
#[verifier::opaque]
pub open spec fn last_answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat) -> Addr
    decreases a.len(), 0nat, 0nat, 1nat,
{
    // Where one packet validated several addresses, the one of the last PATH_RESPONSE frame in it.
    let last = |x: Addr|
        forall|y: Addr, j: int| #[trigger] answer_frame(h, a, n, y, j) && validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y)
            ==> exists|k: int| j <= k && #[trigger] answer_frame(h, a, n, x, k);
    choose|x: Addr| #[trigger] validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x) && ((exists|z: Addr|
        #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z)) ==> last(x))
}

/// Frame `j` of the packet that act `n - 1` opened is a PATH_RESPONSE that answers a challenge to `x`.
pub open spec fn answer_frame(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr, j: int) -> bool {
    0 < n <= a.len() && (a[n - 1] matches Act::Opened { p, .. } && 0 <= j < p.frames.len() && (p.frames[j] matches SpecFrame::PathResponse(d)
        && answer_counts(h, a.take(n - 1), x, d, false)))
}

/// Act `n - 1` opened the client's newest 1-RTT packet, no probe, which came from `x`, an address validated by then; and the connection went on there
/// (no `Act::Path` says that it could not).
#[verifier::opaque]
pub open spec fn heard_at(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr) -> bool {
    &&& 0 < n <= a.len() && !(n < a.len() && a[n as int] is Path)
    &&& a[n - 1] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames) && largest_opened(
        a.take(n as int),
        p.kind,
    ) == Some(p.pn)
    &&& validated(h, a.take(n as int), x)
}

/// Act `m` brought an answer with the data `d` that counted for `x` then.
pub open spec fn counted_here(h: Seq<Ev>, a: Seq<Act>, m: int, x: Addr, d: Seq<u8>) -> bool {
    0 <= m < a.len() && answered_by(a[m], d) && answer_counts(h, since_drop(h, a.take(m), x), x, d, false)
}

/// Act `i` sent `x` a PATH_CHALLENGE with the data `d`.
pub open spec fn sends_ask(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr, d: Seq<u8>) -> bool {
    a[i] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && exists|k: int| 0 <= k < frames_of(0, x, ps).len() && (#[trigger] frames_of(
        0,
        x,
        ps,
    )[k]).f == SpecFrame::PathChallenge(d)
}

/// Act `n - 1` answered the challenge that act `i` sent `x`, for the first time since. An answer whose data another address was
/// sent too answers no challenge (RFC 9000 §8.2.1, `answer_counts`).
pub open spec fn answered_at(h: Seq<Ev>, a: Seq<Act>, n: nat, i: int, x: Addr, d: Seq<u8>) -> bool {
    &&& 0 <= i < n - 1 && sends_ask(h, a, i, x, d)
    &&& counted_here(h, a, n - 1, x, d)
    &&& forall|m: int| i < m < n - 1 ==> !#[trigger] counted_here(h, a, m, x, d)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// Act `n - 1` validated `x`, for the first time or once more: it brought the answer to a challenge there (§9.3.3 has a path that was left challenged).
#[verifier::opaque]
pub open spec fn validated_by(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr) -> bool {
    ||| newly_valid(h, a, n, x)
    ||| 0 < n <= a.len() && validated(h, a.take(n as int), x) && exists|i: int, d: Seq<u8>| #[trigger] answered_at(h, a, n, i, x, d)
}

/// Act `n - 1` validated `x`, which was not.
pub open spec fn newly_valid(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr) -> bool {
    validated(h, a.take(n as int), x) && !validated(h, a.take(n - 1), x)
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
    room_on(h, cfg, l, a, to) && !mute(h, cfg, l, a) && !too_small(h, cfg, l, a, to)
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

/// A packet neither acknowledged nor lost carries what `carries` looks for: it is on its way.
pub open spec fn flies_with(h: Seq<Ev>, a: Seq<Act>, carries: spec_fn(Fr) -> bool) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && carries(#[trigger] frames_out(h, a)[i]) && !is_acked(
        a,
        frames_out(h, a)[i].k,
        frames_out(h, a)[i].pn,
    ) && !is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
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
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server can send a complete
//# response prior to the client sending an entire request if the response
//# does not depend on any portion of the request that has not been sent
//# and received.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# For malformed requests, a server MAY send an HTTP response indicating
//# the error prior to closing or resetting the stream.
/// The response to request `id` was written when it might be (`may_reply`): we may let it finish.
#[verifier::opaque]
pub open spec fn replied_first(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id }) && may_reply(h, a.take(i), id)
}

/// Stream `id` is owed a RESET_STREAM: we reset it, in packets all lost; or it has not sent its end, and the client asked us to
/// stop, its request is one that ends in a stream error, it reset the request and there is no response to it, its SETTINGS
/// allow no response, or the request came after our GOAWAY (which may wait to be sent).
pub open spec fn owes_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    &&& id % 4 == 0 && !all_through(h, a, id)
    &&& reset_by(frames_out(h, a), id) || !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)) && {
        ||| stopped_by(frames_in(h, a), id)
        ||| (rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_))) && !replied_first(h, a, id)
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
/// Of that many IDs a RETIRE_CONNECTION_ID is tracked still, in a packet neither acknowledged nor lost: the next may wait, as we SHOULD
/// limit those not acknowledged (§5.1.2). An ID that an older packet was acknowledged for counts while another is on its way (one retired
/// with its path, sent again when Retire Prior To passed it); one whose every packet was acknowledged or lost does not.
#[verifier::opaque]
pub open spec fn retires_out(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    told_seqs(frames_in(h, a)).filter(
        |q: int| flies_with(h, a, |x: Fr| x.f == SpecFrame::RetireConnectionId(q as u64)),
    ).len() >= 2 * cfg.params@.active_connection_id_limit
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
/// not issued `ISSUE_CAP_LIFETIME`, by all it sent: an ID whose only frame was lost was issued too.
pub open spec fn owes_id(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let n = our_seqs(kept_out(h, a), frames_in(h, a)).len();
    &&& n < their_tp(tls(h, cfg, l, a).1).active_connection_id_limit && n < quic::cid::ISSUE_CAP_ACTIVE
    &&& seqs_issued(frames_out(h, a)).len() < quic::cid::ISSUE_CAP_LIFETIME
}

/// The datagram of the last packet opened, as an index of `h`.
pub open spec fn last_heard(a: Seq<Act>) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match a.last() {
            Act::Opened { at, .. } => Some(at),
            _ => last_heard(a.drop_last()),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The same stateless reset token MUST NOT be used for multiple
//# connection IDs.
/// Since the turn of the last packet opened, a turn's draw held 8 bytes for a connection ID that had been drawn for one before, in an
/// earlier turn or at another place of the same draw, or whose reset token such bytes have: a server may not issue it, and need not draw
/// again before it hears from the client.
#[verifier::opaque]
pub open spec fn id_draw_repeated(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    last_heard(a) matches Some(at) && repeated_since(h, cfg, at)
}

/// A turn's draw since the one of `h[at]` repeated an ID or a token.
pub open spec fn repeated_since(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    exists|q: int, c: int, p: Seq<u8>, y: Seq<u8>|
        tick_of(h, at) <= q < h.len() && h[q] is Rand && (p == crate::io::first_of(h[q]->Rand_bytes) || p == crate::io::second_of(h[q]->Rand_bytes))
            && 0 <= c < n_cands() && (#[trigger] was_drawn(h, tick_of(h, q), Use::Id, y) || exists|c2: int|
            0 <= c2 < n_cands() && c2 != c && y == #[trigger] cand(p, c2)) && rfc_reset_token(cfg.reset_key, y)
            == rfc_reset_token(cfg.reset_key, #[trigger] cand(p, c))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The same stateless reset token MUST NOT be used for multiple
//# connection IDs.
/// Since the turn of the last packet opened, a turn's draw held the connection ID that the client of a connection alive at that draw
/// (`alive`) chose first, this one's included. The server routes by that ID while the connection lasts, so it may not issue it as its own,
/// and need not draw again before it hears from the client.
#[verifier::opaque]
pub open spec fn client_id_drawn(h: Seq<Ev>, ls: Seq<Life>, a: Seq<Act>) -> bool {
    last_heard(a) matches Some(at) && exists|q: int, c: int, p: Seq<u8>, j: int|
        #![trigger alive(h, ls, q).contains(j), cand(p, c)]
        tick_of(h, at) <= q < h.len() && h[q] is Rand && (p == crate::io::first_of(h[q]->Rand_bytes) || p == crate::io::second_of(h[q]->Rand_bytes))
            && 0 <= c < n_cands() && alive(h, ls, q).contains(j) && ls[j].odcid == cand(p, c)
}

/// The one duty that may be left for that: a new connection ID.
pub open spec fn may_leave(h: Seq<Ev>, ls: Seq<Life>, a: Seq<Act>, d: Duty) -> bool {
    d is NewId && client_id_drawn(h, ls, a)
}

/// `asleep_ok` of one connection among all of them, `ls`: all it asks, but for what `may_leave` allows.
pub open spec fn asleep_ok_in(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    forall|d: Duty| #[trigger] owes(h, cfg, l, a, until, d) ==> may_leave(h, ls, a, d)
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

/// A challenge in the datagram act `n` sent to `x` has no answer by `a`, and the packet that holds it is not lost by `all`. (Another
/// packet of the datagram may get through where that one did not.)
pub open spec fn asked_still(h: Seq<Ev>, a: Seq<Act>, all: Seq<Act>, n: int, x: Addr) -> bool {
    a[n] matches Act::Sent { ps, .. } && exists|i: int| 0 <= i < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d)
        && times_in(frames_in(h, a), SpecFrame::PathResponse(d)) == 0 && !missing(h, all, frames_of(0, x, ps)[i].k, frames_of(0, x, ps)[i].pn))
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
    ) && asked_still(h, a, a, n, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Path validation only fails when the endpoint attempting to validate
//# the path abandons its attempt to validate the path.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# A value of three times the larger of the current PTO or the PTO for
//# the new path (using kInitialRtt, as defined in [QUIC-RECOVERY]) is
//# RECOMMENDED.
/// A validation of `x` is underway: a challenge that went there has no answer, and it went less than three PTOs ago, the longest of the
/// paths heard from or that of a new one. `a` is the acts to the leave, `all` those to now. Not one whose packet `all` has lost, before
/// or after the leave: it is owed again (§13.3, §9.3.3); nor one with a
/// later challenge there answered: `x` was validated since, and nothing is out.
pub open spec fn underway(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, all: Seq<Act>, x: Addr) -> bool {
    exists|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && (forall|k: int| n < k < a.len() ==> !#[trigger] challenged(h, a, k, x, true))
        && asked_still(h, a, all, n, x) && {
        let p = 3 * rtt_base(rtt_init(), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt);
        let q = longest_ptos(h, cfg, l, a, a.len());
        time_of(h, a) < ev_now(h[a[n]->Sent_at]) + if p < q { q } else { p as int }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address and MUST initiate path validation
//# (Section 8.2) to verify the peer's ownership of the address if
//# validation is not already underway.
/// The client seems to have left `x`, by act `m`, when no validation of `x` was underway, and `x` was sent no challenge since, nor waits
/// for the answer to an earlier one. (One is asked for, not a second when it is lost or its time ends after the leave: §9.3.3 has the
/// validation time out then.)
pub open spec fn owes_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& x != current_path(h, cfg, l, a) && !challenge_out(h, cfg, l, a, x)
    &&& exists|m: int| #[trigger] left_by(h, cfg, l, a, m, x) && !underway(h, cfg, l, a.take(m + 1), a, x) && forall|n: int, b: bool|
        m < n < a.len() ==> !#[trigger] challenged(h, a, n, x, b)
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
    let c = streams_open(h, cfg, l, a, n);
    &&& n == max_streams(kept_out(h, a), true, cfg.params@.initial_max_streams_bidi) && n < pow2(60)
    &&& n > 0 ==> opened_up_to(frames_in(h, a), (4 * (n - 1)) as u64)
    &&& c == 0 || 2 * c < cfg.params@.initial_max_streams_bidi
}

/// The client opened request stream `id`, by a frame of it or of a later one (RFC 9000 §3.2).
pub open spec fn opened_up_to(g: Seq<Fr>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && (stream_of((#[trigger] g[i]).f) matches Some(x) && x % 4 == 0 && x >= id)
}

/// How many of the first `n` request streams are not over.
pub open spec fn streams_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64) -> nat {
    vstd::set_lib::set_int_range(0, n as int).filter(|k: int| !stream_over(h, cfg, l, a, (4 * k) as u64)).len()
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
/// own response may wait behind them, `clogged`, or behind ten busy streams, `all_busy`.)
pub open spec fn stream_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    let g = frames_in(h, a);
    &&& reset_by(g, id) || exists|n: nat| #[trigger] ended_at(g, id, n) && bytes_in(g, id).len() == n
    &&& all_through(h, a, id)
    &&& reset_by(frames_out(h, a), id) ==> !clogged(h, l, a) && !all_busy(h, cfg, l, a) && reached_them(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. }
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
    &&& !too_small(h, cfg, l, a, to)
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
    }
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
//# When an ack-eliciting packet is transmitted, the sender schedules a
//# timer for the PTO period as follows:
/// How long a connection that ends, or is idle, is kept: at least three times the PTO of its path, and with `long` at most
/// three times the longest of its paths. The PTO is the period by that formula, by the round trip as it is now. The backoff that a
/// probe timer gets when it expires is no part of it: a client that is gone acknowledges no probe, so with the backoff each probe would move
/// the end past the next one, and the state would never go (docs/rca/2026-12-26-idle-timeout-that-never-comes.md).
pub open spec fn kept_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> int {
    if long {
        longest_ptos(h, cfg, l, a, a.len())
    } else {
        three_ptos(h, cfg, l, a)
    }
}

/// Three times the PTO of the path to `x`.
pub open spec fn ptos_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> int {
    3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt)
}

/// `kept_for` of a connection that ended within the packet the last act of `a` opened, once `n` of its frames were taken: they alone gave
/// the round trip a sample. The path is the one before the packet or after it: which it is may not be settled yet.
#[verifier::opaque]
pub open spec fn kept_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, long: bool) -> int {
    let (q, o) = (a.drop_last(), a.last());
    let b = q.push(cut_to(o, n));
    let x = ptos_to(h, cfg, l, b, current_path(h, cfg, l, a));
    let y = if q.len() == 0 { x } else { ptos_to(h, cfg, l, b, current_path(h, cfg, l, q)) };
    if long { longest_ptos(h, cfg, l, b, b.len()) } else if y < x { y } else { x }
}

/// The least of `kept_for` and the first `n + 1` of `kept_cut`; with `long` the most.
pub open spec fn kept_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, long: bool) -> int
    decreases n,
{
    let p = kept_cut(h, cfg, l, a, n as int, long);
    let r = if n == 0 { kept_for(h, cfg, l, a, long) } else { kept_upto(h, cfg, l, a, (n - 1) as nat, long) };
    if long && r < p || !long && p < r { p } else { r }
}

/// Act `s` of `a` opened the last packet of those, and that packet brought the reason of our first CONNECTION_CLOSE, one that the server may
/// close for and need not: a transport error found in what it read (`may_close_read`). The AEAD's limits are none: those close once the packets
/// are through.
#[verifier::opaque]
pub open spec fn brought_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    &&& 0 <= s < a.len() && a[s] is Opened
    &&& forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Opened)
    &&& !must_close(h, cfg, l, a)
    &&& closed_by_us(h, a) matches Some((app, c)) && !app && c != AEAD_LIMIT_REACHED && may_close_read(h, cfg, l, a.take(s + 1), false, c)
        && !may_close_read(h, cfg, l, a.take(s), false, c)
}

/// How long a connection that ended with the last act of `a` is kept. A packet that ends it, or brings the reason it is closed for
/// (`brought_close`), does so at one of its frames, and what a server makes of the frames behind that one, or before it, is its own: the PTO is
/// current as any number of them left it. A server that refuses a frame processes nothing behind it, so an ACK frame there gives its round trip
/// no sample (`critic::ended`).
pub open spec fn ended_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> int {
    match a.last() {
        Act::Opened { p, .. } => kept_upto(h, cfg, l, a, p.frames.len(), long),
        _ => ended_closed(h, cfg, l, a, long),
    }
}

/// `ended_for` where the last act of `a` opened no packet: `kept_for`; but where a packet brought the reason of our close (`brought_close`), the
/// least time (without `long`) is the least over that packet's cuts too.
#[verifier::opaque]
pub open spec fn ended_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool) -> int {
    let k = kept_for(h, cfg, l, a, long);
    if !long && exists|s: int| #[trigger] brought_close(h, cfg, l, a, s) {
        let s = choose|s: int| #[trigger] brought_close(h, cfg, l, a, s);
        let p = kept_upto(h, cfg, l, a.take(s + 1), a[s]->Opened_p.frames.len(), false);
        if k < p { k } else { p }
    } else {
        k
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

/// The idle timeout: the smaller of the two advertised, a zero standing for none, but at least three PTOs (`kept_for`). With `long`, the latest a server may take it to be.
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
    exists|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& t <= time_of(h, a)
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
    }
}

/// `given_up`, and not for the silence of a client that was away: `x` was never validated, or the challenge was the one that should show that the path
/// carries 1200 bytes (§14.2, as in `too_small`).
pub open spec fn path_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool
    decreases a.len(), 0nat, 0nat, 0nat,
{
    exists|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& t <= time_of(h, a)
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
        &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    }
}

/// Act `i` opened a 1-RTT packet from `x`, no probe, at time `t` or later.
pub open spec fn came_from(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr, t: int) -> bool {
    a[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames) && t <= time_of(h, a.take(i + 1))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// An answer with the data `d` has counted for `x` since act `n` asked (`counted_here`): one got before answers nothing
/// (docs/rca/2026-12-30-an-answer-before-its-challenge.md).
#[verifier::opaque]
pub open spec fn taken_for(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>) -> bool {
    exists|m: int| n < m && #[trigger] counted_here(h, a, m, x, d)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE frame
//# so that it can associate the peer's response with the corresponding
//# PATH_CHALLENGE.
/// `challenged`, where only an answer that counts answers (`taken_for`): one whose data another address was sent too answers
/// neither, so that validation is still out and fails with its time (§8.2.4).
pub open spec fn ask_met(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, answered: bool) -> bool {
    a[n] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && exists|i: int| 0 <= i < frames_of(0, x, ps).len() && ((
    #[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d) && taken_for(h, a, n, x, d) == answered)
}

/// Act `n` sent `x` a PATH_CHALLENGE whose answer has come (`answered`), or has not: a PATH_RESPONSE with its data got after it
/// (`answers_since`). One got before it was sent answers nothing (docs/rca/2026-12-30-an-answer-before-its-challenge.md).
pub open spec fn challenged(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, answered: bool) -> bool {
    a[n] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && exists|i: int| 0 <= i < frames_of(0, x, ps).len() && ((
    #[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d) && answers_since(h, a, n, d) == answered)
}

/// The acts after the first `n` got a PATH_RESPONSE with data `d`.
pub open spec fn answers_since(h: Seq<Ev>, a: Seq<Act>, n: int, d: Seq<u8>) -> bool {
    times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > times_in(frames_in(h, a.take(n)), SpecFrame::PathResponse(d))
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

/// Unless it is empty (§5.1), ID `c` went to another address than `x` only if the client's own packets lead from there to `x` (`same_id`), or if
/// the client gave the ID twice, so that one use is of the one number and one of the other (`twice_given`).
pub open spec fn id_goes(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) ==> y == x || c.len() == 0 || same_id(h, a, x, y) || twice_given(
        h,
        a,
        c,
    )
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
//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// Every validated address was given up or carries no 1200 bytes (`too_small`), or the client left us no connection ID to send to it
/// with: of those that may go there none counts for it (`counts_for`, as in `set_aside`), but for one given twice that last went
/// elsewhere (`given_again`). An ID that carried to a small address stays that address's (§9.5).
pub open spec fn no_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    hs_complete(h, cfg, l, a) && forall|x: Addr| #[trigger] validated(h, a, x) ==> given_up(h, cfg, l, a, x) || too_small(h, cfg, l, a, x)
        || forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) ==> !counts_for(h, a, c, x) || given_again(h, a, c, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# If an endpoint receives a NEW_CONNECTION_ID frame that repeats a
//# previously issued connection ID with a different Stateless Reset
//# Token field value or a different Sequence Number field value, or if a
//# sequence number is used for different connection IDs, the endpoint
//# MAY treat that receipt as a connection error of type
//# PROTOCOL_VIOLATION.
/// The client gave the ID `c` under two numbers (`twice_given`), and the last datagram under it went to an address that is neither
/// `x` nor one from which packets came with the same Destination Connection ID as from `x`. The server need not use it at `x`
/// (§9.5: it "MUST NOT reuse a connection ID when sending to more than one destination address"), and may end the connection
/// for the second number. One that went nowhere, or to `x` last, still counts.
pub open spec fn given_again(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr) -> bool {
    &&& c.len() > 0 && twice_given(h, a, c)
    &&& exists|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) && y != x && !one_id(h, a, x, y)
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
    // or it closed for what it may close for, and the close could not go
    ||| exists|n: int| #[trigger] shut_unsaid(h, cfg, l, a, n)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// Once it had done `n` of the acts `a` the server could close for an error that it need not close for, or because it was asked to stop
/// (`may_close`); it opened and sent nothing since, for three PTOs (§10.2); and when those were over, at the first clock read at or past their
/// end, the limit of §8.1 had no room for its CONNECTION_CLOSE where the client is. The closing period has ended then, and the state SHOULD be
/// discarded (§10.2): bytes that come later oblige nothing. Of an error that must end the connection `end_at` tells the time, said or not.
#[verifier::opaque]
pub open spec fn shut_unsaid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    let to = current_path(h, cfg, l, a);
    &&& 0 < n <= a.len() && exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a.take(n), app, c)
    &&& forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent)
    &&& time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a)
    &&& first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(t) && !close_fits(h, cfg, l, a, t as nat, to)
}

/// The first clock read among the acts `a` at time `d` or later.
pub open spec fn first_read_past(h: Seq<Ev>, a: Seq<Act>, d: int) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match first_read_past(h, a.drop_last(), d) {
            Some(t) => Some(t),
            None => match a.last() {
                Act::Tick { at } if ev_now(h[at]) >= d => Some(at),
                _ => None,
            },
        }
    }
}

/// As of the first `n` events a CONNECTION_CLOSE may go to `to`: 292 bytes hold one in an Initial and a Handshake packet, with the longest IDs.
/// What came is counted since the path there was last forgotten, and for an address the client moved to since a packet from it was
/// opened (`bytes_close`).
pub open spec fn close_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, to: Addr) -> bool {
    validated(h, a, to) || bytes_to(h, a, to) + CLOSE_DATAGRAM_MAX <= 3 * bytes_close(h, cfg, l, a, n, to)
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

/// The packet at `off` of `d` opens, or is in error, under the 1-RTT keys of generation `g` that life `l` has after `a`, its number read against `lg`.
pub open spec fn shows_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, g: nat, off: nat, lg: Option<u64>) -> bool {
    quic::api_spec::opened::packet_at(d, off) && keys_of(h, cfg, l, a, PacketKind::OneRtt, g) is Some && (unprotected(h, cfg, l, a, d, off, PacketKind::OneRtt, g, lg) matches Ok((p, _)) ==> p is Some)
}

/// The client showed the generation `g` before `h[at]`: a packet under it came (RFC 9001 §6.2), whether or not it was taken, and it opens as the server
/// reads it, its number against the largest it had opened after some of the acts `a` it had done by then, or none.
pub open spec fn shown_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat) -> bool {
    exists|i: int, off: nat, s: int| 0 <= i < at && h[i] is Recv && 0 <= s <= a.len() && #[trigger] shows_gen(
        h, cfg, l, a, ev_data(h[i]), g, off, largest_opened(a.take(s), PacketKind::OneRtt))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// The keys a server must try on the 1-RTT packet `pn` of the datagram `h[at]`: the next after the newest used, if the client may have begun it
/// with that packet (`may_update`); and the newest and the one before, each until a packet under its successor came (`shown_before`). Keeping them
/// longer is what RFC 9001 §6.5 allows, not what it asks.
pub open spec fn tries_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, k: PacketKind, g: nat, pn: u64) -> bool {
    let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
    ||| !(k is OneRtt) || g == n + 1 && may_update(a, n, pn)
    ||| (g == n || g + 1 == n) && !shown_before(h, cfg, l, a, at, g + 1)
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# Prior to receiving an acknowledgment
//# for a packet number space, the full packet number MUST be included; it
//# is not to be truncated, as described below.
/// The largest number of `k` against which a packet of `h[at]` is read when `l`, with the acts `a` done, takes the datagram up: of a later datagram that of
/// the acts (RFC 9000 Appendix A.3); of the datagram that began `l`, none, for its client had no acknowledgement and wrote each number so that it reads
/// right with none. Only a client that breaks that rule writes a number there that reads right against the first packet's alone, and a server that reads the
/// datagram's numbers with none known loses that packet.
pub open spec fn read_against(l: Life, a: Seq<Act>, at: int, k: PacketKind) -> Option<u64> {
    if at == born(l) {
        None
    } else {
        largest_opened(a, k)
    }
}

/// The packets of the datagram `h[at]` that open were opened. The acts done before it was taken up are `a`, those by the end
/// of its turn `b`.
pub open spec fn all_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, k: PacketKind, g: nat, p: SpecPlain|
        #![trigger unprotected(h, cfg, l, a, ev_data(h[at]), off, k, g, read_against(l, a, at, k)), taken_ok(h, cfg, l, a, at, off, g, a.len(), p)]
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p) && p.kind == k && tries_gen(h, cfg, l, a, at, k, g, p.pn) && (unprotected(
            h,
            cfg,
            l,
            a,
            ev_data(h[at]),
            off,
            k,
            g,
            read_against(l, a, at, k),
        ) matches Ok((Some(q), _)) && q == p) ==> over_then(h, cfg, l, b, at) || was_opened(b, k, p.pn) || forgotten(a, k, p.pn) || ending(h, cfg, l, b) || passed_over(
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

/// The packet `p` at `off` of `h[at]` is one for `l` to take up after `a` (`taken_ok`), and it opens to the connection error `c`.
pub open spec fn refused_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, c: u64) -> bool {
    &&& taken_ok(h, cfg, l, a, at, off, g, a.len(), p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, read_against(l, a, at, p.kind)) == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((c, p))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# A receiver MUST discard a newly unprotected packet unless it is
//# certain that it has not processed another packet with the same packet
//# number from the same packet number space.
/// A packet of the datagram `h[at]` that opens to a connection error ends the connection, unless one with its number was opened by the turn's end: `a` has
/// none (`refused_ok`), so that one came with it.
pub open spec fn errors_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, g: nat, p: SpecPlain, c: u64| #[trigger] refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p) && tries_gen(h, cfg, l, a, at, p.kind, g, p.pn) ==> over_then(h, cfg, l, b, at) || was_opened(b, p.kind, p.pn) || forgotten(a, p.kind, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// A stateless reset ends the connection, unless a packet of its datagram opened, or it was over already (`over_by`), or the client
/// contradicted the frame that gave the token (`is_reset_uncontradicted`). The token is judged by what the connection had done when the datagram
/// came (`had_all_by`): one of an ID in use then is asked, though first used within the turn; one of an ID retired by then is not.
pub open spec fn reset_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int) -> bool {
    (exists|m: int| #[trigger] had_all_by(l, at, m) && is_reset_uncontradicted(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at]))) ==> over_by(
        h,
        cfg,
        l,
        b,
        at,
    ) || ending(h, cfg, l, b) || exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: n, .. } && n == at)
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

/// Bytes of a response written wait to be sent for the first time, for the client's credit or a window's. (Nothing else that waits
/// holds a response back, a GOAWAY of ours neither: docs/rca/2026-12-26-goaway-holds-replies.md.)
pub open spec fn clogged(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    exists|id: u64| #[trigger] was_replied(a, id) && !stream_stopped(h, a, id) && high(frames_out(h, a), id) < l.out[id].len()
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its
//# transport parameters (Section 18.2), the connection is silently
//# closed and its state is discarded when it remains idle for longer
//# than the minimum of the max_idle_timeout value advertised by both
//# endpoints.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# An endpoint sends a CONNECTION_CLOSE frame (Section 19.19) to
//# terminate the connection immediately.
/// The connection is over, though no frame says so: it has been idle too long, or its handshake took too long (the times at which `gone_ok`
/// lets its state go); or it has a reason to close that an RFC allows (`may_close`), its address has no room for the CONNECTION_CLOSE
/// (`may_answer`), so that nothing shows that it closed, and it opened and sent nothing afterwards (`works_on`): one that did had not closed.
/// Nothing more is due of it.
#[verifier::opaque]
pub open spec fn lapsed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| idle_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)
    ||| !hs_complete(h, cfg, l, a) && hs_deadline(time_of(h, a.take(1))) <= time_of(h, a)
    ||| (exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a, app, c)) && !may_answer(h, cfg, l, a) && !works_on(l.acts, a.len() as int)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A client will always know whether the server has Handshake keys
//# (see Section 17.2.2.1), but it is possible that a server does not
//# know whether the client has Handshake keys.  Under these
//# circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
//# both Handshake and Initial packets to ensure that at least one of
//# them is processable by the client.
/// The client may have the Handshake keys: a Handshake packet went to it, or an Initial packet with CRYPTO bytes once TLS had given
/// those keys, which carries the ServerHello. (A HelloRetryRequest goes before there are keys.) Before either it cannot have them,
/// and the server knows it: a close in a Handshake packet could be read by nobody.
pub open spec fn hs_offered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && (a[i]->Sent_ps[j].kind is Handshake || a[i]->Sent_ps[j].kind is Initial
            && tls_messages(tls(h, cfg, l, a.take(i)).1, Level::Handshake).len() > 0 && exists|m: int|
            0 <= m < a[i]->Sent_ps[j].frames.len() && #[trigger] a[i]->Sent_ps[j].frames[m] is Crypto)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// A close is due in packets of `k`, and has not gone in one: the client has the keys (`hs_offered`, for Handshake packets), and the
/// connection's end is not over. After it the state may be dropped (`gone_ok`'s first clause), and nothing is left to close with.
pub open spec fn close_wanted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    &&& must_close(h, cfg, l, a) && !closed_by_them(h, a) && !spent(h, cfg, l, a) && !close_in(a, k)
    &&& !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a))
    &&& keys_of(h, cfg, l, a, k, 0) is Some && !space_done(h, cfg, l, a, k)
    &&& k is OneRtt ==> hs_complete(h, cfg, l, a) || tls_over(h, cfg, l, a)
    &&& k is Handshake ==> hs_offered(h, cfg, l, a)
}

/// Request `id` has a response to come, not yet given, and nothing took the stream away.
pub open spec fn reply_wanted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    &&& owed_reply(h, cfg, a, id) is Some && !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id)
    &&& !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id)
}

/// `d` is still to be done after `a`, if the connection does nothing more until time `until` (`None`: with no limit). `h` is the
/// history so far.
pub open spec fn debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    let g = frames_in(h, a);
    let ev = tls(h, cfg, l, a).1;
    let live = !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a);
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
        // in every space whose keys there are: once the handshake was complete that is 1-RTT's, also where TLS refused a message since
        // (RFC 9000 §10.2.3)
        Duty::Close(k) => close_wanted(h, cfg, l, a, k),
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
        Duty::Reply(id) => live && reply_wanted(h, cfg, l, a, id),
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
        Duty::NewId(n) => up && owes_id(h, cfg, l, a) && n == seqs_issued(kept_out(h, a)).len() && !id_draw_repeated(h, cfg, a),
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
/// We reset `id` before, or the client asked us to (§3.5), or its bytes end in a stream error: the reset waits for no other output.
pub open spec fn stream_reset_due(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    reset_by(frames_out(h, a), id) || stopped_by(frames_in(h, a), id) || stream_error(h, a, id)
}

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
        Duty::Probe(..) => may_answer(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        // a byte never sent may wait for what is on its way: `held_up`
        Duty::Stream(id, o) => may_go(h, cfg, l, a) && has_credit(h, cfg, l, a, id, o) && !(is_new(h, l, a, id, o) && held_up(h, cfg, l, a, id)),
        // a request that the client reset, or whose response it does not allow, is looked at only when no output waits (`Duty::Reply`)
        Duty::Reset(id) => may_go(h, cfg, l, a) && (stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a)),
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
