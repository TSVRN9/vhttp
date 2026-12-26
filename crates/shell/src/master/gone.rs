//! E. Progress, of a connection's end: its state is not dropped in silence without a ground that the history shows (`gone_known`). `gone_ok`
//! asks for the exact time of the end; this asks which of the grounds there was, of every life the server leads, whatever its client's
//! addresses. A connection that is alive, answered on its one address and not idle has none of them.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its transport
//# parameters (Section 18.2), the connection is silently closed and its
//# state is discarded when it remains idle for longer than the minimum of
//# the max_idle_timeout value advertised by both endpoints.
/// Once it had done `b` the connection was idle longer than an endpoint advertised, or its handshake took too long, or the clock is at its
/// end and tells no more times. That it had waited three probe timeouts too is `gone_waited`.
pub open spec fn times_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>) -> bool {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, b).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    let t = time_of(h, b);
    ||| m > 0 && last_active(h, b) + m * 1000 <= t
    ||| !hs_complete(h, cfg, l, b) && hs_deadline(time_of(h, b.take(1))) <= t
    ||| t == u64::MAX
}

/// Its time was up at act `n` of `a`, and from there on it did nothing that an open connection does.
pub open spec fn timed_out_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    0 <= n <= a.len() && !works_on(a, n) && times_up(h, cfg, l, a.take(n))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// Before `h[at]` a datagram came that ends in a reset token the client gave.
pub open spec fn token_came(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    exists|n: int, i: int| #![trigger h[n], frames_in(h, a)[i]]
        0 <= n < at && n < h.len() && h[n] is Recv && 0 <= i < frames_in(h, a).len() && (frames_in(h, a)[i].f matches SpecFrame::NewConnectionId {
            reset_token,
            ..
        } && ev_data(h[n]).len() >= 16 && ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int) == reset_token)
}

/// Act `n` opened a packet that has us retire connection IDs the client had given.
pub open spec fn retires_at(a: Seq<Act>, n: int) -> bool {
    0 <= n < a.len() && (a[n] matches Act::Opened { p, .. } && exists|i: int| 0 <= i < p.frames.len() && ((#[trigger] p.frames[i]) matches SpecFrame::NewConnectionId {
        retire_prior_to,
        ..
    } && retire_prior_to > 0))
}

/// The last packet opened told us to retire connection IDs the client had given: it may have left us none to send with (RFC 9000 §5.1.2).
pub open spec fn told_retire(a: Seq<Act>) -> bool {
    exists|n: int| #[trigger] retires_at(a, n) && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened)
}

/// Act `i` sent a PATH_CHALLENGE with the data `d` to `x`.
pub open spec fn asks_at(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> bool {
    0 <= i < a.len() && (a[i] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && exists|j: int|
        0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d)))
}

/// Act `x` opened a packet with a PATH_RESPONSE that has the data `d`.
pub open spec fn answered_by(x: Act, d: Seq<u8>) -> bool {
    x matches Act::Opened { p, .. } && p.frames.contains(SpecFrame::PathResponse(d))
}

pub open spec fn answered_since(a: Seq<Act>, i: int, d: Seq<u8>) -> bool {
    exists|n: int| i < n < a.len() && answered_by(#[trigger] a[n], d)
}

/// The same data went to another address than `x` too: the draws met by chance, and an answer may be to that challenge.
pub open spec fn asks_else(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr) -> bool {
    exists|n: int, y: Addr| y != x && #[trigger] asks_at(h, a, n, d, y)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// The challenge that act `i` sent to `x` has no answer in a packet opened since.
pub open spec fn asks_open(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> bool {
    asks_at(h, a, i, d, x) && (answered_since(a, i, d) ==> asks_else(h, a, d, x))
}

/// We asked whether the client is at an address, and it did not answer: the path in use may have failed that (RFC 9000 §8.2.4, §9.3.2).
pub open spec fn asked_path(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x)
}

/// We asked whether the client is at an address, answered or not.
pub open spec fn asked_ever(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is PathChallenge
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// The address was not validated before the last packet, which ended the connection: a Handshake packet, if there was one, is the last
/// opened. What may go there is limited, and a close may find no room.
pub open spec fn unproved(a: Seq<Act>) -> bool {
    forall|i: int, j: int| #![trigger a[i], a[j]]
        0 <= i < j < a.len() && a[j] is Opened ==> !(a[i] is Opened && a[i]->Opened_p.kind is Handshake)
}

/// The client's datagrams came from two addresses at least.
pub open spec fn moved_about(h: Seq<Ev>, l: Life) -> bool {
    exists|m: int, n: int| #![trigger h[m], h[n]]
        0 <= m < h.len() && 0 <= n < h.len() && h[m] is Recv && h[n] is Recv && came_for(h, l, m) && came_for(h, l, n) && ev_peer(h[m])
            != ev_peer(h[n])
}

/// What the acts `a` or a datagram before `h[at]` say of the connection's end: an end closed it, or it was reset, or it had nothing to send with.
#[verifier::opaque]
pub open spec fn end_told(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| token_came(h, a, at)
    ||| told_retire(a)
    // the numbers of a space, or what its key may seal, are used up
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_path(h, a)
}

/// The first `n` of the acts `a` gave a reason to end the connection, its time being up or one that a CONNECTION_CLOSE of ours would carry
/// (`close_known`), and from there on it did nothing that an open connection does.
pub open spec fn end_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    0 <= n <= a.len() && !works_on(a, n) && (times_up(h, cfg, l, a.take(n)) || exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a.take(n), k, app, c))
}

/// Why the connection was over when `h[at]` came, its life having done `a`: a server may not go deaf for no reason.
#[verifier::opaque]
pub open spec fn end_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    end_told(h, a, at) || exists|n: int| #[trigger] end_shown(h, cfg, l, a, n)
}

/// The grounds that are no time and no second address, for a drop at `h[at]` after the acts `a`.
#[verifier::opaque]
pub open spec fn gone_else(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| end_told(h, a, at)
    // it had a close to send that §8.1 let not go
    ||| unproved(a)
}

/// Its path failed while it had a close to send (`end_shown`), before that went: an answer to our PATH_CHALLENGE may be in the packet that
/// closed it, or behind that one, and nobody read it. Then it may go in silence (RFC 9000 §9.3.2).
#[verifier::opaque]
pub open spec fn failed_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    asked_ever(h, a) && exists|n: int| #[trigger] end_shown(h, cfg, l, a, n)
}

/// Why the state was dropped at `h[at]`, after the acts `a`.
#[verifier::opaque]
pub open spec fn gone_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    (exists|n: int| #[trigger] timed_out_at(h, cfg, l, a, n)) || gone_else(h, a, at) || moved_about(h, l) || failed_shut(h, cfg, l, a)
}

/// The state of a connection goes only once it had timed out, had been closed by an end, or could send nothing.
pub open spec fn gone_known(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> gone_for(h, cfg, l, l.acts.drop_last(), at))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# To avoid excessively small idle timeout periods, endpoints MUST
//# increase the idle timeout period to be at least three times the
//# current Probe Timeout (PTO).
/// `timed_out_at`, to the microsecond: the idle timeout is `idle_end`, three probe timeouts with their backoff at least.
pub open spec fn waited_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    let b = a.take(n);
    let t = time_of(h, b);
    &&& 0 <= n <= a.len() && !works_on(a, n)
    &&& {
        ||| idle_end(h, cfg, l, b) matches Some(d) && d <= t
        ||| !hs_complete(h, cfg, l, b) && hs_deadline(time_of(h, b.take(1))) <= t
        ||| t == u64::MAX
    }
}

/// `gone_known` of a connection to one address, by the acts of loss recovery too: if it timed out, it had waited in full.
pub open spec fn gone_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> gone_else(h, l.acts.drop_last(), at) || failed_shut(h, cfg, l, l.acts.drop_last()) || exists|n: int| #[trigger] waited_at(
        h,
        cfg,
        l,
        l.acts.drop_last(),
        n,
    ))
}

} // verus!
