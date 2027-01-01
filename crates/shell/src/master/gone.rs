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
/// Once it had done `b` the connection was idle longer than an endpoint advertised, or its handshake took too long. That it had waited three probe timeouts too is `gone_waited`.
pub open spec fn times_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>) -> bool {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, b).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    let t = time_of(h, b);
    ||| m > 0 && last_active(h, b) + m * 1000 <= t
    ||| !hs_complete(h, cfg, l, b) && hs_deadline(time_of(h, b.take(1))) <= t
}

/// Its time was up at act `n` of `a`, and from there on it did nothing that an open connection does.
pub open spec fn timed_out_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    0 <= n <= a.len() && !works_on(a, n) && times_up(h, cfg, l, a.take(n))
}

/// Act `k` of `a`, of a datagram that came no later than `h[n]`, opened a packet in which the client gave the reset token that `h[n]` ends
/// in. (Of `h[n]` itself too: we compare after its packets are read, and a client may give a token and use it in one datagram.)
pub open spec fn token_given_by(h: Seq<Ev>, a: Seq<Act>, k: int, n: int) -> bool {
    0 <= k < a.len() && (a[k] matches Act::Opened { at, p, .. } && at <= n && exists|f: int| 0 <= f < p.frames.len() && ((#[trigger] p.frames[f])
        matches SpecFrame::NewConnectionId { reset_token, .. } && ev_data(h[n]).len() >= 16 && ev_data(h[n]).subrange(
        ev_data(h[n]).len() - 16,
        ev_data(h[n]).len() as int,
    ) == reset_token))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// Before `h[at]` a datagram came that ends in a reset token the client had given by then.
pub open spec fn token_came(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    exists|n: int, k: int| 0 <= n < at && n < h.len() && h[n] is Recv && #[trigger] token_given_by(h, a, k, n)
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

/// Frame `i` of the packet act `m` opened gives the number `s` or the connection ID `c`.
pub open spec fn given_at(a: Seq<Act>, m: int, i: int, s: u64, c: Seq<u8>) -> bool {
    a[m] matches Act::Opened { p, .. } && 0 <= i < p.frames.len() && (p.frames[i] matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == s || cid == c))
}

/// Frame `i` of the packet act `m` opened has us retire the connection IDs below `r` or more.
pub open spec fn asked_below(a: Seq<Act>, m: int, i: int, r: u64) -> bool {
    a[m] matches Act::Opened { p, .. } && 0 <= i < p.frames.len() && (p.frames[i] matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to >= r)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# Once a sender indicates a Retire Prior To value, smaller values sent
//# in subsequent NEW_CONNECTION_ID frames have no effect.
/// No frame before frame `j` of act `n` asked to retire as much as `r`: a frame processed before has retired what it asks to
/// retire, so one sent again, or one that asks for no more, can leave no server without an ID.
pub open spec fn none_asked(a: Seq<Act>, n: int, j: int, r: u64) -> bool {
    forall|m: int, i: int| 0 <= m && (m < n || m == n && i < j) ==> !#[trigger] asked_below(a, m, i, r)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// Frame `j` of the packet act `n` opened has us retire connection IDs, more than was asked before, and gives nothing new: its number or its ID is one the client had
/// given before it (its first, of number 0, or that of an earlier frame). Only such a frame can leave a server without an ID to send with
/// when it has one path: a new one comes with it.
pub open spec fn repeats_at(a: Seq<Act>, n: int, j: int) -> bool {
    0 <= n < a.len() && (a[n] matches Act::Opened { p, .. } && 0 <= j < p.frames.len() && (p.frames[j] matches SpecFrame::NewConnectionId {
        seq,
        retire_prior_to,
        cid,
        ..
    } && retire_prior_to > 0 && none_asked(a, n, j, retire_prior_to) && (seq == 0 || cid == first_scid(a) || exists|m: int, i: int|
        #[trigger] given_at(a, m, i, seq, cid) && 0 <= m && (m < n || m == n && i < j))))
}

/// The last packet opened told us to retire connection IDs with such a frame.
pub open spec fn told_retire_again(a: Seq<Act>) -> bool {
    exists|n: int, j: int| #[trigger] repeats_at(a, n, j) && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened)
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

/// No act after `i` sent a PATH_CHALLENGE to `x`.
pub open spec fn newest_ask(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr) -> bool {
    forall|j: int, d: Seq<u8>| i < j ==> !#[trigger] asks_at(h, a, j, d, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// We asked whether the client is at an address, and the newest challenge sent there has no answer: the path in use may have failed
/// that (RFC 9000 §8.2.4, §9.3.2). An older one that was lost is no reason once a later one went: that one is the server's question now.
pub open spec fn asked_path(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x) && newest_ask(h, a, i, x)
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
/// `timed_out_at`, to the microsecond: the idle timeout is `idle_end`, three probe timeouts at least.
pub open spec fn waited_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    let b = a.take(n);
    let t = time_of(h, b);
    &&& 0 <= n <= a.len() && !works_on(a, n)
    &&& {
        ||| idle_end(h, cfg, l, b) matches Some(d) && d <= t
        ||| !hs_complete(h, cfg, l, b) && hs_deadline(time_of(h, b.take(1))) <= t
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

/// What may change the PTO: a packet that was taken, or bytes for TLS. One that was refused, for a rule it broke, changes nothing but may end
/// the connection.
pub open spec fn heard_act(x: Act) -> bool {
    x is Opened || x is Tls
}

/// Act `s` of `a`, the last thing an open connection did, sent a datagram, and no packet was taken after.
pub open spec fn spoke_last(a: Seq<Act>, s: int) -> bool {
    &&& 0 <= s < a.len() && a[s] is Sent && !works_on(a, s + 1) && live_act(a[s])
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// The connection was over once it had done `n` of the acts `a`, and from then on it was kept for three times its PTO. The
/// first CONNECTION_CLOSE, if it went out later, went at that same time, unless the limit of §8.1 held it back.
pub open spec fn lasted_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& 0 <= n <= a.len() && !works_on(a, n)
    &&& time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a)
    &&& unproved(a) || forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None ==> time_of(
        h,
        a.take(i),
    ) == time_of(h, a.take(n))
}

/// The state of a connection to one address that ended by itself, or for a packet it refused, goes only after three times its PTO; or its time
/// was up (`waited_at`), no packet number was left
/// for a word (`errors::spent`), or the path may have failed: we asked whether the client is there, and once the connection is over nobody reads the answer
/// (`asked_ever`; the same as `asked_path` here, as `one_address` has no packet with a PATH_RESPONSE). That the client reset it is none: a reset begins a draining period (§10.3.1), or leaves the end of the one there is (§10.2.2).
/// Of a connection that ended for a packet it took, `gone_took` speaks.
pub open spec fn gone_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() is Gone ==> {
        let a = l.acts.drop_last();
        (exists|s: int| #[trigger] spoke_last(a, s)) ==> {
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
            ||| spent(h, cfg, l, a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
        }
    })
}

/// Act `s` of `a`, the last thing an open connection did, opened a packet, and nothing was taken after it. It was the first thing that its
/// datagram gave: no packet of that datagram comes before, and no bytes for TLS since something was last sent. The connection was there before.
pub open spec fn took_last(a: Seq<Act>, s: int) -> bool {
    &&& 0 < s < a.len() && a[s] is Opened && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < s && dgram_of(#[trigger] a[i]) is Some ==> dgram_of(a[i]) != dgram_of(a[s])
    &&& forall|i: int| 0 <= i < s && (#[trigger] a[i]) is Tls ==> exists|k: int| i < k < s && (#[trigger] a[k]) is Sent
}

/// The connection was over once it had taken the packet that ends the acts `n` of `a`, and was kept from then on for three times its PTO as
/// some first frames of that packet left it (`ended_for`). The first CONNECTION_CLOSE as in `lasted_at`.
pub open spec fn lasted_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& time_of(h, a.take(n)) + ended_for(h, cfg, l, a.take(n), false) <= time_of(h, a)
    &&& unproved(a) || forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None ==> time_of(
        h,
        a.take(i),
    ) == time_of(h, a.take(n))
}

/// The packet that act `x` opened tells us to retire connection IDs: it may leave us none to send with (RFC 9000 §5.1.2).
pub open spec fn asks_retire(x: Act) -> bool {
    exists|i: int| 0 <= i < x->Opened_p.frames.len() && ((#[trigger] x->Opened_p.frames[i]) matches SpecFrame::NewConnectionId { retire_prior_to, .. }
        && retire_prior_to > 0)
}

/// The state of a connection to one address that did nothing after a packet it took goes only after three times its PTO, from that packet on, or from a
/// later end that nothing heard brought; or for one of the reasons that `gone_kept` has; or at once, if the packet asked us to retire the
/// connection IDs we had. What a connection does that ended for a later packet of a datagram, for what TLS made of one, or for the first
/// datagram of all, is not said here.
pub open spec fn gone_took(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() is Gone ==> {
        let a = l.acts.drop_last();
        forall|s: int| #[trigger] took_last(a, s) ==> {
            ||| lasted_for(h, cfg, l, a, s + 1)
            ||| asks_retire(a[s])
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
            ||| spent(h, cfg, l, a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
        }
    })
}

} // verus!
