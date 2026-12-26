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

/// The client told us to retire connection IDs it had given: it may have left us none to send with (RFC 9000 §5.1.2).
pub open spec fn told_retire(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId {
        retire_prior_to,
        ..
    } && retire_prior_to > 0)
}

/// We asked whether the client is at an address: the path in use may have failed that (RFC 9000 §8.2.4, §9.3.2).
pub open spec fn asked_path(h: Seq<Ev>, a: Seq<Act>) -> bool {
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

/// The grounds that are no time and no second address, for a drop at `h[at]` after the acts `a`.
#[verifier::opaque]
pub open spec fn gone_else(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| token_came(h, a, at)
    ||| told_retire(h, a)
    // the numbers of a space, or what its key may seal, are used up
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_path(h, a)
    // it had a close to send that §8.1 let not go
    ||| unproved(a)
}

/// Why the state was dropped at `h[at]`, after the acts `a`.
#[verifier::opaque]
pub open spec fn gone_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    (exists|n: int| #[trigger] timed_out_at(h, cfg, l, a, n)) || gone_else(h, a, at) || moved_about(h, l)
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
    }
}

/// `gone_known` of a connection to one address, by the acts of loss recovery too: if it timed out, it had waited in full.
pub open spec fn gone_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> gone_else(h, l.acts.drop_last(), at) || exists|n: int| #[trigger] waited_at(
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
/// The connection was over once it had done `n` of the acts `a`, and from then on it was kept for three times its PTO, backoff and all. The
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
/// was up (`waited_at`), the client had sent the reset token (it has no state, and the server need keep none), no packet number was left
/// for a word, or the path had failed. Of a connection that ended for a packet it took, `gone_took` speaks.
pub open spec fn gone_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> {
        let a = l.acts.drop_last();
        (exists|s: int| #[trigger] spoke_last(a, s)) ==> {
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
            ||| token_came(h, a, at)
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_path(h, a)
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
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> {
        let a = l.acts.drop_last();
        forall|s: int| #[trigger] took_last(a, s) ==> {
            ||| lasted_for(h, cfg, l, a, s + 1)
            ||| asks_retire(a[s])
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
            ||| token_came(h, a, at)
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_path(h, a)
        }
    })
}

} // verus!
