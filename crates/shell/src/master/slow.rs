//! E. Progress, of a handshake that takes too long, however busy the server is: a connection does nothing of an open one more than
//! `slow_turns()` turns after its deadline (`hs_given_up`). `woken_by` says it of a server that waits; this of one that others never let wait.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[allow(unused_imports)]
use quic::route::MAX_CONNS;

verus! {

/// The turns within which a timer that is due is served: the slot's place comes round within `MAX_CONNS` turns, and a stopping server's
/// steps (`fair::asides_few`, at most `1 + 2 * MAX_CONNS`) read the clock too.
pub open spec fn slow_turns() -> nat {
    3 * MAX_CONNS as nat + 1
}

/// The turn that the `m`-th clock read began had random pools of use (as `chances` says it).
pub open spec fn lucky_turn(h: Seq<Ev>, ls: Seq<Life>, m: int) -> bool {
    let c = clocks(h);
    forall|q: int| c[m] <= q < c[m + 1] ==> !#[trigger] unlucky(h, ls, q)
}

/// The turns `m` to `n - 1` with a random pool of use.
pub open spec fn lucky_turns(h: Seq<Ev>, ls: Seq<Life>, m: int, n: int) -> nat
    decreases n - m,
{
    if n <= m {
        0
    } else {
        lucky_turns(h, ls, m, n - 1) + if lucky_turn(h, ls, n - 1) {
            1nat
        } else {
            0
        }
    }
}

/// The handshake had not been complete at any time before act `i`.
pub open spec fn unshaken(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    forall|q: int| 0 <= q <= i ==> !hs_complete(h, cfg, l, #[trigger] l.acts.take(q))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-21.6
//# QUIC deployments SHOULD provide mitigations for the Slowloris
//# attacks, such as increasing the maximum number of clients the server
//# will allow, limiting the number of connections a single IP address is
//# allowed to make, imposing restrictions on the minimum transfer speed
//# a connection is allowed to have, and restricting the length of time
//# an endpoint is allowed to stay connected.
/// **The handshake's deadline holds under load.** A clock read after the connection began is at or past the deadline. Then whatever an
/// open connection does while the handshake has not been complete (it opens a packet, or sends anything but its close) comes after no
/// clock read more than `slow_turns()` turns with a random pool of use later. What was read before the timer's turn came round may still
/// be processed.
#[verifier::opaque]
pub open spec fn hs_given_up(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int) -> bool {
    let (l, c) = (ls[j], clocks(h));
    forall|m: int, n: int, p: int, i: int| #![trigger c[m], c[n], l.acts[p], l.acts[i]]
        0 <= p < i < l.acts.len() && 0 <= m <= n < c.len() && born(l) < c[m] && ev_now(h[c[m]]) >= hs_deadline(time_of(h, l.acts.take(1)))
            && l.acts[p] == (Act::Tick { at: c[n] }) && live_act(l.acts[i]) && unshaken(h, cfg, l, i) ==> lucky_turns(h, ls, m, n)
            <= slow_turns()
}

/// `woken_by`'s half about the handshake, of a client at whatever addresses, for the waits that the connection worked on after: a
/// wait that began while its handshake had never been complete began before the deadline and was to end by it. (Of the last wait of a
/// connection, after which it did nothing, and of the idle timeout, `woken_by` says it only of a client that stayed at one address.)
#[verifier::opaque]
pub open spec fn woken_to_shake(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at) matches Some(
        a,
    ) ==> works_on(l.acts, a.len() as int) && unshaken(h, cfg, l, a.len() as int) ==> (until matches Some(u) && u <= hs_deadline(
        time_of(h, a.take(1)),
    )) && time_of(h, a) < hs_deadline(time_of(h, a.take(1)))))
}

} // verus!
