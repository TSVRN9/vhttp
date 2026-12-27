//! E. Progress, of a wait of an open connection: the server read its clock again no later than the connection's idle timeout and,
//! before the handshake is complete, its deadline (`woken_by`). That the connection was still open when the wait began is told by what it
//! did afterwards (`works_on`): a connection that ended opens no packet and sends nothing but its close (RFC 9000 §10.2). Or by what it did
//! before: nothing that could have ended it (`gone_else`), and a connection whose time was up is gone before the server waits.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// What only a connection that is open does: it opens a packet, or sends anything but a CONNECTION_CLOSE.
pub open spec fn live_act(x: Act) -> bool {
    x is Opened || (x matches Act::Sent { ps, .. } && !only_closes(ps))
}

/// Act `n` or a later one is of an open connection.
pub open spec fn works_on(a: Seq<Act>, n: int) -> bool {
    exists|i: int| n <= i < a.len() && #[trigger] live_act(a[i])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# To avoid excessively small idle timeout periods, endpoints MUST
//# increase the idle timeout period to be at least three times the
//# current Probe Timeout (PTO).
/// When the connection has been idle too long: the smaller of the two advertised timeouts, a zero standing for none, but at least three
/// times the current PTO, which each PTO that expired since the last acknowledgement doubled (RFC 9002 §6.2.1).
pub open spec fn idle_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> Option<int> {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, a).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    let p = three_ptos(h, cfg, l, a) * pow2(pto_count(h, cfg, l, a));
    if m == 0 {
        None
    } else {
        Some(last_active(h, a) + if m * 1000 < p { p } else { m * 1000 })
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its
//# transport parameters (Section 18.2), the connection is silently
//# closed and its state is discarded when it remains idle for longer
//# than the minimum of the max_idle_timeout value advertised by both
//# endpoints.
/// A wait after the acts `a` that was to end at `until`: by the idle timeout, and by the handshake's deadline while that is not complete.
/// Neither had passed when it began: a server with nothing else to do has given up such a connection.
#[verifier::opaque]
pub open spec fn wakes_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    &&& idle_end(h, cfg, l, a) matches Some(t) ==> until matches Some(u) && u <= t && time_of(h, a) < t
    &&& !hs_complete(h, cfg, l, a) ==> (until matches Some(u) && u <= hs_deadline(time_of(h, a.take(1)))) && time_of(h, a) < hs_deadline(
        time_of(h, a.take(1)),
    )
}

/// The connection that had done `a`, the first of its acts, was open when the wait before the clock read `h[at]` began: it worked on after
/// it, or there was no ground to end it.
pub open spec fn waits_open(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int) -> bool {
    works_on(l.acts, a.len() as int) || !gone_else(h, a, at)
}

/// ... of the wait before the clock read `h[at]`, if the connection was open.
pub open spec fn woke_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, until: Option<u64>) -> bool {
    until_tick(l, at) matches Some(a) ==> waits_open(h, l, a, at) ==> wakes_for(h, cfg, l, a, until)
}

/// No wait of an open connection, its last one neither, was set to end later than the connection's own deadlines.
#[verifier::opaque]
pub open spec fn woken_by(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> woke_by(h, cfg, l, at, until))
}

} // verus!
