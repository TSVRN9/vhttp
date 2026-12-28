//! RFC 9114 §5.2, a server that was asked to stop: it tells its clients, and it comes to an end. The clauses speak of clock
//! reads ("turns": each step of a stop is one too), the only time a history has.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::route::MAX_CONNS;

verus! {

/// The last clock read's time, 0 before the first.
pub open spec fn clock_at_end(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        match h.last() {
            Ev::Clock { now, .. } => now as nat,
            _ => clock_at_end(h.drop_last()),
        }
    }
}

/// When the operator asked the server to stop, by the clock read before; `None`: not yet.
pub open spec fn asked_at(h: Seq<Ev>) -> Option<nat>
    decreases h.len(),
{
    if h.len() == 0 {
        None
    } else {
        match asked_at(h.drop_last()) {
            Some(t) => Some(t),
            None => if h.last() is Stop { Some(clock_at_end(h.drop_last())) } else { None },
        }
    }
}

/// The clock reads since it was asked to stop, those at or after `after` µs past the request alone.
pub open spec fn reads_after_stop(h: Seq<Ev>, after: nat) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        reads_after_stop(h.drop_last(), after) + match (asked_at(h.drop_last()), h.last()) {
            (Some(t), Ev::Clock { now, .. }) if now >= t + after => 1nat,
            _ => 0nat,
        }
    }
}

/// Turns within which every client is told: one to serve and one to tell, for each connection there may be.
pub open spec fn stop_turns() -> nat {
    2 * MAX_CONNS as nat
}

/// How long a stopping server serves the connections it has, in µs. Ours: under the ten seconds that container runtimes wait
/// between SIGTERM and SIGKILL.
pub open spec fn drain_most() -> nat {
    5_000_000
}

/// The turns that a server takes after that time, to end what is left.
pub open spec fn end_turns() -> nat {
    4 * MAX_CONNS as nat + 3
}

/// **The stop comes to an end**: after `drain_most()` has passed since the request, the clock is read at most `end_turns()` times
/// more, whatever the clients do. A server that goes on serving is refused. So is one whose clock reads go on in the run.
pub open spec fn stop_ends(h: Seq<Ev>) -> bool {
    reads_after_stop(h, drain_most()) <= end_turns()
}

/// Every clock read after the request is later than the one before.
pub open spec fn clock_goes_on(h: Seq<Ev>) -> bool {
    forall|i: int| 0 <= i < h.len() && ((#[trigger] h[i]) matches Ev::Clock { .. }) && asked_at(h.take(i)) is Some ==> h[i]->Clock_now
        > clock_at_end(h.take(i))
}

/// `l` wrote a GOAWAY.
pub open spec fn goaway_written(l: Life) -> bool {
    l.out.contains_key(3) && exists|g: u64| (ctrl_preamble() + #[trigger] goaway_frames(seq![g])).is_prefix_of(l.out[3])
}

/// Byte `o` of our control stream is of SETTINGS or the first GOAWAY, as `l` wrote them.
pub open spec fn goaway_at(l: Life, o: nat) -> bool {
    goaway_written(l) && forall|g: u64|
        (ctrl_preamble() + #[trigger] goaway_frames(seq![g])).is_prefix_of(l.out[3]) ==> o < (ctrl_preamble() + goaway_frames(seq![g])).len()
}

/// Byte `o` of the GOAWAY is still to be sent, and nothing but the server keeps it from going: the grounds that any new byte may
/// wait for are the client's (`has_credit`, `held_up`) and our limits on sending (`may_go`).
pub open spec fn goaway_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: nat) -> bool {
    &&& goaway_at(l, o) && !stream_stopped(h, a, 3) && !carried_by(h, a, |x: Fr| covers(x, 3, o))
    &&& may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && has_credit(h, cfg, l, a, 3, o)
    &&& !(is_new(h, l, a, 3, o) && held_up(h, cfg, l, a, 3))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Endpoints initiate the graceful shutdown of an HTTP/3 connection by
//# sending a GOAWAY frame.
/// The connection is open and past its handshake after `a`, and owes its client the news: the GOAWAY is not written, or bytes of
/// it could go. None is due where no request is left for it to name (`last_used`).
pub open spec fn leave_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a) && !last_used(a)
    &&& !goaway_written(l) || exists|o: nat| #[trigger] goaway_due(h, cfg, l, a, o)
}

/// **Every client is told** (RFC 9114 §5.2): at no wait more than `stop_turns()` turns after the request does a connection, open
/// then (`open_then`, as the other clauses of a wait say it), owe the news. A server that tells nobody and waits for its clients to go is refused, and one that writes the GOAWAY and keeps it.
#[verifier::opaque]
pub open spec fn stop_told(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() && (#[trigger] h[at] matches Ev::Clock { slept: Some(_), .. }) && reads_after_stop(h.take(at), 0)
        > stop_turns() ==> (until_tick(l, at) matches Some(a) ==> open_then(h, cfg, l, a, at) ==> !leave_owed(h.take(at), cfg, l, a))
}

/// ... of every connection of a client that stayed at one address, as the clauses of a wait are said (`recovery_proved`).
pub open spec fn leave_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> stop_told(h, cfg, ls[j])
}

} // verus!
