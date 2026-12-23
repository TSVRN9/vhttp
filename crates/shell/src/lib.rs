//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, `server` the requires-free `Server` the adapter holds with its `turn` (Tasks 22, 23), `run` its endless loop, and
//! `compose` the composition lemmas `turn`'s proof rests on, with `cost` T7's and T8's sums (SC-4, Task 23).
// The `ct::` tool attributes (labels read by ctmir; the RSA key checks of `load`) are in every build. Verus and the
// shipped config (.cargo/shipped.toml) enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build
// enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod backlog;
pub mod compose;
pub mod cost;
pub mod ended;
pub mod entry;
pub mod fair;
pub mod handler;
pub mod host;
pub mod io;
mod rfc9110;
pub mod requests;
pub mod server;
pub mod share;
pub mod sockaddr;
pub mod sys;
pub mod turns;
pub mod timers;
pub mod taken;
pub mod theorem;
pub mod units;
pub mod units_g;
pub mod wake;
pub mod wire;
pub mod work;

use quic::route::MAX_CONNS;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_told;
use vstd::prelude::*;

verus! {

/// How long a stopping server serves the connections it has, in µs, before it ends them: under the ten seconds container
/// runtimes wait between SIGTERM and SIGKILL.
pub const DRAIN: u64 = 5_000_000;

/// Where a run is: serving; stopping, with slots below `c` told; waiting for its connections to end; at the deadline
/// `until`, with slots below `c` ended.
pub enum Phase {
    Serve,
    Tell { c: u64, until: u64 },
    Drain { until: u64 },
    End { c: u64 },
}

/// What the phase says of the server.
pub open spec fn phase_ok(s: theorem::SpecServer, p: Phase) -> bool {
    match p {
        Phase::Serve => true,
        Phase::Tell { c, .. } => c <= MAX_CONNS && s.stop && told_below(s, c),
        Phase::Drain { .. } => s.stop && told_below(s, MAX_CONNS as u64),
        Phase::End { c } => c <= MAX_CONNS && s.stop && told_below(s, MAX_CONNS as u64) && ended_below(s, c),
    }
}

/// The steps of the stop (`Server::part`) taken by phase `p`.
pub open spec fn stop_steps(p: Phase) -> nat {
    match p {
        Phase::Serve => 0,
        Phase::Tell { c, .. } => c as nat,
        Phase::Drain { .. } => MAX_CONNS as nat,
        Phase::End { c } => MAX_CONNS as nat + c as nat,
    }
}

pub open spec fn told_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> qs_told(s.slots[d].q)
}

pub open spec fn ended_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> !theorem::conn_open(s.slots[d].q)
}

/// What the loop does after a turn in phase `p`: nothing until the operator asks for the stop, then one step of it. The
/// phase it leaves, `None` at the end of the run.
fn stop_step<'a, U: units::Units<'a>, I: io::Io>(s0: server::Server<'a, U>, p: Phase, io: &mut I) -> (r: (
    server::Server<'a, U>,
    Option<Phase>,
))
    requires
        phase_ok(s0.view(), p),
        p is Serve || old(io).asked(),
        theorem::server_ok(s0.hist(), s0.cfg_spec()),
        work::work_ok(s0.hist(), s0.parts(), s0.spent()),
        fair::run_at(s0.sched(), s0.view(), s0.next_spec()),
        fair::sched_real(s0.sched(), s0.view()),
        fair::backlog_served(s0.sched()),
        fair::socket_asked(s0.sched()),
        forall|c: ConnId| #[trigger] s0.view().slots.contains_key(c) ==> c < MAX_CONNS,
    ensures
        io::kept(*old(io), *final(io)),
        r.0.cfg_spec() == s0.cfg_spec(),
        server::carried(s0, *old(io)) ==> server::carried(r.0, *final(io)),
        r.1 matches Some(q) ==> phase_ok(r.0.view(), q) && (q is Serve || final(io).asked()) && r.0.parts() <= s0.parts()
            + stop_steps(q) - stop_steps(p),
        r.1 is None ==> {
            &&& theorem::all_ended(r.0.view())
            &&& final(io).asked()
            &&& theorem::server_ok(r.0.hist(), r.0.cfg_spec())
            &&& r.0.parts() == s0.parts() && stop_steps(p) <= 2 * MAX_CONNS
            &&& work::work_ok(r.0.hist(), r.0.parts(), r.0.spent())
            &&& fair::run_at(r.0.sched(), r.0.view(), r.0.next_spec())
            &&& fair::sched_real(r.0.sched(), r.0.view())
            &&& fair::backlog_served(r.0.sched())
            &&& fair::socket_asked(r.0.sched())
        },
{
    let mut s = s0;
    proof {
        reveal(theorem::told_kept);
    }
    let q = match p {
        Phase::Serve => if io.stopped() {
            let now = s.now();
            let until = if now < u64::MAX - DRAIN {
                now + DRAIN
            } else {
                now
            };
            s = server::Server::stop(s);
            io.wake_by(0);
            Phase::Tell { c: 0, until }
        } else {
            Phase::Serve
        },
        Phase::Tell { c, until } => if c < MAX_CONNS as u64 {
            s = server::Server::part(s, c, false, io);
            Phase::Tell { c: c + 1, until }
        } else if s.is_empty() {
            return (s, None);
        } else {
            io.wake_by(until);
            Phase::Drain { until }
        },
        Phase::Drain { until } => if s.is_empty() {
            return (s, None);
        } else if s.now() >= until {
            io.wake_by(0);
            Phase::End { c: 0 }
        } else {
            Phase::Drain { until }
        },
        Phase::End { c } => if c < MAX_CONNS as u64 {
            s = server::Server::part(s, c, true, io);
            Phase::End { c: c + 1 }
        } else {
            return (s, None);
        },
    };
    (s, Some(q))
}

/// The server's loop, verified (§5.2): a turn, then one step of the stop once the operator asked for it. Every client is
/// told (RFC 9114 §5.2), what it asked before that is served until `DRAIN` has passed, the connections left are ended with
/// H3_NO_ERROR, and the run ends: earlier when no connection is left. The caller closes the socket, so nothing answers
/// late packets and the closing states need not be waited out (RFC 9000 §10.2). A crate-root fn: E9 allows
/// `exec_allows_no_decreases_clause` on `shell::run` alone (ctmir::e9::attrs_ok).
#[verifier::exec_allows_no_decreases_clause]
pub fn run<'a, U: units::Units<'a>, I: io::Io>(s0: server::Server<'a, U>, io: &mut I) -> (r: server::Server<'a, U>)
    ensures
        io::kept(*old(io), *final(io)),
        r.cfg_spec() == s0.cfg_spec(),
        // the history lists every datagram that went through `io`, in order
        server::carried(s0, *old(io)) ==> server::carried(r, *final(io)),
        theorem::all_ended(r.view()),
        // the operator asked for the end
        final(io).asked(),
        theorem::server_ok(r.hist(), r.cfg_spec()),
        // the whole run's work, bounded by its history and the stop's two steps a slot
        r.parts() <= s0.parts() + 2 * MAX_CONNS,
        work::work_ok(r.hist(), r.parts(), r.spent()),
        // clause E6 over every turn since boot, the stop's asides among them
        fair::run_at(r.sched(), r.view(), r.next_spec()),
        fair::sched_real(r.sched(), r.view()),
        fair::backlog_served(r.sched()),
        fair::socket_asked(r.sched()),
{
    let mut s = s0;
    let mut p = Phase::Serve;
    loop
        invariant
            phase_ok(s.view(), p),
            io::kept(*old(io), *io),
            p is Serve || io.asked(),
            s.cfg_spec() == s0.cfg_spec(),
            s.parts() <= s0.parts() + stop_steps(p),
            server::carried(s0, *old(io)) ==> server::carried(s, *io),
    {
        s = server::Server::turn(s, io);
        proof {
            reveal(theorem::told_kept);
        }
        let (t, q) = stop_step(s, p, io);
        s = t;
        p = match q {
            Some(q) => q,
            None => return s,
        };
    }
}

} // verus!
