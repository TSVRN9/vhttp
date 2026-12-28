//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, `server` the requires-free `Server` the adapter holds with its `turn` (Tasks 22, 23), `run` its endless loop, and
//! `closes` T4's clause on what is sent after a close,
//! `compose` the composition lemmas `turn`'s proof rests on, with `cost` T7's and T8's sums (SC-4, Task 23).
// The `ct::` tool attributes (labels read by ctmir; the RSA key checks of `load`) are in every build. Verus and the
// shipped config (.cargo/shipped.toml) enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build
// enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod backlog;
pub mod handler;
pub mod host;
pub mod io;
pub mod server;
pub mod sockaddr;
pub mod sys;
pub mod turns;
pub mod timers;
pub mod units;
pub mod units_g;

pub use shellmodel::{amps, attributed, blind, blind_recv, blind_early, blind_first, blind_rest, came, challenged, closed_why, closes, compose, cost, crowd, dropped, ended, fair, flushed, fed, fed_once, tp_ids, story, strip, heard, heard_fold, heard_step, lives, outs, master, mem_ask, acked_run, decided, judged_run, firsts, lifted, named, causes, credit, id_nums, numbers, once, shut, slot_paths, token_table, tokens_room, id_table, answers, begun, unlucky, turn_lives, moves, assembly, master_proof, peak, phases, plain, sealed, spent, reads, requests, given, parted, goaway, resets, said, settled, share, taken, theorem, issued, waits, wake, wire, drawn, exact, h3_told, h3_run, owed, sourced, spoken, draws, recovered, ran, recs, pathed, woven, worn, wrote};
#[cfg(verus_keep_ghost)]
pub use shellmodel::{blind_gone, held_back, doomed, ruling, fated, held, home, home_wait, home_near, late, home_load, home_cc, home_end, home_fired, home_lasting, home_room, home_full, home_used, home_ack, home_log, home_run, home_unit, home_rtt, tally, home_tally, probed, home_probe, home_road, home_fits, home_held, home_frames, home_retires, home_streams, home_begun, home_reset, home_sent, came_when, home_idle, home_wake, home_new, home_early, home_crypto, home_over, home_replies, home_short, rest_held, rest_echo, home_pto, idled, gone, gone_first, gone_kept, gone_lift, gone_tied, gone_told, gone_took, gone_waited, open_until, slept, live_rx, settling, reaches, calm, since, received, left, whys, reason_ids, over, opens_here, met_run, stays, record, shut_owes, drain_told, soon, replies, aead_worn, aead_cause, first_ended, theirs, drained, key_early, gens, phase, why_run, open_sent, ends_on, frame_ends, judged, tls_judged, closed_h3, quiet_h3, uncut, closing_frame, grounds, reasons, early, asked_from, echo_from, echo_told, birthplace, heard_out, early_home, first_out, first_met, second_out, tokens_here, token_lives, reset_out, packets_left, resets_left, over_why, opened_from, excused, excused_run, heeds, blind_reads, first_read, timely, blind_timely, rested, client_reset, used, no_reply_lost, away, not_cut, waited_lives, cut_run, resting, roads};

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

/// The stop's steps on the server so far (`fair::asides`): the stop itself and one on each slot, twice.
pub open spec fn phase_asides(p: Phase) -> nat {
    match p {
        Phase::Serve => 0,
        Phase::Tell { c, .. } => 1 + c as nat,
        Phase::Drain { .. } => 1 + MAX_CONNS as nat,
        Phase::End { c } => 1 + MAX_CONNS as nat + c as nat,
    }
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

pub open spec fn told_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> qs_told(s.slots[d].q)
}

pub open spec fn ended_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> !theorem::conn_open(s.slots[d].q)
}

/// A turn keeps what the stop has come to.
proof fn lemma_phase_kept(a: theorem::SpecServer, b: theorem::SpecServer, p: Phase)
    requires
        phase_ok(a, p),
        theorem::told_kept(a, b),
    ensures
        phase_ok(b, p),
{
    reveal(theorem::told_kept);
}

/// The stop's step on slot `c` (`Server::part`) takes the phase one slot on.
#[verifier::spinoff_prover]
proof fn lemma_phase_part(a: theorem::SpecServer, b: theorem::SpecServer, c: u64, until: u64, end: bool)
    requires
        c < MAX_CONNS,
        phase_ok(a, if end { Phase::End { c } } else { Phase::Tell { c, until } }),
        theorem::told_kept(a, b) && b.stop,
        b.slots.contains_key(c) ==> qs_told(b.slots[c].q) && (end ==> !theorem::conn_open(b.slots[c].q)),
    ensures
        phase_ok(b, if end { Phase::End { c: (c + 1) as u64 } } else { Phase::Tell { c: (c + 1) as u64, until } }),
{
    reveal(theorem::told_kept);
}

/// After a turn no two asides are in a row, nor will be after one more.
proof fn lemma_turn_apart(r0: fair::Run, r1: fair::Run, due: bool)
    requires
        fair::run_step(r0, r1, due),
        fair::asides_apart(r0.ts),
    ensures
        fair::asides_apart(r1.ts),
        forall|r2: fair::Run| #[trigger] fair::run_aside(r1, r2) ==> fair::asides_apart(r2.ts),
{
    fair::lemma_asides_apart(r0, r1, r1, due);
    assert forall|r2: fair::Run| #[trigger] fair::run_aside(r1, r2) implies fair::asides_apart(r2.ts) by {
        fair::lemma_asides_apart(r0, r1, r2, due);
    }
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
        // clause E6 over every turn since boot, the stop's asides among them
        fair::run_at(r.sched(), r.view(), r.next_spec()),
        fair::sched_real(r.sched(), r.view()),
        fair::backlog_served(r.sched()),
        // clause E5: a connection that has ended is dropped
        dropped::ended_dropped(r.sched()),
        fair::socket_asked(r.sched()),
        fair::asides_apart(s0.sched().ts) ==> fair::asides_apart(r.sched().ts),
        fair::asides(s0.sched().ts) == 0 ==> fair::asides_few(r.sched().ts),
        // its schedule is the one of its account
        fair::woven(r.sched(), r.story().run, r.story().units),
        story::accounted_by(r.hist(), r.cfg_spec(), r.story()) && r.story().run.last() == r.view(),
        // the master statement of all it did since it booted, but for what `assembly::unproved` names
        fair::asides(s0.sched().ts) == 0 && assembly::unproved(r.sched(), r.hist(), r.cfg_spec(), r.story()) ==> master::master(
            r.hist(),
            r.cfg_spec(),
            r.story().whole(),
            r.res(),
        ),
{
    let mut s = s0;
    let mut p = Phase::Serve;
    loop
        invariant
            phase_ok(s.view(), p),
            io::kept(*old(io), *io),
            p is Serve || io.asked(),
            s.cfg_spec() == s0.cfg_spec(),
            server::carried(s0, *old(io)) ==> server::carried(s, *io),
            fair::asides_apart(s0.sched().ts) ==> fair::asides_apart(s.sched().ts),
            fair::asides(s.sched().ts) <= fair::asides(s0.sched().ts) + phase_asides(p),
    {
        let ghost v0 = s.view();
        let ghost r0 = s.sched();
        s = server::Server::turn(s, io);
        let ghost r1 = s.sched();
        proof {
            lemma_phase_kept(v0, s.view(), p);
            fair::lemma_asides_push(r0, r1, units::timer_due(v0, s.now_spec()));
            if fair::asides_apart(s0.sched().ts) {
                lemma_turn_apart(r0, r1, units::timer_due(v0, s.now_spec()));
            }
        }
        let ghost v1 = s.view();
        p = match p {
            Phase::Serve => if io.stopped() {
                let now = s.now();
                let until = if now < u64::MAX - DRAIN {
                    now + DRAIN
                } else {
                    now
                };
                s = server::Server::stop(s);
                proof {
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                io.wake_by(0);
                Phase::Tell { c: 0, until }
            } else {
                Phase::Serve
            },
            Phase::Tell { c, until } => if c < MAX_CONNS as u64 {
                s = server::Server::part(s, c, false, io);
                proof {
                    lemma_phase_part(v1, s.view(), c, until, false);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::Tell { c: c + 1, until }
            } else if s.is_empty() {
                s.one_run();
                return s;
            } else {
                io.wake_by(until);
                Phase::Drain { until }
            },
            Phase::Drain { until } => if s.is_empty() {
                s.one_run();
                return s;
            } else if s.now() >= until {
                io.wake_by(0);
                Phase::End { c: 0 }
            } else {
                Phase::Drain { until }
            },
            Phase::End { c } => if c < MAX_CONNS as u64 {
                s = server::Server::part(s, c, true, io);
                proof {
                    lemma_phase_part(v1, s.view(), c, 0, true);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::End { c: c + 1 }
            } else {
                s.one_run();
                return s;
            },
        };
    }
}

} // verus!
