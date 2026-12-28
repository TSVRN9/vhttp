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
pub mod amps;
pub mod attributed;
pub mod backlog;
pub mod blind;
#[cfg(verus_keep_ghost)]
pub mod blind_gone;
pub mod blind_recv;
pub mod blind_early;
pub mod blind_first;
pub mod blind_rest;
pub mod came;
pub mod challenged;
pub mod closed_why;
pub mod closes;
pub mod compose;
pub mod cost;
pub mod critic;
pub mod crowd;
pub mod dropped;
pub mod ended;
pub mod fair;
pub mod flushed;
pub mod handler;
pub mod fed;
pub mod fed_once;
pub mod tp_ids;
pub mod story;
pub mod strip;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod held_back;
pub mod heard;
pub mod heard_fold;
pub mod heard_step;
pub mod host;
pub mod io;
pub mod lives;
pub mod outs;
pub mod master;
pub mod mem_ask;
pub mod acked_run;
pub mod decided;
#[cfg(verus_keep_ghost)]
pub mod doomed;
#[cfg(verus_keep_ghost)]
pub mod ruling;
#[cfg(verus_keep_ghost)]
pub mod fated;
pub mod judged_run;
#[cfg(verus_keep_ghost)]
pub mod held;
#[cfg(verus_keep_ghost)]
pub mod home;
#[cfg(verus_keep_ghost)]
pub mod home_wait;
#[cfg(verus_keep_ghost)]
pub mod home_near;
#[cfg(verus_keep_ghost)]
pub mod late;
#[cfg(verus_keep_ghost)]
pub mod home_load;
#[cfg(verus_keep_ghost)]
pub mod home_cc;
#[cfg(verus_keep_ghost)]
pub mod home_end;
#[cfg(verus_keep_ghost)]
pub mod home_fired;
#[cfg(verus_keep_ghost)]
pub mod home_lasting;
#[cfg(verus_keep_ghost)]
pub mod home_room;
#[cfg(verus_keep_ghost)]
pub mod home_full;
#[cfg(verus_keep_ghost)]
pub mod home_used;
#[cfg(verus_keep_ghost)]
pub mod home_ack;
#[cfg(verus_keep_ghost)]
pub mod home_log;
#[cfg(verus_keep_ghost)]
pub mod home_run;
#[cfg(verus_keep_ghost)]
pub mod home_unit;
#[cfg(verus_keep_ghost)]
pub mod home_rtt;
#[cfg(verus_keep_ghost)]
pub mod tally;
#[cfg(verus_keep_ghost)]
pub mod home_tally;
#[cfg(verus_keep_ghost)]
pub mod probed;
#[cfg(verus_keep_ghost)]
pub mod home_probe;
#[cfg(verus_keep_ghost)]
pub mod home_road;
#[cfg(verus_keep_ghost)]
pub mod home_fits;
#[cfg(verus_keep_ghost)]
pub mod home_held;
#[cfg(verus_keep_ghost)]
pub mod home_frames;
#[cfg(verus_keep_ghost)]
pub mod home_retires;
#[cfg(verus_keep_ghost)]
pub mod home_streams;
#[cfg(verus_keep_ghost)]
pub mod home_begun;
#[cfg(verus_keep_ghost)]
pub mod home_reset;
#[cfg(verus_keep_ghost)]
pub mod home_sent;
#[cfg(verus_keep_ghost)]
pub mod came_when;
#[cfg(verus_keep_ghost)]
pub mod home_idle;
#[cfg(verus_keep_ghost)]
pub mod home_wake;
#[cfg(verus_keep_ghost)]
pub mod home_new;
#[cfg(verus_keep_ghost)]
pub mod home_early;
#[cfg(verus_keep_ghost)]
pub mod home_crypto;
#[cfg(verus_keep_ghost)]
pub mod home_over;
#[cfg(verus_keep_ghost)]
pub mod home_replies;
#[cfg(verus_keep_ghost)]
pub mod home_short;
#[cfg(verus_keep_ghost)]
pub mod rest_held;
#[cfg(verus_keep_ghost)]
pub mod rest_echo;
#[cfg(verus_keep_ghost)]
pub mod home_pto;
#[cfg(verus_keep_ghost)]
pub mod idled;
#[cfg(verus_keep_ghost)]
pub mod gone;
#[cfg(verus_keep_ghost)]
pub mod gone_first;
#[cfg(verus_keep_ghost)]
pub mod gone_kept;
#[cfg(verus_keep_ghost)]
pub mod gone_lift;
#[cfg(verus_keep_ghost)]
pub mod gone_tied;
#[cfg(verus_keep_ghost)]
pub mod gone_told;
#[cfg(verus_keep_ghost)]
pub mod gone_took;
#[cfg(verus_keep_ghost)]
pub mod gone_waited;
#[cfg(verus_keep_ghost)]
pub mod open_until;
#[cfg(verus_keep_ghost)]
pub mod slept;
#[cfg(verus_keep_ghost)]
pub mod slow;
#[cfg(verus_keep_ghost)]
pub mod live_rx;
#[cfg(verus_keep_ghost)]
pub mod settling;
pub mod firsts;
#[cfg(verus_keep_ghost)]
pub mod reaches;
#[cfg(verus_keep_ghost)]
pub mod calm;
#[cfg(verus_keep_ghost)]
pub mod since;
#[cfg(verus_keep_ghost)]
pub mod received;
#[cfg(verus_keep_ghost)]
pub mod left;
#[cfg(verus_keep_ghost)]
pub mod whys;
#[cfg(verus_keep_ghost)]
pub mod reason_ids;
#[cfg(verus_keep_ghost)]
pub mod over;
pub mod lifted;
pub mod named;
pub mod causes;
pub mod credit;
pub mod id_nums;
pub mod numbers;
pub mod once;
#[cfg(verus_keep_ghost)]
pub mod opens_here;
#[cfg(verus_keep_ghost)]
pub mod met_run;
#[cfg(verus_keep_ghost)]
pub mod stays;
#[cfg(verus_keep_ghost)]
pub mod record;
pub mod shut;
pub mod slot_paths;
pub mod token_table;
pub mod tokens_room;
pub mod id_table;
pub mod answers;
pub mod begun;
pub mod unlucky;
pub mod turn_lives;
pub mod moves;
pub mod assembly;
#[cfg(verus_keep_ghost)]
pub mod shut_owes;
#[cfg(verus_keep_ghost)]
pub mod drain_told;
#[cfg(verus_keep_ghost)]
pub mod soon;
#[cfg(verus_keep_ghost)]
pub mod replies;
pub mod master_proof;
pub mod peak;
pub mod phases;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod aead_worn;
#[cfg(verus_keep_ghost)]
pub mod aead_cause;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_ended;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod theirs;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod drained;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod key_early;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gens;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod phase;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod why_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod open_sent;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod ends_on;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod frame_ends;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod judged;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod tls_judged;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closed_h3;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod quiet_h3;
#[cfg(verus_keep_ghost)]
pub mod uncut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closing_frame;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod grounds;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod reasons;
pub mod plain;
pub mod sealed;
pub mod spent;
mod rfc9110;
pub mod reads;
pub mod requests;
pub mod given;
pub mod parted;
#[cfg(verus_keep_ghost)]
pub mod early;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod asked_from;
#[cfg(verus_keep_ghost)]
pub mod echo_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod echo_told;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod birthplace;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod heard_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod early_home;
#[cfg(verus_keep_ghost)]
pub mod first_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_met;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod second_pass;
#[cfg(verus_keep_ghost)]
pub mod second_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod tokens_here;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod token_lives;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod reset_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod packets_left;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod resets_left;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod over_why;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod opened_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod excused;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod excused_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod heeds;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_reads;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_read;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod timely;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod hushed;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod served;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_timely;
#[cfg(verus_keep_ghost)]
pub mod rested;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod client_reset;
pub mod goaway;
pub mod resets;
pub mod said;
pub mod server;
pub mod settled;
pub mod share;
pub mod sockaddr;
pub mod sys;
pub mod turns;
pub mod timers;
pub mod taken;
pub mod theorem;
pub mod issued;
pub mod units;
pub mod units_g;
pub mod waits;
pub mod wake;
pub mod wire;
pub mod drawn;
pub mod exact;
pub mod h3_told;
pub mod h3_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod used;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod no_reply_lost;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod away;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod not_cut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod waited_lives;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod cut_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod resting;
pub mod owed;
pub mod sourced;
pub mod spoken;
pub mod draws;
pub mod recovered;
pub mod ran;
pub mod recs;
pub mod pathed;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod roads;
pub mod woven;
pub mod worn;
pub mod wrote;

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

/// What the phase says of the clock reads since the request to stop (`master::stop_told`, `master::stop_ends`), of a server
/// that had not been asked when `run` began. From the end of the telling on, `mark` is a view of the run at which every
/// client was told.
#[verifier::opaque]
pub open spec fn phase_timed(h: Seq<theorem::Ev>, run: Seq<theorem::SpecServer>, p: Phase, mark: int) -> bool {
    let late = master::reads_after_stop(h, master::drain_most());
    &&& p is Serve ==> master::asked_at(h) is None
    &&& !(p is Serve) ==> master::asked_at(h) is Some
    &&& match p {
        Phase::Serve => true,
        Phase::Tell { c, until } => until <= master::asked_at(h)->0 + master::drain_most() && master::reads_after_stop(h, 0) <= 2 * c,
        Phase::Drain { until } => until <= master::asked_at(h)->0 + master::drain_most() && late <= 2 * MAX_CONNS + 1 && served::marked(run, mark),
        Phase::End { c } => late <= 2 * MAX_CONNS + 2 + 2 * c && served::marked(run, mark),
    }
}

/// ... and after a turn in that phase, one read further on.
#[verifier::opaque]
pub open spec fn turn_timed(h: Seq<theorem::Ev>, run: Seq<theorem::SpecServer>, p: Phase, mark: int) -> bool {
    let late = master::reads_after_stop(h, master::drain_most());
    &&& p is Serve ==> master::asked_at(h) is None
    &&& !(p is Serve) ==> master::asked_at(h) is Some
    &&& match p {
        Phase::Serve => true,
        Phase::Tell { c, until } => until <= master::asked_at(h)->0 + master::drain_most() && master::reads_after_stop(h, 0) <= 2 * c + 1 && (c
            == MAX_CONNS ==> served::marked(run, mark)),
        Phase::Drain { until } => until <= master::asked_at(h)->0 + master::drain_most() && late <= 2 * MAX_CONNS + 2 && (master::clock_at_end(h)
            < until ==> late <= 2 * MAX_CONNS + 1) && served::marked(run, mark),
        Phase::End { c } => late <= 2 * MAX_CONNS + 3 + 2 * c && served::marked(run, mark),
    }
}

/// A turn or a step of the stop keeps the mark: the account goes on.
proof fn lemma_mark_kept(a: story::Story, b: story::Story, mark: int)
    requires
        story::goes_on(a, b),
        served::marked(a.run, mark),
    ensures
        served::marked(b.run, mark),
{
    reveal(story::goes_on);
}

/// Once every slot is below the telling, the view is the mark.
proof fn lemma_timed_mark(run: Seq<theorem::SpecServer>, v: theorem::SpecServer, p: Phase, mark: int)
    requires
        phase_timed(v.hist, run, p, mark),
        phase_ok(v, p),
        p matches Phase::Tell { c, .. } && c == MAX_CONNS,
        run.len() > 0 && run.last() == v,
        forall|c: ConnId| #[trigger] v.slots.contains_key(c) ==> c < MAX_CONNS,
    ensures
        served::marked(run, run.len() - 1),
{
    reveal(phase_timed);
    assert(served::told_all(v)) by {
        assert forall|c: ConnId| #[trigger] v.slots.contains_key(c) implies qs_told(v.slots[c].q) by {}
    }
}

proof fn lemma_timed_turn(h0: Seq<theorem::Ev>, h1: Seq<theorem::Ev>, run0: Seq<theorem::SpecServer>, run1: Seq<theorem::SpecServer>, p: Phase, mark: int, last: u64)
    requires
        phase_timed(h0, run0, p, mark) || (p matches Phase::Tell { c, .. } && c == MAX_CONNS && phase_timed(h0, run0, p, mark)),
        theorem::turn_events_ok(h0, h1, last),
        served::marked(run0, mark) ==> served::marked(run1, mark),
        p matches Phase::Tell { c, .. } ==> c <= MAX_CONNS && (c == MAX_CONNS ==> served::marked(run0, mark)),
    ensures
        turn_timed(h1, run1, p, mark),
{
    reveal(phase_timed);
    reveal(turn_timed);
    served::lemma_turn_reads(h0, h1, last, 0);
    served::lemma_turn_reads(h0, h1, last, master::drain_most());
}

proof fn lemma_timed_stop(h: Seq<theorem::Ev>, run: Seq<theorem::SpecServer>, run2: Seq<theorem::SpecServer>, mark: int, until: u64)
    requires
        turn_timed(h, run, Phase::Serve, mark),
        until <= master::clock_at_end(h) + DRAIN,
    ensures
        phase_timed(h.push(theorem::Ev::Stop), run2, Phase::Tell { c: 0, until }, mark),
{
    reveal(phase_timed);
    reveal(turn_timed);
    served::lemma_stop_reads(h, 0);
}

proof fn lemma_timed_part(h1: Seq<theorem::Ev>, h2: Seq<theorem::Ev>, run1: Seq<theorem::SpecServer>, run2: Seq<theorem::SpecServer>, p: Phase, mark: int, last: u64)
    requires
        turn_timed(h1, run1, p, mark),
        h2 == h1 || theorem::turn_events_ok(h1, h2, last),
        served::marked(run1, mark) ==> served::marked(run2, mark),
        (p matches Phase::Tell { c, .. } && c < MAX_CONNS) || (p matches Phase::End { c } && c < MAX_CONNS),
    ensures
        p matches Phase::Tell { c, until } ==> phase_timed(h2, run2, Phase::Tell { c: (c + 1) as u64, until }, mark),
        p matches Phase::End { c } ==> phase_timed(h2, run2, Phase::End { c: (c + 1) as u64 }, mark),
{
    reveal(phase_timed);
    reveal(turn_timed);
    if h2 != h1 {
        served::lemma_turn_reads(h1, h2, last, 0);
        served::lemma_turn_reads(h1, h2, last, master::drain_most());
    }
}

/// The stop's phases that only move on.
proof fn lemma_timed_on(h: Seq<theorem::Ev>, run: Seq<theorem::SpecServer>, p: Phase, q: Phase, mark: int)
    requires
        turn_timed(h, run, p, mark),
        ({
            ||| p is Serve && q is Serve
            ||| p matches Phase::Tell { c, until } && c == MAX_CONNS && q == (Phase::Drain { until })
            ||| p matches Phase::Drain { until } && q == p && master::clock_at_end(h) < until
            ||| p is Drain && q == (Phase::End { c: 0 })
        }),
    ensures
        phase_timed(h, run, q, mark),
{
    reveal(phase_timed);
    reveal(turn_timed);
    served::lemma_reads_take(h, h.len() as int, master::drain_most());
}

/// Where `run` returns, the mark stands and the reads are few.
proof fn lemma_timed_end(h: Seq<theorem::Ev>, run: Seq<theorem::SpecServer>, p: Phase, mark: int)
    requires
        turn_timed(h, run, p, mark),
        (p matches Phase::Tell { c, .. } && c == MAX_CONNS) || p is Drain || (p matches Phase::End { c } && c == MAX_CONNS),
    ensures
        served::marked(run, mark),
        master::reads_after_stop(h, master::drain_most()) <= 4 * MAX_CONNS + 3,
{
    reveal(turn_timed);
    served::lemma_reads_take(h, h.len() as int, master::drain_most());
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

/// What `run` says of its stop where it returns, by the view it marked.
proof fn lemma_stopped_in_time(h: Seq<theorem::Ev>, cfg: theorem::SpecConfig, y: story::Story, mark: int)
    requires
        story::accounted_by(h, cfg, y),
        served::marked(y.run, mark),
        master::reads_after_stop(h, master::drain_most()) <= 4 * MAX_CONNS + 3,
    ensures
        served::stop_served(y.run),
        master::stop_ends(h),
{
    assert(theorem::server_ok_run(h, cfg, y.run, y.units) && theorem::run_ok(h, cfg, y.run, y.units)) by {
        reveal(story::accounted_by);
    }
    served::lemma_marked_served(h, cfg, y.run, y.units, mark);
}

/// The server's loop, verified (§5.2): a turn, then one step of the stop once the operator asked for it. Every client is
/// told (RFC 9114 §5.2), what it asked before that is served until `DRAIN` has passed, the connections left are ended with
/// H3_NO_ERROR, and the run ends: earlier when no connection is left. The caller closes the socket, so nothing answers
/// late packets and the closing states need not be waited out (RFC 9000 §10.2). A crate-root fn: E9 allows
/// `exec_allows_no_decreases_clause` on `shell::run` alone (ctmir::e9::attrs_ok).
#[verifier::exec_allows_no_decreases_clause]
#[verifier::spinoff_prover]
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
        // every client of a server not asked before was told in time, and the run came to an end in time (RFC 9114 §5.2)
        fair::asides(s0.sched().ts) == 0 ==> served::stop_served(r.story().run) && master::stop_ends(r.hist()),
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
    let ghost fresh = fair::asides(s0.sched().ts) == 0;
    let ghost mut mark: int = 0;
    s.one_run();
    proof {
        reveal(phase_timed);
    }
    loop
        invariant
            fresh == (fair::asides(s0.sched().ts) == 0),
            fresh ==> phase_timed(s.hist(), s.story().run, p, mark),
            s.story().run.len() > 0 && s.story().run.last() == s.view(),
            master::clock_at_end(s.hist()) == s.now_spec() as nat,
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
        let ghost h0 = s.hist();
        let ghost n0 = s.now_spec();
        let ghost y0 = s.story();
        s.one_run();
        proof {
            // every client is told here: the mark
            if fresh && p is Tell && p->Tell_c == MAX_CONNS {
                lemma_timed_mark(y0.run, v0, p, mark);
                mark = y0.run.len() - 1;
                reveal(phase_timed);
            }
        }
        s = server::Server::turn(s, io);
        s.one_run();
        let ghost h1 = s.hist();
        let ghost y1 = s.story();
        proof {
            if fresh {
                if served::marked(y0.run, mark) {
                    lemma_mark_kept(y0, y1, mark);
                }
                lemma_timed_turn(h0, h1, y0.run, y1.run, p, mark, n0);
            }
        }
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
                s.one_run();
                proof {
                    fair::lemma_asides_push(r1, s.sched(), false);
                    if fresh {
                        assert(s.hist() == h1.push(theorem::Ev::Stop));
                        lemma_timed_stop(h1, y1.run, s.story().run, mark, until);
                    }
                }
                io.wake_by(0);
                Phase::Tell { c: 0, until }
            } else {
                proof {
                    if fresh {
                        lemma_timed_on(h1, y1.run, p, p, mark);
                    }
                }
                Phase::Serve
            },
            Phase::Tell { c, until } => if c < MAX_CONNS as u64 {
                let ghost n1 = s.now_spec();
                s = server::Server::part(s, c, false, io);
                s.one_run();
                proof {
                    if fresh {
                        if served::marked(y1.run, mark) {
                            lemma_mark_kept(y1, s.story(), mark);
                        }
                        lemma_timed_part(h1, s.hist(), y1.run, s.story().run, p, mark, n1);
                    }
                    lemma_phase_part(v1, s.view(), c, until, false);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::Tell { c: c + 1, until }
            } else if s.is_empty() {
                s.one_run();
                proof {
                    if fresh {
                        lemma_timed_end(h1, y1.run, p, mark);
                        assert(s.hist() == h1);
                        lemma_stopped_in_time(s.hist(), s.cfg_spec(), s.story(), mark);
                    }
                }
                return s;
            } else {
                io.wake_by(until);
                proof {
                    if fresh {
                        lemma_timed_on(h1, y1.run, p, Phase::Drain { until }, mark);
                    }
                }
                Phase::Drain { until }
            },
            Phase::Drain { until } => if s.is_empty() {
                s.one_run();
                proof {
                    if fresh {
                        lemma_timed_end(h1, y1.run, p, mark);
                        assert(s.hist() == h1);
                        lemma_stopped_in_time(s.hist(), s.cfg_spec(), s.story(), mark);
                    }
                }
                return s;
            } else if s.now() >= until {
                io.wake_by(0);
                proof {
                    if fresh {
                        lemma_timed_on(h1, y1.run, p, Phase::End { c: 0 }, mark);
                    }
                }
                Phase::End { c: 0 }
            } else {
                proof {
                    if fresh {
                        lemma_timed_on(h1, y1.run, p, p, mark);
                    }
                }
                Phase::Drain { until }
            },
            Phase::End { c } => if c < MAX_CONNS as u64 {
                let ghost n1 = s.now_spec();
                s = server::Server::part(s, c, true, io);
                s.one_run();
                proof {
                    if fresh {
                        if served::marked(y1.run, mark) {
                            lemma_mark_kept(y1, s.story(), mark);
                        }
                        lemma_timed_part(h1, s.hist(), y1.run, s.story().run, p, mark, n1);
                    }
                    lemma_phase_part(v1, s.view(), c, 0, true);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::End { c: c + 1 }
            } else {
                s.one_run();
                proof {
                    if fresh {
                        lemma_timed_end(h1, y1.run, p, mark);
                        assert(s.hist() == h1);
                        lemma_stopped_in_time(s.hist(), s.cfg_spec(), s.story(), mark);
                    }
                }
                return s;
            },
        };
    }
}

} // verus!
