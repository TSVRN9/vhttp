//! **The master theorem while the server runs.** `host::program`'s postcondition speaks of a process that ended. A server that never ends, or
//! is killed, has none; so what is said here is a `requires` of the two calls every turn goes through (`turns::Turns::wait_on_course`,
//! `turns::Turns::send_underway`): whoever makes the call has proved it of every call made before.
//! - `on_course`: every call so far, with its results, is what a history lists that the master statement holds of. It is so at every wait.
//! - `underway`: the calls up to the end of the last turn are, and those since are the turn's in progress: at most one datagram taken, one
//!   clock read, one draw, and few datagrams sent. It is so at every datagram sent.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::assembly::mastered;
#[cfg(verus_keep_ghost)]
use crate::compose::{explained, lemma_stop_asked};
#[cfg(verus_keep_ghost)]
use crate::dropped::ended_dropped;
#[cfg(verus_keep_ghost)]
use crate::fair::{asides_apart, asides_few, asks_of, backlog_served, just_booted, placed, prefix_of, run_at, run_in, sched_real, socket_asked, woven, Run};
#[cfg(verus_keep_ghost)]
use crate::host::{lemma_turns_fair, master_ended, master_of, mastered_by, turns_fair, turns_of, Began};
#[cfg(verus_keep_ghost)]
use crate::master::Res;
#[cfg(verus_keep_ghost)]
use crate::order::Did;
#[cfg(verus_keep_ghost)]
use crate::story::{accounted_by, Story};
#[cfg(verus_keep_ghost)]
use crate::sys::Call;
#[cfg(verus_keep_ghost)]
use crate::taken::{datagrams_ok, lemma_datagrams};
#[cfg(verus_keep_ghost)]
use crate::theorem::{all_ended, server_ok, server_ok_run, Ev, SpecConfig, SpecServer, Unit};
#[cfg(verus_keep_ghost)]
use crate::wire::*;
#[cfg(verus_keep_ghost)]
use loader::load::config_of;
#[cfg(verus_keep_ghost)]
use quic::conn::MAX_POLL_DGRAMS;

verus! {

/// What a process that began with `b` gave and took through its calls, `s`, is what history `h` lists, in order (`tallies`), with `w` received
/// and not yet in it; and `h` is one the server theorem and the master statement hold of, for the configuration the loader took
/// and the transport parameters the server is shipped with.
pub open spec fn course_of(b: Began, s: Seen, h: Seq<Ev>, cfg: SpecConfig, w: Seq<Came>) -> bool {
    &&& b.loaded
    &&& config_of(b.argv, b.files) matches Some(c) && cfg.chains == c.chains
    &&& cfg.params@ == crate::tp_ids::shipped_tp()
    &&& server_ok(h, cfg) && datagrams_ok(h, cfg)
    &&& tallies(s, h, w) && w.len() <= 1
    &&& turns_fair(s.asks, h, cfg)
    &&& mastered_by(s.asks, h, cfg)
}

/// Some history is that of all that was done so far.
#[verifier::opaque]
pub open spec fn on_course(b: Began, s: Seen) -> bool {
    exists|h: Seq<Ev>, cfg: SpecConfig, w: Seq<Came>| #[trigger] course_of(b, s, h, cfg, w)
}

/// What a turn has done before it reads its clock: the operator's stop, a datagram, both in that order, or nothing.
pub open spec fn asked_first(p: Seq<Did>) -> bool {
    &&& p.len() <= 2
    &&& p.len() == 1 ==> p[0] is Told || p[0] is Came
    &&& p.len() == 2 ==> p[0] is Told && p[1] is Came
}

/// From `a` to `b` the socket was asked at most once: `p` is what that gave.
pub open spec fn one_ask(a: Seen, b: Seen, p: Seq<Did>) -> bool {
    asked_first(p) && b.acts == a.acts + p && a.asks.len() <= b.asks.len() <= a.asks.len() + 1
}

/// From `a` to `b` is the front of one turn, past its draw: at most one ask of the socket, one clock read, one draw, then datagrams sent.
pub open spec fn turn_front(a: Seen, b: Seen, p: Seq<Did>, read: u64, drew: Seq<u8>, out: Seq<Went>) -> bool {
    &&& asked_first(p)
    &&& b.acts == a.acts + p + seq![Did::Read(read), Did::Drew(drew)] + wents(out)
    &&& a.asks.len() <= b.asks.len() <= a.asks.len() + 1
}

/// The server was on course at the end of the last turn, and since then `n` datagrams at most were sent, by the turn in progress.
#[verifier::opaque]
pub open spec fn underway(b: Began, s: Seen, n: nat) -> bool {
    exists|a: Seen, p: Seq<Did>, read: u64, drew: Seq<u8>, out: Seq<Went>|
        on_course(b, a) && #[trigger] turn_front(a, s, p, read, drew, out) && out.len() <= n
}

/// The most datagrams a turn sends: its two transmits and one answer to a datagram of no connection.
pub open spec fn most_sent() -> nat {
    (2 * MAX_POLL_DGRAMS + 1) as nat
}

/// The calls before a wait but for the clock read that turns its deadline into its limit (`wire::reads`).
pub open spec fn before_wait(l: Seq<Call>, timeout: Option<(i64, i64)>) -> Seq<Call> {
    if timeout is Some && l.len() > 0 && l.last() is Clock {
        l.drop_last()
    } else {
        l
    }
}

/// The turn's front, once its clock is read and its bytes are drawn.
pub proof fn lemma_underway_new(b: Began, a: Seen, m: Seen, s: Seen, p: Seq<Did>, read: u64, drew: Seq<u8>)
    requires
        on_course(b, a),
        one_ask(a, m, p),
        s == m.read(read).drew(drew),
    ensures
        underway(b, s, 0),
{
    reveal(underway);
    let none = Seq::<Went>::empty();
    assert(s.acts =~= a.acts + p + seq![Did::Read(read), Did::Drew(drew)] + wents(none));
    assert(turn_front(a, s, p, read, drew, none));
}

/// More datagrams sent.
pub proof fn lemma_underway_sent(b: Began, s: Seen, z: Seen, n: nat, k: nat)
    requires
        underway(b, s, n),
        z.only_sent(s),
        z.sent.len() <= s.sent.len() + k,
    ensures
        underway(b, z, n + k),
{
    reveal(underway);
    let (a, p, read, drew, out) = choose|a: Seen, p: Seq<Did>, read: u64, drew: Seq<u8>, out: Seq<Went>|
        on_course(b, a) && #[trigger] turn_front(a, s, p, read, drew, out) && out.len() <= n;
    let more = z.sent.skip(s.sent.len() as int);
    assert(wents(out + more) =~= wents(out) + wents(more));
    assert(z.acts =~= a.acts + p + seq![Did::Read(read), Did::Drew(drew)] + wents(out + more));
    assert(turn_front(a, z, p, read, drew, out + more));
}

/// A looser count.
pub proof fn lemma_underway_up(b: Began, s: Seen, n: nat, m: nat)
    requires
        underway(b, s, n),
        n <= m,
    ensures
        underway(b, s, m),
{
    lemma_only_none(s);
    lemma_underway_sent(b, s, s, n, (m - n) as nat);
}

/// What the server knows of itself between turns (`Server::turn`'s ensures) and of its `Io` (`server::carried`), as `on_course`.
pub proof fn lemma_course(b: Began, s: Seen, r: Run, v: SpecServer, next: bool, y: Story, x: Res, w: Seq<Came>)
    requires
        b.loaded,
        config_of(b.argv, b.files) matches Some(c) && v.cfg.chains == c.chains,
        v.cfg.params@ == crate::tp_ids::shipped_tp(),
        server_ok(v.hist, v.cfg),
        tallies(s, v.hist, w) && w.len() <= 1,
        run_at(r, v, next) && sched_real(r, v) && placed(r) && asks_of(r.ts) == s.asks,
        backlog_served(r) && ended_dropped(r) && socket_asked(r) && asides_apart(r.ts) && asides_few(r.ts),
        accounted_by(v.hist, v.cfg, y) && y.run.last() == v && woven(r, y.run, y.units),
        mastered(r, v.hist, v.cfg, y, x),
    ensures
        course_of(b, s, v.hist, v.cfg, w),
        master_of(r, next, y, x, s.asks, v.hist, v.cfg),
        on_course(b, s),
{
    lemma_turns_fair(s.asks, r, v, next);
    lemma_datagrams(v.hist, v.cfg);
    assert(y.run.len() > 0) by {
        reveal(accounted_by);
    }
    assert(master_of(r, next, y, x, s.asks, v.hist, v.cfg));
    reveal(on_course);
    assert(course_of(b, s, v.hist, v.cfg, w));
}

/// A history with a draw has a pool.
proof fn lemma_pool_there(h: Seq<Ev>, i: int)
    requires
        0 <= i < h.len(),
        h[i] is Rand,
    ensures
        pools_of(h).len() > 0,
    decreases h.len(),
{
    reveal(pools_of);
    if i < h.len() - 1 {
        assert(h.drop_last()[i] == h[i]);
        lemma_pool_there(h.drop_last(), i);
    }
}

/// A server that waits for its clients though it never drew the bytes its keys are made of: it need not end for this to be refused.
pub proof fn lemma_undrawn_rejects(b: Began, s: Seen)
    requires
        s.pools.len() == 0,
    ensures
        !on_course(b, s),
{
    if on_course(b, s) {
        reveal(on_course);
        let (h, cfg, w) = choose|h: Seq<Ev>, cfg: SpecConfig, w: Seq<Came>| #[trigger] course_of(b, s, h, cfg, w);
        let (r, next, run, units) = choose|r: Run, next: bool, run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] turns_of(r, next, run, units, s.asks, h, cfg);
        let v = r.views[0].hist;
        assert(v.len() == 3 && v[2] is Rand && prefix_of(v, h)) by {
            reveal(run_at);
            reveal(just_booted);
            reveal(run_in);
        }
        assert(h.take(v.len() as int)[2] == h[2]);
        lemma_pool_there(h, 2);
        reveal(tallies);
    }
}

/// A server that ends though its history has no stop: the operator's signal alone, seen by a wait before it, ends one (`order::follows`).
pub proof fn lemma_unstopped_rejects(l: Seq<Ask>, h: Seq<Ev>, cfg: SpecConfig)
    requires
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Stop),
    ensures
        !master_ended(l, h, cfg),
{
    if master_ended(l, h, cfg) {
        let (r, next, y, x) = choose|r: Run, next: bool, y: Story, x: Res| #[trigger] master_of(r, next, y, x, l, h, cfg) && all_ended(y.run.last());
        let v = y.run.last();
        assert(server_ok_run(h, cfg, y.run, y.units)) by {
            reveal(accounted_by);
        }
        assert(v.hist == h && v.cfg == cfg) by {
            crate::compose::lemma_run_cfg(h, cfg, y.run, y.units, y.run.len() - 1);
        }
        assert(explained(v, y.run, y.units)) by {
            reveal(explained);
        }
        lemma_stop_asked(v, y.run, y.units);
    }
}

/// An answer that went out before the server had received anything is no turn's: a server that has just booted cannot be `underway` to it with
/// no clock read since.
pub proof fn lemma_turn_front_rejects(a: Seen, x: Went, p: Seq<Did>, read: u64, drew: Seq<u8>, out: Seq<Went>)
    ensures
        !turn_front(a, a.went(x), p, read, drew, out),
{
    if turn_front(a, a.went(x), p, read, drew, out) {
        assert(a.went(x).acts.len() == a.acts.len() + 1);
    }
}

/// Two clock reads since the last turn's end are none's: no turn is left out between `on_course` and a datagram sent.
pub proof fn lemma_two_turns_rejects(a: Seen, t: u64, u: u64, p: Seq<Did>, read: u64, drew: Seq<u8>, d: Seq<u8>, e: Seq<u8>, out: Seq<Went>)
    ensures
        !turn_front(a, a.read(t).drew(d).read(u).drew(e), p, read, drew, out),
{
    let z = a.read(t).drew(d).read(u).drew(e);
    if turn_front(a, z, p, read, drew, out) {
        let n = a.acts.len() as int;
        let (i, o) = (p.len() as int, wents(out));
        assert(z.acts[n] == Did::Read(t));
        assert(z.acts[n + 3] == Did::Drew(e));
        assert(z.acts.len() == n + i + 2 + o.len());
        if i > 0 {
            assert(z.acts[n] == p[0]);
        } else {
            assert(z.acts[n + 3] == o[1]);
            assert(o[1] == Did::Went(out[1]));
        }
    }
}

} // verus!
