//! Clause E6 of the master statement over the lives: whatever the others do, a connection that owes something is not passed over for
//! more than `stall_turns` turns a round (`master::moves`), from two things said of each connection by itself.
//! - `slots_rest`: `asleep_ok`, at every clock read and not only at the end of a wait: what a connection owes there and could do, the
//!   backlog has it queued for or its timer is due for (`keeps`). Where neither is, it owes nothing: that is `asleep_ok` of its life
//!   until its own timer (`lives_asleep`), and so of every wait that ends sooner (`assembly::lemma_asleep_sooner`).
//! - `done_soon`: a connection queued to use what it received has used it after a few pumps (`tries`), so many as `rounds` allows. It is what
//!   `asleep_ok` cannot say: a connection that is never out of the backlog. `soon::lemma_done_soon` proves it.
//! The schedule does the rest (`waits`): the backlog's place comes up within 204 turns, a due timer's within 102, and a turn whose draw
//! was no use costs itself alone, which `chances` leaves out as well (`turn_lives::lemma_bad_unlucky`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blind::lemma_blind_until;
#[cfg(verus_keep_ghost)]
use crate::blind_recv::lemma_same_unlucky;
#[cfg(verus_keep_ghost)]
use crate::compose::stretch;
#[cfg(verus_keep_ghost)]
use crate::exact::{led_of, lives_are};
use crate::fair::*;
#[cfg(verus_keep_ghost)]
use crate::dropped::{ended_ok, none_new, pump_quick, swept_out};
#[cfg(verus_keep_ghost)]
use crate::units::work_due;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use crate::flushed::polls_end;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::shut_owes::end_shown;
#[cfg(verus_keep_ghost)]
use crate::story::{accounted_by, Story};
#[cfg(verus_keep_ghost)]
use crate::strip::{same_life, same_lives};
use crate::theorem::*;
use crate::turn_lives::*;
#[cfg(verus_keep_ghost)]
use crate::units::{slot_due, timer_due};
#[cfg(verus_keep_ghost)]
use crate::waits::*;
#[cfg(verus_keep_ghost)]
use crate::wake::timer_of;
use quic::route::{ConnId, MAX_CONNS};

verus! {

/// The schedule `r`, and the run it is of: `r.views[k]` is `run[at[k]]`.
pub ghost struct Told {
    pub r: Run,
    pub run: Seq<SpecServer>,
    pub units: Seq<Unit>,
    pub at: Seq<int>,
}

/// To use what was received: the backlog's work.
pub open spec fn uses(d: Duty) -> bool {
    d is Tls || d is Read || d is Fin || d is Reply
}

/// What waits for time to pass: a timer's work.
pub open spec fn by_time(d: Duty) -> bool {
    d is Wake || d is Settle || d is Persist
}

/// Slot `c` holds a Closed connection at view `v`.
pub open spec fn shut(v: SpecServer, c: ConnId) -> bool {
    v.slots.contains_key(c) && v.slots[c].q.h3s.conn.v_phase_spec() is Closed
}

/// The server has `d` of slot `c` in hand at view `v`: the slot is queued, or its timer is due. All else a turn does before it ends.
/// A Closed connection's end is owed by time and queued: its second pump drops it (`lemma_shut`).
pub open spec fn keeps(v: SpecServer, c: ConnId, d: Duty) -> bool {
    uses(d) && v.backlog.contains(c) || by_time(d) && slot_due(v, c, v.last_now) || d is Wake && shut(v, c) && v.backlog.contains(c)
}

/// The event that follows view `k`.
pub open spec fn pos(r: Run, k: int) -> int {
    r.views[k].hist.len() as int
}

/// Step `k` reads the clock: it is a turn, or a stopping server's step on a connection.
pub open spec fn reads_at(r: Run, k: int) -> bool {
    0 <= k < r.ts.len() && clocked(r.views[k], r.views[k + 1])
}

/// The connection of life `l` has `d` to do at the clock read `h[at]`, and can, if it does nothing more until `until`.
#[verifier::opaque]
pub open spec fn owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, until: Option<u64>, d: Duty) -> bool {
    owes(h.take(at), cfg, l, until_tick(l, at)->0, until, d)
}

/// What the connection of life `l`, one of `ls`, in slot `c` owes at view `v`, before its own timer, the server has in hand, but for what
/// `may_leave` allows.
#[verifier::opaque]
pub open spec fn rests(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, v: SpecServer, c: ConnId) -> bool {
    forall|d: Duty| #[trigger] owing(h, cfg, l, v.hist.len() as int, timer_of(v, c), d) ==> keeps(v, c, d) || may_leave(
        h.take(v.hist.len() as int), ls, until_tick(l, v.hist.len() as int)->0, d)
}

/// So at every clock read, of every connection.
#[verifier::opaque]
pub open spec fn slots_rest(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId, j: int|
        reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) ==> rests(h, cfg, ls, ls[j], t.r.views[k], c)
}

/// The connection owes `d` at step `k`'s clock read, and can do it.
#[verifier::opaque]
pub open spec fn owed_at(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, k: int) -> bool {
    reads_at(r, k) && owes_at(h, cfg, l, pos(r, k), d)
}

/// The pumps of slot `c` between steps `x` and `y`, each after the connection owed `d` (`w`: it did before `x`) and was not pumped since.
pub open spec fn tries(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int, w: bool) -> nat
    decreases y - x,
{
    if x >= y {
        0
    } else {
        let w2 = w || owed_at(r, h, cfg, l, d, x);
        if r.ts[x].pumped == Some(c) {
            tries(r, h, cfg, l, c, d, x + 1, y, false) + if w2 {
                1nat
            } else {
                0nat
            }
        } else {
            tries(r, h, cfg, l, c, d, x + 1, y, w2)
        }
    }
}

/// While life `j`, in slot `c`, has `d` to do at every clock read from step `x` to step `y`, it takes no more than so many pumps.
#[verifier::opaque]
pub open spec fn done_in(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, c: ConnId, x: int, y: int, d: Duty) -> bool {
    x <= y && reads_at(t.r, x) && reads_at(t.r, y) && leads(t.run, t.units, t.at[x], c, j) && debt_all(t.r, h, cfg, ls[j], d, x, y) ==> tries(t.r, h, cfg, ls[j], c, d, x, y, false) + 2 <= 5
        * rounds(cfg, d)
}

/// The connection has `d` to do at every clock read from step `x` to step `y`.
#[verifier::opaque]
pub open spec fn debt_all(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, y: int) -> bool {
    forall|k: int| x <= k <= y && reads_at(r, k) ==> in_debt(h, cfg, l, #[trigger] pos(r, k), d)
}

/// What the connection owes at any of them the server has in hand.
#[verifier::opaque]
pub open spec fn rests_all(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, x: int, y: int) -> bool {
    forall|k: int| x <= k <= y && reads_at(r, k) ==> rests(h, cfg, ls, l, #[trigger] r.views[k], c)
}

/// What was received is used up after a few pumps.
#[verifier::opaque]
pub open spec fn done_soon(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, c: ConnId, x: int, y: int, d: Duty| 0 <= j < ls.len() && uses(d) ==> #[trigger] done_in(t, h, cfg, ls, j, c, x, y, d)
}

// =====================================================================================================================
// `asleep_ok`
// =====================================================================================================================

/// A slot that owes nothing but what may be left rests.
proof fn lemma_asleep_rests(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, v: SpecServer, c: ConnId)
    requires
        asleep_ok_in(h.take(v.hist.len() as int), cfg, ls, l, until_tick(l, v.hist.len() as int)->0, timer_of(v, c)),
    ensures
        rests(h, cfg, ls, l, v, c),
{
    reveal(rests);
    reveal(owing);
}

/// **What the clause rests on**, `asleep_ok_in` of the lives: at every clock read, slept or not, every connection owes nothing before its own
/// timer; or it is queued or its timer is due, and then what it owes is of the kind that these serve (`keeps`). One that is not open any more
/// owes nothing of what it received, whether queued or not: what ended it, its acts show. Said here only of one that shows none of its end
/// (`shut_owes::end_shown`): of the others it is proved (`shut_owes::lemma_shut_ending`).
#[verifier::opaque]
pub open spec fn lives_asleep(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) ==> {
        let (v, l) = (t.r.views[k], ls[j]);
        let n = v.hist.len() as int;
        &&& {
            ||| asleep_ok_in(h.take(n), cfg, ls, l, until_tick(l, n)->0, timer_of(v, c))
            ||| (v.backlog.contains(c) || slot_due(v, c, v.last_now)) && rests(h, cfg, ls, l, v, c)
        }
        &&& !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) ==> forall|d: Duty| uses(d) ==> !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d)
    }
}

proof fn lemma_slots_rest(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        lives_asleep(t, h, cfg, ls),
    ensures
        slots_rest(t, h, cfg, ls),
{
    reveal(lives_asleep);
    reveal(slots_rest);
    assert forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) implies rests(h, cfg, ls, ls[j], t.r.views[k], c) by {
        let (v, l) = (t.r.views[k], ls[j]);
        let n = v.hist.len() as int;
        if asleep_ok_in(h.take(n), cfg, ls, l, until_tick(l, n)->0, timer_of(v, c)) {
            lemma_asleep_rests(h, cfg, ls, l, v, c);
        }
    }
}

/// Only a deadline is owed by a time.
pub proof fn lemma_debt_until(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: Option<u64>, t: Option<u64>, d: Duty)
    ensures
        !(d is Wake) ==> debt(h, cfg, l, a, u, d) == debt(h, cfg, l, a, t, d),
        d matches Duty::Wake(x) ==> (debt(h, cfg, l, a, u, d) <==> due_at(h, cfg, l, a, x) && !(u matches Some(u) && u <= x)),
        d matches Duty::Wake(x) ==> (debt(h, cfg, l, a, t, d) <==> due_at(h, cfg, l, a, x) && !(t matches Some(t) && t <= x)),
{
}

// =====================================================================================================================
// Clock reads and steps
// =====================================================================================================================

/// `clocks` lists the clock reads, in order, and all of them.
proof fn lemma_clocks(h: Seq<Ev>)
    ensures
        forall|i: int| 0 <= i < clocks(h).len() ==> 0 <= #[trigger] clocks(h)[i] < h.len() && h[clocks(h)[i]] is Clock,
        forall|i: int, k: int| 0 <= i < k < clocks(h).len() ==> #[trigger] clocks(h)[i] < #[trigger] clocks(h)[k],
        forall|x: int| 0 <= x < h.len() && #[trigger] h[x] is Clock ==> clocks(h).contains(x),
    decreases h.len(),
{
    if h.len() > 0 {
        let g = h.drop_last();
        lemma_clocks(g);
        assert forall|x: int| 0 <= x < h.len() && #[trigger] h[x] is Clock implies clocks(h).contains(x) by {
            if x < g.len() {
                assert(g[x] == h[x]);
                let i = choose|i: int| 0 <= i < clocks(g).len() && clocks(g)[i] == x;
                assert(clocks(h)[i] == x);
            } else {
                assert(clocks(h).last() == x);
            }
        }
    }
}

/// What `moves` needs of the schedule: it is the run's, from boot, over the history `h`.
#[verifier::opaque]
pub open spec fn over_all(r: Run, h: Seq<Ev>) -> bool {
    &&& run_fair(r) && run_in(r, h) && timers_looked(r) && just_booted(r.views[0])
    &&& r.views.len() == r.ts.len() + 1 && r.views.last().hist == h
    &&& forall|k: int| 0 <= k < r.views.len() ==> view_sound(#[trigger] r.views[k])
}

/// Step `k`, in the history.
#[verifier::spinoff_prover]
pub proof fn lemma_step_in(r: Run, h: Seq<Ev>, k: int)
    requires
        over_all(r, h),
        0 <= k < r.ts.len(),
    ensures
        pos(r, k) <= pos(r, k + 1) <= h.len(),
        reads_at(r, k) <==> pos(r, k) < pos(r, k + 1) && h[pos(r, k)] is Clock,
        reads_at(r, k) ==> ev_now(h[pos(r, k)]) == r.views[k + 1].last_now,
        is_turn(r, k) ==> reads_at(r, k),
        !reads_at(r, k) ==> r.views[k + 1].timers == r.views[k].timers && r.views[k + 1].last_now == r.views[k].last_now,
        forall|x: int| pos(r, k) <= x < pos(r, k + 1) && #[trigger] h[x] is Clock ==> x == pos(r, k),
{
    reveal(over_all);
    reveal(run_in);
    let (v0, v1) = (r.views[k], r.views[k + 1]);
    assert(prefix_of(v0.hist, h) && prefix_of(v1.hist, h));
    assert forall|x: int| 0 <= x < v1.hist.len() implies h[x] == #[trigger] v1.hist[x] by {
        assert(h.take(v1.hist.len() as int)[x] == h[x]);
    }
    lemma_step(r, k);
    reveal(step_fair);
    reveal(aside_ok);
    reveal(turn_tied);
}

/// The history only grows.
proof fn lemma_pos_up(r: Run, h: Seq<Ev>, x: int, y: int)
    requires
        over_all(r, h),
        0 <= x <= y <= r.ts.len(),
    ensures
        pos(r, x) <= pos(r, y),
    decreases y - x,
{
    if x < y {
        lemma_step_in(r, h, x);
        lemma_pos_up(r, h, x + 1, y);
    }
}

/// The step that read the clock at `h[x]`, not before step `k`.
proof fn lemma_find(r: Run, h: Seq<Ev>, k: int, x: int) -> (s: int)
    requires
        over_all(r, h),
        0 <= k <= r.ts.len(),
        pos(r, k) <= x < h.len(),
        h[x] is Clock,
    ensures
        k <= s < r.ts.len(),
        reads_at(r, s),
        pos(r, s) == x,
    decreases r.ts.len() - k,
{
    if k == r.ts.len() {
        reveal(over_all);
        k
    } else {
        lemma_step_in(r, h, k);
        if x < pos(r, k + 1) {
            k
        } else {
            lemma_find(r, h, k + 1, x)
        }
    }
}

/// Every clock read is a step's.
pub proof fn lemma_clock_step(r: Run, h: Seq<Ev>, x: int) -> (s: int)
    requires
        over_all(r, h),
        0 <= x < h.len(),
        h[x] is Clock,
    ensures
        reads_at(r, s),
        pos(r, s) == x,
{
    let v = r.views[0];
    assert(prefix_of(v.hist, h) && just_booted(v)) by {
        reveal(over_all);
        reveal(run_in);
    }
    reveal(just_booted);
    if x < 3 {
        assert(h.take(3)[x] == v.hist[x]);
    }
    lemma_find(r, h, 0, x)
}

/// Two steps that read the clock, by where they read it.
proof fn lemma_step_order(r: Run, h: Seq<Ev>, x: int, y: int)
    requires
        over_all(r, h),
        reads_at(r, x),
        reads_at(r, y),
    ensures
        pos(r, x) < pos(r, y) ==> x < y,
        pos(r, x) == pos(r, y) ==> x == y,
{
    if y <= x {
        lemma_pos_up(r, h, y, x);
    }
    if x < y {
        lemma_step_in(r, h, x);
        lemma_pos_up(r, h, x + 1, y);
    } else if y < x {
        lemma_step_in(r, h, y);
        lemma_pos_up(r, h, y + 1, x);
    }
}

// =====================================================================================================================
// `chances`, in turns
// =====================================================================================================================

/// The turns from step `x` to step `y` with a good draw at whose clock read the connection owed `d` and could do it.
pub open spec fn waited(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, y: int) -> nat
    decreases y - x,
{
    if x >= y {
        0
    } else {
        waited(r, h, cfg, l, d, x + 1, y) + if is_turn(r, x) && owed_at(r, h, cfg, l, d, x) && !bad_draw(r.views[x], r.views[x + 1]) {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_waited(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, z: int, y: int)
    requires
        x <= z <= y,
    ensures
        waited(r, h, cfg, l, d, x, y) == waited(r, h, cfg, l, d, x, z) + waited(r, h, cfg, l, d, z, y),
        waited(r, h, cfg, l, d, x, z) + bad_draws(r, x, z) <= turns(r, x, z) <= z - x,
    decreases z - x,
{
    if x < z {
        lemma_waited(r, h, cfg, l, d, x + 1, z, y);
    }
}

/// The turns that the master counts are turns that waited, and asides.
#[verifier::spinoff_prover]
proof fn lemma_chances(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, d: Duty, m: int, n: int, x: int, y: int)
    requires
        over_all(r, h),
        bad_known(r, h, ls),
        0 <= m <= n < clocks(h).len(),
        reads_at(r, x) && pos(r, x) == clocks(h)[m],
        reads_at(r, y) && pos(r, y) == clocks(h)[n],
    ensures
        x <= y,
        chances(h, cfg, ls, j, m, n, d) <= waited(r, h, cfg, ls[j], d, x, y) + (y - x) - turns(r, x, y),
    decreases n - m,
{
    let c = clocks(h);
    lemma_clocks(h);
    lemma_step_order(r, h, x, y);
    lemma_step_order(r, h, y, x);
    if m < n {
        let s = lemma_clock_step(r, h, c[n - 1]);
        lemma_step_order(r, h, s, y);
        lemma_chances(r, h, cfg, ls, j, d, m, n - 1, x, s);
        lemma_waited(r, h, cfg, ls[j], d, x, s, y);
        lemma_waited(r, h, cfg, ls[j], d, s, s + 1, y);
        lemma_waited(r, h, cfg, ls[j], d, s + 1, y, y);
        lemma_split(r, x, s, y);
        lemma_split(r, s, s + 1, y);
        lemma_step_in(r, h, s);
        reveal(bad_known);
        reveal(owed_at);
        if is_turn(r, s) && bad_draw(r.views[s], r.views[s + 1]) {
            assert(unlucky(h, ls, c[n - 1] + 1));
            assert(c[n - 1] + 1 < c[n]);
        }
    }
}

/// A turn with a bad draw is one that the master leaves out.
#[verifier::opaque]
pub open spec fn bad_known(r: Run, h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|k: int| 0 <= k < r.ts.len() && is_turn(r, k) && bad_draw(r.views[k], #[trigger] r.views[k + 1]) ==> unlucky(h, ls, pos(r, k) + 1)
}

/// The asides between two steps.
proof fn lemma_asides_in(r: Run, x: int, y: int)
    requires
        0 <= x <= y <= r.ts.len(),
        asides_few(r.ts),
    ensures
        (y - x) - turns(r, x, y) <= 1 + 2 * MAX_CONNS,
{
    lemma_asides_from(r, x, y);
    lemma_asides_up(r.ts, y);
}

proof fn lemma_asides_from(r: Run, x: int, y: int)
    requires
        0 <= x <= y <= r.ts.len(),
    ensures
        asides(r.ts.take(x)) + (y - x) - turns(r, x, y) == asides(r.ts.take(y)),
    decreases y - x,
{
    if x < y {
        lemma_asides_from(r, x + 1, y);
        assert(r.ts.take(x + 1).drop_last() =~= r.ts.take(x));
    }
}

proof fn lemma_asides_up(ts: Seq<Turn>, n: int)
    requires
        0 <= n <= ts.len(),
    ensures
        asides(ts.take(n)) <= asides(ts),
    decreases ts.len(),
{
    if n == ts.len() {
        assert(ts.take(n) =~= ts);
    } else {
        lemma_asides_up(ts.drop_last(), n);
        assert(ts.drop_last().take(n) =~= ts.take(n));
    }
}

// =====================================================================================================================
// A timer's work
// =====================================================================================================================

/// The next step from `k` on that reads the clock; none before it runs a connection.
proof fn lemma_next_read(r: Run, h: Seq<Ev>, k: int, y: int) -> (s: int)
    requires
        over_all(r, h),
        0 <= k <= y,
        reads_at(r, y),
    ensures
        k <= s <= y,
        reads_at(r, s),
        r.views[s].timers == r.views[k].timers,
        r.views[s].last_now == r.views[k].last_now,
    decreases y - k,
{
    if reads_at(r, k) {
        k
    } else {
        lemma_step_in(r, h, k);
        lemma_next_read(r, h, k + 1, y)
    }
}

/// While the connection has `d` to do at every clock read from step `x` to step `y`, and waits for it only while its timer is due, no more
/// than so many turns with a good draw pass.
proof fn lemma_timed(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, x: int, y: int)
    requires
        over_all(r, h),
        by_time(d),
        c < MAX_CONNS,
        reads_at(r, x) && reads_at(r, y) && x <= y,
        ev_now(h[pos(r, y)]) < u64::MAX,
        debt_all(r, h, cfg, l, d, x, y),
        rests_all(r, h, cfg, ls, l, c, x, y),
        d is Wake ==> forall|k: int| x <= k <= y && reads_at(r, k) ==> !shut(#[trigger] r.views[k], c),
    ensures
        waited(r, h, cfg, l, d, x, y) <= MAX_CONNS,
{
    if waited(r, h, cfg, l, d, x, y) > MAX_CONNS {
        assert(x < y);
        lemma_waited(r, h, cfg, l, d, x, x + 1, y);
        lemma_waited(r, h, cfg, l, d, x + 1, y, y);
        lemma_step_in(r, h, y);
        assert(run_fair(r) && timers_looked(r)) by {
            reveal(over_all);
        }
        lemma_step(r, y);
        lemma_wait_timer(r, x + 1, y, c);
        let k = choose|k: int| x + 1 <= k <= y && !slot_due(#[trigger] r.views[k], c, r.views[k].last_now);
        let s = lemma_next_read(r, h, k, y);
        let v = r.views[s];
        assert(!slot_due(v, c, v.last_now));
        // the clock read before
        lemma_step_in(r, h, x);
        lemma_clock_up(r, x + 1, s);
        assert(in_debt(h, cfg, l, pos(r, s), d) && in_debt(h, cfg, l, pos(r, x), d)) by {
            reveal(debt_all);
        }
        assert(rests(h, cfg, ls, l, r.views[s], c)) by {
            reveal(rests_all);
        }
        lemma_not_owed(r, h, cfg, ls, l, c, d, x, s);
    }
}

/// A deadline that had passed at step `x`'s clock is not still to come at view `s` for a slot whose timer is later.
proof fn lemma_not_owed(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, x: int, s: int)
    requires
        by_time(d),
        in_debt(h, cfg, l, pos(r, x), d),
        in_debt(h, cfg, l, pos(r, s), d),
        rests(h, cfg, ls, l, r.views[s], c),
        !slot_due(r.views[s], c, r.views[s].last_now),
        !(d is Wake && shut(r.views[s], c)),
        ev_now(h[pos(r, x)]) <= r.views[s].last_now,
    ensures
        false,
{
    let v = r.views[s];
    let n = pos(r, s);
    let a = until_tick(l, n)->0;
    lemma_debt_until(h.take(pos(r, x)), cfg, l, until_tick(l, pos(r, x))->0, Some(ev_now(h[pos(r, x)])), None, d);
    lemma_debt_until(h.take(n), cfg, l, a, Some(ev_now(h[n])), timer_of(v, c), d);
    assert(debt(h.take(n), cfg, l, a, timer_of(v, c), d));
    assert(able(h.take(n), cfg, l, a, d));
    assert(owing(h, cfg, l, n, timer_of(v, c), d)) by {
        reveal(owing);
    }
    reveal(rests);
}

// =====================================================================================================================
// The backlog's work
// =====================================================================================================================

/// Queued and not pumped, a connection sees fewer than 204 turns with a good draw.
proof fn lemma_window(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int)
    requires
        over_all(r, h),
        0 <= x <= y <= r.ts.len(),
        r.views[x].backlog.contains(c),
        forall|k: int| x <= k < y ==> (#[trigger] r.ts[k]).pumped != Some(c),
    ensures
        waited(r, h, cfg, l, d, x, y) < round(),
{
    if waited(r, h, cfg, l, d, x, y) >= round() {
        lemma_waited(r, h, cfg, l, d, x, y, y);
        let v = r.views[x];
        assert(run_fair(r) && view_sound(v)) by {
            reveal(over_all);
        }
        let i = lemma_place(v, c);
        lemma_wait_backlog(r, x, y, c, i);
    }
}

/// The ring holds each slot once, so no place in it is further back than the slots there are.
proof fn lemma_place(v: SpecServer, c: ConnId) -> (i: int)
    requires
        view_sound(v),
        v.backlog.contains(c),
    ensures
        waits(v.backlog, c, i),
        forall|next: bool| #[trigger] wait_left(i, next) <= round(),
{
    choose|i: int| 0 <= i < v.backlog.len() && v.backlog[i] == c
}

/// Up to the first pump of `c` from `x` on.
proof fn lemma_to_pump(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int) -> (z: int)
    requires
        0 <= x <= y <= r.ts.len(),
    ensures
        x <= z <= y,
        forall|k: int| x <= k < z ==> (#[trigger] r.ts[k]).pumped != Some(c),
        z < y ==> r.ts[z].pumped == Some(c) && tries(r, h, cfg, l, c, d, x, y, true) == 1 + tries(r, h, cfg, l, c, d, z + 1, y, false),
    decreases y - x,
{
    if x == y || r.ts[x].pumped == Some(c) {
        x
    } else {
        lemma_to_pump(r, h, cfg, l, c, d, x + 1, y)
    }
}

proof fn lemma_one_more(p: nat, q: nat)
    ensures
        q == p + 1 ==> round() * (q + 1) == round() * (p + 1) + round(),
        round() * (q + 1) >= round(),
{
    assert(204 * (q + 1) >= 204 && (q == p + 1 ==> 204 * (q + 1) == 204 * (p + 1) + 204)) by (nonlinear_arith);
}

/// Each pump of `c` that found it owing `d` stands for a wait of 204 turns at most, and one more wait may be under way.
proof fn lemma_queued(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int)
    requires
        over_all(r, h),
        0 <= x <= y <= r.ts.len(),
        forall|k: int| x <= k < y && owed_at(r, h, cfg, l, d, k) ==> (#[trigger] r.views[k]).backlog.contains(c),
    ensures
        waited(r, h, cfg, l, d, x, y) < round() * (tries(r, h, cfg, l, c, d, x, y, false) + 1),
    decreases y - x,
{
    let q = tries(r, h, cfg, l, c, d, x, y, false);
    if x < y {
        if !owed_at(r, h, cfg, l, d, x) {
            lemma_queued(r, h, cfg, l, c, d, x + 1, y);
        } else {
            assert(r.views[x].backlog.contains(c));
            assert(q == tries(r, h, cfg, l, c, d, x, y, true));
            let z = lemma_to_pump(r, h, cfg, l, c, d, x, y);
            lemma_window(r, h, cfg, l, c, d, x, z);
            if z < y {
                lemma_queued(r, h, cfg, l, c, d, z + 1, y);
                lemma_waited(r, h, cfg, l, d, x, z, y);
                let p = tries(r, h, cfg, l, c, d, z + 1, y, false);
                lemma_one_more(p, q);
            } else {
                lemma_one_more(0, q);
            }
        }
    }
}

// =====================================================================================================================
// A Closed connection's end (docs/rca/2026-12-29-closed-drained-one-entry-a-pump.md)
// =====================================================================================================================

/// The last step before `k` that read the clock: no turn after it, up to `k`.
proof fn lemma_prev_read(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, k: int) -> (p: int)
    requires
        over_all(r, h),
        0 <= x < k <= r.ts.len(),
        reads_at(r, x),
    ensures
        x <= p < k,
        reads_at(r, p),
        waited(r, h, cfg, l, d, p, k) <= 1,
    decreases k - x,
{
    let p = if reads_at(r, k - 1) {
        k - 1
    } else {
        lemma_prev_read(r, h, cfg, l, d, x, k - 1)
    };
    if p < k - 1 {
        lemma_waited(r, h, cfg, l, d, p, k - 1, k);
        lemma_step_in(r, h, k - 1);
        assert(waited(r, h, cfg, l, d, k - 1, k) == 0) by {
            assert(waited(r, h, cfg, l, d, k, k) == 0);
        }
    } else {
        lemma_waited(r, h, cfg, l, d, p, k, k);
    }
    p
}

/// A slot that is there at every clock read up to `y` is there at every view up to it: a step that reads none takes none.
proof fn lemma_present(r: Run, h: Seq<Ev>, c: ConnId, x: int, m: int, y: int)
    requires
        over_all(r, h),
        0 <= x <= m <= y,
        reads_at(r, y),
        forall|k: int| x <= k <= y && reads_at(r, k) ==> (#[trigger] r.views[k]).slots.contains_key(c),
    ensures
        r.views[m].slots.contains_key(c),
    decreases y - m,
{
    if !reads_at(r, m) {
        lemma_present(r, h, c, x, m + 1, y);
        assert(run_fair(r)) by {
            reveal(over_all);
        }
        lemma_step(r, m);
        assert(step_fair(r.views[m], r.nexts[m], r.ts[m], r.views[m + 1], r.nexts[m + 1]));
        reveal(step_fair);
        reveal(turn_tied);
        reveal(aside_ok);
        assert(!clocked(r.views[m], r.views[m + 1]));
        assert(none_new(r.views[m], r.views[m + 1]));
    }
}

/// While the slot stays, a Closed connection stays Closed, and `swept_out` once it is.
proof fn lemma_shut_stays(r: Run, h: Seq<Ev>, c: ConnId, a: int, b: int)
    requires
        over_all(r, h),
        0 <= a <= b <= r.ts.len(),
        shut(r.views[a], c),
        forall|m: int| a <= m <= b ==> (#[trigger] r.views[m]).slots.contains_key(c),
    ensures
        shut(r.views[b], c),
        swept_out(r.views[a].slots[c].q) ==> swept_out(r.views[b].slots[c].q),
    decreases b - a,
{
    if a < b {
        lemma_shut_stays(r, h, c, a, b - 1);
        let (u, v) = (r.views[b - 1], r.views[b]);
        assert(run_fair(r)) by {
            reveal(over_all);
        }
        lemma_step(r, b - 1);
        assert(step_fair(u, r.nexts[b - 1], r.ts[b - 1], v, r.nexts[b - 1 + 1]));
        assert(ended_ok(u, v)) by {
            reveal(step_fair);
        }
        reveal(ended_ok);
        assert(v.slots.contains_key(c) && u.slots.contains_key(c));
    }
}

/// A Closed connection's slot is queued.
proof fn lemma_shut_queued(v: SpecServer, c: ConnId)
    requires
        view_sound(v),
        shut(v, c),
    ensures
        v.backlog.contains(c),
{
    assert(work_due(v.slots[c].q)) by {
        reveal(work_due);
        lemma_unfold_v_phase_spec(v.slots[c].q.h3s.conn);
    }
}

/// The first clock read from `x` on at which slot `c` holds a Closed connection, if one up to `y` does.
proof fn lemma_first_shut(r: Run, c: ConnId, x: int, y: int) -> (k: int)
    requires
        0 <= x <= y,
    ensures
        x <= k <= y + 1,
        forall|m: int| x <= m < k && reads_at(r, m) ==> !shut(#[trigger] r.views[m], c),
        k <= y ==> reads_at(r, k) && shut(r.views[k], c),
    decreases y + 1 - x,
{
    if reads_at(r, x) && shut(r.views[x], c) {
        x
    } else if x == y {
        y + 1
    } else {
        lemma_first_shut(r, c, x + 1, y)
    }
}

/// A pump of a Closed connection that keeps its slot: it was not `swept_out`, and is.
proof fn lemma_quick(r: Run, h: Seq<Ev>, c: ConnId, z: int)
    requires
        over_all(r, h),
        0 <= z < r.ts.len(),
        r.ts[z].pumped == Some(c),
        shut(r.views[z], c),
        r.views[z + 1].slots.contains_key(c),
    ensures
        !swept_out(r.views[z].slots[c].q),
        swept_out(r.views[z + 1].slots[c].q),
{
    assert(run_fair(r)) by {
        reveal(over_all);
    }
    lemma_step(r, z);
    assert(step_fair(r.views[z], r.nexts[z], r.ts[z], r.views[z + 1], r.nexts[z + 1]));
    reveal(step_fair);
    reveal(turn_tied);
    reveal(aside_ok);
    assert(pump_quick(r.views[z], r.views[z + 1], c));
}

/// Two waits of the ring and the pump between them: from the clock read `k` at which the connection is Closed to `y`, at which
/// its slot is still there.
#[verifier::spinoff_prover]
proof fn lemma_shut_waits(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, k: int, y: int)
    requires
        over_all(r, h),
        0 <= k <= y <= r.ts.len(),
        shut(r.views[k], c),
        forall|m: int| k <= m <= y ==> (#[trigger] r.views[m]).slots.contains_key(c),
    ensures
        waited(r, h, cfg, l, d, k, y) <= 2 * round(),
{
    assert(view_sound(r.views[k])) by {
        reveal(over_all);
    }
    lemma_shut_queued(r.views[k], c);
    let z = lemma_to_pump(r, h, cfg, l, c, d, k, y);
    lemma_window(r, h, cfg, l, c, d, k, z);
    if z < y {
        lemma_shut_stays(r, h, c, k, z);
        assert(r.views[z + 1].slots.contains_key(c));
        lemma_quick(r, h, c, z);
        lemma_shut_stays(r, h, c, z, z + 1);
        assert(view_sound(r.views[z + 1])) by {
            reveal(over_all);
        }
        lemma_shut_queued(r.views[z + 1], c);
        let w = lemma_to_pump(r, h, cfg, l, c, d, z + 1, y);
        if w < y {
            lemma_shut_stays(r, h, c, z + 1, w);
            assert(r.views[w + 1].slots.contains_key(c));
            lemma_quick(r, h, c, w);
        }
        lemma_window(r, h, cfg, l, c, d, z + 1, y);
        lemma_waited(r, h, cfg, l, d, k, z, y);
        lemma_waited(r, h, cfg, l, d, z, z + 1, y);
    }
}

/// Up to the clock read `k` at which the connection is first Closed, its end waits as any timer's work does.
#[verifier::spinoff_prover]
proof fn lemma_before_shut(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, x: int, y: int, k: int)
    requires
        over_all(r, h),
        d is Wake,
        c < MAX_CONNS,
        reads_at(r, x) && reads_at(r, y) && x <= k <= y,
        ev_now(h[pos(r, y)]) < u64::MAX,
        debt_all(r, h, cfg, l, d, x, y),
        rests_all(r, h, cfg, ls, l, c, x, y),
        forall|m: int| x <= m < k && reads_at(r, m) ==> !shut(#[trigger] r.views[m], c),
    ensures
        waited(r, h, cfg, l, d, x, k) <= MAX_CONNS + 1,
{
    if k > x {
        let p = lemma_prev_read(r, h, cfg, l, d, x, k);
        assert(ev_now(h[pos(r, p)]) < u64::MAX) by {
            lemma_step_in(r, h, p);
            lemma_step_in(r, h, y);
            assert(run_fair(r)) by {
                reveal(over_all);
            }
            lemma_clock_up(r, p + 1, y + 1);
        }
        assert(debt_all(r, h, cfg, l, d, x, p)) by {
            reveal(debt_all);
        }
        assert(rests_all(r, h, cfg, ls, l, c, x, p)) by {
            reveal(rests_all);
        }
        lemma_timed(r, h, cfg, ls, l, c, d, x, p);
        lemma_waited(r, h, cfg, l, d, x, p, k);
    }
}

/// The turns with a good draw that pass while a connection's end is owed: a timer's work until it is Closed, then two waits of the ring.
#[verifier::spinoff_prover]
proof fn lemma_shut(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, x: int, y: int)
    requires
        over_all(r, h),
        d is Wake,
        c < MAX_CONNS,
        reads_at(r, x) && reads_at(r, y) && x <= y,
        ev_now(h[pos(r, y)]) < u64::MAX,
        debt_all(r, h, cfg, l, d, x, y),
        rests_all(r, h, cfg, ls, l, c, x, y),
        forall|m: int| x <= m <= y && reads_at(r, m) ==> (#[trigger] r.views[m]).slots.contains_key(c),
    ensures
        waited(r, h, cfg, l, d, x, y) <= MAX_CONNS + 1 + 2 * round(),
{
    let k = lemma_first_shut(r, c, x, y);
    if k > y {
        lemma_timed(r, h, cfg, ls, l, c, d, x, y);
    } else {
        lemma_before_shut(r, h, cfg, ls, l, c, d, x, y, k);
        assert forall|m: int| k <= m <= y implies (#[trigger] r.views[m]).slots.contains_key(c) by {
            lemma_present(r, h, c, x, m, y);
        }
        lemma_shut_waits(r, h, cfg, l, c, d, k, y);
        lemma_waited(r, h, cfg, l, d, x, k, y);
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// A duty allows one round at least.
proof fn lemma_one_round(cfg: SpecConfig, d: Duty)
    ensures
        rounds(cfg, d) >= 1,
{
}

/// The slot of life `j` at a clock read at which the master finds it there.
pub proof fn lemma_slot_one(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, k: int) -> (c: ConnId)
    requires
        told_ok(t, h, cfg, ls, ms),
        0 <= j < ms.len(),
        reads_at(t.r, k),
        until_tick(ms[j], pos(t.r, k)) is Some,
    ensures
        c < MAX_CONNS,
        leads(t.run, t.units, t.at[k], c, j),
        0 <= t.at[k] <= t.units.len(),
{
    hide(server_ok_run);
    reveal(told_ok);
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    lemma_blind_until(ls[j], ms[j], pos(t.r, k));
    assert(t.r.views.len() == t.r.ts.len() + 1 && view_sound(t.r.views[k])) by {
        reveal(over_all);
    }
    assert(t.run[t.at[k]] == t.r.views[k] && 0 <= t.at[k] < t.run.len()) by {
        reveal(woven_at_ok);
    }
    lemma_run_len(h, cfg, t.run, t.units);
    let c = lemma_tick_led(h, cfg, t.run, t.units, ls, t.at[k], j);
    lemma_slot_small(t.r.views[k], c);
    c
}

proof fn lemma_slot_small(v: SpecServer, c: ConnId)
    requires
        view_sound(v),
        v.slots.contains_key(c),
    ensures
        c < MAX_CONNS,
{
}

pub proof fn lemma_run_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
{
}

/// It is one slot from clock read to clock read.
pub proof fn lemma_slot_there(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, x: int, y: int, d: Duty) -> (c: ConnId)
    requires
        told_ok(t, h, cfg, ls, ms),
        0 <= j < ms.len(),
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        debt_all(t.r, h, cfg, ms[j], d, x, y),
    ensures
        c < MAX_CONNS,
        forall|k: int| x <= k <= y && reads_at(t.r, k) ==> leads(t.run, t.units, #[trigger] t.at[k], c, j),
{
    lemma_in_debt(t.r, h, cfg, ms[j], d, x, y, x);
    let c = lemma_slot_one(t, h, cfg, ls, ms, j, x);
    assert forall|k: int| x <= k <= y && reads_at(t.r, k) implies leads(t.run, t.units, #[trigger] t.at[k], c, j) by {
        lemma_in_debt(t.r, h, cfg, ms[j], d, x, y, k);
        let e = lemma_slot_one(t, h, cfg, ls, ms, j, k);
        lemma_slot_stays(t, h, cfg, ls, ms, j, x, k, c, e);
    }
    c
}

pub proof fn lemma_in_debt(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, y: int, k: int)
    requires
        debt_all(r, h, cfg, l, d, x, y),
        x <= k <= y,
        reads_at(r, k),
    ensures
        until_tick(l, pos(r, k)) is Some,
{
    reveal(debt_all);
}

pub proof fn lemma_slot_stays(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, x: int, k: int, c: ConnId, e: ConnId)
    requires
        told_ok(t, h, cfg, ls, ms),
        0 <= x <= k < t.r.ts.len(),
        leads(t.run, t.units, t.at[x], c, j),
        leads(t.run, t.units, t.at[k], e, j),
        0 <= t.at[x] && t.at[k] <= t.units.len(),
    ensures
        c == e,
{
    hide(server_ok_run);
    reveal(told_ok);
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    assert(t.at[x] <= t.at[k]) by {
        reveal(woven_at_ok);
    }
    lemma_same_slot(h, cfg, t.run, t.units, t.at[x], t.at[k], c, e, j);
}

/// The views of the schedule are the run's, in its order (`fair::woven_at`).
#[verifier::opaque]
pub open spec fn woven_at_ok(t: Told) -> bool {
    &&& t.at.len() == t.r.views.len()
    &&& forall|k: int| 0 <= k < t.at.len() ==> 0 <= #[trigger] t.at[k] < t.run.len() && t.run[t.at[k]] == t.r.views[k]
    &&& forall|j: int, k: int| 0 <= j <= k < t.at.len() ==> #[trigger] t.at[j] <= #[trigger] t.at[k]
    &&& forall|k: int| 0 <= k < t.r.ts.len() ==> clock_first(#[trigger] t.r.ts[k], t.units, t.at[k], t.at[k + 1])
    &&& forall|k: int| 0 <= k < t.r.ts.len() ==> stretch(t.run, t.units, t.at[k], t.at[k + 1], Some(#[trigger] t.r.ts[k]))
    &&& forall|k: int| 0 <= k < t.at.len() ==> polls_end(t.run, t.units, 0, #[trigger] t.at[k])
    &&& forall|k: int| 0 <= k < t.at.len() ==> crate::redue::marked(t.run, t.units, #[trigger] t.at[k])
}

/// `t` is the schedule of a run the server theorem holds of, with history `h`; `ls` are its lives, and `ms` those with loss recovery's
/// acts among them, or without.
#[verifier::opaque]
pub open spec fn told_ok(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    &&& server_ok_run(h, cfg, t.run, t.units)
    &&& lives_are(t.run, t.units, ls) && same_lives(ls, ms)
    // the lives with loss recovery's acts, as the run made them: a full table is theirs (docs/areas/cl-echofull.md)
    &&& ms == crate::woven::whole(t.run, t.units, ls)
    &&& ticks_all(h, ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j])
    &&& over_all(t.r, h) && asides_few(t.r.ts)
    &&& woven_at_ok(t)
}

/// So every bad draw is known to the master.
#[verifier::spinoff_prover]
proof fn lemma_bad_known(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
    ensures
        bad_known(t.r, h, ms),
{
    hide(server_ok_run);
    reveal(told_ok);
    reveal(bad_known);
    let r = t.r;
    lemma_run_len(h, cfg, t.run, t.units);
    assert forall|k: int| 0 <= k < r.ts.len() && is_turn(r, k) && bad_draw(r.views[k], #[trigger] r.views[k + 1]) implies unlucky(h, ms, pos(r, k) + 1) by {
        lemma_step_in(r, h, k);
        assert(r.views.len() == r.ts.len() + 1 && prefix_of(r.views[k].hist, h) && prefix_of(r.views[k + 1].hist, h)) by {
            reveal(over_all);
            reveal(run_in);
        }
        assert(t.run[t.at[k]] == r.views[k] && clock_next(t.run, t.units, t.at[k])) by {
            reveal(woven_at_ok);
            assert(clock_first(r.ts[k], t.units, t.at[k], t.at[k + 1]) && t.at[k + 1] < t.run.len());
        }
        assert(h.take(r.views[k].hist.len() as int) =~= h.subrange(0, r.views[k].hist.len() as int));
        assert(h.take(r.views[k + 1].hist.len() as int) =~= h.subrange(0, r.views[k + 1].hist.len() as int));
        lemma_bad_unlucky(h, cfg, t.run, t.units, ls, t.at[k], r.views[k + 1]);
        lemma_same_unlucky(h, ls, ms, pos(r, k) + 1);
    }
}

/// What a slot owes that is no deadline it owes queued: nothing else is owed.
proof fn lemma_owed_queued(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, x: int, y: int)
    requires
        !by_time(d) && !(d is NewId),
        rests_all(r, h, cfg, ls, l, c, x, y),
    ensures
        uses(d) ==> forall|k: int| x <= k < y && owed_at(r, h, cfg, l, d, k) ==> (#[trigger] r.views[k]).backlog.contains(c),
        !uses(d) ==> forall|k: int| x <= k < y ==> !#[trigger] owed_at(r, h, cfg, l, d, k),
{
    assert forall|k: int| x <= k < y && #[trigger] owed_at(r, h, cfg, l, d, k) implies uses(d) && r.views[k].backlog.contains(c) by {
        assert(reads_at(r, k)) by {
            reveal(owed_at);
        }
        assert(rests(h, cfg, ls, l, r.views[k], c)) by {
            reveal(rests_all);
        }
        lemma_owed_kept(r, h, cfg, ls, l, c, d, k);
    }
    assert forall|k: int| x <= k < y && owed_at(r, h, cfg, l, d, k) implies (#[trigger] r.views[k]).backlog.contains(c) by {}
}

/// The turns with a good draw that a slot waits between two clock reads, for a duty it has at every one between them.
proof fn lemma_few_turns(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, c: ConnId, x: int, y: int, d: Duty, b: nat)
    requires
        over_all(t.r, h),
        c < MAX_CONNS,
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        leads(t.run, t.units, t.at[x], c, j),
        debt_all(t.r, h, cfg, ls[j], d, x, y),
        rests_all(t.r, h, cfg, ls, ls[j], c, x, y),
        !(d is NewId),
        uses(d) ==> done_in(t, h, cfg, ls, j, c, x, y, d),
        by_time(d) ==> ev_now(h[pos(t.r, y)]) < u64::MAX,
        forall|m: int| x <= m <= y && reads_at(t.r, m) ==> (#[trigger] t.r.views[m]).slots.contains_key(c),
        b == rounds(cfg, d),
    ensures
        waited(t.r, h, cfg, ls[j], d, x, y) + 1 + 2 * MAX_CONNS <= stall_turns() * b,
{
    let (r, l) = (t.r, ls[j]);
    lemma_one_round(cfg, d);
    if d is Wake {
        lemma_shut(r, h, cfg, ls, l, c, d, x, y);
    } else if by_time(d) {
        lemma_timed(r, h, cfg, ls, l, c, d, x, y);
    } else {
        lemma_owed_queued(r, h, cfg, ls, l, c, d, x, y);
        if uses(d) {
            lemma_queued(r, h, cfg, l, c, d, x, y);
            reveal(done_in);
            lemma_rounds(tries(r, h, cfg, l, c, d, x, y, false), b, waited(r, h, cfg, l, d, x, y));
        } else {
            lemma_never(r, h, cfg, l, d, x, y);
        }
    }
    assert(1024 * b >= 1024) by (nonlinear_arith)
        requires
            b >= 1,
    ;
}

/// The same, from the slot's own premises to the lives'.
proof fn lemma_few_of(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, x: int, y: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        over_all(t.r, h),
        slots_rest(t, h, cfg, ms),
        uses(d) ==> done_soon(t, h, cfg, ms),
        0 <= j < ms.len(),
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        debt_all(t.r, h, cfg, ms[j], d, x, y),
        by_time(d) ==> ev_now(h[pos(t.r, y)]) < u64::MAX,
        !(d is NewId),
    ensures
        waited(t.r, h, cfg, ms[j], d, x, y) + 1 + 2 * MAX_CONNS <= stall_turns() * rounds(cfg, d),
{
    let c = lemma_slot_there(t, h, cfg, ls, ms, j, x, y, d);
    assert(leads(t.run, t.units, t.at[x], c, j));
    assert(rests_all(t.r, h, cfg, ms, ms[j], c, x, y)) by {
        reveal(rests_all);
        reveal(slots_rest);
        assert forall|k: int| x <= k <= y && reads_at(t.r, k) implies rests(h, cfg, ms, ms[j], #[trigger] t.r.views[k], c) by {
            assert(leads(t.run, t.units, t.at[k], c, j));
        }
    }
    assert(uses(d) ==> done_in(t, h, cfg, ms, j, c, x, y, d)) by {
        reveal(done_soon);
    }
    assert forall|m: int| x <= m <= y && reads_at(t.r, m) implies (#[trigger] t.r.views[m]).slots.contains_key(c) by {
        assert(leads(t.run, t.units, t.at[m], c, j));
        assert(t.run[t.at[m]] == t.r.views[m]) by {
            reveal(told_ok);
            reveal(woven_at_ok);
            reveal(over_all);
        }
    }
    lemma_few_turns(t, h, cfg, ms, j, c, x, y, d, rounds(cfg, d));
}

/// **E6 of one duty.** From clock read `m` to clock read `n` life `j` has `d` to do; then the turns between in which it could have done
/// it are few. (At the clock's last value, 2^64 - 1 microseconds, no timer could be moved past it; it is never read: `lemma_clock_ends`.)
pub proof fn lemma_moves(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        slots_rest(t, h, cfg, ms),
        uses(d) ==> done_soon(t, h, cfg, ms),
        0 <= j < ms.len(),
        by_time(d) && 0 <= n < clocks(h).len() ==> ev_now(h[clocks(h)[n]]) < u64::MAX,
    ensures
        moves(h, cfg, ms, j, m, n, d),
{
    let ck = clocks(h);
    let r = t.r;
    if 0 <= m <= n < ck.len() && (forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, ms[j], ck[k], d)) {
        lemma_moves_in(t, h, cfg, ls, ms, j, m, n, d);
    }
}

proof fn lemma_moves_in(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        slots_rest(t, h, cfg, ms),
        uses(d) ==> done_soon(t, h, cfg, ms),
        0 <= j < ms.len(),
        0 <= m <= n < clocks(h).len(),
        by_time(d) ==> ev_now(h[clocks(h)[n]]) < u64::MAX,
        forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, ms[j], clocks(h)[k], d),
    ensures
        chances(h, cfg, ms, j, m, n, d) <= stall_turns() * rounds(cfg, d),
{
    let ck = clocks(h);
    let r = t.r;
    assert(over_all(r, h) && asides_few(r.ts)) by {
        reveal(told_ok);
    }
    lemma_clocks(h);
    if d is NewId {
        lemma_new_none(t, h, cfg, ls, ms, j, m, n, d);
        return;
    }
    let x = lemma_clock_step(r, h, ck[m]);
    let y = lemma_clock_step(r, h, ck[n]);
    lemma_bad_known(t, h, cfg, ls, ms);
    lemma_chances(r, h, cfg, ms, j, d, m, n, x, y);
    lemma_debt_steps(r, h, cfg, ms[j], d, m, n, x, y);
    lemma_asides_in(r, x, y);
    lemma_few_of(t, h, cfg, ls, ms, j, x, y, d);
}

/// A new connection ID is owed at no clock read but where it may be left: the server has nothing in hand that would issue one.
proof fn lemma_new_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        slots_rest(t, h, cfg, ms),
        0 <= j < ms.len(),
        0 <= m <= n < clocks(h).len(),
        d is NewId,
    ensures
        chances(h, cfg, ms, j, m, n, d) == 0,
    decreases n - m,
{
    if m < n {
        lemma_new_none(t, h, cfg, ls, ms, j, m, n - 1, d);
        let at = clocks(h)[n - 1];
        if owes_at(h, cfg, ms[j], at, d) {
            let r = t.r;
            assert(over_all(r, h)) by {
                reveal(told_ok);
            }
            lemma_clocks(h);
            let s = lemma_clock_step(r, h, at);
            let c = lemma_slot_one(t, h, cfg, ls, ms, j, s);
            let v = r.views[s];
            assert(rests(h, cfg, ms, ms[j], v, c)) by {
                reveal(slots_rest);
            }
            lemma_debt_until(h.take(at), cfg, ms[j], until_tick(ms[j], at)->0, Some(ev_now(h[at])), timer_of(v, c), d);
            assert(owing(h, cfg, ms[j], at, timer_of(v, c), d)) by {
                reveal(owing);
            }
            reveal(rests);
        }
    }
}

/// The sum: a wait of 204 turns for each pump, one more, and the asides.
proof fn lemma_rounds(q: nat, b: nat, w: nat)
    requires
        q + 2 <= 5 * b,
        w < round() * (q + 1),
    ensures
        w + 1 + 2 * MAX_CONNS <= stall_turns() * b,
{
    assert(204 * (q + 1) <= 204 * (5 * b - 1)) by (nonlinear_arith)
        requires
            q + 2 <= 5 * b,
    ;
}

/// Turns at which nothing is owed are none.
proof fn lemma_never(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, x: int, y: int)
    requires
        forall|k: int| x <= k < y ==> !#[trigger] owed_at(r, h, cfg, l, d, k),
    ensures
        waited(r, h, cfg, l, d, x, y) == 0,
    decreases y - x,
{
    if x < y {
        lemma_never(r, h, cfg, l, d, x + 1, y);
    }
}

/// What is owed at a clock read and is no deadline was owed before it, whatever the timer.
proof fn lemma_owed_kept(r: Run, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, c: ConnId, d: Duty, k: int)
    requires
        owed_at(r, h, cfg, l, d, k),
        !by_time(d) && !(d is NewId),
        rests(h, cfg, ls, l, r.views[k], c),
    ensures
        uses(d) && r.views[k].backlog.contains(c),
{
    reveal(owed_at);
    let v = r.views[k];
    let n = pos(r, k);
    lemma_debt_until(h.take(n), cfg, l, until_tick(l, n)->0, Some(ev_now(h[n])), timer_of(v, c), d);
    assert(owing(h, cfg, l, n, timer_of(v, c), d)) by {
        reveal(owing);
    }
    reveal(rests);
}

/// In debt at each clock read is in debt at each step that reads the clock.
proof fn lemma_debt_steps(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, m: int, n: int, x: int, y: int)
    requires
        over_all(r, h),
        0 <= m <= n < clocks(h).len(),
        reads_at(r, x) && pos(r, x) == clocks(h)[m],
        reads_at(r, y) && pos(r, y) == clocks(h)[n],
        forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, l, clocks(h)[k], d),
    ensures
        debt_all(r, h, cfg, l, d, x, y),
{
    let ck = clocks(h);
    lemma_clocks(h);
    reveal(debt_all);
    assert forall|k: int| x <= k <= y && reads_at(r, k) implies in_debt(h, cfg, l, #[trigger] pos(r, k), d) by {
        lemma_step_in(r, h, k);
        lemma_pos_up(r, h, x, k);
        lemma_pos_up(r, h, k, y);
        let i = choose|i: int| 0 <= i < ck.len() && ck[i] == pos(r, k);
        assert(m <= i <= n);
        assert(in_debt(h, cfg, l, ck[i], d));
    }
}

/// E6 of every life and every duty.
pub open spec fn all_move(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, m: int, n: int, d: Duty| 0 <= j < ls.len() ==> #[trigger] moves(h, cfg, ls, j, m, n, d)
}

/// No turn has the clock's last value for its time: no read is it (`clock_ok`), and a turn's time is one that was read.
pub proof fn lemma_clock_ends(h: Seq<Ev>, at: int)
    requires
        one_clock(h),
        0 <= at < h.len(),
        h[0] is Start,
    ensures
        ev_now(h[tick_of(h, at)]) < u64::MAX,
    decreases at,
{
    if at > 0 {
        lemma_clock_ends(h, at - 1);
        assert(clock_ok(h, at));
    }
}

/// The schedule `r` of the server's own account `y` (`story::accounted_by`): `Server` keeps both, of one run.
pub open spec fn told_of(r: Run, y: Story) -> Told {
    Told { r, run: y.run, units: y.units, at: choose|at: Seq<int>| #[trigger] woven_at(r, y.run, y.units, at) }
}

/// **Clause E6 over the lives.** The server's schedule and its account, as it keeps them; of the lives, that each rests where the server
/// has nothing in hand for it (`lives_asleep`: `asleep_ok`); that the bytes that came in and the requests are done with after a few
/// pumps, `soon::lemma_done_soon` proves. Then no connection that has something to do waits longer than the
/// master allows (`master::moves`).
pub proof fn theorem_moves(r: Run, v: SpecServer, next: bool, y: Story)
    requires
        run_at(r, v, next),
        woven(r, y.run, y.units),
        accounted_by(v.hist, v.cfg, y),
        asides_few(r.ts),
        lives_asleep(told_of(r, y), v.hist, v.cfg, y.whole()),
        params_ok(v.cfg) && crate::tp_ids::params_wide(v.cfg),
    ensures
        all_move(v.hist, v.cfg, y.whole()),
{
    let (h, cfg, t, ms) = (v.hist, v.cfg, told_of(r, y), y.whole());
    lemma_told_ok(r, v, next, y);
    lemma_slots_rest(t, h, cfg, ms);
    crate::soon::lemma_done_soon(t, h, cfg, y.ls, ms);
    lemma_account_lives(h, cfg, y);
    lemma_clocks(h);
    assert forall|x: int| 0 <= x < h.len() && #[trigger] h[x] is Clock implies ev_now(h[x]) < u64::MAX by {
        lemma_clock_ends(h, x);
    }
    assert forall|j: int, m: int, n: int, d: Duty| 0 <= j < ms.len() implies #[trigger] moves(h, cfg, ms, j, m, n, d) by {
        lemma_moves(t, h, cfg, y.ls, ms, j, m, n, d);
    }
}

/// What the server keeps is what the clause's proof needs of the schedule.
#[verifier::spinoff_prover]
pub proof fn lemma_told_ok(r: Run, v: SpecServer, next: bool, y: Story)
    requires
        run_at(r, v, next),
        woven(r, y.run, y.units),
        accounted_by(v.hist, v.cfg, y),
        asides_few(r.ts),
    ensures
        told_ok(told_of(r, y), v.hist, v.cfg, y.ls, y.whole()),
{
    let (h, t) = (v.hist, told_of(r, y));
    assert(over_all(r, h)) by {
        theorem_timers(r, v, next);
        lemma_run_in(r, v, next);
        reveal(run_at);
        reveal(over_all);
        reveal(woven);
        reveal(run_fair);
    }
    assert(woven_at_ok(t)) by {
        reveal(woven);
        reveal(woven_at_ok);
        assert(woven_at(r, y.run, y.units, t.at));
        assert forall|k: int| 0 <= k < t.at.len() implies polls_end(t.run, t.units, 0, #[trigger] t.at[k]) by {
            crate::flushed::lemma_flushed_polls(t.run, t.units, t.at[k]);
        }
    }
    lemma_account_lives(h, v.cfg, y);
    reveal(told_ok);
}

/// Of the account, the lives and their clock reads.
proof fn lemma_account_lives(h: Seq<Ev>, cfg: SpecConfig, y: Story)
    requires
        accounted_by(h, cfg, y),
    ensures
        begins_with(h, cfg) && one_clock(h),
        server_ok_run(h, cfg, y.run, y.units),
        lives_are(y.run, y.units, y.ls) && same_lives(y.ls, y.whole()),
        ticks_all(h, y.ls),
        forall|j: int| 0 <= j < y.ls.len() ==> life_timed(h, #[trigger] y.ls[j]),
        forall|j: int| 0 <= j < y.whole().len() ==> life_timed(h, #[trigger] y.whole()[j]),
{
    reveal(accounted_by);
    reveal(crate::outs::lives_told);
    reveal(ticks_all);
}

} // verus!
