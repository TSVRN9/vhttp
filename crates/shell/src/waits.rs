//! Clause E6 as one bound: how many turns any connection waits, whatever the others do (`no_wait_over`). It joins the three
//! bounds of `crate::fair` over one count, that of all turns, and says what a bad draw costs: the turns that found no fresh
//! connection IDs, or the same one twice, are read off the history (`bad_draw`), and each may add one round of 204
//! turns. A draw is 1158 random bytes, so such a turn needs 8 of them
//! to come twice, or to be a connection ID already in the table.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::fair::*;
#[allow(unused_imports)]
use crate::theorem::{Ev, SpecServer};
#[cfg(verus_keep_ghost)]
use crate::theorem::{pools_clash, starved};
#[cfg(verus_keep_ghost)]
use crate::units::{slot_due, timer_due};
#[cfg(verus_keep_ghost)]
use crate::wake::timer_served;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};

verus! {

/// Turns enough for every place of the backlog (`2 * i + 2` for place `i`), and so for every slot's timer and the socket.
pub open spec fn round() -> nat {
    2 * MAX_CONNS as nat
}

/// The turn from `v0` to `v1` drew no fresh connection IDs for its timer or its work, or the same one in both its pools.
pub open spec fn bad_draw(v0: SpecServer, v1: SpecServer) -> bool {
    let n = v0.hist.len() as int;
    v1.hist.len() > n + 1 && (v1.hist[n + 1] matches Ev::Rand { bytes } && {
        ||| starved(bytes, v0.route, None)
        ||| work_starved(v0, timer_due(v0, v1.last_now), bytes)
        ||| pools_clash(first_of(bytes), second_of(bytes))
    })
}

/// Step `k` of `r` is a turn, no aside.
pub open spec fn is_turn(r: Run, k: int) -> bool {
    !(r.ts[k].src is Aside)
}

/// The turns among the steps `m` to `n` of `r`.
pub open spec fn turns(r: Run, m: int, n: int) -> nat
    decreases n - m,
{
    if m >= n {
        0
    } else {
        turns(r, m + 1, n) + if is_turn(r, m) {
            1nat
        } else {
            0nat
        }
    }
}

/// Those of them with a bad draw.
pub open spec fn bad_draws(r: Run, m: int, n: int) -> nat
    decreases n - m,
{
    if m >= n {
        0
    } else {
        bad_draws(r, m + 1, n) + if is_turn(r, m) && bad_draw(r.views[m], r.views[m + 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// Connection `c` was served in the backlog between steps `m` and `n`: a turn there is labelled with it, and `compose::stretch`
/// ties the label to the run (`woven`). Its backlog step made progress (`pump_step`), and the calls after it answered its next
/// request if one was due and, if it was Closed, dropped its slot unless a backlog is left (`units::tail_served`).
pub open spec fn pumped_in(r: Run, m: int, n: int, c: ConnId) -> bool {
    exists|k: int| m <= k < n && (#[trigger] r.ts[k]).pumped == Some(c)
}

/// At some view from `m` to `n` slot `c` has no timer due.
pub open spec fn undue_in(r: Run, m: int, n: int, c: ConnId) -> bool {
    exists|k: int| m <= k <= n && !slot_due(#[trigger] r.views[k], c, r.views[k].last_now)
}

/// Between steps `m` and `n` a turn took a datagram, or asked the socket and got none.
pub open spec fn socket_in(r: Run, m: int, n: int) -> bool {
    exists|k: int| m <= k < n && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].found_none())
}

/// Connection `c`, as it was at view `m`, had its turn by view `n` at each of the three things a turn chooses between: its place in
/// the backlog, if it had one, came up and it was served there; no timer of its stayed due; and the socket, where its datagrams
/// are, was asked. Its output is not one of them: at every view a connection is as a transmit poll left it that found nothing to
/// send (`flushed`), and that such a poll keeps nothing back unduly is clause E1's.
pub open spec fn served_in(r: Run, m: int, n: int, c: ConnId) -> bool {
    &&& r.views[m].backlog.contains(c) ==> pumped_in(r, m, n, c)
    &&& undue_in(r, m, n, c)
    &&& socket_in(r, m, n)
}

/// Clause E6: no connection waits longer than `round()` turns (204), and as many more for each bad draw among them, whatever
/// the other connections do. (At the clock's last value, 2^64 - 1 microseconds, no timer can be moved past it.)
/// It counts turns. An aside (`Server::stop`, or a stopping server's `Server::part`) is none; `few_asides` bounds them.
#[verifier::opaque]
pub open spec fn no_wait_over(r: Run) -> bool {
    forall|m: int, n: int, c: ConnId|
        0 <= m <= n <= r.ts.len() && c < MAX_CONNS && r.views[n].last_now < u64::MAX && turns(r, m, n) >= round() * (bad_draws(
            r,
            m,
            n,
        ) + 1) ==> #[trigger] served_in(r, m, n, c)
}

/// The asides are no more than the turns, and one: any stretch of the run is at most `2 * turns + 1` steps long.
#[verifier::opaque]
pub open spec fn few_asides(r: Run) -> bool {
    forall|m: int, n: int| 0 <= m <= n <= r.ts.len() ==> n - m <= 2 * #[trigger] turns(r, m, n) + 1
}

pub proof fn theorem_few_asides(r: Run)
    requires
        asides_apart(r.ts),
    ensures
        few_asides(r),
{
    reveal(few_asides);
    assert forall|m: int, n: int| 0 <= m <= n <= r.ts.len() implies n - m <= 2 * #[trigger] turns(r, m, n) + 1 by {
        lemma_few_asides(r, m, n);
    }
}

proof fn lemma_few_asides(r: Run, m: int, n: int)
    requires
        asides_apart(r.ts),
        0 <= m <= n <= r.ts.len(),
    ensures
        n - m <= 2 * turns(r, m, n) + if m < n && !is_turn(r, m) { 1int } else { 0int },
    decreases n - m,
{
    if m < n {
        lemma_few_asides(r, m + 1, n);
        reveal(asides_apart);
        if m + 1 < n {
            assert(!both_aside(r.ts, m));
        }
    }
}

/// What the run says of its step `k`.
proof fn lemma_step(r: Run, k: int)
    requires
        run_fair(r),
        0 <= k < r.ts.len(),
    ensures
        step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]),
        r.views[k].last_now <= r.views[k + 1].last_now,
        is_turn(r, k) ==> turn_tied(r.views[k], r.views[k + 1], r.ts[k]),
        r.ts[k].starved || r.ts[k].src is Timer ==> is_turn(r, k) && bad_draw(r.views[k], r.views[k + 1]),
        r.ts[k].starved ==> !(r.ts[k].src is Timer),
{
    reveal(run_fair);
    assert(step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]));
    reveal(step_fair);
    reveal(aside_ok);
    reveal(turn_tied);
    reveal(turn_fair);
}

proof fn lemma_split(r: Run, m: int, p: int, n: int)
    requires
        m <= p <= n,
    ensures
        turns(r, m, n) == turns(r, m, p) + turns(r, p, n),
        bad_draws(r, m, n) == bad_draws(r, m, p) + bad_draws(r, p, n),
    decreases p - m,
{
    if m < p {
        lemma_split(r, m + 1, p, n);
    }
}

/// `turns` counts as `fair::turn_count` does.
proof fn lemma_turns_count(r: Run, m: int, n: int)
    requires
        0 <= m <= n <= r.ts.len(),
    ensures
        turn_count(r.ts.take(n)) == turn_count(r.ts.take(m)) + turns(r, m, n),
    decreases n - m,
{
    if m < n {
        lemma_turns_count(r, m + 1, n);
        assert(r.ts.take(m + 1) =~= r.ts.take(m).push(r.ts[m]));
        lemma_count_push(r.ts.take(m), r.ts[m]);
    }
}

/// The step after which `x` turns have passed since `m`.
proof fn lemma_turns_reach(r: Run, m: int, n: int, x: nat) -> (p: int)
    requires
        m <= n,
        turns(r, m, n) >= x,
    ensures
        m <= p <= n,
        turns(r, m, p) == x,
    decreases n - m,
{
    if turns(r, m, n) == x {
        n
    } else {
        lemma_split(r, m, n - 1, n);
        reveal_with_fuel(turns, 2);
        lemma_turns_reach(r, m, n - 1, x)
    }
}

/// A connection at place `i`: each turn brings it on, and a bad draw costs two.
proof fn lemma_wait_backlog(r: Run, m: int, n: int, c: ConnId, i: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
        waits(r.views[m].backlog, c, i),
        turns(r, m, n) >= wait_left(i, r.nexts[m]) + 2 * bad_draws(r, m, n),
    ensures
        pumped_in(r, m, n, c),
    decreases n - m,
{
    assert(m < n);
    if r.ts[m].pumped != Some(c) {
        lemma_step(r, m);
        let j = lemma_turn_waits(r.views[m], r.nexts[m], r.ts[m], r.views[m + 1], r.nexts[m + 1], c, i);
        let one = seq![r.ts[m]];
        assert(worked(one) == if r.ts[m].src is Timer || r.ts[m].src is Aside { 0nat } else { 1nat }) by {
            reveal_with_fuel(worked, 2);
            assert(one.drop_first().len() == 0);
        }
        assert(turns(r, m, n) == turns(r, m + 1, n) + if is_turn(r, m) { 1nat } else { 0nat });
        assert(bad_draws(r, m, n) >= bad_draws(r, m + 1, n) + if r.ts[m].starved || r.ts[m].src is Timer { 1nat } else { 0nat });
        lemma_wait_backlog(r, m + 1, n, c, j);
        let k = choose|k: int| m + 1 <= k < n && (#[trigger] r.ts[k]).pumped == Some(c);
        assert(m <= k < n);
    }
}

/// The turns that did no work had a bad draw.
proof fn lemma_worked(r: Run, m: int, n: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
    ensures
        worked(r.ts.subrange(m, n)) + bad_draws(r, m, n) >= turns(r, m, n),
    decreases n - m,
{
    if m < n {
        lemma_step(r, m);
        lemma_worked(r, m + 1, n);
        assert(r.ts.subrange(m, n).drop_first() =~= r.ts.subrange(m + 1, n));
    }
}

/// Of the rounds of `MAX_CONNS` turns one has no bad draw, and the turn in it that looks at slot `c` leaves it not due.
proof fn lemma_wait_timer(r: Run, m: int, n: int, c: ConnId)
    requires
        run_fair(r),
        timers_looked(r),
        0 <= m <= n <= r.ts.len(),
        c < MAX_CONNS,
        r.views[n].last_now < u64::MAX,
        turns(r, m, n) >= MAX_CONNS * (bad_draws(r, m, n) + 1),
    ensures
        undue_in(r, m, n, c),
    decreases bad_draws(r, m, n),
{
    let p = lemma_turns_reach(r, m, n, MAX_CONNS as nat);
    lemma_split(r, m, p, n);
    lemma_turns_count(r, m, p);
    assert(looked_in(r, m, p, c)) by {
        reveal(timers_looked);
    }
    let k = choose|k: int| m <= k < p && !((#[trigger] r.ts[k]).src is Aside) && slot_looked(r.views[k], r.views[k + 1], c);
    lemma_step(r, k);
    lemma_clock_up(r, k + 1, n);
    if bad_draw(r.views[k], r.views[k + 1]) {
        lemma_split(r, m, k, p);
        assert(bad_draws(r, k, p) >= 1);
        assert(MAX_CONNS * (bad_draws(r, m, n) + 1) >= MAX_CONNS * (bad_draws(r, p, n) + 1) + MAX_CONNS) by (nonlinear_arith)
            requires
                bad_draws(r, m, n) >= bad_draws(r, p, n) + 1,
        ;
        lemma_wait_timer(r, p, n, c);
        let j = choose|j: int| p <= j <= n && !slot_due(#[trigger] r.views[j], c, r.views[j].last_now);
        assert(m <= j <= n);
    } else if timer_served(r.views[k], r.views[k + 1], c) {
        assert(!slot_due(r.views[k + 1], c, r.views[k + 1].last_now));
    } else {
        assert(!slot_due(r.views[k], c, r.views[k].last_now));
    }
}

/// The clock never goes back.
proof fn lemma_clock_up(r: Run, m: int, n: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
    ensures
        r.views[m].last_now <= r.views[n].last_now,
    decreases n - m,
{
    if m < n {
        lemma_step(r, m);
        lemma_clock_up(r, m + 1, n);
    }
}

pub proof fn theorem_waits(r: Run)
    requires
        run_fair(r),
        timers_looked(r),
        socket_asked(r),
        forall|k: int| 0 <= k < r.views.len() ==> view_sound(#[trigger] r.views[k]),
    ensures
        no_wait_over(r),
{
    reveal(no_wait_over);
    assert forall|m: int, n: int, c: ConnId|
        0 <= m <= n <= r.ts.len() && c < MAX_CONNS && r.views[n].last_now < u64::MAX && turns(r, m, n) >= round() * (bad_draws(
            r,
            m,
            n,
        ) + 1) implies #[trigger] served_in(r, m, n, c) by {
        let b = bad_draws(r, m, n);
        assert(round() * (b + 1) == 204 * b + 204 && MAX_CONNS * (b + 1) == 102 * b + 102) by (nonlinear_arith)
            requires
                round() == 204,
                MAX_CONNS == 102,
        ;
        assert(r.views.len() == r.ts.len() + 1) by {
            reveal(run_fair);
        }
        assert(view_sound(r.views[m]));
        if r.views[m].backlog.contains(c) {
            let i = choose|i: int| 0 <= i < r.views[m].backlog.len() && r.views[m].backlog[i] == c;
            assert(waits(r.views[m].backlog, c, i));
            lemma_wait_backlog(r, m, n, c, i);
        }
        lemma_wait_timer(r, m, n, c);
        lemma_worked(r, m, n);
        assert(worked(r.ts.subrange(m, n)) >= 2);
        assert(socket_in(r, m, n)) by {
            reveal(socket_asked);
        }
    }
}

} // verus!
