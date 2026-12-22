//! The turn's schedule and what it gives over a run (docs/master-theorem.md, clause E6): the backlog and the datagrams
//! alternate, so while no timer is due neither waits for the other for more than one unit.
//! - `turn_fair`: one turn. `Server::turn` ensures it.
//! - `backlog_served`, over the whole run (`turn` ensures it, and the next one): a connection at place `i` of the
//!   backlog ring is served within `2 * i + 2` turns that are no timer's, whatever the other connections do, unless one
//!   of those turns found no fresh connection IDs (`starved`).
//! - `socket_asked`: of any two turns that are no timer's, one takes a datagram or finds the socket empty.
//! A due timer still goes before both (`wake::woke_ok`), and turns it takes are not counted here.
//!
//! Why alternation: one unit each is the least wait either side can give the other, and it needs one bit of state.
use vstd::prelude::*;

#[allow(unused_imports)]
use quic::route::ConnId;

verus! {

/// What a turn's unit was.
pub enum Src {
    Timer,
    Backlog,
    Datagram,
    /// No timer due, nothing backlogged, nothing received.
    Nothing,
}

/// One turn, as the schedule sees it.
pub ghost struct Turn {
    pub src: Src,
    /// The connection the unit served, if any.
    pub slot: Option<ConnId>,
    /// The backlog ring between the unit and the transmit.
    pub mid: Seq<ConnId>,
    /// The turn asked the socket and got nothing it could take.
    pub empty: bool,
    /// The unit was put off: its random pool gave no fresh connection IDs (`theorem::starved`).
    pub starved: bool,
}

/// Ring `b` is `a` with its head `c` taken out, and perhaps queued again.
pub open spec fn ring_popped(a: Seq<ConnId>, b: Seq<ConnId>, c: ConnId) -> bool {
    &&& a.len() > 0 && a[0] == c
    &&& b == a.drop_first() || b == a.drop_first().push(c)
}

/// What serving `slot` may do to the ring: queue it at the end, or take it from the head. No other connection moves back.
pub open spec fn ring_moved(a: Seq<ConnId>, b: Seq<ConnId>, slot: Option<ConnId>) -> bool {
    match slot {
        Some(c) => b == a || b == a.push(c) || ring_popped(a, b, c),
        None => b == a,
    }
}

/// The slot a unit served, from its result `r0`, its tail's slot `r1` and the ring before and after: a connection that was
/// dropped is served too.
pub open spec fn served(r0: Option<ConnId>, r1: ConnId, a: Seq<ConnId>, b: Seq<ConnId>) -> Option<ConnId> {
    if r0 is Some || a == b {
        r0
    } else {
        Some(r1)
    }
}

/// Whose turn it is after a unit `src`: a backlog step hands over to the datagrams, a datagram to the backlog.
pub open spec fn next_after(src: Src, an: bool) -> bool {
    match src {
        Src::Backlog => true,
        Src::Datagram => false,
        _ => an,
    }
}

/// One turn's schedule: ring `a` and `an` (it is the datagrams' turn) before, `z` and `zn` after; `due`: a timer was due.
#[verifier::opaque]
pub open spec fn turn_fair(a: Seq<ConnId>, an: bool, due: bool, t: Turn, z: Seq<ConnId>, zn: bool) -> bool {
    // a due timer goes first
    &&& t.src is Timer <==> due
    // then the backlog, but for a datagram on the datagrams' turn
    &&& !due && a.len() > 0 ==> t.src is Backlog || an && t.src is Datagram
    // on the datagrams' turn the socket was asked
    &&& !due && an ==> t.src is Datagram || t.empty
    // and so it was by a turn with nothing to do
    &&& t.src is Nothing ==> t.empty
    // a backlog step serves the ring's head
    &&& t.src is Backlog && !t.starved ==> a.len() > 0 && t.slot == Some(a[0]) && ring_popped(a, t.mid, a[0])
    &&& ring_moved(a, t.mid, t.slot)
    &&& ring_moved(t.mid, z, t.slot)
    &&& zn == next_after(t.src, an)
}

/// The turn as its unit leaves it: the unit was `src`, with result `r0`, `r1`, and moved the ring from `a` to `b`.
pub open spec fn turn_of_unit(src: Src, r0: Option<ConnId>, r1: ConnId, a: Seq<ConnId>, b: Seq<ConnId>, empty: bool) -> Turn {
    let head = ring_popped(a, b, r1);
    Turn {
        src,
        slot: match src {
            Src::Backlog => if head { Some(r1) } else { None },
            _ => served(r0, r1, a, b),
        },
        mid: b,
        empty,
        starved: src is Backlog && !head,
    }
}

/// The schedule's part of a turn's unit: which unit ran (`held`: a datagram was there), and what it did to the ring.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_fair(
    a: Seq<ConnId>,
    an: bool,
    due: bool,
    held: bool,
    empty: bool,
    src: Src,
    r0: Option<ConnId>,
    r1: ConnId,
    b: Seq<ConnId>,
)
    requires
        src is Timer <==> due,
        src is Backlog ==> a.len() > 0 && !(an && held) && (ring_popped(a, b, r1) || a == b && r0 is None),
        src is Datagram ==> held && (a.len() == 0 || an),
        src is Nothing ==> !held && a.len() == 0 && a == b && r0 is None,
        !due && (an || a.len() == 0) ==> held || empty,
        src is Timer || src is Datagram ==> ring_moved(a, b, served(r0, r1, a, b)),
        src is Backlog ==> (r0 matches Some(c) ==> c == r1),
    ensures
        ({
            let t = turn_of_unit(src, r0, r1, a, b, empty);
            turn_fair(a, an, due, t, b, next_after(src, an)) && t.mid == b && (r0 is Some ==> t.slot == r0)
        }),
{
    reveal(turn_fair);
}

/// A run of turns: `rings[k]` and `nexts[k]` before turn `k`, `ts[k]` the turn.
pub ghost struct Run {
    pub rings: Seq<Seq<ConnId>>,
    pub nexts: Seq<bool>,
    pub ts: Seq<Turn>,
}

#[verifier::opaque]
pub open spec fn run_fair(r: Run) -> bool {
    &&& r.rings.len() == r.ts.len() + 1
    &&& r.nexts.len() == r.ts.len() + 1
    &&& forall|k: int|
        0 <= k < r.ts.len() ==> turn_fair(
            r.rings[k],
            r.nexts[k],
            (#[trigger] r.ts[k]).src is Timer,
            r.ts[k],
            r.rings[k + 1],
            r.nexts[k + 1],
        )
}

/// `r` with one more turn.
pub open spec fn run_push(r: Run, t: Turn, ring: Seq<ConnId>, next: bool) -> Run {
    Run { rings: r.rings.push(ring), nexts: r.nexts.push(next), ts: r.ts.push(t) }
}

/// The turns `m` to `n` of `r`.
pub open spec fn run_part(r: Run, m: int, n: int) -> Run {
    Run { rings: r.rings.subrange(m, n + 1), nexts: r.nexts.subrange(m, n + 1), ts: r.ts.subrange(m, n) }
}

/// No unit of `ts` was put off for want of connection IDs.
pub open spec fn none_starved(ts: Seq<Turn>) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> !(#[trigger] ts[k]).starved
}

/// E6 over the run, the backlog: from any turn `m` on, a connection at place `i` of the ring is served before `2 * i + 2`
/// turns that are no timer's have passed.
#[verifier::opaque]
pub open spec fn backlog_served(r: Run) -> bool {
    forall|m: int, n: int, d: ConnId, i: int|
        0 <= m <= n <= r.ts.len() && #[trigger] waits(r.rings[m], d, i) && none_starved(r.ts.subrange(m, n)) && #[trigger] untimed(
            r.ts.subrange(m, n),
        ) >= 2 * i + 2 ==> exists|k: int| m <= k < n && (#[trigger] r.ts[k]).slot == Some(d)
}

/// E6 over the run, the datagrams: of any two turns that are no timer's, one takes a datagram or finds the socket empty.
#[verifier::opaque]
pub open spec fn socket_asked(r: Run) -> bool {
    forall|m: int, n: int|
        0 <= m <= n <= r.ts.len() && #[trigger] untimed(r.ts.subrange(m, n)) >= 2 ==> exists|k: int|
            m <= k < n && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].empty)
}

/// The turns among `ts` that were no timer's.
pub open spec fn untimed(ts: Seq<Turn>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        untimed(ts.drop_first()) + if ts[0].src is Timer {
            0nat
        } else {
            1nat
        }
    }
}

/// Connection `d` waits at place `i` of the ring.
pub open spec fn waits(ring: Seq<ConnId>, d: ConnId, i: int) -> bool {
    0 <= i < ring.len() && ring[i] == d
}

/// Another connection's service moves `d` up or leaves it.
proof fn lemma_moved(a: Seq<ConnId>, b: Seq<ConnId>, slot: Option<ConnId>, d: ConnId, i: int) -> (j: int)
    requires
        ring_moved(a, b, slot),
        waits(a, d, i),
        slot != Some(d),
    ensures
        waits(b, d, j),
        i - 1 <= j <= i,
        slot matches Some(c) && ring_popped(a, b, c) && b != a && b != a.push(c) ==> j == i - 1,
{
    if b == a || (slot matches Some(c) && b == a.push(c)) {
        i
    } else {
        i - 1
    }
}

/// The turns `d` has still to wait at place `i`, one less on the backlog's turn.
pub open spec fn wait_left(i: int, next: bool) -> int {
    2 * i + 1 + if next {
        1int
    } else {
        0
    }
}

/// One turn that does not serve `d`: it still waits, and for less after a turn that was no timer's.
proof fn lemma_turn_waits(a: Seq<ConnId>, an: bool, t: Turn, z: Seq<ConnId>, zn: bool, d: ConnId, i: int) -> (j: int)
    requires
        turn_fair(a, an, t.src is Timer, t, z, zn),
        waits(a, d, i),
        t.slot != Some(d),
        !t.starved,
    ensures
        waits(z, d, j),
        wait_left(j, zn) + (if t.src is Timer { 0int } else { 1int }) <= wait_left(i, an),
{
    reveal(turn_fair);
    if t.src is Backlog {
        assert(a[0] != d);
        assert(t.mid[i - 1] == d);
        lemma_moved(t.mid, z, t.slot, d, i - 1)
    } else {
        let m = lemma_moved(a, t.mid, t.slot, d, i);
        lemma_moved(t.mid, z, t.slot, d, m)
    }
}

proof fn lemma_backlog_served(r: Run, d: ConnId, i: int)
    requires
        run_fair(r),
        waits(r.rings[0], d, i),
        forall|k: int| 0 <= k < r.ts.len() ==> !(#[trigger] r.ts[k]).starved,
        untimed(r.ts) >= wait_left(i, r.nexts[0]),
    ensures
        exists|k: int| 0 <= k < r.ts.len() && (#[trigger] r.ts[k]).slot == Some(d),
    decreases r.ts.len(),
{
    reveal(run_fair);
    reveal(turn_fair);
    assert(r.ts.len() > 0);
    if r.ts[0].slot != Some(d) {
        let j = lemma_turn_waits(r.rings[0], r.nexts[0], r.ts[0], r.rings[1], r.nexts[1], d, i);
        let q = run_part(r, 1, r.ts.len() as int);
        let us = q.ts;
        assert(us =~= r.ts.drop_first());
        lemma_part(r, 1, r.ts.len() as int);
        assert forall|k: int| 0 <= k < us.len() implies !(#[trigger] us[k]).starved by {
            assert(us[k] == r.ts[k + 1]);
        }
        lemma_backlog_served(q, d, j);
        let k = choose|k: int| 0 <= k < us.len() && (#[trigger] us[k]).slot == Some(d);
        assert(r.ts[k + 1].slot == Some(d));
    }
}

proof fn lemma_socket_asked(r: Run)
    requires
        run_fair(r),
        untimed(r.ts) >= if r.nexts[0] { 1nat } else { 2nat },
    ensures
        exists|k: int| 0 <= k < r.ts.len() && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].empty),
    decreases r.ts.len(),
{
    reveal(run_fair);
    reveal(turn_fair);
    assert(r.ts.len() > 0);
    if !(r.ts[0].src is Datagram || r.ts[0].empty) {
        let q = run_part(r, 1, r.ts.len() as int);
        let us = q.ts;
        assert(us =~= r.ts.drop_first());
        lemma_part(r, 1, r.ts.len() as int);
        assert(untimed(us) > 0);
        lemma_socket_asked(q);
        let k = choose|k: int| 0 <= k < us.len() && ((#[trigger] us[k]).src is Datagram || us[k].empty);
        assert(r.ts[k + 1].src is Datagram || r.ts[k + 1].empty);
    }
}

/// Part of a run is a run.
proof fn lemma_part(r: Run, m: int, n: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
    ensures
        run_fair(run_part(r, m, n)),
{
    reveal(run_fair);
    let q = run_part(r, m, n);
    assert forall|k: int| 0 <= k < q.ts.len() implies turn_fair(
        q.rings[k],
        q.nexts[k],
        (#[trigger] q.ts[k]).src is Timer,
        q.ts[k],
        q.rings[k + 1],
        q.nexts[k + 1],
    ) by {
        assert(q.ts[k] == r.ts[m + k]);
    }
}

/// The run `r` stands at ring `ring`, with `next` (it is the datagrams' turn).
#[verifier::opaque]
pub open spec fn run_at(r: Run, ring: Seq<ConnId>, next: bool) -> bool {
    run_fair(r) && r.rings.last() == ring && r.nexts.last() == next
}

/// `r2` is `r` with one more turn, a timer's exactly when one was due.
#[verifier::opaque]
pub open spec fn run_step(r: Run, r2: Run, due: bool) -> bool {
    r2.ts.len() == r.ts.len() + 1 && r2 == run_push(r, r2.ts.last(), r2.rings.last(), r2.nexts.last()) && (r2.ts.last().src is Timer
        <==> due)
}

/// A run of no turns.
pub proof fn lemma_sched_new(ring: Seq<ConnId>, next: bool)
    ensures
        run_at(Run { rings: seq![ring], nexts: seq![next], ts: Seq::empty() }, ring, next),
{
    reveal(run_fair);
    reveal(run_at);
}

/// One more turn: its unit's `t`, then the transmit on the slot it served.
#[verifier::spinoff_prover]
pub proof fn lemma_sched_push(
    r: Run,
    a: Seq<ConnId>,
    an: bool,
    due: bool,
    t: Turn,
    mid: Seq<ConnId>,
    touched: Option<ConnId>,
    z: Seq<ConnId>,
    zn: bool,
) -> (q: Run)
    requires
        run_at(r, a, an),
        turn_fair(a, an, due, t, mid, zn),
        t.mid == mid,
        touched is Some ==> t.slot == touched,
        ring_moved(mid, z, touched),
    ensures
        run_at(q, z, zn),
        run_step(r, q, due),
        backlog_served(q),
        socket_asked(q),
{
    let q = run_push(r, t, z, zn);
    reveal(run_at);
    reveal(run_step);
    assert(run_fair(q)) by {
        reveal(run_fair);
        reveal(turn_fair);
        assert forall|k: int| 0 <= k < q.ts.len() implies turn_fair(
            q.rings[k],
            q.nexts[k],
            (#[trigger] q.ts[k]).src is Timer,
            q.ts[k],
            q.rings[k + 1],
            q.nexts[k + 1],
        ) by {
            if k < r.ts.len() {
                assert(q.ts[k] == r.ts[k]);
            }
        }
    }
    theorem_fair(q);
    assert(q.ts.last() == t && q.rings.last() == z && q.nexts.last() == zn);
    assert(due == (t.src is Timer)) by {
        reveal(turn_fair);
    }
    q
}

/// E6 for the backlog and the datagrams, over the whole run.
pub proof fn theorem_fair(r: Run)
    requires
        run_fair(r),
    ensures
        backlog_served(r),
        socket_asked(r),
{
    reveal(run_fair);
    reveal(backlog_served);
    reveal(socket_asked);
    assert forall|m: int, n: int, d: ConnId, i: int|
        0 <= m <= n <= r.ts.len() && #[trigger] waits(r.rings[m], d, i) && none_starved(r.ts.subrange(m, n)) && #[trigger] untimed(
            r.ts.subrange(m, n),
        ) >= 2 * i + 2 implies exists|k: int| m <= k < n && (#[trigger] r.ts[k]).slot == Some(d) by {
        let q = run_part(r, m, n);
        lemma_part(r, m, n);
        lemma_backlog_served(q, d, i);
        let k = choose|k: int| 0 <= k < q.ts.len() && (#[trigger] q.ts[k]).slot == Some(d);
        assert(r.ts[m + k].slot == Some(d));
    }
    assert forall|m: int, n: int| 0 <= m <= n <= r.ts.len() && #[trigger] untimed(r.ts.subrange(m, n)) >= 2 implies exists|k: int|
        m <= k < n && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].empty) by {
        let q = run_part(r, m, n);
        lemma_part(r, m, n);
        lemma_socket_asked(q);
        let k = choose|k: int| 0 <= k < q.ts.len() && ((#[trigger] q.ts[k]).src is Datagram || q.ts[k].empty);
        assert(r.ts[m + k].src is Datagram || r.ts[m + k].empty);
    }
}

} // verus!
