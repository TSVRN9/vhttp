//! A turn has at most one unit that opens packets (`fair::one_opener_a_turn`): what a life opens after a datagram's unit, it
//! opens after a later clock read, and so after `master::in_turn` of the datagram.

use vstd::prelude::*;

use crate::exact::*;
use crate::fair::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::wrote::*;

verus! {

/// Every packet that `l` opens from its act `e` on, it opens after a clock read that follows `h[at]`.
#[verifier::opaque]
pub open spec fn opens_after_clock(l: Life, at: int, e: int) -> bool {
    forall|i: int| e <= i < l.acts.len() && #[trigger] l.acts[i] is Opened ==> ticked_since(l, at, e, i)
}

/// A clock read after `h[at]` is among the acts `e`..`i` of `l`.
pub open spec fn ticked_since(l: Life, at: int, e: int, i: int) -> bool {
    exists|t: int| e <= t < i && ((#[trigger] l.acts[t]) matches Act::Tick { at: b } && at < b)
}

/// A unit that opens nothing adds no packet to a life.
proof fn lemma_quiet_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        !opens_acts(u),
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let w2 = acts_next(old, u, new, w);
            j < w2.ls.len() && forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[i]) is Opened)
        }),
{
    reveal(acts_next);
    let v = moved_next(old, u, new, w);
    lemma_moved_quiet(old, u, new, w, j);
    let w2 = acts_next(old, u, new, w);
    if !(u is Transmit || u is Observe) {
        assert(w2 == said_next(old, new, v));
        assert(w2.ls.len() == v.ls.len());
        if led(v, j) {
            let p = conn_in(old, leader(v, j));
            let q = new.slots[leader(v, j)].q;
            let xs = said_acts(p, q, v.ls[j].acts, taken_up(old, new));
            lemma_said_opens_nothing(p, q, v.ls[j].acts, taken_up(old, new));
            assert(w2.ls[j] == more(v.ls[j], xs));
            assert forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() implies !((#[trigger] w2.ls[j].acts[i]) is Opened) by {
                if i >= v.ls[j].acts.len() {
                    assert(w2.ls[j].acts[i] == xs[i - v.ls[j].acts.len()]);
                } else {
                    assert(w2.ls[j].acts[i] == v.ls[j].acts[i]);
                }
            }
        } else {
            assert(w2.ls[j] == v.ls[j]);
        }
    } else {
        assert(w2 == v);
    }
}

proof fn lemma_moved_quiet(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        !opens_acts(u),
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let v = moved_next(old, u, new, w);
            &&& v.ls.len() == w.ls.len()
            &&& w.ls[j].acts.len() <= v.ls[j].acts.len()
            &&& forall|i: int| w.ls[j].acts.len() <= i < v.ls[j].acts.len() ==> !((#[trigger] v.ls[j].acts[i]) is Opened)
        }),
{
    reveal(moved_next);
}

proof fn lemma_said_opens_nothing(p: Option<quictls::api_spec::qs_view::SpecQuicServer>, q: quictls::api_spec::qs_view::SpecQuicServer, a: Seq<Act>, at: Option<int>)
    ensures
        forall|i: int| 0 <= i < said_acts(p, q, a, at).len() ==> !((#[trigger] said_acts(p, q, a, at)[i]) is Opened),
{
    lemma_reads_open_nothing(read_now(q), a, all_ids());
    lemma_reads_open_nothing(read_last(p, q), a, all_ids());
    lemma_replies_open_nothing(q, a, all_ids());
}

proof fn lemma_reads_open_nothing(t: ReadTo, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < reads_to(t, a, x).len() ==> !((#[trigger] reads_to(t, a, x)[i]) is Opened),
    decreases x,
{
    if x > 0 {
        lemma_reads_open_nothing(t, a, x - 1);
    }
}

proof fn lemma_replies_open_nothing(q: quictls::api_spec::qs_view::SpecQuicServer, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < replies_to(q, a, x).len() ==> !((#[trigger] replies_to(q, a, x)[i]) is Opened),
    decreases x,
{
    if x > 0 {
        lemma_replies_open_nothing(q, a, x - 1);
    }
}

/// The life `j` at view `n`, after the datagram's unit `k` at `h[at]`, which left it with `e` acts; `read`: the clock was read since.
#[verifier::opaque]
spec fn since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, at: int, e: int, read: bool) -> bool {
    let l = led_of(run, units, n).0.ls[j];
    &&& j < led_of(run, units, n).0.ls.len()
    &&& e <= l.acts.len()
    &&& opens_after_clock(l, at, e)
    &&& read ==> over(l) || ticked_since(l, at, e, l.acts.len() as int)
}

#[verifier::opaque]
spec fn read_between(units: Seq<Unit>, k: int, n: int) -> bool {
    exists|q: int| k < q < n && (#[trigger] units[q] matches Unit::Observe { e } && e is Clock)
}

/// One step of a life keeps `since`: `clock`, the step read the clock.
proof fn lemma_grown(l: Life, l2: Life, at: int, e: int, read: bool, clock: bool)
    requires
        l.acts.len() <= l2.acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] l2.acts[i] == l.acts[i],
        0 <= e <= l.acts.len(),
        opens_after_clock(l, at, e),
        read ==> over(l) || ticked_since(l, at, e, l.acts.len() as int),
        over(l) ==> l2.acts == l.acts,
        forall|i: int| l.acts.len() <= i < l2.acts.len() && #[trigger] l2.acts[i] is Opened ==> ticked_since(l, at, e, l.acts.len() as int),
        clock && !over(l) ==> ticked_since(l2, at, e, l2.acts.len() as int),
    ensures
        opens_after_clock(l2, at, e),
        read || clock ==> over(l2) || ticked_since(l2, at, e, l2.acts.len() as int),
{
    reveal(opens_after_clock);
    assert forall|i: int, x: int| e <= i <= x && x <= l2.acts.len() && i <= l.acts.len() && ticked_since(l, at, e, i) implies ticked_since(l2, at, e, x) by {
        let t = choose|t: int| e <= t < i && ((#[trigger] l.acts[t]) matches Act::Tick { at: b } && at < b);
        assert(l2.acts[t] == l.acts[t]);
    }
    assert forall|i: int| e <= i < l2.acts.len() && #[trigger] l2.acts[i] is Opened implies ticked_since(l2, at, e, i) by {
        if i < l.acts.len() {
            assert(l.acts[i] is Opened);
            assert(ticked_since(l, at, e, i));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_opener_a_turn(units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        k < n <= units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        since(run, units, k, n, j, at, led_of(run, units, k + 1).0.ls[j].acts.len() as int, read_between(units, k, n)),
        run[k + 1].hist.len() <= run[n].hist.len(),
    decreases n,
{
    hide(server_ok_run);
    hide(led_of);
    let e = led_of(run, units, k + 1).0.ls[j].acts.len() as int;
    reveal(read_between);
    reveal(since);
    reveal(opens_after_clock);
    if n == k + 1 {
        assert(!read_between(units, k, n));
        return;
    }
    let m = n - 1;
    lemma_since(h, cfg, run, units, k, m, j, at);
    lemma_since_step(h, cfg, run, units, k, m, j, at, e);
}

/// One step of the run keeps `since`.
#[verifier::spinoff_prover]
proof fn lemma_since_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        run[k + 1].hist.len() <= run[m].hist.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= e,
        since(run, units, k, m, j, at, e, read_between(units, k, m)),
    ensures
        since(run, units, k, m + 1, j, at, e, read_between(units, k, m + 1)),
        run[m].hist.len() <= run[m + 1].hist.len(),
{
    hide(server_ok_run);
    hide(ticks_ok);
    hide(led_of);
    let n = m + 1;
    reveal(read_between);
    lemma_step_grows(h, cfg, run, units, m, j);
    reveal(since);
    let (l, l2) = (led_of(run, units, m).0.ls[j], led_of(run, units, n).0.ls[j]);
    let read = read_between(units, k, m);
    let clock = units[m] matches Unit::Observe { e } && e is Clock;
    assert(read_between(units, k, n) ==> read || clock) by {
        if read_between(units, k, n) {
            let q = choose|q: int| k < q < n && (#[trigger] units[q] matches Unit::Observe { e } && e is Clock);
            if q < m {
                assert(read_between(units, k, m));
            }
        }
    }
    if over(l) {
        lemma_over_stays(run[n], led_of(run, units, n).0, l, j);
    } else {
        lemma_step_new(run, units, k, m, j, at, e);
    }
    lemma_grown(l, l2, at, e, read, clock);
}

/// What one step adds to a life that is not over: a packet only after a clock read since `h[at]`, and a `Tick` if it reads the clock.
#[verifier::spinoff_prover]
proof fn lemma_step_new(run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at < run[m].hist.len(),
        world_ok(run[m], led_of(run, units, m).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= e <= led_of(run, units, m).0.ls[j].acts.len(),
        read_between(units, k, m) ==> ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
        !over(led_of(run, units, m).0.ls[j]),
    ensures
        forall|i: int|
            led_of(run, units, m).0.ls[j].acts.len() <= i < led_of(run, units, m + 1).0.ls[j].acts.len() && #[trigger] led_of(run, units, m + 1).0.ls[j].acts[i] is Opened
                ==> ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
        (units[m] matches Unit::Observe { e } && e is Clock) ==> ticked_since(led_of(run, units, m + 1).0.ls[j], at, e, led_of(run, units, m + 1).0.ls[j].acts.len() as int),
{
    hide(led_of);
    if opens_acts(units[m]) {
        lemma_read_since(units, k, m);
    } else {
        lemma_step_quiet(run, units, m, j);
        if units[m] matches Unit::Observe { e } && e is Clock {
            lemma_step_tick(run, units, m, j);
            let (l, l2) = (led_of(run, units, m).0.ls[j], led_of(run, units, m + 1).0.ls[j]);
            assert(l2.acts[l.acts.len() as int] == (Act::Tick { at: run[m].hist.len() as int }));
        }
    }
}

proof fn lemma_read_since(units: Seq<Unit>, k: int, m: int)
    requires
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        opens_acts(units[k]),
        opens_acts(units[m]),
    ensures
        read_between(units, k, m),
{
    reveal(read_between);
    reveal(one_opener_a_turn);
}

/// What a step of the run keeps of a life.
proof fn lemma_step_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        run[m].hist.len() <= run[m + 1].hist.len(),
        world_ok(run[m], led_of(run, units, m).0),
        world_ok(run[m + 1], led_of(run, units, m + 1).0),
        j < led_of(run, units, m + 1).0.ls.len(),
        0 < led_of(run, units, m).0.ls[j].acts.len() <= led_of(run, units, m + 1).0.ls[j].acts.len(),
        forall|i: int|
            0 <= i < led_of(run, units, m).0.ls[j].acts.len() ==> #[trigger] led_of(run, units, m + 1).0.ls[j].acts[i] == led_of(run, units, m).0.ls[j].acts[i],
{
    hide(server_ok_run);
    crate::wrote::lemma_led_step(h, cfg, run, units, m);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    assert(life_grows(w.ls[j], w2.ls[j]));
    assert(ticks_ok(run[m].hist, w.ls[j]));
    assert forall|i: int| 0 <= i < w.ls[j].acts.len() implies #[trigger] w2.ls[j].acts[i] == w.ls[j].acts[i] by {
        assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i] == w2.ls[j].acts[i]);
    }
}

/// A life that is over does no more.
proof fn lemma_over_stays(s: SpecServer, w2: World, l: Life, j: int)
    requires
        world_ok(s, w2),
        0 <= j < w2.ls.len(),
        over(l),
        0 < l.acts.len() <= w2.ls[j].acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] w2.ls[j].acts[i] == l.acts[i],
    ensures
        w2.ls[j].acts == l.acts,
{
    let l2 = w2.ls[j];
    assert(ticks_ok(s.hist, l2));
    if l2.acts.len() > l.acts.len() {
        assert(l2.acts[l.acts.len() - 1] is Gone);
    }
    assert(l2.acts =~= l.acts);
}

proof fn lemma_step_quiet(run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        0 <= m < units.len(),
        !opens_acts(units[m]),
        world_ok(run[m], led_of(run, units, m).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        forall|i: int|
            led_of(run, units, m).0.ls[j].acts.len() <= i < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !(
            (#[trigger] led_of(run, units, m + 1).0.ls[j].acts[i]) is Opened),
{
    lemma_quiet_unit(run[m], units[m], run[m + 1], led_of(run, units, m).0, j);
    crate::timely::lemma_filled_acts(run, units, m);
}

proof fn lemma_step_tick(run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        0 <= m < units.len(),
        units[m] is Observe && units[m]->Observe_e is Clock,
        0 <= j < led_of(run, units, m).0.ls.len(),
        !over(led_of(run, units, m).0.ls[j]),
    ensures
        led_of(run, units, m + 1).0.ls[j].acts == led_of(run, units, m).0.ls[j].acts.push(Act::Tick { at: run[m].hist.len() as int }),
{
    let w = led_of(run, units, m).0;
    reveal(acts_next);
    reveal(moved_next);
    assert(moved_next(run[m], units[m], run[m + 1], w) == tick_next(run[m], w));
    assert(acts_next(run[m], units[m], run[m + 1], w) == tick_next(run[m], w));
    crate::timely::lemma_filled_acts(run, units, m);
    assert(tick_next(run[m], w).ls[j].acts =~= w.ls[j].acts.push(Act::Tick { at: run[m].hist.len() as int }));
}

/// What the life `j` of the run opens after the unit of the datagram `h[at]`, it opens after a later clock read.
pub proof fn lemma_opens_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_opener_a_turn(units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        j < ls.len(),
        opens_after_clock(ls[j], at, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    reveal(since);
    lemma_since(h, cfg, run, units, k, units.len() as int, j, at);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
}

} // verus!
