//! What a unit opens, it opens before the deadline of any challenge that its connection still holds (row
//! mm-rec-paths, the failing timer's road step): the connection had its due timers served at the unit's clock read
//! (`wake::worked_run`), and every act of the unit says that time.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::acts_of;
use crate::exact::{acts_next, led_of, moved_next};
use crate::home_unit::acts_as;
use crate::idled::{idled_at, lemma_active_more, lemma_idled, lemma_unit_unmoved, unmoved};
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::roads::{lemma_new_from, open_slot};
use crate::strip::{blank, is_rec, lemma_blind, starts, strip};
use crate::theorem::*;
use crate::woven::{lemma_wholes_upto, whole_of, wholes};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_timers_later};
use quic::datagram::PathId;
use quic::path::{expiry, timed};
use quic::route::ConnId;

verus! {

/// Without recovery's acts, stretches with no clock read and no datagram sent still have none.
proof fn lemma_stripped_unmoved(y: Seq<Act>)
    requires
        unmoved(y),
    ensures
        unmoved(strip(y)),
    decreases y.len(),
{
    if y.len() > 0 {
        let c = y.drop_last();
        assert(unmoved(c)) by {
            assert forall|v: int| 0 <= v < c.len() implies !(#[trigger] c[v] is Tick) && !(c[v] is Sent) by {
                assert(c[v] == y[v]);
            }
        }
        lemma_stripped_unmoved(c);
        assert(y.last() == y[y.len() - 1]);
        let s = strip(y);
        assert forall|v: int| 0 <= v < s.len() implies !(#[trigger] s[v] is Tick) && !(s[v] is Sent) by {
            if v < strip(c).len() {
                assert(s[v] == strip(c)[v]);
            } else {
                assert(s[v] == blank(y.last()));
            }
        }
    }
}

/// What two stretches say without recovery's acts, each said alone.
proof fn lemma_strip_concat(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_strip_concat(a, b.drop_last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// Where `a` and `b` say the same without recovery's acts as `x` and `y`, `y` adds no clock read to `x`, and `t` lies between
/// `a` and `b`, `t` says the time of `x`.
#[verifier::spinoff_prover]
proof fn lemma_between(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, a: Seq<Act>, b: Seq<Act>, k: int)
    requires
        strip(a) == strip(x),
        strip(b) == strip(y),
        x.len() > 0,
        starts(x),
        starts(a),
        x.is_prefix_of(y),
        a.is_prefix_of(b),
        unmoved(y.skip(x.len() as int)),
        a.len() <= k < b.len(),
    ensures
        time_of(h, b.take(k + 1)) == time_of(h, x),
        !(b[k] is Sent),
{
    lemma_blind(h, x);
    lemma_blind(h, a);
    crate::gone_idle::lemma_strip_head(x);
    assert(a.len() > 0) by {
        if a.len() == 0 {
            assert(strip(a).len() == 0);
        }
    }
    let t = b.take(k + 1);
    let z = t.skip(a.len() as int);
    let rest = b.skip(k + 1);
    let new = y.skip(x.len() as int);
    assert(t =~= a + z);
    assert(b =~= t + rest);
    assert(y =~= x + new);
    lemma_strip_concat(a, z);
    lemma_strip_concat(t, rest);
    lemma_strip_concat(x, new);
    lemma_stripped_unmoved(new);
    assert(unmoved(strip(z))) by {
        assert forall|v: int| 0 <= v < strip(z).len() implies !(#[trigger] strip(z)[v] is Tick) && !(strip(z)[v] is Sent) by {
            let n = strip(a).len() + v;
            assert(strip(t) == strip(a) + strip(z));
            assert(strip(b) == strip(t) + strip(rest));
            assert(strip(y) == strip(x) + strip(new));
            assert(strip(b)[n] == strip(z)[v]);
            assert(strip(b).len() == strip(a).len() + strip(z).len() + strip(rest).len()) by {
                assert(strip(t).len() == strip(a).len() + strip(z).len());
                assert(strip(b).len() == strip(t).len() + strip(rest).len());
            }
            assert(strip(y).len() == strip(x).len() + strip(new).len());
            assert(strip(x).len() == strip(a).len());
            assert(v < strip(new).len());
            assert(strip(y)[n] == strip(new)[v]);
        }
    }
    assert(starts(t)) by {
        assert(t[0] == a[0]);
    }
    lemma_blind(h, t);
    lemma_active_more(h, strip(a), strip(z));
    assert(!(b[k] is Sent)) by {
        if b[k] is Sent {
            assert(z.last() == b[k]);
            assert(strip(z) == strip(z.drop_last()).push(blank(b[k])));
            assert(strip(z)[strip(z).len() - 1] is Sent);
        }
    }
}

/// The unit's acts `a` to `b`, and `x` to `y` without recovery's, with `x` saying `now`: what `lemma_between` asks.
#[verifier::opaque]
pub closed spec fn stamped(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, a: Seq<Act>, b: Seq<Act>, now: u64) -> bool {
    &&& strip(a) == strip(x) && strip(b) == strip(y)
    &&& x.len() > 0 && starts(x) && starts(a)
    &&& x.is_prefix_of(y) && a.is_prefix_of(b)
    &&& unmoved(y.skip(x.len() as int))
    &&& time_of(h, x) == now
}

/// Each act that a unit that is no transmit and no observation adds to the life of an open slot says the server's clock, and is no
/// datagram sent.
pub proof fn lemma_new_times(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        acts_of(run, units, i, c, i).len() <= k < acts_of(run, units, i, c, i + 1).len(),
    ensures
        time_of(h, acts_of(run, units, i, c, i + 1).take(k + 1)) == run[i].last_now,
        !(acts_of(run, units, i, c, i + 1)[k] is Sent),
{
    let (x, y) = lemma_stamped(h, cfg, run, units, i, c);
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    reveal(stamped);
    lemma_between(h, x, y, a, b, k);
}

#[verifier::spinoff_prover]
proof fn lemma_stamped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (r: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        stamped(h, r.0, r.1, acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), run[i].last_now),
{
    hide(server_ok_run);
    lemma_new_from(h, cfg, run, units, i, c);
    let (x, y) = lemma_lives_stamped(h, cfg, run, units, i, c);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_wholes_upto(h, cfg, run, units, i, i + 1);
    let j = led_of(run, units, i).0.who[c];
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    assert(strip(a) == strip(x) && starts(a) && strip(b) == strip(y) && a.is_prefix_of(b)) by {
        reveal(acts_of);
        reveal(wholes);
    }
    reveal(stamped);
    (x, y)
}

/// The same of the lives without recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_lives_stamped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (r: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& r.0 == led_of(run, units, i).0.ls[j].acts && r.1 == led_of(run, units, i + 1).0.ls[j].acts
            &&& 0 <= j < led_of(run, units, i).0.ls.len() && j < led_of(run, units, i + 1).0.ls.len()
            &&& r.0.len() > 0 && starts(r.0) && r.0.is_prefix_of(r.1)
            &&& unmoved(r.1.skip(r.0.len() as int))
            &&& time_of(h, r.0) == run[i].last_now
        }),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_idled(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(crate::exact::led_next);
    }
    lemma_world_stamped(h, old, u, new, w, w2, c);
    let j = w.who[c];
    (w.ls[j].acts, w2.ls[j].acts)
}

/// ... from what the unit did of the lives.
#[verifier::spinoff_prover]
proof fn lemma_world_stamped(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        idled_at(h, old, w),
        !(u is Transmit) && !(u is Observe),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
    ensures
        ({
            let j = w.who[c];
            let (x, y) = (w.ls[j].acts, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& x.len() > 0 && starts(x) && x.is_prefix_of(y)
            &&& unmoved(y.skip(x.len() as int))
            &&& time_of(h, x) == old.last_now
        }),
{
    let j = w.who[c];
    assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(0 <= j < w.ls.len() && w.ls[j].acts.len() > 0 && ticks_ok(old.hist, w.ls[j])) by {
        reveal(world_ok);
    }
    assert(j < w2.ls.len() && w.ls[j].acts.is_prefix_of(w2.ls[j].acts));
    assert(time_of(h, w.ls[j].acts) == old.last_now) by {
        reveal(idled_at);
    }
    assert(starts(w.ls[j].acts));
    lemma_unit_unmoved(h, old, u, new, w, w2, c);
}

/// The acts of `y` are no datagram sent and no packet opened.
pub open spec fn mute(y: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < y.len() ==> !(#[trigger] y[v] is Sent) && !(y[v] is Opened)
}

proof fn lemma_stripped_mute(y: Seq<Act>)
    requires
        mute(y),
    ensures
        mute(strip(y)),
    decreases y.len(),
{
    if y.len() > 0 {
        let c = y.drop_last();
        assert(mute(c)) by {
            assert forall|v: int| 0 <= v < c.len() implies !(#[trigger] c[v] is Sent) && !(c[v] is Opened) by {
                assert(c[v] == y[v]);
            }
        }
        lemma_stripped_mute(c);
        assert(y.last() == y[y.len() - 1]);
        let s = strip(y);
        assert forall|v: int| 0 <= v < s.len() implies !(#[trigger] s[v] is Sent) && !(s[v] is Opened) by {
            if v < strip(c).len() {
                assert(s[v] == strip(c)[v]);
            } else {
                assert(s[v] == blank(y.last()));
            }
        }
    }
}

/// `lemma_between`, of acts that send and open nothing without recovery's.
#[verifier::spinoff_prover]
proof fn lemma_between_mute(x: Seq<Act>, y: Seq<Act>, a: Seq<Act>, b: Seq<Act>, k: int)
    requires
        strip(a) == strip(x),
        strip(b) == strip(y),
        x.is_prefix_of(y),
        a.is_prefix_of(b),
        mute(y.skip(x.len() as int)),
        a.len() <= k < b.len(),
    ensures
        !(b[k] is Sent) && !(b[k] is Opened),
{
    if b[k] is Sent || b[k] is Opened {
        let t = b.take(k + 1);
        let z = t.skip(a.len() as int);
        let rest = b.skip(k + 1);
        let new = y.skip(x.len() as int);
        assert(t =~= a + z);
        assert(b =~= t + rest);
        assert(y =~= x + new);
        lemma_strip_concat(a, z);
        lemma_strip_concat(t, rest);
        lemma_strip_concat(x, new);
        lemma_stripped_mute(new);
        assert(z.last() == b[k]);
        assert(strip(z) == strip(z.drop_last()).push(blank(b[k])));
        let n = strip(a).len() + strip(z).len() - 1;
        let v = n - strip(x).len();
        assert(strip(t).len() == strip(a).len() + strip(z).len());
        assert(strip(b).len() == strip(t).len() + strip(rest).len());
        assert(strip(y).len() == strip(x).len() + strip(new).len());
        assert(0 <= v < strip(new).len());
        assert(strip(t)[n] == blank(b[k]));
        assert(strip(b)[n] == strip(t)[n]);
        assert(strip(y)[n] == strip(new)[v]);
    }
}

/// An observation sends and opens nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_observed_mute(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Observe,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        forall|k: int| acts_of(run, units, i, c, i).len() <= k < acts_of(run, units, i, c, i + 1).len() ==> !((#[trigger] acts_of(run, units, i, c,
            i + 1)[k]) is Sent) && !(acts_of(run, units, i, c, i + 1)[k] is Opened),
{
    hide(server_ok_run);
    lemma_new_from(h, cfg, run, units, i, c);
    let (x, y) = lemma_lives_observed(h, cfg, run, units, i, c);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_wholes_upto(h, cfg, run, units, i, i + 1);
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    assert(strip(a) == strip(x) && strip(b) == strip(y) && a.is_prefix_of(b)) by {
        reveal(acts_of);
        reveal(wholes);
    }
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Sent) && !(b[k] is Opened) by {
        lemma_between_mute(x, y, a, b, k);
    }
}

/// The lives without recovery's acts gain a clock read at most.
#[verifier::spinoff_prover]
proof fn lemma_lives_observed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (r: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Observe,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& r.0 == led_of(run, units, i).0.ls[j].acts && r.1 == led_of(run, units, i + 1).0.ls[j].acts
            &&& 0 <= j < led_of(run, units, i).0.ls.len() && j < led_of(run, units, i + 1).0.ls.len()
            &&& r.0.is_prefix_of(r.1)
            &&& mute(r.1.skip(r.0.len() as int))
        }),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(crate::exact::led_next);
        reveal(unit_at);
    }
    let j = w.who[c];
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(0 <= j < w.ls.len()) by {
        reveal(world_ok);
    }
    let v = moved_next(old, u, new, w);
    assert(acts_next(old, u, new, w) == v) by {
        reveal(acts_next);
    }
    assert(v.ls.len() == w.ls.len() && (v.ls[j].acts == w.ls[j].acts || v.ls[j].acts == w.ls[j].acts.push(Act::Tick {
        at: old.hist.len() as int,
    }))) by {
        reveal(moved_next);
    }
    let (x, y) = (w.ls[j].acts, w2.ls[j].acts);
    assert(y == v.ls[j].acts);
    assert(x.is_prefix_of(y));
    assert(mute(y.skip(x.len() as int))) by {
        let z = y.skip(x.len() as int);
        assert forall|m: int| 0 <= m < z.len() implies !(#[trigger] z[m] is Sent) && !(z[m] is Opened) by {
            assert(z[m] == y[x.len() + m]);
        }
    }
    (x, y)
}

/// A connection whose due timers were served at `now` holds no sent challenge whose deadline is not past `now`.
pub(crate) proof fn lemma_served(s: SpecServer, c: ConnId, p: PathId, now: u64)
    requires
        crate::wake::timers_run(s, c, now),
        now < u64::MAX,
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        s.slots[c].q.h3s.conn.paths.paths.has(p),
        timed(s.slots[c].q.h3s.conn.paths.paths.path(p)),
    ensures
        now < expiry(s.slots[c].q.h3s.conn.paths.paths.path(p)),
{
    let conn = s.slots[c].q.h3s.conn;
    assert(s.slots[c].q.v_conn_spec() == conn);
    lemma_unfold_v_phase_spec(conn);
    lemma_unfold_v_timers_later(conn, now);
}

/// Unit `i`, where the connection of the open slot `c` had its due timers served, brought no packet at or after `t`, the
/// deadline of a challenge that path `p` of the connection held before it (`chal_dgram::heard_before`'s second half).
#[verifier::spinoff_prover]
pub proof fn lemma_heard_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, x: Addr, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        timed(run[i].slots[c].q.h3s.conn.paths.paths.path(p)),
        t == expiry(run[i].slots[c].q.h3s.conn.paths.paths.path(p)),
    ensures
        forall|k: int| acts_of(run, units, i, c, i).len() <= k < acts_of(run, units, i, c, i + 1).len() ==> !#[trigger] came_from(h,
            acts_of(run, units, i, c, i + 1), k, x, t),
{
    hide(server_ok_run);
    lemma_served(run[i], c, p, run[i].last_now);
    assert forall|k: int| acts_of(run, units, i, c, i).len() <= k < acts_of(run, units, i, c, i + 1).len() implies !#[trigger] came_from(h,
        acts_of(run, units, i, c, i + 1), k, x, t) by {
        lemma_new_times(h, cfg, run, units, i, c, k);
    }
}

} // verus!
