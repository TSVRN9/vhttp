//! For `uses_took`: an end that a later `Read` of the packet's own unit shows. A connection that a unit left no longer open reads a stream only
//! if HTTP/3 closed it, so loss recovery took all the packet's frames (quictls `lemma_one_app`), and the period it left is that of the whole
//! packet. What is done after the packet moves neither the probe timeout the acts tell nor the time.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::acts_as;
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::app_closing;
use crate::gone_kept::ends_unit;
use crate::gone_told::lemma_who_back;
use crate::h3_run::{lemma_moved_unsaid, unsaid, unsaid_all};
use crate::h3_told::{is_said, lemma_reads_kind, lemma_replies_kind};
use crate::wrote::leader;
use quic::api::recovery::rtt_base;
use crate::home::{homebody, home_act, lemma_home_path, lemma_home_push};
use crate::lives::*;
use crate::gone_first::took_far;
use crate::strip::{is_rec, lemma_place, lemma_place_order, strip};
use crate::uses_ended::unended_upto;
use crate::uses_took::reads_on;
use crate::woven::whole_of;
use crate::master::*;
use crate::shut_silent::{lemma_readless_upto, readless};
use crate::slept::{lemma_went_on, went_on};
use crate::still::all_within;
use crate::theorem::*;
use crate::gone_closed::lemma_end_first;
use crate::took_run::app_kept;
use crate::wrote::lemma_led_heard;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// A unit that reads a stream of a connection it leaves no longer open had HTTP/3 close it.
#[verifier::spinoff_prover]
proof fn lemma_unit_app(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= n < led_of(run, units, m + 1).0.ls[j].acts.len(),
        led_of(run, units, m + 1).0.ls[j].acts[n] is Read,
    ensures
        app_closing(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    lemma_went_on(h, cfg, run, units, m);
    assert(world_ok(old, w) && unit_ok(old, u, new) && acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(went_on);
        reveal(crate::judged_run::unit_at);
    }
    lemma_led_heard(h, cfg, run, units, m + 1);
    let v = moved_next(old, u, new, w);
    lemma_moved_unsaid(old, u, new, w);
    assert(unsaid(w.ls[j].acts, v.ls[j].acts)) by {
        assert(j < v.ls.len());
    }
    let b = w2.ls[j].acts;
    assert(b == acts_next(old, u, new, w).ls[j].acts);
    reveal(acts_next);
    if u is Transmit || u is Observe {
        assert(b == v.ls[j].acts);
        assert(is_said(v.ls[j].acts[n]));
    } else {
        let s = said_next(old, u, new, v);
        assert(s.who == w2.who);
        assert(s.who == v.who);
        assert(led(v, j));
        let d = leader(v, j);
        assert(v.who.contains_key(d) && v.who[d] == j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        assert(d == c);
        let xs = said_acts(conn_in(old, c), new.slots[c].q, v.ls[j].acts, taken_up(old, u, new));
        assert(b == v.ls[j].acts + xs);
        if n < v.ls[j].acts.len() {
            assert(b[n] == v.ls[j].acts[n]);
            assert(is_said(v.ls[j].acts[n]));
        } else {
            assert(xs[n - v.ls[j].acts.len()] is Read);
            let p = conn_in(old, c);
            let q = new.slots[c].q;
            assert(exists|r: ReadTo| #[trigger] read_ended(p, q, r));
            let r = choose|r: ReadTo| #[trigger] read_ended(p, q, r);
            assert(read_ended(p, q, r));
        }
    }
}

/// A `Read` that the life did after unit `m` ended its connection, or in it, is of a connection HTTP/3 closed: none is read later.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_read_app(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= n < led_of(run, units, i).0.ls[j].acts.len(),
        led_of(run, units, i).0.ls[j].acts[n] is Read,
    ensures
        app_closing(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(run[m + 1].slots.contains_key(c));
    }
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    lemma_readless_upto(h, cfg, run, units, m + 1, i, c);
    let (a, b) = (led_of(run, units, m + 1).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    assert(n < a.len() && b[n] == a[n]) by {
        reveal(readless);
        if n >= a.len() {
            assert(!(b[n] is Read));
        }
        assert(b.take(a.len() as int)[n] == b[n]);
    }
    lemma_unit_app(h, cfg, run, units, m, c, j, n);
}

/// The unit that ended the connection of life `j` found the life there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_life_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        0 <= j < led_of(run, units, m).0.ls.len(),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_led_heard(h, cfg, run, units, m);
    assert(led_of(run, units, m).0.who.contains_key(c));
}

/// An act of a client that had not moved by `at`, taken before then, came from its address.
pub(crate) proof fn lemma_home_till(h: Seq<Ev>, l: Life, a: Seq<Act>, g: Seq<Ev>, x: Addr, k: int)
    requires
        g.len() <= h.len() && g == h.take(g.len() as int),
        stayed_till(h, l, a, g.len() as int, x),
        all_within(a, g.len() as int),
        0 <= k < a.len(),
    ensures
        home_act(g, a[k], x),
{
    reveal(all_within);
}

/// The acts from the `p`th on take nothing and read no clock: the connection is kept as long as before them, from the same time.
pub(crate) proof fn lemma_calm_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: int, x: Addr)
    requires
        homebody(h, a, x),
        0 < p <= a.len(),
        a[0] is Opened || a[0] is Refused,
        forall|k: int| p <= k < a.len() ==> !((#[trigger] a[k]) is Opened) && !(a[k] is Tls) && !(a[k] is Tick),
    ensures
        kept_for(h, cfg, l, a, false) == kept_for(h, cfg, l, a.take(p), false),
        time_of(h, a) == time_of(h, a.take(p)),
{
    assert forall|k: int| p <= k < a.len() implies !((#[trigger] a[k]) is Opened) && !(a[k] is Tls) by {}
    lemma_calm_pto(h, cfg, l, a, p, x);
    lemma_calm_time(h, a, p);
}

proof fn lemma_calm_time(h: Seq<Ev>, a: Seq<Act>, p: int)
    requires
        0 < p <= a.len(),
        forall|k: int| p <= k < a.len() ==> !((#[trigger] a[k]) is Tick),
    ensures
        time_of(h, a) == time_of(h, a.take(p)),
    decreases a.len(),
{
    if a.len() == p {
        assert(a.take(p) =~= a);
    } else {
        let q = a.drop_last();
        assert forall|k: int| p <= k < q.len() implies !((#[trigger] q[k]) is Tick) by {
            assert(q[k] == a[k]);
        }
        lemma_calm_time(h, q, p);
        assert(q.take(p) =~= a.take(p));
        assert(a.last() == a[a.len() - 1]);
    }
}

/// The acts from the `p`th on take nothing, whatever clock they read: the connection is kept as long as before them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_calm_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: int, x: Addr)
    requires
        homebody(h, a, x),
        0 < p <= a.len(),
        a[0] is Opened || a[0] is Refused,
        forall|k: int| p <= k < a.len() ==> !((#[trigger] a[k]) is Opened) && !(a[k] is Tls),
    ensures
        kept_for(h, cfg, l, a, false) == kept_for(h, cfg, l, a.take(p), false),
    decreases a.len(),
{
    if a.len() == p {
        assert(a.take(p) =~= a);
    } else {
        let (q, y) = (a.drop_last(), a.last());
        assert(q.push(y) =~= a);
        lemma_home_push(h, q, y, x);
        assert forall|k: int| p <= k < q.len() implies !((#[trigger] q[k]) is Opened) && !(q[k] is Tls) by {
            assert(q[k] == a[k]);
        }
        assert(q[0] == a[0]);
        lemma_calm_pto(h, cfg, l, q, p, x);
        assert(q.take(p) =~= a.take(p));
        assert(y == a[a.len() - 1]);
        lemma_home_path(h, cfg, l, q, x);
        lemma_home_path(h, cfg, l, a, x);
        assert(tls(h, cfg, l, a) == tls(h, cfg, l, q));
        let (r, s) = (rtt(h, cfg, l, a, x), rtt(h, cfg, l, q, x));
        assert(r.smoothed == s.smoothed && r.var == s.var);
        let mad = their_mad(tls(h, cfg, l, q).1);
        assert(rtt_base(r, mad, PacketKind::OneRtt) == rtt_base(s, mad, PacketKind::OneRtt));
        assert(three_ptos(h, cfg, l, a) == three_ptos(h, cfg, l, q));
    }
}

/// From the packet `a[s]` on to `a[e]`, the packet itself or a `Read` of its unit, the acts take nothing more and read no clock; and to there
/// the client had not moved.
#[verifier::opaque]
pub open spec fn read_far(g: Seq<Ev>, a: Seq<Act>, s: int, e: int, x: Addr) -> bool {
    &&& 0 <= s <= e < a.len() && a[s] is Opened && (e == s || a[e] is Read)
    &&& a[0] is Opened || a[0] is Refused
    &&& homebody(g, a.take(e + 1), x)
    &&& forall|k: int| s < k <= e ==> !((#[trigger] a[k]) is Opened) && !(a[k] is Tls) && !(a[k] is Tick)
}

/// The first acts after which the connection was ending are those up to `a[e]`.
#[verifier::opaque]
pub open spec fn ends_at(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    &&& 0 <= e < a.len() && ending(g, cfg, l, a.take(e + 1))
    &&& forall|i: int| 0 <= i <= e ==> !ending(g, cfg, l, #[trigger] a.take(i))
}

pub(crate) proof fn lemma_read_far(h: Seq<Ev>, l: Life, a: Seq<Act>, g: Seq<Ev>, s: int, e: int, x: Addr)
    requires
        g.len() <= h.len() && g == h.take(g.len() as int),
        stayed_till(h, l, a, g.len() as int, x),
        all_within(a, g.len() as int),
        a[0] is Opened || a[0] is Refused,
        took_far(a, s),
        reads_on(a, s, e),
    ensures
        read_far(g, a, s, e, x),
{
    assert(homebody(g, a.take(e + 1), x)) by {
        reveal(homebody);
        let d = a.take(e + 1);
        assert forall|k: int| 0 <= k < d.len() implies home_act(g, #[trigger] d[k], x) by {
            assert(d[k] == a[k]);
            lemma_home_till(h, l, a, g, x, k);
        }
    }
    assert forall|k: int| s < k <= e implies !((#[trigger] a[k]) is Opened) && !(a[k] is Tls) && !(a[k] is Tick) by {
        assert(!heard_act(a[k]));
    }
    reveal(read_far);
}

/// `end_at` counts from the first acts after which the connection was ending.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_at(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int)
    requires
        ends_at(g, cfg, l, a, e),
    ensures
        end_at(g, cfg, l, a, false) == Some(time_of(g, a.take(e + 1)) + ended_for(g, cfg, l, a.take(e + 1), false)),
{
    hide(ending);
    reveal(ends_at);
    lemma_end_first(g, cfg, l, a, e + 1);
}

pub(crate) proof fn lemma_ends_at(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int)
    requires
        0 <= e < a.len(),
        unended_upto(g, cfg, l, a, e),
        ending(g, cfg, l, a.take(e + 1)),
    ensures
        ends_at(g, cfg, l, a, e),
{
    reveal(ends_at);
}

/// A `Read` after the packet: the connection is one HTTP/3 closed, and the acts until the `Read` count its period from those until the packet.
#[verifier::spinoff_prover]
proof fn lemma_packet_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, i: int, m: int, c: ConnId, v: int, j: int, x: Addr,
    s: int, e: int, z: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        j < led_of(run, units, m).0.ls.len() && led_of(run, units, m).0.ls[j].acts.len() == v,
        strip(whole_of(run, units, i)[j]) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= v < led_of(run, units, i).0.ls[j].acts.len(),
        strip(led_of(run, units, i).0.ls[j].acts.take(v)) == strip(whole_of(run, units, i)[j].take(s)),
        z == whole_of(run, units, i)[j].take(s + 1),
        0 <= s < e,
        read_far(run[i].hist, whole_of(run, units, i)[j], s, e, x),
    ensures
        app_closing(run[m + 1].slots[c].q.h3s.conn),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            &&& ended_for(g, cfg, l, a.take(e + 1), false) == kept_for(g, cfg, l, z, false)
            &&& time_of(g, a.take(e + 1)) == time_of(g, z)
        }),
{
    hide(server_ok_run);
    reveal(read_far);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let d = a.take(e + 1);
    assert(!is_rec(a[s]) && !is_rec(a[e]));
    let n = lemma_place(b, a, e);
    assert(b[n] is Read);
    lemma_place_order(b, a, s, e, v, n);
    lemma_read_app(h, cfg, run, units, m, i, c, j, n);
    assert forall|k: int| s + 1 <= k < d.len() implies !((#[trigger] d[k]) is Opened) && !(d[k] is Tls) && !(d[k] is Tick) by {
        assert(d[k] == a[k]);
    }
    assert(d[0] == a[0]);
    lemma_calm_kept(g, cfg, l, d, s + 1, x);
    assert(d.take(s + 1) =~= z);
    assert(d.last() == a[e]);
}

/// The end the acts count, from the packet or from a `Read` after it, is over once the unit's period is: between the two they take nothing
/// and read no clock, and a `Read` there is of a connection HTTP/3 closed, which had taken all the packet's frames.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int, e: int, p: u64, z: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        j < led_of(run, units, m).0.ls.len() && led_of(run, units, m).0.ls[j].acts.len() == v,
        p == run[m + 1].slots[c].q.h3s.conn.v_pto_spec(),
        app_kept(run[i].hist, cfg, l, z, run[m + 1].slots[c].q.h3s.conn),
        p == u64::MAX || 3 * p >= ended_for(run[i].hist, cfg, l, z, false),
        strip(whole_of(run, units, i)[j]) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= v < led_of(run, units, i).0.ls[j].acts.len(),
        strip(led_of(run, units, i).0.ls[j].acts.take(v)) == strip(whole_of(run, units, i)[j].take(s)),
        z == whole_of(run, units, i)[j].take(s + 1),
        0 <= s <= e,
        read_far(run[i].hist, whole_of(run, units, i)[j], s, e, x),
        ends_at(run[i].hist, cfg, l, whole_of(run, units, i)[j], e),
        run[m].last_now + 3 * p <= run[i].last_now,
        time_of(run[i].hist, z) == run[m].last_now,
        time_of(run[i].hist, whole_of(run, units, i)[j]) == run[i].last_now,
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            end_at(g, cfg, l, a, false) matches Some(t) && t <= time_of(g, a)
        }),
{
    hide(server_ok_run);
    reveal(read_far);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let d = a.take(e + 1);
    if e > s {
        lemma_packet_read(h, cfg, run, units, l, i, m, c, v, j, x, s, e, z);
        reveal(app_kept);
    } else {
        assert(d == z);
    }
    lemma_end_at(g, cfg, l, a, e);
}

} // verus!
