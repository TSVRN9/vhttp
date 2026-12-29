//! `master::gone_ok`, the clause, of a connection to one address that we closed as a server asked to stop does, with H3_NO_ERROR (RFC 9114 §5.2),
//! after a packet that did not end it: it is kept for three PTOs (RFC 9000 §10.2) from a time no later than the close. No datagram closes so, so the
//! unit that ended the connection began after that packet, and `gone_lift` has `lasted_at` of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::{lemma_shut_part, lemma_shut_since, over_from, shows_app, shut_code};
use crate::closed_why::is_closing;
use crate::closes::close_kept;
use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::{lemma_before, lemma_by_waited, lemma_end_time, lemma_ended_by, lemma_same_kept};
use crate::gone_idle::{clocked, lemma_time_on};
use crate::gone_kept::*;
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::heard::*;
use crate::home::*;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use h3::codes::H3_NO_ERROR;
use quic::api_spec::p9c::close_frame_spec;
use quic::datagram::SpecOutDatagram;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::route::ConnId;

verus! {

/// A server asked to stop closed it, and said so to a client that had proved its address: the last thing the connection did while open was to take
/// a packet (`took_last`), nothing had ended it before, and no other ground of a drop is there.
pub open spec fn closed_by_stop(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] stop_close_at(h, cfg, l, a, at, s)
}

/// ... act `s` of `a` is that packet.
pub open spec fn stop_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& took_last(a, s)
    &&& closed_by_us(h, a) == Some((true, H3_NO_ERROR))
    &&& !unproved(a) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// `took_last` is of the acts without recovery's too.
proof fn lemma_took_blind(a: Seq<Act>, g: Seq<Act>, s: int) -> (v: int)
    requires
        strip(a) == strip(g),
        took_last(g, s),
    ensures
        0 <= v < a.len() && a[v] is Opened && !works_on(a, v + 1),
        forall|t: int| v < t < a.len() ==> !heard_act(#[trigger] a[t]),
{
    let v = lemma_place(a, g, s);
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let n = lemma_place(g, a, t);
            assert(live_act(g[n]) || heard_act(g[n]));
            lemma_place_order(g, a, v, t, s, n);
            assert(s < n);
            assert(works_on(g, s + 1) || heard_act(g[n]));
        }
    }
    v
}

/// Act `z` of `a` sends an application close with `code`: the connection recorded that close.
pub(crate) proof fn lemma_recorded(h: Seq<Ev>, a: Seq<Act>, v: quic::api_spec::conn_view::SpecConn, code: u64)
    requires
        shut_by(sents(a), v),
        closed_by_us(h, a) == Some((true, code)),
    ensures
        !(v.v_phase_spec() is Open),
        v.v_close_spec() matches Some((app, c, _)) && app && c == code,
        exists|i: int| 0 <= i < sents(a).len() && has_close(#[trigger] sents(a)[i]),
{
    let (n, j, i) = crate::close_said::lemma_first_shut(h, a);
    let ps = a[n]->Sent_ps;
    lemma_sent_place(a, n);
    let z = sents(a.take(n)).len() as int;
    assert(recorded(ps, v)) by {
        reveal(shut_by);
        assert(recorded(sents(a)[z], v));
    }
    assert(ps[j].frames[i] is ConnectionClose);
    assert(has_close(sents(a)[z]));
}

/// The unit `m` that ended the connection of slot `c`, whose close at view `i` is H3_NO_ERROR's, was a stopping server's `Part`: a packet of the
/// life that no connection took after is one of those it had before.
#[verifier::spinoff_prover]
proof fn lemma_part_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            &&& led_of(run, units, i).0.who.contains_key(c)
            &&& 0 <= v < a.len() && a[v] is Opened && !works_on(a, v + 1)
            &&& forall|t: int| v < t < a.len() ==> !heard_act(#[trigger] a[t])
            &&& closed_by_us(h, a) == Some((true, H3_NO_ERROR))
        }),
    ensures
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    let a = w.ls[w.who[c]].acts;
    let q = run[i].slots[c].q;
    crate::shut::lemma_shut_upto(h, cfg, run, units, i);
    assert(shut_by(sents(a), q.v_conn_spec()) && sents(a) == sent_log(q)) by {
        reveal(lives_shut);
    }
    lemma_recorded(h, a, q.v_conn_spec(), H3_NO_ERROR);
    assert(shows_app(run, c, i, H3_NO_ERROR)) by {
        let z = choose|z: int| 0 <= z < sents(a).len() && has_close(#[trigger] sents(a)[z]);
        assert(has_close(sent_log(q)[z]));
        reveal(shows_app);
    }
    assert(over_from(run, c, m, i)) by {
        assert forall|k: int| m < k < i implies !conn_open((#[trigger] run[k]).slots[c].q) by {
            lemma_still_shut(h, cfg, run, units, m, i, k, c);
        }
        reveal(over_from);
    }
    lemma_shut_since(h, cfg, run, units, m, i, c, H3_NO_ERROR);
    lemma_shut_part(h, cfg, run, units, m, c);
    lemma_part_hears_nothing(h, cfg, run, units, m, i, c, v);
}

/// A connection that is not open stays so.
pub(crate) proof fn lemma_still_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        ends_unit(run, m, i, c),
        i <= units.len(),
        m < k <= i,
    ensures
        !conn_open(run[k].slots[c].q),
    decreases k,
{
    hide(server_ok_run);
    if k > m + 1 {
        lemma_still_shut(h, cfg, run, units, m, i, k - 1, c);
        let n = k - 1;
        lemma_run_closes(h, cfg, run, units, n);
        assert(close_kept(run[n], run[n + 1], c));
        assert(run[n].slots.contains_key(c) && run[n + 1].slots.contains_key(c));
    }
}

/// The acts a stopping server's step adds to a life are of no packet taken.
#[verifier::spinoff_prover]
proof fn lemma_part_adds_none(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        u is Part,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        0 <= j < r.0.ls.len(),
    ensures
        forall|v: int| r.0.ls[j].acts.len() <= v < led_next(old, u, new, at, r).0.ls[j].acts.len() ==> !crate::heard::is_rx(
            #[trigger] led_next(old, u, new, at, r).0.ls[j].acts[v]),
{
    crate::calm::lemma_unit_deaf(old, u, new, r.0);
    crate::calm::lemma_led_deaf(old, u, new, at, r);
    let (x, y, z) = (r.0.ls[j], crate::exact::moved_next(old, u, new, r.0).ls[j], led_next(old, u, new, at, r).0.ls[j]);
    assert(crate::calm::deaf_on(x, y));
    assert(crate::calm::deaf_on(y, z));
    assert forall|v: int| x.acts.len() <= v < z.acts.len() implies !crate::heard::is_rx(#[trigger] z.acts[v]) by {
        if v < y.acts.len() {
            assert(z.acts[v] == y.acts[v]);
        }
    }
}

/// The lives after unit `m` are its step from those before it.
proof fn lemma_step_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
    ensures
        led_of(run, units, m + 1) == led_next(run[m], units[m], run[m + 1], crate::exact::place_of(run, units, m), led_of(run, units, m)),
        world_ok(run[m], led_of(run, units, m).0),
        unit_ok(run[m], units[m], run[m + 1]),
{
    hide(server_ok_run);
    lemma_led_told(h, cfg, run, units, m);
}

/// The life of the connection that unit ended has act `v` of view `i`'s right after it.
#[verifier::spinoff_prover]
proof fn lemma_ender_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && a[v] is Opened
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let z = led_of(run, units, m + 1).0.ls[j];
            &&& 0 <= j < led_of(run, units, m).0.ls.len()
            &&& v < z.acts.len() && z.acts[v] == led_of(run, units, i).0.ls[j].acts[v]
        }),
{
    hide(server_ok_run);
    hide(led_of);
    assert(live_act(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts[v]));
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    reveal(ender_life);
}

/// The unit after view `m`, a part of the server's own, gives life `j` nothing it heard.
#[verifier::spinoff_prover]
proof fn lemma_part_deaf(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Part,
        ender_life(h, run, units, m, i, c, j, v),
    ensures
        crate::calm::deaf_on(led_of(run, units, m).0.ls[j], led_of(run, units, m + 1).0.ls[j]),
{
    hide(server_ok_run);
    lemma_led_told(h, cfg, run, units, m);
    reveal(ender_life);
    let (old, u, new, r) = (run[m], units[m], run[m + 1], led_of(run, units, m));
    let at = crate::exact::place_of(run, units, m);
    assert(led_of(run, units, m + 1) == led_next(old, u, new, at, r)) by {
        reveal(led_of);
    }
    crate::calm::lemma_unit_deaf(old, u, new, r.0);
    crate::calm::lemma_led_deaf(old, u, new, at, r);
    let (x, y, z) = (r.0.ls[j], crate::exact::moved_next(old, u, new, r.0).ls[j], led_of(run, units, m + 1).0.ls[j]);
    assert(crate::calm::deaf_on(x, y));
    assert(crate::calm::deaf_on(y, z));
}

/// A stopping server's step takes no packet: one that a life had after it, it had before.
#[verifier::spinoff_prover]
proof fn lemma_part_hears_nothing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        units[m] is Part,
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && a[v] is Opened
        }),
    ensures
        v < led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len(),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(live_act(a[v]));
    lemma_ender_at(h, cfg, run, units, m, i, c, v);
    lemma_step_at(h, cfg, run, units, m);
    let r = led_of(run, units, m);
    lemma_part_adds_none(run[m], units[m], run[m + 1], crate::exact::place_of(run, units, m), r, j);
    let z = led_of(run, units, m + 1).0.ls[j];
    if v >= r.0.ls[j].acts.len() {
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    lemma_part_deaf(h, cfg, run, units, m, i, c, j, v);
    reveal(ender_life);
    let (x, z) = (led_of(run, units, m).0.ls[j], led_of(run, units, m + 1).0.ls[j]);
    if v >= x.acts.len() {
        assert(z.acts[v] == a[v]);
        assert(!crate::heard::is_rx(z.acts[v]));
    }
}

/// Stripping keeps every datagram sent.
proof fn lemma_closed_blind(h: Seq<Ev>, a: Seq<Act>)
    ensures
        closed_by_us(h, a) == closed_by_us(h, strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_closed_blind(h, b);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(b));
        }
    }
}

/// `gone_ok` of such a life, whole: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_stop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_by_stop(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (g, at) = (ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] stop_close_at(h, cfg, ls[j], g, at, s);
    let (i, c) = lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    reveal(lift_from);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let a = ts[j].acts.drop_last();
    let v = lemma_took_blind(a, g, s);
    assert(closed_by_us(h, a) == closed_by_us(h, g)) by {
        lemma_closed_blind(h, a);
        lemma_closed_blind(h, g);
    }
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    lemma_part_after(h, cfg, run, units, m, i, c, v);
    lemma_kept_else(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    assert(at == run[i].hist.len() as int);
    lemma_stop_cases(h, cfg, ls[j], s, x);
}

/// The wait had run out, or the three PTOs.
#[verifier::spinoff_prover]
proof fn lemma_stop_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        stop_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        kept_or_why(h, cfg, m, m.acts.drop_last()),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    assert(took_last(a, s));
    assert(live_act(a[s]));
    lemma_before(h, m, x);
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
    if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_by_waited(h, cfg, m, s, n, x);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_stop_lasted(h, cfg, m, s, n, at, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stop_lasted(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, at: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 1,
        ({
            let a = m.acts.drop_last();
            &&& stop_close_at(h, cfg, m, a, at, s)
            &&& 0 <= s < n <= a.len()
            &&& lasted_at(h, cfg, m, a, n)
            &&& forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls)
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    lemma_before(h, m, x);
    assert forall|i: int, j: int| 0 < i <= j <= a.len() implies time_of(h, #[trigger] a.take(i)) <= time_of(h, #[trigger] a.take(j)) by {
        assert(a.take(i) =~= m.acts.take(i) && a.take(j) =~= m.acts.take(j));
        lemma_time_on(h, m, i, j);
    }
    assert(!ending(h, cfg, m, a.take(0))) by {
        let z: int = 0;
        assert(!ending(h, cfg, m, a.take(z + 0)));
    }
    let e = lemma_end_time(h, cfg, m, a, n);
    assert(e > s) by {
        if e <= s {
            assert(!ending(h, cfg, m, a.take(e + 0)));
        }
    }
    assert(kept_for(h, cfg, m, a.take(e), false) == kept_for(h, cfg, m, a.take(n), false)) by {
        lemma_same_kept(h, cfg, m, a, s + 1, e, x);
        lemma_same_kept(h, cfg, m, a, s + 1, n, x);
    }
    lemma_ended_by(h, cfg, m, a, e, n);
}

} // verus!
