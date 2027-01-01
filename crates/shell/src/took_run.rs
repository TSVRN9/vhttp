//! What the run tells, for `uses_took`, of the unit that ended a connection by the packet it took (`gone_first::ended_first`), and that the
//! period it left is over at the view. In a module of its own: beside `uses_took`'s lemmas these are many times over the rlimit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{ended_first, first_ended, lemma_run_first, took_far};
use crate::gone_kept::*;
use crate::gone_lift::{lemma_dry_why, lemma_why_state, lemma_why_told};
use crate::gone_told::*;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::resting::{lemma_cut_home, lemma_run_len};
use crate::still::all_within;
use crate::strip::*;
use crate::theorem::*;
use crate::uses_ended::*;
use crate::woven::*;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The run cut at view `i`: what `gone_first::lemma_run_first` asks of it.
#[verifier::opaque]
pub(crate) open spec fn cut_at(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, ms: Seq<Life>, i: int, m: int,
    c: ConnId, j: int, x: Addr) -> bool {
    &&& server_ok_run(g, cfg, r2, u2) && run_ok(g, cfg, r2, u2) && i == u2.len() && ends_unit(r2, m, i, c)
    &&& r2[m] == run[m] && r2[m + 1] == run[m + 1] && r2[m].slots.contains_key(c) && u2[m] == units[m]
    &&& led_of(r2, u2, i) == led_of(run, units, i) && led_of(r2, u2, m) == led_of(run, units, m) && led_of(r2, u2, m + 1) == led_of(run, units, m + 1)
    &&& whole_of(r2, u2, m) == whole_of(run, units, m) && whole_of(r2, u2, m + 1) == whole_of(run, units, m + 1)
    &&& tps_as(led_of(r2, u2, i).0, ms)
    &&& stayed(g, led_of(r2, u2, i).0, j, x)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        cut_at(run[i].hist, cfg, run, units, cut(run, units, i).0, cut(run, units, i).1, ms, i, m, c, j, x),
{
    hide(server_ok_run);
    let g = run[i].hist;
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    lemma_run_len(h, cfg, run, units);
    lemma_cut_lives(run, units, i, m);
    lemma_cut_lives(run, units, i, m + 1);
    lemma_cut_lives(run, units, i, i);
    assert(r2[m] == run[m] && r2[m + 1] == run[m + 1] && u2[m] == units[m]);
    assert(run_ok(g, cfg, r2, u2)) by {
        reveal(server_ok_run);
    }
    assert(ends_unit(r2, m, i, c)) by {
        assert forall|k: int| m + 1 <= k <= i implies #[trigger] r2[k] == run[k] by {}
        assert(stays(run, c, m + 1, i));
        assert(stays(r2, c, m + 1, i));
    }
    reveal(cut_at);
}

/// What the run tells of the unit that took the packet, by the run cut at view `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_first(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, ms: Seq<Life>, i: int,
    m: int, c: ConnId, v: int, j: int, x: Addr)
    requires
        cut_at(g, cfg, run, units, r2, u2, ms, i, m, c, j, x),
        0 <= j < led_of(run, units, i).0.ls.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        ended_first(g, cfg, r2, u2, ms[j], m, c, j, led_of(run, units, i).0.ls[j].acts[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(cut_at);
    lemma_run_first(g, cfg, r2, u2, ms, m, i, c, j, x, v);
    assert(server_ok_run(g, cfg, r2, u2) && run_ok(g, cfg, r2, u2) && ends_unit(r2, m, i, c));
    crate::took_path::lemma_packet_path(g, cfg, r2, u2, i, m, c, j, x);
}

/// HTTP/3 closed the connection `n` for what the packet that ends `a` brought: the PTO it left is that of all of it (`gone_first::first_ended`).
#[verifier::opaque]
pub(crate) open spec fn app_kept(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: quic::api_spec::conn_view::SpecConn) -> bool {
    let p = n.v_pto_spec();
    crate::gone_first::app_closing(n) ==> p == u64::MAX || 3 * p >= kept_for(g, cfg, l, a, false)
}

/// The unit that ended the connection took the packet `y`: what `gone_first::ended_first` says of it, of the run itself.
#[verifier::opaque]
pub(crate) open spec fn took_in(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act) -> bool {
    let (q, o) = (whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y));
    let p = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
    &&& q.len() > 0 && time_of(g, q) == run[m].last_now
    &&& crate::gone_kept::after_first(whole_of(run, units, m + 1)[j], q, o)
    &&& !(units[m] is Observe)
    &&& p == u64::MAX || 3 * p >= ended_for(g, cfg, l, q.push(o), false)
    &&& app_kept(g, cfg, l, q.push(o), run[m + 1].slots[c].q.h3s.conn)
    &&& crate::gone_first::long_pto(g, cfg, l, q, o, run[m + 1].slots[c])
    &&& crate::gone_first::app_closing(run[m + 1].slots[c].q.h3s.conn) ==> crate::gone_first::whole_pto(g, cfg, l, q, o, run[m + 1].slots[c])
    &&& quictls::ends::ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, false)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_in(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, ms: Seq<Life>, i: int, m: int,
    c: ConnId, j: int, x: Addr, y: Act)
    requires
        cut_at(g, cfg, run, units, r2, u2, ms, i, m, c, j, x),
        0 <= m < i <= units.len(),
        run.len() == units.len() + 1,
        ended_first(g, cfg, r2, u2, ms[j], m, c, j, y),
    ensures
        took_in(g, cfg, run, units, ms[j], m, c, j, y),
{
    hide(server_ok_run);
    reveal(cut_at);
    reveal(ended_first);
    reveal(first_ended);
    reveal(app_kept);
    reveal(took_in);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_ended(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act, timed: bool)
    requires
        took_in(g, cfg, run, units, l, m, c, j, y),
    ensures
        !(units[m] is Observe),
        quictls::ends::ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, timed),
{
    reveal(took_in);
    reveal(quictls::ends::ended_in);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
    ensures
        run_told(h, cfg, run, units, ls),
{
    reveal(run_told);
}

/// ... and the period it left is over at view `i`: nothing else than a timer had ended it, which finds nothing that had to.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    j: int, x: Addr, y: Act)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_in(run[i].hist, cfg, run, units, ms[j], m, c, j, y),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& g.is_prefix_of(h)
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& closed_by_us(g, a) is None
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() <= run[i].last_now,
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let z = ms[j];
    let timed = times_out(run[m], units[m], run[m + 1], c);
    lemma_took_ended(g, cfg, run, units, z, m, c, j, y, timed);
    lemma_told(h, cfg, run, units, ls);
    lemma_not_dry(h, cfg, run, units, ls, ms, i, m, c, j, x, timed);
    lemma_packet_state(h, cfg, run, units, m, i, c, timed);
    lemma_why_state(h, cfg, run, units, m, i, c, b);
    lemma_why_told(h, cfg, run, units, ls, m, i, c, b);
    lemma_never_asked(h, cfg, run, units, i, c, j, x);
    lemma_not_these(h, cfg, ls[j], z, g, b, a);
    if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        assert(ls[j].out == z.out && ls[j].tp == z.tp && ls[j].odcid == z.odcid) by {
            reveal(same_life);
        }
        lemma_timed_none(h, cfg, run, units, ls, k, i, c, j, z, a);
        assert(false);
    }
    assert(end_of(run, m, c) <= run[i].last_now);
}

/// Its numbers did not close it at once: a space of the connection that the close is wanted of has some left.
#[verifier::spinoff_prover]
proof fn lemma_not_dry(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int,
    x: Addr, timed: bool)
    requires
        one_clock(h),
        stayed(h, led_of(run, units, i).0, j, x),
        server_ok_run(h, cfg, run, units),
        0 <= j < led_of(run, units, i).0.ls.len(),
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        timed == times_out(run[m], units[m], run[m + 1], c),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> timed,
{
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !timed {
        let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
        lemma_dry_why(h, cfg, run, units, ls, m, i, c, b);
        lemma_never_asked(h, cfg, run, units, i, c, j, x);
        lemma_not_these(h, cfg, ls[j], ms[j], g, b, a);
    }
}

/// The reasons for the slot's state at view `i`, kept for the period that unit `m` left.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, timed: bool)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(units[m] is Observe),
        quictls::ends::ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, timed),
        timed == times_out(run[m], units[m], run[m + 1], c),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> timed,
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            crate::gone_kept::drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::gone::lemma_over(h, cfg, run, units, m, c);
    crate::gone::lemma_over(h, cfg, run, units, m + 1, c);
    assert(unit_ok(run[m], units[m], run[m + 1]));
    lemma_kept_first(run, units, m, c);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

} // verus!
