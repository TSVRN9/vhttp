//! `master::gone_ok`, the clause, of a connection to one address that a timer ended and that no other ground did: its state goes once it
//! had been idle for `idle_at`, or its handshake was past its deadline (RFC 9000 §10.1). `gone_waited` (gone_waited.rs) says it of the acts
//! up to the timer's unit; here it is said of all the acts before `Gone`, for a connection that is not open hears no packet, calls no TLS and
//! sends nothing but its close (over.rs), so neither deadline moves.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::born_shut::closed_at_birth;
use crate::blind_gone::{lemma_asked_blind, lemma_moved, lemma_rest_last};
use crate::gone_home::lemma_unretired;
use crate::gone_pn::{gone_else_dry, numbers_out, told_end, lemma_gone_how_dry, lemma_rest_dry, lemma_rest_is_spent};
use crate::blind_rest::{alike, lemma_folds};
use crate::calm::{deaf_on, lemma_led_deaf, lemma_unit_deaf};
use crate::exact::*;
use crate::gone_closed::{closed_by_server, closed_by_packet};
use crate::gone_still::closed_after;
use crate::gone_brought::closed_brought;
use crate::gone_stop::closed_by_stop;
use crate::gone_fits::closed_fits;
use crate::gone_held::closed_held;
use crate::gone_early::closed_early;
use crate::gone_past::closed_past;
use crate::gone_woken::closed_woken;
use crate::gone_halt::closed_halted;
use crate::gone_stopped::closed_stopped;
use crate::gone_probed::closed_probed;
use crate::gone_lead::closed_led;
use crate::gone_late::closed_late;
use crate::gone_tls::closed_by_tls;
use crate::gone_tls_born::closed_tls_born;
use crate::gone::*;
use crate::gone_lift::{lemma_lift_from, lift_from};
use crate::gone_told::*;
use crate::heard::is_rx;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::{lemma_blind_idle, lemma_first_time};
use crate::story::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::rtt_base;
use quic::api_spec::p10a::hs_deadline;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// `gone_pn::gone_else_dry` but for a PATH_CHALLENGE that no answer came to: a connection to one address sends none (`gone_unasked`).
pub open spec fn gone_else_unasked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    told_end(h, a, at) || (unproved(a) || numbers_out(h, a)) && shut_said(h, cfg, l, a)
}

/// The ways a state may go that is not proved: the client used several addresses (and no first packet closed the connection), or the acts have a reason to end the connection that is no
/// time, or a close that may not have gone (to a client that never proved its address), and it was ended neither by a
/// packet it took (`closed_by_packet`) nor by a close of ours (`closed_by_server`, and `closed_by_stop` after a packet that did not end it),
/// nor by a handshake TLS failed (`closed_by_tls`, and `closed_tls_born` in the first datagram whatever its ACKs) or the first packet of its first datagram (`closed_at_birth`), and it was no close the
/// amplification limit held back (`closed_held`; `closed_woken` where the client sent more and the server slept after it; `closed_early` where
/// the client sent nothing once the period from the packet was over; `closed_halted` where
/// the reason came with a later clock read, as a server asked to stop has one; `closed_stopped` where that is the only reason there ever was, whatever
/// clock reads came; `closed_probed` where it came after a datagram of ours that
/// followed the last packet; `closed_fits` where the limit of §8.1 could not have held it back at all; `closed_past` whatever the client did after the packet, the room being read when the period from it was over), nor one of ours after a packet that was an
/// application's close or left the probe timeout no shorter, to a proved client or gone at the packet's time (`closed_after`), nor one
/// after a packet that was not the first of its datagram, with no ACK frames in two of its packets of one packet number space
/// (`closed_led`), nor a close of our choice
/// first sent after the connection ended, to a client whose max_ack_delay is not the default (`closed_late`)
/// (carryover e5-deadlines). Nothing is excused of a connection whose numbers `master::spent` says are used up: `gone_ok` takes that for itself.
/// The reasons are
/// `gone_pn`'s: numbers used up are `master::spent`, and the client's asking us to retire connection IDs is none. A path that failed is
/// none either: a connection to one address never asks it (`gone_unasked`), and nor is the server's having asked, which such a one never does.
pub open spec fn gone_excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& !spent(h, cfg, l, a)
    &&& {
        ||| !(exists|x: Addr| #[trigger] one_address(h, l, x)) && !closed_at_birth(h, cfg, l, a, at)
        ||| gone_else_unasked(h, cfg, l, a, at) && !asked_ever(h, a) && !closed_by_packet(h, cfg, l, a, at) && !closed_by_server(h, cfg, l, a, at)
            && !closed_by_stop(h, cfg, l, a, at) && !closed_by_tls(h, cfg, l, a, at) && !closed_tls_born(h, cfg, l, a, at) && !closed_held(h, cfg, l, a, at)
            && !closed_woken(h, cfg, l, a, at) && !closed_early(h, cfg, l, a, at) && !closed_past(h, cfg, l, a, at) && !closed_halted(h, cfg, l, a, at)
            && !closed_stopped(h, cfg, l, a, at)
            && !closed_at_birth(h, cfg, l, a, at) && !closed_after(h, cfg, l, a, at) && !closed_brought(h, cfg, l, a, at) && !closed_led(h, cfg, l, a, at)
            && !closed_late(h, cfg, l, a) && !closed_probed(h, cfg, l, a, at) && !closed_fits(h, l, a, at)
    }
}

/// What the clock facts of a life need: it began with a packet, and its clock reads are reads, after that datagram and in order.
pub open spec fn clocked(h: Seq<Ev>, l: Life) -> bool {
    &&& l.acts.len() > 0
    &&& (l.acts[0] is Opened || l.acts[0] is Refused) && 0 <= born(l) < h.len()
    &&& forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> born(l) < at < h.len() && h[at] is Clock)
    &&& forall|i: int, j: int|
        0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((#[trigger] l.acts[j]) matches Act::Tick {
            at: b,
        } ==> at < b))
}

/// ... which a life has whole, if it has them without loss recovery's acts.
pub(crate) proof fn lemma_whole_clocked(h: Seq<Ev>, l: Life, m: Life)
    requires
        ticks_ok(h, l),
        strip(l.acts) == strip(m.acts),
        starts(l.acts) && starts(m.acts),
        m.acts.len() > 0,
        life_timed(h, m),
    ensures
        clocked(h, m),
{
    assert(clocked(h, l));
    lemma_strip_head(l.acts);
    lemma_strip_head(m.acts);
    assert(blank(l.acts[0]) == blank(m.acts[0]));
    assert(born(m) == born(l));
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Tick { at } ==> born(m) < at < h.len() && h[at] is Clock) by {
        if m.acts[i] is Tick {
            let z = lemma_place(l.acts, m.acts, i);
            assert(blank(l.acts[z]) == blank(m.acts[i]));
            assert(l.acts[z] == m.acts[i]);
        }
    }
}

/// Every other state that goes, goes as `gone_ok` has it.
#[verifier::opaque]
pub open spec fn gone_timed(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() matches Act::Gone { at } ==> gone_excused(h, cfg, l, l.acts.drop_last(), at) || gone_ok(h, cfg, l, l.acts.drop_last()))
}

// =====================================================================================================================
// The clock
// =====================================================================================================================

/// The clock read that a turn is in is one, and no earlier than any before it.
proof fn lemma_tick_at(h: Seq<Ev>, p: int, r: int)
    requires
        0 <= p <= r < h.len(),
        h[p] is Clock,
    ensures
        p <= tick_of(h, r) <= r,
        h[tick_of(h, r)] is Clock,
    decreases r,
{
    if r > p && !(h[r] is Clock) {
        lemma_tick_at(h, p, r - 1);
    }
}

proof fn lemma_clock_rises(h: Seq<Ev>, p: int, q: int)
    requires
        one_clock(h),
        0 <= p <= q < h.len(),
        h[p] is Clock,
        h[q] is Clock,
    ensures
        ev_now(h[p]) <= ev_now(h[q]),
    decreases q,
{
    if p < q {
        assert(clock_ok(h, q));
        lemma_tick_at(h, p, q - 1);
        lemma_clock_rises(h, p, tick_of(h, q - 1));
    }
}

/// The time after the first acts of a life is no later than any clock read that stands behind them.
proof fn lemma_time_under(h: Seq<Ev>, l: Life, n: int, k: int)
    requires
        one_clock(h),
        clocked(h, l),
        0 < n <= k < l.acts.len(),
        l.acts[k] is Tick,
    ensures
        time_of(h, l.acts.take(n)) <= ev_now(h[l.acts[k]->Tick_at]),
    decreases n,
{
    let a = l.acts.take(n);
    let t = l.acts[k]->Tick_at;
    assert(a.last() == l.acts[n - 1]);
    assert(born(l) < t < h.len() && h[t] is Clock);
    if n > 1 {
        assert(a.drop_last() =~= l.acts.take(n - 1));
    }
    match l.acts[n - 1] {
        Act::Tick { at } => {
            assert(born(l) < at < h.len() && h[at] is Clock);
            assert(at < t);
            lemma_clock_rises(h, at, t);
        },
        _ => {
            if n > 1 {
                lemma_time_under(h, l, n - 1, k);
            } else {
                let b = born(l);
                assert(clock_ok(h, b));
                match h[b] {
                    Ev::Clock { .. } => {
                        lemma_clock_rises(h, b, t);
                    },
                    Ev::Recv { .. } | Ev::Sent { .. } => {
                        assert(tick_of(h, b) <= b) by {
                            crate::resets_left::lemma_clock_before(h, b);
                        }
                        crate::resets_left::lemma_clock_before(h, b);
                        lemma_clock_rises(h, tick_of(h, b), t);
                    },
                    _ => {},
                }
            }
        },
    }
}

/// ... so it only goes on.
pub(crate) proof fn lemma_time_on(h: Seq<Ev>, l: Life, n: int, m: int)
    requires
        one_clock(h),
        clocked(h, l),
        0 < n <= m <= l.acts.len(),
    ensures
        time_of(h, l.acts.take(n)) <= time_of(h, l.acts.take(m)),
    decreases m - n,
{
    if n < m {
        lemma_time_on(h, l, n, m - 1);
        let a = l.acts.take(m);
        assert(a.drop_last() =~= l.acts.take(m - 1));
        assert(a.last() == l.acts[m - 1]);
        if l.acts[m - 1] is Tick {
            lemma_time_under(h, l, m - 1, m - 1);
        }
    }
}

// =====================================================================================================================
// What stays where it was
// =====================================================================================================================

/// Acts that are none of an open connection's and no TLS call move neither deadline.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, n: int, m: int, x: Addr)
    requires
        0 < n <= m <= g.len(),
        homebody(h, g, x),
        forall|v: int| n <= v < g.len() ==> !live_act(#[trigger] g[v]) && !(g[v] is Tls),
    ensures
        tls(h, cfg, l, g.take(m)) == tls(h, cfg, l, g.take(n)),
        last_active(h, g.take(m)) == last_active(h, g.take(n)),
        rtt(h, cfg, l, g.take(m), x).smoothed == rtt(h, cfg, l, g.take(n), x).smoothed,
        rtt(h, cfg, l, g.take(m), x).var == rtt(h, cfg, l, g.take(n), x).var,
    decreases m - n,
{
    if n < m {
        lemma_still(h, cfg, l, g, n, m - 1, x);
        let a = g.take(m);
        let y = g[m - 1];
        assert(a.drop_last() =~= g.take(m - 1));
        assert(a.last() == y);
        assert(!live_act(y) && !(y is Tls));
        assert(home_act(h, y, x)) by {
            reveal(homebody);
        }
        if y is Sent {
            let ps = y->Sent_ps;
            assert(only_closes(ps));
            assert forall|i: int| 0 <= i < ps.len() implies !eliciting((#[trigger] ps[i]).frames) by {
                assert forall|f: int| 0 <= f < ps[i].frames.len() implies !quic::payload::ack_eliciting(
                    quic::frame::spec_frame_type(#[trigger] ps[i].frames[f])) by {
                    assert(ps[i].frames[f] is ConnectionClose);
                }
            }
        }
    }
}

/// The deadlines that had passed after the first `n` acts have passed after all of them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_gone_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, n: int, x: Addr)
    requires
        0 < n <= g.len(),
        homebody(h, g, x),
        g[0] is Opened || g[0] is Refused,
        forall|v: int| n <= v < g.len() ==> !live_act(#[trigger] g[v]) && !(g[v] is Tls),
        time_of(h, g.take(n)) <= time_of(h, g),
        (idle_end(h, cfg, l, g.take(n)) matches Some(d) && d <= time_of(h, g.take(n))) || !hs_complete(h, cfg, l, g.take(n)) && hs_deadline(
            time_of(h, g.take(n).take(1))) <= time_of(h, g.take(n)),
    ensures
        gone_ok(h, cfg, l, g),
{
    let f = g.take(n);
    assert(g.take(g.len() as int) =~= g);
    lemma_still(h, cfg, l, g, n, g.len() as int, x);
    assert(f.take(1) =~= g.take(1));
    assert(current_path(h, cfg, l, g) == x && current_path(h, cfg, l, f) == x) by {
        assert(homebody(h, f, x)) by {
            lemma_home_take(h, f, g, x);
        }
        assert(f[0] == g[0]);
        lemma_home_path(h, cfg, l, g, x);
        lemma_home_path(h, cfg, l, f, x);
    }
    crate::gone_waited::lemma_three(h, cfg, l, g, x);
    crate::gone_waited::lemma_three(h, cfg, l, f, x);
    assert(three_ptos(h, cfg, l, g) == three_ptos(h, cfg, l, f));
    assert(kept_for(h, cfg, l, g, false) == three_ptos(h, cfg, l, g));
    assert(hs_complete(h, cfg, l, g) == hs_complete(h, cfg, l, f));
}

/// Where the lives without loss recovery's acts have no TLS call after the first `a0`, the whole ones have none either.
proof fn lemma_blind_mute(b: Seq<Act>, g: Seq<Act>, p: int, n: int)
    requires
        strip(b) == strip(g),
        0 <= p <= b.len(),
        0 <= n <= g.len(),
        strip(b.take(p)) == strip(g.take(n)),
        forall|v: int| p <= v < b.len() ==> !is_rx(#[trigger] b[v]),
    ensures
        forall|v: int| n <= v < g.len() ==> !(#[trigger] g[v] is Tls),
{
    assert forall|v: int| n <= v < g.len() implies !(#[trigger] g[v] is Tls) by {
        if g[v] is Tls {
            let u = lemma_place(b, g, v);
            assert(b[u] is Tls);
            if u < p {
                lemma_strip_take(b, u, p);
                lemma_strip_take(g, n, v);
                assert(!is_rec(b[u]));
            }
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A unit that takes no packet and pumps nothing makes no life hear.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_mute(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        !(u is Datagram || u is Pump),
        0 <= j < r.0.ls.len(),
    ensures
        j < led_next(old, u, new, at, r).0.ls.len(),
        deaf_on(r.0.ls[j], led_next(old, u, new, at, r).0.ls[j]),
{
    lemma_unit_deaf(old, u, new, r.0);
    lemma_led_deaf(old, u, new, at, r);
    let (a, b, c) = (r.0.ls[j], crate::exact::moved_next(old, u, new, r.0).ls[j], led_next(old, u, new, at, r).0.ls[j]);
    assert(deaf_on(a, b));
    assert(deaf_on(b, c));
    assert forall|i: int| a.acts.len() <= i < c.acts.len() implies !is_rx(#[trigger] c.acts[i]) by {
        if i < b.acts.len() {
            assert(c.acts[i] == b.acts[i]);
        }
    }
}

/// After the timer of unit `k` closed slot `c`, its life hears no packet and calls no TLS.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_mute_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ts),
        i <= units.len(),
        timed_slot(run, units, k, i, c),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            &&& 0 <= j < ts.len()
            &&& led_of(run, units, k).0.ls[j].acts.len() <= ts[j].acts.len()
            &&& forall|v: int| led_of(run, units, k).0.ls[j].acts.len() <= v < ts[j].acts.len() ==> !is_rx(#[trigger] ts[j].acts[v])
        }),
{
    assert(stays(run, c, k, k + 1));
    lemma_who_back(h, cfg, run, units, k, k + 1, c);
    let j = led_of(run, units, k).0.who[c];
    lemma_led_told(h, cfg, run, units, k);
    lemma_unit_mute(run[k], units[k], run[k + 1], crate::exact::place_of(run, units, k), led_of(run, units, k), j);
    let a0 = led_of(run, units, k).0.ls[j].acts;
    let a1 = led_of(run, units, k + 1).0.ls[j].acts;
    crate::over::lemma_over(h, cfg, run, units, ts, k + 1, c, j);
    crate::received::lemma_lives_then(h, cfg, run, units, ts, k + 1, j);
    assert(a1.is_prefix_of(ts[j].acts));
    lemma_mute_glue(ts[j], a0.len() as int, a1);
}

/// Deaf up to `a1`, and over from there: deaf from `n` on.
proof fn lemma_mute_glue(l: Life, n: int, a1: Seq<Act>)
    requires
        0 <= n <= a1.len(),
        a1.is_prefix_of(l.acts),
        forall|v: int| n <= v < a1.len() ==> !is_rx(#[trigger] a1[v]),
        crate::over::over_since(l, a1.len() as int),
    ensures
        n <= l.acts.len(),
        forall|v: int| n <= v < l.acts.len() ==> !is_rx(#[trigger] l.acts[v]),
{
    assert forall|v: int| n <= v < l.acts.len() implies !is_rx(#[trigger] l.acts[v]) by {
        if v < a1.len() {
            assert(l.acts[v] == a1[v]);
        }
    }
}

/// The acts of life `j` at the timer's unit `k`, whole and not: the first of those at the end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timer_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        timed_slot(run, units, k, i, c),
    ensures
        led_of(run, units, k).0.who[c] == led_of(run, units, i).0.who[c],
        ({
            let j = led_of(run, units, i).0.who[c];
            let (f, a0) = (whole_of(run, units, k)[j], led_of(run, units, k).0.ls[j].acts);
            &&& a0.len() > 0
            &&& a0.is_prefix_of(led_of(run, units, i).0.ls[j].acts)
            &&& strip(f) == strip(a0)
            &&& f.is_prefix_of(whole_of(run, units, units.len() as int)[j])
        }),
{
    lemma_timer_after(h, cfg, run, units, k, i, c);
    lemma_who_back(h, cfg, run, units, k, i, c);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_wholes_upto(h, cfg, run, units, k, units.len() as int);
    lemma_led_heard(h, cfg, run, units, k);
    let j = led_of(run, units, k).0.who[c];
    let (f, a0) = (whole_of(run, units, k)[j], led_of(run, units, k).0.ls[j].acts);
    assert(strip(f) == strip(a0) && f.is_prefix_of(whole_of(run, units, units.len() as int)[j]) && a0.len() > 0) by {
        reveal(wholes);
    }
}

/// The timer had waited: the first `n` of the acts before `Gone` say so, `n` those the life had then.
#[verifier::spinoff_prover]
proof fn lemma_timer_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, k: int, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        timed_slot(run, units, k, i, c),
    ensures
        waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), whole_of(run, units, k)[j].len() as int),
{
    reveal(lift_from);
    assert(tps_as(led_of(run, units, units.len() as int).0, ts));
    crate::gone_waited::lemma_timed_waited(h, cfg, run, units, ts, ls, k, i, c, x, ts[j].acts, ls[j].acts);
}

/// The whole life began with a packet, and every one it opened came from `x`.
proof fn lemma_at_home(h: Seq<Ev>, m: Life, a0: Seq<Act>, f: Seq<Act>, x: Addr)
    requires
        one_address(h, m, x),
        m.acts.len() > 0,
        0 < a0.len() && (a0[0] is Opened || a0[0] is Refused),
        strip(f) == strip(a0),
        starts(f),
        0 < f.len() <= m.acts.len() - 1,
        m.acts.drop_last().take(f.len() as int) == f,
    ensures
        homebody(h, m.acts.drop_last(), x),
        m.acts.drop_last()[0] is Opened || m.acts.drop_last()[0] is Refused,
{
    let g = m.acts.drop_last();
    assert(homebody(h, g, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < g.len() implies home_act(h, #[trigger] g[v], x) by {
            assert(g[v] == m.acts[v]);
        }
    }
    assert(f[0] == g[0]) by {
        assert(g.take(f.len() as int)[0] == g[0]);
    }
    let z = lemma_place(f, a0, 0);
    if z > 0 {
        lemma_strip_take(f, 0, z);
        assert(a0.take(0) =~= Seq::<Act>::empty());
        assert(f.take(0) =~= Seq::<Act>::empty());
        lemma_first_is(a0, f);
    }
    assert(blank(f[0]) == blank(a0[0]));
}

/// Of two lists that are one once stripped, neither begins with a step of recovery's if one begins with a packet.
proof fn lemma_first_is(a: Seq<Act>, b: Seq<Act>)
    requires
        0 < a.len() && (a[0] is Opened || a[0] is Refused),
        0 < b.len(),
        strip(a) == strip(b),
        starts(b),
    ensures
        blank(a[0]) == blank(b[0]),
{
    lemma_strip_head(a);
    lemma_strip_head(b);
}

pub(crate) proof fn lemma_strip_head(a: Seq<Act>)
    requires
        0 < a.len() && !is_rec(a[0]),
    ensures
        0 < strip(a).len() && strip(a)[0] == blank(a[0]),
    decreases a.len(),
{
    if a.len() > 1 {
        assert(a.drop_last()[0] == a[0]);
        lemma_strip_head(a.drop_last());
    } else {
        assert(a.drop_last() =~= Seq::<Act>::empty());
        assert(strip(a.drop_last()) =~= Seq::<Act>::empty());
    }
}

/// The time only went on since the timer.
proof fn lemma_time_after(h: Seq<Ev>, l: Life, a0: Seq<Act>, f: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        ticks_ok(h, l),
        0 < a0.len() <= l.acts.len() - 1,
        l.acts.take(a0.len() as int) == a0,
        strip(f) == strip(a0),
        strip(g) == strip(l.acts.drop_last()),
        starts(a0) && starts(f) && starts(g) && starts(l.acts.drop_last()),
    ensures
        time_of(h, f) <= time_of(h, g),
{
    let a = l.acts.drop_last();
    lemma_time_on(h, l, a0.len() as int, a.len() as int);
    assert(l.acts.take(a.len() as int) =~= a);
    lemma_blind(h, f);
    lemma_blind(h, a0);
    lemma_blind(h, g);
    lemma_blind(h, a);
}

/// The whole acts have no TLS call after the timer's, `f`: the lives without recovery's acts have no packet after the first `a0`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_mute_past(l: Life, a0: Seq<Act>, f: Seq<Act>, g: Seq<Act>)
    requires
        l.acts.len() > 0,
        a0.is_prefix_of(l.acts.drop_last()),
        strip(g) == strip(l.acts.drop_last()),
        strip(f) == strip(a0),
        f.len() <= g.len(),
        g.take(f.len() as int) == f,
        forall|v: int| a0.len() <= v < l.acts.len() ==> !is_rx(#[trigger] l.acts[v]),
    ensures
        forall|v: int| f.len() <= v < g.len() ==> !(#[trigger] g[v] is Tls),
{
    let a = l.acts.drop_last();
    assert(a.take(a0.len() as int) =~= a0);
    assert forall|v: int| a0.len() <= v < a.len() implies !is_rx(#[trigger] a[v]) by {
        assert(a[v] == l.acts[v]);
    }
    lemma_blind_mute(a, g, a0.len() as int, f.len() as int);
}

/// What the two lists of one life say, with no run: `f` the whole acts at the timer, `a0` the same without recovery's, `l` and `m` the
/// life at the end.
#[verifier::spinoff_prover]
proof fn lemma_assembled(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a0: Seq<Act>, f: Seq<Act>, x: Addr)
    requires
        one_clock(h),
        ticks_ok(h, l),
        one_address(h, m, x),
        l.acts.len() > 0 && l.acts.last() is Gone && m.acts.len() > 0,
        starts(l.acts.drop_last()) && starts(m.acts.drop_last()),
        strip(m.acts) == strip(l.acts),
        strip(m.acts.drop_last()) == strip(l.acts.drop_last()),
        0 < a0.len(),
        a0.is_prefix_of(l.acts.drop_last()),
        strip(f) == strip(a0),
        0 < f.len(),
        f.is_prefix_of(m.acts),
        waited_at(h, cfg, m, m.acts.drop_last(), f.len() as int),
        forall|v: int| a0.len() <= v < l.acts.len() ==> !is_rx(#[trigger] l.acts[v]),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, g) = (l.acts.drop_last(), m.acts.drop_last());
    let n = f.len() as int;
    crate::gone_waited::lemma_before_gone(a0, l.acts, f, m.acts);
    assert(g.take(n) == f);
    assert(a.take(a0.len() as int) =~= a0);
    assert(l.acts.take(a0.len() as int) =~= a0);
    assert(a0[0] == l.acts[0] && a0[0] == a[0]);
    assert(f[0] == g[0]) by {
        assert(g.take(n)[0] == g[0]);
    }
    assert(starts(a0) && starts(f));
    lemma_mute_past(l, a0, f, g);
    assert(!works_on(g, n));
    assert forall|v: int| n <= v < g.len() implies !live_act(#[trigger] g[v]) && !(g[v] is Tls) by {}
    lemma_time_after(h, l, a0, f, g);
    assert(ticks_ok(h, l) && (a0[0] is Opened || a0[0] is Refused));
    lemma_at_home(h, m, a0, f, x);
    assert((idle_end(h, cfg, m, f) matches Some(d) && d <= time_of(h, f)) || !hs_complete(h, cfg, m, f) && hs_deadline(
        time_of(h, f.take(1))) <= time_of(h, f));
    lemma_gone_late(h, cfg, m, g, n, x);
}

/// A timer closed it at unit `k`.
#[verifier::spinoff_prover]
proof fn lemma_from_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, k: int, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        timed_slot(run, units, k, i, c),
        one_clock(h),
        ticks_ok(h, ts[j]),
        one_address(h, ls[j], x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_timer_said(h, cfg, run, units, ts, ls, j, x, k, i, c);
    reveal(lift_from);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    lemma_timer_acts(h, cfg, run, units, k, i, c);
    lemma_mute_after(h, cfg, run, units, ts, k, i, c);
    let f = whole_of(run, units, k)[j];
    let a0 = led_of(run, units, k).0.ls[j].acts;
    lemma_strip_len(f);
    lemma_strip_len(a0);
    lemma_assembled(h, cfg, ts[j], ls[j], a0, f, x);
}

/// Why the state of `lemma_lift_timed`'s life was dropped, case by case as `lemma_gone_how_dry` tells it of `ts[j]` (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_lift_cases(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        one_address(h, ls[j], x),
        alike(ts[j], ls[j], ts[j].acts.drop_last(), ls[j].acts.drop_last()),
        !gone_else_unasked(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int),
        !failed_shut(h, cfg, ts[j], ts[j].acts.drop_last()),
        !asked_path(h, ls[j].acts.drop_last()),
        ({
            let (a, at) = (ts[j].acts.drop_last(), run[i].hist.len() as int);
            ||| gone_else_dry(h, cfg, ts[j], a, at) && crate::gone_pn::else_dry_moved(h, cfg, ts[j], crate::woven::whole(run, units, ts)[j], a, at)
            ||| spent(h, cfg, ts[j], a)
            ||| moved_about(h, ts[j])
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (l, m) = (ts[j], ls[j]);
    let (a, g) = (l.acts.drop_last(), m.acts.drop_last());
    let at = run[i].hist.len() as int;
    reveal(lift_from);
    if gone_else_dry(h, cfg, l, a, at) && crate::gone_pn::else_dry_moved(h, cfg, l, crate::woven::whole(run, units, ts)[j], a, at) {
        lemma_dry_whole(h, cfg, run, units, ts, ls, j, x, i, c);
    } else if spent(h, cfg, l, a) {
        // its numbers closed it: the clause's own ground
        lemma_rest_is_spent(h, cfg, l, m, a, g);
        assert(gone_ok(h, cfg, m, g));
    } else if moved_about(h, l) {
        lemma_moved(h, l, m);
        assert(false);
    } else {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        assert(timed_slot(run, units, k, i, c));
        lemma_from_timer(h, cfg, run, units, ts, ls, j, x, k, i, c);
    }
}

/// Its one path was never asked, so none failed; nor did it send a challenge that could be open.
#[verifier::spinoff_prover]
proof fn lemma_lift_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        ts[j].acts.len() > 0,
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        strip(ts[j].acts.drop_last()) == strip(ls[j].acts.drop_last()),
    ensures
        !failed_shut(h, cfg, ts[j], ts[j].acts.drop_last()),
        !asked_path(h, ls[j].acts.drop_last()),
{
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    crate::gone_unasked::lemma_unfailed(h, cfg, run, units, ts, j, x);
    if asked_path(h, g) {
        lemma_asked_blind(h, g, a);
        crate::gone_unasked::lemma_unsent_unasked(h, a);
    }
}

/// The reason told of `ts[j]` is the whole life's too (the whole life is `ts[j]` with loss recovery's acts), so no unexcused one had it.
#[verifier::spinoff_prover]
proof fn lemma_dry_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        alike(ts[j], ls[j], ts[j].acts.drop_last(), ls[j].acts.drop_last()),
        gone_else_dry(h, cfg, ts[j], ts[j].acts.drop_last(), run[i].hist.len() as int),
        crate::gone_pn::else_dry_moved(h, cfg, ts[j], crate::woven::whole(run, units, ts)[j], ts[j].acts.drop_last(), run[i].hist.len() as int),
        !asked_path(h, ls[j].acts.drop_last()),
        !gone_else_unasked(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int),
    ensures
        false,
{
    let (l, m) = (ts[j], ls[j]);
    let (a, g) = (l.acts.drop_last(), m.acts.drop_last());
    let at = run[i].hist.len() as int;
    assert(crate::woven::whole(run, units, ts)[j] == m && g.is_prefix_of(m.acts) && l.acts.len() > 0) by {
        reveal(lift_from);
        reveal(same_life);
    }
    lemma_rest_dry(h, cfg, l, m, a, g, at);
}

/// Of the whole life of a connection to `x` that no other ground than its time ended: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
proof fn lemma_lift_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !gone_else_unasked(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (l, m) = (ts[j], ls[j]);
    let (i, c) = lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    reveal(lift_from);
    lemma_rest_last(l, m);
    let (a, g) = (l.acts.drop_last(), m.acts.drop_last());
    let at = run[i].hist.len() as int;
    lemma_unretired(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_gone_how_dry(h, cfg, run, units, ts, i, c);
    lemma_lift_quiet(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_lift_cases(h, cfg, run, units, ts, ls, j, x, i, c);
}

/// The first packet closed the connection: wherever the client sent from after it.
#[verifier::spinoff_prover]
proof fn lemma_born_timed(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        0 <= j < y.whole().len(),
        y.whole()[j].acts.len() > 0 && y.whole()[j].acts.last() is Gone,
        closed_at_birth(h, cfg, y.whole()[j], y.whole()[j].acts.drop_last(), y.whole()[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, y.whole()[j], y.whole()[j].acts.drop_last()),
{
    reveal(accounted_by);
    let (run, units, ts, ls) = (y.run, y.units, y.ls, y.whole());
    let m = ls[j];
    let n = units.len() as int;
    assert(run_ok(h, cfg, run, units)) by {
        crate::story::lemma_shape(h, cfg, run, units);
    }
    assert(run_told(h, cfg, run, units, ts)) by {
        reveal(run_told);
    }
    assert(led_of(run, units, n).0.ls == ts) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ls)) by {
        assert forall|v: int| 0 <= v < ts.len() implies (#[trigger] ts[v]).tp == ls[v].tp by {
            reveal(same_lives);
            reveal(same_life);
        }
    }
    assert(m.acts == whole_of(run, units, n)[j]);
    assert(same_life(ts[j], m) && life_timed(h, ts[j]) && life_timed(h, m) && ticks_ok(h, ts[j])) by {
        reveal(same_lives);
    }
    assert(clocked(h, m)) by {
        reveal(same_life);
        lemma_whole_clocked(h, ts[j], m);
    }
    crate::born_shut::lemma_gone_born(h, cfg, run, units, ts, ls, j);
}

/// Every life of an account is so.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_timed(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        0 <= j < y.whole().len(),
    ensures
        gone_timed(h, cfg, y.whole()[j]),
{
    // `spent` is only handed on: its body is nothing to any branch
    hide(spent);
    reveal(gone_timed);
    reveal(accounted_by);
    let (run, units, ts, ls) = (y.run, y.units, y.ls, y.whole());
    let m = ls[j];
    if m.acts.len() > 0 && m.acts.last() is Gone && spent(h, cfg, m, m.acts.drop_last()) {
        assert(gone_ok(h, cfg, m, m.acts.drop_last()));
        return;
    }
    if m.acts.len() > 0 && m.acts.last() is Gone && closed_at_birth(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
        lemma_born_timed(h, cfg, y, j);
        return;
    }
    if m.acts.len() > 0 && m.acts.last() is Gone && !gone_excused(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
        let x = choose|x: Addr| #[trigger] one_address(h, m, x);
        let n = units.len() as int;
        assert(run_ok(h, cfg, run, units)) by {
            crate::story::lemma_shape(h, cfg, run, units);
        }
        assert(run_told(h, cfg, run, units, ts)) by {
            reveal(run_told);
        }
        crate::home_end::lemma_stayed_end(h, cfg, run, units, ts, j, x);
        assert(led_of(run, units, n).0.ls == ts) by {
            reveal(lives_are);
        }
        assert(tps_as(led_of(run, units, n).0, ls)) by {
            assert forall|v: int| 0 <= v < ts.len() implies (#[trigger] ts[v]).tp == ls[v].tp by {
                reveal(same_lives);
                reveal(same_life);
            }
        }
        assert(m.acts == whole_of(run, units, n)[j]);
        assert(same_life(ts[j], m) && life_timed(h, ts[j]) && life_timed(h, m) && ticks_ok(h, ts[j])) by {
            reveal(same_lives);
        }
        assert(crate::gone_first::took_whole(h, cfg, m)) by {
            crate::gone_first::lemma_lift_took(h, cfg, run, units, ts, ls, j, x);
        }
        if closed_by_packet(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) || closed_by_server(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(gone_took(h, cfg, m) && gone_kept(h, cfg, m));
            if closed_by_packet(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
                crate::gone_closed::lemma_gone_packet(h, cfg, m, x);
            } else {
                crate::gone_closed::lemma_gone_ours(h, cfg, m, x);
            }
        } else if closed_by_stop(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_stop::lemma_gone_stop(h, cfg, run, units, ts, ls, j, x);
        } else if closed_by_tls(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_tls::lemma_gone_tls(h, cfg, run, units, ts, ls, j, x);
        } else if closed_tls_born(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_tls_born::lemma_gone_tls_born(h, cfg, run, units, ts, ls, j, x);
        } else if closed_fits(h, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_fits::lemma_gone_fits(h, cfg, run, units, ts, ls, j, x);
        } else if closed_held(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_held::lemma_gone_held(h, cfg, run, units, ts, ls, j, x);
        } else if closed_woken(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_woken::lemma_gone_woken(h, cfg, run, units, ts, ls, j, x);
        } else if closed_early(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_early::lemma_gone_early(h, cfg, run, units, ts, ls, j, x);
        } else if closed_past(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_past::lemma_gone_past(h, cfg, run, units, ts, ls, j, x);
        } else if closed_halted(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_halt::lemma_gone_halted(h, cfg, run, units, ts, ls, j, x);
        } else if closed_stopped(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_stopped::lemma_gone_stopped(h, cfg, run, units, ts, ls, j, x);
        } else if closed_probed(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            assert(ticks_ok(h, ts[j]));
            crate::gone_probed::lemma_gone_probed(h, cfg, run, units, ts, ls, j, x);
        } else if closed_brought(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_brought::lemma_gone_brought(h, cfg, m, x);
        } else if closed_after(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_still::lemma_gone_after(h, cfg, m, x);
        } else if closed_led(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_lead::lemma_gone_led(h, cfg, run, units, ts, ls, j, x);
        } else if closed_late(h, cfg, m, m.acts.drop_last()) {
            assert(clocked(h, m)) by {
                reveal(same_life);
                lemma_whole_clocked(h, ts[j], m);
            }
            crate::gone_latest::lemma_gone_late(h, cfg, run, units, ts, ls, j, x);
        } else if asked_ever(h, m.acts.drop_last()) {
            // a connection to one address never asks
            crate::gone_unasked::lemma_unfailed(h, cfg, run, units, ts, j, x);
            lemma_rest_last(ts[j], m);
            crate::blind::lemma_blind_out(h, m.acts.drop_last());
            crate::blind::lemma_blind_out(h, ts[j].acts.drop_last());
            assert(false);
        } else {
            lemma_lift_timed(h, cfg, run, units, ts, ls, j, x);
        }
    }
}

} // verus!
