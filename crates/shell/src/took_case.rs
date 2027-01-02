//! For `uses_took`: a close wanted of a connection that a packet ended is wanted too late.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
use crate::uses_silent::lemma_earlier_over;
use crate::took_over::lemma_packet_over;
use crate::took_run::lemma_told;
use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::{lemma_end_first, lemma_same_kept, lemma_upto_low};
use crate::gone_first::{ended_first, first_ended, lemma_first_before, lemma_first_place, lemma_not_born, lemma_run_first, lemma_took_blind, took_far};
use crate::gone_kept::*;
use crate::gone_lift::{lemma_dry_why, lemma_kept_why, lemma_why_state, lemma_why_told};
use crate::gone_told::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::{lemma_cut_home, lemma_run_len};
use crate::shut_silent::lemma_acts_in;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::leads;
use crate::uses_ended::*;
use crate::wake::timer_of;
use crate::woven::*;
use crate::still::all_within;
use crate::ended_arms::unended_left;
use crate::ended_took::lemma_took_unended;
use crate::wrote::lemma_led_heard;
use crate::uses_took::{ended_first_at, reads_on};
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// A close wanted at view `i`, of a connection that a packet ended, is one that the acts make too late.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_case(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    s: int, e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& reads_on(a, s, e) && took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && ended_first_at(g, cfg, ms[j], a, s, e) && ending(g, cfg, ms[j], a.take(e + 1))
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            end_at(g, cfg, ms[j], a, false) matches Some(t) && t <= time_of(g, a)
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    lemma_told(h, cfg, run, units, ls);
    crate::gone_first::lemma_told_run(h, cfg, run, units, ls);
    lemma_run_len(h, cfg, run, units);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let v = lemma_took_blind(b, a, s);
    assert(b[0] is Opened || b[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    lemma_was_there(h, cfg, run, units, i, m, c, v, j);
    assert(0 < s < a.len()) by {
        assert(took_far(a, s));
    }
    assert(closed_by_us(g, a.take(s)) is None) by {
        if closed_by_us(g, a.take(s)) is Some {
            crate::gone_wake::lemma_closed_stays(g, a, s, a.len() as int);
            assert(a.take(a.len() as int) =~= a);
        }
    }
    lemma_took_unended(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    assert(unended_upto(g, cfg, z, a, e)) by {
        lemma_both(g, cfg, z, a, s, e);
    }
    let n0 = led_of(run, units, m).0.ls[j].acts.len();
    if v < n0 {
        assert(last_word(b, v, n0)) by {
            assert(took_far(b, v));
            assert(live_act(b[v]));
        }
        assert(quiet_after(a, s));
        assert(unended_upto(g, cfg, z, a, s));
        lemma_earlier_over(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    } else {
        assert(a[0] is Opened || a[0] is Refused) by {
            let n = crate::strip::lemma_place(a, b, 0);
            crate::strip::lemma_strip_len(a.take(n));
            assert(b.take(0) =~= Seq::<Act>::empty());
            assert(n == 0 ==> true);
            if n > 0 {
                assert(a.take(n)[0] == a[0]);
            }
        }
        crate::took_read::lemma_read_far(h, z, a, g, s, e, x);
        crate::took_read::lemma_ends_at(g, cfg, z, a, e);
        lemma_packet_over(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s, e);
    }
}

/// Nothing ended the connection by `s`, nor from there until `e`.
proof fn lemma_both(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, e: int)
    requires
        unended_upto(g, cfg, z, a, s),
        ended_first_at(g, cfg, z, a, s, e),
    ensures
        unended_upto(g, cfg, z, a, e),
{
}

/// The slot held the connection before the unit that ended it: the packet `v` is its datagram's first, so it was not born of that one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_was_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int, c: ConnId, v: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        ({
            let b = led_of(run, units, i).0.ls[j].acts;
            b[0] is Opened || b[0] is Refused
        }),
    ensures
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j && 0 <= j < led_of(run, units, m).0.ls.len(),
{
    hide(server_ok_run);
    if !run[m].slots.contains_key(c) {
        lemma_not_born(h, cfg, run, units, m, i, c, v);
    }
    crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
}

} // verus!
