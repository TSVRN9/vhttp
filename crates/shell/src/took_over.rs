//! For `uses_took`: the unit that ended the connection took the packet, and its period is over, so is the end the acts count from it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
use crate::took_run::{lemma_cut_at, lemma_packet_first, lemma_packet_waited, lemma_told, lemma_took_in, took_in};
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
use crate::wrote::lemma_led_heard;
use crate::took_read::{ends_at, lemma_packet_end, read_far};
use crate::took_run::app_kept;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The unit that ended the connection by the packet `a[s]` it took: its period has passed at view `i`, so what must end it has had it out.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int, e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
            &&& read_far(g, a, s, e, x) && ends_at(g, cfg, ms[j], a, e)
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
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let z = ms[j];
    lemma_cut_at(h, cfg, run, units, ms, i, m, c, j, x);
    let (r2, u2) = cut(run, units, i);
    lemma_run_len(h, cfg, run, units);
    lemma_packet_first(g, cfg, run, units, r2, u2, ms, i, m, c, v, j, x);
    lemma_took_in(g, cfg, run, units, r2, u2, ms, i, m, c, j, x, b[v]);
    let q = whole_of(run, units, m)[j];
    let y = moved(q, b[v]);
    let f = whole_of(run, units, m + 1)[j];
    let p = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
    lemma_packet_waited(h, cfg, run, units, ls, ms, i, m, c, j, x, b[v]);
    reveal(took_in);
    lemma_view_time(h, cfg, run, units, i, c, j, x);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    let a0 = led_of(run, units, m).0.ls[j].acts;
    assert(a0 =~= b.take(v)) by {
        assert(led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b));
        assert(a0.is_prefix_of(b));
    }
    lemma_first_place(q, b[v], f, a, a0, s);
    reveal(after_first);
    assert(a.take(s + 1) =~= f.take(s + 1));
    assert(a.take(s + 1) == q.push(y));
    assert(q.push(y).drop_last() =~= q);
    assert(time_of(g, a.take(s + 1)) == time_of(g, q));
    assert(3 * p >= ended_for(g, cfg, z, q.push(y), false));
    assert(0 <= s <= e < a.len()) by {
        reveal(crate::took_read::read_far);
    }
    crate::took_read::lemma_life_there(h, cfg, run, units, m, i, c, j);
    lemma_packet_end(h, cfg, run, units, ms[j], i, m, c, v, j, x, s, e, p, q.push(y));
}

} // verus!
