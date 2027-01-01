//! For `uses_ended` and `uses_took`: the unit that ended the connection heard nothing, so the last thing an open connection did was done
//! before it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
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
use crate::wrote::lemma_led_heard;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The packet was taken before the unit that ended the connection, which heard nothing: as `uses_ended::lemma_ended_case`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_earlier_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int)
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
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& quiet_after(a, s) && unended_upto(g, cfg, ms[j], a, s)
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
    lemma_kept_why(h, cfg, run, units, ls, m, i, c, v, b);
    lemma_never_asked(h, cfg, run, units, i, c, j, x);
    lemma_not_these(h, cfg, ls[j], z, g, b, a);
    if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        assert(ls[j].out == z.out && ls[j].tp == z.tp && ls[j].odcid == z.odcid) by {
            reveal(same_life);
        }
        lemma_timed_none(h, cfg, run, units, ls, k, i, c, j, z, a);
    } else {
        assert(end_of(run, m, c) <= run[i].last_now);
        lemma_period_over(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    }
}

} // verus!
