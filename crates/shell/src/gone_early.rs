//! `master::gone_ok` of a connection whose close was held back (`gone_held`), where the client sent more after the packet and the server did
//! not wait after it (`gone_woken`): the clock was read after the client's last datagram, and the read before that one was not yet past the
//! period from the packet. A Closed connection may still have its slot at a read that did not end a wait, but it was not Closed before that
//! period was over (`early_period`), so at this one it was held back, or had an end that the acts would show.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::lemma_blind_closed;
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{ended_first, first_ended, took_far};
use crate::gone_held::*;
use crate::gone_kept::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::slept::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::early_facts::*;
use crate::early_period::*;
use crate::early_view::*;
use crate::woven::*;
use crate::wrote::*;
use crate::idled::lemma_idled;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The clock read `a[v]` came after the last datagram that the client sent from `x`, as of the last clock read, and the read before it was
/// not yet past the period that the packet of act `s` began.
pub open spec fn timely_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, v: int, x: Addr) -> bool {
    &&& 0 <= v < a.len()
    &&& a[v] matches Act::Tick { at: k } && (last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= bytes_from(h, cfg, l, k as nat, x)
        && bytes_from(h, cfg, l, k as nat, x) <= u64::MAX / 4)
    &&& time_of(h, a.take(v)) < time_of(h, a.take(s + 1)) + kept_for(h, cfg, l, a.take(s + 1), false)
}

/// A close of ours that the limit of §8.1 held back from a client of unvalidated address, which sent nothing more once that period was over.
pub open spec fn early_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& unsent_at(h, cfg, l, a, at, s)
    &&& forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x) && exists|v: int| #[trigger] timely_since(h, cfg, l, a, s, v, x)
}

pub open spec fn closed_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] early_close_at(h, cfg, l, a, at, s)
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of the whole life of a connection to `x` whose close was held back, the client having sent nothing once the period from the packet was
/// over: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_early(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    lemma_served(h, cfg, run, units, ts);
    lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] early_close_at(h, cfg, l, a, at, s);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    assert(took_far(h, a, s) && !end_told_late(h, a, at) && !asked_ever(h, a) && time_of(h, a) < u64::MAX);
    assert(!validated(h, a, x));
    let v = choose|v: int| #[trigger] timely_since(h, cfg, l, a, s, v, x);
    lemma_in_world(h, cfg, run, units, i, c);
    lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
    if exists|m: int| #[trigger] timed_slot(run, units, m, i, c) {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    } else {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        lemma_early_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, s, v);
        crate::gone_closed::lemma_before(h, l, x);
        assert(current_path(h, cfg, l, a) == x) by {
            crate::home::lemma_home_path(h, cfg, l, a, x);
        }
        crate::gone_closed::lemma_home_stays(h, cfg, l, a, s + 1, x);
        lemma_held_ok(h, cfg, l, s);
    }
}

} // verus!
