//! `Duty::Close` of a Closed connection that a packet ended, with no CONNECTION_CLOSE sent (the amplification limit held it back): the
//! packet was the last thing heard, its datagram's first, and must end the connection by itself. The unit that took it left a period of
//! three PTOs of what some of its frames gave (`gone_first::first_ended`), and it has passed, so `master::close_wanted` asks nothing
//! (RFC 9000 §10.2). Part of what `uses_rest::lives_asleep_rest` asked (rows owes-lift, moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::{cut, lemma_cut_lives};
use crate::took_case::lemma_took_case;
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
use crate::wrote::lemma_led_heard;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// By the acts until the clock read `h[n]` the client stayed at one address, we sent no CONNECTION_CLOSE, and the last thing heard was
/// a packet, its datagram's first, that must end the connection by itself or with a stream read after it, which nothing had before.
pub open spec fn took_and_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && closed_by_us(h.take(n), a) is None && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
        && exists|s: int, t: int| #[trigger] reads_on(a, s, t) && took_far(a, s) && unended_left(h.take(n), cfg, l, a, s) && ended_first_at(h.take(n), cfg, l, a, s, t) && ending(h.take(n), cfg, l, a.take(t + 1))
}

/// Nothing ended the connection after the acts until `s`, before those until `t`.
pub open spec fn ended_first_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, t: int) -> bool {
    forall|i: int| s < i <= t ==> !ending(h, cfg, l, #[trigger] a.take(i))
}

/// Act `t` of `a` is the packet `s` itself, or a `Read` after it with no clock read between: one that its unit's HTTP/3 made.
pub open spec fn reads_on(a: Seq<Act>, s: int, t: int) -> bool {
    &&& 0 <= s <= t < a.len() && (t == s || a[t] is Read)
    &&& forall|k: int| s < k <= t ==> !((#[trigger] a[k]) is Tick)
}

/// **A Closed connection that a packet ended owes no close.**
#[verifier::spinoff_prover]
pub proof fn lemma_took_close(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        took_and_ended(h, cfg, ms[j], pos(t.r, k)),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let z = ms[j];
    let g = h.take(n);
    let a = until_tick(z, n)->0;
    lemma_ended_facts(t, h, cfg, ls, ms, j, c, k);
    let x = choose|x: Addr| #[trigger] stayed_till(h, z, a, n, x);
    let (s, e) = choose|s: int, e: int| #[trigger] reads_on(a, s, e) && took_far(a, s) && unended_left(g, cfg, z, a, s) && ended_first_at(g, cfg, z, a, s, e) && ending(g, cfg, z, a.take(e + 1));
    if close_wanted(g, cfg, z, a, pk) {
        lemma_lives(t, h, cfg, ls, ms, j);
        lemma_took_case(h, cfg, run, units, ls, ms, i, c, j, x, s, e);
        lemma_over_unwanted(g, cfg, z, a, pk);
    }
    lemma_unwanted_unowed(h, cfg, z, n, timer_of(t.r.views[k], c), pk);
}

/// An end that is over asks no close.
proof fn lemma_over_unwanted(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, pk: PacketKind)
    requires
        end_at(g, cfg, z, a, false) matches Some(t) && t <= time_of(g, a),
    ensures
        !close_wanted(g, cfg, z, a, pk),
{
}

proof fn lemma_unwanted_unowed(h: Seq<Ev>, cfg: SpecConfig, z: Life, n: int, until: Option<u64>, pk: PacketKind)
    requires
        !close_wanted(h.take(n), cfg, z, until_tick(z, n)->0, pk),
    ensures
        !owing(h, cfg, z, n, until, Duty::Close(pk)),
{
    reveal(owing);
}

/// HTTP/3 of the whole life read what the server was given.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lives(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        0 <= j < ms.len(),
    ensures
        reads_heard(h, ms[j]),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, t.run, t.units) && lives_are(t.run, t.units, ls) && same_lives(ls, ms)) by {
        reveal(told_ok);
    }
    assert(j < ls.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    crate::uses_close::lemma_ok_run(h, cfg, t.run, t.units);
    crate::lifted::lemma_lift_each(h, cfg, t.run, t.units, ls, j);
    crate::blind::lemma_blind_heard(h, cfg, ls[j], ms[j]);
}

} // verus!
