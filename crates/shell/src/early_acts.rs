//! For `early_period`: the acts around the unit that took the packet, or ended the connection. A module of their own, out of which the context
//! of the period's other lemmas stays.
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
use crate::woven::*;
use crate::wrote::*;
use crate::idled::lemma_idled;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The acts around the unit that took the packet: `e` are the whole acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_around(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(h, ts[j].acts.drop_last(), v),
        led_of(run, units, m).0.ls[j].acts.len() == v,
    ensures
        ({
            let (q, f, e) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], ls[j].acts.drop_last());
            &&& strip(q) == strip(led_of(run, units, m).0.ls[j].acts)
            &&& led_of(run, units, m).0.ls[j].acts == ts[j].acts.drop_last().take(v)
            &&& f.len() <= e.len() && e.take(f.len() as int) == f
        }),
{
    hide(server_ok_run);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    crate::gone_first::lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
    crate::gone_lift::lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, ls[j].acts);
    crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_life_upto(h, cfg, run, units, m, i, j);
}

/// The last word of a connection still open after unit `m` is so at view `p`, whose acts are between those and `b`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_word_on(h: Seq<Ev>, a0: Seq<Act>, a: Seq<Act>, b: Seq<Act>, v: int)
    requires
        a0.len() <= a.len() <= b.len(),
        a.take(a0.len() as int) == a0,
        b.take(a.len() as int) == a,
        0 <= v < a0.len(),
        took_far(h, b, v),
    ensures
        last_word(a, v, a0.len()),
{
    assert(a[v] == b[v]);
    assert(live_act(b[v]));
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        assert(a[t] == b[t]);
        assert(!heard_act(b[t]));
        if live_act(b[t]) {
            assert(works_on(b, v + 1));
        }
    }
}

/// What a connection still open after unit `m`, ended by a later one, was kept for.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_kept_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, m: int, v: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, p, c),
        ends_unit(run, m, i, c),
        m < p <= i,
        stays(run, c, p, i),
        run[m].slots.contains_key(c),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        took_far(h, ts[j].acts.drop_last(), v),
        v < led_of(run, units, m).0.ls[j].acts.len(),
    ensures
        ({
            let a = led_of(run, units, p).0.ls[j].acts;
            &&& last_word(a, v, led_of(run, units, m).0.ls[j].acts.len())
            &&& {
                ||| end_of(run, m, c) <= run[p].last_now
                ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
                ||| asked_ever(h, a)
                ||| exists|k: int| #[trigger] timed_slot(run, units, k, p, c)
            }
        }),
{
    hide(server_ok_run);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    let (b, a) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, p).0.ls[j].acts);
    let a0 = led_of(run, units, m).0.ls[j].acts;
    crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_in_world(h, cfg, run, units, m, c);
    lemma_life_upto(h, cfg, run, units, m, p, j);
    lemma_life_upto(h, cfg, run, units, p, i, j);
    lemma_word_on(h, a0, a, b, v);
    crate::gone_lift::lemma_kept_why(h, cfg, run, units, ts, m, p, c, v, a);
}

} // verus!
