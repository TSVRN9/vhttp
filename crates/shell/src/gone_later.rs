//! A connection to one address whose last packet was taken before the unit that ended it (a close of a later call, a timer's or
//! the backlog's) was waited for (`master::waited_at`) or kept (`master::lasted_at`) in full, so the arm of `gone_still::closed_after`
//! that names the period from the packet (`whole_period`) is not needed of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_first::took_far;
use crate::gone_kept::{ends_unit, last_word};
use crate::gone_lift::{kept_or_why, lemma_kept_else, lift_from};
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

/// `ts` are the lives, `ls` the same whole, and unit `m` ended the connection of life `j`; its act `s`, a packet it took after which it did
/// nothing an open one does, was there before that unit.
pub proof fn lemma_later_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int, s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(h, ts[j].acts.drop_last(), s),
        s < led_of(run, units, m).0.ls[j].acts.len(),
        !spent(h, cfg, ls[j], ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
    ensures
        (exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n))
            || exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
{
    let a = ts[j].acts.drop_last();
    assert(last_word(a, s, led_of(run, units, m).0.ls[j].acts.len()));
    lemma_kept_else(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
}

} // verus!
