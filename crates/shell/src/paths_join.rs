//! The join of loss recovery's paths (row mm-rec-paths): what the lemmas over a run give of every life of an account, however many
//! addresses its client has used, but for the two cases that `paths_held` names. `act_ok::acts_left` asks less of those lives for it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::act_ok::{act_fine, act_left};
use crate::exact::*;
use crate::home_ack::apart_all;
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::paths_all::*;
use crate::paths_fits_run::data_fits;
use crate::paths_met_run::{grow_ok, uncut};
use crate::road_joined::road_left;
use crate::road_upto::{road_step, road_upto};
use crate::rtts_step::dg_left;
use crate::story::{accounted_by, Story};
use crate::strip::same_lives;
use crate::theorem::*;
use crate::woven::{whole, whole_of};

verus! {

/// What the lemmas over the run still take of it: the road at a view after a timer that moved the server's path, or a datagram of a
/// path the acts hold failed (`road_joined::road_left`). What is named of a delivered datagram follows of it (`settled_joined`).
pub open spec fn paths_held(h: Seq<Ev>, cfg: SpecConfig, y: Story) -> bool {
    road_left(h, cfg, y.whole(), y.run, y.units)
}

/// What is named of the delivered datagrams follows of the road's premise (`settled_joined`).
#[verifier::spinoff_prover]
proof fn lemma_join_left(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ms),
        road_left(h, cfg, ms, run, units),
    ensures
        dg_left(h, cfg, ms, run, units),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::settled_joined::lemma_joined_run(h, cfg, ms, run, units);
}

/// The delivered datagrams and the other units of a run whose paths are held keep the views: the two premises of `paths_run`.
#[verifier::spinoff_prover]
proof fn lemma_join_views(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ms),
        road_left(h, cfg, ms, run, units),
    ensures
        open_carried(h, cfg, ms, run, units),
        dg_held(h, cfg, ms, run, units),
{
    hide(server_ok_run);
    let n = units.len() as int;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::road_joined::lemma_road_step(h, cfg, ms, run, units);
    crate::paths_cases::lemma_open_carried(h, cfg, ms, run, units);
    assert(open_carried_upto(h, cfg, ms, run, units, n)) by {
        reveal(open_carried);
        reveal(open_carried_upto);
    }
    lemma_join_left(h, cfg, ms, run, units);
    lemma_join_dg(h, cfg, ms, run, units);
}

/// ... the delivered datagrams', by the road and round-trip steps.
#[verifier::spinoff_prover]
proof fn lemma_join_dg(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ms),
        road_step(h, cfg, ms, run, units),
        road_upto(h, cfg, ms, run, units, 0),
        open_carried_upto(h, cfg, ms, run, units, units.len() as int),
        dg_left(h, cfg, ms, run, units),
    ensures
        dg_held(h, cfg, ms, run, units),
{
    hide(server_ok_run);
    let n = units.len() as int;
    crate::rtts_step::lemma_rtts_step(h, cfg, ms, run, units);
    crate::road_upto::lemma_road_rtts(h, cfg, ms, run, units, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] crate::rtts_step::dg_left_at(h, cfg, ms, run, units, i) by {
        reveal(crate::rtts_step::dg_left);
    }
    crate::rtts_step::lemma_dg_road(h, cfg, ms, run, units, n);
    assert(dg_held(h, cfg, ms, run, units)) by {
        reveal(dg_held);
        reveal(dg_held_upto);
    }
}

/// A window of life `j` grew only where it was used.
#[verifier::spinoff_prover]
proof fn lemma_join_grows(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        tps_as(led_of(run, units, units.len() as int).0, ms),
        led_of(run, units, units.len() as int).0.ls.len() == ms.len(),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).acts == whole_of(run, units, units.len() as int)[i],
        accounts_woven(h, cfg, ms),
        open_carried(h, cfg, ms, run, units),
        dg_held(h, cfg, ms, run, units),
        0 <= j < ms.len(),
        uncut(run, units, j),
    ensures
        grows_met(h, cfg, ms[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    crate::paths_run::lemma_views_told(h, cfg, ms, run, units);
    assert forall|i: int| 0 <= i < ms.len() implies apart_all(pkts(h, #[trigger] whole_of(run, units, n)[i])) by {
        assert(ms[i].acts == whole_of(run, units, n)[i]);
        assert(numbers_rise(h, ms[i])) by {
            reveal(accounts_woven);
        }
        crate::home_full::lemma_rise_apart(h, ms[i]);
    }
    assert(grow_ok(h, cfg, ms, run, units));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    crate::paths_met_run::lemma_paths_grows_met(h, cfg, ms, run, units, j);
}

/// Of every life of the account: what was sent fits its path's window (RFC 9002 §7), and, unless a datagram cut it, a window grew only
/// where it was used (§7.8).
#[verifier::spinoff_prover]
pub proof fn lemma_paths_join(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        paths_held(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        data_fits(h, cfg, y.whole()[j]),
        uncut(y.run, y.units, j) ==> grows_met(h, cfg, y.whole()[j]),
{
    hide(server_ok_run);
    let (run, units, ls) = (y.run, y.units, y.ls);
    let (ms, n) = (y.whole(), units.len() as int);
    assert(server_ok_run(h, cfg, run, units) && crate::flushed::polls_end(run, units, 0, n) && lives_are(run, units, ls) && lives_told(h, cfg, ls)
        && same_lives(ls, ms) && accounts_woven(h, cfg, ls) && accounts_woven(h, cfg, ms)) by {
        reveal(accounted_by);
    }
    assert(ms == whole(run, units, ls));
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    lemma_join_views(h, cfg, ms, run, units);
    crate::paths_fits_run::lemma_data_fits_end(h, cfg, run, units, ls, j);
    if uncut(run, units, j) {
        lemma_join_grows(h, cfg, ms, run, units, j);
    }
}

} // verus!
