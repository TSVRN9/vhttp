//! Whose memory the server holds (`master::held_for`): each connection whose bytes it counts is one of the lives that are not over, and no two are one.
//! docs/rca/2026-12-26-crowded-by-strangers.md, MM-166.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::begun::lemma_into;
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::master_proof::*;
use crate::outs::*;
use crate::story::*;
use crate::strip::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

/// Each slot leads a life of its own that is not over.
#[verifier::spinoff_prover]
proof fn lemma_slots_led(s: SpecServer, w: World)
    requires
        world_ok(s, w),
    ensures
        s.slots.dom().len() <= not_over(w.ls).len(),
{
    let f = |c: ConnId| w.who[c];
    assert forall|c: ConnId| #[trigger] s.slots.dom().contains(c) implies not_over(w.ls).contains(f(c)) && w.who.contains_key(c) by {
        assert(w.who.dom().contains(c));
    }
    lemma_into(s.slots.dom(), not_over(w.ls), f);
}

/// Lives that differ in loss recovery's acts alone are over together.
#[verifier::spinoff_prover]
proof fn lemma_over_same(ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]).acts.len() > 0,
    ensures
        not_over(ls) == not_over(ms),
{
    reveal(same_lives);
    reveal(same_life);
    assert forall|j: int| not_over(ls).contains(j) == not_over(ms).contains(j) by {
        if 0 <= j < ls.len() {
            assert(same_life(ls[j], ms[j]));
            lemma_strip_len(ls[j].acts);
            lemma_strip_len(ms[j].acts);
        }
    }
    assert(not_over(ls) =~= not_over(ms));
}

/// The world behind the lives the server keeps.
#[verifier::spinoff_prover]
proof fn lemma_led_world(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, r: Led)
    requires
        crate::compose::explained(v, run, units),
        led_ok(run, units, r),
    ensures
        world_ok(v, r.0),
{
    hide(server_ok_run);
    reveal(crate::compose::explained);
    reveal(led_ok);
    reveal(led_at);
    crate::story::lemma_shape(v.hist, v.cfg, run, units);
    lemma_lives_head(v, drawn_to(run, units, units.len() as int), r);
}

/// `held_for` of the server's own lives, and of the same with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_held_for(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, r: Led, res: Res)
    requires
        crate::compose::explained(v, run, units),
        led_ok(run, units, r),
        accounted_by(v.hist, v.cfg, Story { run, units, ls: r.0.ls }),
        res.conns == slot_bytes(v.slots),
        v.slots.dom().finite(),
    ensures
        held_for(r.0.ls, res),
        held_for((Story { run, units, ls: r.0.ls }).whole(), res),
{
    lemma_led_world(v, run, units, r);
    lemma_slots_led(v, r.0);
    lemma_slot_count(v.slots);
    let y = Story { run, units, ls: r.0.ls };
    assert(same_lives(y.ls, y.whole())) by {
        reveal(accounted_by);
    }
    assert forall|j: int| 0 <= j < y.ls.len() implies (#[trigger] y.ls[j]).acts.len() > 0 by {
        assert(ticks_ok(v.hist, r.0.ls[j]));
    }
    lemma_over_same(y.ls, y.whole());
}

} // verus!
