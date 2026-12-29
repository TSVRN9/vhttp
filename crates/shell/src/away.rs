//! What a GOAWAY that a connection wrote says of its life (`master::turns_away`, RFC 9114 §5.2): the life read the clock after the operator
//! asked for the stop, and its control stream keeps the GOAWAY as long as the life goes on.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::*;
use crate::exact::*;
use crate::goaway::lemma_unit_quiet;
use crate::h3_run::*;
use crate::heard::*;
use crate::heard_step::heard_ok;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::parted::*;
use crate::theorem::*;
use crate::wrote::*;
use h3::api::h3_ctrl_ok;
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Connection `q` wrote a GOAWAY that excludes request `id`.
pub open spec fn excludes(q: SpecQuicServer, id: u64) -> bool {
    let gs = q.h3s.h3.v_goaways();
    gs.len() > 0 && id >= gs.last()
}

/// What `q` wrote on its control stream is its GOAWAYs behind the SETTINGS, and its life has it.
proof fn lemma_ctrl_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
    ensures
        varints(q.h3s.h3.v_goaways()),
        q.h3s.h3.v_goaways().len() > 0 ==> l.out.contains_key(3),
        l.out.contains_key(3) ==> l.out[3] == (q.h3s.emitted)(3) && l.out[3] == ctrl_preamble() + goaway_frames(q.h3s.h3.v_goaways()),
{
    reveal(known);
    reveal(held);
    reveal(conn_replied);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    reveal(h3_ctrl_ok);
    lemma_out_of(q);
    lemma_ctrl_varints(q.h3s.h3);
}

/// So the GOAWAY is one that `kept_out_by` reads.
#[verifier::spinoff_prover]
pub proof fn lemma_excludes(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        excludes(q, id),
    ensures
        kept_out_by(l, id),
{
    lemma_ctrl_out(h, cfg, l, q);
    let gs = q.h3s.h3.v_goaways();
    assert(gs[gs.len() - 1] <= id);
}

// =====================================================================================================================
// The stop
// =====================================================================================================================

/// The first GOAWAY is written in a unit of a server that stops.
#[verifier::spinoff_prover]
proof fn lemma_first_in_part(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c),
        old.slots.contains_key(c) ==> old.slots[c].q.h3s.h3.v_goaways().len() == 0,
        new.slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        old.slots.contains_key(c),
        stop_read(old.hist),
{
    if !old.slots.contains_key(c) {
        let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        quictls::talked::lemma_goaways_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    } else if !(u is Part) {
        lemma_unit_quiet(old, u, new, c);
    }
}

/// One unit of `lemma_away_ticked`.
#[verifier::spinoff_prover]
proof fn lemma_ticked_on(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        world_ok(new, g),
        heard_ok(old, w),
        w.who.contains_key(c) ==> g.who[c] == w.who[c],
        grows(w.ls, g.ls),
        new.slots.contains_key(c),
        new.slots[c].q.h3s.h3.v_goaways().len() > 0,
        old.slots.contains_key(c) && old.slots[c].q.h3s.h3.v_goaways().len() > 0 ==> stop_ticked(old.hist, w.ls[w.who[c]].acts),
    ensures
        stop_ticked(new.hist, g.ls[g.who[c]].acts),
{
    lemma_who_in(old, w, c);
    lemma_who_in(new, g, c);
    if !old.slots.contains_key(c) || old.slots[c].q.h3s.h3.v_goaways().len() == 0 {
        lemma_first_in_part(old, u, new, c);
        lemma_part_ticked(old, w, w.who[c]);
    }
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, g.ls[j].acts);
    assert(life_grows(w.ls[j], g.ls[j]));
    assert forall|i: int| 0 <= i < a.len() && #[trigger] a[i] is Tick implies i < b.len() && b[i] == a[i] by {
        assert(b.take(a.len() as int)[i] == b[i]);
    }
    lemma_stop_kept(old.hist, new.hist, a, b);
}

/// The life of a connection that wrote a GOAWAY read the clock after the stop.
#[verifier::spinoff_prover]
pub proof fn lemma_away_ticked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        ({
            let w = led_of(run, units, k).0;
            stop_ticked(run[k].hist, w.ls[w.who[c]].acts)
        }),
    decreases k,
{
    if k == 0 {
        assert(first_view(run[0])) by { reveal(server_ok_run) }
        assert(false);
    } else {
        let i = k - 1;
        if run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.h3.v_goaways().len() > 0 {
            lemma_away_ticked(h, cfg, run, units, i, c);
        }
        lemma_ticked_step(h, cfg, run, units, i, c);
    }
}

/// A slot that stays leads the same life.
#[verifier::spinoff_prover]
proof fn lemma_same_life(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId)
    requires
        step_known(old, u, new, w, g),
        new.slots.contains_key(c),
    ensures
        w.who.contains_key(c) ==> g.who[c] == w.who[c],
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    lemma_who_in(new, w2, c);
    lemma_who_on(w, w2, c);
    reveal(filled_from);
}

#[verifier::spinoff_prover]
proof fn lemma_ticked_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i + 1].slots.contains_key(c),
        run[i + 1].slots[c].q.h3s.h3.v_goaways().len() > 0,
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.h3.v_goaways().len() > 0 ==> ({
            let w = led_of(run, units, i).0;
            stop_ticked(run[i].hist, w.ls[w.who[c]].acts)
        }),
    ensures
        ({
            let w = led_of(run, units, i + 1).0;
            stop_ticked(run[i + 1].hist, w.ls[w.who[c]].acts)
        }),
{
    hide(server_ok_run);
    let (w, g) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_in(h, cfg, run, units, i);
    lemma_step_known(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_same_life(run[i], units[i], run[i + 1], w, g, c);
    lemma_ticked_on(run[i], units[i], run[i + 1], w, g, c);
}

pub(crate) proof fn lemma_unit_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        unit_turn(run[i], units[i]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
{
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
}

// =====================================================================================================================
// The GOAWAY stays
// =====================================================================================================================

/// A GOAWAY on a life's control stream stays there as the life goes on.
#[verifier::spinoff_prover]
pub proof fn lemma_away_stays(h: Seq<Ev>, l: Life, m: Life, id: u64)
    requires
        life_grows(l, m),
        parted(h, m),
        kept_out_by(l, id),
    ensures
        kept_out_by(m, id),
{
    let c = ctrl_preamble();
    let (gs, i) = choose|gs: Seq<u64>, i: int| #![trigger goaway_frames(gs), gs[i]] l.out[3] == c + goaway_frames(gs) && varints(gs)
        && 0 <= i < gs.len() && gs[i] <= id;
    assert(m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]));
    reveal(parted);
    let g2 = choose|g2: Seq<u64>| #[trigger] past_these(h, m, g2);
    let (a, b) = (goaway_frames(gs), goaway_frames(g2));
    assert(a.is_prefix_of(b)) by {
        assert forall|x: int| 0 <= x < a.len() implies a[x] == b[x] by {
            assert(l.out[3][c.len() + x] == m.out[3].take(l.out[3].len() as int)[c.len() + x]);
        }
        assert(a =~= b.take(a.len() as int));
    }
    lemma_first_goaways(gs, g2);
    assert(gs[i] == g2.take(gs.len() as int)[i]);
    assert(g2[i] <= id);
}

} // verus!
