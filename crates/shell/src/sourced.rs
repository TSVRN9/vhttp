//! C4 of the server's own lives (`master::params_told`): the transport parameters a life sent name as its source ID the one that every
//! long header it sent carries. `tp_ids.rs` has the rest of `tp_ok`, from the datagram that began the life. A connection's parameters
//! name the first ID it drew (`quictls::qs_tp`), and its long headers carry that one (`quic::conn::packet_drawn`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::draws::*;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::drawn::lemma_sent_drawn;
use crate::h3_run::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::theorem::*;
use crate::tp_ids::*;
#[cfg(verus_keep_ghost)]
use crate::h3_run::acts_before;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::conn::packet_drawn;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tp::{lemma_tp_names, tp_source};
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Every long header life `l` sent carries the source ID its parameters name.
#[verifier::opaque]
pub open spec fn from_source(l: Life) -> bool {
    forall|i: int, k: int| #![trigger l.acts[i]->Sent_ps[k]]
        0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= k < l.acts[i]->Sent_ps.len() ==> l.acts[i]->Sent_ps[k].kind is OneRtt
            || tp_source(l.tp, l.acts[i]->Sent_ps[k].scid)
}

/// The parameters of connection `q` name the first ID it drew.
pub open spec fn conn_sourced(q: SpecQuicServer) -> bool {
    draws_of(q).len() > 0 && tp_source(q.tls.tp, draws_of(q)[0])
}

#[verifier::opaque]
pub open spec fn sourced(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> conn_sourced(s.slots[c].q)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> from_source(#[trigger] w.ls[j])
}

/// A connection after a unit.
#[verifier::spinoff_prover]
proof fn lemma_slot_sourced(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, at: (int, int), c: ConnId)
    requires
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.len() > 0 && old.hist[0] is Start,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        sourced(old, w),
        new.slots.contains_key(c),
    ensures
        conn_sourced(new.slots[c].q),
{
    if old.slots.contains_key(c) {
        let (e, off) = lemma_unit_issued(old, u, new, at);
        reveal(issued_more);
        reveal(sourced);
        lemma_same_tp(old, u, new, w, g, c);
        assert(conn_sourced(old.slots[c].q));
        assert(draws_of(new.slots[c].q)[0] == draws_of(old.slots[c].q)[0]);
    } else {
        let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        lemma_tp_names(d, 0, now, rnd, tp, new.slots[c].q, ev);
    }
}

/// A connection keeps its parameters: they are its life's.
#[verifier::spinoff_prover]
proof fn lemma_same_tp(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId)
    requires
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].q.tls.tp == old.slots[c].q.tls.tp,
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    reveal(filled_from);
    lemma_known_at(old, w, c);
    lemma_known_at(new, g, c);
    lemma_who_on(w, w2, c);
    reveal(known);
    assert(life_grows(w.ls[w.who[c]], g.ls[w.who[c]]));
}

/// The datagrams a unit added to a life.
#[verifier::spinoff_prover]
proof fn lemma_sent_sourced(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int, k: int)
    requires
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        sourced(old, w),
        crate::drawn::slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Sent,
        0 <= k < g.ls[j].acts[n]->Sent_ps.len(),
    ensures
        g.ls[j].acts[n]->Sent_ps[k].kind is OneRtt || tp_source(g.ls[j].tp, g.ls[j].acts[n]->Sent_ps[k].scid),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    let (c, x) = lemma_sent_by(old, u, new, w, g, j, n);
    lemma_world_facts(old, u, new, w, w2);
    reveal(filled_from);
    lemma_known_at(old, w, c);
    lemma_who_on(w, w2, c);
    lemma_sent_drawn(old, c, u->Transmit_now, new);
    let q = old.slots[c].q;
    assert(packet_drawn(draws_of(q), sent_log(new.slots[c].q)[x][k]));
    assert(conn_sourced(q)) by { reveal(sourced) }
    reveal(known);
    assert(life_grows(w.ls[j], g.ls[j]));
}

#[verifier::spinoff_prover]
proof fn lemma_life_sourced(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int)
    requires
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        sourced(old, w),
        crate::drawn::slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
        0 <= j < g.ls.len(),
    ensures
        from_source(g.ls[j]),
{
    let m = g.ls[j];
    assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
        0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies m.acts[i]->Sent_ps[k].kind is OneRtt
            || tp_source(m.tp, m.acts[i]->Sent_ps[k].scid) by {
        if i < acts_before(w, j).len() {
            let l = w.ls[j];
            assert(life_grows(l, m));
            assert(from_source(l)) by { reveal(sourced) }
            reveal(from_source);
            assert(m.acts.take(l.acts.len() as int)[i] == m.acts[i]);
            let _ = l.acts[i]->Sent_ps[k];
        } else {
            lemma_sent_sourced(old, u, new, w, g, j, i, k);
        }
    }
    reveal(from_source);
}

/// One step of a run.
#[verifier::spinoff_prover]
proof fn lemma_step_sourced(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, at: (int, int))
    requires
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.len() > 0 && old.hist[0] is Start,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        sourced(old, w),
        crate::drawn::slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
    ensures
        sourced(new, g),
{
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies conn_sourced(new.slots[c].q) by {
        lemma_slot_sourced(old, u, new, w, g, at, c);
    }
    assert forall|j: int| 0 <= j < g.ls.len() implies from_source(#[trigger] g.ls[j]) by {
        lemma_life_sourced(old, u, new, w, g, j);
    }
    reveal(sourced);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_sourced_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        sourced(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(sourced);
    } else {
        let i = k - 1;
        lemma_sourced_upto(h, cfg, run, units, i);
        lemma_unit_sourced(h, cfg, run, units, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_sourced(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        sourced(run[i], led_of(run, units, i).0),
    ensures
        sourced(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    lemma_step_known(h, cfg, run, units, i);
    lemma_step_sourced(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, place_of(run, units, i));
}

/// C4 of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_params(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        params_plain(cfg),
        0 <= j < ls.len(),
    ensures
        params_told(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    lemma_sourced_upto(h, cfg, run, units, units.len() as int);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by { reveal(lives_are) }
    assert(from_source(l)) by { reveal(sourced) }
    assert(ids_told(h, cfg, l.tp, l.odcid, born(l))) by {
        lemma_came_of(h, cfg, ls, j);
        reveal(all_came);
        assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
    reveal(ids_told);
    reveal(from_source);
}

proof fn lemma_came_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        all_came(h, cfg, ls[j]),
{
}

} // verus!
