//! RFC 9114 §5.2: a GOAWAY of ours, whenever it was written, names a request stream past every one HTTP/3 had accepted. So a request
//! read and not reset at a wait is excluded by none that the life wrote by its end (`master::kept_out_by`), and
//! `master::turns_away` asks no reset of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::goaway::*;
use crate::lives::*;
use crate::master::*;
use crate::goaway::goaways_ok;
use crate::outs::*;
use crate::parted::{lemma_filled_in, lemma_one_list, lemma_view, lemma_wrote_outs};
use crate::parted::lemma_ctrl_varints;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use h3::api::h3_ctrl_ok;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::h3s_tops::h3s_accepted;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// No request HTTP/3 of `q` accepted is one that a GOAWAY of life `l` excludes.
#[verifier::opaque]
pub open spec fn never_excluded(q: SpecQuicServer, l: Life) -> bool {
    forall|x: u64| x % 4 == 0 && q.h3s.started && #[trigger] h3s_accepted(q.h3s.h3, x) ==> !kept_out_by(l, x)
}

/// Of a connection there, whose GOAWAYs are past `x`, and the life that wrote what it did.
#[verifier::spinoff_prover]
proof fn lemma_slot_clear(s: SpecServer, c: ConnId, l: Life, x: u64)
    requires
        slots_held(s),
        slots_answered(s),
        s.slots.contains_key(c),
        l.out == out_of(s.slots[c].q),
        past(s.slots[c].q.h3s, x),
    ensures
        !kept_out_by(l, x),
{
    let v = s.slots[c].q.h3s;
    if kept_out_by(l, x) {
        let (gs, i) = choose|gs: Seq<u64>, i: int|
            #![trigger goaway_frames(gs), gs[i]]
            l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() && gs[i] <= x;
        let g = v.h3.v_goaways();
        reveal(conn_replied);
        reveal(quic::api_spec::h3s_ensures::h3s_own_at);
        lemma_out_of(s.slots[c].q);
        lemma_ctrl_varints(v.h3);
        assert(v.v_emitted(3) == (v.emitted)(3));
        assert(l.out[3] == ctrl_preamble() + goaway_frames(g)) by {
            reveal(h3_ctrl_ok);
        }
        lemma_one_list(ctrl_preamble(), gs, g);
        assert(g[i] == v.h3.v_goaways()[i]);
        assert(false);
    }
}

/// The slot that leads life `j` after a unit led it before.
pub(crate) proof fn lemma_who_back(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int, d: ConnId)
    requires
        world_ok(old, r.0),
        0 <= j < r.0.ls.len(),
        led_next(old, u, new, at, r).0.who.contains_key(d),
        led_next(old, u, new, at, r).0.who[d] == j,
    ensures
        r.0.who.contains_key(d),
        r.0.who[d] == j,
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
}

/// At view `m`: life `j`, which slot `c` led at view `k`, has written no GOAWAY that excludes `x`; and while a slot leads it, it is
/// `c`, there at each view since.
spec fn clear_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, c: ConnId, j: int, x: u64) -> bool {
    let w = led_of(run, units, m).0;
    &&& 0 <= j < w.ls.len()
    &&& !kept_out_by(w.ls[j], x)
    &&& led(w, j) ==> w.who.contains_key(c) && w.who[c] == j && slot_through(run, c, k, m)
}

#[verifier::spinoff_prover]
proof fn lemma_clear_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, c: ConnId, x: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        k <= m <= units.len(),
        run.len() == units.len() + 1,
        x % 4 == 0,
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.started,
        h3s_accepted(run[k].slots[c].q.h3s.h3, x),
    ensures
        clear_at(run, units, k, m, c, led_of(run, units, k).0.who[c], x),
    decreases m,
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    if m == k {
        let w = led_of(run, units, k).0;
        lemma_view(h, cfg, run, units, k);
        lemma_wrote_outs(h, cfg, run, units, k);
        assert(h3s_held_ok_at(run[k], c));
        lemma_accepted_past(run[k].slots[c].q.h3s, x);
        lemma_slot_clear(run[k], c, w.ls[j], x);
        assert(0 <= j < w.ls.len()) by {
            lemma_world_at(h, cfg, run, units, k);
        }
        assert(slot_through(run, c, k, k));
    } else {
        lemma_clear_upto(h, cfg, run, units, k, m - 1, c, x);
        lemma_clear_step(h, cfg, run, units, k, m - 1, c, x);
    }
}

spec fn h3s_held_ok_at(s: SpecServer, c: ConnId) -> bool {
    quic::h3_server_api::h3s_held_ok(s.slots[c].q.h3s)
}

proof fn lemma_world_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
{
    lemma_led_step(h, cfg, run, units, k);
}

proof fn lemma_led_of_next(run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        0 <= m,
    ensures
        led_of(run, units, m + 1) == led_next(run[m], units[m], run[m + 1], place_of(run, units, m), led_of(run, units, m)),
{
}

/// One unit on, from what holds of the connections at the two views.
#[verifier::spinoff_prover]
proof fn lemma_clear_next(run: Seq<SpecServer>, u: Unit, at: (int, int), r: Led, k: int, m: int, c: ConnId, x: u64, j: int)
    requires
        world_ok(run[m], r.0),
        0 <= k <= m,
        m + 1 < run.len(),
        forall|d: ConnId| #[trigger] led_next(run[m], u, run[m + 1], at, r).0.who.contains_key(d) ==> run[m + 1].slots.contains_key(d) && led_next(
            run[m], u, run[m + 1], at, r).0.ls[led_next(run[m], u, run[m + 1], at, r).0.who[d]].out == out_of(run[m + 1].slots[d].q),
        slots_held(run[m + 1]),
        slots_answered(run[m + 1]),
        goaways_ok(run),
        x % 4 == 0,
        run[k].slots[c].q.h3s.started,
        h3s_accepted(run[k].slots[c].q.h3s.h3, x),
        0 <= j < r.0.ls.len(),
        !kept_out_by(r.0.ls[j], x),
        led(r.0, j) ==> r.0.who.contains_key(c) && r.0.who[c] == j && slot_through(run, c, k, m),
    ensures
        ({
            let w = led_next(run[m], u, run[m + 1], at, r).0;
            &&& j < w.ls.len()
            &&& !kept_out_by(w.ls[j], x)
            &&& led(w, j) ==> w.who.contains_key(c) && w.who[c] == j && slot_through(run, c, k, m + 1)
        }),
{
    let w = led_next(run[m], u, run[m + 1], at, r).0;
    lemma_filled_in_len(run[m], u, run[m + 1], at, r, j);
    if led(w, j) {
        let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j;
        lemma_who_back(run[m], u, run[m + 1], at, r, j, d);
        assert(led(r.0, j));
        assert(d == c);
        assert(slot_through(run, c, k, m + 1));
        lemma_past_later(run, c, k, m + 1, x);
        lemma_slot_clear(run[m + 1], c, w.ls[j], x);
    } else {
        lemma_filled_in(run[m], u, run[m + 1], at, r, j);
        assert(w.ls[j].out == r.0.ls[j].out);
        assert(kept_out_by(w.ls[j], x) == kept_out_by(r.0.ls[j], x));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_clear_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, c: ConnId, x: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m < units.len(),
        run.len() == units.len() + 1,
        x % 4 == 0,
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.started,
        h3s_accepted(run[k].slots[c].q.h3s.h3, x),
        clear_at(run, units, k, m, c, led_of(run, units, k).0.who[c], x),
    ensures
        clear_at(run, units, k, m + 1, c, led_of(run, units, k).0.who[c], x),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    lemma_led_step(h, cfg, run, units, m);
    lemma_view(h, cfg, run, units, m + 1);
    lemma_wrote_outs(h, cfg, run, units, m + 1);
    lemma_goaways_of(h, cfg, run, units);
    lemma_led_of_next(run, units, m);
    lemma_clear_next(run, units[m], place_of(run, units, m), led_of(run, units, m), k, m, c, x, j);
}

proof fn lemma_goaways_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        goaways_ok(run),
{
    reveal(server_ok_run);
}

/// Every GOAWAY at a later view of the slot is past what it had accepted.
proof fn lemma_past_later(run: Seq<SpecServer>, c: ConnId, k: int, m: int, x: u64)
    requires
        goaways_ok(run),
        0 <= k <= m < run.len(),
        slot_through(run, c, k, m),
        x % 4 == 0,
        run[k].slots[c].q.h3s.started,
        h3s_accepted(run[k].slots[c].q.h3s.h3, x),
    ensures
        past(run[m].slots[c].q.h3s, x),
{
    reveal(goaways_ok);
    assert(accepted_past(run[k].slots[c].q.h3s, run[m].slots[c].q.h3s));
}

proof fn lemma_filled_in_len(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        0 <= j < r.0.ls.len(),
    ensures
        j < led_next(old, u, new, at, r).0.ls.len(),
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
}

/// What slot `c` had accepted at view `k`, no GOAWAY excludes that its life wrote by the end of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_never_excluded(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
    ensures
        never_excluded(run[k].slots[c].q, led_of(run, units, units.len() as int).0.ls[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    let j = led_of(run, units, k).0.who[c];
    let l = led_of(run, units, units.len() as int).0.ls[j];
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    reveal(never_excluded);
    assert forall|x: u64| x % 4 == 0 && q.h3s.started && #[trigger] h3s_accepted(q.h3s.h3, x) implies !kept_out_by(l, x) by {
        lemma_clear_upto(h, cfg, run, units, k, units.len() as int, c, x);
    }
}

} // verus!
