//! Nothing goes out after a Stateless Reset (`master::resets_last`, RFC 9000 §10.3.1). A `Reset` act says that the unit left the slot's connection
//! draining (`exact::reset_now`); no step takes it back from there (`closes::close_kept`), and a connection
//! that drains or is over sends nothing, though it may have closed first (`quictls::ends::call_over`). By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closes::*;
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::none_sent;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_view::SpecConn;
use quic::conn::conn_close_kept;
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The connection drains, or is over: it sends nothing, though it may have a close (RFC 9000 §10.2.2).
pub open spec fn mute(v: SpecConn) -> bool {
    v.v_phase_spec() is Draining || v.v_phase_spec() is Closed
}

/// Every life sent nothing after a Reset, and a connection whose life has one is mute.
#[verifier::opaque]
pub open spec fn all_drained(s: SpecServer, w: World) -> bool {
    &&& forall|j: int| 0 <= j < w.ls.len() ==> resets_last(#[trigger] w.ls[j])
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && was_reset(w.ls[w.who[c]].acts) ==> mute(s.slots[c].q.v_conn_spec())
}

// ---- a transmit --------------------------------------------------------------------------------------------------------------

proof fn lemma_mute_sent(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        quictls::api_spec::qs_step::transmit_step(old, now, new, r, out),
        mute(old.v_conn_spec()),
    ensures
        sent_log(new).len() == sent_log(old).len(),
{
    quictls::ends::lemma_over_transmit(old, now, new, r, out);
    reveal(quictls::ends::call_over);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(new.h3s.conn);
}

proof fn lemma_chain_mute(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        mute(chain[0].v_conn_spec()),
        0 <= j <= paths.len(),
    ensures
        j == 0,
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_mute(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        let out = new.hist[n0 + i]->Sent_bytes;
        let _ = lemma_one_sent(chain[i], now, chain[i + 1], Some(paths[i]), out);
        lemma_mute_sent(chain[i], now, chain[i + 1], Some(paths[i]), out);
    }
}

/// A mute connection sends nothing.
proof fn lemma_transmit_mute(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        mute(old.slots[slot].q.v_conn_spec()),
    ensures
        sent_log(new.slots[slot].q) == sent_log(old.slots[slot].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_mute(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        let _ = lemma_one_sent(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

// ---- one life ----------------------------------------------------------------------------------------------------------------

/// A life that sent no more has no act that did.
proof fn lemma_none_new(a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        a.is_prefix_of(b),
        sents(b) == sents(a),
        a.len() <= n < b.len(),
    ensures
        !(b[n] is Sent),
{
    if b[n] is Sent {
        lemma_sent_place(b, n);
        let x = b.take(n);
        assert(x =~= a + x.skip(a.len() as int));
        lemma_sents_more(a, x.skip(a.len() as int));
    }
}

/// A life with nothing after its Resets that sent no more, or that has none.
proof fn lemma_last_on(l: Life, m: Life)
    requires
        resets_last(l),
        l.acts.is_prefix_of(m.acts),
        sents(m.acts) == sents(l.acts) || !was_reset(m.acts),
    ensures
        resets_last(m),
{
    let (a, b) = (l.acts, m.acts);
    assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Sent implies !was_reset(b.take(n)) by {
        if was_reset(b.take(n)) {
            let i = choose|i: int| 0 <= i < n && (#[trigger] b.take(n)[i]) is Reset;
            assert(b[i] is Reset);
            assert(was_reset(b));
            if n >= a.len() {
                lemma_none_new(a, b, n);
            } else {
                assert(a[n] == b[n]);
                assert(a.take(n) =~= b.take(n));
            }
        }
    }
}

/// A life with a Reset that had none before the unit: its connection is mute since.
#[verifier::spinoff_prover]
proof fn lemma_reset_mute(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        world_ok(new, acts_next(old, u, new, w)),
        acts_next(old, u, new, w).who.contains_key(c),
        ({
            let b = acts_next(old, u, new, w).ls[acts_next(old, u, new, w).who[c]].acts;
            was_reset(b) && (acts_next(old, u, new, w).who[c] < w.ls.len() ==> w.ls[acts_next(old, u, new, w).who[c]].acts.is_prefix_of(b)
                && !was_reset(w.ls[acts_next(old, u, new, w).who[c]].acts))
        }),
    ensures
        mute(new.slots[c].q.v_conn_spec()),
        !(u is Transmit),
{
    let w2 = acts_next(old, u, new, w);
    let j = w2.who[c];
    let b = w2.ls[j].acts;
    let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Reset;
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        assert(w.ls[j].acts[i] == b[i]);
        assert(false);
    }
    let d = crate::client_reset::lemma_added_reset(old, u, new, w, j, i);
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(w2.who.contains_key(d) && w2.who[d] == j);
    assert(d == c);
}

// ---- the run -----------------------------------------------------------------------------------------------------------------

/// The life of slot `c`, which the unit left there, after it.
proof fn lemma_slot_mute(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        all_drained(old, w),
        world_ok(new, acts_next(old, u, new, w)),
        lives_grown(w.ls, acts_next(old, u, new, w).ls),
        forall|c: ConnId| #[trigger] close_kept(old, new, c),
        acts_next(old, u, new, w).who.contains_key(c),
        was_reset(acts_next(old, u, new, w).ls[acts_next(old, u, new, w).who[c]].acts),
    ensures
        mute(new.slots[c].q.v_conn_spec()),
{
    let w2 = acts_next(old, u, new, w);
    let j = w2.who[c];
    lemma_who(old, u, new, w, c);
    if j < w.ls.len() {
        assert(lives_grown(w.ls, w2.ls));
        assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts));
        if was_reset(w.ls[j].acts) {
            assert(w.who.contains_key(c) && w.who[c] == j);
            reveal(all_drained);
            assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
            assert(close_kept(old, new, c));
        } else {
            lemma_reset_mute(old, u, new, w, c);
        }
    } else {
        lemma_reset_mute(old, u, new, w, c);
    }
}

/// Each life's acts go on.
pub open spec fn lives_grown(a: Seq<Life>, b: Seq<Life>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < a.len() ==> (#[trigger] a[j]).acts.is_prefix_of(b[j].acts)
}

/// Life `j` after a transmit.
#[verifier::spinoff_prover]
proof fn lemma_sent_last(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        u is Transmit,
        world_ok(old, w),
        unit_ok(old, u, new),
        all_drained(old, w),
        logs_ok(old, w),
        logs_ok(new, acts_next(old, u, new, w)),
        world_ok(new, acts_next(old, u, new, w)),
        lives_grown(w.ls, acts_next(old, u, new, w).ls),
        0 <= j < acts_next(old, u, new, w).ls.len(),
    ensures
        resets_last(acts_next(old, u, new, w).ls[j]),
{
    let (slot, now) = (u->Transmit_slot, u->Transmit_now);
    assert(sent_ok(old, slot, now, new));
    let w2 = acts_next(old, u, new, w);
    assert(old.slots.dom().contains(slot));
    assert(w.who.dom().contains(slot));
    let j0 = w.who[slot];
    assert(w2.who == w.who && w2.ls.len() == w.ls.len() && (j != j0 ==> w2.ls[j] == w.ls[j])) by {
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(moved_next);
    }
    assert(resets_last(w.ls[j])) by {
        reveal(all_drained);
    }
    if j == j0 {
        assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts));
        if was_reset(w2.ls[j].acts) {
            if was_reset(w.ls[j].acts) {
                assert(mute(old.slots[slot].q.v_conn_spec())) by {
                    reveal(all_drained);
                }
                lemma_transmit_mute(old, slot, now, new);
                assert(sents(w2.ls[j].acts) == sents(w.ls[j].acts));
            } else {
                assert(w2.who.contains_key(slot));
                lemma_reset_mute(old, u, new, w, slot);
            }
        }
        lemma_last_on(w.ls[j], w2.ls[j]);
    }
}

/// Life `j` after another unit.
#[verifier::spinoff_prover]
proof fn lemma_silent_last(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        !(u is Transmit),
        world_ok(old, w),
        unit_ok(old, u, new),
        all_drained(old, w),
        lives_grown(w.ls, acts_next(old, u, new, w).ls),
        0 <= j < acts_next(old, u, new, w).ls.len(),
    ensures
        resets_last(acts_next(old, u, new, w).ls[j]),
{
    crate::numbers::lemma_unit_silent(old, u, new, w);
    let w2 = acts_next(old, u, new, w);
    if j < w.ls.len() {
        assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts));
        assert(sents(w2.ls[j].acts) == sents(w.ls[j].acts));
        assert(resets_last(w.ls[j])) by {
            reveal(all_drained);
        }
        lemma_last_on(w.ls[j], w2.ls[j]);
    } else {
        let e = Life { acts: Seq::empty(), ..w2.ls[j] };
        assert(sents(e.acts) =~= Seq::empty());
        assert(sents(w2.ls[j].acts) == sents(e.acts));
        lemma_last_on(e, w2.ls[j]);
    }
}

/// One unit.
proof fn lemma_drained_unit(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        all_drained(old, w),
        logs_ok(old, w),
        logs_ok(new, acts_next(old, u, new, w)),
        world_ok(new, acts_next(old, u, new, w)),
        lives_grown(w.ls, acts_next(old, u, new, w).ls),
        forall|c: ConnId| #[trigger] close_kept(old, new, c),
    ensures
        all_drained(new, acts_next(old, u, new, w)),
{
    let w2 = acts_next(old, u, new, w);
    assert forall|j: int| 0 <= j < w2.ls.len() implies resets_last(#[trigger] w2.ls[j]) by {
        if u is Transmit {
            lemma_sent_last(old, u, new, w, j);
        } else {
            lemma_silent_last(old, u, new, w, j);
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && was_reset(w2.ls[w2.who[c]].acts) implies mute(new.slots[c].q.v_conn_spec()) by {
        lemma_slot_mute(old, u, new, w, c);
    }
    reveal(all_drained);
}

/// Only the acts matter here, and only to `world_ok` that a life has one.
proof fn lemma_drained_filled(s: SpecServer, w2: World, w3: World)
    requires
        all_drained(s, w2),
        w3.who == w2.who && w3.ls.len() == w2.ls.len(),
        world_ok(s, w2),
        forall|j: int| 0 <= j < w3.ls.len() ==> (#[trigger] w3.ls[j]).acts == w2.ls[j].acts,
    ensures
        all_drained(s, w3),
{
    reveal(all_drained);
    assert forall|j: int| 0 <= j < w3.ls.len() implies resets_last(#[trigger] w3.ls[j]) by {
        assert(resets_last(w2.ls[j]));
    }
}

/// What the unit at `i` has.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_has(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        ({
            let (old, u, new, w, w3) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let w2 = acts_next(old, u, new, w);
            &&& unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2)
            &&& logs_ok(old, w) && logs_ok(new, w2)
            &&& lives_grown(w.ls, w2.ls)
            &&& forall|c: ConnId| #[trigger] close_kept(old, new, c)
            &&& w3.who == w2.who && w3.ls.len() == w2.ls.len() && forall|j: int| 0 <= j < w3.ls.len() ==> (#[trigger] w3.ls[j]).acts == w2.ls[j].acts
        }),
{
    hide(server_ok_run);
    let (old, u, new, w, w3) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let w2 = acts_next(old, u, new, w);
    lemma_led_told(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_run_closes(h, cfg, run, units, i);
    assert(w3.who == w2.who && w3.owner == w2.owner && w3.ls.len() == w2.ls.len() && forall|j: int| 0 <= j < w3.ls.len() ==> (#[trigger] w3.ls[j]).acts == w2.ls[j].acts)
        by {
        reveal(led_next);
    }
    lemma_wrote_upto(h, cfg, run, units, i);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_wrote_from(h, cfg, run, units, i, i + 1);
    assert(lives_grown(w.ls, w2.ls)) by {
        assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).acts.is_prefix_of(w2.ls[j].acts) by {
            assert(life_grows(w.ls[j], w3.ls[j]));
        }
    }
    lemma_shut_upto(h, cfg, run, units, i);
    lemma_shut_upto(h, cfg, run, units, i + 1);
    reveal(lives_shut);
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_drained_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_drained(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_drained_upto(h, cfg, run, units, i);
        lemma_unit_has(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        lemma_drained_unit(old, u, new, w);
        lemma_drained_filled(new, acts_next(old, u, new, w), led_of(run, units, k).0);
    } else {
        reveal(all_drained);
    }
}

/// `resets_last` of every life of a run.
pub proof fn lemma_lift_drained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        resets_last(ls[j]),
{
    hide(server_ok_run);
    lemma_drained_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    reveal(all_drained);
}

} // verus!
