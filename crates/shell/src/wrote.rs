//! What the lives of a run wrote (master clause A3): each connection's life holds, stream by stream, the bytes HTTP/3 gave
//! QUIC (`Life::out`); they only grow, a response is written whole or not at all, our control stream keeps its form
//! (`control_ok`), and every STREAM frame a life sent is a piece of them (`said_all`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::drawn::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::theorem::*;
use h3::message::SpecResponse;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::h3s_said::{dgram_said, frame_said};
use quic::route::{CidUpdate, ConnId};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;
#[cfg(verus_keep_ghost)]
use crate::compose::{lemma_moved_held, lemma_new_slot_accepted, lemma_units_frame};
#[cfg(verus_keep_ghost)]
use crate::said::{chain_said, sends_said, wire_ok};
#[cfg(verus_keep_ghost)]
use quictls::talked::{lemma_spoke_step, spoke_on};

verus! {

/// What connection `q` has written, stream by stream.
pub closed spec fn out_of(q: SpecQuicServer) -> Map<u64, Seq<u8>> {
    Map::new(Set::<u64>::full()->0.filter(|id: u64| (q.h3s.emitted)(id).len() > 0), |id: u64| (q.h3s.emitted)(id))
}

/// STREAM frame `f` is a piece of `out`, on a request stream or our control stream; only a request stream ends, where what
/// was written on it does. (What no clause excludes yet is a FIN at offset 0.)
pub open spec fn frame_from(out: Map<u64, Seq<u8>>, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, fin } ==> {
        &&& stream_id % 4 == 0 || stream_id == 3
        &&& data.len() > 0 || fin
        &&& fin ==> stream_id % 4 == 0
        &&& offset + data.len() > 0 ==> {
            &&& out.contains_key(stream_id)
            &&& is_piece(data, out[stream_id], offset)
            &&& fin ==> offset + data.len() == out[stream_id].len()
        }
    }
}

pub open spec fn packets_from(out: Map<u64, Seq<u8>>, ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> frame_from(out, #[trigger] ps[i].frames[j])
}

pub open spec fn all_from(out: Map<u64, Seq<u8>>, ds: Seq<Seq<SpecOutPacket>>) -> bool {
    forall|i: int| 0 <= i < ds.len() ==> packets_from(out, #[trigger] ds[i])
}

/// Every STREAM frame life `l` sent is a piece of what it wrote.
pub open spec fn said_all(l: Life) -> bool {
    all_from(l.out, sents(l.acts))
}

/// Only request streams and our control stream, which begins with SETTINGS and goes on with GOAWAY frames alone (`answered`).
pub open spec fn out_formed(l: Life) -> bool {
    &&& forall|id: u64| #[trigger] l.out.contains_key(id) ==> l.out[id].len() > 0 && (id % 4 == 0 || id == 3)
    &&& l.out.contains_key(3) ==> control_ok(l.out[3])
}

/// `w`'s lives wrote what the connections of `s` have, and each is `said_all` and `out_formed`.
pub open spec fn wrote(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> w.ls[w.who[c]].out == out_of(s.slots[c].q)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> said_all(#[trigger] w.ls[j]) && out_formed(w.ls[j])
}

pub proof fn lemma_out_of(q: SpecQuicServer)
    ensures
        forall|id: u64| #[trigger] out_of(q).contains_key(id) <==> (q.h3s.emitted)(id).len() > 0,
        forall|id: u64| #[trigger] out_of(q).contains_key(id) ==> out_of(q)[id] == (q.h3s.emitted)(id),
{
    <u64 as vstd::set_lib::FiniteFull>::full_properties();
}

/// Out of a step of its connection, a life's `out` grows and its frames stay pieces of it.
proof fn lemma_out_grows(a: SpecQuicServer, b: SpecQuicServer)
    requires
        spoke_on(a.h3s, b.h3s),
    ensures
        forall|id: u64| #[trigger] out_of(a).contains_key(id) ==> out_of(b).contains_key(id) && out_of(a)[id].is_prefix_of(out_of(b)[id])
            && (id % 4 == 0 ==> out_of(b)[id] == out_of(a)[id]),
{
    lemma_out_of(a);
    lemma_out_of(b);
    assert forall|id: u64| #[trigger] out_of(a).contains_key(id) implies out_of(b).contains_key(id) && out_of(a)[id].is_prefix_of(
        out_of(b)[id],
    ) && (id % 4 == 0 ==> out_of(b)[id] == out_of(a)[id]) by {
        assert((a.h3s.emitted)(id).is_prefix_of((b.h3s.emitted)(id)));
    }
}

proof fn lemma_from_grows(a: Map<u64, Seq<u8>>, b: Map<u64, Seq<u8>>, ps: Seq<SpecOutPacket>)
    requires
        packets_from(a, ps),
        forall|id: u64| #[trigger] a.contains_key(id) ==> b.contains_key(id) && a[id].is_prefix_of(b[id]) && (id % 4 == 0 ==> b[id] == a[id]),
    ensures
        packets_from(b, ps),
{
    assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() implies frame_from(b, #[trigger] ps[i].frames[j]) by {
        let f = ps[i].frames[j];
        assert(frame_from(a, f));
        if let SpecFrame::Stream { stream_id, offset, data, fin } = f {
            if offset + data.len() > 0 {
                let (x, y) = (a[stream_id], b[stream_id]);
                assert(x =~= y.take(x.len() as int));
                assert(y.subrange(offset as int, offset + data.len()) =~= x.subrange(offset as int, offset + data.len()));
            }
        }
    }
}

/// A datagram that says what was emitted says what the life wrote.
proof fn lemma_from_said(q: SpecQuicServer, d: quic::datagram::SpecOutDatagram)
    requires
        dgram_said(q.h3s.emitted, d),
    ensures
        packets_from(out_of(q), d.packets),
{
    lemma_out_of(q);
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_from(
        out_of(q),
        #[trigger] d.packets[i].frames[j],
    ) by {
        assert(frame_said(q.h3s.emitted, d.packets[i].frames[j]));
    }
}

/// A connection's streams have the form of `out_formed`.
proof fn lemma_formed(q: SpecQuicServer, l: Life)
    requires
        conn_own_ok(q.h3s),
        l.out == out_of(q),
    ensures
        out_formed(l),
{
    reveal(conn_own_ok);
    lemma_out_of(q);
    assert forall|id: u64| #[trigger] l.out.contains_key(id) implies l.out[id].len() > 0 && (id % 4 == 0 || id == 3) by {
        assert(q.h3s.v_emitted(id) == (q.h3s.emitted)(id));
    }
    assert(q.h3s.v_emitted(3) == (q.h3s.emitted)(3));
}

/// `w`'s lives with what the connections of `s` have written.
pub open spec fn filled(s: SpecServer, w: World) -> World {
    World { ls: Seq::new(w.ls.len(), |j: int| fill_one(s, w, j)), ..w }
}

pub open spec fn fill_one(s: SpecServer, w: World, j: int) -> Life {
    if led(w, j) {
        Life { out: out_of(s.slots[leader(w, j)].q), ..w.ls[j] }
    } else {
        w.ls[j]
    }
}

pub open spec fn leader(w: World, j: int) -> ConnId {
    choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j
}

/// What every connection of `s` sent and wrote on its own streams.
pub open spec fn slots_said(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> all_from(out_of(s.slots[c].q), sent_log(s.slots[c].q)) && conn_own_ok(
        s.slots[c].q.h3s,
    )
}

/// A connection moved by one of its relations only adds to what it wrote.
#[verifier::spinoff_prover]
proof fn lemma_moved_spoke(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        spoke_on(a.h3s, b.h3s),
{
    hide(spoke_on);
    if a == b {
        lemma_spoke_same(a);
    } else {
        lemma_spoke_step(a, b);
    }
}

proof fn lemma_spoke_same(a: SpecQuicServer)
    ensures
        spoke_on(a.h3s, a.h3s),
{
    assert forall|x: u64| (#[trigger] (a.h3s.emitted)(x)).is_prefix_of((a.h3s.emitted)(x)) by {
        assert((a.h3s.emitted)(x).take((a.h3s.emitted)(x).len() as int) =~= (a.h3s.emitted)(x));
    }
}

/// The datagrams sent stay pieces of what was written.
proof fn lemma_all_from_grows(a: SpecQuicServer, b: SpecQuicServer, ds: Seq<Seq<SpecOutPacket>>)
    requires
        spoke_on(a.h3s, b.h3s),
        all_from(out_of(a), ds),
    ensures
        all_from(out_of(b), ds),
{
    lemma_out_grows(a, b);
    assert forall|i: int| 0 <= i < ds.len() implies packets_from(out_of(b), #[trigger] ds[i]) by {
        lemma_from_grows(out_of(a), out_of(b), ds[i]);
    }
}

/// The log along a chain of transmits: each datagram added is a piece of what the connection had written.
#[verifier::spinoff_prover]
proof fn lemma_chain_from(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        chain_said(old.slots[slot].q.h3s.emitted, chain),
        all_from(out_of(old.slots[slot].q), sent_log(old.slots[slot].q)),
        0 <= n < chain.len(),
    ensures
        all_from(out_of(old.slots[slot].q), sent_log(chain[n])),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_chain_from(old, slot, now, new, chain, paths, k);
        let q = old.slots[slot].q;
        if k < chain.len() - 2 {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k));
            lemma_sent_transmit(chain[k], now, chain[n], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
            let d = chain[k + 1].h3s.conn.v_out_log().last();
            lemma_from_said(q, d);
            assert(sent_log(chain[n]) =~= sent_log(chain[k]).push(d.packets));
        } else if chain[n] != chain[k] {
            lemma_sent_transmit(chain[k], now, chain[n], None, Seq::empty());
        }
    }
}

/// One unit, on the connection of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_slot_said(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        old.slots.contains_key(c) ==> all_from(out_of(old.slots[c].q), sent_log(old.slots[c].q)) && spoke_on(
            old.slots[c].q.h3s,
            new.slots[c].q.h3s,
        ),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> sends_said(old, slot, now, new),
    ensures
        all_from(out_of(new.slots[c].q), sent_log(new.slots[c].q)),
{
    hide(spoke_on);
    if !old.slots.contains_key(c) {
        let (d, now, rnd, tp, ev) = lemma_new_slot_accepted(old, u, new, c);
        lemma_sent_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    } else {
        let (a, b) = (old.slots[c].q, new.slots[c].q);
        if let Unit::Transmit { slot, now } = u {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths) && chain_said(old.slots[slot].q.h3s.emitted, chain);
                lemma_chain_from(old, slot, now, new, chain, paths, chain.len() - 1);
            }
        }
        lemma_all_from_grows(a, b, sent_log(b));
    }
}

/// The acts say all that `world_ok` asks.
#[verifier::spinoff_prover]
proof fn lemma_filled_world(s: SpecServer, w: World)
    requires
        world_ok(s, w),
    ensures
        world_ok(s, filled(s, w)),
        forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> filled(s, w).ls[w.who[c]].out == out_of(s.slots[c].q),
        forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] filled(s, w).ls[j]).acts == w.ls[j].acts,
{
    let f = filled(s, w);
    assert forall|j: int| 0 <= j < w.ls.len() implies ticks_ok(s.hist, #[trigger] f.ls[j]) && owns(s.hist, w.owner, f.ls[j], j) && (over(
        f.ls[j],
    ) || led(f, j)) by {
        let (l, m) = (w.ls[j], f.ls[j]);
        assert(ticks_ok(s.hist, l) && owns(s.hist, w.owner, l, j) && (over(l) || led(w, j)));
        assert(m.acts == l.acts);
        assert forall|at: int| born(m) < at < s.hist.len() && #[trigger] s.hist[at] is Clock implies ticked(m, at) || (before_gone(m) matches Some(
            b,
        ) && b < at) by {
            if ticked(l, at) {
                let i = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at });
                assert(m.acts[i] == Act::Tick { at });
            }
        }
        if led(w, j) {
            let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j;
            assert(f.who.contains_key(d) && f.who[d] == j);
        }
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies f.ls[w.who[c]].out == out_of(s.slots[c].q) && !over(f.ls[w.who[c]]) by {
        let j = w.who[c];
        assert(!over(w.ls[j]));
        assert(led(w, j));
        let d = leader(w, j);
        assert(w.who.contains_key(d) && w.who[d] == j);
        assert(d == c);
    }
}

/// The lives after one unit, with what each connection has written by then.
#[verifier::spinoff_prover]
proof fn lemma_fill(old: SpecServer, new: SpecServer, w: World, w2: World) -> (f: World)
    requires
        sends_told(old, w),
        wrote(old, w),
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
        slots_said(new),
    ensures
        sends_told(new, f),
        wrote(new, f),
        grows(w.ls, f.ls),
        f.ls.len() == w2.ls.len() && f.who == w2.who,
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
{
    hide(spoke_on);
    let f = filled(new, w2);
    lemma_filled_world(new, w2);
    assert forall|j: int| 0 <= j < w2.ls.len() implies life_grows(#[trigger] w2.ls[j], f.ls[j]) by {
        assert(w2.ls[j].acts.take(w2.ls[j].acts.len() as int) =~= w2.ls[j].acts);
        lemma_fill_grows(old, new, w, w2, j);
    }
    lemma_grows_trans(w.ls, w2.ls, f.ls);
    assert(new.hist.take(new.hist.len() as int) =~= new.hist);
    lemma_all_sent_more(new.hist, new.hist, new.cfg, w2.ls, f.ls);
    assert forall|j: int| 0 <= j < f.ls.len() implies said_all(#[trigger] f.ls[j]) && out_formed(f.ls[j]) by {
        if led(w2, j) {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            assert(new.slots.dom().contains(c));
            assert(new.slots.contains_key(c));
            assert(sents(w2.ls[j].acts) == sent_log(new.slots[c].q));
            lemma_formed(new.slots[c].q, f.ls[j]);
        } else {
            assert(over(w2.ls[j]) || led(w2, j));
            assert(j < w.ls.len());
            assert(said_all(w.ls[j]) && out_formed(w.ls[j]));
            assert(w2.ls[j].out == w.ls[j].out && sents(w2.ls[j].acts) == sents(w.ls[j].acts));
            assert(f.ls[j] == w2.ls[j]);
        }
    }
    f
}

/// What a life wrote only grew.
#[verifier::spinoff_prover]
proof fn lemma_fill_grows(old: SpecServer, new: SpecServer, w: World, w2: World, j: int)
    requires
        world_ok(old, w),
        world_ok(new, w2),
        wrote(old, w),
        carried(w, w2),
        w.ls.len() <= w2.ls.len(),
        0 <= j < w2.ls.len(),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
    ensures
        forall|id: u64| #[trigger] w2.ls[j].out.contains_key(id) ==> fill_one(new, w2, j).out.contains_key(id) && w2.ls[j].out[id].is_prefix_of(
            fill_one(new, w2, j).out[id],
        ),
{
    hide(spoke_on);
    let l = w2.ls[j];
    if led(w2, j) && j < w.ls.len() {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(w.who.contains_key(c));
        assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
        assert(old.slots.contains_key(c) && new.slots.contains_key(c));
        assert(w.ls[j].out == out_of(old.slots[c].q));
        lemma_out_grows(old.slots[c].q, new.slots[c].q);
    } else if !led(w2, j) {
        assert forall|id: u64| #[trigger] l.out.contains_key(id) implies l.out[id].is_prefix_of(l.out[id]) by {
            assert(l.out[id].take(l.out[id].len() as int) =~= l.out[id]);
        }
    }
}

/// What the connections of the next view said.
#[verifier::spinoff_prover]
proof fn lemma_said_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slots_said(run[k]),
        units[k] is Transmit || logs_same(run[k], run[k + 1]),
    ensures
        slots_said(run[k + 1]),
        forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) ==> spoke_on(
            run[k].slots[c].q.h3s,
            run[k + 1].slots[c].q.h3s,
        ),
{
    hide(spoke_on);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    assert forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) implies spoke_on(
        old.slots[c].q.h3s,
        new.slots[c].q.h3s,
    ) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
        lemma_moved_spoke(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
    }
    reveal(wire_ok);
    reveal(answers_ok);
    assert(slots_answered(run[k + 1]));
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies all_from(out_of(new.slots[c].q), sent_log(new.slots[c].q))
        && conn_own_ok(new.slots[c].q.h3s) by {
        lemma_slot_said(old, u, new, c);
    }
}

/// The lives one unit on.
#[verifier::spinoff_prover]
proof fn lemma_wrote_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, w: World) -> (f: World)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        sends_told(run[k], w),
        wrote(run[k], w),
        slots_said(run[k]),
        slots_drawn(run[k]),
        all_drawn(run[k].hist, w.ls),
        recs_told(run[k], w),
    ensures
        sends_told(run[k + 1], f),
        recs_told(run[k + 1], f),
        wrote(run[k + 1], f),
        slots_said(run[k + 1]),
        slots_drawn(run[k + 1]),
        all_drawn(run[k + 1].hist, f.ls),
        grows(w.ls, f.ls),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    let w2 = lemma_told_unit(old, u, new, w);
    lemma_said_next(h, cfg, run, units, k);
    let f = lemma_fill(old, new, w, w2);
    assert(unit_turn(old, u));
    assert(new.hist.take(old.hist.len() as int) == old.hist);
    lemma_slots_drawn(old, u, new);
    lemma_unit_drawn(old, u, new, w, w2);
    lemma_unit_recs(old, u, new, w, w2);
    lemma_recs_filled(new, w2, f);
    assert forall|j: int| 0 <= j < f.ls.len() implies drawn_in(new.hist, #[trigger] f.ls[j]) by {
        assert(drawn_in(new.hist, w2.ls[j]));
    }
    f
}

/// The lives of a run at view `k`, from those at an earlier view `k0`: they only grow.
pub proof fn lemma_wrote_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, w0: World, k: int) -> (w: World)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 <= k < run.len(),
        sends_told(run[k0], w0),
        wrote(run[k0], w0),
        slots_said(run[k0]),
        slots_drawn(run[k0]),
        all_drawn(run[k0].hist, w0.ls),
        recs_told(run[k0], w0),
    ensures
        sends_told(run[k], w),
        recs_told(run[k], w),
        wrote(run[k], w),
        slots_said(run[k]),
        slots_drawn(run[k]),
        all_drawn(run[k].hist, w.ls),
        grows(w0.ls, w.ls),
    decreases k,
{
    if k == k0 {
        lemma_grows_refl(w0.ls);
        w0
    } else {
        let w = lemma_wrote_from(h, cfg, run, units, k0, w0, k - 1);
        let f = lemma_wrote_unit(h, cfg, run, units, k - 1, w);
        lemma_grows_trans(w0.ls, w.ls, f.ls);
        f
    }
}

/// The lives of a run from its start.
pub proof fn lemma_wrote_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> (w: World)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        sends_told(run.last(), w),
        wrote(run.last(), w),
        all_drawn(run.last().hist, w.ls),
        recs_told(run.last(), w),
{
    let w0 = World { ls: Seq::empty(), who: Map::empty(), owner: Map::empty() };
    lemma_told_boot(run[0]);
    lemma_wrote_from(h, cfg, run, units, 0, w0, run.len() - 1)
}

} // verus!
