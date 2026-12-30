//! What the lives of a run wrote (master clause A3): each connection's life holds, stream by stream, the bytes HTTP/3 gave
//! QUIC (`Life::out`); they only grow, a response is written whole or not at all, our control stream keeps its form
//! (`control_ok`), and every STREAM frame a life sent is a piece of them (`said_all`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::challenged::*;
use crate::drawn::*;
use crate::exact::*;
use crate::h3_told::*;
#[cfg(verus_keep_ghost)]
use crate::draws::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::*;
use crate::recs::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::heard_step::heard_ok;
use crate::issued::*;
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
use quictls::drawn::draws_of;
#[cfg(verus_keep_ghost)]
use quictls::talked::{lemma_spoke_step, spoke_on};

verus! {

/// What connection `q` has written, stream by stream.
pub closed spec fn out_of(q: SpecQuicServer) -> Map<u64, Seq<u8>> {
    Map::new(Set::<u64>::full()->0.filter(|id: u64| (q.h3s.emitted)(id).len() > 0), |id: u64| (q.h3s.emitted)(id))
}

/// STREAM frame `f` is a piece of `out`, on a request stream or our control stream; only a request stream ends, where what
/// was written on it does.
pub open spec fn frame_from(out: Map<u64, Seq<u8>>, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, fin } ==> {
        &&& stream_id % 4 == 0 || stream_id == 3
        &&& data.len() > 0 || fin
        &&& fin ==> stream_id % 4 == 0
        &&& out.contains_key(stream_id)
        &&& is_piece(data, out[stream_id], offset)
        &&& fin ==> offset + data.len() == out[stream_id].len()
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

/// A connection that emitted nothing more has written nothing more.
pub proof fn lemma_out_same(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.h3s.emitted == a.h3s.emitted,
    ensures
        out_of(b) == out_of(a),
{
    assert(out_of(b) =~= out_of(a));
}

/// Out of a step of its connection, a life's `out` grows and its frames stay pieces of it.
pub proof fn lemma_out_grows(a: SpecQuicServer, b: SpecQuicServer)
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
            let (x, y) = (a[stream_id], b[stream_id]);
            assert(x =~= y.take(x.len() as int));
            assert(y.subrange(offset as int, offset + data.len()) =~= x.subrange(offset as int, offset + data.len()));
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

/// `w`'s lives with what the connections of `s` have written, the draws of the challenges they started and of the
/// tokens they issued.
pub open spec fn filled(s: SpecServer, w: World, ch: Chals, tk: IdPlaces) -> World {
    World { ls: Seq::new(w.ls.len(), |j: int| fill_one(s, w, ch, tk, j)), ..w }
}

pub open spec fn fill_one(s: SpecServer, w: World, ch: Chals, tk: IdPlaces, j: int) -> Life {
    if led(w, j) {
        Life {
            out: out_of(s.slots[leader(w, j)].q),
            chals: sent_to(ch, j, s.slots[leader(w, j)].addrs),
            ids: given_of(tk, j),
            ..w.ls[j]
        }
    } else {
        Life { ids: given_of(tk, j), ..w.ls[j] }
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
proof fn lemma_moved_spoke(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        spoke_on(a.h3s, b.h3s),
{
    hide(spoke_on);
    if a == b {
        lemma_spoke_same(a);
    } else if quictls::api::qs_count_step(a, b) {
        // no byte written
        reveal(spoke_on);
    } else {
        reveal(quictls::api::qs_reset_step);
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
    assert forall|x: u64| x % 4 == 0 implies #[trigger] quictls::talked::began_one(a.h3s, a.h3s, x) by {
        assert((a.h3s.heard)(x).take((a.h3s.heard)(x).len() as int) =~= (a.h3s.heard)(x));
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
proof fn lemma_filled_world(s: SpecServer, w: World, ch: Chals, tk: IdPlaces)
    requires
        world_ok(s, w),
    ensures
        world_ok(s, filled(s, w, ch, tk)),
        forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> filled(s, w, ch, tk).ls[w.who[c]].out == out_of(s.slots[c].q),
        forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] filled(s, w, ch, tk).ls[j]).acts == w.ls[j].acts,
{
    let f = filled(s, w, ch, tk);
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
proof fn lemma_fill(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, tk: IdPlaces) -> (f: World)
    requires
        sends_told(old, w),
        wrote(old, w),
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
        slots_said(new),
        forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).chals.submap_of(fill_one(new, w2, ch, tk, j).chals),
        forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).ids.submap_of(given_of(tk, j)),
    ensures
        f == filled(new, w2, ch, tk),
        sends_told(new, f),
        wrote(new, f),
        grows(w.ls, f.ls),
        f.ls.len() == w2.ls.len() && f.who == w2.who,
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
{
    hide(spoke_on);
    let f = filled(new, w2, ch, tk);
    lemma_filled_world(new, w2, ch, tk);
    assert forall|j: int| 0 <= j < w2.ls.len() implies life_grows(#[trigger] w2.ls[j], f.ls[j]) by {
        assert(w2.ls[j].acts.take(w2.ls[j].acts.len() as int) =~= w2.ls[j].acts);
        lemma_fill_grows(old, new, w, w2, ch, tk, j);
    }
    lemma_grows_trans(w.ls, w2.ls, f.ls);
    assert(new.hist.take(new.hist.len() as int) =~= new.hist);
    crate::heard_step::lemma_heard_filled(new, w2, f);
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
            assert(f.ls[j].out == w2.ls[j].out && f.ls[j].acts == w2.ls[j].acts);
        }
    }
    f
}

/// What a life wrote only grew.
#[verifier::spinoff_prover]
proof fn lemma_fill_grows(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, tk: IdPlaces, j: int)
    requires
        world_ok(old, w),
        world_ok(new, w2),
        wrote(old, w),
        carried(w, w2),
        w.ls.len() <= w2.ls.len(),
        0 <= j < w2.ls.len(),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
    ensures
        forall|id: u64| #[trigger] w2.ls[j].out.contains_key(id) ==> fill_one(new, w2, ch, tk, j).out.contains_key(id) && w2.ls[j].out[id].is_prefix_of(
            fill_one(new, w2, ch, tk, j).out[id],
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
pub proof fn lemma_said_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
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

/// The lives, where they drew their path challenges, and where their connection IDs.
pub type Led = (World, Chals, IdPlaces);

/// What is known of the lives at view `s`, whose units drew before rank `b`.
pub open spec fn lives_at(s: SpecServer, b: int, r: Led) -> bool {
    let w = r.0;
    &&& sends_told(s, w)
    &&& wrote(s, w)
    &&& slots_said(s)
    &&& slots_drawn(s)
    &&& all_drawn(s.hist, w.ls)
    &&& chals_told(s, w, r.1, b)
    &&& all_challenged(s.hist, w.ls)
    &&& id_places_told(s, w, r.2, b)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> ids_placed(s.hist, #[trigger] w.ls[j])
    &&& recs_told(s, w)
}

/// `lemma_said_next` where the lives `w` are told.
#[verifier::spinoff_prover]
proof fn lemma_said_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, w: World)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
        slots_said(run[k]),
        sends_told(run[k], w),
    ensures
        slots_said(run[k + 1]),
        forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) ==> spoke_on(
            run[k].slots[c].q.h3s,
            run[k + 1].slots[c].q.h3s,
        ),
{
    hide(server_ok_run);
    lemma_run_unit(h, cfg, run, units, k);
    let w2 = lemma_told_unit(run[k], units[k], run[k + 1], w);
    lemma_said_next(h, cfg, run, units, k);
}

/// What a step needs of `lives_at`.
pub proof fn lemma_lives_head(s: SpecServer, b: int, r: Led)
    requires
        lives_at(s, b, r),
    ensures
        s.hist.len() > 0 && s.hist[0] is Start,
        slots_said(s),
        sends_told(s, r.0),
        recs_told(s, r.0),
{
}

/// One step of `lemma_wrote_from` (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_wrote_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        lives_at(run[k], drawn_to(run, units, k), led_of(run, units, k)),
        recs_are(run[k].hist, led_of(run, units, k).0.ls, recs_of(run, units, k)),
    ensures
        lives_at(run[k + 1], drawn_to(run, units, k + 1), led_of(run, units, k + 1)),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
        sends_new(run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0),
        recs_are(run[k + 1].hist, led_of(run, units, k + 1).0.ls, recs_of(run, units, k + 1)),
{
    hide(server_ok_run);
    let (b, r1) = (drawn_to(run, units, k), led_of(run, units, k));
    lemma_lives_head(run[k], b, r1);
    lemma_run_unit(h, cfg, run, units, k);
    lemma_said_step(h, cfg, run, units, k, r1.0);
    let r = lemma_wrote_unit(run[k], units[k], run[k + 1], b, drawn_to(run, units, k + 1), place_of(run, units, k), r1, recs_of(run, units, k));
    assert(r == led_of(run, units, k + 1));
}

/// One step of the lives of a run, and the unit.
#[verifier::spinoff_prover]
pub proof fn lemma_led_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        draws(units[k]) ==> drew_at(run[k].hist, units[k], place_of(run, units, k)),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        units[k] is Transmit || logs_same(run[k], run[k + 1]),
        slots_drawn(run[k]),
        forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) ==> ids_differ(run[k].slots[c].q),
        world_ok(run[k], led_of(run, units, k).0),
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
        sends_new(run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let r = led_of(run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
    lemma_wrote_next(h, cfg, run, units, k);
    lemma_lives_head(run[k], drawn_to(run, units, k), r);
    lemma_run_unit(h, cfg, run, units, k);
    lemma_told_ids(run[k], r.0, r.2, drawn_to(run, units, k));
    let w2 = lemma_told_unit(run[k], units[k], run[k + 1], r.0);
}

/// One unit leaves a life there, its acts no shorter.
#[verifier::spinoff_prover]
pub proof fn lemma_led_longer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        j < led_of(run, units, i + 1).0.ls.len(),
        led_of(run, units, i + 1).0.ls[j].acts.len() >= led_of(run, units, i).0.ls[j].acts.len(),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    let (a, b) = (led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls);
    assert(a.len() <= b.len() && life_grows(a[j], b[j]));
}

/// A slot leads the life it led, or a new one.
pub open spec fn who_kept(w: World, w2: World) -> bool {
    forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> if w.who.contains_key(c) { w2.who[c] == w.who[c] } else { w2.who[c] >= w.ls.len() }
}

/// Unit `k` of a run is in its turn, and the lives before and after it have their recovery histories, each still its connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_led_recs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_turn(run[k], units[k]),
        recs_told(run[k], led_of(run, units, k).0),
        recs_told(run[k + 1], led_of(run, units, k + 1).0),
        who_kept(led_of(run, units, k).0, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let r = led_of(run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k + 1);
    reveal(led_at);
    lemma_lives_head(run[k], drawn_to(run, units, k), r);
    lemma_run_unit(h, cfg, run, units, k);
    let w2 = lemma_told_unit(run[k], units[k], run[k + 1], r.0);
    reveal(led_next);
}

/// Unit `k` of a run, and what the acts of the lives say of the connections before and after it.
#[verifier::spinoff_prover]
pub proof fn lemma_led_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        world_ok(run[k], led_of(run, units, k).0),
        slots_said(run[k]),
        units[k] is Transmit || logs_same(run[k], run[k + 1]),
        sends_told(run[k + 1], acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0)),
        carried(led_of(run, units, k).0, acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0)),
{
    hide(server_ok_run);
    let r = led_of(run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
    lemma_lives_head(run[k], drawn_to(run, units, k), r);
    lemma_run_unit(h, cfg, run, units, k);
    let w2 = lemma_told_unit(run[k], units[k], run[k + 1], r.0);
}

/// From view `k` to the next: the lives grow, and are again those of the connections there.
pub proof fn lemma_led_grown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        sends_told(run[k + 1], led_of(run, units, k + 1).0),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
{
    hide(server_ok_run);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(run.len() == units.len() + 1) by { reveal(server_ok_run) }
    lemma_wrote_from(h, cfg, run, units, k, k + 1);
    assert(lives_at(run[k + 1], drawn_to(run, units, k + 1), led_of(run, units, k + 1))) by { reveal(led_at) }
    lemma_lives_head(run[k + 1], drawn_to(run, units, k + 1), led_of(run, units, k + 1));
}

/// The lives of view `k`, and what each connection there took.
pub proof fn lemma_led_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
        world_ok(run[k], led_of(run, units, k).0),
        heard_ok(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
    lemma_lives_head(run[k], drawn_to(run, units, k), led_of(run, units, k));
}

/// What the lives say of the run's connections, one unit on (split from `lemma_wrote_from` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_wrote_on(run: Seq<SpecServer>, u: Unit, k: int, r1: Led, r: Led)
    requires
        0 <= k < run.len() - 1,
        unit_ok(run[k], u, run[k + 1]),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        sends_told(run[k], r1.0),
        sends_told(run[k + 1], r.0),
        recs_told(run[k + 1], r.0),
        grows(r1.0.ls, r.0.ls),
        sends_new(run[k], run[k + 1], r1.0, r.0),
    ensures
        acts_logged(run, r1.0.ls) ==> acts_logged(run, r.0.ls),
        conns_told(run, k, run[k].hist, run[k].cfg, r1.0.ls) && leads_told(run, k, r1.0) ==> conns_told(run, k + 1, run[k + 1].hist,
            run[k + 1].cfg, r.0.ls) && leads_told(run, k + 1, r.0),
{
    if acts_logged(run, r1.0.ls) {
        lemma_acts_logged(run, k, r1.0, r.0);
    }
    if conns_told(run, k, run[k].hist, run[k].cfg, r1.0.ls) && leads_told(run, k, r1.0) {
        lemma_conns_next(run, k, r1.0, r.0);
    }
}

/// All that is known of the lives of a run at its view `k`.
#[verifier::opaque]
pub open spec fn led_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    let r = led_of(run, units, k);
    &&& lives_at(run[k], drawn_to(run, units, k), r)
    &&& acts_logged(run, r.0.ls)
    &&& conns_told(run, k, run[k].hist, run[k].cfg, r.0.ls)
    &&& leads_told(run, k, r.0)
    &&& recs_are(run[k].hist, r.0.ls, recs_of(run, units, k))
}

/// The lives of a run at view `k`, from those at an earlier view `k0`: they only grow.
#[verifier::spinoff_prover]
pub proof fn lemma_wrote_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 <= k < run.len(),
        k <= units.len(),
        led_at(run, units, k0),
    ensures
        led_at(run, units, k),
        grows(led_of(run, units, k0).0.ls, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    let (r0, r) = (led_of(run, units, k0), led_of(run, units, k));
    if k == k0 {
        lemma_grows_refl(r0.0.ls);
    } else {
        let r1 = led_of(run, units, k - 1);
        lemma_wrote_from(h, cfg, run, units, k0, k - 1);
        reveal(led_at);
        lemma_wrote_next(h, cfg, run, units, k - 1);
        lemma_grows_trans(r0.0.ls, r1.0.ls, r.0.ls);
        lemma_lives_head(run[k - 1], drawn_to(run, units, k - 1), r1);
        lemma_run_unit(h, cfg, run, units, k - 1);
        lemma_lives_head(run[k], drawn_to(run, units, k), r);
        lemma_wrote_on(run, units[k - 1], k - 1, r1, r);
    }
}

/// Unit `k` of a run, and where it drew.
pub proof fn lemma_run_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.len() > 0,
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        draws(units[k]) ==> drew_at(run[k].hist, units[k], place_of(run, units, k)) && drawn_to(run, units, k) <= rank(
            place_of(run, units, k),
        ),
        drawn_to(run, units, k + 1) == if draws(units[k]) { rank(place_of(run, units, k)) + 1 } else { drawn_to(run, units, k) },
{
    lemma_place_of(run, units, k);
    assert(run[k + 1].hist.take(run[k].hist.len() as int) == run[k].hist);
    assert(run[k].hist.len() <= run[k + 1].hist.len());
}

/// From the lives `w` to `w2`, which sent what the unit sent, to `r`, which holds what they wrote and drew too.
#[verifier::opaque]
spec fn led_on(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, r: Led, b2: int) -> bool {
    let f = r.0;
    &&& world_ok(old, w)
    &&& grows(w.ls, w2.ls)
    &&& sends_new(old, new, w, w2)
    &&& u is Transmit || logs_same(old, new)
    &&& world_ok(new, f)
    &&& sends_told(new, f)
    &&& wrote(new, f)
    &&& grows(w.ls, f.ls)
    &&& f.who == w2.who
    &&& f.ls.len() == w2.ls.len()
    &&& forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts && f.ls[j].tp == w2.ls[j].tp
    &&& chals_told(new, f, r.1, b2)
    &&& id_places_told(new, f, r.2, b2)
    &&& recs_told(new, f)
}

/// One unit: the lives with what they sent, wrote and drew.
#[verifier::spinoff_prover]
proof fn lemma_led_unit(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, at: (int, int), r: Led, xs: Seq<Rec>) -> (r2: (World, Led))
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        draws(u) ==> drew_at(old.hist, u, at) && b <= rank(at),
        b2 == if draws(u) { rank(at) + 1 } else { b },
        lives_at(old, b, r),
        slots_said(new),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
        recs_are(old.hist, r.0.ls, xs),
    ensures
        led_on(old, u, new, r.0, r2.0, r2.1, b2),
        r2.1 == led_next(old, u, new, at, r),
        recs_are(new.hist, r2.1.0.ls, recs_next(old, u, new, r.0, r2.1.0, xs)),
{
    hide(spoke_on);
    reveal(led_next);
    let (w, ch, tk) = r;
    assert(old.hist[0] is Start && old.hist.len() > 0);
    assert(0 <= b <= 3 * old.hist.len());
    assert(b2 <= 3 * old.hist.len());
    let w2 = lemma_told_unit(old, u, new, w);
    let x = lemma_unit_started(old, u, new, at.0);
    assert(mid_ok(old, u, new, at.0, x));
    let (c, mid) = chal_mid(old, u, new, at.0);
    let tk2 = lemma_led_places(old, u, new, w, w2, tk, b, b2, at);
    let ch2 = lemma_challenged_step(old, new, w, w2, ch, b, c, (mid, at.0), b2, tk2);
    let f = lemma_fill(old, new, w, w2, ch2, tk2);
    lemma_unit_recs(old, u, new, w, w2);
    lemma_recs_filled(new, w2, f);
    lemma_recs_unit(old, u, new, w, w2, xs);
    lemma_recs_are_filled(old, u, new, w, w2, f, xs);
    lemma_led_on(old, u, new, w, w2, ch2, tk2, b2);
    (w2, (f, ch2, tk2))
}

/// `led_on` of the filled lives.
proof fn lemma_led_on(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, ch: Chals, tk: IdPlaces, b2: int)
    requires
        world_ok(old, w),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        sends_told(new, filled(new, w2, ch, tk)),
        wrote(new, filled(new, w2, ch, tk)),
        grows(w.ls, filled(new, w2, ch, tk).ls),
        chals_told(new, filled(new, w2, ch, tk), ch, b2),
        recs_told(new, filled(new, w2, ch, tk)),
        id_places_apart(tk, w2.ls.len() as int, b2),
        forall|d: ConnId| #[trigger] w2.who.contains_key(d) ==> conn_ids(new.hist, tk, w2.who[d], draws_of(new.slots[d].q)) && ids_differ(
            new.slots[d].q,
        ),
    ensures
        led_on(old, u, new, w, w2, (filled(new, w2, ch, tk), ch, tk), b2),
{
    reveal(led_on);
    let f = filled(new, w2, ch, tk);
    assert(f.who == w2.who && f.ls.len() == w2.ls.len());
    assert forall|j: int| 0 <= j < f.ls.len() implies (#[trigger] f.ls[j]).acts == w2.ls[j].acts && f.ls[j].tp == w2.ls[j].tp && f.ls[j].ids == given_of(tk, j) by {
        assert(f.ls[j] == fill_one(new, w2, ch, tk, j));
    }
    assert(id_places_told(new, f, tk, b2));
}

/// The connections of the table issued distinct IDs.
pub proof fn lemma_told_ids(s: SpecServer, w: World, tk: IdPlaces, b: int)
    requires
        id_places_told(s, w, tk, b),
        world_ok(s, w),
    ensures
        forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> ids_differ(s.slots[c].q),
{
    assert forall|d: ConnId| #[trigger] s.slots.contains_key(d) implies ids_differ(s.slots[d].q) by {
        assert(s.slots.dom().contains(d));
        assert(w.who.dom().contains(d));
        assert(w.who.contains_key(d));
    }
}

/// The connection IDs of the unit's draws.
#[verifier::spinoff_prover]
proof fn lemma_led_places(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, b2: int, at: (int, int)) -> (tk2: IdPlaces)
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        draws(u) ==> drew_at(old.hist, u, at) && b <= rank(at),
        b2 == if draws(u) { rank(at) + 1 } else { b },
        b2 <= 3 * new.hist.len(),
        id_places_told(old, w, tk, b),
        world_ok(old, w),
        world_ok(new, w2),
        carried(w, w2),
        w.ls.len() <= w2.ls.len(),
    ensures
        id_places_apart(tk2, w2.ls.len() as int, b2),
        forall|d: ConnId| #[trigger] w2.who.contains_key(d) ==> conn_ids(new.hist, tk2, w2.who[d], draws_of(new.slots[d].q)) && ids_differ(
            new.slots[d].q,
        ),
        forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).ids.submap_of(given_of(tk2, j)),
        tk2 == issued_on(old, new, w, w2, tk, id_offs(old, u, new, at).1),
{
    lemma_told_ids(old, w, tk, b);
    let x = lemma_unit_issued(old, u, new, at);
    assert(offs_ok(old, u, new, at, x));
    let (e, off) = id_offs(old, u, new, at);
    lemma_id_places_step(old, new, w, w2, tk, b, e, off, b2)
}

/// The same, with where each draw they sent came from.
#[verifier::spinoff_prover]
proof fn lemma_wrote_unit(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, at: (int, int), r: Led, xs: Seq<Rec>) -> (r2: Led)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        draws(u) ==> drew_at(old.hist, u, at) && b <= rank(at),
        b2 == if draws(u) { rank(at) + 1 } else { b },
        lives_at(old, b, r),
        slots_said(new),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> spoke_on(old.slots[c].q.h3s, new.slots[c].q.h3s),
        recs_are(old.hist, r.0.ls, xs),
    ensures
        lives_at(new, b2, r2),
        grows(r.0.ls, r2.0.ls),
        sends_new(old, new, r.0, r2.0),
        r2 == led_next(old, u, new, at, r),
        recs_are(new.hist, r2.0.ls, recs_next(old, u, new, r.0, r2.0, xs)),
{
    let (w2, r2) = lemma_led_unit(old, u, new, b, b2, at, r, xs);
    lemma_led_drawn(old, u, new, b, b2, r, w2, r2);
    r2
}

proof fn lemma_led_drawn(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, r: Led, w2: World, r2: Led)
    requires
        unit_turn(old, u),
        slots_said(new),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit ==> b2 <= 3 * old.hist.len(),
        lives_at(old, b, r),
        led_on(old, u, new, r.0, w2, r2, b2),
    ensures
        lives_at(new, b2, r2),
        grows(r.0.ls, r2.0.ls),
        sends_new(old, new, r.0, r2.0),
{
    lemma_drawn_part(old, u, new, b, b2, r, w2, r2);
    lemma_chals_part(old, u, new, b, b2, r, w2, r2);
    lemma_id_places_part(old, u, new, b, b2, r, w2, r2);
    lemma_led_lives(old, u, new, r.0, w2, r2, b2);
}

/// `lives_at` from its parts.
proof fn lemma_led_lives(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, r2: Led, b2: int)
    requires
        led_on(old, u, new, w, w2, r2, b2),
        slots_said(new),
        slots_drawn(new),
        all_drawn(new.hist, r2.0.ls),
        all_challenged(new.hist, r2.0.ls),
        forall|j: int| 0 <= j < r2.0.ls.len() ==> ids_placed(new.hist, #[trigger] r2.0.ls[j]),
    ensures
        lives_at(new, b2, r2),
        grows(w.ls, r2.0.ls),
        sends_new(old, new, w, r2.0),
{
    reveal(led_on);
}

#[verifier::spinoff_prover]
proof fn lemma_drawn_part(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, r: Led, w2: World, r2: Led)
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit ==> b2 <= 3 * old.hist.len(),
        lives_at(old, b, r),
        led_on(old, u, new, r.0, w2, r2, b2),
    ensures
        slots_drawn(new),
        all_drawn(new.hist, r2.0.ls),
{
    reveal(led_on);
    lemma_slots_drawn(old, u, new);
    lemma_led_ids(old, u, new, r.0, w2, r2.0);
}

proof fn lemma_chals_part(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, r: Led, w2: World, r2: Led)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit ==> b2 <= 3 * old.hist.len(),
        lives_at(old, b, r),
        led_on(old, u, new, r.0, w2, r2, b2),
    ensures
        all_challenged(new.hist, r2.0.ls),
{
    reveal(led_on);
    lemma_unit_challenged(old, u, new, r.0, w2, r2.0, r2.1, b2);
}

#[verifier::spinoff_prover]
proof fn lemma_id_places_part(old: SpecServer, u: Unit, new: SpecServer, b: int, b2: int, r: Led, w2: World, r2: Led)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit ==> b2 <= 3 * old.hist.len(),
        lives_at(old, b, r),
        led_on(old, u, new, r.0, w2, r2, b2),
    ensures
        forall|j: int| 0 <= j < r2.0.ls.len() ==> ids_placed(new.hist, #[trigger] r2.0.ls[j]),
{
    reveal(led_on);
    lemma_unit_id_places(old, u, new, r.0, w2, r2.0, r2.2, b2);
}

/// The connection IDs the lives sent were drawn for them.
proof fn lemma_led_ids(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        all_drawn(old.hist, w.ls),
        world_ok(old, w),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        f.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
    ensures
        all_drawn(new.hist, f.ls),
{
    lemma_unit_drawn(old, u, new, w, w2);
    lemma_drawn_all(new.hist, w2.ls, f.ls);
}

proof fn lemma_drawn_all(h: Seq<Ev>, a: Seq<Life>, b: Seq<Life>)
    requires
        all_drawn(h, a),
        a.len() == b.len(),
        forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]).acts == a[j].acts,
    ensures
        all_drawn(h, b),
{
    hide(drawn_in);
    assert forall|j: int| 0 <= j < b.len() implies drawn_in(h, #[trigger] b[j]) by {
        assert(drawn_in(h, a[j]));
        lemma_drawn_acts(h, a[j], b[j]);
    }
}

/// `drawn_in` is of a life's acts.
proof fn lemma_drawn_acts(h: Seq<Ev>, l: Life, m: Life)
    requires
        drawn_in(h, l),
        m.acts == l.acts,
    ensures
        drawn_in(h, m),
{
}

/// The lives of a run from its start.
pub proof fn lemma_wrote_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        led_at(run, units, units.len() as int),
{
    lemma_wrote_upto(h, cfg, run, units, units.len() as int);
}

/// ... and at any view of it.
pub proof fn lemma_wrote_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        led_at(run, units, k),
{
    let w0 = led_none().0;
    lemma_told_boot(run[0]);
    assert(acts_logged(run, w0.ls)) by { reveal(acts_logged) }
    lemma_conns_boot(run, w0);
    assert(led_of(run, units, 0) == led_none());
    assert(recs_are(run[0].hist, w0.ls, recs_of(run, units, 0))) by { reveal(recs_are) }
    assert(led_at(run, units, 0)) by { reveal(led_at) }
    lemma_wrote_from(h, cfg, run, units, 0, k);
}

/// What was drawn before rank `b` was drawn before the end of the history.
pub proof fn lemma_lives_late(s: SpecServer, b: int, r: Led)
    requires
        lives_at(s, b, r),
    ensures
        lives_at(s, 3 * s.hist.len() as int, r),
{
    let c = 3 * s.hist.len() as int;
    assert(chals_told(s, r.0, r.1, c)) by {
        assert(places_apart(r.1, r.0.ls.len() as int, c));
    }
    assert(id_places_told(s, r.0, r.2, c)) by {
        assert(id_places_apart(r.2, r.0.ls.len() as int, c));
    }
}

/// What `accounted` asks of the lives that the draws tell apart.
pub proof fn lemma_lives_apart(s: SpecServer, b: int, r: Led)
    requires
        lives_at(s, b, r),
    ensures
        sends_told(s, r.0),
        wrote(s, r.0),
        all_drawn(s.hist, r.0.ls),
        all_challenged(s.hist, r.0.ls),
        chals_apart(r.0.ls),
        forall|j: int| 0 <= j < r.0.ls.len() ==> ids_placed(s.hist, #[trigger] r.0.ls[j]),
        ranges_apart(r.0.ls),
{
    lemma_chals_apart(s, r.0, r.1, b);
    lemma_ranges_apart(s, r.0, r.2, b);
}

} // verus!
