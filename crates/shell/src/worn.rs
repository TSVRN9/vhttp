//! No 1-RTT key seals more packets than the confidentiality limit (RFC 9001 §6.6; master clause D4, `master::room_kept`), by the acts
//! of a life. quictls counts them under the key in use (`tx_counted`) and no call lowers that count or goes
//! back a generation (`quictls::qsg::worn`); a life's acts name the generation of each packet's key, so the tally of the acts is at most
//! the connection's count.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::h3_told::lemma_told_unit;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::sealed::{gens_from, lemma_chain_dgram, unit_gens};
#[cfg(verus_keep_ghost)]
use crate::recovered::chain_of;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[cfg(verus_keep_ghost)]
use quic::datagram::packets_len;
use quic::datagram::{PathId, SpecOutPacket};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{CidUpdate, ConnId};
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::installed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_updated;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_sealed::{gen_now, has_one_rtt, tx_counted, tx_sealed};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::last_dgram;
#[cfg(verus_keep_ghost)]
use quictls::qsg::worn::*;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// The 1-RTT packets of datagram `at` may still be sealed under their keys after `a`.
pub open spec fn wire_room(a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind is OneRtt ==> sealed(a, PacketKind::OneRtt, gens[j]) < conf_limit()
}

#[verifier::opaque]
pub open spec fn wires_kept(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, gens, .. } ==> wire_room(a.take(i), ps, gens))
}

/// The tally of the acts `a` is within connection `q`'s count.
#[verifier::opaque]
pub open spec fn spared(a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& kept_of(q)
    &&& match q.kp {
        Some(x) => sealed(a, PacketKind::OneRtt, x.gen) <= x.sent && forall|g: nat| x.gen < g ==> #[trigger] sealed(a, PacketKind::OneRtt, g) == 0,
        None => !installed(q.log, Level::OneRtt) ==> forall|g: nat| #[trigger] sealed(a, PacketKind::OneRtt, g) == 0,
    }
}

proof fn lemma_spared_on(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer)
    requires
        spared(a, q),
        worn_on(q, q2),
    ensures
        spared(a, q2),
{
    reveal(spared);
    reveal(worn_on);
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

spec fn under(ps: Seq<SpecOutPacket>, gens: Seq<nat>, g: nat) -> bool {
    exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == PacketKind::OneRtt && gens[j] == g
}

#[verifier::spinoff_prover]
proof fn lemma_sealed_push(a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    ensures
        forall|g: nat| #[trigger] sealed(a.push(Act::Sent { at, ps, gens }), PacketKind::OneRtt, g) == sealed(a, PacketKind::OneRtt, g) + (if under(
            ps, gens, g) { 1nat } else { 0 }),
{
    let b = a.push(Act::Sent { at, ps, gens });
    assert(b.drop_last() =~= a && b.last() == (Act::Sent { at, ps, gens }));
    assert forall|g: nat| #[trigger] sealed(b, PacketKind::OneRtt, g) == sealed(a, PacketKind::OneRtt, g) + (if under(ps, gens, g) { 1nat } else { 0 }) by {
        assert(b.len() == a.len() + 1);
        if under(ps, gens, g) {
            let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == PacketKind::OneRtt && gens[j] == g;
            assert(ps[j].kind == PacketKind::OneRtt && gens[j] == g);
        }
    }
}

/// One transmit of a connection whose life did `a`.
#[verifier::spinoff_prover]
proof fn lemma_one_spared(h: Seq<Ev>, a: Seq<Act>, at: int, q: SpecQuicServer, now: u64, q2: SpecQuicServer, path: PathId)
    requires
        spared(a, q),
        wires_kept(a),
        transmit_step(q, now, q2, Some(path), ev_data(h[at])),
    ensures
        ({
            let ps = last_dgram(q2).packets;
            let b = a.push(Act::Sent { at, ps, gens: gens_from(q, now, ps) });
            spared(b, q2) && wires_kept(b)
        }),
{
    let ps = last_dgram(q2).packets;
    let v = qs_updated(q, now, true);
    let gens = gens_from(q, now, ps);
    let x = Act::Sent { at, ps, gens };
    let b = a.push(x);
    lemma_worn_transmit(q, now, q2, Some(path), ev_data(h[at]));
    lemma_spared_on(h, a, q, v);
    assert(tx_counted(v, q2, ps, ev_data(h[at]))) by {
        reveal(transmit_step);
        reveal(tx_sealed);
    }
    assert(ev_data(h[at]).len() == packets_len(ps)) by {
        reveal(transmit_step);
        reveal(tx_sealed);
    }
    assert(b.drop_last() =~= a && b.last() == x);
    assert(forall|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind is OneRtt ==> gens[j] == gen_now(v.kp, PacketKind::OneRtt));
    assert(wire_room(a, ps, gens)) by {
        reveal(spared);
        assert forall|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind is OneRtt implies sealed(a, PacketKind::OneRtt, gens[j])
            < conf_limit() by {
            assert(has_one_rtt(ps));
        }
    }
    assert(wires_kept(b)) by {
        reveal(wires_kept);
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> wire_room(b.take(i), ps, gens)) by {
            if i < a.len() {
                assert(b[i] == a[i] && b.take(i) =~= a.take(i));
            } else {
                assert(b.take(i) =~= a);
            }
        }
    }
    let g0 = gen_now(v.kp, PacketKind::OneRtt);
    lemma_sealed_push(a, at, ps, gens);
    assert(forall|g: nat| #[trigger] under(ps, gens, g) ==> g == g0 && has_one_rtt(ps));
    reveal(spared);
    reveal(worn_on);
}

// =====================================================================================================================
// One unit, one slot
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_dgram_worn(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        worn_on(old.slots[c].q, new.slots[c].q),
{
    lemma_worn_refl(old.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_worn_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            reveal(qs_reset_step);
            lemma_worn_h3s(old.slots[c].q, new.slots[c].q);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

proof fn lemma_call_worn(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        worn_on(a, b),
{
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_worn_h3s(a, b);
    } else if qs_retire_step(a, b) {
        lemma_worn_h3s(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        reveal(respond_step);
        lemma_worn_h3s(a, b);
    }
}

/// A unit that is no transmit, on a slot there was.
#[verifier::spinoff_prover]
proof fn lemma_slot_worn(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !(u is Transmit),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        worn_on(old.slots[c].q, new.slots[c].q),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    lemma_worn_refl(a);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_worn(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            reveal(qs_reset_step);
            lemma_worn_h3s(a, b);
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_worn_timeout(a, now, rnd.conn, b, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_worn_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_worn(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_worn_h3s(a, b);
        },
        _ => {},
    }
}

proof fn lemma_born_worn(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        kept_of(new.slots[c].q),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_worn_accept(d, 0, now, r, tp, new.slots[c].q, ev);
}

// =====================================================================================================================
// A transmit unit
// =====================================================================================================================

/// After `m` of a transmit's datagrams.
#[verifier::spinoff_prover]
proof fn lemma_chain_spared(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, xs: Seq<Act>, m: int)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        spared(a, old.slots[c].q),
        wires_kept(a),
        xs == sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), unit_gens(old, c, now, new)),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        spared(a + xs.take(m), chain_of(old, c, now, new).0[m]),
        wires_kept(a + xs.take(m)),
    decreases m,
{
    let (chain, paths) = chain_of(old, c, now, new);
    lemma_chain_is(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        let i = m - 1;
        lemma_chain_spared(h, old, c, now, new, a, xs, i);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, i));
        assert(h[n + i] == new.hist[n + i]) by {
            assert(new.hist[n + i] == h.take(new.hist.len() as int)[n + i]);
        }
        lemma_one_spared(h, a + xs.take(i), n + i, chain[i], now, chain[m], paths[i]);
        lemma_chain_dgram(old, c, now, new, chain, paths, i);
        assert(xs[i] == (Act::Sent { at: n + i, ps: last_dgram(chain[m]).packets, gens: gens_from(chain[i], now, last_dgram(chain[m]).packets) }));
        assert(a + xs.take(m) =~= (a + xs.take(i)).push(xs[i]));
    }
}

proof fn lemma_chain_is(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        sends_chain(old, c, now, new, chain_of(old, c, now, new).0, chain_of(old, c, now, new).1),
{
    let (x, y) = choose|x: Seq<SpecQuicServer>, y: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, x, y);
    let z = (x, y);
    assert(sends_chain(old, c, now, new, z.0, z.1));
}

#[verifier::spinoff_prover]
proof fn lemma_sent_spared(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, xs: Seq<Act>)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        spared(a, old.slots[c].q),
        wires_kept(a),
        xs == sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), unit_gens(old, c, now, new)),
    ensures
        spared(a + xs, new.slots[c].q),
        wires_kept(a + xs),
{
    let k = new.hist.len() - old.hist.len();
    lemma_chain_spared(h, old, c, now, new, a, xs, k);
    lemma_chain_is(old, c, now, new);
    let chain = chain_of(old, c, now, new).0;
    assert(xs.take(k) =~= xs);
    if chain[k + 1] != chain[k] {
        lemma_worn_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_spared_on(h, a + xs, chain[k], qs_updated(chain[k], now, false));
        lemma_spared_on(h, a + xs, qs_updated(chain[k], now, false), chain[k + 1]);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The lives at the view `s`.
#[verifier::opaque]
pub open spec fn spared_at(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> spared(w.ls[w.who[c]].acts, s.slots[c].q)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> wires_kept((#[trigger] w.ls[j]).acts)
}

/// Acts that send nothing move no tally.
proof fn lemma_unsent_wired(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        unsent(a, b),
        wires_kept(a),
    ensures
        wires_kept(b),
        forall|g: nat| #[trigger] sealed(b, PacketKind::OneRtt, g) == sealed(a, PacketKind::OneRtt, g),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let p = b.drop_last();
        assert(p.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < p.len() implies !(#[trigger] p[i] is Sent) by {
            assert(p[i] == b[i]);
        }
        lemma_unsent_wired(h, a, p);
        assert(!(b[b.len() - 1] is Sent));
        lemma_kept_push(h, b);
        assert forall|g: nat| #[trigger] sealed(b, PacketKind::OneRtt, g) == sealed(a, PacketKind::OneRtt, g) by {
            assert(sealed(p, PacketKind::OneRtt, g) == sealed(a, PacketKind::OneRtt, g));
        }
    }
}

/// One act more that sends nothing.
proof fn lemma_kept_push(h: Seq<Ev>, b: Seq<Act>)
    requires
        b.len() > 0 && !(b[b.len() - 1] is Sent),
        wires_kept(b.drop_last()),
    ensures
        wires_kept(b),
{
    hide(wire_room);
    reveal(wires_kept);
    let p = b.drop_last();
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> wire_room(b.take(i), ps, gens)) by {
        if i < p.len() {
            assert(b[i] == p[i] && b.take(i) =~= p.take(i));
        }
    }
}

proof fn lemma_none_wired(h: Seq<Ev>, q: SpecQuicServer)
    requires
        kept_of(q),
    ensures
        spared(Seq::empty(), q),
        wires_kept(Seq::empty()),
{
    reveal(spared);
    reveal(wires_kept);
}

/// A unit that is no transmit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_spared(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, old, u, new, w, w2),
        !(u is Transmit),
        spared_at(old, w),
    ensures
        spared_at(new, w2),
{
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2) && who_kept(w, w2)) by {
        reveal(unit_at);
    }
    reveal(spared_at);
    assert forall|j: int| 0 <= j < w2.ls.len() implies wires_kept((#[trigger] w2.ls[j]).acts) by {
        let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
        lemma_unit_grew(h, old, u, new, w, w2, j);
        assert(wires_kept(a)) by {
            reveal(wires_kept);
        }
        lemma_unsent_wired(h, a, w2.ls[j].acts);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies spared(w2.ls[w2.who[c]].acts, new.slots[c].q) by {
        lemma_who_spared(h, old, u, new, w, w2, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_who_spared(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        !(u is Transmit),
        spared_at(old, w),
        w2.who.contains_key(c),
    ensures
        spared(w2.ls[w2.who[c]].acts, new.slots[c].q),
{
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2) && who_kept(w, w2)) by {
        reveal(unit_at);
    }
    reveal(spared_at);
    let j = w2.who[c];
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(new.slots.dom().contains(c));
    lemma_unit_grew(h, old, u, new, w, w2, j);
    if w.who.contains_key(c) {
        assert(old.slots.dom().contains(c));
        lemma_slot_worn(old, u, new, c);
        lemma_spared_on(h, w.ls[j].acts, q, q2);
        lemma_unsent_wired(h, w.ls[j].acts, w2.ls[j].acts);
    } else {
        assert(!old.slots.dom().contains(c));
        lemma_born_worn(old, u, new, c);
        lemma_none_wired(h, q2);
        lemma_unsent_wired(h, Seq::empty(), w2.ls[j].acts);
    }
    reveal(spared);
}

/// A transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_loud_spared(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, v: World)
    requires
        world_ok(old, w),
        unit_ok(old, Unit::Transmit { slot: c, now }, new),
        acts_sent(old, c, now, new, w, v),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        spared_at(old, w),
    ensures
        spared_at(new, v),
{
    reveal(acts_sent);
    reveal(spared_at);
    let j = w.who[c];
    let n = old.hist.len() as int;
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n, unit_gens(old, c, now, new));
    lemma_sent_spared(h, old, c, now, new, w.ls[j].acts, xs);
    assert forall|e: ConnId| #[trigger] v.who.contains_key(e) implies spared(v.ls[v.who[e]].acts, new.slots[e].q) by {
        if e != c {
            assert(w.who.contains_key(e));
            assert(old.slots.dom().contains(e));
            assert(new.slots[e] == old.slots[e]);
        }
    }
}

/// At every view of a run.
pub proof fn lemma_worn_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        spared_at(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(spared_at);
    } else {
        let i = k - 1;
        lemma_worn_upto(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        if units[i] is Transmit {
            lemma_worn_sent(h, cfg, run, units, i);
        } else {
            lemma_quiet_spared(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_worn_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        spared_at(run[i], led_of(run, units, i).0),
        unit_at(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
    ensures
        spared_at(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    let r = led_of(run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i);
    assert(lives_at(run[i], drawn_to(run, units, i), r)) by {
        reveal(led_at);
    }
    lemma_lives_head(run[i], drawn_to(run, units, i), r);
    lemma_run_unit(h, cfg, run, units, i);
    let v = lemma_told_unit(run[i], units[i], run[i + 1], r.0);
    let w2 = led_of(run, units, i + 1).0;
    assert(w2.who == v.who && w2.ls.len() == v.ls.len() && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == v.ls[j].acts) by {
        reveal(led_next);
    }
    let (c, now) = (units[i]->Transmit_slot, units[i]->Transmit_now);
    assert(units[i] == (Unit::Transmit { slot: c, now }));
    assert(run[i].hist.is_prefix_of(run[i + 1].hist) && run[i + 1].hist.is_prefix_of(h) && world_ok(run[i], r.0) && world_ok(run[i + 1], w2) && unit_ok(run[i], units[i], run[i + 1])) by {
        reveal(unit_at);
    }
    lemma_loud_spared(h, run[i], c, now, run[i + 1], r.0, v);
    reveal(spared_at);
}

} // verus!
