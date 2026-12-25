//! The 1-RTT keys over a run of the server (RFC 9001 §5.5, §6): `keys_ok`, a conjunct of `server_ok_run`, and that every
//! step keeps it.
#![allow(unused_imports)]  // spec and proof code only: erased in a plain build
use vstd::prelude::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::compose::{slots_moved, step_ok};
use quic::route::ConnId;
use quictls::api::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_rest::{named_ok, rest_ok};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::accepted_ok;
use quic::datagram::PathId;
use quic::tp::TransportParams;
use quic::h3s_event::AppEvent;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// The 1-RTT keys over the run. Between two views of a connection its record only grows: the log of packets taken and of
/// TLS's calls and keys, the datagrams sent, and the packets opened and sealed under each key phase (`key_moved`), whose
/// number never falls. A key phase starts at the one install of the connection's life, from TLS's 1-RTT secrets
/// (`kp_installed`): keys once forgotten never come back.
/// Every packet of the log came to the connection, and none came late under old keys (`rest_ok`).
/// Every view's record is in order (`kp_inv`, §6.4), so the order holds over the connection's whole life.
#[verifier::opaque]
pub open spec fn keys_ok(run: Seq<SpecServer>) -> bool {
    &&& forall|i: int| 0 <= i < run.len() ==> #[trigger] slots_installed(run[i])
    &&& forall|i: int| #![trigger run[i], run[i + 1]] 0 <= i < run.len() - 1 ==> slots_grown(run[i], run[i + 1])
}

/// Every key phase held at `s` was installed, and the packets of every log are as `rest_ok` says.
pub open spec fn slots_installed(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> kp_rested(s.slots[c].q)
}

pub open spec fn kp_rested(q: SpecQuicServer) -> bool {
    kp_installed(q) && rest_ok(q) && named_ok(q)
}

/// One step of a connection.
pub open spec fn rested_on(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    kp_rested(a) ==> key_moved(a, b) && kp_rested(b)
}

/// What `keys_ok` says of a view.
pub proof fn lemma_rested_at(run: Seq<SpecServer>, k: int)
    requires
        keys_ok(run),
        0 <= k < run.len(),
    ensures
        slots_installed(run[k]),
{
    reveal(keys_ok);
}

/// From `a` to `b` each connection's record only grows.
pub open spec fn slots_grown(a: SpecServer, b: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] a.slots.contains_key(c) && b.slots.contains_key(c) ==> key_moved(a.slots[c].q, b.slots[c].q)
}

/// One more view.
proof fn lemma_keys_push(run: Seq<SpecServer>, new: SpecServer)
    requires
        run.len() > 0,
        keys_ok(run),
        slots_installed(new),
        slots_grown(run.last(), new),
    ensures
        keys_ok(run.push(new)),
{
    hide(slots_installed);
    hide(slots_grown);
    reveal(keys_ok);
    let r2 = run.push(new);
    assert forall|i: int| 0 <= i < r2.len() implies #[trigger] slots_installed(r2[i]) by {
        if i < run.len() {
            assert(r2[i] == run[i]);
        }
    }
    assert forall|i: int| #![trigger r2[i], r2[i + 1]] 0 <= i < r2.len() - 1 implies slots_grown(r2[i], r2[i + 1]) by {
        assert(r2[i] == run[i]);
        if i + 1 < run.len() {
            assert(r2[i + 1] == run[i + 1]);
        }
    }
}

/// A connection no step moved.
proof fn lemma_same_keys(a: SpecQuicServer)
    ensures
        key_moved(a, a),
{
    quictls::api_spec::qs_held::lemma_ext_refl(a.log);
}

/// `keys_ok` past a step that moves no slot.
pub proof fn lemma_keys_same(run: Seq<SpecServer>, new: SpecServer)
    requires
        run.len() > 0,
        keys_ok(run),
        new.slots == run.last().slots,
    ensures
        keys_ok(run.push(new)),
{
    let old = run.last();
    assert(slots_installed(old)) by {
        reveal(keys_ok);
    }
    assert forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) implies key_moved(
        old.slots[c].q, new.slots[c].q) by {
        lemma_same_keys(old.slots[c].q);
    }
    lemma_keys_push(run, new);
}

/// No connection, no key: `keys_ok` where the run starts.
pub proof fn lemma_keys_boot(s0: SpecServer)
    requires
        s0.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        keys_ok(seq![s0]),
{
    reveal(keys_ok);
}

/// A connection moved by one of its relations (`lemma_rest_step`).
#[verifier::spinoff_prover]
proof fn lemma_moved_rest(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        quictls::api::rest_carried(a, b),
{
    quictls::api::lemma_rest_step(a, b);
}

/// A connection moved by one of its relations (`lemma_key_step`).
#[verifier::spinoff_prover]
proof fn lemma_moved_kp(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        key_carried(a, b),
{
    lemma_same_keys(a);
    quictls::api::lemma_key_step(a, b);
}

proof fn lemma_moved_keys(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        rested_on(a, b),
{
    lemma_moved_kp(names, a, b);
    lemma_moved_rest(names, a, b);
}

/// A slot a unit creates (`dispatch_ok`'s NewInitial: `accepted_ok`).
proof fn lemma_new_slot_keys(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        kp_rested(new.slots[c].q),
{
    let q = new.slots[c].q;
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>| #[trigger]
        accepted_ok(d, path, now, r, tp, Some(q), ev) implies kp_rested(q) by {
        quictls::api::lemma_accept_installed(d, path, now, r, tp, q, ev);
        quictls::api::lemma_accept_rest(d, path, now, r, tp, q, ev);
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// Every connection a step moves (`slots_moved`).
#[verifier::spinoff_prover]
proof fn lemma_slots_carried(old: SpecServer, new: SpecServer)
    requires
        slots_moved(old, new),
    ensures
        forall|c: ConnId| old.slots.contains_key(c) && #[trigger] new.slots.contains_key(c) ==> rested_on(old.slots[c].q,
            new.slots[c].q),
{
    hide(conn_moved);
    let names = cert_names(old.cfg);
    assert forall|c: ConnId| old.slots.contains_key(c) && #[trigger] new.slots.contains_key(c) implies rested_on(
        old.slots[c].q, new.slots[c].q) by {
        assert(conn_moved(names, old.slots[c].q, new.slots[c].q));
        lemma_moved_keys(names, old.slots[c].q, new.slots[c].q);
    }
}

/// One step appended to a run meeting `keys_ok` meets it.
pub proof fn lemma_run_push_keys(run: Seq<SpecServer>, u: Unit, new: SpecServer)
    requires
        run.len() > 0,
        keys_ok(run),
        step_ok(run.last(), u, new),
    ensures
        keys_ok(run.push(new)),
{
    hide(unit_ok);
    let old = run.last();
    assert(slots_installed(old)) by {
        reveal(keys_ok);
    }
    lemma_slots_carried(old, new);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies kp_rested(new.slots[c].q) by {
        if !old.slots.contains_key(c) {
            lemma_new_slot_keys(old, u, new, c);
        }
    }
    lemma_keys_push(run, new);
}

} // verus!
