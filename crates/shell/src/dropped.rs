//! Clause E5 of the master statement (docs/master-theorem.md), its second half: a connection that has ended is dropped
//! (`ended` has the first: only one that ended is, and why it ended). RFC 9000 §10.2: once its closing or draining period
//! ends, an endpoint discards all connection state.
//! - `left_rank`: what is left to free of a connection, and one more until its shell has retired it.
//! - `left_kept`: no step of the server raises it (`quictls::ended::lemma_left`), and an ended connection stays ended.
//! - `pump_less`: a turn that pumps the connection lowers it, or drops its slot.
//! - `ended_dropped`, over the whole run (`Server::turn` ensures it): an ended connection waits in the backlog
//!   (`units_inv`), so it is pumped every `2 * MAX_CONNS` turns that did their work (`fair::backlog_served`), and its
//!   slot goes within `drop_turns`.
//! The bound counts as `fair`'s do: the turns that did their work (`worked`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fair::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::units_inv;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::work_due;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_inv;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{conn_ended, qs_inv, qs_reset_step};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_count_step, qs_poll_cids_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::respond_step;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units_g::tail_view::{tail_chain, tail_done};
#[cfg(verus_keep_ghost)]  // a spec type: erased in a plain build
use quic::route::SpecTable;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_ensures::{qs_left_kept, qs_swept};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::pump_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{tp_told, v_tls_going};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use quictls::ended::{lemma_left, lemma_left_idle, lemma_left_measure, lemma_left_trans};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;

verus! {

/// What is left to free of connection `q`, in units its pumps take, and one more until it is retired.
pub open spec fn left_rank(q: SpecQuicServer) -> nat {
    q.v_backlog_measure() + if q.v_conn_spec().v_closed_retired() {
        0nat
    } else {
        1nat
    }
}

/// The connection's own invariants (`QuicServerApi::lemma_wf`): with them, that it goes by the handshake's transport parameters.
#[verifier::opaque]
pub open spec fn slot_sound(q: SpecQuicServer) -> bool {
    &&& qs_inv(q) && conn_inv(q.v_conn_spec())
    &&& quictls::api_spec::qs_opens::keys_given(q) && quic::rfc_resets::tokens_held(q.v_conn_spec())
    &&& tp_told(q.v_conn_spec(), q.tls)
    &&& tls::rfc8446::rfc8446_server(q.tls.cfg, q.tls.tp, q.tls.wire)
    &&& q.v_conn_spec().v_phase_spec() is Open ==> v_tls_going(q)
}

/// What `received_ok` over the lives reads of them; a connection has these between the two passes of one `receive` as well (`quictls::api_spec::qs_second`).
#[verifier::opaque]
pub open spec fn slot_fit(q: SpecQuicServer) -> bool {
    qs_inv(q) && conn_inv(q.v_conn_spec()) && quictls::api_spec::qs_opens::keys_given(q)
}

pub proof fn lemma_sound_fit(q: SpecQuicServer)
    requires
        slot_sound(q),
    ensures
        slot_fit(q),
{
    reveal(slot_sound);
    reveal(slot_fit);
}

/// Each slot's connection keeps its own invariants, and the backlog ring is no longer than the slot table.
#[verifier::opaque]
pub open spec fn slots_sound(s: SpecServer) -> bool {
    &&& s.backlog.len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> slot_sound(s.slots[c].q)
}

/// Slot `c` holds a connection that has ended.
pub open spec fn ends_at(v: SpecServer, c: ConnId) -> bool {
    v.slots.contains_key(c) && conn_ended(v.slots[c].q)
}

// =====================================================================================================================
// One connection
// =====================================================================================================================

/// The shell's calls on a slot after its unit's main one, from `q0` to `q`: nothing more to free, and a connection that had ended
/// is retired and swept.
#[verifier::opaque]
pub open spec fn tail_left(q0: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& qs_left_kept(q0, q)
    &&& conn_ended(q0) ==> q.v_conn_spec().v_closed_retired() && qs_swept(q)
    &&& q0.v_conn_spec().v_phase_spec() is Closed ==> !q.v_conn_spec().v_td_pending()
}

/// Closed teardown: a retired Closed connection of which loss recovery holds nothing: the next pump drops it.
pub open spec fn swept_out(q: SpecQuicServer) -> bool {
    &&& q.v_conn_spec().v_phase_spec() is Closed
    &&& q.v_conn_spec().v_closed_retired()
    &&& quic::conn::v_rec_measure(q.v_conn_spec()) == 0
}

/// What a pump leaves of a Closed connection: retired, and no 1-RTT record outside its teardown.
pub open spec fn retired_left(q: SpecQuicServer) -> bool {
    &&& q.v_conn_spec().v_phase_spec() is Closed
    &&& q.v_conn_spec().v_closed_retired()
    &&& !quic::conn::v_rec_left(q.v_conn_spec())
}

/// A turn that pumped `c`, if `c` was Closed: its slot is gone, or it was not `swept_out` and now is. So the second pump
/// at the latest drops a Closed slot.
pub open spec fn pump_quick(a: SpecServer, b: SpecServer, c: ConnId) -> bool {
    a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && b.slots.contains_key(c) ==> !swept_out(
        a.slots[c].q,
    ) && swept_out(b.slots[c].q)
}

/// No call of the shell's on a connection arms a redraw or moves its wait (the CID poll, a retire, a count, a response).
pub proof fn lemma_chain_calm(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId, t: u64, i: int)
    requires
        tail_chain(names, qs, ts, c),
        0 <= i < qs.len(),
        crate::wake::redraw_calm(qs[0], t),
    ensures
        crate::wake::redraw_calm(qs[i], t),
    decreases i,
{
    if i > 0 {
        lemma_chain_calm(names, qs, ts, c, t, i - 1);
        assert(route_by_poll(qs[i - 1], qs[i - 1 + 1], c, ts[i - 1], ts[i - 1 + 1]));
        lemma_call_calm(qs[i - 1], qs[i], t);
    }
}

proof fn lemma_call_calm(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        shell_moved(a, b),
        crate::wake::redraw_calm(a, t),
    ensures
        crate::wake::redraw_calm(b, t),
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        quictls::redraw::lemma_armed_poll(a, b, out);
    } else if qs_retire_step(a, b) {
        quictls::redraw::lemma_armed_retire(a, b);
    } else if qs_count_step(a, b) {
        quictls::redraw::lemma_armed_count(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        quictls::redraw::lemma_armed_respond(a, id, resp, fin, b, ev, r);
    }
}

/// `tail_left` of the calls `qs`: no one of them leaves more, and together they retire and sweep a closed connection (`tail_done`).
pub proof fn lemma_tail_left(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId)
    requires
        tail_chain(names, qs, ts, c),
        tail_done(qs),
    ensures
        tail_left(qs[0], qs.last()),
{
    reveal(tail_left);
    reveal(tail_done);
    lemma_chain_left(names, qs, ts, c, qs.len() - 1);
    lemma_unfold_v_phase_spec(qs[0].v_conn_spec());
}

proof fn lemma_chain_left(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId, i: int)
    requires
        tail_chain(names, qs, ts, c),
        0 <= i < qs.len(),
    ensures
        qs_left_kept(qs[0], qs[i]),
    decreases i,
{
    if i == 0 {
        reveal(qs_left_kept);
    } else {
        lemma_chain_left(names, qs, ts, c, i - 1);
        assert(route_by_poll(qs[i - 1], qs[i - 1 + 1], c, ts[i - 1], ts[i - 1 + 1]));
        lemma_left(qs[i - 1], qs[i]);
        lemma_left_trans(qs[0], qs[i - 1], qs[i]);
    }
}

/// A pump of an ended connection (`q0` to `q1`), with the shell's calls after it (to `q2`), leaves less of it; or nothing
/// was left and the slot is dropped (it is `drained`).
pub proof fn lemma_pump_rank(q0: SpecQuicServer, q1: SpecQuicServer, q2: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(q0, now, r, q1, ev, prog),
        tail_left(q1, q2),
        slot_sound(q0) && slot_sound(q2),
        conn_ended(q0),
        !crate::units_g::tail_view::drained(q2),
    ensures
        conn_ended(q2),
        left_rank(q2) < left_rank(q0),
{
    reveal(slot_sound);
    reveal(tail_left);
    lemma_left(q0, q1);
    lemma_left_trans(q0, q1, q2);
    lemma_left_measure(q0, q2);
    assert(conn_ended(q1)) by {
        reveal(qs_left_kept);
    }
    if q0.v_conn_spec().v_closed_retired() {
        assert(q1.v_conn_spec().v_closed_retired()) by {
            reveal(qs_left_kept);
        }
        if q0.v_has_backlog_spec() {
            assert(q1.v_backlog_measure() < q0.v_backlog_measure()) by {
                reveal(pump_step);
            }
            lemma_left_measure(q1, q2);
        } else {
            lemma_left_idle(q0, q2);
        }
    }
}

// =====================================================================================================================
// One step of the server
// =====================================================================================================================

/// From view `a` to `b`, each connection in both: an ended one stays ended, with no more left to free.
#[verifier::opaque]
pub open spec fn left_kept(a: SpecServer, b: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] b.slots.contains_key(c) && a.slots.contains_key(c) ==> qs_left_kept(a.slots[c].q, b.slots[c].q)
}

/// No slot of `b` is new.
pub open spec fn none_new(a: SpecServer, b: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] b.slots.contains_key(c) ==> a.slots.contains_key(c)
}

/// Two steps in a row, of which the first drops no slot (`none_new(b, a)`) or the second takes none: so none is dropped and taken
/// again between.
pub proof fn lemma_left_kept_trans(a: SpecServer, b: SpecServer, c: SpecServer)
    requires
        left_kept(a, b),
        left_kept(b, c),
        a.slots == b.slots || none_new(b, c) || none_new(b, a),
    ensures
        left_kept(a, c),
{
    reveal(left_kept);
    assert forall|d: ConnId| #[trigger] c.slots.contains_key(d) && a.slots.contains_key(d) implies qs_left_kept(
        a.slots[d].q,
        c.slots[d].q,
    ) by {
        assert(b.slots.contains_key(d));
        lemma_left_trans(a.slots[d].q, b.slots[d].q, c.slots[d].q);
    }
}

pub proof fn lemma_left_kept_same(a: SpecServer, b: SpecServer)
    requires
        a.slots == b.slots,
    ensures
        left_kept(a, b),
{
    reveal(left_kept);
    reveal(qs_left_kept);
}

/// Slots moved each by one of the connection's relations.
pub proof fn lemma_left_kept_moved(a: SpecServer, b: SpecServer)
    requires
        forall|c: ConnId| a.slots.contains_key(c) && b.slots.contains_key(c) ==> #[trigger] conn_moved(
            cert_names(a.cfg),
            a.slots[c].q,
            b.slots[c].q,
        ),
    ensures
        left_kept(a, b),
{
    reveal(left_kept);
    assert forall|c: ConnId| #[trigger] b.slots.contains_key(c) && a.slots.contains_key(c) implies qs_left_kept(
        a.slots[c].q,
        b.slots[c].q,
    ) by {
        let (p, q) = (a.slots[c].q, b.slots[c].q);
        assert(conn_moved(cert_names(a.cfg), p, q));
        lemma_left(p, q);
        reveal(qs_reset_step);
        reveal(qs_left_kept);
    }
}

/// A step that pumped `c`, if `c` had ended: less of it is left, or its slot is gone.
#[verifier::opaque]
pub open spec fn pump_less(a: SpecServer, b: SpecServer, c: ConnId) -> bool {
    &&& ends_at(a, c) && b.slots.contains_key(c) ==> conn_ended(b.slots[c].q) && left_rank(b.slots[c].q) < left_rank(a.slots[c].q)
    // Closed teardown: the pump's step alone; the drain after it makes `pump_quick` of it (`lemma_quick_drained`).
    &&& a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && b.slots.contains_key(c) ==> !swept_out(
        a.slots[c].q,
    ) && retired_left(b.slots[c].q)
}

/// `pump_less` of a unit that pumped `c` to `q1` (its whole tail behind it at `b`).
pub proof fn lemma_pump_less(a: SpecServer, q1: SpecQuicServer, b: SpecServer, c: ConnId, now: u64, r: SpecRand, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(a.slots[c].q, now, r, q1, ev, prog),
        slot_sound(a.slots[c].q),
        b.slots.contains_key(c) ==> {
            let q = b.slots[c].q;
            &&& tail_left(q1, q) && slot_sound(q)
            &&& !crate::units_g::tail_view::drained(q)
        },
    ensures
        pump_less(a, b, c),
{
    reveal(pump_less);
    if ends_at(a, c) && b.slots.contains_key(c) {
        lemma_pump_rank(a.slots[c].q, q1, b.slots[c].q, now, r, ev, prog);
    }
    if a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && b.slots.contains_key(c) {
        lemma_pump_swept(a.slots[c].q, q1, b.slots[c].q, now, r, ev, prog);
    }
}

/// A pump of a Closed connection (`q0` to `q1`) with the shell's calls after it (to `q2`), which did not drop its slot.
proof fn lemma_pump_swept(q0: SpecQuicServer, q1: SpecQuicServer, q2: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(q0, now, r, q1, ev, prog),
        tail_left(q1, q2),
        slot_sound(q0) && slot_sound(q2),
        q0.v_conn_spec().v_phase_spec() is Closed,
        !crate::units_g::tail_view::drained(q2),
    ensures
        !swept_out(q0),
        retired_left(q2),
{
    reveal(slot_sound);
    reveal(tail_left);
    lemma_left(q0, q1);
    lemma_unfold_v_phase_spec(q0.v_conn_spec());
    lemma_unfold_v_phase_spec(q1.v_conn_spec());
    reveal(qs_left_kept);
    assert(!quic::conn::v_rec_left(q1.v_conn_spec())) by {
        reveal(pump_step);
    }
    if swept_out(q0) {
        quictls::ended::lemma_pumped_out(q0, q1, q2, now, r, ev, prog);
    }
}

/// One step of the run, for the connections that have ended: each stays ended with no more left of it, and waits in the
/// backlog.
#[verifier::opaque]
pub open spec fn ended_ok(a: SpecServer, b: SpecServer) -> bool {
    &&& forall|c: ConnId| #[trigger] b.slots.contains_key(c) && ends_at(a, c) ==> conn_ended(b.slots[c].q) && left_rank(
        b.slots[c].q,
    ) <= left_rank(a.slots[c].q)
    &&& queued(b)
    // Closed teardown: a slot that stays keeps a Closed connection so, and `swept_out` one so.
    &&& forall|c: ConnId| #[trigger] b.slots.contains_key(c) && a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed
        ==> b.slots[c].q.v_conn_spec().v_phase_spec() is Closed && (swept_out(a.slots[c].q) ==> swept_out(b.slots[c].q))
}

pub open spec fn queued(v: SpecServer) -> bool {
    &&& v.backlog.len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] ends_at(v, c) ==> v.backlog.contains(c)
}

/// `ended_ok` between two views of a sound server.
pub proof fn lemma_ended_ok(a: SpecServer, b: SpecServer)
    requires
        left_kept(a, b),
        units_inv(b),
        slots_sound(b),
    ensures
        ended_ok(a, b),
{
    reveal(ended_ok);
    reveal(slots_sound);
    reveal(work_due);
    assert forall|c: ConnId| #[trigger] b.slots.contains_key(c) && ends_at(a, c) implies conn_ended(b.slots[c].q) && left_rank(
        b.slots[c].q,
    ) <= left_rank(a.slots[c].q) by {
        lemma_rank_kept(a, b, c);
    }
    assert forall|c: ConnId| #[trigger] b.slots.contains_key(c) && a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed implies b.slots[c].q.v_conn_spec().v_phase_spec() is Closed && (swept_out(a.slots[c].q) ==> swept_out(b.slots[c].q)) by {
        lemma_closed_kept(a, b, c);
    }
}

/// A turn's first half, then `pump_quick` of the rest.
pub proof fn lemma_pump_quick_before(a: SpecServer, b: SpecServer, z: SpecServer, c: ConnId)
    requires
        half_left(a, b),
        pump_quick(b, z, c),
    ensures
        pump_quick(a, z, c),
{
    reveal(half_left);
    if a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && z.slots.contains_key(c) {
        assert(b.slots.contains_key(c));
        lemma_closed_kept(a, b, c);
    }
}

/// The pump's step `vt` to `v3`, then the drain of the slot's records (to `vm`) and the transmit (to `v4`).
pub proof fn lemma_quick_drained(vt: SpecServer, v3: SpecServer, vm: SpecServer, v4: SpecServer, c: ConnId)
    requires
        pump_less(vt, v3, c),
        left_kept(v3, vm) && none_new(v3, vm) && slots_sound(vm),
        vm.slots.contains_key(c) ==> !quic::conn::v_has_records(vm.slots[c].q.v_conn_spec()),
        left_kept(vm, v4) && none_new(vm, v4) && slots_sound(v4),
    ensures
        pump_quick(vt, v4, c),
{
    if vt.slots.contains_key(c) && vt.slots[c].q.v_conn_spec().v_phase_spec() is Closed && v4.slots.contains_key(c) {
        assert(vm.slots.contains_key(c));
        assert(v3.slots.contains_key(c));
        reveal(pump_less);
        lemma_closed_kept(v3, vm, c);
        let q = vm.slots[c].q;
        assert(slot_sound(q)) by {
            reveal(slots_sound);
        }
        assert(swept_out(q)) by {
            reveal(slot_sound);
            reveal(quic::conn::conn_left_ok);
        }
        lemma_closed_kept(vm, v4, c);
    }
}

/// A Closed connection stays so from `a` to `b`, `swept_out` if it was, and with the 1-RTT records moved if they were.
proof fn lemma_closed_kept(a: SpecServer, b: SpecServer, c: ConnId)
    requires
        left_kept(a, b),
        a.slots.contains_key(c) && b.slots.contains_key(c),
        a.slots[c].q.v_conn_spec().v_phase_spec() is Closed,
    ensures
        b.slots[c].q.v_conn_spec().v_phase_spec() is Closed,
        swept_out(a.slots[c].q) ==> swept_out(b.slots[c].q),
        retired_left(a.slots[c].q) ==> retired_left(b.slots[c].q),
{
    reveal(left_kept);
    reveal(qs_left_kept);
}

proof fn lemma_rank_kept(a: SpecServer, b: SpecServer, c: ConnId)
    requires
        left_kept(a, b),
        slots_sound(b),
        ends_at(a, c),
        b.slots.contains_key(c),
    ensures
        conn_ended(b.slots[c].q),
        left_rank(b.slots[c].q) <= left_rank(a.slots[c].q),
{
    reveal(left_kept);
    reveal(slots_sound);
    reveal(slot_sound);
    let (p, q) = (a.slots[c].q, b.slots[c].q);
    assert(slot_sound(q));
    lemma_left_measure(p, q);
    reveal(qs_left_kept);
}

/// A pump's step, then one that adds no slot.
pub proof fn lemma_pump_less_then(a: SpecServer, b: SpecServer, z: SpecServer, c: ConnId)
    requires
        pump_less(a, b, c),
        left_kept(b, z),
        none_new(b, z),
        slots_sound(z),
    ensures
        pump_less(a, z, c),
{
    reveal(pump_less);
    if ends_at(a, c) && z.slots.contains_key(c) {
        assert(b.slots.contains_key(c));
        lemma_rank_kept(b, z, c);
    }
    if a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && z.slots.contains_key(c) {
        assert(b.slots.contains_key(c));
        lemma_closed_kept(b, z, c);
    }
}

/// A turn's first half, from `a` to `b`, for the connections that have ended: it drops no slot, and leaves no more of any.
#[verifier::opaque]
pub open spec fn half_left(a: SpecServer, b: SpecServer) -> bool {
    left_kept(a, b) && none_new(b, a) && slots_sound(b)
}

/// `half_left` of a unit on slot `t`, kept, and its transmit; or of nothing done.
pub proof fn lemma_half_left_on(a: SpecServer, m: SpecServer, b: SpecServer, t: Option<ConnId>, now: u64)
    requires
        told_kept(a, b),
        slots_sound(b),
        match t {
            Some(c) => units_frame(a, m, t) && m.slots.contains_key(c) && crate::units::sent_polled(m, c, now, b),
            None => a.slots == b.slots,
        },
    ensures
        half_left(a, b),
{
    reveal(told_kept);
    reveal(half_left);
    if let Some(c) = t {
        crate::units::lemma_sent_polled(m, c, now, b);
    }
    assert forall|c: ConnId| #[trigger] a.slots.contains_key(c) implies b.slots.contains_key(c) by {
        if t is Some && t != Some(c) {
            assert(m.slots.contains_key(c));
        }
    }
}

/// A turn's first half, then a pump's step.
pub proof fn lemma_pump_less_before(a: SpecServer, b: SpecServer, z: SpecServer, c: ConnId)
    requires
        half_left(a, b),
        pump_less(b, z, c),
    ensures
        pump_less(a, z, c),
{
    reveal(half_left);
    reveal(pump_less);
    if ends_at(a, c) && z.slots.contains_key(c) {
        assert(b.slots.contains_key(c));
        lemma_rank_kept(a, b, c);
    }
    if a.slots.contains_key(c) && a.slots[c].q.v_conn_spec().v_phase_spec() is Closed && z.slots.contains_key(c) {
        assert(b.slots.contains_key(c));
        lemma_closed_kept(a, b, c);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The turns that did their work within which an ended connection `q` is dropped.
pub open spec fn drop_turns(q: SpecQuicServer) -> nat {
    ((left_rank(q) + 1) * (2 * MAX_CONNS)) as nat
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// E5 over the run: a connection that has ended at view `m` loses its slot within `drop_turns` turns that did their work.
#[verifier::opaque]
pub open spec fn ended_dropped(r: Run) -> bool {
    forall|m: int, n: int, d: ConnId|
        0 <= m <= n <= r.ts.len() && #[trigger] ends_at(r.views[m], d) && #[trigger] worked(
            r.ts.subrange(m, n),
        ) >= drop_turns(r.views[m].slots[d].q) ==> exists|k: int| m < k <= n && !(#[trigger] r.views[k]).slots.contains_key(d)
}

proof fn lemma_worked_add(a: Seq<Turn>, b: Seq<Turn>)
    ensures
        worked(a + b) == worked(a) + worked(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_worked_add(a.drop_first(), b);
    }
}

proof fn lemma_worked_split(ts: Seq<Turn>, m: int, k: int, n: int)
    requires
        0 <= m <= k <= n <= ts.len(),
    ensures
        worked(ts.subrange(m, n)) == worked(ts.subrange(m, k)) + worked(ts.subrange(k, n)),
{
    assert(ts.subrange(m, n) =~= ts.subrange(m, k) + ts.subrange(k, n));
    lemma_worked_add(ts.subrange(m, k), ts.subrange(k, n));
}

/// The first stretch of `x` such turns.
proof fn lemma_worked_cut(ts: Seq<Turn>, m: int, n: int, x: nat) -> (p: int)
    requires
        0 <= m <= n <= ts.len(),
        worked(ts.subrange(m, n)) >= x,
    ensures
        m <= p <= n,
        worked(ts.subrange(m, p)) == x,
    decreases n - m,
{
    if worked(ts.subrange(m, n)) == x {
        n
    } else {
        if m == n {
            assert(ts.subrange(m, n).len() == 0);
        }
        lemma_worked_split(ts, m, n - 1, n);
        reveal_with_fuel(worked, 2);
        lemma_worked_cut(ts, m, n - 1, x)
    }
}

/// While its slot stands, an ended connection stays ended with no more left of it.
proof fn lemma_ended_along(r: Run, m: int, k: int, d: ConnId)
    requires
        run_fair(r),
        0 <= m <= k <= r.ts.len(),
        ends_at(r.views[m], d),
        forall|j: int| m < j <= k ==> (#[trigger] r.views[j]).slots.contains_key(d),
    ensures
        ends_at(r.views[k], d),
        left_rank(r.views[k].slots[d].q) <= left_rank(r.views[m].slots[d].q),
    decreases k - m,
{
    if k > m {
        lemma_ended_along(r, m, k - 1, d);
        lemma_run_ended(r, k - 1);
        reveal(ended_ok);
        assert(r.views[k].slots.contains_key(d));
    }
}

proof fn lemma_dropped(r: Run, m: int, n: int, d: ConnId)
    requires
        run_fair(r),
        queued(r.views[0]),
        backlog_served(r),
        0 <= m <= n <= r.ts.len(),
        ends_at(r.views[m], d),
        worked(r.ts.subrange(m, n)) >= drop_turns(r.views[m].slots[d].q),
    ensures
        exists|k: int| m < k <= n && !(#[trigger] r.views[k]).slots.contains_key(d),
    decreases left_rank(r.views[m].slots[d].q),
{
    let ts = r.ts;
    let x = (2 * MAX_CONNS) as nat;
    let rank = left_rank(r.views[m].slots[d].q);
    assert((rank + 1) * x == rank * x + x) by (nonlinear_arith);
    assert(rank * x >= 0) by (nonlinear_arith);
    // it is pumped within one round of the backlog
    assert(queued(r.views[m])) by {
        if m > 0 {
            lemma_run_ended(r, m - 1);
            reveal(ended_ok);
        }
    }
    let ring = r.views[m].backlog;
    assert(ring.contains(d));
    let i = choose|i: int| 0 <= i < ring.len() && ring[i] == d;
    assert(waits(ring, d, i));
    let p = lemma_worked_cut(ts, m, n, x);
    let k = choose|k: int| m <= k < p && (#[trigger] r.ts[k]).pumped == Some(d);
    assert(m <= k < p && r.ts[k].pumped == Some(d)) by {
        reveal(backlog_served);
        assert(worked(ts.subrange(m, p)) >= 2 * i + 2);
    }
    if forall|j: int| m < j <= k + 1 ==> (#[trigger] r.views[j]).slots.contains_key(d) {
        lemma_ended_along(r, m, k, d);
        assert(r.views[k + 1].slots.contains_key(d));
        lemma_run_pumped(r, k, d);
        reveal(pump_less);
        let rank2 = left_rank(r.views[k + 1].slots[d].q);
        assert(rank2 < rank);
        lemma_worked_split(ts, m, p, n);
        lemma_worked_split(ts, k + 1, p, n);
        assert((rank2 + 1) * x <= rank * x) by (nonlinear_arith)
            requires
                rank2 + 1 <= rank,
        ;
        lemma_dropped(r, k + 1, n, d);
    }
}

/// E5's second half over a run from boot.
pub proof fn theorem_ended_dropped(r: Run)
    requires
        run_fair(r),
        queued(r.views[0]),
        backlog_served(r),
    ensures
        ended_dropped(r),
{
    reveal(ended_dropped);
    assert forall|m: int, n: int, d: ConnId|
        0 <= m <= n <= r.ts.len() && #[trigger] ends_at(r.views[m], d) && #[trigger] worked(
            r.ts.subrange(m, n),
        ) >= drop_turns(r.views[m].slots[d].q) implies exists|k: int| m < k <= n && !(#[trigger] r.views[k]).slots.contains_key(d) by {
        lemma_dropped(r, m, n, d);
    }
}

} // verus!
