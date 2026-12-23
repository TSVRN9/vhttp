//! The spec-level composition at the shell (design §7.1, §9.9; SC-4, Task 23): each unit of work preserves
//! `server_ok`, the units frame the slots they do not touch, the turn's events and ticks, and T7's sum.
//!
//! `server_ok(h, cfg)` asks for a run explaining `h` (theorem.rs). A run only ties its last view's history to `h`, so
//! the server carries its run as ghost state and keeps `explained(view, run, units)`: the run explains the history
//! and ends at the current view (spike S7, finding 1). Each unit appends run steps (`lemma_run_push`):
//! - a datagram, a due timer, a backlog step, an observation: one step each;
//! - a transmit: one step per send, since `conn_ok` allows one relation per step and `sent_ok` chains up to
//!   `MAX_POLLS` `transmit_step`s (S7, finding 2). No theorem change.
//!
//! T2-T5 per connection follow from the units' frames (`units_frame`, Review Focus 2): a slot the unit does not touch
//! keeps its view, so it moved by equality; the touched slot moved by its relation (`slots_moved`).
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::qs_told;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::tp_for;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[allow(unused_imports)]
use quic::datagram::{PathId, MAX_DATAGRAM};
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::route::{ConnId, SpecRoute, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::{accepted_ok, pump_step, receive_step, respond_step, timeout_step, transmit_step};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_held_ok, h3s_next_req};
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quictls::talked::{lemma_answered_accept, lemma_answered_respond, lemma_answered_step};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::handler::spec_answer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quictls::api::{accept_kept, hs_open};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

// =====================================================================================================================
// The run, one step at a time
// =====================================================================================================================

/// The run `run` (with its units) explains `v`'s history and ends at `v`: the server's ghost invariant.
#[verifier::opaque]
pub open spec fn explained(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& run.len() > 0
    &&& run.last() == v
    &&& server_ok_run(v.hist, v.cfg, run, units)
}

/// Run `b` is `a` with more steps after it.
#[verifier::opaque]
pub open spec fn extends(a: Seq<SpecServer>, b: Seq<SpecServer>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

pub proof fn lemma_extends_push(a: Seq<SpecServer>, v: SpecServer)
    ensures
        extends(a, a),
        extends(a, a.push(v)),
{
    reveal(extends);
    assert(a.take(a.len() as int) =~= a);
    assert(a.push(v).take(a.len() as int) =~= a);
}

pub proof fn lemma_extends_trans(a: Seq<SpecServer>, b: Seq<SpecServer>, c: Seq<SpecServer>)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
    reveal(extends);
    assert(c.take(b.len() as int).take(a.len() as int) =~= c.take(a.len() as int));
}

/// Every connection present before and after a step moved by one of its relations (T2-T5's per-step clause).
pub open spec fn slots_moved(old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId|
        old.slots.contains_key(c) && new.slots.contains_key(c) ==> #[trigger] conn_moved(
            cert_names(old.cfg),
            old.slots[c].q,
            new.slots[c].q,
        )
}

/// What a run step needs of its unit: `unit_ok`, the history extended, every connection moved by a relation.
pub open spec fn step_ok(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    &&& unit_ok(old, u, new)
    &&& unit_turn(old, u)
    &&& new.hist.len() >= old.hist.len()
    &&& new.hist.take(old.hist.len() as int) == old.hist
    &&& slots_moved(old, new)
}

proof fn lemma_run_push_run(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run_ok(run.last().hist, cfg, run, units),
        step_ok(run.last(), u, new),
    ensures
        run_ok(new.hist, cfg, run.push(new), units.push(u)),
{
    let run2 = run.push(new);
    let units2 = units.push(u);
    let n = units.len() as int;
    assert forall|i: int| 0 <= i < units2.len() implies unit_ok(run2[i], #[trigger] units2[i], run2[i + 1]) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies unit_turn(run2[i], #[trigger] units2[i]) by {
        if i < n {
            assert(run2[i] == run[i] && units2[i] == units[i]);
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies (#[trigger] run2[i + 1]).hist.take(
        run2[i].hist.len() as int,
    ) == run2[i].hist by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
        }
    }
}

proof fn lemma_run_push_t2(run: Seq<SpecServer>, new: SpecServer)
    requires
        run.len() > 0,
        forall|c: ConnId| #[trigger] conn_ok(run, c),
        slots_moved(run.last(), new),
    ensures
        forall|c: ConnId| #[trigger] conn_ok(run.push(new), c),
{
    let run2 = run.push(new);
    let n = run.len() - 1;
    assert forall|c: ConnId| #[trigger] conn_ok(run2, c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert forall|i: int|
            0 <= i < run2.len() - 1 && #[trigger] run2[i].slots.contains_key(c) && run2[i + 1].slots.contains_key(
                c,
            ) implies conn_moved(cert_names(run2[i].cfg), run2[i].slots[c].q, run2[i + 1].slots[c].q) by {
            if i < n {
                assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
                assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c));
            } else {
                assert(run2[i] == run.last() && run2[i + 1] == new);
            }
        }
    }
}

/// C34: a connection moved by one of its relations keeps every answerable request held (each relation
/// states it of its result, or moves only the connection: `transmit_step`, `qs_poll_cids_step`).
pub proof fn lemma_moved_held(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
        h3s_held_ok(a.h3s),
    ensures
        h3s_held_ok(b.h3s),
{
    reveal(receive_step);
    reveal(transmit_step);
    reveal(timeout_step);
    reveal(pump_step);
    reveal(respond_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
    reveal(quictls::api_spec::qs_kp::qs_tx_kp);
}

/// C34: a slot a unit creates is a connection `accept` returned (`dispatch_ok`'s NewInitial), which owes nothing yet.
proof fn lemma_new_slot_held(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        h3s_held_ok(new.slots[c].q.h3s),
{
    reveal(accepted_ok);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// C34: one step appended to a run meeting `requests_ok` meets it (old slots by their relation, new ones by `accept`).
proof fn lemma_run_push_req(run: Seq<SpecServer>, u: Unit, new: SpecServer)
    requires
        run.len() > 0,
        requests_ok(run),
        step_ok(run.last(), u, new),
    ensures
        requests_ok(run.push(new)),
{
    let old = run.last();
    reveal(requests_ok);
    assert(slots_held(old));
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies h3s_held_ok(new.slots[c].q.h3s) by {
        if old.slots.contains_key(c) {
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            lemma_moved_held(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
        } else {
            lemma_new_slot_held(old, u, new, c);
        }
    }
    let run2 = run.push(new);
    assert forall|i: int| 0 <= i < run2.len() implies #[trigger] slots_held(run2[i]) by {
        if i < run.len() {
            assert(run2[i] == run[i]);
        }
    }
}

/// A connection moved by one of its relations has said on each request stream only what the bytes heard there ask for.
pub proof fn lemma_moved_answered(cfg: SpecConfig, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(cert_names(cfg), a, b),
        conn_replied(cfg, a.h3s),
    ensures
        conn_replied(cfg, b.h3s),
{
    let ans = the_answer(cfg);
    lemma_conn_replied(cfg, a.h3s);
    lemma_conn_replied(cfg, b.h3s);
    lemma_answered_step(ans, a, b);
    if request_answered(cert_names(cfg), a, b) {
        let (id, ev, r) = choose|id: u64, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(a, id, spec_answer(cert_names(cfg), a.h3s.held[id]), true, b, ev, r) && h3s_next_req(
                a.h3s,
                id,
            ) && r != Err::<(), SendError>(SendError::Busy);
        lemma_answered_respond(ans, a, id, b, ev, r);
    }
}

/// A slot a unit creates is a connection `accept` returned (`accepted`).
#[verifier::spinoff_prover]
pub proof fn lemma_new_slot_accepted(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (r: (
    Seq<u8>,
    u64,
    SpecRand,
    quic::tp::TransportParams,
    Seq<AppEvent>,
))
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        accepted_ok(r.0, 0, r.1, r.2, r.3, Some(new.slots[c].q), r.4),
        u matches Unit::Datagram { d, now, rnd, .. } && d == r.0 && now == r.1 && r.2 == rand_keyed(rnd, old.cfg.reset_key),
        new.last_now == old.last_now,
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(accepted(old, d, from, now, rnd, new));
            let kr = rand_keyed(rnd, old.cfg.reset_key);
            let (c1, tp, ev) = choose|c1: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(c1) && !old.slots.contains_key(c1) && #[trigger] accepted_ok(
                    d,
                    0,
                    now,
                    kr,
                    tp,
                    Some(new.slots[c1].q),
                    ev,
                ) && units_frame(old, new, Some(c1));
            assert(c == c1);
            (d, now, kr, tp, ev)
        },
        _ => arbitrary(),
    }
}

/// A slot a unit creates is a connection `accept` returned, which has said nothing but h3's own answers.
proof fn lemma_new_slot_answered(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        conn_replied(new.cfg, new.slots[c].q.h3s),
{
    lemma_conn_replied(new.cfg, new.slots[c].q.h3s);
    let (d, now, rnd, tp, ev) = lemma_new_slot_accepted(old, u, new, c);
    lemma_answered_accept(the_answer(new.cfg), d, 0, now, rnd, tp, new.slots[c].q, ev);
}

/// One step appended to a run meeting `answers_ok` meets it (old slots by their relation, new ones by `accept`).
proof fn lemma_run_push_ans(run: Seq<SpecServer>, u: Unit, new: SpecServer)
    requires
        run.len() > 0,
        answers_ok(run),
        requests_ok(run),
        step_ok(run.last(), u, new),
        new.cfg == run.last().cfg,
    ensures
        answers_ok(run.push(new)),
{
    let old = run.last();
    reveal(answers_ok);
    reveal(requests_ok);
    assert(slots_answered(old));
    assert(slots_held(old));
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies conn_replied(
        new.cfg,
        new.slots[c].q.h3s,
    ) && conn_own_ok(new.slots[c].q.h3s) by {
        if old.slots.contains_key(c) {
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            lemma_moved_answered(old.cfg, old.slots[c].q, new.slots[c].q);
            lemma_moved_held(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
        } else {
            lemma_new_slot_answered(old, u, new, c);
            lemma_new_slot_held(old, u, new, c);
        }
        lemma_conn_own(new.cfg, new.slots[c].q.h3s);
    }
    let run2 = run.push(new);
    assert forall|i: int| 0 <= i < run2.len() implies #[trigger] slots_answered(run2[i]) by {
        if i < run.len() {
            assert(run2[i] == run[i]);
        }
    }
}

/// The handshake deadline of a connection moved by one of its relations is kept.
proof fn lemma_moved_at(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        accept_kept(a, b),
{
    quictls::api::lemma_accept_kept(a, b);
}

/// The handshake deadline: one step appended to a run meeting `handshakes_ok` meets it (old slots by their relation,
/// new ones by `accept`; the timer's step by `lemma_hs_timeout`).
proof fn lemma_run_push_hs(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        handshakes_ok(run, units),
        step_ok(run.last(), u, new),
    ensures
        handshakes_ok(run.push(new), units.push(u)),
{
    let old = run.last();
    if slots_at(old) {
        assert(new.cfg == old.cfg);
        assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies slot_at(new.cfg.reset_key, new.slots[c]) by {
            if old.slots.contains_key(c) {
                assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
                lemma_moved_at(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
                lemma_started_kept(old, u, new, c);
                assert(slot_at(old.cfg.reset_key, old.slots[c]));
            } else {
                lemma_new_slot_at(old, u, new, c);
            }
        }
        if let Unit::Timer { now, rnd } = u {
            assert forall|c: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q,
                    now,
                    rnd.conn,
                    new.slots[c].q,
                    ev,
                ) && hs_open(old.slots[c].q) && now >= hs_deadline(old.slots[c].started) implies !(
            new.slots[c].q.v_conn_spec().v_phase_spec() is Open) by {
                assert(slot_at(old.cfg.reset_key, old.slots[c]));
                quictls::api::lemma_hs_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
            }
        }
    }
    lemma_handshakes_push(run, units, u, new);
}

/// No unit moves a slot's accept time.
proof fn lemma_started_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].started == old.slots[c].started,
{
}

/// A slot a unit creates has the deadline of its accept time (`dispatch_ok`'s NewInitial).
proof fn lemma_new_slot_at(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        slot_at(old.cfg.reset_key, new.slots[c]),
{
    quictls::api::lemma_accept_kept(new.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            if route_spec(old.route, d) is NewInitial && old.cfg.reset_key.len() == 16 {
                lemma_rand_keyed(rnd, old.cfg.reset_key);
            }
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// One step appended to a run meeting T1-T6 gives a run meeting T1-T6 (each conjunct by its own lemma).
pub proof fn lemma_run_push(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        server_ok_run(run.last().hist, cfg, run, units),
        step_ok(run.last(), u, new),
    ensures
        server_ok_run(new.hist, cfg, run.push(new), units.push(u)),
{
    lemma_run_push_run(cfg, run, units, u, new);
    lemma_server_ok_t1_t6(new.hist, cfg, run.push(new), units.push(u));
    lemma_run_push_t2(run, new);
    lemma_run_push_req(run, u, new);
    lemma_run_push_ans(run, u, new);
    lemma_run_push_hs(run, units, u, new);
    assert(slots_held(new) && slots_held(run.last())) by {
        reveal(requests_ok);
        assert(run.push(new)[units.len() as int + 1] == new);
        assert(slots_held(run.push(new)[units.len() as int + 1]));
        assert(slots_held(run[units.len() as int]));
    }
    crate::reads::lemma_run_push_reads(run, units, u, new);
    crate::said::lemma_wire_ok(run.push(new), units.push(u));
    crate::goaway::lemma_goaways_ok(run.push(new), units.push(u));
    lemma_resets_known(new.hist, cfg, run.push(new), units.push(u));
}

/// No unit moves the configuration.
proof fn lemma_run_cfg(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
    ensures
        run[i].cfg == cfg,
    decreases i,
{
    if i > 0 {
        lemma_run_cfg(h, cfg, run, units, i - 1);
        assert(unit_ok(run[i - 1], units[i - 1], run[i - 1 + 1]));
        let _ = lemma_units_frame(run[i - 1], units[i - 1], run[i]);
    }
}

/// `resets_known` of a run: every slot at every view makes its tokens with the one key (`handshakes_ok`).
proof fn lemma_resets_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
        handshakes_ok(run, units),
    ensures
        resets_known(run, units),
{
    reveal(resets_known);
    reveal(handshakes_ok);
    assert forall|i: int, j: int, c: ConnId, k: int|
        #![trigger run[i].slots.contains_key(c), reset_unit(run, units, j, k)]
        0 <= i <= j < units.len() && run[i].slots.contains_key(c) implies (reset_unit(run, units, j, k) matches Some(
        (d, a),
    ) ==> issued_tail(run[i].slots[c].q, d, a, k)) by {
        lemma_run_cfg(h, cfg, run, units, i);
        lemma_run_cfg(h, cfg, run, units, j);
        assert(slots_at(run[i]));
        if let Unit::Datagram { d, rnd, .. } = units[j] {
            theorem_reset_known(run[i].slots[c].q, cfg.reset_key, d, rnd.tls, k);
        }
    }
    assert forall|i: int, c: ConnId| 0 <= i < run.len() && #[trigger] run[i].slots.contains_key(c) implies tokens_sent(
        run[i].slots[c].q,
        run[i].cfg.reset_key,
    ) by {
        assert(slots_at(run[i]));
        lemma_tokens_sent(run[i].slots[c].q, run[i].cfg.reset_key);
    }
    assert forall|j: int| #![trigger units[j]] 0 <= j < units.len() implies (units[j] matches Unit::Datagram { rnd, .. }
        ==> bits_drawn(run[j].hist, rnd)) by {
        assert(unit_ok(run[j], units[j], run[j + 1]));
        if let Unit::Datagram { rnd, .. } = units[j] {
            lemma_reset_drawn(run[j].hist, rnd);
        }
    }
}

/// A step keeps what a stopping server told its clients (`told_kept`), slot by slot: each connection moved by a relation
/// (`quictls::api::lemma_told`), and no slot is new (`admitted_ok`).
proof fn lemma_step_told(old: SpecServer, u: Unit, new: SpecServer)
    requires
        step_ok(old, u, new),
    ensures
        told_kept(old, new),
{
    reveal(told_kept);
    lemma_units_frame(old, u, new);
    if old.stop {
        assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies {
            &&& old.slots.contains_key(c)
            &&& qs_told(old.slots[c].q) ==> qs_told(new.slots[c].q)
            &&& !conn_open(old.slots[c].q) ==> !conn_open(new.slots[c].q)
        } by {
            assert(old.slots.contains_key(c));
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            quictls::api::lemma_told(old.slots[c].q, new.slots[c].q);
        }
    }
}

pub proof fn lemma_told_trans(a: SpecServer, b: SpecServer, c: SpecServer)
    requires
        told_kept(a, b),
        told_kept(b, c),
    ensures
        told_kept(a, c),
{
    reveal(told_kept);
}

pub proof fn lemma_told_refl(a: SpecServer)
    ensures
        told_kept(a, a),
{
    reveal(told_kept);
}

/// `explained` after one step.
pub proof fn lemma_explained_push(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        explained(v, run, units),
        step_ok(v, u, new),
        new.cfg == v.cfg,
    ensures
        explained(new, run.push(new), units.push(u)),
        told_kept(v, new),
{
    reveal(explained);
    lemma_step_told(v, u, new);
    lemma_run_push(v.cfg, run, units, u, new);
}

/// A run explaining the view gives `server_ok` (the theorem's statement).
pub proof fn lemma_explained_server_ok(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
    ensures
        server_ok(v.hist, v.cfg),
{
    reveal(explained);
    reveal_server_ok(v.hist, v.cfg);
    assert(server_ok_run(v.hist, v.cfg, run, units));
}

/// A run explaining the view holds every request h3 lets the application answer (`requests_ok`).
pub proof fn lemma_explained_held(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
    ensures
        slots_held(v),
{
    reveal(explained);
    reveal(requests_ok);
    assert(slots_held(run[run.len() - 1]));
}

/// Boot's run: the booted view, then the DF request's result (`Server::boot`).
pub proof fn lemma_explained_boot(s0: SpecServer, e: Ev, s1: SpecServer)
    requires
        booted(s0),
        observe_ok(s0, e, s1),
    ensures
        explained(s1, seq![s0, s1], seq![Unit::Observe { e }]),
{
    reveal(explained);
    lemma_boot_run(s0.cfg, s0);
    lemma_run_observe(s0.hist, s0.cfg, seq![s0], Seq::<Unit>::empty(), e, s1);
    assert(seq![s0].push(s1) =~= seq![s0, s1]);
    assert(Seq::<Unit>::empty().push(Unit::Observe { e }) =~= seq![Unit::Observe { e }]);
}

// =====================================================================================================================
// Each unit preserves server_ok (`lemma_unit_preserves_<unit>`)
// =====================================================================================================================

/// An `Io` observation (`Unit::Observe`): the history grows by the event, no slot moves.
pub proof fn lemma_unit_preserves_observe(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, e: Ev, new: SpecServer)
    requires
        explained(v, run, units),
        observe_ok(v, e, new),
    ensures
        explained(new, run.push(new), units.push(Unit::Observe { e })),
        told_kept(v, new),
{
    reveal(explained);
    lemma_run_observe(v.hist, v.cfg, run, units, e, new);
    reveal(told_kept);
}

/// A deferred unit (SCT-R10): nothing moves.
pub proof fn lemma_unit_preserves_deferred(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, pool: Seq<u8>, new: SpecServer)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Deferred { pool }, new),
        pool_drawn(v.hist, pool),
    ensures
        explained(new, run.push(new), units.push(Unit::Deferred { pool })),
        told_kept(v, new),
        new.hist == v.hist,
{
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Deferred { pool }, new);
}

/// A datagram dropped for a starved pool (SCT-R10): its receipt recorded, nothing else moves.
pub proof fn lemma_unit_preserves_dropped(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    pool: Seq<u8>,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Dropped { d, from, now, pool }, new),
        now == v.last_now,
        clock_read(v.hist),
        pool_drawn(v.hist, pool),
    ensures
        explained(new, run.push(new), units.push(Unit::Dropped { d, from, now, pool })),
        told_kept(v, new),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, new.hist),
{
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    assert(new.hist.take(v.hist.len() + 1int) =~= v.hist.push(Ev::Recv { now, from, bytes: d }));
    lemma_explained_push(v, run, units, Unit::Dropped { d, from, now, pool }, new);
}

/// The datagram unit's history: its `Recv`, then at most one `Sent` (a Version Negotiation answer or a Retry).
pub open spec fn dispatch_hist(h0: Seq<Ev>, e: Ev, h1: Seq<Ev>) -> bool {
    &&& h1.len() == h0.len() + 1 || (h1.len() == h0.len() + 2 && h1.last() is Sent)
    &&& h1.take(h0.len() + 1int) == h0.push(e)
}

/// `dispatch_ok` extends the history and moves each connection by a relation (T2 from the units' frames: every slot
/// but the routed one is unchanged).
pub proof fn lemma_dispatch_moves(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
        slots_moved(old, new),
        dispatch_hist(old.hist, Ev::Recv { now, from, bytes: d }, new.hist),
        new.cfg == old.cfg,
{
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    assert(recv.take(old.hist.len() as int) =~= old.hist);
    if new.hist.len() > recv.len() {
        assert(new.hist.take(old.hist.len() as int) =~= new.hist.take(recv.len() as int).take(
            old.hist.len() as int,
        ));
    } else {
        assert(new.hist.take(recv.len() as int) =~= new.hist);
    }
    match route_spec(old.route, d) {
        SpecRoute::Existing(c) => {
            if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(
                        old.slots[c].q,
                        d,
                        path,
                        now,
                        rnd,
                        new.slots[c].q,
                        ev,
                    );
                assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            }
        },
        SpecRoute::Reset(c) => {
            if old.slots.contains_key(c) {
                let ev = choose|ev: Seq<AppEvent>|
                    #[trigger] qs_ensures_on_reset_candidate(
                        old.slots[c].q,
                        new.slots[c].q,
                        d.subrange(d.len() - 16, d.len() as int),
                        now,
                        Seq::empty(),
                        ev,
                    );
                assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            }
        },
        _ => {},
    }
}

pub proof fn lemma_unit_preserves_datagram(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        d.len() <= MAX_RECV,
        last_drawn(v.hist, rnd),
        dispatch_ok(v, d, from, now, rnd, new),
        admitted_ok(v, new),
        now == v.last_now,
        clock_read(v.hist),
        rnd_drawn(v.hist, rnd),
    ensures
        explained(new, run.push(new), units.push(Unit::Datagram { d, from, now, rnd })),
        told_kept(v, new),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, new.hist),
{
    let u = Unit::Datagram { d, from, now, rnd };
    lemma_dispatch_moves(v, d, from, now, rnd, new);
    assert(unit_ok(v, u, new));
    lemma_explained_push(v, run, units, u, new);
}

/// A due timer's slot step (`timeout_step`): the history unchanged.
pub proof fn lemma_unit_preserves_timer(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    now: u64,
    rnd: SpecRand,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Timer { now, rnd }, new),
        now == v.last_now,
        clock_read(v.hist),
        rnd_drawn(v.hist, rnd),
    ensures
        explained(new, run.push(new), units.push(Unit::Timer { now, rnd })),
        told_kept(v, new),
        new.hist == v.hist,
{
    let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
        v.timers.contains_key(c) && v.timers[c] <= now && v.slots.contains_key(c) && new.slots.contains_key(c)
            && #[trigger] timeout_step(v.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(
            v,
            new,
            Some(c),
        ) && new.hist == v.hist;
    assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Timer { now, rnd }, new);
}

/// One backlog step (`pump_step`): the history unchanged.
pub proof fn lemma_unit_preserves_pump(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    now: u64,
    rnd: SpecRand,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Pump { now, rnd }, new),
        now == v.last_now,
        clock_read(v.hist),
        rnd_drawn(v.hist, rnd),
    ensures
        explained(new, run.push(new), units.push(Unit::Pump { now, rnd })),
        told_kept(v, new),
        new.hist == v.hist,
{
    let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        v.backlog.contains(c) && v.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            v.slots[c].q,
            now,
            rnd,
            new.slots[c].q,
            ev,
            prog,
        ) && units_frame(v, new, Some(c)) && new.hist == v.hist;
    assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Pump { now, rnd }, new);
}

/// A stopping server's step on slot `c` (`Unit::Part`): the history unchanged, the client told or its connection ended.
pub proof fn lemma_unit_preserves_part(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    c: ConnId,
    end: bool,
    now: u64,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Part { c, end, now }, new),
        now == v.last_now,
        clock_read(v.hist),
    ensures
        explained(new, run.push(new), units.push(Unit::Part { c, end, now })),
        told_kept(v, new),
        new.hist == v.hist,
{
    assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Part { c, end, now }, new);
}

/// One of the shell's own calls on slot `c` (`Unit::Slot`): the history unchanged; the slot moved by a relation
/// (`shell_moved` is one of `conn_moved`'s) or removed.
pub proof fn lemma_unit_preserves_slot(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, new: SpecServer)
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Slot { c }, new),
    ensures
        explained(new, run.push(new), units.push(Unit::Slot { c })),
        told_kept(v, new),
        new.hist == v.hist,
{
    if new.slots.contains_key(c) {
        assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    }
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Slot { c }, new);
}

/// A unit's tail (`Units`' `slot_tail`): `vs[0]` the view after the unit's main step, each next view one
/// `Unit::Slot { c }` step.
pub open spec fn slot_tail(c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& vs.len() > 0
    &&& forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs[i], Unit::Slot { c }, vs[i + 1])
}

/// A tail's run steps, one per `Unit::Slot`, ending at its last view; the history does not move.
pub proof fn lemma_unit_preserves_tail(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, vs: Seq<SpecServer>) -> (r: (
    Seq<SpecServer>,
    Seq<Unit>,
))
    requires
        slot_tail(c, vs),
        explained(vs[0], run, units),
    ensures
        explained(vs.last(), r.0, r.1),
        extends(run, r.0),
        vs.last().hist == vs[0].hist,
        told_kept(vs[0], vs.last()),
    decreases vs.len(),
{
    if vs.len() == 1 {
        lemma_told_refl(vs[0]);
        lemma_extends_push(run, vs[0]);
        (run, units)
    } else {
        let n = vs.len() - 1;
        let ws = vs.drop_last();
        assert forall|i: int| 0 <= i < ws.len() - 1 implies #[trigger] unit_ok(ws[i], Unit::Slot { c }, ws[i + 1]) by {
            assert(unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]));
        }
        let (r0, u0) = lemma_unit_preserves_tail(run, units, c, ws);
        let i = n - 1;
        assert(0 <= i < vs.len() - 1);
        assert(unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]));
        assert(ws.last() == vs[i] && vs[i + 1] == vs.last());
        lemma_unit_preserves_slot(vs[i], r0, u0, c, vs[i + 1]);
        lemma_told_trans(vs[0], vs[i], vs[i + 1]);
        lemma_extends_push(r0, vs[n]);
        lemma_extends_trans(run, r0, r0.push(vs[n]));
        (r0.push(vs[n]), u0.push(Unit::Slot { c }))
    }
}

/// The view after the first `i` sends of `transmit` on `slot`: the slot at `chain[i]`, the history through its `i`-th
/// `Sent`; everything else as before.
pub open spec fn send_view(old: SpecServer, slot: ConnId, new: SpecServer, chain: Seq<SpecQuicServer>, i: int) -> SpecServer {
    SpecServer {
        slots: old.slots.insert(slot, SpecSlot { q: chain[i], ..old.slots[slot] }),
        hist: new.hist.take(old.hist.len() + i),
        ..old
    }
}

/// One send, as a run step of its own.
proof fn lemma_send_step(
    old: SpecServer,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    i: int,
)
    requires
        sent_ok(old, slot, now, new),
        sends_chain(old, slot, now, new, chain, paths),
        old.slots.dom().len() <= MAX_CONNS,
        now == old.last_now,
        clock_read(old.hist),
        0 <= i,
        i < new.hist.len() - old.hist.len(),
    ensures
        step_ok(
            send_view(old, slot, new, chain, i),
            Unit::Transmit { slot, now },
            send_view(old, slot, new, chain, i + 1),
        ),
{
    let a = send_view(old, slot, new, chain, i);
    let b = send_view(old, slot, new, chain, i + 1);
    assert(a.slots.dom() =~= old.slots.dom());
    assert(b.slots.dom() =~= old.slots.dom());
    assert(a.hist.len() == old.hist.len() + i);
    assert(b.hist.len() == old.hist.len() + i + 1);
    assert(b.hist.take(a.hist.len() as int) =~= a.hist);
    assert(b.hist.take(old.hist.len() as int) =~= old.hist) by {
        assert(new.hist.take(old.hist.len() as int) == old.hist);
    }
    assert(units_frame(a, b, Some(slot)));
    let c2 = seq![chain[i], chain[i + 1], chain[i + 1]];
    let p2 = seq![paths[i]];
    assert(b.hist[a.hist.len() as int] == new.hist[old.hist.len() + i]);
    assert(paths[i] == p2[0]);
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i));
    assert(a.slots[slot].addrs == old.slots[slot].addrs);
    assert(sent_at(b.hist, a.hist.len() as int, a.slots[slot], now, p2, c2, 0));
    assert(sends_chain(a, slot, now, b, c2, p2));
    assert(sent_ok(a, slot, now, b));
    assert(admitted_ok(a, b));
    assert(unit_ok(a, Unit::Transmit { slot, now }, b));
    assert(slots_moved(a, b)) by {
        assert forall|c: ConnId| a.slots.contains_key(c) && b.slots.contains_key(c) implies #[trigger] conn_moved(
            cert_names(a.cfg),
            a.slots[c].q,
            b.slots[c].q,
        ) by {
            if c == slot {
                assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i));
                let e = new.hist[old.hist.len() + i];
                assert(e matches Ev::Sent { bytes, .. } && transmit_step(
                    chain[i],
                    now,
                    chain[i + 1],
                    Some(paths[i]),
                    bytes,
                ));
            }
        }
    }
}

/// The last step: from the view after the `k` sends to `new` itself (the call that found nothing to send; the rest
/// of the slot, its timer and the size move here).
proof fn lemma_send_last(
    old: SpecServer,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
)
    requires
        sent_ok(old, slot, now, new),
        sends_chain(old, slot, now, new, chain, paths),
        admitted_ok(old, new),
        now == old.last_now,
        clock_read(old.hist),
    ensures
        step_ok(
            send_view(old, slot, new, chain, new.hist.len() - old.hist.len()),
            Unit::Transmit { slot, now },
            new,
        ),
{
    let k = new.hist.len() - old.hist.len();
    let a = send_view(old, slot, new, chain, k);
    assert(a.slots.dom() =~= old.slots.dom());
    assert(a.hist.len() == old.hist.len() + k);
    assert(a.hist =~= new.hist);
    assert(new.hist.take(a.hist.len() as int) =~= a.hist);
    assert(units_frame(a, new, Some(slot)));
    let c2 = seq![chain[k], chain[k + 1]];
    let p2 = Seq::<PathId>::empty();
    assert(sends_chain(a, slot, now, new, c2, p2));
    assert(sent_ok(a, slot, now, new));
    assert(admitted_ok(a, new));
    assert(slots_moved(a, new)) by {
        assert forall|c: ConnId| a.slots.contains_key(c) && new.slots.contains_key(c) implies #[trigger] conn_moved(
            cert_names(a.cfg),
            a.slots[c].q,
            new.slots[c].q,
        ) by {
            if c == slot && chain[k + 1] != chain[k] {
                assert(transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()));
            }
        }
    }
}

/// The run after the first `i` sends.
proof fn lemma_sends_prefix(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    i: int,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        sent_ok(v, slot, now, new),
        sends_chain(v, slot, now, new, chain, paths),
        v.slots.dom().len() <= MAX_CONNS,
        now == v.last_now,
        clock_read(v.hist),
        0 <= i <= new.hist.len() - v.hist.len(),
    ensures
        explained(send_view(v, slot, new, chain, i), r.0, r.1),
        extends(run, r.0),
        told_kept(v, send_view(v, slot, new, chain, i)),
    decreases i,
{
    if i == 0 {
        let s0 = send_view(v, slot, new, chain, 0);
        assert(s0.slots =~= v.slots);
        assert(s0.hist =~= v.hist);
        assert(s0 == v);
        lemma_told_refl(v);
        lemma_extends_push(run, v);
        (run, units)
    } else {
        let (r0, u0) = lemma_sends_prefix(v, run, units, slot, now, new, chain, paths, i - 1);
        lemma_send_step(v, slot, now, new, chain, paths, i - 1);
        let s = send_view(v, slot, new, chain, i);
        lemma_explained_push(send_view(v, slot, new, chain, i - 1), r0, u0, Unit::Transmit { slot, now }, s);
        lemma_told_trans(v, send_view(v, slot, new, chain, i - 1), s);
        lemma_extends_push(r0, s);
        lemma_extends_trans(run, r0, r0.push(s));
        (r0.push(s), u0.push(Unit::Transmit { slot, now }))
    }
}

/// The transmit unit's run steps: one per send, ending at `new` (S7 finding 2).
pub proof fn lemma_unit_preserves_transmit(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    slot: ConnId,
    now: u64,
    new: SpecServer,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        sent_ok(v, slot, now, new),
        admitted_ok(v, new),
        v.slots.dom().len() <= MAX_CONNS,
        now == v.last_now,
        clock_read(v.hist),
    ensures
        explained(new, r.0, r.1),
        extends(run, r.0),
        told_kept(v, new),
        all_sent(new.hist, v.hist.len() as int, new.hist.len() as int),
{
    let k = new.hist.len() - v.hist.len();
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(v, slot, now, new, chain, paths);
    lemma_sent_ok_all_sent(v, slot, now, new);
    let (r0, u0) = lemma_sends_prefix(v, run, units, slot, now, new, chain, paths, k);
    lemma_send_last(v, slot, now, new, chain, paths);
    lemma_explained_push(send_view(v, slot, new, chain, k), r0, u0, Unit::Transmit { slot, now }, new);
    lemma_told_trans(v, send_view(v, slot, new, chain, k), new);
    lemma_extends_push(r0, new);
    lemma_extends_trans(run, r0, r0.push(new));
    (r0.push(new), u0.push(Unit::Transmit { slot, now }))
}

// =====================================================================================================================
// The units' frame (Review Focus 2)
// =====================================================================================================================

/// A unit touching slot `s` leaves every other slot's view, `mem_len`, addresses and timer unchanged: every unit's
/// relation implies `units_frame` for some slot (an accepted connection's new slot, the routed one, the due one, the
/// pumped one, the transmitted one); an observation touches none and moves only the clock.
pub proof fn lemma_units_frame(old: SpecServer, u: Unit, new: SpecServer) -> (slot: Option<ConnId>)
    requires
        unit_ok(old, u, new),
    ensures
        // the clock and the request to stop are the things outside the slots that a unit moves, and only by recording them
        units_frame(SpecServer { stop: new.stop, last_now: new.last_now, ..old }, new, slot),
        u is Observe || units_frame(old, new, slot),
        new.stop == (old.stop || u == Unit::Observe { e: Ev::Stop }),
        forall|c: ConnId|
            slot != Some(c) && #[trigger] old.slots.contains_key(c) ==> new.slots.contains_key(c) && new.slots[c]
                == old.slots[c],
        u is Observe ==> slot is None,
{
    reveal(backlog_kept);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            match route_spec(old.route, d) {
                SpecRoute::Existing(c) => if old.slots.contains_key(c) {
                    Some(c)
                } else {
                    None
                },
                SpecRoute::NewInitial => {
                    if accepted(old, d, from, now, rnd, new) {
                        let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                            new.slots.contains_key(c) && !old.slots.contains_key(c) && tp_for(
                                tp,
                                old.cfg.params,
                                token_od(old, d, from, now),
                            ) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                                && new.slots[c].addrs == Map::empty().insert(0, from) && new.slots[c].started == now
                                && units_frame(old, new, Some(c));
                        Some(c)
                    } else {
                        None
                    }
                },
                SpecRoute::Reset(c) => if old.slots.contains_key(c) {
                    Some(c)
                } else {
                    None
                },
                _ => None,
            }
        },
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c) && old.timers[c] <= now && old.slots.contains_key(c)
                    && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q,
                    now,
                    rnd.conn,
                    new.slots[c].q,
                    ev,
                ) && units_frame(old, new, Some(c)) && new.hist == old.hist;
            Some(c)
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c)
                    && #[trigger] pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(
                    old,
                    new,
                    Some(c),
                ) && new.hist == old.hist;
            Some(c)
        },
        Unit::Transmit { slot, .. } => Some(slot),
        Unit::Observe { .. } => {
            assert(new.slots == old.slots);
            None
        },
        Unit::Slot { c } => Some(c),
        Unit::Part { c, .. } => Some(c),
        Unit::Deferred { .. } => None,
        Unit::Dropped { .. } => None,
    }
}

// =====================================================================================================================
// The turn's events (`turn_events_ok`) and bytes (T8's inputs)
// =====================================================================================================================

pub proof fn lemma_bytes_split(h: Seq<Ev>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= h.len(),
    ensures
        sent_bytes(h.subrange(a, c)) == sent_bytes(h.subrange(a, b)) + sent_bytes(h.subrange(b, c)),
        recv_bytes(h.subrange(a, c)) == recv_bytes(h.subrange(a, b)) + recv_bytes(h.subrange(b, c)),
    decreases c - b,
{
    if c == b {
        assert(h.subrange(b, c) =~= Seq::<Ev>::empty());
        assert(h.subrange(a, c) =~= h.subrange(a, b));
    } else {
        lemma_bytes_split(h, a, b, c - 1);
        assert(h.subrange(a, c).drop_last() =~= h.subrange(a, c - 1));
        assert(h.subrange(b, c).drop_last() =~= h.subrange(b, c - 1));
    }
}

/// Every event in `h[a..b]` is a `Sent`.
pub open spec fn all_sent(h: Seq<Ev>, a: int, b: int) -> bool {
    forall|i: int| a <= i < b ==> #[trigger] h[i] is Sent
}

pub proof fn lemma_all_sent_recv(h: Seq<Ev>, a: int, b: int)
    requires
        0 <= a <= b <= h.len(),
        all_sent(h, a, b),
    ensures
        recv_bytes(h.subrange(a, b)) == 0,
    decreases b - a,
{
    if b > a {
        lemma_all_sent_recv(h, a, b - 1);
        assert(h.subrange(a, b).drop_last() =~= h.subrange(a, b - 1));
        assert(h[b - 1] is Sent);
    } else {
        assert(h.subrange(a, b) =~= Seq::<Ev>::empty());
    }
}

/// `sent_ok`'s new events are all `Sent`.
pub proof fn lemma_sent_ok_all_sent(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        all_sent(new.hist, old.hist.len() as int, new.hist.len() as int),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    assert(sends_chain(old, slot, now, new, chain, paths));
    assert forall|i: int| old.hist.len() <= i < new.hist.len() implies #[trigger] new.hist[i] is Sent by {
        let j = i - old.hist.len();
        assert(0 <= j < new.hist.len() - old.hist.len());
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, j));
    }
}

/// The shape of one turn's events: a clock read, a random pool, then the unit's (at most one `Recv` first), then
/// sends.
pub open spec fn turn_shape(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64) -> bool {
    let n = h0.len() as int;
    &&& h1.len() >= n + 2
    &&& h1.take(n) == h0
    &&& h1[n] matches Ev::Clock { read, now, .. } && now == if read > last_now {
        read
    } else {
        last_now
    }
    &&& h1[n + 1] is Rand
    &&& all_sent(h1, n + 3, h1.len() as int)
    &&& h1.len() > n + 2 ==> (h1[n + 2] is Recv || h1[n + 2] is Sent)
}

pub proof fn lemma_turn_shape(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64)
    requires
        turn_shape(h0, h1, last_now),
    ensures
        turn_events_ok(h0, h1, last_now),
{
    let n = h0.len() as int;
    assert forall|i: int, j: int|
        n < i < j < h1.len() && #[trigger] h1[i] is Recv && #[trigger] h1[j] is Recv implies false by {
        if j >= n + 3 {
            assert(h1[j] is Sent);
        }
    }
    assert forall|i: int, j: int|
        n < i < j < h1.len() && #[trigger] h1[i] is Rand && #[trigger] h1[j] is Rand implies false by {
        if j >= n + 3 {
            assert(h1[j] is Sent);
        }
    }
    assert forall|i: int| n < i < h1.len() implies !(#[trigger] h1[i] is Clock) && !(h1[i] is Start) by {
        if i >= n + 3 {
            assert(h1[i] is Sent);
        }
    }
}

/// The unit's events: none (a timer or backlog step, or nothing received), or a datagram's (`dispatch_hist`).
pub open spec fn unit_hist(h2: Seq<Ev>, h3: Seq<Ev>, din: nat) -> bool {
    ||| h3 == h2 && din == 0
    ||| exists|now: u64, from: Addr, d: Seq<u8>|
        d.len() == din && #[trigger] dispatch_hist(h2, Ev::Recv { now, from, bytes: d }, h3)
}

/// The turn's first two events and the unit's: `h4` (after `transmit`) starts with `h0`, the clock read, the pool,
/// and agrees with `h3` (after the unit) on `h3`'s length.
pub proof fn lemma_turn_prefix(h0: Seq<Ev>, h2: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>, din: nat, e1: Ev, e2: Ev)
    requires
        h2 == h0.push(e1).push(e2),
        unit_hist(h2, h3, din),
        h4.len() >= h3.len(),
        h4.take(h3.len() as int) == h3,
    ensures
        h3.len() >= h0.len() + 2,
        forall|i: int| 0 <= i < h3.len() ==> #[trigger] h4[i] == h3[i],
        h4.take(h0.len() as int) == h0,
        h4[h0.len() as int] == e1,
        h4[h0.len() + 1int] == e2,
        h4.subrange(h0.len() as int, h0.len() + 2int) == seq![e1, e2],
{
    let n = h0.len() as int;
    let m = h3.len() as int;
    assert(h3.take(n + 2) =~= h2) by {
        if h3 != h2 {
            let (now, from, d) = choose|now: u64, from: Addr, d: Seq<u8>|
                d.len() == din && #[trigger] dispatch_hist(h2, Ev::Recv { now, from, bytes: d }, h3);
            assert(h3.take(n + 3).take(n + 2) =~= h3.take(n + 2));
            assert(h2.push(Ev::Recv { now, from, bytes: d }).take(n + 2) =~= h2);
        }
    }
    assert forall|i: int| 0 <= i < m implies #[trigger] h4[i] == h3[i] by {
        assert(h4.take(m)[i] == h4[i]);
    }
    assert(h4.take(n) =~= h0) by {
        assert forall|i: int| 0 <= i < n implies h4[i] == h0[i] by {
            assert(h3.take(n + 2)[i] == h3[i]);
            assert(h2[i] == h0[i]);
        }
    }
    assert(h3.take(n + 2)[n] == h3[n]);
    assert(h3.take(n + 2)[n + 1] == h3[n + 1]);
    assert(h4.subrange(n, n + 2) =~= seq![e1, e2]);
}

/// The unit's events in `h4`: their `Recv` bytes are `din`, and from the first event after a `Recv` on every event
/// is a send.
proof fn lemma_turn_unit_events(n: int, h2: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>, din: nat)
    requires
        h2.len() == n + 2,
        unit_hist(h2, h3, din),
        h4.len() >= h3.len(),
        forall|i: int| 0 <= i < h3.len() ==> #[trigger] h4[i] == h3[i],
        all_sent(h4, h3.len() as int, h4.len() as int),
    ensures
        recv_bytes(h4.subrange(n + 2, h3.len() as int)) == din,
        all_sent(h4, n + 3, h4.len() as int),
        h4.len() > n + 2 ==> (h4[n + 2] is Recv || h4[n + 2] is Sent),
{
    let m = h3.len() as int;
    reveal_with_fuel(recv_bytes, 3);
    if h3 == h2 {
        assert(h4.subrange(n + 2, m) =~= Seq::<Ev>::empty());
        assert(all_sent(h4, n + 3, h4.len() as int));
        if h4.len() > n + 2 {
            assert(h4[n + 2] is Sent);
        }
    } else {
        let (now, from, d) = choose|now: u64, from: Addr, d: Seq<u8>|
            d.len() == din && #[trigger] dispatch_hist(h2, Ev::Recv { now, from, bytes: d }, h3);
        let er = Ev::Recv { now, from, bytes: d };
        assert(h3[n + 2] == er) by {
            assert(h3.take(n + 3)[n + 2] == h3[n + 2]);
        }
        if m == n + 3 {
            assert(h4.subrange(n + 2, m) =~= seq![er]);
            assert(seq![er].drop_last() =~= Seq::<Ev>::empty());
        } else {
            assert(h3[n + 3] is Sent);
            assert(h4.subrange(n + 2, m) =~= seq![er, h3[n + 3]]);
            assert(seq![er, h3[n + 3]].drop_last() =~= seq![er]);
            assert(seq![er].drop_last() =~= Seq::<Ev>::empty());
        }
        assert forall|i: int| n + 3 <= i < h4.len() implies #[trigger] h4[i] is Sent by {
            if i < m {
                assert(h4[i] == h3[i]);
            }
        }
    }
}

/// The turn's events: the clock read and the pool (`h2`), the unit's (`h3`), then `transmit`'s sends (`h4`).
pub proof fn lemma_turn_accounting(
    h0: Seq<Ev>,
    h2: Seq<Ev>,
    h3: Seq<Ev>,
    h4: Seq<Ev>,
    last_now: u64,
    din: nat,
    e1: Ev,
    e2: Ev,
)
    requires
        h2 == h0.push(e1).push(e2),
        e1 matches Ev::Clock { read, now, .. } && now == if read > last_now {
            read
        } else {
            last_now
        },
        e2 is Rand,
        unit_hist(h2, h3, din),
        h4.len() >= h3.len(),
        h4.take(h3.len() as int) == h3,
        all_sent(h4, h3.len() as int, h4.len() as int),
    ensures
        turn_events_ok(h0, h4, last_now),
        turn_in(h0, h4) == din,
        turn_out(h0, h4) >= sent_bytes(h4.subrange(h3.len() as int, h4.len() as int)),
{
    let n = h0.len() as int;
    let m = h3.len() as int;
    lemma_turn_prefix(h0, h2, h3, h4, din, e1, e2);
    lemma_turn_unit_events(n, h2, h3, h4, din);
    lemma_bytes_split(h4, n, n + 2, m);
    lemma_bytes_split(h4, n, m, h4.len() as int);
    lemma_all_sent_recv(h4, m, h4.len() as int);
    assert(recv_bytes(seq![e1, e2]) == 0) by {
        reveal_with_fuel(recv_bytes, 3);
        assert(seq![e1, e2].drop_last() =~= seq![e1]);
        assert(seq![e1].drop_last() =~= Seq::<Ev>::empty());
    }
    assert(turn_shape(h0, h4, last_now));
    lemma_turn_shape(h0, h4, last_now);
}

// =====================================================================================================================
// T8: the turn's ticks
// =====================================================================================================================

pub proof fn lemma_x_turn_mono(d_in: nat, a: nat, b: nat, n: nat)
    requires
        a <= b,
    ensures
        x_turn(d_in, a, n) <= x_turn(d_in, b, n),
{
    let c = c_turn_byte();
    assert(c * (d_in + a + 1) <= c * (d_in + b + 1)) by (nonlinear_arith)
        requires
            a <= b,
    ;
}

/// The turn's ticks: the unit's (`x - b3`), then `transmit`'s (`b3 - b4`), within `x_turn` at the turn's starting
/// size; a turn ticks at most `X_TURN`.
pub proof fn lemma_turn_used(din: nat, tout: nat, out: nat, n0: nat, n1: nat, x: nat, b3: nat, b4: nat)
    requires
        x == X_TURN(),
        x - b3 <= x_datagram(din, n0),
        b3 - b4 <= x_transmit(tout, n1),
        n1 <= n0 + size_step(),
        tout <= out,
    ensures
        x - b4 <= x_turn(din, out, n0),
{
    lemma_units_fit_turn(din, tout, n0, n1);
    lemma_x_turn_mono(din, tout, out, n0);
}

/// `turn` at the end (T1-T8): the run explains the history (T1-T6 through `server_ok`), the turn's events are one
/// unit's (`turn_events_ok`), and its ticks fit `x_turn` of its own bytes at its starting size (T8's Verus half).
/// T7 is `Units::lemma_wf`'s with `lemma_mem_sum`.
pub proof fn lemma_turn_preserves(
    v0: SpecServer,
    v2: SpecServer,
    v3: SpecServer,
    v4: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    din: nat,
    tout: nat,
    e1: Ev,
    e2: Ev,
    b3: nat,
    b4: nat,
)
    requires
        explained(v4, run, units),
        v2.hist == v0.hist.push(e1).push(e2),
        e1 matches Ev::Clock { read, now, .. } && now == if read > v0.last_now {
            read
        } else {
            v0.last_now
        },
        e2 is Rand,
        v2.size == v0.size,
        unit_hist(v2.hist, v3.hist, din),
        v3.size <= v2.size + size_step(),
        v4.hist.len() >= v3.hist.len(),
        v4.hist.take(v3.hist.len() as int) == v3.hist,
        all_sent(v4.hist, v3.hist.len() as int, v4.hist.len() as int),
        tout == sent_bytes(v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int)),
        X_TURN() - b3 <= x_datagram(din, v0.size),
        b3 - b4 <= x_transmit(tout, v3.size),
    ensures
        server_ok(v4.hist, v4.cfg),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        turn_in(v0.hist, v4.hist) == din,
        v4.hist[v0.hist.len() as int] == e1,
        X_TURN() - b4 <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
{
    lemma_explained_server_ok(v4, run, units);
    lemma_turn_prefix(v0.hist, v2.hist, v3.hist, v4.hist, din, e1, e2);
    lemma_turn_accounting(v0.hist, v2.hist, v3.hist, v4.hist, v0.last_now, din, e1, e2);
    lemma_turn_used(din, tout, turn_out(v0.hist, v4.hist), v0.size, v3.size, X_TURN(), b3, b4);
}

} // verus!
