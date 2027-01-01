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
use crate::served_paths::paths_served;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::fair::{head_pumped, Turn};
#[cfg(verus_keep_ghost)]
use crate::flushed::{lemma_polls_join, moves_one, poll_goes_on, polls_end, spent_at, swept_at, work_ends, work_served};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::dropped::none_new;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[allow(unused_imports)]
use quic::conn::MAX_POLL_DGRAMS;
#[allow(unused_imports)]
use quic::datagram::{PathId, MAX_DATAGRAM};
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::route::{ConnId, SpecRoute, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_reset_step;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::{accepted_ok, pump_step, receive_step, respond_step, timeout_step, transmit_step};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_held_ok, h3s_next_req};
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quictls::talked::{lemma_answered_accept, lemma_answered_respond, lemma_answered_step};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::handler::spec_answer;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::draws::*;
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

/// The units a turn's label names: a datagram's (dropped or not), a backlog step, a stopping server's step on a connection.
pub open spec fn is_work(u: Unit) -> bool {
    u is Datagram || u is Dropped || u is Pump || u is Part
}

/// The work step `u` from `old` to `new` is the one turn `t` is labelled with: a backlog step is that of `t.pumped`, the head
/// of the ring `t.fore`.
pub open spec fn works_as(old: SpecServer, u: Unit, new: SpecServer, t: Turn) -> bool {
    match u {
        Unit::Pump { now, rnd } => t.fore == old.backlog && (t.pumped matches Some(c) && head_pumped(old, now, rnd, c, new)),
        Unit::Part { .. } => t.src is Aside,
        _ => t.src is Datagram,
    }
}

/// Turn `t`'s label names a work step.
pub open spec fn has_work(t: Turn) -> bool {
    t.pumped is Some || t.src is Datagram
}

/// The run's steps from view `m` to view `n` are turn `t`'s: at most one of them is work, it is the one `t` names, and it is
/// there if `t` names one. A backlog step served its connection (`units::tail_served`): the shell's own calls on it follow in
/// the same stretch, answer its next request if one is due, and drop its closed slot unless a backlog is left. `None`: no step is work.
pub open spec fn stretch(run: Seq<SpecServer>, units: Seq<Unit>, m: int, n: int, t: Option<Turn>) -> bool {
    &&& forall|i: int| m <= i < n && is_work(#[trigger] units[i]) ==> (t matches Some(t) && works_as(run[i], units[i], run[i + 1], t))
    &&& forall|i: int, j: int| m <= i < n && m <= j < n && is_work(#[trigger] units[i]) && is_work(#[trigger] units[j]) ==> i == j
    &&& (t matches Some(t) && has_work(t)) ==> exists|i: int| m <= i < n && is_work(#[trigger] units[i])
    &&& t matches Some(t) ==> (t.pumped matches Some(c) ==> exists|i: int, e: int| #[trigger] served_at(run, units, m, n, c, i, e))
}

/// Step `i` of the run, among those from view `m` to view `n`, is a backlog step, and the steps after it, up to view
/// `e - 1`, are the shell's own calls on connection `c`, and together they served it.
pub open spec fn served_at(run: Seq<SpecServer>, units: Seq<Unit>, m: int, n: int, c: ConnId, i: int, e: int) -> bool {
    &&& m <= i < n && i + 1 < e <= n + 1
    &&& units[i] is Pump
    &&& forall|k: int| i < k < e - 1 ==> #[trigger] units[k] == (Unit::Slot { c })
    &&& tail_served(c, run.subrange(i + 1, e))
}

/// Run `run` is `run0` with more steps after it, those of turn `t` (`stretch`), and they left no transmit off before its connection had
/// nothing to send.
#[verifier::opaque]
pub open spec fn ran(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<Turn>) -> bool {
    ran_part(run0, units0, run, units, t) && polls_end(run, units, units0.len() as int, units.len() as int)
}

/// Run `run` is `run0` with more steps after it, those of turn `t`; a transmit may still be under way.
#[verifier::opaque]
pub open spec fn ran_part(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<Turn>) -> bool {
    &&& run0.len() == units0.len() + 1 && run.len() == units.len() + 1 && run0.len() <= run.len()
    &&& run.take(run0.len() as int) == run0 && units.take(units0.len() as int) == units0
    &&& stretch(run, units, run0.len() - 1, run.len() - 1, t)
}

proof fn lemma_part_refl(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
    ensures
        ran_part(run, units, run, units, None),
{
    reveal(explained);
    reveal(ran_part);
    assert(run.take(run.len() as int) =~= run);
    assert(units.take(units.len() as int) =~= units);
}

#[verifier::spinoff_prover]
proof fn lemma_part_push(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, t: Option<Turn>)
    requires
        explained(v, run, units),
        if is_work(u) {
            t matches Some(t) && works_as(v, u, new, t)
        } else {
            t matches Some(t) ==> !has_work(t)
        },
        t matches Some(t) ==> t.pumped is None,
    ensures
        ran_part(run, units, run.push(new), units.push(u), t),
{
    reveal(explained);
    reveal(ran_part);
    let (r2, u2) = (run.push(new), units.push(u));
    let m = run.len() - 1;
    assert(r2.take(run.len() as int) =~= run);
    assert(u2.take(units.len() as int) =~= units);
    assert(u2[m] == u && r2[m] == v && r2[m + 1] == new);
}

#[verifier::spinoff_prover]
proof fn lemma_part_trans(
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run1: Seq<SpecServer>,
    units1: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    a: Option<Turn>,
    b: Option<Turn>,
)
    requires
        ran_part(run0, units0, run1, units1, a),
        ran_part(run1, units1, run2, units2, b),
        a is None || b is None,
    ensures
        ran_part(run0, units0, run2, units2, either(a, b)),
{
    reveal(ran_part);
    let t = either(a, b);
    let (l, m, n) = (run0.len() - 1, run1.len() - 1, run2.len() - 1);
    assert(run2.take(run1.len() as int).take(run0.len() as int) =~= run2.take(run0.len() as int));
    assert(units2.take(units1.len() as int).take(units0.len() as int) =~= units2.take(units0.len() as int));
    assert forall|i: int| 0 <= i < m implies units2[i] == units1[i] && run2[i] == run1[i] && run2[i + 1] == run1[i + 1] by {
        assert(units2.take(units1.len() as int)[i] == units1[i]);
        assert(run2.take(run1.len() as int)[i] == run1[i] && run2.take(run1.len() as int)[i + 1] == run1[i + 1]);
    }
    assert forall|i: int| l <= i < n && is_work(#[trigger] units2[i]) implies (t matches Some(t) && works_as(
        run2[i],
        units2[i],
        run2[i + 1],
        t,
    )) && (i < m <==> a is Some) by {
        if i < m {
            assert(is_work(units1[i]));
        }
    }
    assert forall|i: int, j: int| l <= i < n && l <= j < n && is_work(#[trigger] units2[i]) && is_work(#[trigger] units2[j]) implies i
        == j by {
        if a is Some {
            assert(is_work(units1[i]) && is_work(units1[j]));
        }
    }
    if t matches Some(t) && has_work(t) {
        if a is Some {
            let i = choose|i: int| l <= i < m && is_work(#[trigger] units1[i]);
            assert(is_work(units2[i]));
        } else {
            let i = choose|i: int| m <= i < n && is_work(#[trigger] units2[i]);
            assert(l <= i < n);
        }
    }
    if t is Some && t->Some_0.pumped is Some {
        let c = t->Some_0.pumped->Some_0;
        if a is Some {
            let (i, e) = choose|i: int, e: int| #[trigger] served_at(run1, units1, l, m, c, i, e);
            assert(run2.subrange(i + 1, e) =~= run1.subrange(i + 1, e));
            assert forall|k: int| i < k < e - 1 implies #[trigger] units2[k] == (Unit::Slot { c }) by {
                assert(units1[k] == Unit::Slot { c });
            }
            assert(served_at(run2, units2, l, n, c, i, e));
        } else {
            let (i, e) = choose|i: int, e: int| #[trigger] served_at(run2, units2, m, n, c, i, e);
            assert(served_at(run2, units2, l, n, c, i, e));
        }
    }
}

pub proof fn lemma_ran_refl(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
    ensures
        ran(run, units, run, units, None),
{
    lemma_part_refl(v, run, units);
    reveal(ran);
    reveal(polls_end);
}

/// One more step, `u` to `new`: turn `t`'s work, or no work.
pub proof fn lemma_ran_push(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, t: Option<Turn>)
    requires
        explained(v, run, units),
        !(u is Transmit) && !moves_one(u),
        if is_work(u) {
            t matches Some(t) && works_as(v, u, new, t)
        } else {
            t matches Some(t) ==> !has_work(t)
        },
        t matches Some(t) ==> t.pumped is None,
    ensures
        ran(run, units, run.push(new), units.push(u), t),
{
    lemma_part_push(v, run, units, u, new, t);
    reveal(ran);
    reveal(polls_end);
}

/// The unit `u`, its main step the run's step after `run`, and then the shell's calls on `c`, to run `run2`: they served `c`.
proof fn lemma_polls_unit(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    u: Unit,
    vs: Seq<SpecServer>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    c: ConnId,
)
    requires
        explained(v, run, units),
        !(u is Transmit),
        vs.len() > 0,
        unit_served(v, c, vs),
        u is Pump ==> v.backlog.len() > 0 && v.backlog[0] == c && tail_served(c, vs),
        ran(run.push(vs[0]), units.push(u), run2, units2, None),
        run2.skip(run.len() as int) == vs,
        forall|k: int| units.len() < k < units2.len() ==> #[trigger] units2[k] == (Unit::Slot { c }),
    ensures
        polls_end(run2, units2, units.len() as int, units2.len() as int),
{
    reveal(explained);
    reveal(ran);
    reveal(ran_part);
    reveal(polls_end);
    let (r1, u1) = (run.push(vs[0]), units.push(u));
    let (m, n) = (run.len() - 1, run2.len() - 1);
    assert(units2[m] == u) by {
        assert(units2.take(u1.len() as int)[m] == u1[m]);
    }
    assert(run2[m] == v) by {
        assert(run2.take(r1.len() as int)[m] == r1[m]);
    }
    assert(run2.subrange(m + 1, n + 1) =~= run2.skip(run.len() as int));
    assert(work_served(run2, units2, m, n, c, n + 1));
    assert forall|i: int| m <= i < n implies #[trigger] work_ends(run2, units2, i, n) by {}
    assert forall|i: int| m <= i < n implies #[trigger] poll_goes_on(run2, units2, i, n) by {}
}

/// The unit `u`, no backlog step, and its unit's views `vs`, to run `run2`: turn `t`'s work, or no work.
pub proof fn lemma_ran_unit(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    u: Unit,
    vs: Seq<SpecServer>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    c: ConnId,
    t: Option<Turn>,
)
    requires
        explained(v, run, units),
        !(u is Transmit) && !(u is Pump),
        vs.len() > 0,
        unit_served(v, c, vs),
        if is_work(u) {
            t matches Some(t) && works_as(v, u, vs[0], t)
        } else {
            t matches Some(t) ==> !has_work(t)
        },
        t matches Some(t) ==> t.pumped is None,
        ran(run.push(vs[0]), units.push(u), run2, units2, None),
        run2.skip(run.len() as int) == vs,
        forall|k: int| units.len() < k < units2.len() ==> #[trigger] units2[k] == (Unit::Slot { c }),
    ensures
        ran(run, units, run2, units2, t),
{
    lemma_polls_unit(v, run, units, u, vs, run2, units2, c);
    lemma_part_push(v, run, units, u, vs[0], t);
    reveal(ran);
    lemma_part_trans(run, units, run.push(vs[0]), units.push(u), run2, units2, t, None);
}

/// A backlog step `u` and its unit's views `vs`, to run `run2`: turn `t`'s work.
pub proof fn lemma_ran_pump(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    u: Unit,
    vs: Seq<SpecServer>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    c: ConnId,
    t: Turn,
)
    requires
        explained(v, run, units),
        u is Pump,
        vs.len() > 0,
        works_as(v, u, vs[0], t),
        t.pumped == Some(c),
        tail_served(c, vs),
        unit_served(v, c, vs),
        ran(run.push(vs[0]), units.push(u), run2, units2, None),
        run2.skip(run.len() as int) == vs,
        forall|k: int| units.len() < k < units2.len() ==> #[trigger] units2[k] == (Unit::Slot { c }),
    ensures
        ran(run, units, run2, units2, Some(t)),
{
    assert(v.backlog.len() > 0 && v.backlog[0] == c) by { reveal(head_pumped) }
    lemma_polls_unit(v, run, units, u, vs, run2, units2, c);
    reveal(explained);
    reveal(ran);
    reveal(ran_part);
    let (r1, u1) = (run.push(vs[0]), units.push(u));
    let (m, n) = (run.len() - 1, run2.len() - 1);
    assert(run2.take(r1.len() as int).take(run.len() as int) =~= run2.take(run.len() as int));
    assert(r1.take(run.len() as int) =~= run);
    assert(units2.take(u1.len() as int).take(units.len() as int) =~= units2.take(units.len() as int));
    assert(u1.take(units.len() as int) =~= units);
    assert(units2[m] == u) by {
        assert(units2.take(u1.len() as int)[m] == u1[m]);
    }
    assert(run2[m] == v && run2[m + 1] == vs[0]) by {
        assert(run2.take(r1.len() as int)[m] == r1[m]);
        assert(run2.take(r1.len() as int)[m + 1] == r1[m + 1]);
    }
    assert forall|i: int| m <= i < n && is_work(#[trigger] units2[i]) implies i == m by {}
    assert(run2.subrange(m + 1, n + 1) =~= run2.skip(run.len() as int));
    assert(served_at(run2, units2, m, n, c, m, n + 1));
}

/// Of two stretches in a row at most one has work: `t` is its turn.
pub open spec fn either(a: Option<Turn>, b: Option<Turn>) -> Option<Turn> {
    if a is None {
        b
    } else {
        a
    }
}

pub proof fn lemma_ran_trans(
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run1: Seq<SpecServer>,
    units1: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    a: Option<Turn>,
    b: Option<Turn>,
)
    requires
        ran(run0, units0, run1, units1, a),
        ran(run1, units1, run2, units2, b),
        a is None || b is None,
    ensures
        ran(run0, units0, run2, units2, either(a, b)),
{
    reveal(ran);
    lemma_part_trans(run0, units0, run1, units1, run2, units2, a, b);
    assert(run2.take(run1.len() as int) == run1 && units2.take(units1.len() as int) == units1 && run1.len() == units1.len() + 1 && run2.len() == units2.len() + 1
        && run1.len() <= run2.len() && units0.len() <= units1.len()) by {
        reveal(ran_part);
    }
    lemma_polls_join(run1, units1, run2, units2, units0.len() as int);
}

/// Steps with no work are those of a turn whose label names none.
pub proof fn lemma_ran_idle(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Turn)
    requires
        ran(run0, units0, run, units, None),
        !has_work(t),
    ensures
        ran(run0, units0, run, units, Some(t)),
{
    reveal(ran);
    reveal(ran_part);
}

/// A turn's steps are its own whether or not its timer was put off.
pub proof fn lemma_ran_late(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Turn, z: Turn)
    requires
        ran(run0, units0, run, units, Some(t)),
        z == (Turn { late: z.late, ..t }),
    ensures
        ran(run0, units0, run, units, Some(z)),
{
    reveal(ran);
    reveal(ran_part);
}

/// An aside's steps are those of any aside.
pub proof fn lemma_ran_aside(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Turn, z: Turn)
    requires
        ran(run0, units0, run, units, Some(t)),
        t.src is Aside && t.pumped is None,
        z.src is Aside && z.pumped is None,
    ensures
        ran(run0, units0, run, units, Some(z)),
{
    reveal(ran);
    reveal(ran_part);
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

/// What a run step needs of its unit: `unit_ok`, the server's clock, the history extended, every connection moved by a relation.
pub open spec fn step_ok(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    &&& unit_ok(old, u, new)
    &&& unit_turn(old, u)
    &&& crate::wake::worked_run(old, u, new)
    &&& new.hist.len() >= old.hist.len()
    &&& new.hist.take(old.hist.len() as int) == old.hist
    &&& slots_moved(old, new)
}

/// The run's draws stay apart (split from `lemma_run_push_run` for the rlimit).
proof fn lemma_run_push_draws(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run_ok(run.last().hist, cfg, run, units),
        step_ok(run.last(), u, new),
        draws(u) ==> draws_once(run.push(new), units.push(u)),
    ensures
        draws_once(run.push(new), units.push(u)),
{
    if !draws(u) {
        lemma_taken_rest(run, units, u, new);
        let b = choose|b: int| taken(run, units, b);
        lemma_none_drew(run, units, run.push(new), units.push(u), b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_run_push_run(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run_ok(run.last().hist, cfg, run, units),
        step_ok(run.last(), u, new),
        u is Told ==> crate::told_token::told_follows(run.push(new), units.push(u), units.len() as int),
        draws(u) ==> draws_once(run.push(new), units.push(u)),
    ensures
        run_ok(new.hist, cfg, run.push(new), units.push(u)),
{
    let run2 = run.push(new);
    let units2 = units.push(u);
    let n = units.len() as int;
    lemma_run_push_draws(cfg, run, units, u, new);
    crate::told_token::lemma_follows_push(run, units, u, new);
    assert forall|i: int| 0 <= i < units2.len() implies run2[i].hist.len() <= (#[trigger] run2[i + 1]).hist.len() by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
        }
    }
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
    assert forall|i: int| 0 <= i < units2.len() implies crate::wake::worked_run(run2[i], #[trigger] units2[i], run2[i + 1]) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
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
pub proof fn lemma_moved_at(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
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
        lemma_hs_slots(old, u, new);
        lemma_hs_deadlines(old, u, new);
    }
    lemma_handshakes_push(run, units, u, new);
}

/// `lemma_run_push_hs`'s slots: each has the deadline of its accept time.
#[verifier::spinoff_prover]
proof fn lemma_hs_slots(old: SpecServer, u: Unit, new: SpecServer)
    requires
        slots_at(old),
        step_ok(old, u, new),
    ensures
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) ==> slot_from(new.cfg.reset_key, new.slots[c]),
{
    assert(new.cfg == old.cfg);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies slot_from(new.cfg.reset_key, new.slots[c]) by {
        if old.slots.contains_key(c) {
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            lemma_moved_at(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
            lemma_started_kept(old, u, new, c);
            assert(slot_from(old.cfg.reset_key, old.slots[c]));
        } else {
            lemma_new_slot_at(old, u, new, c);
        }
    }
}

/// `lemma_run_push_hs`'s deadline: a timer's step past a handshake's deadline leaves it not open.
#[verifier::spinoff_prover]
proof fn lemma_hs_deadlines(old: SpecServer, u: Unit, new: SpecServer)
    requires
        slots_at(old),
    ensures
        u matches Unit::Timer { now, rnd } ==> forall|c: ConnId, ev: Seq<AppEvent>|
            old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                old.slots[c].q,
                now,
                rnd.conn,
                new.slots[c].q,
                ev,
            ) && hs_open(old.slots[c].q) && now >= hs_deadline(old.slots[c].started) ==> !(new.slots[c].q.v_conn_spec().v_phase_spec() is Open),
{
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
            assert(slot_from(old.cfg.reset_key, old.slots[c]));
            quictls::api::lemma_hs_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
        }
    }
}

/// No unit moves a slot's accept time.
pub proof fn lemma_started_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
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
        slot_from(old.cfg.reset_key, new.slots[c]),
{
    quictls::api::lemma_accept_kept(new.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            if shell_route(old, d, from) is NewInitial && old.cfg.reset_key.len() == 16 {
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
        u is Told ==> crate::told_token::told_follows(run.push(new), units.push(u), units.len() as int),
        draws(u) ==> draws_once(run.push(new), units.push(u)),
        u is Timer ==> crate::order::clean(run, units),
    ensures
        server_ok_run(new.hist, cfg, run.push(new), units.push(u)),
{
    assert(run.len() == units.len() + 1);
    crate::order::lemma_order_push(run, units, u, new);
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
    crate::resets::lemma_resets_sent(run.push(new));
    crate::phases::lemma_run_push_keys(run, u, new);
    lemma_resets_known(new.hist, cfg, run.push(new), units.push(u));
    crate::closes::lemma_closes(new.hist, cfg, run.push(new), units.push(u));
    crate::share::lemma_share(new.hist, cfg, run.push(new), units.push(u));
}

/// No unit moves the configuration.
pub proof fn lemma_run_cfg(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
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

/// Slot `c` of view `n` of a run sent no reset token but the key's.
pub proof fn lemma_slot_tokens(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < run.len(),
        run[n].slots.contains_key(c),
    ensures
        tokens_sent(run[n].slots[c].q, cfg.reset_key),
{
    lemma_run_cfg(h, cfg, run, units, n);
    reveal(resets_known);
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
        if let Unit::Datagram { rnd, .. } = units[j] {
            assert(unit_turn(run[j], units[j]));
            let at = choose|at: (int, int)| #[trigger] drew_at(run[j].hist, units[j], at);
            lemma_reset_drawn(run[j].hist, at.0, rnd);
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
    crate::dropped::lemma_left_kept_moved(old, new);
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
        a.slots == b.slots || none_new(b, c) || none_new(b, a),
    ensures
        told_kept(a, c),
{
    reveal(told_kept);
    crate::dropped::lemma_left_kept_trans(a, b, c);
}

pub proof fn lemma_told_refl(a: SpecServer)
    ensures
        told_kept(a, a),
{
    reveal(told_kept);
    crate::dropped::lemma_left_kept_same(a, a);
}

/// `order::lemma_kept_push` at the view the run explains.
pub proof fn lemma_kept_view(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        explained(v, run, units),
        !(u matches Unit::Transmit { slot, now } && crate::order::early(v, slot, now) && !crate::order::told_before(units, slot)),
    ensures
        crate::order::kept(run, units, run.push(new), units.push(u)),
{
    assert(run.len() == units.len() + 1 && run.last() == v) by {
        reveal(explained);
    }
    crate::order::lemma_kept_push(run, units, u, new);
}

/// `explained` after one step.
pub proof fn lemma_explained_push(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        explained(v, run, units),
        step_ok(v, u, new),
        draws(u) ==> draws_once(run.push(new), units.push(u)),
        u is Told ==> crate::told_token::told_follows(run.push(new), units.push(u), units.len() as int),
        u is Timer ==> crate::order::clean(run, units),
        new.cfg == v.cfg,
    ensures
        explained(new, run.push(new), units.push(u)),
        told_kept(v, new),
{
    reveal(explained);
    lemma_step_told(v, u, new);
    lemma_run_push(v.cfg, run, units, u, new);
}

/// A server is stopping because it was asked to.
pub proof fn lemma_stop_asked(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
        v.stop,
    ensures
        exists|i: int| 0 <= i < v.hist.len() && #[trigger] v.hist[i] is Stop,
{
    reveal(explained);
    lemma_stop_said(v.hist, v.cfg, run, units, units.len() as int);
}

proof fn lemma_stop_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].stop,
    ensures
        exists|i: int| 0 <= i < run[k].hist.len() && #[trigger] run[k].hist[i] is Stop,
    decreases k,
{
    hide(unit_ok);
    if k > 0 {
        let (a, u, b) = (run[k - 1], units[k - 1], run[k - 1 + 1]);
        assert(unit_ok(a, u, b));
        lemma_units_frame(a, u, b);
        assert(b.hist.take(a.hist.len() as int) == a.hist);
        if a.stop {
            lemma_stop_said(h, cfg, run, units, k - 1);
            let i = choose|i: int| 0 <= i < a.hist.len() && #[trigger] a.hist[i] is Stop;
            assert(b.hist.take(a.hist.len() as int)[i] == b.hist[i]);
        } else {
            assert(b.hist == a.hist.push(Ev::Stop)) by {
                reveal(unit_ok);
            }
            assert(b.hist[a.hist.len() as int] is Stop);
        }
    }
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
        e matches Ev::Clock { slept, .. } ==> crate::settled::clocked_ok(s0, slept),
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
        e matches Ev::Clock { slept, .. } ==> crate::settled::clocked_ok(v, slept),
    ensures
        explained(new, run.push(new), units.push(Unit::Observe { e })),
        none_drew(run, units, run.push(new), units.push(Unit::Observe { e })),
        taken(run.push(new), units.push(Unit::Observe { e }), 4 * v.hist.len() as int),
        told_kept(v, new),
        e is Clock ==> crate::order::clean(run.push(new), units.push(Unit::Observe { e })),
        crate::order::kept(run, units, run.push(new), units.push(Unit::Observe { e })),
{
    reveal(explained);
    lemma_taken_rest(run, units, Unit::Observe { e }, new);
    lemma_taken_before(run, units);
    lemma_none_drew(run, units, run.push(new), units.push(Unit::Observe { e }), 4 * v.hist.len() as int);
    lemma_run_observe(v.hist, v.cfg, run, units, e, new);
    reveal(told_kept);
    crate::dropped::lemma_left_kept_same(v, new);
    lemma_kept_view(v, run, units, Unit::Observe { e }, new);
    if e is Clock {
        crate::order::lemma_clean_read(run, units, e, new);
    }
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
        crate::order::kept(run, units, run.push(new), units.push(Unit::Deferred { pool })),
{
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Deferred { pool }, new);
    lemma_kept_view(v, run, units, Unit::Deferred { pool }, new);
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
        now == v.last_now,
        explained(v, run, units),
        unit_ok(v, Unit::Dropped { d, from, now, pool }, new),
        clock_read(v.hist),
        routes_held(v),
        work_pool(v.hist, pool),
        draws_once(run.push(new), units.push(Unit::Dropped { d, from, now, pool })),
    ensures
        explained(new, run.push(new), units.push(Unit::Dropped { d, from, now, pool })),
        told_kept(v, new),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, new.hist),
        crate::order::kept(run, units, run.push(new), units.push(Unit::Dropped { d, from, now, pool })),
{
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    assert(new.hist.take(v.hist.len() + 1int) =~= v.hist.push(Ev::Recv { now, from, bytes: d }));
    lemma_explained_push(v, run, units, Unit::Dropped { d, from, now, pool }, new);
    lemma_kept_view(v, run, units, Unit::Dropped { d, from, now, pool }, new);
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
    match shell_route(old, d, from) {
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
                    #[trigger] qs_reset_step(
                        old.slots[c].q,
                        d.subrange(d.len() - 16, d.len() as int),
                        now,
                        new.slots[c].q,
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
        now == v.last_now,
        explained(v, run, units),
        d.len() <= MAX_RECV,
        dispatch_ok(v, d, from, now, rnd, new),
        admitted_ok(v, new),
        clock_read(v.hist),
        crate::dropped::slots_sound(v),
        routes_held(v),
        tokens_synced(v),
        exists|at: (int, int)| #[trigger] drew_at(v.hist, Unit::Datagram { d, from, now, rnd }, at),
        rnd_taken(v, d, rnd),
        draws_once(run.push(new), units.push(Unit::Datagram { d, from, now, rnd })),
        crate::wake::worked_run(v, Unit::Datagram { d, from, now, rnd }, new),
    ensures
        explained(new, run.push(new), units.push(Unit::Datagram { d, from, now, rnd })),
        told_kept(v, new),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, new.hist),
        crate::order::kept(run, units, run.push(new), units.push(Unit::Datagram { d, from, now, rnd })),
{
    let u = Unit::Datagram { d, from, now, rnd };
    lemma_dispatch_moves(v, d, from, now, rnd, new);
    assert(unit_ok(v, u, new));
    lemma_explained_push(v, run, units, u, new);
    lemma_kept_view(v, run, units, u, new);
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
        now == v.last_now,
        explained(v, run, units),
        unit_ok(v, Unit::Timer { now, rnd }, new),
        clock_read(v.hist),
        crate::dropped::slots_sound(v),
        exists|at: (int, int)| #[trigger] drew_at(v.hist, Unit::Timer { now, rnd }, at),
        draws_once(run.push(new), units.push(Unit::Timer { now, rnd })),
        crate::theorem::routes_held(v),
        crate::theorem::timer_fresh(v.route, rnd.conn),
        crate::order::clean(run, units),
    ensures
        explained(new, run.push(new), units.push(Unit::Timer { now, rnd })),
        told_kept(v, new),
        new.hist == v.hist,
        crate::order::kept(run, units, run.push(new), units.push(Unit::Timer { now, rnd })),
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
    lemma_kept_view(v, run, units, Unit::Timer { now, rnd }, new);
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
        now == v.last_now,
        explained(v, run, units),
        unit_ok(v, Unit::Pump { now, rnd }, new),
        clock_read(v.hist),
        crate::dropped::slots_sound(v),
        exists|at: (int, int)| #[trigger] drew_at(v.hist, Unit::Pump { now, rnd }, at),
        draws_once(run.push(new), units.push(Unit::Pump { now, rnd })),
        crate::wake::worked_run(v, Unit::Pump { now, rnd }, new),
    ensures
        explained(new, run.push(new), units.push(Unit::Pump { now, rnd })),
        told_kept(v, new),
        new.hist == v.hist,
        crate::order::kept(run, units, run.push(new), units.push(Unit::Pump { now, rnd })),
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
    lemma_kept_view(v, run, units, Unit::Pump { now, rnd }, new);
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
        now == v.last_now,
        explained(v, run, units),
        unit_ok(v, Unit::Part { c, end, now }, new),
        clock_read(v.hist),
        stop_read(v.hist),
    ensures
        explained(new, run.push(new), units.push(Unit::Part { c, end, now })),
        told_kept(v, new),
        new.hist == v.hist,
        crate::order::kept(run, units, run.push(new), units.push(Unit::Part { c, end, now })),
{
    assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Part { c, end, now }, new);
    lemma_kept_view(v, run, units, Unit::Part { c, end, now }, new);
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
        crate::order::kept(run, units, run.push(new), units.push(Unit::Slot { c })),
{
    if new.slots.contains_key(c) {
        assert(conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q));
    }
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    lemma_explained_push(v, run, units, Unit::Slot { c }, new);
    lemma_kept_view(v, run, units, Unit::Slot { c }, new);
}

/// `none_drew` over one more unit that draws nothing.
proof fn lemma_none_drew_push(
    v: SpecServer,
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    u: Unit,
    new: SpecServer,
)
    requires
        explained(v, run, units),
        none_drew(run0, units0, run, units),
        !draws(u),
    ensures
        none_drew(run0, units0, run.push(new), units.push(u)),
{
    reveal(explained);
    lemma_taken_rest(run, units, u, new);
    lemma_none_drew_trans(run0, units0, run, units, run.push(new), units.push(u));
}

/// A unit's tail (`Units`' `slot_tail`): `vs[0]` the view after the unit's main step, each next view one
/// `Unit::Slot { c }` step.
pub open spec fn slot_tail(c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& vs.len() > 0
    &&& forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs[i], Unit::Slot { c }, vs[i + 1])
}

/// One more `Unit::Slot`, from `v` to `w`, on a run `r0` that goes on from `run` (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_tail_push(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, v0: SpecServer, v: SpecServer, r0: Seq<SpecServer>, u0: Seq<Unit>, w: SpecServer)
    requires
        explained(v, r0, u0),
        ran(run, units, r0, u0, None),
        none_drew(run, units, r0, u0),
        run.len() > 0,
        told_kept(v0, v),
        none_new(v0, v),
        unit_ok(v, Unit::Slot { c }, w),
    ensures
        explained(w, r0.push(w), u0.push(Unit::Slot { c })),
        ran(run, units, r0.push(w), u0.push(Unit::Slot { c }), None),
        none_drew(run, units, r0.push(w), u0.push(Unit::Slot { c })),
        r0.push(w).skip(run.len() - 1) == r0.skip(run.len() - 1).push(w),
        w.hist == v.hist,
        told_kept(v0, w),
        none_new(v0, w),
        crate::order::kept(r0, u0, r0.push(w), u0.push(Unit::Slot { c })),
{
    lemma_unit_preserves_slot(v, r0, u0, c, w);
    assert(none_new(v, w));
    lemma_told_trans(v0, v, w);
    lemma_ran_push(v, r0, u0, Unit::Slot { c }, w, None);
    lemma_none_drew_push(v, run, units, r0, u0, Unit::Slot { c }, w);
    lemma_ran_trans(run, units, r0, u0, r0.push(w), u0.push(Unit::Slot { c }), None, None);
    assert(r0.len() >= run.len()) by { reveal(ran); reveal(ran_part); }
    assert(r0.push(w).skip(run.len() - 1) =~= r0.skip(run.len() - 1).push(w));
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
        ran(run, units, r.0, r.1, None),
        none_drew(run, units, r.0, r.1),
        r.0.skip(run.len() - 1) == vs,
        forall|k: int| units.len() <= k < r.1.len() ==> #[trigger] r.1[k] == (Unit::Slot { c }),
        vs.last().hist == vs[0].hist,
        told_kept(vs[0], vs.last()),
        none_new(vs[0], vs.last()),
        crate::order::kept(run, units, r.0, r.1),
    decreases vs.len(),
{
    hide(unit_step);
    reveal(explained);
    if vs.len() == 1 {
        assert(run.skip(run.len() - 1) =~= vs);
        lemma_told_refl(vs[0]);
        lemma_ran_refl(vs[0], run, units);
        lemma_none_drew_refl(run, units);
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
        assert(ws.last() == vs[i] && ws[0] == vs[0] && vs[i + 1] == vs[n]);
        lemma_tail_push(run, units, c, vs[0], vs[i], r0, u0, vs[n]);
        assert(ws.push(vs[n]) =~= vs);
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

/// The polls before a send gave nothing up but as lost: an open connection's queue still holds no acknowledged packet.
proof fn lemma_chain_counted(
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
        old.slots[slot].q.h3s.conn.v_phase_spec() is Open ==> queue_counted(old.slots[slot].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_phase_spec() is Open ==> queue_counted(chain[i]),
    decreases i,
{
    if i > 0 {
        lemma_chain_counted(old, slot, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i - 1));
        let (p, q) = (chain[i - 1], chain[i]);
        let e = new.hist[old.hist.len() + i - 1];
        if q.h3s.conn.v_phase_spec() is Open {
            assert(p.h3s.conn.v_phase_spec() is Open) by {
                if !(p.h3s.conn.v_phase_spec() is Open) {
                    quictls::qsg::recs::lemma_rec_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
                }
            }
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
            crate::home_lasting::lemma_polls_counted(p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.v_peer_mad_spec(), false);
        }
    }
}

/// Nothing waits in any state a transmit passes through (`quictls::api_spec::qs_step::transmit_step`), if nothing did at the first.
#[verifier::spinoff_prover]
proof fn lemma_chain_waiting(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        none_waiting(old.slots[slot].q),
        sends_chain(old, slot, now, new, chain, paths),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        none_waiting(chain[i]),
    decreases i,
{
    if i > 0 {
        lemma_chain_waiting(old, slot, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i - 1));
        reveal(transmit_step);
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
        now == old.last_now,
        sent_ok(old, slot, now, new),
        sends_chain(old, slot, now, new, chain, paths),
        old.slots.dom().len() <= MAX_CONNS,
        now == old.last_now,
        clock_read(old.hist),
        0 <= i,
        i < new.hist.len() - old.hist.len(),
        old.slots.contains_key(slot),
        chain[i].h3s.conn.v_phase_spec() is Open ==> queue_counted(chain[i]),
        now < u64::MAX && conn_open(chain[i]) ==> paths_served(chain[i], now),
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
    assert(crate::wake::worked_run(a, Unit::Transmit { slot, now }, b)) by {
        reveal(crate::wake::sent_run);
    }
    let c2 = seq![chain[i], chain[i + 1], chain[i + 1]];
    let p2 = seq![paths[i]];
    assert(b.hist[a.hist.len() as int] == new.hist[old.hist.len() + i]);
    assert(paths[i] == p2[0]);
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i));
    assert(a.slots[slot].addrs == old.slots[slot].addrs);
    assert(sent_at(b.hist, a.hist.len() as int, a.slots[slot], now, p2, c2, 0));
    lemma_chain_waiting(old, slot, now, new, chain, paths, i);
    lemma_chain_waiting(old, slot, now, new, chain, paths, i + 1);
    assert(crate::order::chain_ready(c2, now)) by {
        reveal(crate::order::chain_ready);
        assert(c2[1] == c2[2]);
    }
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
        now == old.last_now,
        sent_ok(old, slot, now, new),
        sends_chain(old, slot, now, new, chain, paths),
        transmit_step(chain[chain.len() - 2], now, chain.last(), None, Seq::empty()),
        admitted_ok(old, new),
        now == old.last_now,
        clock_read(old.hist),
        old.slots.contains_key(slot),
        chain[new.hist.len() - old.hist.len()].h3s.conn.v_phase_spec() is Open ==> queue_counted(chain[new.hist.len() - old.hist.len()]),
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
    assert(crate::wake::worked_run(a, Unit::Transmit { slot, now }, new)) by {
        reveal(crate::wake::sent_run);
    }
    let c2 = seq![chain[k], chain[k + 1]];
    let p2 = Seq::<PathId>::empty();
    lemma_chain_waiting(old, slot, now, new, chain, paths, k);
    assert(crate::order::chain_ready(c2, now)) by {
        reveal(crate::order::chain_ready);
    }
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
        now == v.last_now,
        explained(v, run, units),
        sent_ok(v, slot, now, new),
        sends_chain(v, slot, now, new, chain, paths),
        v.slots.dom().len() <= MAX_CONNS,
        clock_read(v.hist),
        0 <= i <= new.hist.len() - v.hist.len(),
        v.slots.contains_key(slot) && v.slots[slot].q.h3s.conn.v_phase_spec() is Open ==> queue_counted(v.slots[slot].q),
        crate::wake::sent_run(v, slot, now, new),
    ensures
        explained(send_view(v, slot, new, chain, i), r.0, r.1),
        ran_part(run, units, r.0, r.1, None),
        units.len() <= r.1.len(),
        forall|j: int| units.len() <= j < r.1.len() ==> #[trigger] r.1[j] == (Unit::Transmit { slot, now }),
        none_drew(run, units, r.0, r.1),
        told_kept(v, send_view(v, slot, new, chain, i)),
        !conn_open(v.slots[slot].q) ==> crate::served_run::dry(r.0, units, r.1),
        !crate::order::early(v, slot, now) ==> crate::order::kept(run, units, r.0, r.1),
        i == 0 ==> r.0 == run && r.1 == units,
    decreases i,
{
    if i == 0 {
        let s0 = send_view(v, slot, new, chain, 0);
        assert(s0.slots =~= v.slots);
        assert(s0.hist =~= v.hist);
        assert(s0 == v);
        lemma_told_refl(v);
        lemma_part_refl(v, run, units);
        lemma_none_drew_refl(run, units);
        crate::served_run::lemma_dry_refl(run, units);
        (run, units)
    } else {
        let (r0, u0) = lemma_sends_prefix(v, run, units, slot, now, new, chain, paths, i - 1);
        assert(v.slots.contains_key(slot));
        lemma_chain_counted(v, slot, now, new, chain, paths, i - 1);
        if now < u64::MAX {
            assert(conn_open(v.slots[slot].q) ==> paths_served(v.slots[slot].q, now)) by {
                reveal(crate::wake::sent_run);
            }
            crate::served_paths::lemma_chain_served(v, slot, now, new, chain, paths, i - 1);
        }
        lemma_send_step(v, slot, now, new, chain, paths, i - 1);
        let s = send_view(v, slot, new, chain, i);
        lemma_explained_push(send_view(v, slot, new, chain, i - 1), r0, u0, Unit::Transmit { slot, now }, s);
        if !crate::order::early(v, slot, now) {
            if now < u64::MAX {
                assert(chain[0] == v.slots[slot].q);
                crate::order::lemma_chain_ready(chain, now, i - 1);
            }
            lemma_kept_view(send_view(v, slot, new, chain, i - 1), r0, u0, Unit::Transmit { slot, now }, s);
        }
        lemma_told_trans(v, send_view(v, slot, new, chain, i - 1), s);
        lemma_part_push(send_view(v, slot, new, chain, i - 1), r0, u0, Unit::Transmit { slot, now }, s, None);
        lemma_none_drew_push(send_view(v, slot, new, chain, i - 1), run, units, r0, u0, Unit::Transmit { slot, now }, s);
        lemma_part_trans(run, units, r0, u0, r0.push(s), u0.push(Unit::Transmit { slot, now }), None, None);
        if !conn_open(v.slots[slot].q) {
            reveal(explained);
            crate::served_run::lemma_chain_shut(v, slot, now, new, chain, paths, i - 1);
            crate::served_run::lemma_dry_push(r0, s, units, u0, Unit::Transmit { slot, now });
        }
        (r0.push(s), u0.push(Unit::Transmit { slot, now }))
    }
}

/// The transmit unit's run steps: one per send, up to `mid` (S7 finding 2), then the poll of the CID updates to `new`.
pub proof fn lemma_unit_preserves_transmit(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    slot: ConnId,
    now: u64,
    mid: SpecServer,
    new: SpecServer,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        sent_ok(v, slot, now, mid),
        polled_out(v, slot, now, mid),
        admitted_ok(v, mid),
        crate::units::polled_on(mid, slot, new),
        run.len() > 0,
        v.slots.dom().len() <= MAX_CONNS,
        clock_read(v.hist),
        v.slots.contains_key(slot) && v.slots[slot].q.h3s.conn.v_phase_spec() is Open ==> queue_counted(v.slots[slot].q),
        crate::wake::sent_run(v, slot, now, mid),
    ensures
        explained(new, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        none_drew(run, units, r.0, r.1),
        // a reset's: the connection sends no more
        !conn_open(v.slots[slot].q) ==> crate::served_run::dry(r.0, units, r.1),
        forall|j: int| units.len() <= j < r.1.len() ==> (#[trigger] r.1[j] is Transmit || r.1[j] is Slot),
        r.1.len() > 1 && swept_at(r.0, r.1, r.1.len() - 2, slot),
        told_kept(v, new),
        all_sent(new.hist, v.hist.len() as int, new.hist.len() as int),
        !crate::order::early(v, slot, now) || crate::order::told_before(units, slot) && mid.hist.len() == v.hist.len()
            ==> crate::order::kept(run, units, r.0, r.1),
{
    let (r0, u0) = lemma_sends_run(v, run, units, slot, now, mid);
    let s = Unit::Slot { c: slot };
    assert(none_new(v, mid));
    lemma_tail_push(run, units, slot, v, mid, r0, u0, new);
    let (r, u) = (r0.push(new), u0.push(s));
    assert(r0.len() == u0.len() + 1 && r0.last() == mid) by {
        reveal(explained);
    }
    let k = u0.len() - 1;
    assert(r[k] == r0[k] && r[k + 1] == mid && r[k + 2] == new && u[k] == u0[k] && u[k + 1] == s);
    assert(swept_at(r, u, k, slot));
    if !conn_open(v.slots[slot].q) {
        crate::served_run::lemma_dry_push(r0, new, units, u0, s);
    }
    (r, u)
}

/// The sends of a transmit unit, to the poll that found nothing more.
proof fn lemma_sends_run(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    slot: ConnId,
    now: u64,
    new: SpecServer,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        sent_ok(v, slot, now, new),
        polled_out(v, slot, now, new),
        admitted_ok(v, new),
        v.slots.dom().len() <= MAX_CONNS,
        clock_read(v.hist),
        v.slots.contains_key(slot) && v.slots[slot].q.h3s.conn.v_phase_spec() is Open ==> queue_counted(v.slots[slot].q),
        crate::wake::sent_run(v, slot, now, new),
    ensures
        explained(new, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        none_drew(run, units, r.0, r.1),
        !conn_open(v.slots[slot].q) ==> crate::served_run::dry(r.0, units, r.1),
        forall|j: int| units.len() <= j < r.1.len() ==> #[trigger] r.1[j] is Transmit,
        r.1.len() > 0 && spent_at(r.0, r.1, r.1.len() - 1, slot),
        told_kept(v, new),
        all_sent(new.hist, v.hist.len() as int, new.hist.len() as int),
        !crate::order::early(v, slot, now) || crate::order::told_before(units, slot) && new.hist.len() == v.hist.len()
            ==> crate::order::kept(run, units, r.0, r.1),
{
    let k = new.hist.len() - v.hist.len();
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(v, slot, now, new, chain, paths) && transmit_step(chain[chain.len() - 2], now, chain.last(), None, Seq::empty());
    lemma_sent_ok_all_sent(v, slot, now, new);
    let (r0, u0) = lemma_sends_prefix(v, run, units, slot, now, new, chain, paths, k);
    assert(v.slots.contains_key(slot));
    lemma_chain_counted(v, slot, now, new, chain, paths, k);
    lemma_send_last(v, slot, now, new, chain, paths);
    lemma_explained_push(send_view(v, slot, new, chain, k), r0, u0, Unit::Transmit { slot, now }, new);
    if !crate::order::early(v, slot, now) || crate::order::told_before(units, slot) && k == 0 {
        if now < u64::MAX && !crate::order::early(v, slot, now) {
            assert(chain[0] == v.slots[slot].q);
            crate::order::lemma_chain_ready(chain, now, k);
        }
        if k == 0 {
            assert(send_view(v, slot, new, chain, 0).slots =~= v.slots);
            assert(send_view(v, slot, new, chain, 0).hist =~= v.hist);
        }
        lemma_kept_view(send_view(v, slot, new, chain, k), r0, u0, Unit::Transmit { slot, now }, new);
    }
    lemma_told_trans(v, send_view(v, slot, new, chain, k), new);
    lemma_part_push(send_view(v, slot, new, chain, k), r0, u0, Unit::Transmit { slot, now }, new, None);
    lemma_none_drew_push(send_view(v, slot, new, chain, k), run, units, r0, u0, Unit::Transmit { slot, now }, new);
    lemma_part_trans(run, units, r0, u0, r0.push(new), u0.push(Unit::Transmit { slot, now }), None, None);
    let (r, u) = (r0.push(new), u0.push(Unit::Transmit { slot, now }));
    assert(r0.len() == u0.len() + 1 && r0.last() == send_view(v, slot, new, chain, k)) by {
        reveal(explained);
        reveal(ran_part);
    }
    assert(r[u.len() - 1] == r0.last() && r[u.len() as int] == new);
    assert(ran(run, units, r, u, None)) by {
        reveal(ran);
        reveal(polls_end);
        assert(spent_at(r, u, u.len() - 1, slot));
    }
    if !conn_open(v.slots[slot].q) {
        crate::served_run::lemma_chain_shut(v, slot, now, new, chain, paths, k);
        crate::served_run::lemma_dry_push(r0, new, units, u0, Unit::Transmit { slot, now });
    }
    (r, u)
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
            match shell_route(old, d, from) {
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
        Unit::Told { c, .. } => Some(c),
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

/// One half of a turn's events: a unit's and its transmit's. All are sends, but that the first may be a `Recv`, of `din`
/// bytes.
pub open spec fn half_hist(h0: Seq<Ev>, h1: Seq<Ev>, din: nat) -> bool {
    let n = h0.len() as int;
    &&& h1.len() >= n
    &&& h1.take(n) == h0
    &&& if h1.len() > n && h1[n] is Recv {
        all_sent(h1, n + 1, h1.len() as int) && h1[n]->Recv_bytes.len() == din
    } else {
        all_sent(h1, n, h1.len() as int) && din == 0
    }
}

/// The shape of one turn's events: a clock read, a random draw, the first half's sends up to `m`, then the second half's.
pub open spec fn turn_shape(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, m: int) -> bool {
    let n = h0.len() as int;
    &&& n + 2 <= m <= h1.len()
    &&& h1.take(n) == h0
    &&& h1[n] matches Ev::Clock { read, now, .. } && now == if read > last_now {
        read
    } else {
        last_now
    }
    &&& h1[n + 1] is Rand
    &&& all_sent(h1, n + 2, m)
    &&& all_sent(h1, m + 1, h1.len() as int)
    &&& h1.len() > m ==> (h1[m] is Recv || h1[m] is Sent)
}

pub proof fn lemma_turn_shape(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, m: int)
    requires
        turn_shape(h0, h1, last_now, m),
    ensures
        turn_events_ok(h0, h1, last_now),
{
    let n = h0.len() as int;
    assert forall|i: int| n + 2 <= i < h1.len() && i != m implies #[trigger] h1[i] is Sent by {}
}

/// The unit's events: none (a timer or backlog step, or nothing received), or a datagram's (`dispatch_hist`).
pub open spec fn unit_hist(h2: Seq<Ev>, h3: Seq<Ev>, din: nat) -> bool {
    ||| h3 == h2 && din == 0
    ||| exists|now: u64, from: Addr, d: Seq<u8>|
        d.len() == din && #[trigger] dispatch_hist(h2, Ev::Recv { now, from, bytes: d }, h3)
}

/// A unit's events, then its transmit's, are a half's.
pub proof fn lemma_half_hist(h2: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>, din: nat)
    requires
        unit_hist(h2, h3, din),
        h4.len() >= h3.len(),
        h4.take(h3.len() as int) == h3,
        all_sent(h4, h3.len() as int, h4.len() as int),
    ensures
        half_hist(h2, h4, din),
        h3.len() >= h2.len(),
        sent_bytes(h4.subrange(h2.len() as int, h4.len() as int)) >= sent_bytes(h4.subrange(h3.len() as int, h4.len() as int)),
{
    let n = h2.len() as int;
    let m = h3.len() as int;
    assert forall|i: int| 0 <= i < m implies #[trigger] h4[i] == h3[i] by {
        assert(h4.take(m)[i] == h4[i]);
    }
    if h3 != h2 {
        let (now, from, d) = choose|now: u64, from: Addr, d: Seq<u8>|
            d.len() == din && #[trigger] dispatch_hist(h2, Ev::Recv { now, from, bytes: d }, h3);
        let e = Ev::Recv { now, from, bytes: d };
        assert(h3.take(n + 1) == h2.push(e));
        assert(h3.take(n + 1)[n] == h3[n]);
        assert(h4[n] == e);
        assert(h4.take(n) =~= h2) by {
            assert forall|i: int| 0 <= i < n implies h4[i] == h2[i] by {
                assert(h3.take(n + 1)[i] == h3[i]);
                assert(h2.push(e)[i] == h2[i]);
            }
        }
        assert forall|i: int| n + 1 <= i < h4.len() implies #[trigger] h4[i] is Sent by {
            if i < m {
                assert(h4[i] == h3[i]);
            }
        }
    }
    lemma_bytes_split(h4, n, m, h4.len() as int);
}

/// A half's bytes received.
proof fn lemma_half_recv(h0: Seq<Ev>, h1: Seq<Ev>, din: nat)
    requires
        half_hist(h0, h1, din),
    ensures
        recv_bytes(h1.subrange(h0.len() as int, h1.len() as int)) == din,
{
    let n = h0.len() as int;
    if h1.len() > n && h1[n] is Recv {
        lemma_bytes_split(h1, n, n + 1, h1.len() as int);
        lemma_all_sent_recv(h1, n + 1, h1.len() as int);
        let one = h1.subrange(n, n + 1);
        assert(one.len() == 1 && one.last() == h1[n]);
        assert(one.drop_last() =~= Seq::<Ev>::empty());
        reveal_with_fuel(recv_bytes, 2);
    } else {
        lemma_all_sent_recv(h1, n, h1.len() as int);
    }
}

/// Datagrams sent, each at most `MAX_DATAGRAM` bytes.
proof fn lemma_sent_max(h: Seq<Ev>, a: int, b: int)
    requires
        0 <= a <= b <= h.len(),
        forall|i: int| a <= i < b ==> (#[trigger] h[i] matches Ev::Sent { bytes, .. } && bytes.len() <= MAX_DATAGRAM),
    ensures
        sent_bytes(h.subrange(a, b)) <= (b - a) * MAX_DATAGRAM,
    decreases b - a,
{
    if b > a {
        lemma_sent_max(h, a, b - 1);
        assert(h.subrange(a, b).drop_last() =~= h.subrange(a, b - 1));
        assert(h.subrange(a, b).last() == h[b - 1]);
        assert((b - 1 - a) * MAX_DATAGRAM + MAX_DATAGRAM == (b - a) * MAX_DATAGRAM) by (nonlinear_arith);
    }
}

/// One transmit sends at most `out_max` bytes.
pub proof fn lemma_sent_ok_max(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        new.hist.len() <= old.hist.len() + MAX_POLL_DGRAMS,
    ensures
        sent_since(old, new) <= out_max(),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    let a = old.hist.len() as int;
    let b = new.hist.len() as int;
    assert forall|i: int| a <= i < b implies (#[trigger] new.hist[i] matches Ev::Sent { bytes, .. } && bytes.len()
        <= MAX_DATAGRAM) by {
        assert(sent_at(new.hist, a, old.slots[slot], now, paths, chain, i - a));
    }
    lemma_sent_max(new.hist, a, b);
    assert((b - a) * MAX_DATAGRAM <= MAX_POLL_DGRAMS * MAX_DATAGRAM) by (nonlinear_arith)
        requires
            b - a <= MAX_POLL_DGRAMS,
    ;
}

/// The turn's events: the clock read and the draw (`h2`), a timer's half (`ht`), then the other's (`h4`).
pub proof fn lemma_turn_accounting(
    h0: Seq<Ev>,
    h2: Seq<Ev>,
    ht: Seq<Ev>,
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
        half_hist(h2, ht, 0),
        all_sent(ht, h2.len() as int, ht.len() as int),
        half_hist(ht, h4, din),
    ensures
        turn_events_ok(h0, h4, last_now),
        h4.take(h2.len() as int) == h2,
        h4.take(h0.len() as int) == h0,
        turn_in(h0, h4) == din,
        turn_out(h0, h4) == sent_bytes(ht.subrange(h2.len() as int, ht.len() as int)) + sent_bytes(
            h4.subrange(ht.len() as int, h4.len() as int),
        ),
{
    let n = h0.len() as int;
    let m = ht.len() as int;
    let z = h4.len() as int;
    assert forall|i: int| 0 <= i < m implies #[trigger] h4[i] == ht[i] by {
        assert(h4.take(m)[i] == h4[i]);
    }
    assert forall|i: int| 0 <= i < n + 2 implies #[trigger] h4[i] == h2[i] by {
        assert(ht.take(n + 2)[i] == ht[i]);
    }
    assert(h4.take(n + 2) =~= h2);
    assert(h4.take(n) =~= h0);
    lemma_bytes_split(h4, n, n + 2, z);
    lemma_bytes_split(h4, n + 2, m, z);
    assert(h4.subrange(n + 2, m) =~= ht.subrange(n + 2, m));
    lemma_half_recv(h2, ht, 0);
    lemma_half_recv(ht, h4, din);
    assert(h4.subrange(n, n + 2) =~= seq![e1, e2]);
    assert(recv_bytes(seq![e1, e2]) == 0 && sent_bytes(seq![e1, e2]) == 0) by {
        reveal_with_fuel(recv_bytes, 3);
        reveal_with_fuel(sent_bytes, 3);
        assert(seq![e1, e2].drop_last() =~= seq![e1]);
        assert(seq![e1].drop_last() =~= Seq::<Ev>::empty());
    }
    assert(turn_shape(h0, h4, last_now, m));
    lemma_turn_shape(h0, h4, last_now, m);
}

// =====================================================================================================================
// T8: the turn's ticks
// =====================================================================================================================

/// `turn` at the end (T1-T8): the run explains the history (T1-T6 through `server_ok`), the turn's events are its two
/// halves' (`turn_events_ok`), and its ticks are at most the halves' sum (`x_two`), which fits `x_turn` of its own bytes at
/// its starting size (T8's Verus half). T7 is `Units::lemma_wf`'s with `lemma_mem_sum`.
pub proof fn lemma_turn_preserves(
    v0: SpecServer,
    v2: SpecServer,
    vt: SpecServer,
    v4: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    due: bool,
    din: nat,
    e1: Ev,
    e2: Ev,
    used: nat,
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
        half_hist(v2.hist, vt.hist, 0),
        all_sent(vt.hist, v2.hist.len() as int, vt.hist.len() as int),
        half_hist(vt.hist, v4.hist, din),
        used <= x_two(due, din, sent_since(v2, vt) + sent_since(vt, v4), v0.size),
    ensures
        server_ok(v4.hist, v4.cfg),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        v4.hist.take(v2.hist.len() as int) == v2.hist,
        used <= x_two(due, turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
{
    lemma_explained_server_ok(v4, run, units);
    lemma_turn_accounting(v0.hist, v2.hist, vt.hist, v4.hist, v0.last_now, din, e1, e2);
    lemma_two_fit(due, din, turn_out(v0.hist, v4.hist), v0.size);
}

} // verus!
