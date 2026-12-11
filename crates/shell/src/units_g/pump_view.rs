//! The backlog unit at the view level (UNITS-C's consumer proof of the pump path, the tightest one): the head slot
//! pumped (`pump_step`), the shell's own calls on it (`shell_moved`, `Unit::Slot`), then either its removal once
//! droppable (N3) or its timer and its requeue (a Closed slot always requeued, N1): `unit_ok` and `slot_tail` hold,
//! `units_inv` is kept (the teardown hook included), and T6's handshake set moves by the one slot (N2).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::slot_tail;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units::units_inv;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::pump_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;

#[cfg(verus_keep_ghost)]
use super::needs::QsNeeds;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_inv;

verus! {

/// The views of the backlog unit: `base` after the pump (the slot at `qs[0]`, the timers and ring final), one view
/// per further call, and the removal when `drop`.
pub open spec fn pump_views(base: SpecServer, c: ConnId, qs: Seq<SpecQuicServer>, mem: nat, drop: bool) -> Seq<
    SpecServer,
> {
    let at = |i: int|
        SpecServer {
            slots: base.slots.insert(c, SpecSlot { q: qs[i], mem: if i == qs.len() - 1 { mem } else { base.slots[c].mem }, ..base.slots[c] }),
            ..base
        };
    let kept = Seq::new(qs.len(), |i: int| at(i));
    if drop {
        kept.push(SpecServer { slots: base.slots.remove(c), ..base })
    } else {
        kept
    }
}

/// The unit's frame for the views after the pump: only slot `c`, its timer and the ring move.
pub open spec fn pump_base(v: SpecServer, c: ConnId, t: Option<u64>, requeue: bool) -> SpecServer {
    SpecServer {
        timers: match t {
            Some(x) => v.timers.insert(c, x),
            None => v.timers.remove(c),
        },
        backlog: if requeue {
            v.backlog.drop_first().push(c)
        } else {
            v.backlog.drop_first()
        },
        ..v
    }
}

/// T6's handshake set after slot `c` alone moved: `c` in or out by its connection's state.
pub proof fn lemma_handshakes_one(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        forall|d: ConnId| d != c ==> (#[trigger] new.slots.contains_key(d) <==> old.slots.contains_key(d)),
        forall|d: ConnId| d != c && #[trigger] old.slots.contains_key(d) ==> new.slots[d].q == old.slots[d].q,
    ensures
        handshakes(new) == if new.slots.contains_key(c) && !new.slots[c].q.v_conn_spec().v_live(PacketKind::OneRtt) {
            handshakes(old).insert(c)
        } else {
            handshakes(old).remove(c)
        },
{
    let h = if new.slots.contains_key(c) && !new.slots[c].q.v_conn_spec().v_live(PacketKind::OneRtt) {
        handshakes(old).insert(c)
    } else {
        handshakes(old).remove(c)
    };
    assert(handshakes(new) =~= h);
}

/// The pump itself: the first view is one `Unit::Pump` step.
proof fn lemma_pump_first(
    v: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    qs: Seq<SpecQuicServer>,
    mem: nat,
    drop: bool,
    t: Option<u64>,
    requeue: bool,
)
    requires
        units_inv(v),
        v.backlog.len() > 0,
        c == v.backlog[0],
        !v.backlog.drop_first().contains(c),
        qs.len() > 0,
        pump_step(v.slots[c].q, now, rnd, qs[0], ev, prog),
        forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] shell_moved(qs[i], qs[i + 1]),
        mem <= mem_conn(),
        drop ==> slot_droppable(qs.last()) && t is None && !requeue,
        !drop && qs.last().v_conn_spec().v_phase_spec() is Closed ==> requeue,
    ensures
        unit_ok(v, Unit::Pump { now, rnd }, pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop)[0]),
{
    let vs = pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop);
    assert(v.backlog.contains(c));
    assert(v.slots.contains_key(c));
    assert(vs[0].slots[c].q == qs[0]);
    assert(units_frame(v, vs[0], Some(c)));
    assert(vs[0].slots.dom() =~= v.slots.dom());
    assert(v.backlog.contains(c) && v.slots.contains_key(c) && vs[0].slots.contains_key(c) && pump_step(
        v.slots[c].q,
        now,
        rnd,
        vs[0].slots[c].q,
        ev,
        prog,
    ) && units_frame(v, vs[0], Some(c)) && vs[0].hist == v.hist);
    let u = Unit::Pump { now, rnd };
    assert(u matches Unit::Pump { now: n2, rnd: r2 } && n2 == now && r2 == rnd);
    assert(unit_step(v, u, vs[0]));
    assert(admitted_ok(v, vs[0]));
}

/// The shell's own calls: each further view is one `Unit::Slot` step.
proof fn lemma_pump_tail(
    v: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    qs: Seq<SpecQuicServer>,
    mem: nat,
    drop: bool,
    t: Option<u64>,
    requeue: bool,
)
    requires
        units_inv(v),
        v.backlog.len() > 0,
        c == v.backlog[0],
        !v.backlog.drop_first().contains(c),
        qs.len() > 0,
        pump_step(v.slots[c].q, now, rnd, qs[0], ev, prog),
        forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] shell_moved(qs[i], qs[i + 1]),
        mem <= mem_conn(),
        drop ==> slot_droppable(qs.last()) && t is None && !requeue,
        !drop && qs.last().v_conn_spec().v_phase_spec() is Closed ==> requeue,
    ensures
        slot_tail(c, pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop)),
{
    let vs = pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop);
    let n = qs.len() as int;
    assert(v.slots.contains_key(c)) by {
        assert(v.backlog.contains(c));
    }
    assert forall|i: int| 0 <= i < vs.len() - 1 implies #[trigger] unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]) by {
        assert(vs[i].slots.dom() =~= v.slots.dom());
        if i < n - 1 {
            assert(shell_moved(qs[i], qs[i + 1]));
            assert(vs[i + 1].slots.dom() =~= v.slots.dom());
            assert(slot_step(vs[i], c, vs[i + 1]));
        } else {
            assert(vs[i].slots[c].q == qs.last());
            assert(vs[i + 1].slots.dom() =~= v.slots.dom().remove(c));
            assert(slot_step(vs[i], c, vs[i + 1]));
            vstd::set_lib::lemma_len_subset(vs[i + 1].slots.dom(), v.slots.dom());
        }
        assert(admitted_ok(vs[i], vs[i + 1]));
    }
}

/// The last view keeps `units_inv` (the teardown hook included) and moves T6's set by slot `c` alone.
proof fn lemma_pump_last(
    v: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    qs: Seq<SpecQuicServer>,
    mem: nat,
    drop: bool,
    t: Option<u64>,
    requeue: bool,
)
    requires
        units_inv(v),
        v.backlog.len() > 0,
        c == v.backlog[0],
        !v.backlog.drop_first().contains(c),
        qs.len() > 0,
        pump_step(v.slots[c].q, now, rnd, qs[0], ev, prog),
        forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] shell_moved(qs[i], qs[i + 1]),
        mem <= mem_conn(),
        drop ==> slot_droppable(qs.last()) && t is None && !requeue,
        !drop && qs.last().v_conn_spec().v_phase_spec() is Closed ==> requeue,
    ensures
        units_inv(pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop).last()),
        pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop).last().slots.contains_key(c) == !drop,
        handshakes(pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop).last()) == if !drop
            && !qs.last().v_conn_spec().v_live(PacketKind::OneRtt) {
            handshakes(v).insert(c)
        } else {
            handshakes(v).remove(c)
        },
{
    let w = pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop).last();
    assert(v.backlog.contains(c));
    assert(v.slots.contains_key(c));
    assert(w.slots.dom().finite() && w.slots.dom().subset_of(v.slots.dom())) by {
        assert(w.slots.dom() =~= v.slots.dom() || w.slots.dom() =~= v.slots.dom().remove(c));
    }
    vstd::set_lib::lemma_len_subset(w.slots.dom(), v.slots.dom());
    assert(mem_ok(w));
    assert forall|i: int| 0 <= i < w.backlog.len() implies w.slots.contains_key(#[trigger] w.backlog[i]) by {
        if i < v.backlog.len() - 1 {
            assert(w.backlog[i] == v.backlog[i + 1]);
            assert(v.backlog.drop_first().contains(w.backlog[i]));
        }
    }
    assert forall|d: ConnId| #[trigger] w.slots.contains_key(d) && w.slots[d].q.v_conn_spec().v_phase_spec() is Closed
        implies w.backlog.contains(d) by {
        if d == c {
            assert(w.backlog.last() == c);
        } else {
            assert(v.backlog.contains(d));
            let k = choose|k: int| 0 <= k < v.backlog.len() && v.backlog[k] == d;
            assert(k > 0);
            assert(w.backlog[k - 1] == d);
        }
    }
    assert(units_inv(w));
    lemma_handshakes_one(v, w, c);
}

/// The backlog unit's views meet `Units::pump`'s relations and keep `units_inv`.
pub proof fn lemma_pump_unit<'a, S: QsNeeds<'a>>(
    v: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    qs: Seq<SpecQuicServer>,
    mem: nat,
    drop: bool,
    t: Option<u64>,
    requeue: bool,
) -> (vs: Seq<SpecServer>)
    requires
        units_inv(v),
        v.backlog.len() > 0,
        c == v.backlog[0],
        !v.backlog.drop_first().contains(c),
        qs.len() > 0,
        pump_step(v.slots[c].q, now, rnd, qs[0], ev, prog),
        forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] shell_moved(qs[i], qs[i + 1]),
        mem <= mem_conn(),
        // N8's premises: the drop is decided by what the shell can see (Closed, retired, drained, polled)
        drop ==> qs_inv(qs.last()) && qs.last().v_conn_spec().v_phase_spec() is Closed
            && qs.last().v_conn_spec().v_closed_retired() && !qs.last().v_has_backlog_spec()
            && qs.last().v_conn_spec().v_updates_spec().len() == 0 && t is None && !requeue,
        !drop && qs.last().v_conn_spec().v_phase_spec() is Closed ==> requeue,
    ensures
        // the pump adds no path (N7): every path the connection may send on keeps the shell's address
        S::qs_paths(qs[0]).subset_of(S::qs_paths(v.slots[c].q)),
        // the unit's calls fit its share (`costs::lemma_pump_cost`, rule 7)
        quictls::api::x_qs_bytes(
            3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + crate::units_g::needs::QS_EVENTS_CAP as nat,
            v.slots[c].mem,
        ) + crate::units_g::costs::x_finish() <= x_pump(v.size),
        vs == pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop),
        unit_ok(v, Unit::Pump { now, rnd }, vs[0]),
        slot_tail(c, vs),
        units_inv(vs.last()),
        vs.last().slots.contains_key(c) == !drop,
        handshakes(vs.last()) == if !drop && !qs.last().v_conn_spec().v_live(PacketKind::OneRtt) {
            handshakes(v).insert(c)
        } else {
            handshakes(v).remove(c)
        },
{
    if drop {
        S::lemma_drained_droppable(qs.last());
    }
    assert(pump_step(v.slots[c].q, now, rnd, qs[0], ev, prog));
    S::lemma_paths(v.slots[c].q, qs[0], 0);
    lemma_pump_first(v, c, now, rnd, ev, prog, qs, mem, drop, t, requeue);
    lemma_pump_tail(v, c, now, rnd, ev, prog, qs, mem, drop, t, requeue);
    lemma_pump_last(v, c, now, rnd, ev, prog, qs, mem, drop, t, requeue);
    lemma_theorem_mem_values();
    assert(v.slots.contains_key(c)) by {
        assert(v.backlog.contains(c));
    }
    crate::units_g::costs::lemma_pump_cost(v.size, v.slots[c].mem, 0, 0);
    pump_views(pump_base(v, c, t, requeue), c, qs, mem, drop)
}

} // verus!
