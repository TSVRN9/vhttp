//! A unit's views at the view level (UNITS-C, UNITS-2): the main step on slot `c`, then the shell's own calls on it
//! (`Unit::Slot`), then its removal when droppable. `tail_views` builds them from what the exec saw: `base` holds
//! everything final but the connection and the table (`qs`, `ts`: one entry per call, the main call's first), so the
//! timer, the backlog ring, the slot's memory and the history are final from the main step's view on (`units_frame`
//! lets slot `c`'s timer and the ring move in any step).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::slot_tail;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units::{request_met, slot_inv, slots_inv, tail_served, torn, unit_served, units_inv, work_due};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_req_due;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_step_remove_conn;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecTable, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The shell's calls after the main step: each moves the connection by one of the shell's relations and the table by
/// its CID poll only (`route_by_poll`, T1's (a)), each response with its request's authority judged by `names`.
pub open spec fn tail_chain(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId) -> bool {
    &&& qs.len() > 0 && qs.len() == ts.len()
    &&& forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] route_by_poll(qs[i], qs[i + 1], c, ts[i], ts[i + 1])
        && authority_judged(names, qs[i], qs[i + 1])
}

pub open spec fn kept_view(base: SpecServer, c: ConnId, q: SpecQuicServer, t: SpecTable) -> SpecServer {
    SpecServer { slots: base.slots.insert(c, SpecSlot { q, ..base.slots[c] }), route: t, ..base }
}

pub open spec fn drop_view(base: SpecServer, c: ConnId, td: SpecTable) -> SpecServer {
    SpecServer { slots: base.slots.remove(c), route: td, size: (base.size - 1) as nat, ..base }
}

/// N8's premise (`quictls::api::lemma_drained_droppable`, with `qs_inv` and `conn_inv` from `lemma_wf`): a Closed,
/// retired connection with nothing backlogged, its CID updates polled and its reset tokens in sync, which is droppable.
pub open spec fn drained(q: SpecQuicServer) -> bool {
    &&& torn(q)
    &&& !q.v_has_backlog_spec()
}

/// What the shell's own calls `qs` did: the next request answered, unless none was due before one of them; a connection
/// Closed at their start is retired, its CID updates polled.
#[verifier::opaque]
pub open spec fn tail_done(qs: Seq<SpecQuicServer>) -> bool {
    &&& exists|j: int| 0 <= j < qs.len() && #[trigger] met_at(qs, j)
    &&& qs[0].v_conn_spec().v_phase_spec() is Closed ==> torn(qs.last()) && !qs.last().v_conn_spec().v_td_pending()
}

pub open spec fn met_at(qs: Seq<SpecQuicServer>, j: int) -> bool {
    !h3s_req_due(qs[j].h3s) || j + 1 < qs.len() && shell_answered(qs[j], qs[j + 1])
}

/// The views `vs` show slot `c`'s connection as `qs` has it.
#[verifier::opaque]
pub open spec fn tail_shows(c: ConnId, qs: Seq<SpecQuicServer>, vs: Seq<SpecServer>) -> bool {
    &&& 0 < qs.len() <= vs.len()
    &&& forall|j: int| 0 <= j < qs.len() ==> (#[trigger] vs[j]).slots.contains_key(c) && vs[j].slots[c].q == qs[j]
}

pub proof fn lemma_tail_shows(base: SpecServer, c: ConnId, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, drop: bool, td: SpecTable)
    requires
        qs.len() > 0,
    ensures
        tail_shows(c, qs, tail_views(base, c, qs, ts, drop, td)),
{
    reveal(tail_shows);
    let vs = tail_views(base, c, qs, ts, drop, td);
    assert forall|j: int| 0 <= j < qs.len() implies (#[trigger] vs[j]).slots.contains_key(c) && vs[j].slots[c].q == qs[j] by {
        assert(vs[j] == kept_view(base, c, qs[j], ts[j]));
    }
}

/// `tail_served` of a backlog step whose slot is gone, or stays because it is not drained.
pub proof fn lemma_tail_served(c: ConnId, qs: Seq<SpecQuicServer>, vs: Seq<SpecServer>)
    requires
        tail_done(qs),
        tail_shows(c, qs, vs),
        vs.last().slots.contains_key(c) ==> vs.last().slots[c].q == qs.last() && !drained(qs.last()),
    ensures
        tail_served(c, vs),
{
    reveal(tail_done);
    reveal(tail_shows);
    reveal(tail_served);
    let j = choose|j: int| 0 <= j < qs.len() && #[trigger] met_at(qs, j);
    assert(vs[j].slots[c].q == qs[j]);
    if j + 1 < qs.len() {
        assert(vs[j + 1].slots[c].q == qs[j + 1]);
    }
    assert(request_met(c, vs, j));
    assert(vs[0].slots[c].q == qs[0]);
}

/// `unit_served` of a unit that worked on slot `c`.
pub proof fn lemma_unit_served(old: SpecServer, c: ConnId, qs: Seq<SpecQuicServer>, vs: Seq<SpecServer>)
    requires
        tail_done(qs),
        tail_shows(c, qs, vs),
        units_frame(old, vs.last(), Some(c)),
    ensures
        unit_served(old, c, vs),
{
    reveal(tail_done);
    reveal(tail_shows);
    reveal(unit_served);
    crate::flushed::lemma_others_frame(old, Some(c), vs.last());
    let j = choose|j: int| 0 <= j < qs.len() && #[trigger] met_at(qs, j);
    assert(vs[j].slots[c].q == qs[j]);
    if j + 1 < qs.len() {
        assert(vs[j + 1].slots[c].q == qs[j + 1]);
    }
    assert(request_met(c, vs, j));
}

/// The unit's views from its main step on: one per call on slot `c`, then, with `drop`, the slot removed (table `td`).
pub open spec fn tail_views(
    base: SpecServer,
    c: ConnId,
    qs: Seq<SpecQuicServer>,
    ts: Seq<SpecTable>,
    drop: bool,
    td: SpecTable,
) -> Seq<SpecServer> {
    let kept = Seq::new(qs.len(), |i: int| kept_view(base, c, qs[i], ts[i]));
    if drop {
        kept.push(drop_view(base, c, td))
    } else {
        kept
    }
}

/// `base` against the view `old` before the unit: every other slot and timer and the settings unchanged, slot `c`
/// present (new or not), its size the slot count.
pub open spec fn base_ok(old: SpecServer, base: SpecServer, c: ConnId) -> bool {
    &&& base.cfg == old.cfg && base.stop == old.stop && base.last_now == old.last_now
    &&& base.slots.contains_key(c)
    &&& base.slots.dom() == old.slots.dom().insert(c)
    &&& base.slots.dom().len() <= MAX_CONNS
    &&& base.size == base.slots.dom().len()
    &&& forall|d: ConnId| d != c && #[trigger] old.slots.contains_key(d) ==> base.slots[d] == old.slots[d]
    &&& forall|d: ConnId| d != c ==> (#[trigger] base.timers.contains_key(d) <==> old.timers.contains_key(d))
    &&& forall|d: ConnId| d != c && #[trigger] old.timers.contains_key(d) ==> base.timers[d] == old.timers[d]
    &&& backlog_kept(old.backlog, base.backlog, Some(c))
}

/// The removal's premises: droppable, its timer gone, its table entries dropped, and the ring not naming it.
pub open spec fn drop_ok(base: SpecServer, c: ConnId, q: SpecQuicServer, t: SpecTable, td: SpecTable) -> bool {
    &&& slot_droppable(q)
    &&& !base.timers.contains_key(c)
    &&& !base.backlog.contains(c)
    &&& route_step_remove_conn(t, td, c)
}

pub proof fn lemma_route_shell(a: SpecQuicServer, b: SpecQuicServer, c: ConnId, t0: SpecTable, t1: SpecTable)
    requires
        route_by_poll(a, b, c, t0, t1),
    ensures
        shell_moved(a, b),
{
}

/// One more call in the chain.
pub proof fn lemma_chain_push(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId, q: SpecQuicServer, t: SpecTable)
    requires
        tail_chain(names, qs, ts, c),
        route_by_poll(qs.last(), q, c, ts.last(), t),
        authority_judged(names, qs.last(), q),
    ensures
        tail_chain(names, qs.push(q), ts.push(t), c),
        qs.push(q)[0] == qs[0],
        ts.push(t)[0] == ts[0],
{
    hide(route_by_poll);
    let q2 = qs.push(q);
    let t2 = ts.push(t);
    let n = qs.len() as int;
    assert forall|i: int| 0 <= i < q2.len() - 1 implies #[trigger] route_by_poll(q2[i], q2[i + 1], c, t2[i], t2[i + 1])
        && authority_judged(names, q2[i], q2[i + 1]) by {
        if i < qs.len() - 1 {
            assert(route_by_poll(qs[i], qs[i + 1], c, ts[i], ts[i + 1]));
            assert(q2[i] == qs[i] && q2[i + 1] == qs[i + 1] && t2[i] == ts[i] && t2[i + 1] == ts[i + 1]);
        } else {
            assert(i == n - 1 && q2[i] == qs.last() && q2[i + 1] == q && t2[i] == ts.last() && t2[i + 1] == t);
        }
    }
    assert(q2.len() == t2.len());
}

/// The shell's calls keep the handshake deadline.
pub proof fn lemma_chain_hs(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId)
    requires
        tail_chain(names, qs, ts, c),
    ensures
        quictls::api::accept_kept(qs[0], qs.last()),
    decreases qs.len(),
{
    let n = qs.len() as int;
    if n > 1 {
        let (q2, t2) = (qs.drop_last(), ts.drop_last());
        assert forall|i: int| 0 <= i < q2.len() - 1 implies #[trigger] route_by_poll(q2[i], q2[i + 1], c, t2[i], t2[i + 1])
            && authority_judged(names, q2[i], q2[i + 1]) by {
            assert(route_by_poll(qs[i], qs[i + 1], c, ts[i], ts[i + 1]));
        }
        lemma_chain_hs(names, q2, t2, c);
        assert(route_by_poll(qs[n - 2], qs[n - 2 + 1], c, ts[n - 2], ts[n - 2 + 1]));
        quictls::api::lemma_accept_kept(qs[n - 2], qs[n - 1]);
    }
}

/// A slot's deadline is its start's and its reset key the server's (`units_inv`), kept by a call that keeps the connection's.
pub proof fn lemma_slot_at(v: SpecServer, c: ConnId, q: SpecQuicServer)
    requires
        units_inv(v),
        v.slots.contains_key(c),
        quictls::api::accept_kept(v.slots[c].q, q),
    ensures
        slot_from(v.cfg.reset_key, SpecSlot { q, ..v.slots[c] }),
{
    reveal(slots_inv);
}

/// `units_inv` gives every slot what it keeps from its start (`slot_from`).
pub proof fn lemma_slots_at(v: SpecServer)
    requires
        units_inv(v),
    ensures
        slots_at(v),
{
    reveal(slots_inv);
}

/// Every view after the main step is one `Unit::Slot { c }` step from the one before.
pub proof fn lemma_tail_slot(
    base: SpecServer,
    c: ConnId,
    qs: Seq<SpecQuicServer>,
    ts: Seq<SpecTable>,
    drop: bool,
    td: SpecTable,
)
    requires
        base.slots.contains_key(c),
        base.slots.dom().finite(),
        base.slots.dom().len() <= MAX_CONNS,
        tail_chain(cert_names(base.cfg), qs, ts, c),
        drop ==> drop_ok(base, c, qs.last(), ts.last(), td),
    ensures
        slot_tail(c, tail_views(base, c, qs, ts, drop, td)),
{
    let vs = tail_views(base, c, qs, ts, drop, td);
    let n = qs.len() as int;
    assert forall|i: int| 0 <= i < vs.len() - 1 implies #[trigger] unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]) by {
        assert(vs[i] == kept_view(base, c, qs[i], ts[i]));
        assert(vs[i].slots.dom() =~= base.slots.dom());
        if i < n - 1 {
            assert(vs[i + 1] == kept_view(base, c, qs[i + 1], ts[i + 1]));
            assert(route_by_poll(qs[i], qs[i + 1], c, ts[i], ts[i + 1]));
            lemma_route_shell(qs[i], qs[i + 1], c, ts[i], ts[i + 1]);
            assert(vs[i + 1].slots.dom() =~= base.slots.dom());
            assert(slot_step(vs[i], c, vs[i + 1]));
        } else {
            assert(vs[i + 1] == drop_view(base, c, td));
            assert(vs[i].slots[c].q == qs.last());
            assert(vs[i + 1].slots.dom() =~= base.slots.dom().remove(c));
            assert(slot_step(vs[i], c, vs[i + 1]));
            vstd::set_lib::lemma_len_subset(vs[i + 1].slots.dom(), base.slots.dom());
        }
        assert(admitted_ok(vs[i], vs[i + 1]));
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

/// The unit's last view keeps `units_inv` (the teardown hook included), frames every other slot, and moves T6's set by
/// slot `c` alone.
pub proof fn lemma_tail_end(
    old: SpecServer,
    base: SpecServer,
    c: ConnId,
    qs: Seq<SpecQuicServer>,
    ts: Seq<SpecTable>,
    drop: bool,
    td: SpecTable,
)
    requires
        units_inv(old),
        old.slots.dom().finite(),
        base_ok(old, base, c),
        qs.len() > 0 && qs.len() == ts.len(),
        base.slots[c].mem <= mem_conn(),
        base.backlog.len() <= MAX_CONNS,
        forall|i: int| 0 <= i < base.backlog.len() ==> base.slots.contains_key(#[trigger] base.backlog[i]),
        forall|d: ConnId| #[trigger] old.slots.contains_key(d) && d != c && work_due(old.slots[d].q)
            ==> base.backlog.contains(d),
        !drop && work_due(qs.last()) ==> base.backlog.contains(c),
        drop ==> !base.timers.contains_key(c) && !base.backlog.contains(c),
        !drop ==> slot_inv(old.cfg.reset_key, SpecSlot { q: qs.last(), ..base.slots[c] }, c, base.timers),
    ensures
        ({
            let w = tail_views(base, c, qs, ts, drop, td).last();
            &&& units_inv(w)
            &&& w.slots.dom().finite()
            &&& w.size == w.slots.dom().len()
            &&& w.slots.contains_key(c) == !drop
            &&& units_frame(old, w, Some(c))
            &&& units_frame(old, tail_views(base, c, qs, ts, drop, td)[0], Some(c))
            &&& handshakes(w) == if !drop && !qs.last().v_conn_spec().v_live(PacketKind::OneRtt) {
                handshakes(old).insert(c)
            } else {
                handshakes(old).remove(c)
            }
        }),
{
    let vs = tail_views(base, c, qs, ts, drop, td);
    let w = vs.last();
    let k = kept_view(base, c, qs.last(), ts.last());
    assert(vs[0] == kept_view(base, c, qs[0], ts[0]));
    assert(vs[0].slots.dom() =~= base.slots.dom());
    assert(k.slots.dom() =~= base.slots.dom());
    if drop {
        assert(w == drop_view(base, c, td));
        assert(w.slots.dom() =~= base.slots.dom().remove(c));
    } else {
        assert(w == k);
    }
    assert(base.slots.dom().finite());
    assert(w.slots.dom().finite());
    assert(w.size == w.slots.dom().len());
    vstd::set_lib::lemma_len_subset(w.slots.dom(), base.slots.dom());
    assert(mem_ok(w)) by {
        assert forall|d: ConnId| #[trigger] w.slots.contains_key(d) implies w.slots[d].mem <= mem_conn() by {
            if d != c {
                assert(old.slots.contains_key(d));
            }
        }
    }
    lemma_theorem_mem_values();
    assert(w.slots.dom().len() <= base.slots.dom().len());
    assert(w.size <= n_max());
    assert forall|d: ConnId| #[trigger] w.timers.contains_key(d) implies w.slots.contains_key(d) by {
        if d != c {
            assert(old.timers.contains_key(d));
        }
    }
    assert forall|i: int| 0 <= i < w.backlog.len() implies w.slots.contains_key(#[trigger] w.backlog[i]) by {
        assert(base.slots.contains_key(base.backlog[i]));
        if drop {
            assert(base.backlog.contains(base.backlog[i]));
        }
    }
    assert forall|d: ConnId| #[trigger] w.slots.contains_key(d) && work_due(w.slots[d].q)
        implies w.backlog.contains(d) by {
        if d != c {
            assert(old.slots.contains_key(d));
        }
    }
    assert(slots_inv(w.cfg.reset_key, w.slots, w.timers)) by {
        reveal(slots_inv);
        assert forall|d: ConnId| #[trigger] w.slots.contains_key(d) implies slot_inv(w.cfg.reset_key, w.slots[d], d, w.timers) by {
            if d != c {
                assert(old.slots.contains_key(d));
            }
        }
    }
    assert(units_inv(w));
    lemma_handshakes_one(old, w, c);
}

} // verus!
