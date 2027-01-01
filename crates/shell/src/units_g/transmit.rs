//! The transmit unit (UNITS-2): slot `slot`'s datagrams, each sent to its path's address and
//! recorded with the result `send` gave (`sent_ok`), until the connection has nothing to send (`polled_out`), at most
//! `MAX_POLL_DGRAMS` of them by the connection's own measure (`v_poll_left`), so no cap is needed;
//! then the slot's bookkeeping (`settle`: its timer re-armed, T6's flag, the ring); last, the poll of its CID updates (`slot_poll`).
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::told_token::silent;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::units_g::costs::x_silent;
use vstd::prelude::*;

use super::costs::*;
use super::impl_units::*;
use super::needs::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use super::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_resets::tokens_held;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_view::qs_paths_same;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::slot_paths::*;
use super::state::*;
#[cfg(verus_keep_ghost)]  // lemmas: erased in a plain build
use super::slot_poll::lemma_poll_room;
use super::tail::settle;
#[cfg(verus_keep_ghost)]
use super::events::lemma_ev_drop_values;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use quic::conn::v_rec_measure;

#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
use crate::io::Io;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;
#[cfg(verus_keep_ghost)]
use crate::served_paths::{lemma_served_counted, paths_served};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use byteq::budget::Budget;
use quic::api::route::RouteApi;
#[allow(unused_imports)]
use quic::datagram::{PathId, MAX_DATAGRAM};
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quic::conn::{lemma_poll_bound, MAX_POLL_DGRAMS};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutDatagram;
use quictls::api::QuicServerApi;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_poll_close, qs_updated, qs_tx_kp};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use crate::wake::{armed, lemma_ready_timer, lemma_transmit_later, ready, sent_later};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
#[cfg(verus_keep_ghost)]
use quictls::api::accept_kept;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::m_cids;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

#[cfg(verus_keep_ghost)]
use crate::wire::{got_of, sent_of};

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::kept;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;

verus! {

/// Every timer later than `t` before is later than `t` after (RFC 9002 §6.2: a record processed arms no timer).
#[verifier::opaque]
pub open spec fn ready_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& forall|t: u64| #[trigger] ready(a, t) ==> ready(b, t)
    // and what a send needs (`served_paths::may_send`)
    &&& forall|t: u64| #[trigger] paths_served(a, t) ==> paths_served(b, t)
    &&& !conn_open(a) ==> !conn_open(b)
    // nor is the wait after a refused draw moved (RFC 9000 §5.1.1), or a closed connection opened
    &&& b.h3s.conn.redraw_at == a.h3s.conn.redraw_at
    &&& b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open
}

/// What a counted record keeps of a slot's connection `a` as it is in `b`.
pub open spec fn count_kept<'a, S: QsNeeds<'a>>(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& quictls::api::accept_kept(a, b)
    &&& S::cid_routed(b) == S::cid_routed(a)
    &&& S::cid_clean(b) == S::cid_clean(a)
    &&& rested::<S>(a) ==> rested::<S>(b)
    &&& tokens_held(a.v_conn_spec()) ==> tokens_held(b.v_conn_spec())
    &&& qs_paths_same(a, b)
    // a connection that sends nothing more stays so
    &&& crate::told_token::silent(a) ==> crate::told_token::silent(b)
}

/// `v0` with slot `c`'s connection at `q`.
pub open spec fn counted(v0: SpecServer, c: ConnId, q: SpecQuicServer, mem: nat) -> SpecServer {
    SpecServer { slots: v0.slots.insert(c, SpecSlot { q, mem, ..v0.slots[c] }), ..v0 }
}

/// What emptying `slot`'s queue keeps: only that slot, its timer and the ring move, and no timer of its connection is armed earlier.
#[verifier::opaque]
pub open spec fn drain_ok(old: SpecServer, slot: ConnId, new: SpecServer) -> bool {
    &&& old.slots.contains_key(slot) && new.slots.contains_key(slot)
    &&& new.hist == old.hist && new.cfg == old.cfg && new.last_now == old.last_now && new.stop == old.stop && new.size == old.size
    &&& new.route == old.route
    &&& ready_kept(old.slots[slot].q, new.slots[slot].q)
    &&& crate::told_token::silent(old.slots[slot].q) ==> crate::told_token::silent(new.slots[slot].q)
    &&& new.slots[slot].addrs == old.slots[slot].addrs && new.slots[slot].started == old.slots[slot].started
    &&& units_frame(old, new, Some(slot))
    &&& crate::fair::ring_grew(old.backlog, new.backlog)
}

/// From `old` to `new` by `vs`, one `Unit::Slot` step for each record counted on `slot`, none left.
pub open spec fn drained_to(old: SpecServer, slot: ConnId, vs: Seq<SpecServer>, new: SpecServer) -> bool {
    &&& vs.len() > 0 && vs[0] == old && vs.last() == new
    &&& forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs[i], Unit::Slot { c: slot }, vs[i + 1])
    &&& drain_ok(old, slot, new)
    &&& !quic::conn::v_has_records(new.slots[slot].q.v_conn_spec())
}

proof fn lemma_drain_budget(i: nat)
    requires
        i <= 2 * quic::api::recovery::MAX_RECORDS,
    ensures
        i * (quic::api::cost::x_conn(0) + quictls::api::x_qs_count()) + quic::api::cost::x_conn(0) + quictls::api::x_qs_count()
            <= x_drain_loop() - 2,
{
    let u = quic::api::cost::x_conn(0) + quictls::api::x_qs_count();
    let m = 2 * quic::api::recovery::MAX_RECORDS;
    assert(i * u <= m * u) by (nonlinear_arith)
        requires
            i <= m,
    ;
}

/// `settle` after the last record counted: the same `Unit::Slot` step ends at the view with the timer and the ring moved.
proof fn lemma_drain_step(v0: SpecServer, slot: ConnId, prev: SpecServer, q: SpecQuicServer, mem: nat, w: SpecServer)
    requires
        v0.slots.contains_key(slot),
        v0.slots.dom().len() <= MAX_CONNS,
        prev.timers == v0.timers && prev.backlog == v0.backlog && units_frame(v0, prev, Some(slot)),
        unit_ok(prev, Unit::Slot { c: slot }, counted(v0, slot, q, mem)),
        units_frame(v0, w, Some(slot)),
        w == (SpecServer { timers: w.timers, backlog: w.backlog, ..counted(v0, slot, q, mem) }),
    ensures
        unit_ok(prev, Unit::Slot { c: slot }, w),
{
    let m = counted(v0, slot, q, mem);
    assert(slot_step(prev, slot, m));
    assert(prev.slots.contains_key(slot));
    assert(prev.slots.dom() =~= v0.slots.dom());
    assert(w.slots.dom() =~= m.slots.dom());
    assert(slot_step(prev, slot, w));
}

/// A chain of `Unit::Slot` steps whose last view is replaced by one the step before also reaches.
proof fn lemma_chain_end(c: ConnId, vs: Seq<SpecServer>, w: SpecServer)
    requires
        vs.len() > 1,
        forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]),
        unit_ok(vs[vs.len() - 2], Unit::Slot { c }, w),
    ensures
        forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs.update(vs.len() - 1, w)[i], Unit::Slot { c }, vs.update(vs.len() - 1, w)[i + 1]),
{
    let n = vs.len() - 1;
    let u = vs.update(n, w);
    assert forall|k: int| 0 <= k < n implies #[trigger] unit_ok(u[k], Unit::Slot { c }, u[k + 1]) by {
        if k < n - 1 {
            assert(unit_ok(vs[k], Unit::Slot { c }, vs[k + 1]));
        }
    }
}

/// A counted record keeps the slot, and is one of the shell's calls on it.
proof fn lemma_count_kept<'a, S: QsNeeds<'a>>(q0: SpecQuicServer, q: SpecQuicServer, q2: SpecQuicServer, names: Seq<Seq<u8>>)
    requires
        count_kept::<S>(q0, q),
        ready_kept(q0, q),
        quictls::api::qs_count_step(q, q2),
        conn_inv(q2.v_conn_spec()),
    ensures
        count_kept::<S>(q0, q2),
        ready_kept(q0, q2),
        shell_moved(q, q2),
        shell_sent(q, q2),
        authority_judged(names, q, q2),
{
    assert(shell_sent(q, q2));
    assert(shell_moved(q, q2));
    assert(authority_judged(names, q, q2));
    if crate::told_token::silent(q) {
        crate::told_token::lemma_shell_keeps_silent(q, q2);
    }
    quictls::api::lemma_accept_kept(q, q2);
    S::lemma_routed(q, q2, arbitrary(), arbitrary(), arbitrary(), 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(),
        arbitrary(), arbitrary(), arbitrary());
    S::lemma_issues(q, q2, arbitrary(), arbitrary(), 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(),
        arbitrary(), arbitrary());
    if rested::<S>(q) {
        lemma_rested_kept::<S>(q, q2);
    }
    lemma_qsg_paths(q, q2, arbitrary());
    assert(quictls::api::accept_kept(q0, q2));
    assert(S::cid_routed(q2) == S::cid_routed(q0) && S::cid_clean(q2) == S::cid_clean(q0));
    assert(rested::<S>(q0) ==> rested::<S>(q2));
    assert(qs_paths_same(q0, q2));
    assert(ready_kept(q0, q2)) by {
        reveal(ready_kept);
        assert forall|t: u64| #[trigger] ready(q0, t) implies ready(q2, t) by {
            assert(ready(q, t));
        }
        assert forall|t: u64| #[trigger] paths_served(q0, t) implies paths_served(q2, t) by {
            assert(paths_served(q, t));
            lemma_served_counted(q, q2, t);
        }
    }
    if tokens_held(q.v_conn_spec()) {
        quic::rfc_resets::lemma_held_same(q.v_conn_spec(), q2.v_conn_spec());
    }
}

proof fn lemma_count_step(v0: SpecServer, c: ConnId, prev: SpecServer, q: SpecQuicServer, next: SpecServer, q2: SpecQuicServer)
    requires
        v0.slots.contains_key(c),
        v0.slots.dom().len() <= MAX_CONNS,
        prev == v0 && q == v0.slots[c].q || exists|mem: nat| prev == #[trigger] counted(v0, c, q, mem),
        exists|mem: nat| next == #[trigger] counted(v0, c, q2, mem),
        shell_moved(q, q2),
        shell_sent(q, q2),
        authority_judged(cert_names(v0.cfg), q, q2),
    ensures
        unit_ok(prev, Unit::Slot { c }, next),
{
    assert(next.slots.dom() =~= v0.slots.dom());
    assert(prev.slots.dom() =~= v0.slots.dom());
    assert(slot_step(prev, c, next));
}

/// One record of `g`'s queue counted: one more `Unit::Slot` step on `slot`.
#[verifier::spinoff_prover]
fn count_one<'a, S: QsNeeds<'a>>(
    g: &mut SlotG<S>,
    Ghost(v0): Ghost<SpecServer>,
    Ghost(slot): Ghost<ConnId>,
    Ghost(q0): Ghost<SpecQuicServer>,
    Ghost(vs): Ghost<Seq<SpecServer>>,
    Ghost(a0): Ghost<nat>,
    Ghost(m0): Ghost<nat>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Ghost<Seq<SpecServer>>)
    requires
        old(g).q.wf(),
        v0.slots.contains_key(slot),
        v0.slots.dom().len() <= MAX_CONNS,
        q0 == v0.slots[slot].q,
        count_kept::<S>(q0, old(g).q.view()),
        ready_kept(q0, old(g).q.view()),
        quic::conn::v_has_records(old(g).q.view().v_conn_spec()),
        old(b).n() >= quictls::api::x_qs_count(),
        drain_run(v0, slot, vs),
        vs.len() == 1 && old(g).q.view() == q0 || vs.len() > 1 && exists|mem: nat| vs.last() == #[trigger] counted(v0, slot, old(g).q.view(), mem),
        m0 == v_rec_measure(q0.v_conn_spec()),
        S::capped() && sized() ==> old(b).asked() + quic::api_spec::mem_ask::m_c_weight() * v_rec_measure(old(g).q.view().v_conn_spec())
            <= a0 + quic::api_spec::mem_ask::m_c_weight() * m0,
    ensures
        final(g).q.wf(),
        final(g).addrs == old(g).addrs,
        final(g).hshake == old(g).hshake,
        count_kept::<S>(q0, final(g).q.view()),
        ready_kept(q0, final(g).q.view()),
        r@.len() == vs.len() + 1,
        drain_run(v0, slot, r@),
        r@.last() == counted(v0, slot, final(g).q.view(), final(g).q.mem_len()),
        v_rec_measure(old(g).q.view().v_conn_spec()) <= 2 * quic::api::recovery::MAX_RECORDS,
        v_rec_measure(final(g).q.view().v_conn_spec()) < v_rec_measure(old(g).q.view().v_conn_spec()),
        S::capped() && sized() ==> final(b).asked() + quic::api_spec::mem_ask::m_c_weight() * v_rec_measure(
            final(g).q.view().v_conn_spec()) <= a0 + quic::api_spec::mem_ask::m_c_weight() * m0,
        old(b).n() - final(b).n() <= quictls::api::x_qs_count(),
{
    let ghost q = g.q.view();
    let ghost prev = vs.last();
    g.q.count_record(Tracked(b));
    let ghost q2 = g.q.view();
    let ghost next = counted(v0, slot, q2, g.q.mem_len());
    let ghost vs2 = vs.push(next);
    proof {
        g.q.lemma_wf();
        lemma_count_kept::<S>(q0, q, q2, cert_names(v0.cfg));
        assert(prev.slots.contains_key(slot) && prev.slots[slot].q == q) by {
            if vs.len() == 1 {
                assert(vs[0] == v0);
            }
        }
        lemma_count_step(v0, slot, prev, q, next, q2);
        assert(units_frame(v0, next, Some(slot)));
        assert forall|k: int| 0 <= k < vs2.len() - 1 implies #[trigger] unit_ok(vs2[k], Unit::Slot { c: slot }, vs2[k + 1]) by {
            if k < vs2.len() - 2 {
                assert(unit_ok(vs[k], Unit::Slot { c: slot }, vs[k + 1]));
            }
        }
        assert forall|k: int| 0 <= k < vs2.len() implies (#[trigger] vs2[k]).timers == v0.timers && vs2[k].backlog == v0.backlog
            && units_frame(v0, vs2[k], Some(slot)) by {
            if k < vs.len() {
                assert(vs2[k] == vs[k]);
            }
        }
    }
    Ghost(vs2)
}

/// The counted steps so far: from `v0`, one `Unit::Slot` each, no timer or backlog moved yet.
pub open spec fn drain_run(v0: SpecServer, slot: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& vs.len() > 0 && vs[0] == v0
    &&& forall|k: int| 0 <= k < vs.len() - 1 ==> #[trigger] unit_ok(vs[k], Unit::Slot { c: slot }, vs[k + 1])
    &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).timers == v0.timers && vs[k].backlog == v0.backlog
        && units_frame(v0, vs[k], Some(slot))
}

/// `g`'s queue of records, emptied one `Unit::Slot` step at a time; `r.0` is how many.
#[verifier::spinoff_prover]
fn drain_loop<'a, S: QsNeeds<'a>>(
    g: &mut SlotG<S>,
    Ghost(v0): Ghost<SpecServer>,
    Ghost(slot): Ghost<ConnId>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (u64, Ghost<Seq<SpecServer>>))
    requires
        old(g).q.wf(),
        v0.slots.contains_key(slot),
        v0.slots.dom().len() <= MAX_CONNS,
        old(g).q.view() == v0.slots[slot].q,
        old(b).n() >= x_drain_loop() - 2,
    ensures
        final(g).q.wf(),
        final(g).addrs == old(g).addrs,
        final(g).hshake == old(g).hshake,
        count_kept::<S>(v0.slots[slot].q, final(g).q.view()),
        ready_kept(v0.slots[slot].q, final(g).q.view()),
        !quic::conn::v_has_records(final(g).q.view().v_conn_spec()),
        drain_run(v0, slot, r.1@),
        r.1@.len() == r.0 + 1,
        r.0 == 0 ==> *final(g) == *old(g),
        r.0 > 0 ==> r.1@.last() == counted(v0, slot, final(g).q.view(), final(g).q.mem_len()),
        S::capped() && sized() ==> final(b).asked() <= old(b).asked() + quic::api_spec::mem_ask::m_c_records(),
        old(b).n() - final(b).n() <= x_drain_loop() - 4 * x_q(0) - x_tm() - 3,
{
    let ghost q0 = g.q.view();
    let ghost g_in = *g;
    let ghost a0 = b.asked();
    let ghost b0 = b.n();
    let ghost w = quic::api_spec::mem_ask::m_c_weight();
    let ghost u = quic::api::cost::x_conn(0) + quictls::api::x_qs_count();
    let ghost m0 = v_rec_measure(q0.v_conn_spec());
    let ghost mut vs = seq![v0];
    let mut i: u64 = 0;
    proof {
        reveal(ready_kept);
        assert(count_kept::<S>(q0, q0));
        assert(ready_kept(q0, q0));
    }
    loop
        invariant_except_break
            b.n() >= b0 - i * u,
        invariant
            g.q.wf(),
            g.addrs == g_in.addrs,
            g.hshake == g_in.hshake,
            v0.slots.contains_key(slot),
            v0.slots.dom().len() <= MAX_CONNS,
            q0 == v0.slots[slot].q,
            w == quic::api_spec::mem_ask::m_c_weight(),
            u == quic::api::cost::x_conn(0) + quictls::api::x_qs_count(),
            m0 == v_rec_measure(q0.v_conn_spec()),
            count_kept::<S>(q0, g.q.view()),
            ready_kept(q0, g.q.view()),
            drain_run(v0, slot, vs),
            vs.len() == i + 1,
            i > 0 ==> m0 <= 2 * quic::api::recovery::MAX_RECORDS && v_rec_measure(g.q.view().v_conn_spec()) + i <= m0,
            i == 0 ==> *g == g_in && g.q.view() == q0 && vs == seq![v0] && v_rec_measure(g.q.view().v_conn_spec()) == m0,
            i > 0 ==> vs.last() == counted(v0, slot, g.q.view(), g.q.mem_len()),
            S::capped() && sized() ==> b.asked() + w * v_rec_measure(g.q.view().v_conn_spec()) <= a0 + w * m0,
            b0 >= x_drain_loop() - 2,
        ensures
            !quic::conn::v_has_records(g.q.view().v_conn_spec()),
            i <= 2 * quic::api::recovery::MAX_RECORDS,
            b.n() >= b0 - i * u - quic::api::cost::x_conn(0),
        decreases 2 * quic::api::recovery::MAX_RECORDS + 1 - i,
    {
        proof {
            lemma_drain_budget(i as nat);
        }
        if !g.q.has_records(Tracked(b)) {
            break;
        }
        let ghost before = b.n();
        let Ghost(vs2) = count_one(g, Ghost(v0), Ghost(slot), Ghost(q0), Ghost(vs), Ghost(a0), Ghost(m0), Tracked(b));
        proof {
            vs = vs2;
            assert((i + 1) * u == i * u + u) by (nonlinear_arith);
        }
        i = i + 1;
    }
    proof {
        lemma_drain_total(i as nat);
        if S::capped() && sized() {
            quic::api_spec::mem_ask::lemma_weight_ask();
            if i > 0 {
                assert(w * m0 <= 2 * quic::api::recovery::MAX_RECORDS * w) by (nonlinear_arith)
                    requires
                        m0 <= 2 * quic::api::recovery::MAX_RECORDS,
                ;
            }
        }
    }
    (i, Ghost(vs))
}

proof fn lemma_drain_total(i: nat)
    requires
        i <= 2 * quic::api::recovery::MAX_RECORDS,
    ensures
        i * (quic::api::cost::x_conn(0) + quictls::api::x_qs_count()) + quic::api::cost::x_conn(0) <= x_drain_loop() - 4 * x_q(0)
            - x_tm() - 4,
{
    let u = quic::api::cost::x_conn(0) + quictls::api::x_qs_count();
    let m = 2 * quic::api::recovery::MAX_RECORDS;
    assert(i * u <= m * u) by (nonlinear_arith)
        requires
            i <= m,
    ;
}

/// One more send recorded.
proof fn lemma_sent_push(
    h: Seq<Ev>,
    n0: int,
    s0: SpecSlot,
    now: u64,
    paths: Seq<PathId>,
    chain: Seq<SpecQuicServer>,
    e: Ev,
    p: PathId,
    q: SpecQuicServer,
    k: int,
)
    requires
        0 <= n0,
        h.len() == n0 + k,
        paths.len() == k,
        chain.len() == k + 1,
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
        sent_at(h.push(e), n0, s0, now, paths.push(p), chain.push(q), k),
    ensures
        forall|i: int| 0 <= i < k + 1 ==> #[trigger] sent_at(h.push(e), n0, s0, now, paths.push(p), chain.push(q), i),
{
    assert forall|i: int| 0 <= i < k + 1 implies #[trigger] sent_at(h.push(e), n0, s0, now, paths.push(p), chain.push(q), i) by {
        if i < k {
            assert(sent_at(h, n0, s0, now, paths, chain, i));
            assert(h.push(e)[n0 + i] == h[n0 + i]);
            assert(paths.push(p)[i] == paths[i]);
            assert(chain.push(q)[i] == chain[i] && chain.push(q)[i + 1] == chain[i + 1]);
        }
    }
}

/// The chain's last state appended keeps the sends.
proof fn lemma_sent_push_last(
    h: Seq<Ev>,
    n0: int,
    s0: SpecSlot,
    now: u64,
    paths: Seq<PathId>,
    chain: Seq<SpecQuicServer>,
    q: SpecQuicServer,
    k: int,
)
    requires
        chain.len() == k + 1,
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
    ensures
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain.push(q), i),
        chain.push(q)[k] == chain.last(),
        chain.push(q)[k + 1] == q,
{
    assert forall|i: int| 0 <= i < k implies #[trigger] sent_at(h, n0, s0, now, paths, chain.push(q), i) by {
        assert(sent_at(h, n0, s0, now, paths, chain, i));
        assert(chain.push(q)[i] == chain[i] && chain.push(q)[i + 1] == chain[i + 1]);
    }
}

/// The transmit unit's sends as `sends_chain`.
proof fn lemma_sends(
    v0: SpecServer,
    slot: ConnId,
    now: u64,
    w: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    k: int,
)
    requires
        w.hist.len() == v0.hist.len() + k,
        chain.len() == k + 2,
        paths.len() == k,
        chain[0] == v0.slots[slot].q,
        chain.last() == w.slots[slot].q,
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(w.hist, v0.hist.len() as int, v0.slots[slot], now, paths, chain, i),
        transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()),
        w.slots[slot].addrs == v0.slots[slot].addrs,
        w.slots[slot].started == v0.slots[slot].started,
        crate::order::chain_ready(chain, now),
    ensures
        sends_chain(v0, slot, now, w, chain, paths),
{
    let k2 = w.hist.len() - v0.hist.len();
    assert(k2 == k);
    assert(chain.len() == k2 + 2 && paths.len() == k2);
    assert(chain[0] == v0.slots[slot].q && chain.last() == w.slots[slot].q);
    assert(transmit_step(chain[k2], now, chain[k2 + 1], None, Seq::empty()));
    assert(w.slots[slot].addrs == v0.slots[slot].addrs);
    assert(w.slots[slot].started == v0.slots[slot].started);
}

/// The datagrams `q`'s connection may still send before it needs an input.
pub open spec fn polls_left(q: SpecQuicServer) -> nat {
    q.v_conn_spec().v_poll_left()
}

/// A datagram `transmit` returned fits one UDP payload; with no path it is empty.
proof fn lemma_tx(a: SpecQuicServer, now: u64, z: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, z, p, out),
    ensures
        p is Some ==> out.len() <= MAX_DATAGRAM,
        p is None ==> out == Seq::<u8>::empty(),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    if p is Some {
        let l = z.v_conn_spec().v_out_log().last();
        assert(out.len() <= quic::datagram::out_datagram_len(l) <= MAX_DATAGRAM);
    }
}

/// A datagram `transmit` returned leaves one fewer to send, the close the glue makes first (`qs_poll_close`) included.
proof fn lemma_tx_left(a: SpecQuicServer, now: u64, z: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, z, p, out),
        p is Some,
    ensures
        polls_left(z) < polls_left(a),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(qs_updated(a, now, p is Some), m, now) && qs_tx_kp(m, now, z, p, out);
    assert(polls_left(m) <= polls_left(a));
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, z.h3s, now, dg) && (p is Some <==> dg is Some)
        && (dg matches Some(x) ==> p == Some(x.path));
    assert(polls_left(z) < polls_left(m));
}

/// `calls` transmits of at most `x_q(MAX_DATAGRAM)`, a poll's share each, and the bookkeeping fit a transmit's share.
pub proof fn lemma_tx_room(calls: nat, n: nat)
    requires
        calls <= MAX_POLLS,
    ensures
        calls * x_q(MAX_DATAGRAM as nat) + 4 * x_q(0) + x_tm() + SHELL_OPS <= x_polls(n),
        calls < MAX_POLLS ==> calls * x_q(MAX_DATAGRAM as nat) + x_q(MAX_DATAGRAM as nat) + 4 * x_q(0) + x_tm() + SHELL_OPS
            <= x_polls(n),
        calls * x_q(MAX_DATAGRAM as nat) + x_q(MAX_DATAGRAM as nat) == (calls + 1) * x_q(MAX_DATAGRAM as nat),
{
    lemma_envelope_values();
    lemma_turn_values();
    quictls::api::lemma_qs_cost_values();
    let t = x_q(MAX_DATAGRAM as nat);
    let u = x_unit(n);
    let q = x_poll(n);
    let p = MAX_POLLS as nat;
    assert(u >= 0x4000_0000_0000);
    assert(q >= 0x40_0000_0000);
    assert(MAX_DATAGRAM == 1200);
    assert(t == x_q(0) + 1200 * 0x200_0000);
    assert(t <= q);
    assert(5 * x_q(0) + 2 * x_tm() <= u);
    assert(calls * t + t == (calls + 1) * t) by (nonlinear_arith);
    assert(calls * t <= p * q) by (nonlinear_arith)
        requires
            t <= q,
            calls <= p,
    ;
    if calls < p {
        assert(calls * t + t <= p * q) by (nonlinear_arith)
            requires
                t <= q,
                calls + 1 <= p,
        ;
    }
}

/// A transmit's share, with the bytes it sent or without.
proof fn lemma_tx_share(k: nat, n: nat)
    ensures
        forall|d: nat| x_polls(n) <= #[trigger] x_transmit(d, n),
{
    assert forall|d: nat| x_polls(n) <= #[trigger] x_transmit(d, n) by {
        assert(c_turn_byte() * d >= 0) by (nonlinear_arith);
    }
}

/// The sends queue the slot at the ring's end or not, and the poll after them can queue no other: once is all.
proof fn lemma_grew_twice(v0: SpecServer, v1: SpecServer, v2: SpecServer, c: ConnId)
    requires
        crate::fair::ring_grew(v0.backlog, v1.backlog),
        crate::fair::ring_grew(v1.backlog, v2.backlog),
        units_frame(v0, v1, Some(c)),
        units_frame(v1, v2, Some(c)),
        v2.backlog.no_duplicates(),
    ensures
        crate::fair::ring_grew(v0.backlog, v2.backlog),
{
    reveal(crate::fair::ring_grew);
    reveal(backlog_kept);
    let (a, b, z) = (v0.backlog, v1.backlog, v2.backlog);
    if b != a && z != b {
        let (x, y) = (b.last(), z.last());
        let n = a.len() as int;
        assert(b[n] == x && z[n] == x && z[n + 1] == y && z.len() == n + 2);
        assert(z.contains(y) && b.contains(x));
        if y != c {
            assert(b.contains(y));
            let i = choose|i: int| 0 <= i < b.len() && b[i] == y;
            assert(z[i] == y);
        }
        if x != c {
            assert(a.contains(x));
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert(z[i] == b[i] && b[i] == a[i]);
        }
        assert(false);
    }
}

/// The poll of the CID updates moves no timer: the slot's is still later than `now` after the sends.
proof fn lemma_poll_timers(v1: SpecServer, v2: SpecServer, c: ConnId, now: u64)
    requires
        polled_on(v1, c, v2),
        crate::wake::timers_armed(v2),
        v1.slots[c].q.v_conn_spec().v_acks_later(now),
    ensures
        now < u64::MAX && ready(v1.slots[c].q, now) ==> ready(v2.slots[c].q, now) && quic::conn::later(crate::wake::timer_of(v2, c), now),
{
    crate::wake::lemma_polled_timers(v1.slots[c].q, v2.slots[c].q, now);
    if now < u64::MAX && ready(v1.slots[c].q, now) {
        assert(crate::wake::armed(v2, c));
        lemma_ready_timer(v2.slots[c].q, crate::wake::timer_of(v2, c), now);
    }
}

/// What the two steps of a transmit unit, the sends (`v0` to `v1`) and the poll (to `v2`), make of it.
#[verifier::spinoff_prover]
proof fn lemma_unit_done(v0: SpecServer, v1: SpecServer, v2: SpecServer, c: ConnId, now: u64)
    requires
        sent_ok(v0, c, now, v1),
        unit_frame(v0, v1, Some(c)),
        crate::fair::ring_grew(v0.backlog, v1.backlog),
        now < u64::MAX && ready(v0.slots[c].q, now) ==> ready(v1.slots[c].q, now),
        v1.slots[c].q.v_conn_spec().v_acks_later(now),
        polled_on(v1, c, v2),
        v2.hist == v1.hist,
        v2.size == v1.size,
        crate::fair::ring_grew(v1.backlog, v2.backlog),
        crate::wake::timers_armed(v2),
        v2.backlog.no_duplicates(),
    ensures
        unit_frame(v0, v2, Some(c)),
        crate::fair::ring_grew(v0.backlog, v2.backlog),
        now < u64::MAX && ready(v0.slots[c].q, now) ==> ready(v2.slots[c].q, now),
        sent_later(v0, c, now, v2),
        (grown(v0.hist, v1.hist) + 1) * m_transmit() + m_cids() + 34 * m_route_op() <= m_unit_transmit(grown(v0.hist, v2.hist)),
{
    let k = grown(v0.hist, v1.hist);
    lemma_grew_twice(v0, v1, v2, c);
    lemma_poll_timers(v1, v2, c, now);
    lemma_m_poll();
    assert((k + 1) * m_transmit() + m_transmit() == (k + 2) * m_transmit()) by (nonlinear_arith);
}

/// A send leaves the client's reset tokens in the route table ones to take.
proof fn lemma_sent_held<'a, S: QsNeeds<'a>>(old: SpecQuicServer, now: u64, q: S, p: Option<PathId>, o: Seq<u8>)
    requires
        tokens_held(old.v_conn_spec()),
        transmit_step(old, now, q.view(), p, o),
        q.wf(),
    ensures
        tokens_held(q.view().v_conn_spec()),
{
    q.lemma_wf();
    quictls::held::lemma_held_transmit(old, now, q.view(), p, o);
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// Of the invariant: every slot's timer is its connection's, and the ring holds a slot once.
    proof fn lemma_size(&self)
        requires
            self.inv(),
        ensures
            self.v@.size == self.v@.slots.dom().len(),
    {
    }

    proof fn lemma_armed_once(&self)
        requires
            self.inv(),
        ensures
            crate::wake::timers_armed(self.v@),
            self.v@.backlog.no_duplicates(),
    {
        self.backlog.lemma_unique();
    }

    /// `Units::transmit`: the sends, then the poll of the CID updates they left.
    #[verifier::spinoff_prover]
    pub fn transmit_unit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<SpecServer>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            crate::theorem::none_waiting(old(self).v@.slots[slot].q),
            old(b).n() >= x_transmit(out_max(), old(self).v@.size) || silent(old(self).v@.slots[slot].q) && old(b).n() >= x_silent(),
        ensures
            silent(old(self).v@.slots[slot].q) ==> old(b).n() - final(b).n() <= x_silent() && final(self).v@.hist.len() == old(self).v@.hist.len(),
            final(self).v@.size == old(self).v@.size,
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            sent_ok(old(self).v@, slot, now, r@),
            polled_out(old(self).v@, slot, now, r@),
            admitted_ok(old(self).v@, r@),
            polled_on(r@, slot, final(self).v@),
            unit_frame(old(self).v@, final(self).v@, Some(slot)),
            crate::fair::ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            final(self).v@.hist.len() <= old(self).v@.hist.len() + MAX_POLL_DGRAMS,
            now < u64::MAX && ready(old(self).v@.slots[slot].q, now) ==> ready(final(self).v@.slots[slot].q, now),
            sent_later(old(self).v@, slot, now, final(self).v@),
            old(b).n() - final(b).n() <= x_transmit(sent_since(old(self).v@, final(self).v@), old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_unit_transmit(grown(old(self).v@.hist, final(self).v@.hist)),
            calls_capped::<S, R>() && silent(old(self).v@.slots[slot].q) ==> final(b).asked() <= old(b).asked() + crate::mem_ask::m_silent_sweep(),
    {
        hide(UnitsG::inv);
        let ghost v0 = self.v@;
        proof {
            self.lemma_size();
        }
        self.transmit_sends(slot, now, io, Tracked(b));
        let ghost v1 = self.v@;
        proof {
            crate::units_g::costs::lemma_silent_room();
            lemma_poll_room(grown(v0.hist, v1.hist), v0.size);
            lemma_tx_share(grown(v0.hist, v1.hist), v0.size);
        }
        proof {
            if silent(v0.slots[slot].q) {
                let y = x_q(MAX_DATAGRAM as nat);
                assert(grown(v0.hist, v1.hist) == 0);
                assert((0 + 1) * y == y) by (nonlinear_arith);
                reveal(crate::mem_ask::m_silent_sweep);
                let w = m_transmit() as int;
                let g = grown(v0.hist, v1.hist) as int;
                assert((g + 1) * w == w) by (nonlinear_arith)
                    requires
                        g == 0,
                ;
            }
        }
        self.poll_slot(slot, Tracked(b));
        proof {
            self.lemma_armed_once();
            lemma_unit_done(v0, v1, self.v@, slot, now);
            self.lemma_size();
            assert forall|c: ConnId| #[trigger] self.v@.slots.contains_key(c) <==> v0.slots.contains_key(c) by {}
            assert(self.v@.slots.dom() =~= v0.slots.dom());
        }
        Ghost(v1)
    }

    /// The sends, and the slot's bookkeeping after them.
    #[verifier::spinoff_prover]
    fn transmit_sends<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            crate::theorem::none_waiting(old(self).v@.slots[slot].q),
            old(b).n() >= x_transmit(out_max(), old(self).v@.size) || silent(old(self).v@.slots[slot].q) && old(b).n() >= x_silent(),
        ensures
            silent(old(self).v@.slots[slot].q) ==> final(self).v@.hist.len() == old(self).v@.hist.len(),
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            sent_ok(old(self).v@, slot, now, final(self).v@),
            polled_out(old(self).v@, slot, now, final(self).v@),
            admitted_ok(old(self).v@, final(self).v@),
            unit_frame(old(self).v@, final(self).v@, Some(slot)),
            crate::fair::ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            final(self).v@.hist.len() <= old(self).v@.hist.len() + MAX_POLL_DGRAMS,
            now < u64::MAX && ready(old(self).v@.slots[slot].q, now) ==> ready(final(self).v@.slots[slot].q, now),
            final(self).v@.slots[slot].q.v_conn_spec().v_acks_later(now),
            old(b).n() - final(b).n() <= (grown(old(self).v@.hist, final(self).v@.hist) + 1) * x_q(MAX_DATAGRAM as nat) + 4 * x_q(0)
                + x_tm() + 2 + 2 * X_OWN,
            S::capped() ==> final(b).asked() <= old(b).asked() + (grown(old(self).v@.hist, final(self).v@.hist) + 1) * m_transmit(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost b0 = b.n();
        let ghost n = v0.size;
        let c = slot as usize;
        proof {
            lemma_turn_values();
            crate::units_g::costs::lemma_silent_room();
            if b0 >= x_transmit(out_max(), n) {
                assert(b0 >= x_polls(n) + SHELL_OPS) by (nonlinear_arith)
                    requires
                        c_turn_byte() == 0x800_0000,
                        out_max() == 673 * 1200 && SHELL_OPS == 0x40_0300,
                        b0 >= x_transmit(out_max(), n),
                ;
            }
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return ;
            },
        };
        let ghost s0 = v0.slots[slot];
        proof {
            lemma_slot_no_adds::<S>(v0, slot);
            assert(slot_ok(a.slots@[slot as int]->Some_0, s0));
        }
        let (k, Ghost(chain), Ghost(paths), Ghost(h)) = Self::transmit_polls(&mut g, now, io, Ghost(s0), Ghost(v0.hist), Ghost(n), Tracked(b));
        proof {
            lemma_tx_room((k + 1) as nat, n);
            if silent(s0.q) {
                let y = x_q(MAX_DATAGRAM as nat);
                assert(k == 0);
                assert((k + 1) * y == y) by (nonlinear_arith)
                    requires
                        k == 0,
                ;
            }
        }
        self.transmit_back(slot, now, g, k, Ghost(a), Ghost(chain), Ghost(paths), Ghost(h), Tracked(b));
    }

    /// The table with slot `slot` taken out (`g`) and its `k` sends made (`transmit_polls`), nothing put back yet.
    pub open spec fn sent_mid(
        &self,
        a: Self,
        slot: ConnId,
        now: u64,
        g: SlotG<S>,
        k: int,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        h: Seq<Ev>,
    ) -> bool {
        let s0 = a.v@.slots[slot];
        &&& crate::theorem::none_waiting(s0.q) && crate::theorem::none_waiting(chain.last())
        &&& a.inv()
        &&& a.v@.slots.contains_key(slot)
        &&& a.slots@[slot as int] matches Some(g0) && g.addrs == g0.addrs && g.hshake == g0.hshake
        &&& self.slots@ == a.slots@.update(slot as int, None)
        &&& super::owners::held_ok(self.owners, self.slots@)
        &&& self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm
        &&& self.free == a.free && self.route == a.route && self.timers == a.timers && self.backlog == a.backlog
        &&& self.hs == a.hs && self.v == a.v
        &&& g.q.wf()
        &&& qs_paths_same(s0.q, g.q.view())
        &&& S::cid_routed(g.q.view()) == S::cid_routed(s0.q)
        &&& S::cid_clean(g.q.view()) == S::cid_clean(s0.q)
        &&& rested::<S>(g.q.view())
        &&& accept_kept(s0.q, g.q.view())
        &&& tokens_held(g.q.view().v_conn_spec())
        &&& 0 <= k <= MAX_POLL_DGRAMS
        &&& now < u64::MAX && ready(s0.q, now) ==> ready(g.q.view(), now)
        &&& g.q.view().v_conn_spec().v_acks_later(now)
        &&& chain.len() == k + 2 && paths.len() == k
        &&& chain[0] == s0.q && chain.last() == g.q.view()
        &&& crate::order::chain_ready(chain, now)
        &&& transmit_step(chain[k], now, chain[k + 1], None, Seq::empty())
        &&& h.len() == a.v@.hist.len() + k && h.take(a.v@.hist.len() as int) == a.v@.hist
        &&& forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, a.v@.hist.len() as int, s0, now, paths, chain, i)
    }

    /// What `transmit_back` reads of the invariant of `a`, whose slot `c`'s connection moves to `q`.
    proof fn lemma_back_facts(&self, c: ConnId, q: SpecQuicServer)
        requires
            self.inv(),
            self.v@.slots.contains_key(c),
            accept_kept(self.v@.slots[c].q, q),
        ensures
            c < MAX_CONNS && self.slots@.len() == MAX_CONNS,
            self.timers.wf() && self.timers.cap() == MAX_CONNS,
            self.backlog.wf() && self.backlog.cap() == MAX_CONNS,
            self.hs <= MAX_CONNS,
            self.slots@[c as int]->Some_0.hshake == handshakes(self.v@).contains(c),
            self.slots@[c as int]->Some_0.hshake ==> self.hs >= 1,
            addrs_ok(self.slots@[c as int]->Some_0.addrs, self.v@.slots[c].addrs),
            slot_on_paths(self.v@.slots[c]),
            slot_from(self.v@.cfg.reset_key, SpecSlot { q, ..self.v@.slots[c] }),
            self.v@.backlog == ring_view(self.backlog.items()),
    {
        super::impl_units::lemma_hs_cap(self.v@);
        lemma_slot_at(self.v@, c, q);
        assert(slot_ok(self.slots@[c as int]->Some_0, self.v@.slots[c]));
        if handshakes(self.v@).contains(c) {
            vstd::set_lib::lemma_len_subset(set![c], handshakes(self.v@));
        }
    }

    /// `transmit_back`'s end state, of the sends, the timer and the ring alone.
    proof fn lemma_back_sends(
        &self,
        mid: Self,
        a: Self,
        slot: ConnId,
        now: u64,
        g0: SlotG<S>,
        k: int,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        h: Seq<Ev>,
    )
        requires
            mid.sent_mid(a, slot, now, g0, k, chain, paths, h),
            self.v@.hist == h,
            self.v@.slots[slot].q == g0.q.view(),
            self.v@.slots[slot].addrs == a.v@.slots[slot].addrs,
            self.v@.slots[slot].started == a.v@.slots[slot].started,
        ensures
            sends_chain(a.v@, slot, now, self.v@, chain, paths),
            polled_out(a.v@, slot, now, self.v@),
    {
        hide(UnitsG::inv);
        lemma_sends(a.v@, slot, now, self.v@, chain, paths, k);
        assert(chain.len() - 2 == k && chain.last() == chain[k + 1]);
    }

    /// `transmit_back`'s end, from what `settle` and `set_slot` ensure (split from it: 7.5M on one of five seeds).
    #[verifier::spinoff_prover]
    proof fn lemma_back_end(
        &self,
        mid: Self,
        a: Self,
        slot: ConnId,
        now: u64,
        g0: SlotG<S>,
        g1: SlotG<S>,
        k: int,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        h: Seq<Ev>,
    )
        requires
            mid.sent_mid(a, slot, now, g0, k, chain, paths, h),
            g1.q == g0.q,
            g1.addrs == g0.addrs,
            g1.hshake == !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == mid.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g1.hshake { 1int } else { 0int }),
            self.timers.wf() && self.timers.cap() == mid.timers.cap(),
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> mid.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] mid.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == mid.timers.view()[s],
            qs_next_timeout_kp(g1.q.view(), idx_of(self.timers.view(), slot as u32)),
            self.backlog.wf() && self.backlog.cap() == mid.backlog.cap(),
            self.backlog.items() == mid.backlog.items() || self.backlog.items() == mid.backlog.items().push(slot as u32),
            work_due(g1.q.view()) ==> self.backlog.items().contains(slot as u32),
            quictls::api::hs_open(g1.q.view()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= g1.q.view().v_conn_spec().v_hs_dl_spec(),
            self.slots@ == mid.slots@.update(slot as int, Some(g1)),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == mid.cfg && self.names == mid.names && self.stop == mid.stop && self.rst == mid.rst && self.tp == mid.tp && self.adm == mid.adm,
            self.route == mid.route,
            self.free == mid.free,
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: g1.q.view(), mem: g1.q.mem_len(), ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                hist: h,
                ..a.v@
            }),
        ensures
            self.inv(),
            sent_ok(a.v@, slot, now, self.v@),
            polled_out(a.v@, slot, now, self.v@),
            admitted_ok(a.v@, self.v@),
            unit_frame(a.v@, self.v@, Some(slot)),
            crate::fair::ring_grew(a.v@.backlog, self.v@.backlog),
            now < u64::MAX && ready(a.v@.slots[slot].q, now) ==> ready(self.v@.slots[slot].q, now),
    {
        hide(UnitsG::inv);
        a.lemma_back_facts(slot, g0.q.view());
        g1.q.lemma_wf();
        self.lemma_back_sends(mid, a, slot, now, g0, k, chain, paths, h);
        lemma_ring_popped(mid.backlog.items(), self.backlog.items(), slot as u32, false);
        assert(self.slots@ =~= a.slots@.update(slot as int, Some(g1)));
        assert(slot_base(g1, self.v@.slots[slot]));
        assert(slot_inv(self.v@.cfg.reset_key, self.v@.slots[slot], slot, self.v@.timers));
        self.lemma_transmit_end(a, slot, Some(g1), chain, paths, now, k as nat, mid.backlog.items(), g0.hshake);
    }

    /// `transmit_unit`'s end: the slot's bookkeeping (`settle`), then its return to the table.
    #[verifier::spinoff_prover]
    fn transmit_back(
        &mut self,
        slot: ConnId,
        now: u64,
        g: SlotG<S>,
        k: usize,
        Ghost(a): Ghost<Self>,
        Ghost(chain): Ghost<Seq<SpecQuicServer>>,
        Ghost(paths): Ghost<Seq<PathId>>,
        Ghost(h): Ghost<Seq<Ev>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).sent_mid(a, slot, now, g, k as int, chain, paths, h),
            old(b).n() >= 4 * x_q(0) + x_tm() + 1 + X_OWN,
        ensures
            final(self).inv(),
            final(self).v@.hist == h,
            sent_ok(a.v@, slot, now, final(self).v@),
            polled_out(a.v@, slot, now, final(self).v@),
            admitted_ok(a.v@, final(self).v@),
            unit_frame(a.v@, final(self).v@, Some(slot)),
            crate::fair::ring_grew(a.v@.backlog, final(self).v@.backlog),
            now < u64::MAX && ready(a.v@.slots[slot].q, now) ==> ready(final(self).v@.slots[slot].q, now),
            final(self).v@.slots[slot].q.v_conn_spec().v_acks_later(now),
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1 + X_OWN,
            S::capped() ==> final(b).asked() <= old(b).asked(),
    {
        let mut g = g;
        let c = slot as usize;
        let ghost v0 = a.v@;
        let ghost s0 = v0.slots[slot];
        let ghost g0 = g;
        let ghost mid = *self;
        proof {
            a.lemma_back_facts(slot, g.q.view());
        }
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, c as u32, Tracked(b));
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..s0 };
        let ghost w = SpecServer {
            slots: v0.slots.insert(slot, sl),
            timers: timers_at(v0.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            hist: h,
            ..v0
        };
        let ghost g1 = g;
        self.set_slot(c, Some(g), Tracked(b));
        self.v = Ghost(w);
        proof {
            self.lemma_back_end(mid, a, slot, now, g0, g1, k as int, chain, paths, h);
        }
    }

    /// `transmit_unit`'s sends (split out for the rlimit): `r.0` transmits on `g`, each datagram sent to
    /// its path's address in `s0` and recorded after `h0` (`sent_at`), then the call that found nothing to send.
    fn transmit_polls<I: Io>(
        g: &mut SlotG<S>,
        now: u64,
        io: &mut I,
        Ghost(s0): Ghost<SpecSlot>,
        Ghost(h0): Ghost<Seq<Ev>>,
        Ghost(n): Ghost<nat>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (usize, Ghost<Seq<SpecQuicServer>>, Ghost<Seq<PathId>>, Ghost<Seq<Ev>>))
        requires
            old(g).q.wf(),
            old(g).q.view() == s0.q,
            addrs_ok(old(g).addrs, s0.addrs),
            slot_on_paths(s0),
            rested::<S>(s0.q),
            tokens_held(s0.q.v_conn_spec()),
            crate::theorem::none_waiting(s0.q),
            old(b).n() >= x_polls(n) || silent(s0.q) && old(b).n() >= x_q(MAX_DATAGRAM as nat),
        ensures
            silent(s0.q) ==> r.0 == 0,
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(h0) ==> final(io).seen().sent == sent_of(
                r.3@,
            ),
            final(g).q.wf(),
            final(g).addrs == old(g).addrs,
            final(g).hshake == old(g).hshake,
            qs_paths_same(s0.q, final(g).q.view()),
            S::cid_routed(final(g).q.view()) == S::cid_routed(s0.q),
            S::cid_clean(final(g).q.view()) == S::cid_clean(s0.q),
            rested::<S>(final(g).q.view()),
            accept_kept(s0.q, final(g).q.view()),
            tokens_held(final(g).q.view().v_conn_spec()),
            crate::theorem::none_waiting(final(g).q.view()),
            r.0 <= MAX_POLL_DGRAMS,
            r.0 < MAX_POLLS,
            // the timers later than `now` stay so, and the last call leaves the ACK timers later too.
            now < u64::MAX && ready(s0.q, now) ==> ready(final(g).q.view(), now),
            final(g).q.view().v_conn_spec().v_acks_later(now),
            crate::order::chain_ready(r.1@, now),
            r.1@.len() == r.0 + 2 && r.2@.len() == r.0,
            r.1@[0] == s0.q && r.1@.last() == final(g).q.view(),
            transmit_step(r.1@[r.0 as int], now, r.1@[r.0 + 1], None, Seq::empty()),
            r.3@.len() == h0.len() + r.0 && r.3@.take(h0.len() as int) == h0,
            forall|i: int| 0 <= i < r.0 ==> #[trigger] sent_at(r.3@, h0.len() as int, s0, now, r.2@, r.1@, i),
            old(b).n() - final(b).n() <= (r.0 + 1) * x_q(MAX_DATAGRAM as nat),
            S::capped() ==> final(b).asked() <= old(b).asked() + (r.0 + 1) * m_transmit(),
    {
        let ghost mut chain = seq![g.q.view()];
        let ghost mut paths = Seq::<PathId>::empty();
        let ghost mut h = h0;
        let ghost n0 = h0.len() as int;
        let mut k: usize = 0;
        let mut done = false;
        let ghost b0 = b.n();
        proof {
            crate::order::lemma_chain_ready_one(g.q.view(), now);
            assert(chain == seq![g.q.view()]);
            lemma_tx_room(0, n);
            lemma_poll_bound(g.q.view().v_conn_spec());
        }
        while !done
            invariant
                S::capped() ==> b.asked() <= old(b).asked() + (k + (if done { 1int } else { 0int })) * m_transmit(),
                kept(*old(io), *io),
                io.seen().only_sent(old(io).seen()),
                old(io).seen().sent == sent_of(h0) ==> io.seen().sent == sent_of(h),
                g.q.wf(),
                g.addrs == old(g).addrs,
                g.hshake == old(g).hshake,
                addrs_ok(g.addrs, s0.addrs),
                qs_paths_same(s0.q, g.q.view()),
                slot_on_paths(s0),
                S::cid_routed(g.q.view()) == S::cid_routed(s0.q),
                S::cid_clean(g.q.view()) == S::cid_clean(s0.q),
                rested::<S>(g.q.view()),
                now < u64::MAX && ready(s0.q, now) ==> ready(g.q.view(), now),
                done ==> g.q.view().v_conn_spec().v_acks_later(now),
                accept_kept(s0.q, g.q.view()),
                tokens_held(g.q.view().v_conn_spec()),
                crate::theorem::none_waiting(g.q.view()),
                done ==> crate::theorem::none_waiting(chain.last()),
                !done ==> crate::theorem::none_waiting(chain.last()),
                k + polls_left(g.q.view()) <= MAX_POLL_DGRAMS || done && k <= MAX_POLL_DGRAMS,
                chain.len() == k + 1,
                paths.len() == k,
                chain[0] == s0.q,
                !done ==> chain.last() == g.q.view(),
                done ==> transmit_step(chain.last(), now, g.q.view(), None, Seq::empty()),
                crate::order::chain_ready(if done { chain.push(g.q.view()) } else { chain }, now),
                h.len() == n0 + k,
                n0 == h0.len(),
                h.take(n0) == h0,
                forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
                b0 >= x_polls(n) || silent(s0.q) && b0 >= x_q(MAX_DATAGRAM as nat),
                silent(s0.q) ==> k == 0 && (!done ==> silent(g.q.view())),
                b0 - b.n() <= (k + (if done { 1int } else { 0int })) * x_q(MAX_DATAGRAM as nat),
            decreases (if done { 0int } else { 1int }), polls_left(g.q.view()),
        {
            let ghost a1 = g.q.view();
            proof {
                g.q.lemma_wf();
                lemma_q_le(MAX_DATAGRAM as nat, MAX_DATAGRAM as nat, g.q.mem_len());
                lemma_tx_room(k as nat, n);
                assert(b.n() >= x_q(MAX_DATAGRAM as nat));
            }
            proof {
                assert((k + 1) * m_transmit() == k * m_transmit() + m_transmit()) by (nonlinear_arith);
            }
            let (p, out) = g.q.transmit(now, Tracked(b));
            proof {
                S::lemma_routed(a1, g.q.view(), arbitrary(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(),
                    arbitrary(), arbitrary(), arbitrary(), p, out@);
                S::lemma_issues(a1, g.q.view(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(), arbitrary(),
                    arbitrary(), arbitrary(), p, out@);
                assert(transmit_step(a1, now, g.q.view(), p, out@));
                assert(no_adds(qlog(g.q.view()))) by {
                    assert forall|i: int| 0 <= i < qlog(g.q.view()).len() implies !((#[trigger] qlog(g.q.view())[i]) is Add) by {
                        if qlog(g.q.view())[i] is Add {
                            assert(Seq::<Seq<u8>>::empty().contains(qlog(g.q.view())[i]->Add_0@));
                        }
                    }
                }
                lemma_rested_kept::<S>(a1, g.q.view());
                quictls::api::lemma_accept_kept(a1, g.q.view());
                lemma_sent_held(a1, now, g.q, p, out@);
                lemma_tx(a1, now, g.q.view(), p, out@);
                lemma_transmit_later(a1, now, g.q.view(), p, out@);
                if silent(a1) {
                    quictls::closing::lemma_close_dgram(a1, now, g.q.view(), p, out@);
                    assert(p is None);
                }
                if p is Some {
                    lemma_tx_left(a1, now, g.q.view(), p, out@);
                }
            }
            match p {
                None => {
                    proof {
                        lemma_qsg_paths(a1, g.q.view(), 0);
                    }
                    proof {
                        crate::order::lemma_chain_ready_push(chain, now, g.q.view());
                    }
                    done = true;
                },
                Some(p) => {
                    proof {
                        lemma_qsg_paths(a1, g.q.view(), p);
                        assert(s0.addrs.contains_key(p));
                    }
                    let to = match g.addrs[p as usize] {
                        Some(x) => x,
                        None => {
                            proof {
                                assert(false);
                            }
                            from_none()
                        },
                    };
                    let ok = io.send(out.as_slice(), to);
                    proof {
                        let e = Ev::Sent { now, to, bytes: out@, ok };
                        assert(sent_at(h.push(e), n0, s0, now, paths.push(p), chain.push(g.q.view()), k as int)) by {
                            assert(h.push(e)[n0 + k] == e);
                            assert(paths.push(p)[k as int] == p);
                            assert(chain.push(g.q.view())[k as int] == a1);
                            assert(chain.push(g.q.view())[k + 1] == g.q.view());
                            assert(to == s0.addrs[p]);
                        }
                        lemma_sent_push(h, n0, s0, now, paths, chain, e, p, g.q.view(), k as int);
                        assert(h.push(e).take(n0) =~= h0) by {
                            assert(h.take(n0) == h0);
                        }
                        crate::wire::lemma_sent_push(h, e);
                        h = h.push(e);
                        crate::order::lemma_chain_ready_push(chain, now, g.q.view());
                        chain = chain.push(g.q.view());
                        paths = paths.push(p);
                    }
                    k += 1;
                },
            }
        }
        proof {
            let c2 = chain.push(g.q.view());
            lemma_sent_push_last(h, n0, s0, now, paths, chain, g.q.view(), k as int);
            assert(transmit_step(c2[k as int], now, c2[k + 1], None, Seq::empty()));
            chain = c2;
        }
        (k, Ghost(chain), Ghost(paths), Ghost(h))
    }

    proof fn lemma_transmit_end(
        &self,
        a: Self,
        slot: ConnId,
        x: Option<SlotG<S>>,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        now: u64,
        k: nat,
        i1: Seq<u32>,
        gh0: bool,
    )
        requires
            crate::theorem::none_waiting(a.v@.slots[slot].q) && crate::theorem::none_waiting(chain.last()),
            a.inv(),
            a.v@.slots.contains_key(slot),
            self.slots@ == a.slots@.update(slot as int, x),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            self.route == a.route,
            self.free == a.free,
            x matches Some(g) && slot_base(g, self.v@.slots[slot]) && g.hshake == !self.v@.slots[slot].q.v_conn_spec().v_live(
                PacketKind::OneRtt,
            ),
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: chain.last(), mem: self.v@.slots[slot].mem, ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                hist: self.v@.hist,
                ..a.v@
            }),
            self.v@.slots[slot].mem <= quictls::api::mem_qs(),
            sends_chain(a.v@, slot, now, self.v@, chain, paths),
            self.v@.hist.len() == a.v@.hist.len() + k,
            k <= MAX_POLLS,
            self.v@.hist.take(a.v@.hist.len() as int) == a.v@.hist,
            self.timers.wf() && self.timers.cap() == MAX_CONNS,
            qs_next_timeout_kp(chain.last(), idx_of(self.timers.view(), slot as u32)),
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            self.backlog.wf() && self.backlog.cap() == MAX_CONNS,
            i1 == a.backlog.items(),
            self.backlog.items() == i1 || self.backlog.items() == i1.push(slot as u32),
            work_due(chain.last()) ==> self.backlog.items().contains(slot as u32),
            S::cid_routed(chain.last()) == S::cid_routed(a.v@.slots[slot].q),
            S::cid_clean(chain.last()) == S::cid_clean(a.v@.slots[slot].q),
            rested::<S>(chain.last()),
            slot_inv(a.v@.cfg.reset_key, self.v@.slots[slot], slot, self.v@.timers),
            gh0 == handshakes(a.v@).contains(slot),
            self.hs as int == a.hs as int - (if gh0 { 1int } else { 0int }) + (if !chain.last().v_conn_spec().v_live(
                PacketKind::OneRtt,
            ) { 1int } else { 0int }),
        ensures
            self.inv(),
            sent_ok(a.v@, slot, now, self.v@),
            admitted_ok(a.v@, self.v@),
            unit_frame(a.v@, self.v@, Some(slot)),
    {
        let v0 = a.v@;
        let w = self.v@;
        let base = w;
        a.backlog.lemma_unique();
        self.backlog.lemma_unique();
        lemma_timers_at(a.timers.view(), v0.timers, self.timers.view(), slot);
        lemma_ring(v0.backlog, a.backlog.items(), self.backlog.items(), slot as u32, false, w.slots);
        lemma_theorem_mem_values();
        assert(w.slots.dom() =~= v0.slots.dom());
        assert(w.slots.dom() =~= v0.slots.dom().insert(slot));
        assert(base_ok(v0, base, slot));
        let qs = seq![chain.last()];
        let ts = seq![w.route];
        assert(tail_views(base, slot, qs, ts, false, w.route).last() =~= w) by {
            assert(w.slots.insert(slot, SpecSlot { q: chain.last(), ..w.slots[slot] }) =~= w.slots);
        }
        lemma_tail_end(v0, base, slot, qs, ts, false, w.route);
        let h0 = handshakes(v0);
        assert(h0.finite()) by {
            vstd::set_lib::lemma_len_subset(h0, v0.slots.dom());
        }
        if !chain.last().v_conn_spec().v_live(PacketKind::OneRtt) {
            assert(h0.insert(slot) =~= h0.remove(slot).insert(slot));
        }
        assert(self.hs == handshakes(w).len());
        assert(sent_ok(v0, slot, now, w));
        assert(self.free_ok());
        assert(self.tables_ok());
        lemma_routes_q::<S>(v0, slot, w);
        assert(armed(w, slot));
        Self::lemma_inv_after(a, *self, slot, x);
    }
    /// `drain_unit`'s postcondition from its end state and the chain of counted steps `vs`.
    #[verifier::spinoff_prover]
    proof fn lemma_drain_finish(&self, a: Self, slot: ConnId, g0: SlotG<S>, g1: SlotG<S>, vs: Seq<SpecServer>)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot_base(a.slots@[slot as int]->Some_0, a.v@.slots[slot]),
            g0.q.wf(),
            g0.hshake == a.slots@[slot as int]->Some_0.hshake,
            g0.addrs == a.slots@[slot as int]->Some_0.addrs,
            count_kept::<S>(a.v@.slots[slot].q, g0.q.view()),
            ready_kept(a.v@.slots[slot].q, g0.q.view()),
            !quic::conn::v_has_records(g0.q.view().v_conn_spec()),
            g1.q == g0.q,
            g1.addrs == g0.addrs,
            g1.hshake == !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == a.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g1.hshake { 1int } else { 0int }),
            self.timers.wf() && self.timers.cap() == a.timers.cap(),
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            qs_next_timeout_kp(g1.q.view(), idx_of(self.timers.view(), slot as u32)),
            self.backlog.wf() && self.backlog.cap() == a.backlog.cap(),
            self.backlog.items() == a.backlog.items() || self.backlog.items() == a.backlog.items().push(slot as u32),
            work_due(g1.q.view()) ==> self.backlog.items().contains(slot as u32),
            quictls::api::hs_open(g1.q.view()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= g1.q.view().v_conn_spec().v_hs_dl_spec(),
            self.slots@ == a.slots@.update(slot as int, Some(g1)),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            self.route == a.route,
            self.free == a.free,
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: g1.q.view(), mem: g1.q.mem_len(), ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                ..a.v@
            }),
            vs.len() > 1,
            vs[0] == a.v@,
            forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] unit_ok(vs[i], Unit::Slot { c: slot }, vs[i + 1]),
            vs[vs.len() - 2].timers == a.v@.timers && vs[vs.len() - 2].backlog == a.v@.backlog && units_frame(
                a.v@,
                vs[vs.len() - 2],
                Some(slot),
            ),
            vs.last() == counted(a.v@, slot, g0.q.view(), g0.q.mem_len()),
        ensures
            self.inv(),
            drained_to(a.v@, slot, vs.update(vs.len() - 1, self.v@), self.v@),
    {
        hide(unit_ok);
        reveal(drain_ok);
        let n = vs.len() - 1;
        let prev = vs[n - 1];
        assert(unit_ok(vs[n - 1], Unit::Slot { c: slot }, vs[n - 1 + 1]));
        self.lemma_drain_end(a, slot, g0, g1);
        lemma_drain_step(a.v@, slot, prev, g0.q.view(), g0.q.mem_len(), self.v@);
        lemma_chain_end(slot, vs, self.v@);
    }

    /// `lemma_drain_end`'s count of the handshakes.
    #[verifier::spinoff_prover]
    proof fn lemma_drain_hs(&self, a: Self, slot: ConnId, g0: SlotG<S>, g1: SlotG<S>)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot_base(a.slots@[slot as int]->Some_0, a.v@.slots[slot]),
            g0.q.wf(),
            count_kept::<S>(a.v@.slots[slot].q, g0.q.view()),
            g1.q == g0.q,
            g0.hshake == a.slots@[slot as int]->Some_0.hshake,
            g1.hshake == !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == a.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g1.hshake { 1int } else { 0int }),
            self.v@.slots == a.v@.slots.insert(slot, SpecSlot { q: g1.q.view(), mem: g1.q.mem_len(), ..a.v@.slots[slot] }),
        ensures
            self.hs == handshakes(self.v@).len(),
    {
        let v0 = a.v@;
        let w = self.v@;
        a.lemma_drain_slot(slot);
        a.lemma_back_facts(slot, g1.q.view());
        assert(w.slots.dom() =~= v0.slots.dom());
        assert(w.slots.dom() =~= v0.slots.dom().insert(slot));
        lemma_theorem_mem_values();
        let h0 = handshakes(v0);
        assert(h0.finite()) by {
            vstd::set_lib::lemma_len_subset(h0, v0.slots.dom());
        }
        if !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt) {
            assert(h0.insert(slot) =~= h0.remove(slot).insert(slot));
        }
        assert(a.hs == h0.len()) by {
            reveal(UnitsG::inv);
        }
        assert(g0.hshake == h0.contains(slot));
        assert(handshakes(w) =~= if g1.hshake { h0.insert(slot) } else { h0.remove(slot) });
        assert(self.hs == handshakes(w).len());
    }

    /// `lemma_drain_end`'s slot and ring: the drained slot's tail keeps the server's invariant.
    #[verifier::spinoff_prover]
    proof fn lemma_drain_tail(&self, a: Self, slot: ConnId, g0: SlotG<S>, g1: SlotG<S>)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot_base(a.slots@[slot as int]->Some_0, a.v@.slots[slot]),
            g0.q.wf(),
            g0.hshake == a.slots@[slot as int]->Some_0.hshake,
            g0.addrs == a.slots@[slot as int]->Some_0.addrs,
            count_kept::<S>(a.v@.slots[slot].q, g0.q.view()),
            !quic::conn::v_has_records(g0.q.view().v_conn_spec()),
            g1.q == g0.q,
            g1.addrs == g0.addrs,
            g1.hshake == !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == a.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g1.hshake { 1int } else { 0int }),
            self.timers.wf() && self.timers.cap() == a.timers.cap(),
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            qs_next_timeout_kp(g1.q.view(), idx_of(self.timers.view(), slot as u32)),
            self.backlog.wf() && self.backlog.cap() == a.backlog.cap(),
            self.backlog.items() == a.backlog.items() || self.backlog.items() == a.backlog.items().push(slot as u32),
            work_due(g1.q.view()) ==> self.backlog.items().contains(slot as u32),
            quictls::api::hs_open(g1.q.view()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= g1.q.view().v_conn_spec().v_hs_dl_spec(),
            self.slots@ == a.slots@.update(slot as int, Some(g1)),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            self.route == a.route,
            self.free == a.free,
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: g1.q.view(), mem: g1.q.mem_len(), ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                ..a.v@
            }),
        ensures
            units_inv(self.v@),
            self.v@.slots.dom().finite(),
            units_frame(a.v@, self.v@, Some(slot)),
            handshakes(self.v@) == if !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt) {
                handshakes(a.v@).insert(slot)
            } else {
                handshakes(a.v@).remove(slot)
            },
            slot_inv(self.v@.cfg.reset_key, self.v@.slots[slot], slot, self.v@.timers),
            crate::fair::ring_grew(a.v@.backlog, self.v@.backlog),
    {
        let v0 = a.v@;
        let w = self.v@;
        a.lemma_back_facts(slot, g1.q.view());
        g1.q.lemma_wf();
        a.backlog.lemma_unique();
        self.backlog.lemma_unique();
        lemma_timers_at(a.timers.view(), v0.timers, self.timers.view(), slot);
        lemma_ring(v0.backlog, a.backlog.items(), self.backlog.items(), slot as u32, false, w.slots);
        lemma_ring_popped(a.backlog.items(), self.backlog.items(), slot as u32, false);
        lemma_theorem_mem_values();
        assert(w.slots.dom() =~= v0.slots.dom());
        assert(w.slots.dom() =~= v0.slots.dom().insert(slot));
        assert(base_ok(v0, w, slot));
        assert(self.slots@ =~= a.slots@.update(slot as int, Some(g1)));
        assert(slot_base(g1, w.slots[slot]));
        assert(slot_inv(w.cfg.reset_key, w.slots[slot], slot, w.timers));
        let qs = seq![g1.q.view()];
        let ts = seq![w.route];
        assert(tail_views(w, slot, qs, ts, false, w.route).last() =~= w) by {
            assert(w.slots.insert(slot, SpecSlot { q: g1.q.view(), ..w.slots[slot] }) =~= w.slots);
        }
        lemma_tail_end(v0, w, slot, qs, ts, false, w.route);
    }

    /// `drain_unit`'s end, from what `settle` and `set_slot` ensure.
    #[verifier::spinoff_prover]
    proof fn lemma_drain_end(&self, a: Self, slot: ConnId, g0: SlotG<S>, g1: SlotG<S>)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot_base(a.slots@[slot as int]->Some_0, a.v@.slots[slot]),
            g0.q.wf(),
            g0.hshake == a.slots@[slot as int]->Some_0.hshake,
            g0.addrs == a.slots@[slot as int]->Some_0.addrs,
            count_kept::<S>(a.v@.slots[slot].q, g0.q.view()),
            !quic::conn::v_has_records(g0.q.view().v_conn_spec()),
            g1.q == g0.q,
            g1.addrs == g0.addrs,
            g1.hshake == !g1.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == a.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g1.hshake { 1int } else { 0int }),
            self.timers.wf() && self.timers.cap() == a.timers.cap(),
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            qs_next_timeout_kp(g1.q.view(), idx_of(self.timers.view(), slot as u32)),
            self.backlog.wf() && self.backlog.cap() == a.backlog.cap(),
            self.backlog.items() == a.backlog.items() || self.backlog.items() == a.backlog.items().push(slot as u32),
            work_due(g1.q.view()) ==> self.backlog.items().contains(slot as u32),
            quictls::api::hs_open(g1.q.view()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= g1.q.view().v_conn_spec().v_hs_dl_spec(),
            self.slots@ == a.slots@.update(slot as int, Some(g1)),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            self.route == a.route,
            self.free == a.free,
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: g1.q.view(), mem: g1.q.mem_len(), ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                ..a.v@
            }),
        ensures
            self.inv(),
            a.v@.slots.dom().len() <= MAX_CONNS,
            units_frame(a.v@, self.v@, Some(slot)),
            self.v@.slots[slot].addrs == a.v@.slots[slot].addrs && self.v@.slots[slot].started == a.v@.slots[slot].started,
            self.v@.route == a.v@.route && self.v@.hist == a.v@.hist && self.v@.cfg == a.v@.cfg,
            self.v@.last_now == a.v@.last_now && self.v@.stop == a.v@.stop && self.v@.size == a.v@.size,
            self.v@.slots.contains_key(slot),
            self.v@.slots[slot].q == g0.q.view(),
            crate::fair::ring_grew(a.v@.backlog, self.v@.backlog),
    {
        self.lemma_drain_tail(a, slot, g0, g1);
        let v0 = a.v@;
        let w = self.v@;
        g1.q.lemma_wf();
        self.lemma_drain_hs(a, slot, g0, g1);
        assert(self.free_ok());
        assert(self.tables_ok());
        assert(rested::<S>(v0.slots[slot].q)) by {
            reveal(routes_ok);
            assert(rested::<S>(v0.slots[slot].q) && S::cid_clean(v0.slots[slot].q));
        }
        lemma_routes_q::<S>(v0, slot, w);
        assert(armed(w, slot));
        Self::lemma_inv_after(a, *self, slot, Some(g1));
    }

    /// Of the invariant, what `drain_unit` takes the slot by.
    proof fn lemma_drain_slot(&self, slot: ConnId)
        requires
            self.inv(),
            self.v@.slots.contains_key(slot),
        ensures
            slot < MAX_CONNS && self.slots@.len() == MAX_CONNS,
            self.slots@[slot as int] is Some,
            slot_ok(self.slots@[slot as int]->Some_0, self.v@.slots[slot]),
            self.v@.slots.dom().len() <= MAX_CONNS,
            super::owners::held_ok(self.owners, self.slots@),
    {
        self.lemma_back_facts(slot, self.v@.slots[slot].q);
        super::impl_units::lemma_hs_cap(self.v@);
        assert(slot_ok(self.slots@[slot as int]->Some_0, self.v@.slots[slot]));
    }

    /// `drain_unit`'s end with no record: nothing moved.
    #[verifier::spinoff_prover]
    proof fn lemma_drain_none(&self, a: Self, slot: ConnId)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            self.slots@ == a.slots@.update(slot as int, a.slots@[slot as int]),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            self.route == a.route && self.free == a.free && self.timers == a.timers && self.backlog == a.backlog,
            self.hs == a.hs && self.v == a.v && self.handler == a.handler,
        ensures
            self.inv(),
            units_frame(a.v@, self.v@, Some(slot)),
            crate::fair::ring_grew(a.v@.backlog, self.v@.backlog),
            drain_ok(a.v@, slot, self.v@),
    {
        reveal(drain_ok);
        reveal(ready_kept);
        a.lemma_armed_once();
        a.lemma_back_facts(slot, a.v@.slots[slot].q);
        assert(a.v@.slots.insert(slot, a.v@.slots[slot]) =~= a.v@.slots);
        assert(armed(self.v@, slot));
        Self::lemma_inv_after(a, *self, slot, a.slots@[slot as int]);
        crate::fair::lemma_grew_same(a.v@.backlog);
    }

    /// `drain_unit`'s end: the drained slot back, its timer and its place in the ring set.
    #[verifier::spinoff_prover]
    fn drain_store(&mut self, Ghost(a): Ghost<Self>, slot: ConnId, g: SlotG<S>, vs: Ghost<Seq<SpecServer>>, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<Seq<SpecServer>>)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot < MAX_CONNS,
            slot_base(a.slots@[slot as int]->Some_0, a.v@.slots[slot]),
            *old(self) == (Self { slots: old(self).slots, owners: old(self).owners, ..a }),
            old(self).slots@ == a.slots@.update(slot as int, None),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            g.q.wf(),
            g.hshake == a.slots@[slot as int]->Some_0.hshake,
            g.addrs == a.slots@[slot as int]->Some_0.addrs,
            count_kept::<S>(a.v@.slots[slot].q, g.q.view()),
            ready_kept(a.v@.slots[slot].q, g.q.view()),
            !quic::conn::v_has_records(g.q.view().v_conn_spec()),
            drain_run(a.v@, slot, vs@),
            vs@.len() > 1,
            vs@.last() == counted(a.v@, slot, g.q.view(), g.q.mem_len()),
            old(b).n() >= 4 * x_q(0) + x_tm() + 1 + X_OWN,
        ensures
            final(self).inv(),
            drained_to(a.v@, slot, r@, final(self).v@),
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1 + X_OWN,
            S::capped() ==> final(b).asked() <= old(b).asked(),
    {
        hide(UnitsG::inv);
        let ghost v0 = a.v@;
        let ghost s0 = v0.slots[slot];
        let ghost mut vs = vs@;
        let c = slot as usize;
        let mut g = g;
        proof {
            a.lemma_drain_slot(slot);
            g.q.lemma_wf();
        }
        let ghost g0 = g;
        proof {
            a.lemma_back_facts(slot, g.q.view());
        }
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, c as u32, Tracked(b));
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..s0 };
        let ghost z = SpecServer {
            slots: v0.slots.insert(slot, sl),
            timers: timers_at(v0.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            ..v0
        };
        let ghost g1 = g;
        self.set_slot(c, Some(g), Tracked(b));
        self.v = Ghost(z);
        proof {
            assert(self.slots@ =~= a.slots@.update(c as int, Some(g1)));
            self.lemma_drain_finish(a, slot, g0, g1, vs);
            vs = vs.update(vs.len() - 1, self.v@);
        }
        Ghost(vs)
    }

    /// Every record of `slot`'s loss recovery processed (RFC 9002 §6.3: what one ACK or timeout marks lost is
    /// acted on before the next send), then its timer re-armed: a `Unit::Slot` step for each record.
    #[verifier::spinoff_prover]
    pub(crate) fn drain_unit(&mut self, slot: ConnId, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<Seq<SpecServer>>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_drain(),
        ensures
            final(self).inv(),
            drained_to(old(self).v@, slot, r@, final(self).v@),
            S::capped() && sized() ==> final(b).asked() <= old(b).asked() + quic::api_spec::mem_ask::m_c_records(),
            old(b).n() - final(b).n() <= x_drain(),
    {
        hide(UnitsG::inv);
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost s0 = v0.slots[slot];
        let ghost a0 = b.asked();
        let ghost b0 = b.n();
        proof {
            self.lemma_drain_slot(slot);
            lemma_ev_drop_values();
        }
        let c = slot as usize;
        let mut g = self.take_slot(c, Tracked(b)).unwrap();
        let ghost q0 = g.q.view();
        proof {
        }
        let ghost w = quic::api_spec::mem_ask::m_c_weight();
        let (i, Ghost(vs0)) = drain_loop(&mut g, Ghost(v0), Ghost(slot), Tracked(b));
        let ghost mut vs = vs0;
        proof {
            g.q.lemma_wf();
        }
        if i == 0 {
            self.set_slot(c, Some(g), Tracked(b));
            proof {
                assert(self.slots@ =~= a.slots@.update(c as int, a.slots@[c as int]));
                self.lemma_drain_none(a, slot);
                assert(vs =~= seq![v0]);
            }
            return Ghost(vs);
        }
        let Ghost(vs1) = self.drain_store(Ghost(a), slot, g, Ghost(vs), Tracked(b));
        Ghost(vs1)
    }

}

/// Unreachable: an address for a path the connection never received on (N7 rules it out).
fn from_none() -> (r: Addr)
    requires
        false,
{
    Addr { b: [0u8; 19], local: [0u8; 16], link: [0u8; 4] }
}

} // verus!
