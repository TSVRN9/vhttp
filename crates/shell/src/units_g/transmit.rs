//! The transmit unit (UNITS-2): slot `slot`'s datagrams, each sent to its path's address and
//! recorded with the result `send` gave (`sent_ok`), until the connection has nothing to send (`polled_out`), at most
//! `MAX_POLL_DGRAMS` of them by the connection's own measure (`v_poll_left`), so no cap is needed;
//! then the slot's bookkeeping (`settle`: its timer re-armed, T6's flag, the ring).
use vstd::prelude::*;

use super::costs::*;
use super::impl_units::*;
use super::needs::*;
use super::state::*;
use super::tail::settle;
#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
use crate::io::Io;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;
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
use quictls::api_spec::qs_kp::{qs_aead_close, qs_updated, qs_tx_kp};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use crate::wake::{armed, lemma_transmit_later, ready, sent_later};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
#[cfg(verus_keep_ghost)]
use quictls::api::hs_dl_kept;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

#[cfg(verus_keep_ghost)]
use crate::wire::{got_of, sent_of};

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::kept;

verus! {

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
        chain[k + 1] == chain[k] || transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()),
        w.slots[slot].addrs == v0.slots[slot].addrs,
        w.slots[slot].started == v0.slots[slot].started,
    ensures
        sends_chain(v0, slot, now, w, chain, paths),
{
    let k2 = w.hist.len() - v0.hist.len();
    assert(k2 == k);
    assert(chain.len() == k2 + 2 && paths.len() == k2);
    assert(chain[0] == v0.slots[slot].q && chain.last() == w.slots[slot].q);
    assert(chain[k2 + 1] == chain[k2] || transmit_step(chain[k2], now, chain[k2 + 1], None, Seq::empty()));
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

/// A datagram `transmit` returned leaves one fewer to send, the close the glue makes first (`qs_aead_close`) included.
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
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(a, now, p is Some), m, now) && qs_tx_kp(m, now, z, p, out);
    assert(polls_left(m) <= polls_left(a));
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, z.h3s, now, dg) && (p is Some <==> dg is Some)
        && (dg matches Some(x) ==> p == Some(x.path));
    assert(polls_left(z) < polls_left(m));
}

/// `calls` transmits of at most `x_q(MAX_DATAGRAM)` and the bookkeeping fit `MAX_POLLS` units.
pub proof fn lemma_tx_room(calls: nat, n: nat)
    requires
        calls <= MAX_POLLS,
    ensures
        calls * x_q(MAX_DATAGRAM as nat) + 4 * x_q(0) + x_tm() + SHELL_OPS <= MAX_POLLS as nat * x_unit(n),
        calls < MAX_POLLS ==> calls * x_q(MAX_DATAGRAM as nat) + x_q(MAX_DATAGRAM as nat) + 4 * x_q(0) + x_tm() + SHELL_OPS
            <= MAX_POLLS as nat * x_unit(n),
        calls * x_q(MAX_DATAGRAM as nat) + x_q(MAX_DATAGRAM as nat) == (calls + 1) * x_q(MAX_DATAGRAM as nat),
{
    lemma_envelope_values();
    lemma_turn_values();
    quictls::api::lemma_qs_cost_values();
    let t = x_q(MAX_DATAGRAM as nat);
    let u = x_unit(n);
    let p = MAX_POLLS as nat;
    assert(u >= 0x4000_0000_0000);
    assert(MAX_DATAGRAM == 1200);
    assert(t == x_q(0) + 1200 * 0x200_0000);
    assert(t + 5 * x_q(0) + 2 * x_tm() <= u);
    assert(calls * t + t == (calls + 1) * t) by (nonlinear_arith);
    if calls < p {
        assert(calls * t <= calls * u) by (nonlinear_arith)
            requires
                t <= u,
        ;
        assert(calls * u + u <= p * u) by (nonlinear_arith)
            requires
                calls + 1 <= p,
        ;
    } else {
        assert((calls - 1) * t <= (calls - 1) * u) by (nonlinear_arith)
            requires
                t <= u,
                calls >= 1,
        ;
        assert((calls - 1) * t + t == calls * t) by (nonlinear_arith)
            requires
                calls >= 1,
        ;
        assert((calls - 1) * u + u == p * u) by (nonlinear_arith)
            requires
                calls == p,
        ;
    }
}

/// A slot taken out and put back.
proof fn lemma_put_back<T>(s: Seq<T>, i: int, y: T, x: T)
    requires
        0 <= i < s.len(),
    ensures
        s.update(i, y).update(i, x) == s.update(i, x),
{
    assert(s.update(i, y).update(i, x) =~= s.update(i, x));
}

/// The connection's memory bound alone (`lemma_wf` brings its whole invariant).
proof fn lemma_q_mem<'a, S: QsNeeds<'a>>(q: &S)
    requires
        q.wf(),
    ensures
        q.mem_len() <= quictls::api::mem_qs(),
{
    q.lemma_wf();
}

/// `sent_later` from the last poll and the slot's new timer.
proof fn lemma_tx_later(v0: SpecServer, slot: ConnId, now: u64, w: SpecServer, idx: Map<u32, u64>)
    requires
        w.timers == timers_at(v0.timers, idx, slot),
        qs_next_timeout_kp(w.slots[slot].q, idx_of(idx, slot as u32)),
        now < u64::MAX && ready(v0.slots[slot].q, now) ==> ready(w.slots[slot].q, now),
        w.slots[slot].q.v_conn_spec().v_acks_later(now),
    ensures
        sent_later(v0, slot, now, w),
{
}

/// What the view `w` after a transmit unit shows of its `k` sends and its last poll (`chain`), `sl` the slot's new state.
#[verifier::spinoff_prover]
proof fn lemma_sent_view(v0: SpecServer, slot: ConnId, now: u64, w: SpecServer, sl: SpecSlot, idx: Map<u32, u64>,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        k >= 0,
        w.slots == v0.slots.insert(slot, sl),
        sl == (SpecSlot { q: sl.q, mem: sl.mem, ..v0.slots[slot] }),
        w.timers == timers_at(v0.timers, idx, slot),
        w.hist.len() == v0.hist.len() + k,
        chain.len() == k + 2 && paths.len() == k,
        chain[0] == v0.slots[slot].q && chain.last() == sl.q,
        transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()),
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(w.hist, v0.hist.len() as int, v0.slots[slot], now, paths, chain, i),
        qs_next_timeout_kp(sl.q, idx_of(idx, slot as u32)),
        now < u64::MAX && ready(v0.slots[slot].q, now) ==> ready(sl.q, now),
        sl.q.v_conn_spec().v_acks_later(now),
    ensures
        sends_chain(v0, slot, now, w, chain, paths),
        polled_out(slot, now, w),
        sent_later(v0, slot, now, w),
{
    lemma_sends(v0, slot, now, w, chain, paths, k);
    assert(transmit_step(chain[k], now, w.slots[slot].q, None, Seq::empty()));
    lemma_tx_later(v0, slot, now, w, idx);
}

/// A transmit unit's envelope covers `MAX_POLLS` units and the bookkeeping.
proof fn lemma_tx_envelope(b0: nat, n: nat)
    requires
        b0 >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, n),
    ensures
        b0 >= MAX_POLLS as nat * x_unit(n) + SHELL_OPS,
{
    lemma_turn_values();
    assert(b0 >= MAX_POLLS as nat * x_unit(n) + SHELL_OPS) by (nonlinear_arith)
        requires
            c_turn_byte() == 0x800_0000,
            MAX_POLLS == 1024 && MAX_DATAGRAM == 1200 && SHELL_OPS == 0x100,
            b0 >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, n),
    ;
}

/// The bookkeeping after a transmit unit's `k + 1` polls: `settle`'s and the slot's move back.
spec fn x_tx_end() -> nat {
    4 * x_q(0) + x_tm() + 1
}

/// `k + 1` polls, from `b0` to `b1`, leave the bookkeeping's budget.
proof fn lemma_tx_spent(b0: nat, b1: nat, k: nat, n: nat)
    requires
        b0 >= MAX_POLLS as nat * x_unit(n) + SHELL_OPS,
        k < MAX_POLLS,
        b0 - b1 <= (k + 1) * x_q(MAX_DATAGRAM as nat) + 1,
    ensures
        b1 >= x_tx_end(),
        b0 - b1 + x_tx_end() <= MAX_POLLS as nat * x_unit(n),
{
    lemma_turn_values();
    lemma_tx_room(k + 1, n);
}

/// A transmit unit's whole cost.
proof fn lemma_tx_total(b0: nat, b1: nat, b2: nat, d: nat, n: nat)
    requires
        b0 - b1 + x_tx_end() <= MAX_POLLS as nat * x_unit(n),
        b1 - b2 <= x_tx_end(),
    ensures
        b0 - b2 <= x_transmit(d, n),
{
    lemma_turn_values();
}

/// What a transmit unit's `k + 1` polls on slot `slot` of `v0` leave: the slot's connection `q`, the states between
/// (`chain`), each send's path, and the history `h`.
#[verifier::opaque]
spec fn sends_polled<'a, S: QsNeeds<'a>>(v0: SpecServer, slot: ConnId, now: u64, q: SpecQuicServer, chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>, h: Seq<Ev>, k: nat) -> bool {
    let s0 = v0.slots[slot];
    &&& S::cid_routed(q) == S::cid_routed(s0.q)
    &&& S::cid_clean(q) == S::cid_clean(s0.q)
    &&& no_adds(qlog(q))
    &&& hs_dl_kept(s0.q, q)
    &&& now < u64::MAX && ready(s0.q, now) ==> ready(q, now)
    &&& q.v_conn_spec().v_acks_later(now)
    &&& k < MAX_POLLS
    &&& chain.len() == k + 2 && paths.len() == k
    &&& chain[0] == s0.q && chain.last() == q
    &&& transmit_step(chain[k as int], now, chain[k as int + 1], None, Seq::empty())
    &&& h.len() == v0.hist.len() + k && h.take(v0.hist.len() as int) == v0.hist
    &&& forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, v0.hist.len() as int, s0, now, paths, chain, i)
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// `Units::transmit`.
    #[verifier::spinoff_prover]
    pub fn transmit_unit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            sent_ok(old(self).v@, slot, now, final(self).v@),
            polled_out(slot, now, final(self).v@),
            admitted_ok(old(self).v@, final(self).v@),
            unit_frame(old(self).v@, final(self).v@, Some(slot)),
            crate::fair::ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            sent_later(old(self).v@, slot, now, final(self).v@),
            old(b).n() - final(b).n() <= x_transmit(sent_since(old(self).v@, final(self).v@), old(self).v@.size),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost b0 = b.n();
        let ghost n = v0.size;
        proof {
            lemma_tx_envelope(b0, n);
        }
        let mut g = self.take_sender(slot, Tracked(b));
        let ghost s0 = v0.slots[slot];
        let (k, Ghost(chain), Ghost(paths), Ghost(h)) = Self::transmit_polls(&mut g, now, io, Ghost(s0), Ghost(v0.hist), Ghost(n), Tracked(b));
        let ghost b1 = b.n();
        proof {
            lemma_tx_spent(b0, b1, k as nat, n);
            assert(sends_polled::<S>(v0, slot, now, g.q.view(), chain, paths, h, k as nat)) by {
                reveal(sends_polled);
            }
        }
        self.end_sender(slot, g, now, Ghost(a), Ghost(chain), Ghost(paths), Ghost(h), Ghost(k as nat), Tracked(b));
        proof {
            lemma_tx_total(b0, b1, b.n(), sent_since(v0, self.v@), n);
        }
    }

    /// A transmit unit's end: the slot's timer, backlog entry and handshake count (`settle`), the slot back in the
    /// table, and the view after the `k` sends of `h` (split out for the rlimit).
    #[verifier::spinoff_prover]
    fn end_sender(
        &mut self,
        slot: ConnId,
        g: SlotG<S>,
        now: u64,
        Ghost(a): Ghost<Self>,
        Ghost(chain): Ghost<Seq<SpecQuicServer>>,
        Ghost(paths): Ghost<Seq<PathId>>,
        Ghost(h): Ghost<Seq<Ev>>,
        Ghost(k): Ghost<nat>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot < a.slots@.len() && slot < MAX_CONNS,
            old(self).slots@ == a.slots@.update(slot as int, None),
            old(self).cfg == a.cfg && old(self).names == a.names && old(self).stop == a.stop && old(self).tp == a.tp
                && old(self).adm == a.adm && old(self).free == a.free,
            old(self).route == a.route && old(self).timers == a.timers,
            old(self).backlog == a.backlog && old(self).hs == a.hs && old(self).v == a.v,
            g.q.wf(),
            addrs_ok(g.addrs, a.v@.slots[slot].addrs),
            S::qs_paths(g.q.view()).subset_of(a.v@.slots[slot].addrs.dom()),
            g.hshake == handshakes(a.v@).contains(slot),
            g.hshake ==> a.hs >= 1,
            a.hs <= MAX_CONNS,
            a.timers.wf() && a.timers.cap() == MAX_CONNS,
            a.backlog.wf() && a.backlog.cap() == MAX_CONNS,
            sends_polled::<S>(a.v@, slot, now, g.q.view(), chain, paths, h, k),
            old(b).n() >= x_tx_end(),
        ensures
            final(self).inv(),
            final(self).v@.hist == h,
            sent_ok(a.v@, slot, now, final(self).v@),
            polled_out(slot, now, final(self).v@),
            admitted_ok(a.v@, final(self).v@),
            unit_frame(a.v@, final(self).v@, Some(slot)),
            sent_later(a.v@, slot, now, final(self).v@),
            crate::fair::ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_tx_end(),
    {
        let mut g = g;
        let ghost v0 = a.v@;
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, slot as u32, Tracked(b));
        proof {
            lemma_q_mem(&g.q);
        }
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..v0.slots[slot] };
        let ghost w = SpecServer {
            slots: v0.slots.insert(slot, sl),
            timers: timers_at(v0.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            hist: h,
            ..v0
        };
        let ghost x = Some(g);
        self.set_slot(slot as usize, Some(g), Tracked(b));
        self.v = Ghost(w);
        proof {
            lemma_put_back(a.slots@, slot as int, None, x);
            lemma_ring_popped(a.backlog.items(), self.backlog.items(), slot as u32, false);
            self.lemma_sender_end(a, slot, g, sl.mem, now, chain, paths, h, k);
        }
    }

    /// The slot's handshake deadline is its start's still, its connection now `q` (`units_inv` kept out of the caller).
    proof fn lemma_sender_hs(&self, slot: ConnId, q: SpecQuicServer)
        requires
            self.inv(),
            self.v@.slots.contains_key(slot),
            hs_dl_kept(self.v@.slots[slot].q, q),
        ensures
            hs_at(SpecSlot { q, ..self.v@.slots[slot] }),
    {
        lemma_slot_hs(self.v@, slot, q);
    }

    /// The state after a transmit unit: slot `slot` (`g`) back in the table of `a`, `settle` done, the view as `end_sender`
    /// sets it.
    #[verifier::spinoff_prover]
    proof fn lemma_sender_end(&self, a: Self, slot: ConnId, g: SlotG<S>, mem: nat, now: u64, chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>, h: Seq<Ev>, k: nat)
        requires
            a.inv(),
            a.v@.slots.contains_key(slot),
            slot < a.slots@.len() && slot < MAX_CONNS,
            self.slots@ == a.slots@.update(slot as int, Some(g)),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.tp == a.tp && self.adm == a.adm
                && self.free == a.free,
            self.route == a.route,
            g.q.wf(),
            mem == g.q.mem_len(),
            addrs_ok(g.addrs, a.v@.slots[slot].addrs),
            S::qs_paths(g.q.view()).subset_of(a.v@.slots[slot].addrs.dom()),
            sends_polled::<S>(a.v@, slot, now, g.q.view(), chain, paths, h, k),
            self.v@ == (SpecServer {
                slots: a.v@.slots.insert(slot, SpecSlot { q: g.q.view(), mem, ..a.v@.slots[slot] }),
                timers: timers_at(a.v@.timers, self.timers.view(), slot),
                backlog: ring_view(self.backlog.items()),
                hist: h,
                ..a.v@
            }),
            // `settle`
            g.hshake == !g.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            self.hs as int == a.hs as int - (if handshakes(a.v@).contains(slot) { 1int } else { 0int }) + (if g.hshake {
                1int
            } else {
                0int
            }),
            self.timers.wf() && self.timers.cap() == MAX_CONNS,
            forall|s: u32|
                s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            qs_next_timeout_kp(g.q.view(), idx_of(self.timers.view(), slot as u32)),
            self.backlog.wf() && self.backlog.cap() == MAX_CONNS,
            self.backlog.items() == a.backlog.items() || self.backlog.items() == a.backlog.items().push(slot as u32),
            work_due(g.q.view()) ==> self.backlog.items().contains(slot as u32),
            quictls::api::hs_open(g.q.view()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= g.q.view().v_conn_spec().v_hs_dl_spec(),
        ensures
            self.inv(),
            sent_ok(a.v@, slot, now, self.v@),
            polled_out(slot, now, self.v@),
            admitted_ok(a.v@, self.v@),
            unit_frame(a.v@, self.v@, Some(slot)),
            sent_later(a.v@, slot, now, self.v@),
    {
        reveal(sends_polled);
        let v0 = a.v@;
        let sl = SpecSlot { q: g.q.view(), mem, ..v0.slots[slot] };
        assert(self.v@.slots[slot] == sl);
        lemma_q_mem(&g.q);
        a.lemma_sender_hs(slot, g.q.view());
        lemma_sent_view(v0, slot, now, self.v@, sl, self.timers.view(), chain, paths, k as int);
        self.lemma_transmit_end(a, slot, Some(g), chain, paths, now, k, a.backlog.items(), handshakes(v0).contains(slot));
    }

    /// The slot a transmit unit sends from, out of the table, with what the unit's calls need of it (split out for the
    /// rlimit).
    fn take_sender(&mut self, slot: ConnId, Tracked(b): Tracked<&mut Budget>) -> (g: SlotG<S>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= 1,
        ensures
            slot < old(self).slots@.len() && slot < MAX_CONNS,
            final(self).slots@ == old(self).slots@.update(slot as int, None),
            final(self).cfg == old(self).cfg && final(self).names == old(self).names && final(self).stop == old(self).stop
                && final(self).tp == old(self).tp && final(self).adm == old(self).adm && final(self).free == old(self).free,
            final(self).route == old(self).route && final(self).timers == old(self).timers,
            final(self).backlog == old(self).backlog && final(self).hs == old(self).hs && final(self).v == old(self).v,
            final(self).handler == old(self).handler,
            g.q.wf(),
            g.q.view() == old(self).v@.slots[slot].q,
            addrs_ok(g.addrs, old(self).v@.slots[slot].addrs),
            S::qs_paths(g.q.view()).subset_of(old(self).v@.slots[slot].addrs.dom()),
            no_adds(qlog(g.q.view())),
            g.hshake == handshakes(old(self).v@).contains(slot),
            g.hshake ==> old(self).hs >= 1,
            old(self).hs <= MAX_CONNS,
            old(self).timers.wf() && old(self).timers.cap() == MAX_CONNS,
            old(self).backlog.wf() && old(self).backlog.cap() == MAX_CONNS,
            old(b).n() - final(b).n() == 1,
    {
        let ghost a = *self;
        proof {
            lemma_slot_no_adds::<S>(a.v@, slot);
            super::impl_units::lemma_hs_cap(a.v@);
        }
        match self.take_slot(slot as usize, Tracked(b)) {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                loop
                    invariant
                        false,
                    decreases 0int,
                {
                }
            },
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
            S::qs_paths(s0.q).subset_of(s0.addrs.dom()),
            no_adds(qlog(s0.q)),
            old(b).n() >= MAX_POLLS as nat * x_unit(n),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(h0) ==> final(io).seen().sent == sent_of(
                r.3@,
            ),
            final(g).q.wf(),
            final(g).addrs == old(g).addrs,
            final(g).hshake == old(g).hshake,
            S::qs_paths(final(g).q.view()).subset_of(S::qs_paths(s0.q)),
            S::cid_routed(final(g).q.view()) == S::cid_routed(s0.q),
            S::cid_clean(final(g).q.view()) == S::cid_clean(s0.q),
            no_adds(qlog(final(g).q.view())),
            hs_dl_kept(s0.q, final(g).q.view()),
            r.0 < MAX_POLLS,
            // the timers later than `now` stay so, and the last call leaves the ACK timers later too.
            now < u64::MAX && ready(s0.q, now) ==> ready(final(g).q.view(), now),
            final(g).q.view().v_conn_spec().v_acks_later(now),
            r.1@.len() == r.0 + 2 && r.2@.len() == r.0,
            r.1@[0] == s0.q && r.1@.last() == final(g).q.view(),
            transmit_step(r.1@[r.0 as int], now, r.1@[r.0 + 1], None, Seq::empty()),
            r.3@.len() == h0.len() + r.0 && r.3@.take(h0.len() as int) == h0,
            forall|i: int| 0 <= i < r.0 ==> #[trigger] sent_at(r.3@, h0.len() as int, s0, now, r.2@, r.1@, i),
            old(b).n() - final(b).n() <= (r.0 + 1) * x_q(MAX_DATAGRAM as nat),
    {
        let ghost mut chain = seq![g.q.view()];
        let ghost mut paths = Seq::<PathId>::empty();
        let ghost mut h = h0;
        let ghost n0 = h0.len() as int;
        let mut k: usize = 0;
        let mut done = false;
        let ghost b0 = b.n();
        proof {
            lemma_tx_room(0, n);
            lemma_poll_bound(g.q.view().v_conn_spec());
        }
        while !done
            invariant
                kept(*old(io), *io),
                io.seen().only_sent(old(io).seen()),
                old(io).seen().sent == sent_of(h0) ==> io.seen().sent == sent_of(h),
                g.q.wf(),
                g.addrs == old(g).addrs,
                g.hshake == old(g).hshake,
                addrs_ok(g.addrs, s0.addrs),
                S::qs_paths(g.q.view()).subset_of(S::qs_paths(s0.q)),
                S::qs_paths(s0.q).subset_of(s0.addrs.dom()),
                S::cid_routed(g.q.view()) == S::cid_routed(s0.q),
                S::cid_clean(g.q.view()) == S::cid_clean(s0.q),
                no_adds(qlog(g.q.view())),
                now < u64::MAX && ready(s0.q, now) ==> ready(g.q.view(), now),
                done ==> g.q.view().v_conn_spec().v_acks_later(now),
                hs_dl_kept(s0.q, g.q.view()),
                k + polls_left(g.q.view()) <= MAX_POLL_DGRAMS || done && k <= MAX_POLL_DGRAMS,
                chain.len() == k + 1,
                paths.len() == k,
                chain[0] == s0.q,
                !done ==> chain.last() == g.q.view(),
                done ==> transmit_step(chain.last(), now, g.q.view(), None, Seq::empty()),
                h.len() == n0 + k,
                n0 == h0.len(),
                h.take(n0) == h0,
                forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
                b0 >= MAX_POLLS as nat * x_unit(n),
                b0 - b.n() <= (k + (if done { 1int } else { 0int })) * x_q(MAX_DATAGRAM as nat),
            decreases (if done { 0int } else { 1int }), polls_left(g.q.view()),
        {
            let ghost a1 = g.q.view();
            proof {
                g.q.lemma_wf();
                lemma_q_le(MAX_DATAGRAM as nat, MAX_DATAGRAM as nat, g.q.mem_len());
                lemma_tx_room(k as nat, n);
            }
            let (p, out) = g.q.transmit(now, Tracked(b));
            proof {
                S::lemma_routed(a1, g.q.view(), arbitrary(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(),
                    arbitrary(), arbitrary(), arbitrary(), p, out@);
                S::lemma_issues(a1, g.q.view(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(), arbitrary(),
                    arbitrary(), arbitrary(), p, out@);
                quictls::api::lemma_hs_dl(a1, g.q.view());
                lemma_tx(a1, now, g.q.view(), p, out@);
                lemma_transmit_later(a1, now, g.q.view(), p, out@);
                if p is Some {
                    lemma_tx_left(a1, now, g.q.view(), p, out@);
                }
            }
            match p {
                None => {
                    proof {
                        S::lemma_paths(a1, g.q.view(), 0);
                    }
                    done = true;
                },
                Some(p) => {
                    proof {
                        S::lemma_paths(a1, g.q.view(), p);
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

    /// `lemma_transmit_end` from what the sends and `settle` leave (split from `transmit_unit` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_transmit_done(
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
            a.inv(),
            a.v@.slots.contains_key(slot),
            self.slots@ == a.slots@.update(slot as int, x),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.tp == a.tp && self.adm == a.adm,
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
            chain.len() == k + 2 && paths.len() == k,
            chain[0] == a.v@.slots[slot].q,
            forall|i: int| 0 <= i < k ==> #[trigger] sent_at(self.v@.hist, a.v@.hist.len() as int, a.v@.slots[slot], now, paths, chain, i),
            transmit_step(chain[k as int], now, chain[k as int + 1], None, Seq::empty()),
            quictls::api::hs_dl_kept(a.v@.slots[slot].q, chain.last()),
            quictls::api::hs_open(chain.last()) ==> self.timers.view().contains_key(slot as u32)
                && self.timers.view()[slot as u32] <= chain.last().v_conn_spec().v_hs_dl_spec(),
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
            no_adds(qlog(chain.last())),
            gh0 == handshakes(a.v@).contains(slot),
            self.hs as int == a.hs as int - (if gh0 { 1int } else { 0int }) + (if !chain.last().v_conn_spec().v_live(
                PacketKind::OneRtt,
            ) { 1int } else { 0int }),
        ensures
            self.inv(),
            sent_ok(a.v@, slot, now, self.v@),
            admitted_ok(a.v@, self.v@),
            unit_frame(a.v@, self.v@, Some(slot)),
            crate::fair::ring_grew(a.v@.backlog, self.v@.backlog),
    {
        lemma_ring_popped(i1, self.backlog.items(), slot as u32, false);
        lemma_slot_hs(a.v@, slot, chain.last());
        lemma_sends(a.v@, slot, now, self.v@, chain, paths, k as int);
        self.lemma_transmit_end(a, slot, x, chain, paths, now, k, i1, gh0);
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
            a.inv(),
            a.v@.slots.contains_key(slot),
            self.slots@ == a.slots@.update(slot as int, x),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.tp == a.tp && self.adm == a.adm,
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
            no_adds(qlog(chain.last())),
            hs_slot_ok(self.v@.slots[slot], slot, self.v@.timers),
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
}

/// Unreachable: an address for a path the connection never received on (N7 rules it out).
fn from_none() -> (r: Addr)
    requires
        false,
{
    Addr { b: [0u8; 19], local: [0u8; 16], link: [0u8; 4] }
}

} // verus!
