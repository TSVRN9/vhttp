//! The transmit unit (UNITS-2): slot `slot`'s datagrams, each sent to its path's address and
//! recorded with the result `send` gave (`sent_ok`), until the connection has nothing to send (`polled_out`), at most
//! `MAX_POLL_DGRAMS` of them by the connection's own measure (`v_poll_left`), so no cap is needed;
//! then the slot's bookkeeping (`settle`: its timer re-armed, T6's flag, the ring); last, the poll of its CID updates (`slot_poll`).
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
#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
use crate::io::Io;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::course::{lemma_underway_sent, most_sent, underway};
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::wire::{lemma_only_none, lemma_only_push};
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

/// A transmit's share, with the bytes it sent or without.
proof fn lemma_tx_share(k: nat, n: nat)
    ensures
        forall|d: nat| MAX_POLLS as nat * x_unit(n) <= #[trigger] x_transmit(d, n),
{
    assert forall|d: nat| MAX_POLLS as nat * x_unit(n) <= #[trigger] x_transmit(d, n) by {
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
            underway(old(io).origin(), old(io).seen(), (MAX_POLL_DGRAMS + 1) as nat),
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_transmit(out_max(), old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            final(io).seen().sent.len() <= old(io).seen().sent.len() + MAX_POLL_DGRAMS,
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
    {
        hide(UnitsG::inv);
        let ghost v0 = self.v@;
        self.transmit_sends(slot, now, io, Tracked(b));
        let ghost v1 = self.v@;
        proof {
            lemma_poll_room(grown(v0.hist, v1.hist), v0.size);
            lemma_tx_share(grown(v0.hist, v1.hist), v0.size);
        }
        self.poll_slot(slot, Tracked(b));
        proof {
            self.lemma_armed_once();
            lemma_unit_done(v0, v1, self.v@, slot, now);
        }
        Ghost(v1)
    }

    /// The sends, and the slot's bookkeeping after them.
    #[verifier::spinoff_prover]
    fn transmit_sends<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>)
        requires
            underway(old(io).origin(), old(io).seen(), (MAX_POLL_DGRAMS + 1) as nat),
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_transmit(out_max(), old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            final(io).seen().sent.len() <= old(io).seen().sent.len() + MAX_POLL_DGRAMS,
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
                + x_tm() + 2,
            S::capped() ==> final(b).asked() <= old(b).asked() + (grown(old(self).v@.hist, final(self).v@.hist) + 1) * m_transmit(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost b0 = b.n();
        let ghost n = v0.size;
        let c = slot as usize;
        proof {
            lemma_turn_values();
            assert(b0 >= MAX_POLLS as nat * x_unit(n) + SHELL_OPS) by (nonlinear_arith)
                requires
                    c_turn_byte() == 0x800_0000,
                    out_max() == 673 * 1200 && SHELL_OPS == 0x300,
                    b0 >= x_transmit(out_max(), n),
            ;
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
        &&& a.inv()
        &&& a.v@.slots.contains_key(slot)
        &&& a.slots@[slot as int] matches Some(g0) && g.addrs == g0.addrs && g.hshake == g0.hshake
        &&& self.slots@ == a.slots@.update(slot as int, None)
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
            old(b).n() >= 4 * x_q(0) + x_tm() + 1,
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
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1,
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
            underway(old(io).origin(), old(io).seen(), (MAX_POLL_DGRAMS + 1) as nat),
            old(g).q.wf(),
            old(g).q.view() == s0.q,
            addrs_ok(old(g).addrs, s0.addrs),
            slot_on_paths(s0),
            rested::<S>(s0.q),
            tokens_held(s0.q.v_conn_spec()),
            old(b).n() >= MAX_POLLS as nat * x_unit(n),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            final(io).seen().sent.len() <= old(io).seen().sent.len() + MAX_POLL_DGRAMS,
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
            r.0 <= MAX_POLL_DGRAMS,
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
            lemma_tx_room(0, n);
            lemma_poll_bound(g.q.view().v_conn_spec());
            lemma_only_none(io.seen());
        }
        while !done
            invariant
                S::capped() ==> b.asked() <= old(b).asked() + (k + (if done { 1int } else { 0int })) * m_transmit(),
                kept(*old(io), *io),
                io.seen().only_sent(old(io).seen()),
                io.seen().sent.len() == old(io).seen().sent.len() + k,
                underway(old(io).origin(), old(io).seen(), (MAX_POLL_DGRAMS + 1) as nat),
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
                if p is Some {
                    lemma_tx_left(a1, now, g.q.view(), p, out@);
                }
            }
            match p {
                None => {
                    proof {
                        lemma_qsg_paths(a1, g.q.view(), 0);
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
                    let ghost before = io.seen();
                    proof {
                        assert(k < MAX_POLL_DGRAMS);
                        lemma_underway_sent(io.origin(), old(io).seen(), before, (MAX_POLL_DGRAMS + 1) as nat, (MAX_POLL_DGRAMS - 1) as nat);
                        assert((MAX_POLL_DGRAMS + 1) as nat + (MAX_POLL_DGRAMS - 1) as nat == (most_sent() - 1) as nat);
                    }
                    let ok = io.send(out.as_slice(), to);
                    proof {
                        lemma_only_push(old(io).seen(), before, crate::wire::went(to, out@, ok));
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
}

/// Unreachable: an address for a path the connection never received on (N7 rules it out).
fn from_none() -> (r: Addr)
    requires
        false,
{
    Addr { b: [0u8; 19], local: [0u8; 16], link: [0u8; 4] }
}

} // verus!
