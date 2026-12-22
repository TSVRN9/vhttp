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
use quictls::api_spec::qs_kp::{qs_aead_close, qs_initiate, qs_tx_kp};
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
    reveal(sends_chain);
    let k2 = w.hist.len() - v0.hist.len();
    assert(k2 == k);
    assert(chain.len() == k2 + 2 && paths.len() == k2);
    assert(chain[0] == v0.slots[slot].q && chain.last() == w.slots[slot].q);
    assert(chain[k2 + 1] == chain[k2] || transmit_step(chain[k2], now, chain[k2 + 1], None, Seq::empty()));
    assert(w.slots[slot].addrs == v0.slots[slot].addrs);
    assert(w.slots[slot].started == v0.slots[slot].started);
}

/// `sends_chain` reads only the history and slot `slot` of the state after.
proof fn lemma_sends_same(v0: SpecServer, slot: ConnId, now: u64, w0: SpecServer, w: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(v0, slot, now, w0, chain, paths),
        w.hist == w0.hist,
        w.slots[slot].q == w0.slots[slot].q,
        w.slots[slot].addrs == w0.slots[slot].addrs,
        w.slots[slot].started == w0.slots[slot].started,
    ensures
        sends_chain(v0, slot, now, w, chain, paths),
{
    reveal(sends_chain);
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
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_initiate(a, now), m, now) && qs_tx_kp(m, now, z, p, out);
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

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// Slot `c` back in the table after its transmit unit, the view moved to `w`.
    #[verifier::spinoff_prover]
    fn transmit_put(
        &mut self,
        c: usize,
        g: SlotG<S>,
        Ghost(a): Ghost<Self>,
        Ghost(now): Ghost<u64>,
        Ghost(k): Ghost<nat>,
        Ghost(chain): Ghost<Seq<SpecQuicServer>>,
        Ghost(paths): Ghost<Seq<PathId>>,
        Ghost(w): Ghost<SpecServer>,
        Ghost(i1): Ghost<Seq<u32>>,
        Ghost(gh0): Ghost<bool>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            c < old(self).slots@.len(),
            old(self).sent_pre(a, c as u64, g, w, chain, paths, now, k, i1, gh0),
            old(b).n() >= 1,
        ensures
            final(self).inv(),
            sent_ok(a.v@, c as u64, now, final(self).v@),
            admitted_ok(a.v@, final(self).v@),
            unit_frame(a.v@, final(self).v@, Some(c as u64)),
            final(self).v@ == w,
            old(b).n() - final(b).n() == 1,
    {
        self.set_slot(c, Some(g), Tracked(b));
        self.v = Ghost(w);
        proof {
            self.lemma_transmit_end(*old(self), a, c as u64, g, w, chain, paths, now, k, i1, gh0);
        }
    }

    /// `transmit_unit`'s end: the slot settled (its timer, T6's flag, the ring) and put back, the view moved to it.
    #[verifier::spinoff_prover]
    fn transmit_close(
        &mut self,
        c: usize,
        g: SlotG<S>,
        Ghost(a): Ghost<Self>,
        Ghost(now): Ghost<u64>,
        Ghost(k): Ghost<nat>,
        Ghost(chain): Ghost<Seq<SpecQuicServer>>,
        Ghost(paths): Ghost<Seq<PathId>>,
        Ghost(w0): Ghost<SpecServer>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            a.inv(),
            a.v@.slots.contains_key(c as u64),
            old(self).slots@ == a.slots@.update(c as int, None),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm,
            old(self).route == a.route && old(self).free == a.free,
            old(self).timers == a.timers && old(self).backlog == a.backlog && old(self).hs == a.hs,
            g.q.wf(),
            a.slots@[c as int] matches Some(g0) && g.addrs == g0.addrs && g.hshake == g0.hshake,
            ({
                let s0 = a.v@.slots[c as u64];
                let q = g.q.view();
                &&& S::qs_paths(q).subset_of(S::qs_paths(s0.q))
                &&& S::cid_routed(q) == S::cid_routed(s0.q)
                &&& S::cid_clean(q) == S::cid_clean(s0.q)
                &&& no_adds(qlog(q))
                &&& hs_dl_kept(s0.q, q)
                &&& k < MAX_POLLS && chain.last() == q
                &&& w0.slots[c as u64] == (SpecSlot { q, ..s0 })
                &&& sends_chain(a.v@, c as u64, now, w0, chain, paths)
                &&& w0.hist.len() == a.v@.hist.len() + k && w0.hist.take(a.v@.hist.len() as int) == a.v@.hist
            }),
            old(b).n() >= 4 * x_q(0) + x_tm() + 1,
        ensures
            final(self).inv(),
            sent_ok(a.v@, c as u64, now, final(self).v@),
            admitted_ok(a.v@, final(self).v@),
            unit_frame(a.v@, final(self).v@, Some(c as u64)),
            final(self).v@.slots[c as u64].q == g.q.view(),
            final(self).v@.hist == w0.hist,
            final(self).v@.timers.contains_key(c as u64) == final(self).timers.view().contains_key(c as u32),
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1,
    {
        let ghost slot = c as u64;
        let ghost v0 = a.v@;
        let ghost i1 = self.backlog.items();
        let ghost gh0 = g.hshake;
        let mut g = g;
        proof {
            assert(slot_ok(a.slots@[c as int]->Some_0, v0.slots[slot]));
            assert(g.hshake == handshakes(v0).contains(slot));
            a.timers.lemma_count_cap();
            super::impl_units::lemma_hs_cap(a.v@);
        }
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, c as u32, Tracked(b));
        proof {
            g.q.lemma_wf();
        }
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..v0.slots[slot] };
        let ghost w = SpecServer {
            slots: v0.slots.insert(slot, sl),
            timers: timers_at(v0.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            hist: w0.hist,
            ..v0
        };
        proof {
            lemma_slot_hs(v0, slot, g.q.view());
            lemma_sends_same(v0, slot, now, w0, w, chain, paths);
            reveal(UnitsG::sent_pre);
            assert(self.sent_pre(a, slot, g, w, chain, paths, now, k, i1, gh0));
        }
        self.transmit_put(c, g, Ghost(a), Ghost(now), Ghost(k), Ghost(chain), Ghost(paths), Ghost(w), Ghost(i1), Ghost(gh0), Tracked(b));
    }

    /// `Units::transmit`.
    #[verifier::spinoff_prover]
    pub fn transmit_unit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, old(self).v@.size),
        ensures
            final(self).inv(),
            sent_ok(old(self).v@, slot, now, final(self).v@),
            polled_out(slot, now, final(self).v@),
            admitted_ok(old(self).v@, final(self).v@),
            unit_frame(old(self).v@, final(self).v@, Some(slot)),
            sent_later(old(self).v@, slot, now, final(self).v@),
            old(b).n() - final(b).n() <= x_transmit(sent_since(old(self).v@, final(self).v@), old(self).v@.size),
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
                    MAX_POLLS == 1024 && MAX_DATAGRAM == 1200 && SHELL_OPS == 0x100,
                    b0 >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, n),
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
        }
        let (k, Ghost(chain), Ghost(paths), Ghost(h)) = Self::transmit_polls(&mut g, now, io, Ghost(s0), Ghost(v0.hist), Ghost(n), Tracked(b));
        let ghost w0 = SpecServer { slots: v0.slots.insert(slot, SpecSlot { q: g.q.view(), ..s0 }), hist: h, ..v0 };
        proof {
            lemma_sends(v0, slot, now, w0, chain, paths, k as int);
        }
        proof {
            lemma_tx_room((k + 1) as nat, n);
            lemma_turn_values();
        }
        self.transmit_close(c, g, Ghost(a), Ghost(now), Ghost(k as nat), Ghost(chain), Ghost(paths), Ghost(w0), Tracked(b));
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

    /// `transmit_unit`'s state once its slot is settled (`transmit_close`): slot `slot` still out of the table, `g` to go back in it and `w`
    /// the view to come. Opaque: the steps after it forward it whole.
    #[verifier::opaque]
    spec fn sent_pre(
        &self,
        a: Self,
        slot: ConnId,
        g: SlotG<S>,
        w: SpecServer,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        now: u64,
        k: nat,
        i1: Seq<u32>,
        gh0: bool,
    ) -> bool {
        &&& a.inv()
        &&& a.v@.slots.contains_key(slot)
        &&& self.slots@ == a.slots@.update(slot as int, None)
        &&& self.cfg == a.cfg && self.tp == a.tp && self.names == a.names && self.adm == a.adm
        &&& self.route == a.route
        &&& self.free == a.free
        &&& slot_base(g, w.slots[slot]) && g.hshake == !w.slots[slot].q.v_conn_spec().v_live(
            PacketKind::OneRtt,
        )
        &&& w == (SpecServer {
            slots: a.v@.slots.insert(slot, SpecSlot { q: chain.last(), mem: w.slots[slot].mem, ..a.v@.slots[slot] }),
            timers: timers_at(a.v@.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            hist: w.hist,
            ..a.v@
        })
        &&& w.slots[slot].mem <= quictls::api::mem_qs()
        &&& sends_chain(a.v@, slot, now, w, chain, paths)
        &&& w.hist.len() == a.v@.hist.len() + k
        &&& k <= MAX_POLLS
        &&& w.hist.take(a.v@.hist.len() as int) == a.v@.hist
        &&& self.timers.wf() && self.timers.cap() == MAX_CONNS
        &&& qs_next_timeout_kp(chain.last(), idx_of(self.timers.view(), slot as u32))
        &&& forall|s: u32|
            s != slot as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s))
        &&& forall|s: u32|
            s != slot as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                == a.timers.view()[s]
        &&& self.backlog.wf() && self.backlog.cap() == MAX_CONNS
        &&& i1 == a.backlog.items()
        &&& self.backlog.items() == i1 || self.backlog.items() == i1.push(slot as u32)
        &&& chain.last().v_conn_spec().v_phase_spec() is Closed ==> self.backlog.items().contains(slot as u32)
        &&& S::cid_routed(chain.last()) == S::cid_routed(a.v@.slots[slot].q)
        &&& S::cid_clean(chain.last()) == S::cid_clean(a.v@.slots[slot].q)
        &&& no_adds(qlog(chain.last()))
        &&& hs_slot_ok(w.slots[slot], slot, w.timers)
        &&& gh0 == handshakes(a.v@).contains(slot)
        &&& self.hs as int == a.hs as int - (if gh0 { 1int } else { 0int }) + (if !chain.last().v_conn_spec().v_live(
            PacketKind::OneRtt,
        ) { 1int } else { 0int })
    }

    /// `lemma_transmit_end`'s view: its counts, its frame and the handshakes left.
    #[verifier::spinoff_prover]
    proof fn lemma_transmit_view(
        &self,
        a: Self,
        slot: ConnId,
        g: SlotG<S>,
        w: SpecServer,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        now: u64,
        k: nat,
        i1: Seq<u32>,
        gh0: bool,
    )
        requires
            self.sent_pre(a, slot, g, w, chain, paths, now, k, i1, gh0),
        ensures
            units_inv(w),
            w.slots.dom() == a.v@.slots.dom(),
            w.slots.dom().finite(),
            units_frame(a.v@, w, Some(slot)),
            self.hs == handshakes(w).len(),
    {
        reveal(UnitsG::sent_pre);
        let v0 = a.v@;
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
    }

    proof fn lemma_transmit_end(
        &self,
        o: Self,
        a: Self,
        slot: ConnId,
        g: SlotG<S>,
        w: SpecServer,
        chain: Seq<SpecQuicServer>,
        paths: Seq<PathId>,
        now: u64,
        k: nat,
        i1: Seq<u32>,
        gh0: bool,
    )
        requires
            o.sent_pre(a, slot, g, w, chain, paths, now, k, i1, gh0),
            self.after_back(o, slot as usize, Some(g), w),
        ensures
            self.inv(),
            sent_ok(a.v@, slot, now, self.v@),
            admitted_ok(a.v@, self.v@),
            unit_frame(a.v@, self.v@, Some(slot)),
    {
        let v0 = a.v@;
        o.lemma_transmit_view(a, slot, g, w, chain, paths, now, k, i1, gh0);
        reveal(UnitsG::sent_pre);
        assert(self.slots@ =~= a.slots@.update(slot as int, Some(g)));
        lemma_theorem_mem_values();
        assert(sent_ok(v0, slot, now, w));
        assert(self.free_ok());
        assert(self.tables_ok());
        lemma_routes_q::<S>(v0, slot, w);
        assert(armed(w, slot));
        Self::lemma_inv_after(a, *self, slot, Some(g));
    }
}

/// Unreachable: an address for a path the connection never received on (N7 rules it out).
fn from_none() -> (r: Addr)
    requires
        false,
{
    Addr { b: [0u8; 19] }
}

} // verus!
