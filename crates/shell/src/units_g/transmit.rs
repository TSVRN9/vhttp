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
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_initiate(a, now), m, now) && qs_tx_kp(m, now, z, p, out);
    assert(polls_left(m) <= polls_left(a));
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, z.h3s, now, dg) && (p is Some <==> dg is Some)
        && (dg matches Some(x) ==> p == Some(x.path));
    assert(polls_left(z) < polls_left(m));
}

/// `calls` transmits of at most `x_tx()`, and one more, fit `MAX_POLLS` of them.
pub proof fn lemma_tx_room(calls: nat)
    requires
        calls < MAX_POLLS,
    ensures
        calls * x_tx() + x_tx() == (calls + 1) * x_tx(),
        (calls + 1) * x_tx() <= MAX_POLLS as nat * x_tx(),
{
    let t = x_tx();
    assert(calls * t + t == (calls + 1) * t) by (nonlinear_arith);
    assert((calls + 1) * t <= MAX_POLLS as nat * t) by (nonlinear_arith)
        requires
            calls + 1 <= MAX_POLLS,
    ;
}

/// A unit that sends `k` datagrams: their calls, the one that finds nothing, and the bookkeeping fit `x_transmit(k, n)`.
proof fn lemma_tx_covers(k: nat, n: nat)
    ensures
        (k + 1) * x_tx() + 4 * x_q(0) + x_tm() + SHELL_OPS <= x_transmit(k, n),
        (k + 1) * x_tx() == k * x_tx() + x_tx(),
        k <= MAX_POLLS ==> (k + 1) * x_tx() <= (MAX_POLLS as nat + 1) * x_tx(),
{
    lemma_unit_covers(0, n);
    let t = x_tx();
    let g = c_turn_dgram();
    assert((k + 1) * t <= g * k + t) by (nonlinear_arith)
        requires
            t <= g,
    ;
    assert((k + 1) * t == k * t + t) by (nonlinear_arith);
    if k <= MAX_POLLS {
        assert((k + 1) * t <= (MAX_POLLS as nat + 1) * t) by (nonlinear_arith)
            requires
                k <= MAX_POLLS,
        ;
    }
}

/// What `transmit_polls` leaves: `g` is slot `s0` polled `k` times and once more for nothing, `h` the history `h0` with
/// each datagram's record.
pub open spec fn polled_run<'a, S: QsNeeds<'a>>(
    s0: SpecSlot,
    g0: SlotG<S>,
    g: SlotG<S>,
    now: u64,
    h0: Seq<Ev>,
    k: nat,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    h: Seq<Ev>,
) -> bool {
    &&& g.q.wf()
    &&& g.addrs == g0.addrs
    &&& g.hshake == g0.hshake
    &&& S::qs_paths(g.q.view()).subset_of(S::qs_paths(s0.q))
    &&& S::cid_routed(g.q.view()) == S::cid_routed(s0.q)
    &&& S::cid_clean(g.q.view()) == S::cid_clean(s0.q)
    &&& no_adds(qlog(g.q.view()))
    &&& hs_dl_kept(s0.q, g.q.view())
    &&& k < MAX_POLLS
    // the timers later than `now` stay so, and the last call leaves the ACK timers later too.
    &&& now < u64::MAX && ready(s0.q, now) ==> ready(g.q.view(), now)
    &&& g.q.view().v_conn_spec().v_acks_later(now)
    &&& chain.len() == k + 2 && paths.len() == k
    &&& chain[0] == s0.q && chain.last() == g.q.view()
    &&& transmit_step(chain[k as int], now, chain[k as int + 1], None, Seq::empty())
    &&& h.len() == h0.len() + k && h.take(h0.len() as int) == h0
    &&& forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, h0.len() as int, s0, now, paths, chain, i)
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// `Units::transmit`.
    #[verifier::spinoff_prover]
    pub fn transmit_unit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_transmit(MAX_POLLS as nat, old(self).v@.size),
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
            old(b).n() - final(b).n() <= x_transmit(
                sent_since(old(self).v@, final(self).v@),
                old(self).v@.size,
            ),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost n = v0.size;
        let c = slot as usize;
        proof {
            lemma_tx_covers(MAX_POLLS as nat, n);
            lemma_tx_room((MAX_POLLS - 1) as nat);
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
        let (k, Ghost(chain), Ghost(paths), Ghost(h)) = Self::transmit_polls(&mut g, now, io, Ghost(s0), Ghost(v0.hist), Tracked(b));
        proof {
            lemma_tx_covers(k as nat, n);
        }
        self.transmit_end(slot, now, g, k, Ghost(a), Ghost(chain), Ghost(paths), Ghost(h), Tracked(b));
    }

    /// `transmit_unit`'s bookkeeping (split out for the rlimit): `g`, taken out of `a`'s slot and polled, settled and put
    /// back.
    #[verifier::spinoff_prover]
    fn transmit_end(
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
            a.inv(),
            a.v@.slots.contains_key(slot),
            a.slots@[slot as int] is Some,
            old(self).slots@ == a.slots@.update(slot as int, None),
            *old(self) == (Self { slots: old(self).slots, ..a }),
            polled_run::<S>(a.v@.slots[slot], (a.slots@[slot as int])->Some_0, g, now, a.v@.hist, k as nat, chain, paths, h),
            old(b).n() >= 4 * x_q(0) + x_tm() + 1,
        ensures
            final(self).v@.hist == h,
            final(self).inv(),
            sent_ok(a.v@, slot, now, final(self).v@),
            polled_out(slot, now, final(self).v@),
            admitted_ok(a.v@, final(self).v@),
            unit_frame(a.v@, final(self).v@, Some(slot)),
            crate::fair::ring_grew(a.v@.backlog, final(self).v@.backlog),
            sent_later(a.v@, slot, now, final(self).v@),
            sent_since(a.v@, final(self).v@) == k,
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1,
    {
        let mut g = g;
        let c = slot as usize;
        let ghost v0 = a.v@;
        let ghost s0 = v0.slots[slot];
        let ghost q1 = g.q.view();
        let ghost i1 = self.backlog.items();
        let ghost gh0 = g.hshake;
        proof {
            a.timers.lemma_count_cap();
            assert(g.hshake == handshakes(v0).contains(slot));
        }
        proof {
            super::impl_units::lemma_hs_cap(a.v@);
        }
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, c as u32, Tracked(b));
        proof {
            g.q.lemma_wf();
        }
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..s0 };
        let ghost w = SpecServer {
            slots: v0.slots.insert(slot, sl),
            timers: timers_at(v0.timers, self.timers.view(), slot),
            backlog: ring_view(self.backlog.items()),
            hist: h,
            ..v0
        };
        let ghost x = Some(g);
        let ghost g_q = g.q.view();
        self.set_slot(c, Some(g), Tracked(b));
        self.v = Ghost(w);
        proof {
            lemma_ring_popped(i1, self.backlog.items(), c as u32, false);
            assert(self.slots@ =~= a.slots@.update(slot as int, x));
            lemma_slot_hs(v0, slot, g_q);
            lemma_sends(v0, slot, now, self.v@, chain, paths, k as int);
            assert(transmit_step(chain[k as int], now, self.v@.slots[slot].q, None, Seq::empty()));
            self.lemma_transmit_end(a, slot, x, chain, paths, now, k as nat, i1, gh0);
            crate::compose::lemma_sent_ok_all_sent(v0, slot, now, self.v@);
            crate::compose::lemma_all_sent_count(h, v0.hist.len() as int, h.len() as int);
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
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (usize, Ghost<Seq<SpecQuicServer>>, Ghost<Seq<PathId>>, Ghost<Seq<Ev>>))
        requires
            old(g).q.wf(),
            old(g).q.view() == s0.q,
            addrs_ok(old(g).addrs, s0.addrs),
            S::qs_paths(s0.q).subset_of(s0.addrs.dom()),
            no_adds(qlog(s0.q)),
            old(b).n() >= MAX_POLLS as nat * x_tx(),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(h0) ==> final(io).seen().sent == sent_of(
                r.3@,
            ),
            polled_run::<S>(s0, *old(g), *final(g), now, h0, r.0 as nat, r.1@, r.2@, r.3@),
            old(b).n() - final(b).n() <= (r.0 + 1) * x_tx(),
    {
        let ghost mut chain = seq![g.q.view()];
        let ghost mut paths = Seq::<PathId>::empty();
        let ghost mut h = h0;
        let ghost n0 = h0.len() as int;
        let mut k: usize = 0;
        let mut done = false;
        let ghost b0 = b.n();
        proof {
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
                b0 >= MAX_POLLS as nat * x_tx(),
                b0 - b.n() <= (k + (if done { 1int } else { 0int })) * x_tx(),
            decreases (if done { 0int } else { 1int }), polls_left(g.q.view()),
        {
            let ghost a1 = g.q.view();
            proof {
                g.q.lemma_wf();
                lemma_q_le(0, 0, g.q.mem_len());
                lemma_tx_room(k as nat);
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
