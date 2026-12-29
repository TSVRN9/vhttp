//! The poll that ends a transmit (`Units::transmit`): slot `slot`'s CID updates taken and applied to the route table. The connection
//! gives a reset token for the table once it sent with the token's connection ID (`quic::cid::used_tokens`), and any of the datagrams before
//! may have been the first with it: the table must have it when the next datagram comes, or a stateless reset would go to no
//! connection (RFC 9000 §10.3.1; docs/rca/2026-12-25-token-before-use.md).
use vstd::prelude::*;

use super::costs::*;
use super::impl_units::*;
use super::needs::*;
#[allow(unused_imports)]
use super::routes::*;
use super::state::*;
use super::tail::tail_poll;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;
use byteq::budget::Budget;
use quic::api::route::RouteApi;
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
use quic::route::ConnId;
#[allow(unused_imports)]
use quic::route::{CidUpdate, SpecTable, MAX_CONNS};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::fair::ring_grew;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::slot_paths::slot_on_paths;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::wake::{lemma_polled_timers, ready};
#[allow(unused_imports)]
use quic::conn::MAX_POLL_DGRAMS;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::qs_poll_cids_step;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api_spec::mem_ask::m_cids;

verus! {

/// `poll_slot`'s calls: the poll with its route operations, then the slot's bookkeeping, taken out and put back.
pub open spec fn x_slot_poll() -> nat {
    x_q(poll_bytes()) + POLL_OUT_CAP as nat * x_rt() + 4 * x_q(0) + x_tm() + 2 + 2 * (X_OWN + 1) as nat
}

/// The sends of a transmit, at most `MAX_POLL_DGRAMS` and the empty poll, its bookkeeping and the poll after them fit its share.
pub proof fn lemma_poll_room(k: nat, n: nat)
    requires
        k <= MAX_POLL_DGRAMS,
    ensures
        (k + 1) * x_q(MAX_DATAGRAM as nat) + 4 * x_q(0) + x_tm() + 2 + 2 * X_OWN + x_slot_poll() <= x_polls(n),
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
    assert(t == x_q(0) + 1200 * 0x200_0000);
    assert(x_slot_poll() <= x_tail() + 4 * x_q(0) + x_tm() + 2 + 2 * (X_OWN + 1));
    assert(4 * x_q(0) + x_tm() + 2 + 2 * X_OWN + x_slot_poll() <= u);
    assert(t <= q);
    assert((k + 1) * t <= p * q) by (nonlinear_arith)
        requires
            t <= q,
            k + 1 <= p,
    ;
}

/// What the poll needs of slot `c` of `v`, at rest: nothing it could add.
proof fn lemma_poll_pre<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId)
    requires
        units_inv(v),
        routes_ok::<S>(v.slots, v.route),
        v.slots.dom().finite(),
        v.slots.contains_key(c),
    ensures
        tail_pre::<S>(v.route, c, v.slots[c].q, Seq::empty()),
        slot_from(v.cfg.reset_key, v.slots[c]),
{
    lemma_slot_no_adds::<S>(v, c);
    quictls::api::lemma_accept_kept(v.slots[c].q, v.slots[c].q);
    lemma_slot_at(v, c, v.slots[c].q);
    lemma_pre_slot::<S>(v, c, v.slots[c].q, Seq::empty());
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// The poll of slot `slot`'s CID updates, applied to the table, and the slot's return.
    #[verifier::spinoff_prover]
    pub(crate) fn poll_slot(&mut self, slot: ConnId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).v@.slots.contains_key(slot),
            old(b).n() >= x_slot_poll(),
        ensures
            final(self).inv(),
            polled_on(old(self).v@, slot, final(self).v@),
            final(self).v@.hist == old(self).v@.hist,
            final(self).v@.size == old(self).v@.size,
            units_frame(old(self).v@, final(self).v@, Some(slot)),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_slot_poll(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_cids() + 34 * m_route_op(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let c = slot as usize;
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
        let ghost q0 = g.q.view();
        proof {
            assert(q0 == v0.slots[slot].q);
            lemma_poll_pre::<S>(v0, slot);
        }
        tail_poll(&mut g.q, &mut self.route, slot, Ghost(a.names@), Ghost(Seq::empty()), Tracked(b));
        proof {
            lemma_poll_held(q0, g.q);
        }
        let ghost qs = seq![q0].push(g.q.view());
        let ghost ts = seq![v0.route].push(self.route.view());
        proof {
            lemma_chain_push(a.names@, seq![q0], seq![v0.route], slot, g.q.view(), self.route.view());
            lemma_chain_hs(a.names@, qs, ts, slot);
            assert(v0.slots.dom().insert(slot) =~= v0.slots.dom());
            assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
        }
        let ghost q1 = g.q.view();
        let r = self.finish_kept(c, g, false, Ghost(a), Ghost(v0), Ghost(qs), Ghost(ts), Tracked(b));
        proof {
            lemma_poll_end(v0, self.v@, slot, q1, a.names@);
        }
    }
}

/// It leaves the tokens it registered.
proof fn lemma_poll_held<'a, S: QsNeeds<'a>>(q0: SpecQuicServer, q: S)
    requires
        q.wf(),
        exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(q0, q.view(), out),
    ensures
        quic::rfc_resets::tokens_held(q.view().v_conn_spec()),
{
    q.lemma_wf();
    super::tail::lemma_poll_kept(q0, q.view());
    quic::rfc_resets::lemma_polled_held(q.view().v_conn_spec());
}

/// The step the poll is (`polled_on`).
proof fn lemma_poll_end(v0: SpecServer, v1: SpecServer, c: ConnId, q1: SpecQuicServer, names: Seq<Seq<u8>>)
    requires
        v0.slots.contains_key(c) && v1.slots.contains_key(c),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.size == v0.slots.dom().len() && v1.size == v1.slots.dom().len(),
        units_frame(v0, v1, Some(c)),
        v1.hist == v0.hist,
        v1.slots[c].q == q1,
        v1.slots[c].addrs == v0.slots[c].addrs,
        v1.slots[c].started == v0.slots[c].started,
        exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(v0.slots[c].q, q1, out),
        route_by_poll(v0.slots[c].q, q1, c, v0.route, v1.route),
        cids_in(v0.route, v1.route, Seq::empty()),
    ensures
        polled_on(v0, c, v1),
        v1.size == v0.size,
{
    assert(v1.slots.dom() =~= v0.slots.dom()) by {
        assert forall|d: ConnId| v1.slots.contains_key(d) <==> v0.slots.contains_key(d) by {}
    }
}

} // verus!
