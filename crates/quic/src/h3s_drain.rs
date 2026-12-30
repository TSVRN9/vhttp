//! The glue's part of h3's teardown (ruling QSG-R3, rule 7's move-aside-and-drain): once the connection has left
//! Open, `drain_h3` closes h3 and drops all of its tracked streams (`H3Api::drain_all`), at a constant cost;
//! `h3_droppable` reads whether any is left. A closed h3 takes no later call (`h3_closed`), and every `wf` conjunct
//! that reads h3's tables is guarded by its being open, so closing it keeps `wf`.
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api::conn::ConnApi;
use crate::h3_server_api::*;
use crate::h3s_glue::H3ServerG;
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use crate::h3s_pump::lemma_log2_mem;
#[cfg(verus_keep_ghost)]
use crate::h3s_held::held_view;
use byteq::budget::Budget;
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_droppable, h3_fresh, h3_step_drain, lemma_h3_cost_values, x_h3_call, x_h3_drain};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_view::SpecH3;

verus! {

/// A fresh h3 tracks no stream.
pub proof fn lemma_fresh_droppable(v: SpecH3)
    requires
        h3_fresh(v),
    ensures
        h3_droppable(v),
{
    assert(v.rstate.dom() =~= Set::empty()) by {
        assert forall|x: u64| !v.rstate.dom().contains(x) by {
            assert(!v.v_req_known(x));
        }
    }
    assert(v.uset =~= Set::empty()) by {
        assert forall|x: u64| !v.uset.contains(x) by {
            assert(!v.v_uni_known(x));
        }
    }
}

/// An h3 call, and h3's whole teardown after one, fit a glue call's bound.
proof fn lemma_h3_in_glue(hn: nat, n: nat)
    requires
        hn <= h3::api::mem_h3(),
    ensures
        2 * x_h3_call(hn) <= x_h3s_call(n),
        x_h3_call(hn) + x_h3_drain() <= x_h3s_call(n),
{
    lemma_h3_cost_values();
    lemma_h3s_cost_values();
    lemma_h3_call_most(hn);
    lemma_h3_call_most(h3::api::mem_h3());
    assert(0x1000 * (h3::api::cost_log2(n) + 1) >= 0) by (nonlinear_arith);
    let x = x_h3_call(h3::api::mem_h3());
    assert(h3::api::h3_drain_most() * x <= 108 * 0x5a00) by (nonlinear_arith)
        requires
            h3::api::h3_drain_most() == 108,
            x <= 0x5a00,
    ;
}

/// An h3 call on a state within h3's memory cap.
proof fn lemma_h3_call_most(hn: nat)
    requires
        hn <= h3::api::mem_h3(),
    ensures
        x_h3_call(hn) <= 0x5a00,
{
    lemma_h3_cost_values();
    lemma_log2_mem(hn);
    assert(0x100 * (h3::api::cost_log2(hn) + 1) <= 0x100 * 26) by (nonlinear_arith)
        requires
            h3::api::cost_log2(hn) <= 25,
    ;
}

/// Closing h3 keeps the glue's `wf`: every conjunct that reads h3's tables holds of a closed h3.
proof fn lemma_closed_wf<C: ConnApi, H: H3Api>(g0: H3ServerG<C, H>, g1: H3ServerG<C, H>)
    requires
        g0.wf(),
        g0.started,
        g1.h3.wf(),
        g1.h3.view().v_closed(),
        g1.h3.view().v_goaways() == g0.h3.view().v_goaways(),
        g1.h3.view().v_highest_accepted() == g0.h3.view().v_highest_accepted(),
        !(g0.conn.view().v_phase_spec() is Open),
        g1 == (H3ServerG { h3: g1.h3, h3_closed: true, ..g0 }),
    ensures
        g1.wf(),
{
    let (c, h, es, p) = (g1.conn.view(), g1.h3.view(), g1.es@, g1.pend.view());
    assert(h3s_pend_ok(c, h, es, p)) by {
        assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h, es, #[trigger] p[i].id, p[i].data.len()) by {
            assert(h3s_entry_ok(g0.conn.view(), g0.h3.view(), es, p[i].id, p[i].data.len()));
        }
    }
    assert(h3s_es_inv(c, h, es));
    assert(h3s_rel_all(c, h, es, p, Seq::empty(), None)) by {
        reveal(h3s_own_all);
        crate::h3s_rxall::lemma_rx_closed(c, h, es, Seq::empty(), None);
    }
    g0.conn.lemma_wf();
    crate::h3s_why::lemma_why_untold(c, g0.h3.view(), h, g1.turned@);
    crate::h3s_tx::lemma_tx_closed(c, g0.h3.view(), h, es, p, g1.emitted@);
    // C34: h3 closed, so `h3s_held_at` asks nothing.
    assert(h3s_held_at(h, held_view(g1.held), None)) by {
        reveal(h3s_held_at);
    }
    crate::h3s_quits::lemma_quits_closed(c, g0.h3.view(), h, es, Seq::empty(), g1.emitted@.to, g1.heard@);
    crate::h3s_unsaid::lemma_unsaid_closed(g0.h3.view(), h, g1.emitted@.to, g1.heard@, g1.turned@.rejected);
    assert(g1.ans_at(Seq::empty())) by {
        reveal(crate::h3s_ans::ans_ok);
        reveal(crate::h3s_fed::uni_said);
        crate::h3s_tops::lemma_tops_closed(g0.h3.view(), h, g1.emitted@.to, g1.heard@);
        assert forall|x: u64| x % 4 == 0 implies #[trigger] crate::h3s_ans::ans_one(
            c, h, es, Seq::empty(), (g1.emitted@.to)(x), g1.heard@(x), x,
        ) by {
            assert(crate::h3s_ans::ans_one(
                g0.conn.view(), g0.h3.view(), es, Seq::empty(), (g0.emitted@.to)(x), g0.heard@(x), x,
            ));
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub fn drain_h3(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().conn.v_phase_spec() is Open),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            h3_step_drain(old(self).view().h3, final(self).view().h3),
            h3_droppable(final(self).view().h3),
            final(self).view() == (SpecH3Server { h3: final(self).view().h3, ..old(self).view() }),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    {
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            lemma_h3_in_glue(self.h3.mem_len(), self.mem_len());
        }
        if self.h3.is_droppable(Tracked(b)) {
            return;
        }
        proof {
            if !self.started {
                lemma_fresh_droppable(self.h3.view());
            }
        }
        let ghost g0 = *self;
        self.h3.drain_all(Tracked(b));
        self.h3_closed = true;
        proof {
            lemma_closed_wf(g0, *self);
        }
    }

    pub fn h3_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == h3_droppable(self.view().h3),
    {
        proof {
            self.h3.lemma_wf();
            lemma_h3_in_glue(self.h3.mem_len(), self.mem_len());
        }
        self.h3.is_droppable(Tracked(b))
    }
}

} // verus!
