//! The glue's part of h3's teardown (ruling QSG-R3, rule 7's move-aside-and-drain): once the connection has left
//! Open, `drain_h3` closes h3 and drops one of its tracked streams per call (`H3Api::drain_step`), and once the
//! connection is closed and retired (`conn_dead`) one held head and one queued entry, at a constant cost (rule 7: `drop_empty` frees neither
//! table); `h3_droppable` reads whether a call has anything to do. A closed h3 takes no later call (`h3_closed`), and every `wf` conjunct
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
use crate::h3s_tx::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_queue::pq_ids_distinct;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_rr::pq_has;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::pend_live;
#[cfg(verus_keep_ghost)]
use crate::api::cost::lemma_conn_cost_values;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::conn_dead;
#[cfg(verus_keep_ghost)]
use crate::h3s_glue::lemma_conn_le_glue;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use crate::h3s_pump::lemma_log2_mem;
#[cfg(verus_keep_ghost)]
use crate::h3s_held::held_view;
use byteq::budget::Budget;
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_droppable, h3_fresh, h3_step_drain, lemma_h3_cost_values, x_h3_call};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_view::SpecH3;
use crate::h3s_held::{held_first, held_remove};
#[cfg(verus_keep_ghost)]
use crate::h3s_held::{c_held_op, lemma_held_max, lemma_held_values, held_wf};
use byteq::budget::tick;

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

/// Two h3 calls fit a glue call's bound, with two megabytes to spare (the connection's look and the queued entry `drain_h3` frees).
proof fn lemma_h3_in_glue(hn: nat, n: nat)
    requires
        hn <= h3::api::mem_h3(),
    ensures
        2 * x_h3_call(hn) + 0x20_0000 <= x_h3s_call(n),
{
    lemma_h3_cost_values();
    lemma_h3s_cost_values();
    lemma_log2_mem(hn);
    assert(0x1000 * (h3::api::cost_log2(n) + 1) >= 0) by (nonlinear_arith);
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
    crate::h3s_why::lemma_why_untold(c, g0.h3.view(), h, g1.refused@);
    crate::h3s_tx::lemma_tx_closed(c, g0.h3.view(), h, es, p, g1.emitted@);
    // C34: h3 closed, so `h3s_held_at` asks nothing.
    assert(h3s_held_at(h, held_view(g1.held), None)) by {
        reveal(h3s_held_at);
    }
    crate::h3s_quits::lemma_quits_closed(c, g0.h3.view(), h, es, Seq::empty(), g1.emitted@.to, g1.heard@);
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

/// A closed, retired connection has left Open and holds no live stream.
proof fn lemma_conn_dead_gone(c: SpecConn)
    requires
        conn_dead(c),
    ensures
        !(c.v_phase_spec() is Open),
        c.streams.streams is None,
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closed_retired(c);
}

/// While h3 is open it tracks each held head's stream, so a drained open h3 holds none.
proof fn lemma_open_droppable_unheld<C: ConnApi, H: H3Api>(g: H3ServerG<C, H>)
    requires
        g.wf(),
        h3_droppable(g.h3.view()),
        !g.h3.view().v_closed(),
    ensures
        held_view(g.held) == Map::<u64, h3::message::SpecRequest>::empty(),
{
    reveal(h3s_held_at);
    let h = g.h3.view();
    g.h3.lemma_wf();
    h.rstate.dom().lemma_len0_is_empty();
    assert forall|id: u64| !#[trigger] held_view(g.held).contains_key(id) by {
        if held_view(g.held).contains_key(id) {
            assert(h.v_req_answerable(id));
            assert(h.rstate.dom().contains(id));
        }
    }
    assert(held_view(g.held) =~= Map::<u64, h3::message::SpecRequest>::empty());
}

/// Once the connection has left Open, the queue's first entry (`d` 1) or its last (`d` 0) and held heads dropped keep
/// the glue's `wf`: the live streams are gone, so nothing accounts a queued byte against them.
pub(crate) proof fn lemma_dropped_wf<C: ConnApi, H: H3Api>(g0: H3ServerG<C, H>, g1: H3ServerG<C, H>, d: int)
    requires
        g0.wf(),
        !(g0.conn.view().v_phase_spec() is Open),
        g0.conn.view().streams.streams is None,
        g1.pend.wf(),
        pq_ids_distinct(g1.pend.view()),
        0 <= d <= 1,
        d + g1.pend.view().len() <= g0.pend.view().len() <= g1.pend.view().len() + 1,
        g1.pend.view() == g0.pend.view().subrange(d, d + g1.pend.view().len()),
        held_wf(g1.held),
        forall|k: u64| #[trigger] held_view(g1.held).contains_key(k) ==> held_view(g0.held).contains_key(k)
            && held_view(g1.held)[k] == held_view(g0.held)[k],
        !g0.h3.view().v_closed() ==> held_view(g1.held) == held_view(g0.held),
        g1 == (H3ServerG { pend: g1.pend, held: g1.held, ..g0 }),
    ensures
        g1.wf(),
        g0.live() ==> g1.live(),
{
    let (c, h, es) = (g0.conn.view(), g0.h3.view(), g0.es@);
    let (p0, p) = (g0.pend.view(), g1.pend.view());
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == p0[i + d] by {}
    assert forall|x: u64| #[trigger] pq_has(p, x) implies pq_has(p0, x) by {
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x;
        assert(p0[i + d].id == x);
    }
    assert(h3s_pend_ok(c, h, es, p)) by {
        assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h, es, #[trigger] p[i].id, p[i].data.len()) by {
            assert(p[i] == p0[i + d]);
            assert(h3s_entry_ok(c, h, es, p0[i + d].id, p0[i + d].data.len()));
        }
    }
    assert(h3s_qsize(p, g0.goaways as nat)) by {
        assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == 3 implies p[i].data.len() <= h3s_ctrl_cap(g0.goaways as nat) by {
            assert(p[i] == p0[i + d]);
        }
        assert forall|i: int, j: int|
            0 <= i < p.len() && 0 <= j < p.len() && i != j && (#[trigger] p[i]).data.len() > h3s_small() implies (
        #[trigger] p[j]).data.len() <= h3s_small() by {
            assert(p[i] == p0[i + d]);
            assert(p[j] == p0[j + d]);
        }
    }
    assert(crate::h3s_live::pq_lag(p)) by {
        reveal(crate::h3s_live::pq_lag);
        assert forall|i: int| 2 <= i < p.len() implies crate::h3s_live::pq_some(#[trigger] p[i]) by {
            assert(p[i] == p0[i + d]);
            assert(crate::h3s_live::pq_some(p0[i + d]));
        }
    }
    assert(h3s_rel_all(c, h, es, p, Seq::empty(), None)) by {
        reveal(h3s_own_all);
    }
    assert(h3s_tx_all(c, h, es, p, g0.emitted@, Seq::empty(), None)) by {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c, h, es, p, g0.emitted@, Seq::empty(), None, x) by {
            assert(tx_one(c, h, es, p0, g0.emitted@, Seq::empty(), None, x));
            assert(tx_spoke(c, p, g0.emitted@, x) ==> tx_spoke(c, p0, g0.emitted@, x));
        }
    }
    assert(h3s_held_at(h, held_view(g1.held), None)) by {
        reveal(h3s_held_at);
        if !h.v_closed() {
            assert(held_view(g1.held) == held_view(g0.held));
        }
    }
    assert(g1.wf());
    if g0.live() {
        assert(g1.live()) by {
            reveal(pend_live);
            assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 implies p[i].off < p[i].data.len() by {
                assert(p[i] == p0[i + d]);
            }
            if c.streams.events.len() == 0 {
                if let Some(s) = c.streams.streams {
                    assert(false);
                }
            }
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
            h3s_step_drain(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    {
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            lemma_h3_in_glue(self.h3.mem_len(), self.mem_len());
            lemma_conn_le_glue(0, self.mem_len());
            lemma_h3s_cost_values();
            lemma_held_values();
            lemma_conn_cost_values();
        }
        let ghost g00 = *self;
        if !self.h3.is_droppable(Tracked(b)) {
            proof {
                if !self.started {
                    lemma_fresh_droppable(self.h3.view());
                }
            }
            self.h3.drain_step(Tracked(b));
            self.h3_closed = true;
            proof {
                lemma_closed_wf(g00, *self);
            }
        }
        if self.conn.is_ended_retired(Tracked(b)) {
            self.drain_queued(Tracked(b));
        } else {
            proof {
                assert(!conn_dead(g00.view().conn));
            }
        }
    }

    /// One held head and the queue's front entry, freed (the connection closed and retired).
    fn drain_queued(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            conn_dead(old(self).conn.view()),
            // The drain step before it closed h3, unless it tracked nothing.
            old(self).h3.view().v_closed() || h3_droppable(old(self).h3.view()),
            old(b).n() >= 2 * c_held_op() + H3S_PIECE_CAP as nat + 1,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= 2 * c_held_op() + H3S_PIECE_CAP as nat + 1,
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            final(self).h3 == old(self).h3,
            final(self).view() == (SpecH3Server { pending: final(self).view().pending, held: final(self).view().held, ..old(self).view() }),
            final(self).view().pending == if old(self).view().pending.len() > 0 {
                old(self).view().pending.skip(1)
            } else {
                old(self).view().pending
            },
            if old(self).view().held.dom() == Set::<u64>::empty() {
                final(self).view().held == old(self).view().held
            } else {
                exists|id: u64| old(self).view().held.contains_key(id) && final(self).view().held == #[trigger] old(self).view().held.remove(id)
            },
    {
        let ghost g0 = *self;
        proof {
            lemma_conn_dead_gone(self.conn.view());
            if !self.h3.view().v_closed() {
                lemma_open_droppable_unheld(*self);
            }
            lemma_held_max(self.held);
            lemma_held_values();
        }
        let first = match held_first(&self.held, Tracked(b)) {
            Some((id, _)) => Some(id),
            None => None,
        };
        if let Some(id) = first {
            held_remove(&mut self.held, id, Tracked(b));
        }
        let d: usize = if self.pend.len > 0 { 1 } else { 0 };
        if self.pend.len > 0 {
            let n = self.pend.at(0).data.len();
            proof {
                let p = self.pend.view();
                assert(h3s_entry_ok(self.conn.view(), self.h3.view(), self.es@, p[0].id, p[0].data.len()));
            }
            tick(Tracked(b), n as u64 + 1);
            self.pend.pop_front();
        }
        proof {
            assert(self.pend.view() =~= g0.pend.view().subrange(d as int, d + self.pend.view().len()));
            lemma_dropped_wf(g0, *self, d as int);
            let v0 = g0.view();
            if let Some(id) = first {
                assert(v0.held.contains_key(id));
                assert(held_view(self.held) == v0.held.remove(id));
                assert(v0.held.dom().contains(id));
            } else {
                assert(v0.held.dom() =~= Set::empty());
                assert(held_view(self.held) == v0.held);
            }
        }
    }

    pub fn h3_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == !h3s_drain_due(self.view()),
    {
        proof {
            self.h3.lemma_wf();
            lemma_h3_in_glue(self.h3.mem_len(), self.mem_len());
            lemma_h3s_cost_values();
            lemma_held_values();
            lemma_conn_cost_values();
            lemma_held_max(self.held);
        }
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        if !self.h3.is_droppable(Tracked(b)) {
            return false;
        }
        if !self.conn.is_ended_retired(Tracked(b)) {
            return true;
        }
        if self.pend.len != 0 {
            return false;
        }
        let r = held_first(&self.held, Tracked(b)).is_none();
        proof {
            let h = held_view(self.held);
            if h.dom().len() == 0 {
                assert(h.dom() =~= Set::empty());
            }
        }
        r
    }
}

} // verus!
