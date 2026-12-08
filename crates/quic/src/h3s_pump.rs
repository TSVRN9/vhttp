//! `H3ServerG`'s pump layer (H34F4): what a run of connection calls keeps, as one transitive relation. `pump_kept(c1, c0)`
//! is the connection part of `h3s_ensures_pump` (timers, CRYPTO, phase, liveness, the output log, recovery's presence)
//! that every connection op `pump` makes states, and `lemma_pump_kept_*` is each op's step into it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::*;
#[cfg(verus_keep_ghost)]
use crate::conn::conn_rec_kept;
use crate::payload::PacketKind;
use crate::recv_stream::StreamEvent;
use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::conn::B_PUMP;
use crate::h3s_glue::*;
use crate::h3s_g1::*;
use crate::h3s_queue::*;
use crate::h3_server_api::*;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::conn::write_fin;
use byteq::budget::{tick, Budget};
use h3::api::H3Api;
use vstd::slice::slice_subrange;

verus! {

pub open spec fn pump_kept(c1: SpecConn, c0: SpecConn) -> bool {
    &&& c1.v_keeps_later(c0)
    &&& c1.v_out_log() == c0.v_out_log()
    &&& (c1.rs is Some) == (c0.rs is Some)
}

pub proof fn lemma_pump_kept_refl(c: SpecConn)
    ensures
        pump_kept(c, c),
{
    lemma_keeps_later_refl(c);
}

pub proof fn lemma_pump_kept_trans(c2: SpecConn, c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c2, c1),
        pump_kept(c1, c0),
    ensures
        pump_kept(c2, c0),
{
    lemma_keeps_later_trans(c2, c1, c0);
}

/// What `pump_kept` gives of `h3s_ensures_pump`'s connection clauses.
pub proof fn lemma_pump_kept_ensures(c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c1, c0),
    ensures
        c1.v_keeps_later(c0),
        c1.v_crypto_kept(c0),
        v_drained_kept(c1, c0),
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        c1.v_live(PacketKind::OneRtt) == c0.v_live(PacketKind::OneRtt),
        c1.v_out_log() == c0.v_out_log(),
        (c1.rs is Some) == (c0.rs is Some),
{
    lemma_keeps_later_crypto_kept(c1, c0);
    lemma_keeps_later_live_drained(c1, c0);
}

pub proof fn lemma_pump_kept_write(c0: SpecConn, c1: SpecConn, id: u64, d: Seq<u8>, fin: bool, r: Result<usize, ()>)
    requires
        conn_step_stream_write(c0, c1, id, d, fin, r),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_reset(c0: SpecConn, c1: SpecConn, id: u64, code: u64)
    requires
        conn_step_stream_reset(c0, c1, id, code),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_stop(c0: SpecConn, c1: SpecConn, id: u64, code: u64)
    requires
        conn_step_stream_stop_sending(c0, c1, id, code),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_release(c0: SpecConn, c1: SpecConn, id: u64)
    requires
        conn_step_stream_release(c0, c1, id),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_close(c0: SpecConn, c1: SpecConn, code: u64, app: bool, reason: Seq<u8>, now: u64)
    requires
        conn_step_close(c0, c1, code, app, reason, now),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_poll(c0: SpecConn, c1: SpecConn, o0: Seq<StreamEvent>, o1: Seq<StreamEvent>)
    requires
        conn_step_poll_stream_events(c0, c1, o0, o1),
    ensures
        pump_kept(c1, c0),
{
    reveal(conn_rec_kept);
}

/// The most connection writes one flush makes.
pub const F_CALLS: usize = 16;

/// The glue's own work per flush step: the queue scans.
pub const F_STEP: u64 = 112;

/// `flush`'s bound: at most `B_PUMP` bytes handed to `stream_write` over at most `F_CALLS` calls (each `x_conn(given)`),
/// and the queue scans.
pub open spec fn x_flush() -> nat {
    0x4_0000 * (B_PUMP as nat + F_CALLS as nat) + F_CALLS as nat * F_STEP as nat
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// Hands the pending queue's writes to the connection, round robin from the cursor: at most `B_PUMP` bytes in all
    /// and `F_CALLS` calls. FIN goes with the slice that reaches an entry's end; an entry the connection refuses is
    /// dropped (H34-R2); a fully handed-over entry is removed.
    pub fn flush(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_flush(),
        ensures
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            old(b).n() - final(b).n() <= x_flush(),
    {
        let ghost c_init = self.conn.view();
        let ghost n0 = b.n();
        let mut left: usize = B_PUMP as usize;
        let mut tries: usize = 0;
        proof {
            lemma_pump_kept_refl(c_init);
            lemma_conn_cost_values();
        }
        while tries < F_CALLS && left > 0 && self.pend.entries.len() > 0
            invariant
                self.wf(),
                pump_kept(self.conn.view(), c_init),
                self.conn.view().v_events_spec() == c_init.v_events_spec(),
                self.h3.view() == old(self).h3.view(),
                self.started == old(self).started,
                left <= B_PUMP,
                tries <= F_CALLS,
                b.n() >= 0x4_0000 * (left as nat + (F_CALLS - tries) as nat) + (F_CALLS - tries) as nat * F_STEP as nat,
                n0 + 0x4_0000 * (left as nat + (F_CALLS - tries) as nat) + (F_CALLS - tries) as nat * F_STEP as nat
                    <= b.n() + x_flush(),
            decreases F_CALLS - tries,
        {
            let n = self.pend.entries.len();
            let i = self.pend.cur % n;
            let (id, off, dlen, fin) = {
                let e = self.pend.entries.index(i);
                (e.id, e.off, e.data.len(), e.fin)
            };
            proof {
                self.pend.entries.lemma_wf();
                assert(self.pend.entries@[i as int].off <= self.pend.entries@[i as int].data@.len());
            }
            let rest = dlen - off;
            let given = if rest < left { rest } else { left };
            let fin_now = fin && given == rest;
            let ghost b_in = b.n();
            tick(Tracked(b), F_STEP);
            let ghost c0 = self.conn.view();
            let ghost bb = b.n();
            proof {
                lemma_conn_cost_values();
                assert(F_STEP == 112);
                assert(bb == b_in - 112);
                assert(given <= left);
                assert(0x4_0000 * (given as nat + 1) <= 0x4_0000 * (left as nat + (F_CALLS - tries) as nat)) by (nonlinear_arith)
                    requires given <= left, F_CALLS - tries >= 1;
                assert(x_conn(given as nat) == 0x4_0000 * (given as nat + 1));
            }
            let r = {
                let e = self.pend.entries.index(i);
                let sl = slice_subrange(e.data.as_slice(), off, off + given);
                self.conn.stream_write(id, sl, fin_now, Tracked(b))
            };
            proof {
                self.conn.lemma_wf();
                lemma_rx_step_of_by(c0, self.conn.view(), write_fin(id, given as nat, fin_now, r), None);
                lemma_es_step(c0, self.conn.view(), self.h3.view(), self.es@);
                lemma_pump_kept_write(c0, self.conn.view(), id, self.pend.view()[i as int].data.subrange(off as int, (off + given) as int), fin_now, r);
                lemma_pump_kept_trans(self.conn.view(), c0, c_init);
            }
            self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
            let done = match r {
                Ok(w) => given == rest && w == given,
                Err(_) => true,
            };
            let ghost v0 = self.pend.view();
            if done {
                self.pend.remove_id(id);
            } else {
                let w = match r {
                    Ok(w) => w,
                    Err(_) => 0,
                };
                self.pend.set_off(i, off + w);
                self.pend.cur = i + 1;
            }
            proof {
                if done {
                    assert(pq_ids_distinct(self.pend.view()));
                } else {
                    assert(pq_ids_distinct(self.pend.view())) by {
                        let v1 = self.pend.view();
                        assert forall|a: int, bb2: int| 0 <= a < v1.len() && 0 <= bb2 < v1.len() && #[trigger] pq_same(v1, a, bb2) implies a == bb2 by {
                            assert(pq_same(v0, a, bb2));
                        }
                    }
                }
            }
            proof {
                assert(bb - b.n() <= x_conn(given as nat));
                assert(F_STEP == 112);
                assert((F_CALLS - tries) as nat * F_STEP as nat == (F_CALLS - tries) as nat * 112);
                assert((F_CALLS - (tries + 1)) as nat * F_STEP as nat == (F_CALLS - tries) as nat * 112 - 112) by (nonlinear_arith)
                    requires F_CALLS - tries >= 1, F_STEP == 112;
            }
            left = left - given;
            tries = tries + 1;
        }
    }
}

} // verus!
