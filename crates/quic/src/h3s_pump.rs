//! `H3ServerG`'s pump layer (H34F4): what a run of connection calls keeps, as one transitive relation. `pump_kept(c1, c0)`
//! is the connection part of `h3s_ensures_pump` (timers, CRYPTO, phase, liveness, the output log, recovery's presence)
//! that every connection op `pump` makes states, and `lemma_pump_kept_*` is each op's step into it.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p9c::closed_with;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
#[cfg(verus_keep_ghost)]
use h3::api::{x_h3_call, x_h3_stream_data};
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_close_spec;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_no_revival, conn_owed_kept, conn_rec_kept, conn_rx_ended};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_on::{conn_on, lemma_on_kept};
use crate::payload::PacketKind;
use crate::recv_stream::{StreamEvent, SpecStreamEvent};
use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::conn::B_PUMP;
use crate::h3s_glue::*;
use crate::h3s_ans::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_fed::*;
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_live::*;
use crate::h3s_pend::*;
use crate::h3s_held::*;
use crate::h3s_queue::*;
use crate::h3s_rr::*;
use crate::h3_server_api::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_rx::*;
#[cfg(verus_keep_ghost)]
use crate::conn::write_of;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::h3s_view::pend_live;
#[cfg(verus_keep_ghost)]
use crate::conn::write_fin;
use byteq::budget::{tick, Budget};
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::v_frame;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_inv, h3_resets_only};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::api_spec::h3_silent::h3_resets;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::{lemma_hh_data, lemma_hh_reset, lemma_hh_stop};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_wtgt::lemma_ctrl_quiet_kept;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::req_head::rfc_request_head;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_heads::{h3_head_kept, h3_heads_ok, lemma_heads_on_stop_sending, lemma_heads_on_stream_reset};
#[cfg(verus_keep_ghost)]
use crate::api_spec::{h3s_closes::*, h3s_ensures::*};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{ends_stream, event_views};
#[cfg(verus_keep_ghost)]
use crate::streams::{rx_event_id, rx_of};
#[cfg(verus_keep_ghost)]
use h3::conn::{added, outs_ok};
#[cfg(verus_keep_ghost)]
use h3::api::cost_log2;
use vstd::slice::slice_subrange;
use crate::h3s_event::*;
use byteq::capvec::CapVec;
use h3::conn::{Output, SpecOutput};
use h3::codes::H3_INTERNAL_ERROR;
use h3::conn::MAX_OUTS;
#[cfg(verus_keep_ghost)]
use h3::conn::outs_view;
#[cfg(verus_keep_ghost)]
use h3::api::h3_close_codes_ok;
use wire::varint::VARINT_MAX;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::*;
#[cfg(verus_keep_ghost)]
use h3::api::h3_written;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_own::{lemma_own_says, writes_say};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_spoken::*;

verus! {

pub open spec fn pump_kept(c1: SpecConn, c0: SpecConn) -> bool {
    &&& c1.v_keeps_later(c0)
    &&& c1.v_out_log() == c0.v_out_log()
    &&& (c1.rs is Some) == (c0.rs is Some)
    &&& conn_rec_kept(c0, c1)
    // N7 (COORD-R3).
    &&& crate::api_spec::conn_paths::conn_paths_kept(c0, c1)
    // N9 (SCT-R10): no call the pump makes touches the CIDs.
    &&& c1.cids == c0.cids
    &&& c1.redraw_at == c0.redraw_at
    &&& c1.hs.peer_tp == c0.hs.peer_tp
    &&& c1.live.complete == c0.live.complete
    // The handshake deadline stays accept's.
    &&& c1.hs.hs_dl == c0.hs.hs_dl
    &&& pump_tp_kept(c1, c0)
}

/// The peer's transport parameters stay, and the stream table goes only when the connection leaves Open. Opaque: the
/// pump's loops carry it, only the lemmas below read it.
#[verifier::opaque]
pub open spec fn pump_tp_kept(c1: SpecConn, c0: SpecConn) -> bool {
    &&& c1.hs.peer_tp == c0.hs.peer_tp
    // RFC 9001 §4.9: no packet number space is given up.
    &&& c1.live == c0.live
    &&& crate::api_spec::crypto_log::hs_same(c0, c1)
    &&& conn_no_revival(c0, c1)
    &&& conn_rx_ended(c0, c1)
    &&& conn_owed_kept(c0, c1)
    &&& c1.paths == c0.paths
    &&& c1.now == c0.now
    // RFC 9002: loss recovery takes no step.
    &&& crate::conn::conn_rec_same(c0, c1)
    // Master clause A1: no frame received, and what was read of each stream is still read.
    &&& conn_rx_run(c0, c1, Seq::empty())
    &&& crate::api_spec::conn_rx::no_events(c0, c1)
    // E6: what waits to be read is no further from it.
    &&& conn_turned(c0, c1)
    &&& crate::conn::sent_same(c0, c1)
    // Where no event was held, none is.
    &&& events_drained(c0, c1)
    // and nothing more is read of any stream (a poll of an empty queue reads nothing).
    &&& c0.streams.events.len() == 0 ==> conn_read_still(c0, c1)
}

pub proof fn lemma_pump_kept_refl(c: SpecConn)
    ensures
        pump_kept(c, c),
{
    broadcast use crate::api_spec::ld_run::group_ld_grew;

    lemma_keeps_later_refl(c);
    reveal(conn_rec_kept);
    reveal(pump_tp_kept);
    lemma_rx_run_refl(c);
    lemma_still_refl(c);
    lemma_turned_refl(c);
}

pub proof fn lemma_pump_kept_trans(c2: SpecConn, c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c2, c1),
        pump_kept(c1, c0),
    ensures
        pump_kept(c2, c0),
{
    broadcast use crate::api_spec::ld_run::group_ld_grew;

    lemma_keeps_later_trans(c2, c1, c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c2);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c1);
    reveal(conn_rec_kept);
    reveal(pump_tp_kept);
    lemma_rx_run_quiet(c0, c1, c2);
    if c0.streams.events.len() == 0 {
        assert(c1.streams.events.len() == 0) by {
            lemma_unfold_v_events_spec(c0);
            lemma_unfold_v_events_spec(c1);
        }
        lemma_still_trans(c0, c1, c2);
    }
    lemma_turned_trans(c0, c1, c2);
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
        conn_rec_kept(c0, c1),
        crate::api_spec::conn_paths::conn_paths_kept(c0, c1),
        c1.cids == c0.cids,
        c1.hs.hs_dl == c0.hs.hs_dl,
        c1.hs.peer_tp == c0.hs.peer_tp,
        c1.live == c0.live,
        crate::api_spec::crypto_log::hs_same(c0, c1),
        conn_no_revival(c0, c1),
        conn_rx_ended(c0, c1),
        conn_owed_kept(c0, c1),
        c1.paths == c0.paths,
        crate::conn::conn_rec_same(c0, c1),
        conn_rx_run(c0, c1, Seq::empty()),
        conn_turned(c0, c1),
        crate::conn::sent_same(c0, c1),
        events_drained(c0, c1),
        c0.streams.events.len() == 0 ==> conn_read_still(c0, c1),
{
    lemma_keeps_later_crypto_kept(c1, c0);
    lemma_keeps_later_live_drained(c1, c0);
    reveal(pump_tp_kept);
}

pub proof fn lemma_pump_on(c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c1, c0),
    ensures
        conn_on(c0, c1),
        crate::conn::conn_rec_same(c0, c1),
        crate::api_spec::conn_fed::conn_fed(c0, c1, None, 0),
        c1.now == c0.now,
        crate::api_spec::conn_rx::no_events(c0, c1),
{
    reveal(pump_tp_kept);
    lemma_on_kept(c0, c1);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(c1, c0);
    reveal(crate::conn::conn_rec_kept);
    crate::api_spec::conn_fed::lemma_fed_kept(c0, c1, None, 0);
}

pub proof fn lemma_pump_kept_write(c0: SpecConn, c1: SpecConn, id: u64, d: Seq<u8>, fin: bool, r: Result<usize, ()>)
    requires
        conn_step_stream_write(c0, c1, id, d, fin, r),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
        c1.lc == c0.lc,
{
    reveal(conn_rec_kept);
    lemma_unfold_v_events_spec(c0);
    lemma_unfold_v_events_spec(c1);
    reveal(pump_tp_kept);
    lemma_rx_run_op(c0, c1, write_of(id, d, r), write_fin(id, d.len(), fin, r), None);
    lemma_turned_op(c0, c1);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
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
    lemma_unfold_v_events_spec(c0);
    lemma_unfold_v_events_spec(c1);
    reveal(pump_tp_kept);
    lemma_rx_run_op(c0, c1, None, None, Some(id));
    lemma_turned_op(c0, c1);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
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
    lemma_unfold_v_events_spec(c0);
    lemma_unfold_v_events_spec(c1);
    reveal(pump_tp_kept);
    lemma_rx_run_op(c0, c1, None, None, None);
    lemma_turned_op(c0, c1);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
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
        c1.lc == c0.lc,
{
    reveal(conn_rec_kept);
    reveal(pump_tp_kept);
    assert(c1.v_keeps_later(c0));
    lemma_keeps_later_live_drained(c1, c0);
    lemma_unfold_v_events_spec(c0);
    lemma_unfold_v_events_spec(c1);
    lemma_rx_run_release(c0, c1, id);
    lemma_turned_op(c0, c1);
    lemma_unfold_v_close_spec(c0);
    lemma_unfold_v_close_spec(c1);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(c1);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_close(c0: SpecConn, c1: SpecConn, code: u64, app: bool, reason: Seq<u8>, now: u64)
    requires
        conn_step_close(c0, c1, code, app, reason, now),
        now == c0.v_now_spec(),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    lemma_unfold_v_now_spec(c0);
    lemma_unfold_v_now_spec(c1);
    reveal(conn_rec_kept);
    lemma_unfold_v_events_spec(c0);
    lemma_unfold_v_events_spec(c1);
    reveal(pump_tp_kept);
    lemma_rx_run_op(c0, c1, None, None, None);
    lemma_turned_op(c0, c1);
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
    reveal(pump_tp_kept);
    lemma_unfold_v_events_spec(c1);
    assert(c1.v_keeps_later(c0));
    lemma_keeps_later_live_drained(c1, c0);
    lemma_rx_run_poll(c0, c1);
    lemma_turned_op(c0, c1);
    lemma_unfold_v_close_spec(c0);
    lemma_unfold_v_close_spec(c1);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(c1);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
}


/// The glue's own work per flush step: the queue scans.
pub const F_STEP: u64 = 112;

/// `flush`'s charge per call besides the bytes: the queue scans, and a release (`x_rel`) of the stream whose entry left.
pub open spec fn x_fstep() -> nat {
    F_STEP as nat + x_rel()
}

/// An entry passed over: the question about its room, a write of one byte, which is refused, and the scans.
pub open spec fn x_fpass() -> nat {
    c_conn_room() + x_conn(1) + x_fstep()
}

/// `flush`'s bound: at most `B_PUMP` bytes handed to `stream_write` over at most `F_CALLS` calls (each `x_conn(given)`),
/// per call the question about its room and `x_fstep`, and at most a queue's worth of entries passed over.
pub open spec fn x_flush() -> nat {
    0x4_0000 * (B_PUMP as nat + F_CALLS as nat) + F_CALLS as nat * (c_conn_room() + x_fstep()) + H3S_PENDING_CAP as nat
        * x_fpass()
}

/// `flush`'s budget over one try, `t` tries left (stated apart for the rlimit): the try's cost is there, and what it
/// leaves is what the tries after it need.
proof fn lemma_flush_cost(left: nat, given: nat, t: nat)
    requires
        given <= left,
        t >= 1,
    ensures
        c_conn_room() + x_conn(given) + x_fstep() <= 0x4_0000 * (left + t) + t * (c_conn_room() + x_fstep()),
        0x4_0000 * ((left - given) as nat + (t - 1) as nat) + (t - 1) as nat * (c_conn_room() + x_fstep()) + c_conn_room()
            + x_conn(given) + x_fstep() == 0x4_0000 * (left + t) + t * (c_conn_room() + x_fstep()),
{
    lemma_conn_cost_values();
    let f = c_conn_room() + x_fstep();
    assert(x_conn(given) == 0x4_0000 * (given + 1));
    assert((t - 1) as nat * f == t * f - f) by (nonlinear_arith)
        requires
            t >= 1,
    ;
    assert((t - 1) as nat * f >= 0) by (nonlinear_arith);
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// Releases request stream `id`, whose entry left the queue, unless h3 still tracks it or has closed (ruling
    /// H34F-R17: a stream's release waits for its entry; `feed_all` released none that had one).
    pub(crate) fn release_done(&mut self, id: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            // Ruling H3W-R18a: `id`, whose entry just left, is the one release owed.
            old(self).wf_at(Seq::empty(), Some(id)),
            old(self).ans_at(Seq::empty()),
            h3s_held_at(old(self).h3.view(), held_view(old(self).held), None),
            id % 4 == 0,
            !pq_has(old(self).pend.view(), id),
            h3s_req_entry(old(self).conn.view(), old(self).h3.view(), old(self).es@, id),
            h3s_shut_ok(old(self).view()),
            old(b).n() >= x_rel(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            // Ruling H34F6-R9: stream writes and releases leave the lifecycle (phase, close) alone.
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).pend.view() == old(self).pend.view(),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            final(self).conn.view() == old(self).conn.view() || conn_step_stream_release(
                old(self).conn.view(),
                final(self).conn.view(),
                id,
            ),
            resets_new(old(self).conn.view(), final(self).conn.view(), None),
            old(b).n() - final(b).n() <= x_rel(),
    {
        proof {
            lemma_resets_none(self.conn.view(), self.conn.view());
            lemma_pump_kept_refl(self.conn.view());
            lemma_conn_cost_values();
            self.h3.lemma_wf();
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            assert(x_h3_call(self.h3.mem_len()) <= 0x5A00);
        }
        if self.h3_closed {
            proof {
                lemma_ra_unex(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), Seq::empty(), id);
            }
            return;
        }
        let tr = self.h3.tracked(id, Tracked(b));
        if !tr {
            let ghost c1 = self.conn.view();
            self.conn.stream_release(id, Tracked(b));
            proof {
                self.conn.lemma_wf();
                lemma_unfold_v_events_spec(self.conn.view());
                lemma_unfold_v_events_spec(c1);
                lemma_pump_kept_release(c1, self.conn.view(), id);
                crate::h3s_resets::lemma_resets_release(c1, self.conn.view(), id);
                lemma_resets_freed(c1, self.conn.view(), id);
                lemma_pump_kept_ensures(self.conn.view(), c1);
                assert(!h3s_tracks(self.h3.view(), id));
                lemma_ans_release(c1, self.conn.view(), self.h3.view(), self.es@, id);
                lemma_ans_keep(c1, self.es@, self.conn.view(), h3s_es_next(c1, self.conn.view(), self.es@), self.h3.view(), Seq::empty(), self.emitted@.to, self.heard@);
                crate::h3s_quits::lemma_quits_keep(c1, self.es@, self.conn.view(), h3s_es_next(c1, self.conn.view(), self.es@), self.h3.view(), Seq::empty(), self.emitted@.to, self.heard@, None);
                lemma_es_release_drained(c1, self.conn.view(), self.h3.view(), self.es@, id);
                lemma_pend_release(c1, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), id);
                lemma_ra_release(c1, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), Seq::empty(), id);
            }
            self.es = Ghost(h3s_es_next(c1, self.conn.view(), self.es@));
        } else {
            proof {
                lemma_ra_unex(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), Seq::empty(), id);
            }
        }
    }

    /// One try of `flush`: `given` bytes of the front entry from its offset (FIN with them if they reach its end and it
    /// has FIN). The entry is then popped (written whole, or refused: H34-R2) and its request stream released if h3
    /// let go of it (`release_done`); or it moves to the back at its new offset (returned).
    fn flush_front(&mut self, given: usize, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).pend.view().len() > 0,
            old(self).pend.view()[0].off + given <= old(self).pend.view()[0].data.len(),
            old(b).n() >= x_fstep() + x_conn(given as nat),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_write(given as nat) + m_c_small(),
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            // Ruling H34F6-R9: stream writes and releases leave the lifecycle (phase, close) alone.
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            r.0 ==> final(self).pend.view() == old(self).pend.view().skip(1),
            !r.0 ==> final(self).pend.view() == pq_rotated(old(self).pend.view(), r.1@) && r.1@ < old(self).pend.view()[0].data.len(),
            resets_new(old(self).conn.view(), final(self).conn.view(), None),
            old(b).n() - final(b).n() <= x_fstep() + x_conn(given as nat),
            // What is left to hand over does not grow, and falls where the entry can go (`flush_moved`).
            front_moved(old(self).conn.view(), old(self).pend.view(), final(self).conn.view(), final(self).pend.view(), given as int, r.0),
    {
        let ghost v0 = self.pend.view();
        let ghost cb = self.conn.view();
        let (id, off, dlen, fin) = {
            let e = self.pend.at(0);
            (e.id, e.off, e.data.len(), e.fin)
        };
        proof {
            lemma_conn_cost_values();
            assert(h3s_entry_ok(self.conn.view(), self.h3.view(), self.es@, v0[0].id, v0[0].data.len()));
        }
        let rest = dlen - off;
        let fin_now = fin && given == rest;
        tick(Tracked(b), F_STEP);
        let ghost c0 = self.conn.view();
        proof {
            self.conn.lemma_wf();
        }
        let r = {
            let e = self.pend.at(0);
            let sl = slice_subrange(e.data.as_slice(), off, off + given);
            self.conn.stream_write(id, sl, fin_now, Tracked(b))
        };
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of_by(c0, self.conn.view(), write_fin(id, given as nat, fin_now, r), None);
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
            lemma_pump_kept_write(c0, self.conn.view(), id, v0[0].data.subrange(off as int, (off + given) as int), fin_now, r);
        }
        let ghost es0 = self.es@;
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
        let done = match r {
            Ok(w) => given == rest && w == given,
            Err(_) => true,
        };
        let ghost c1 = self.conn.view();
        proof {
            assert(h3s_entry_ok(c1, self.h3.view(), self.es@, v0[0].id, v0[0].data.len()));
        }
        if done {
            proof {
                lemma_front_gone(cb, v0, c1, given as int);
            }
            self.pend.pop_front();
            proof {
                lemma_lag_pop(v0);
                crate::h3s_shed::lemma_front_popped(c1, self.h3.view(), self.es@, v0, held_view(self.held), self.goaways as nat);
                lemma_tx_flush(c0, c1, self.h3.view(), es0, v0, self.pend.view(), self.emitted@, given as nat, fin_now, r);
            }
            if id % 4 == 0 {
                self.release_done(id, Tracked(b));
                proof {
                    lemma_pump_kept_trans(self.conn.view(), c1, c0);
                    lemma_resets_trans(c0, c1, self.conn.view());
                }
            }
            (true, Ghost(0))
        } else {
            let w = match r {
                Ok(w) => w,
                Err(_) => 0,
            };
            self.pend.rotate(off + w);
            proof {
                assert(off + w < dlen);
                lemma_lag_rotated(v0, (off + w) as nat);
                crate::h3s_shed::lemma_front_turned(c1, self.h3.view(), self.es@, v0, (off + w) as nat, self.goaways as nat);
                lemma_tx_flush(c0, c1, self.h3.view(), es0, v0, self.pend.view(), self.emitted@, given as nat, fin_now, r);
            }
            proof {
                lemma_front_stayed(cb, v0, c1, given as int, w as int);
            }
            (false, Ghost((off + w) as nat))
        }
    }

    /// What a try of the front entry offers, `left` bytes and `F_CALLS - tries` tries left: nothing of these if its stream
    /// has no room (then one byte, which is not taken); else as many of its bytes as leave each later try 256.
    fn front_offer(&self, left: usize, tries: usize, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, usize))
        requires
            self.wf(),
            self.pend.view().len() > 0,
            tries < F_CALLS,
            256 * (F_CALLS - tries) <= left <= B_PUMP,
            old(b).n() >= c_conn_room(),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= c_conn_room(),
            r.1 <= self.pend.view()[0].data.len() - self.pend.view()[0].off,
            r.0 ==> r.1 == 1 && self.pend.view()[0].off < self.pend.view()[0].data.len() && self.conn.view().v_send_room_spec(
                self.pend.view()[0].id) == 0,
            !r.0 ==> r.1 <= left - 256 * (F_CALLS - tries - 1),
            !r.0 && self.pend.view()[0].off < self.pend.view()[0].data.len() ==> r.1 > 0 && self.conn.view().v_send_room_spec(
                self.pend.view()[0].id) > 0,
    {
        proof {
            self.conn.lemma_wf();
            assert(self.pend.view()[0].off <= self.pend.view()[0].data.len());
        }
        let (id, off, dlen) = {
            let e = self.pend.at(0);
            (e.id, e.off, e.data.len())
        };
        if off < dlen && self.conn.stream_room(id, Tracked(b)) == 0 {
            (true, 1)
        } else {
            let rest = dlen - off;
            let allow = left - 256 * (F_CALLS - tries - 1);
            (false, if rest < allow { rest } else { allow })
        }
    }

    /// Hands the pending queue's writes to the connection, round robin from the cursor: at most `B_PUMP` bytes in all
    /// and `F_CALLS` calls. An entry whose stream has no room takes none of these: it is offered one byte, which the
    /// connection does not take, and passed over, a queue's worth at most in one call, so that a write that can go does
    /// (docs/rca/2027-01-01-blocked-writes-ahead.md). FIN goes with the slice that reaches an entry's end; an entry the connection refuses is
    /// dropped (H34-R2); a fully handed-over entry is removed. A request stream whose entry left is released in the
    /// same call unless h3 still tracks it (H34F-R17), so each call frees the slot of every dead entry it tries.
    #[verifier::spinoff_prover]
    pub fn flush(&mut self, Tracked(b): Tracked<&mut Budget>) -> (att: Ghost<Seq<u64>>)
        requires
            old(self).wf(),
            old(b).n() >= x_flush(),
        ensures
            sized() && C::capped() ==> final(b).asked() + H3S_PENDING_CAP * m_c_small() <= old(b).asked() + m_h3s_flush(),
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            // Ruling H34F6-R9: stream writes and releases leave the lifecycle (phase, close) alone.
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            // Rulings H34F-R18, H34F-R19: round robin (`crate::h3s_rr`); `att` are the streams tried, in order.
            pq_rr_flush(old(self).pend.view(), final(self).pend.view(), att@),
            // What is left has bytes to hand over, on streams that were queued before (`crate::h3s_live`).
            resets_new(old(self).conn.view(), final(self).conn.view(), None),
            forall|i: int| 0 <= i < final(self).pend.view().len() ==> pq_some(#[trigger] final(self).pend.view()[i]) && pq_has(
                old(self).pend.view(),
                final(self).pend.view()[i].id,
            ),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            old(b).n() - final(b).n() <= x_flush(),
            // What is left to hand over does not grow, and falls if any entry can go.
            pq_left(final(self).pend.view()) <= pq_left(old(self).pend.view()),
            forall|j: int| 0 <= j < old(self).pend.view().len() && entry_goes(old(self).conn.view(), #[trigger] old(self).pend.view()[j])
                ==> pq_left(final(self).pend.view()) < pq_left(old(self).pend.view()),
    {
        let ghost c_init = self.conn.view();
        let ghost n0 = b.n();
        let ghost v_init = self.pend.view();
        let ghost mut att: Seq<u64> = Seq::empty();
        let ghost mut nd: Seq<SpecPending> = Seq::empty();
        let mut left: usize = B_PUMP as usize;
        let mut tries: usize = 0;
        let mut over: usize = 0;
        let len0 = self.pend.len;
        proof {
            lemma_pump_kept_refl(c_init);
            lemma_conn_cost_values();
            assert(x_fstep() == 0x5_0070);
            assert(x_conn(1) == 0x8_0000);
            assert(x_fpass() == 0xD_1070);
            assert(v_init.skip(0) + nd =~= v_init);
            lemma_fl_start(c_init, v_init);
            assert(self.pend.wf());
        }
        while tries < F_CALLS && left > 0 && self.pend.len > 0 && over < len0
            invariant
                sized() && C::capped() ==> b.asked() + 4 * left + (F_CALLS - tries) * 0xA800 + (H3S_PENDING_CAP - over) * 0xA804
                    <= old(b).asked() + 4 * B_PUMP + F_CALLS * 0xA800 + H3S_PENDING_CAP * 0xA804,
                self.held == old(self).held,
                self.wf(),
                self.h3.view() == old(self).h3.view(),
                self.started == old(self).started,
                self.turned@ == old(self).turned@,
                self.emitted@ == old(self).emitted@,
                self.heard@ == old(self).heard@,
                self.goaways == old(self).goaways,
                left <= B_PUMP,
                tries <= F_CALLS,
                over <= len0,
                len0 == v_init.len(),
                len0 <= H3S_PENDING_CAP,
                x_fstep() == 0x5_0070,
                x_fpass() == 0xD_1070,
                b.n() >= 0x4_0000 * (left as nat + (F_CALLS - tries) as nat) + (F_CALLS - tries) as nat * (c_conn_room() + x_fstep())
                    + (H3S_PENDING_CAP - over) as nat * x_fpass(),
                n0 + 0x4_0000 * (left as nat + (F_CALLS - tries) as nat) + (F_CALLS - tries) as nat * (c_conn_room() + x_fstep())
                    + (H3S_PENDING_CAP - over) as nat * x_fpass() <= b.n() + x_flush(),
                // Ruling H34F5-R3: a reserve of `h3s_small` per try left, so all `F_CALLS` tries happen (an entry over
                // it, the one application write, takes only the surplus).
                left >= 256 * (F_CALLS - tries),
                fl_at(c_init, v_init, self.conn.view(), self.pend.view(), att, nd, tries as int, over as int),
            decreases F_CALLS - tries, len0 - over,
        {
            let ghost v0 = self.pend.view();
            let id = self.pend.at(0).id;
            proof {
                lemma_fl_front(c_init, v_init, self.conn.view(), v0, att, nd, tries as int, over as int);
                assert(h3s_entry_ok(self.conn.view(), self.h3.view(), self.es@, v0[0].id, v0[0].data.len()));
                lemma_flush_cost(left as nat, 0, (F_CALLS - tries) as nat);
            }
            let (blocked, given) = self.front_offer(left, tries, Tracked(b));
            let ghost c1 = self.conn.view();
            proof {
                lemma_flush_cost(left as nat, if blocked { 0 } else { given as nat }, (F_CALLS - tries) as nat);
                lemma_pass_cost((H3S_PENDING_CAP - over) as nat);
            }
            let (done, Ghost(noff)) = self.flush_front(given, Tracked(b));
            proof {
                lemma_fl_next(c_init, v_init, c1, v0, self.conn.view(), self.pend.view(), att, nd, tries as int, over as int, given as int, done, noff, blocked);
                if !done {
                    nd = nd.push(SpecPending { off: noff, ..v0[0] });
                }
                att = att.push(id);
            }
            if blocked {
                over = over + 1;
            } else {
                left = left - given;
                tries = tries + 1;
            }
        }
        proof {
            assert(B_PUMP == 8192);
            lemma_fl_end(c_init, v_init, self.conn.view(), self.pend.view(), att, nd, tries as int, over as int);
        }
        Ghost(att)
    }
}

/// One try of `flush`, from `cb` and the queue `vb` to `ca` and `va`: what is left does not grow; it falls if the entry left,
/// or if bytes were given and its stream had room; and a try that moved nothing left every stream's room.
#[verifier::opaque]
spec fn front_moved(cb: SpecConn, vb: Seq<SpecPending>, ca: SpecConn, va: Seq<SpecPending>, given: int, done: bool) -> bool {
    &&& pq_left(va) <= pq_left(vb)
    &&& done ==> pq_left(va) < pq_left(vb)
    &&& given == 0 && vb[0].off == vb[0].data.len() ==> done
    &&& given > 0 && cb.v_send_room_spec(vb[0].id) > 0 ==> pq_left(va) < pq_left(vb)
    &&& given > 0 && pq_left(va) == pq_left(vb) ==> forall|x: u64| #[trigger] ca.v_send_room_spec(x) == cb.v_send_room_spec(x)
}

/// The front entry popped, or put at the back from `noff` on.
proof fn lemma_front_left(v: Seq<SpecPending>, noff: int)
    requires
        v.len() > 0,
        v[0].off <= noff <= v[0].data.len(),
    ensures
        pq_left(v.skip(1)) == pq_left(v) - (v[0].data.len() - v[0].off + 1),
        pq_left(pq_rotated(v, noff as nat)) == pq_left(v) - (noff - v[0].off),
{
    lemma_left_push(v.skip(1), SpecPending { off: noff as nat, ..v[0] });
}

/// The entry that left.
proof fn lemma_front_gone(cb: SpecConn, vb: Seq<SpecPending>, ca: SpecConn, given: int)
    requires
        vb.len() > 0,
        0 <= given,
        vb[0].off + given <= vb[0].data.len(),
    ensures
        forall|c: SpecConn| #[trigger] front_moved(cb, vb, c, vb.skip(1), given, true),
{
    reveal(front_moved);
    lemma_front_left(vb, vb[0].off as int);
}

/// The entry put at the back, `w` of the `given` bytes taken.
proof fn lemma_front_stayed(cb: SpecConn, vb: Seq<SpecPending>, ca: SpecConn, given: int, w: int)
    requires
        vb.len() > 0,
        vb[0].off + given <= vb[0].data.len(),
        0 <= w <= given,
        w < given ==> w == cb.v_send_room_spec(vb[0].id),
        !(given == vb[0].data.len() - vb[0].off && w == given),
        w == 0 && given > 0 ==> forall|x: u64| #[trigger] ca.v_send_room_spec(x) == cb.v_send_room_spec(x),
    ensures
        front_moved(cb, vb, ca, pq_rotated(vb, (vb[0].off + w) as nat), given, false),
{
    reveal(front_moved);
    lemma_front_left(vb, vb[0].off + w);
}

/// A queue's worth of entries to pass over holds this one.
proof fn lemma_pass_cost(left: nat)
    ensures
        left >= 1 ==> left * x_fpass() == (left - 1) as nat * x_fpass() + x_fpass(),
{
    if left >= 1 {
        assert(left * x_fpass() == (left - 1) * x_fpass() + x_fpass()) by (nonlinear_arith);
    }
}

/// Where `flush` is after `att.len()` entries of the queue `v0` from `c0`, `w` of them written and `over` passed over,
/// `nd` those put back.
#[verifier::opaque]
spec fn fl_at(c0: SpecConn, v0: Seq<SpecPending>, c: SpecConn, v: Seq<SpecPending>, att: Seq<u64>, nd: Seq<SpecPending>, w: int, over: int) -> bool {
    &&& pump_kept(c, c0)
    &&& resets_new(c0, c, None)
    &&& pq_tried(v0, v, att.len() as int)
    &&& c.v_events_spec() == c0.v_events_spec()
    &&& c.lc == c0.lc
    &&& 0 <= w && 0 <= over && att.len() == w + over
    &&& v.len() <= v0.len()
    &&& forall|i: int| 0 <= i < v0.len() ==> (#[trigger] v0[i]).off <= v0[i].data.len()
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).off <= v[i].data.len()
    &&& forall|j: int| 0 <= j < att.len() && j < v0.len() ==> #[trigger] att[j] == v0[j].id
    &&& att.len() <= v0.len() ==> v == v0.skip(att.len() as int) + nd
    &&& flush_moved(c0, v0, c, v, att.len() as int, w)
    // A lone entry passed over has bytes left.
    &&& w == 0 && over == 1 && v0.len() == 1 ==> forall|i: int| 0 <= i < v.len() ==> pq_some(#[trigger] v[i])
}

proof fn lemma_fl_start(c0: SpecConn, v0: Seq<SpecPending>)
    requires
        pq_lag(v0),
        forall|i: int| 0 <= i < v0.len() ==> (#[trigger] v0[i]).off <= v0[i].data.len(),
    ensures
        fl_at(c0, v0, c0, v0, Seq::empty(), Seq::empty(), 0, 0),
{
    reveal(fl_at);
    lemma_pump_kept_refl(c0);
    lemma_resets_none(c0, c0);
    lemma_tried_none(v0);
    lemma_moved_none(c0, v0);
    assert(v0.skip(0) + Seq::<SpecPending>::empty() =~= v0);
}

proof fn lemma_fl_front(c0: SpecConn, v0: Seq<SpecPending>, c: SpecConn, v: Seq<SpecPending>, att: Seq<u64>, nd: Seq<SpecPending>, w: int, over: int)
    requires
        fl_at(c0, v0, c, v, att, nd, w, over),
        v.len() > 0,
    ensures
        v[0].off <= v[0].data.len(),
{
    reveal(fl_at);
}

/// One try.
proof fn lemma_fl_next(c0: SpecConn, v0: Seq<SpecPending>, cb: SpecConn, vb: Seq<SpecPending>, ca: SpecConn, va: Seq<SpecPending>, att: Seq<u64>, nd: Seq<SpecPending>, w: int, over: int, given: int, done: bool, noff: nat, blocked: bool)
    requires
        fl_at(c0, v0, cb, vb, att, nd, w, over),
        vb.len() > 0,
        pump_kept(ca, cb),
        resets_new(cb, ca, None),
        ca.v_events_spec() == cb.v_events_spec(),
        ca.lc == cb.lc,
        front_moved(cb, vb, ca, va, given, done),
        done ==> va == vb.skip(1),
        !done ==> va == pq_rotated(vb, noff) && noff < vb[0].data.len(),
        0 <= given <= vb[0].data.len() - vb[0].off,
        blocked ==> given == 1 && vb[0].off < vb[0].data.len() && cb.v_send_room_spec(vb[0].id) == 0,
        !blocked && vb[0].off < vb[0].data.len() ==> given > 0 && cb.v_send_room_spec(vb[0].id) > 0,
    ensures
        fl_at(c0, v0, ca, va, att.push(vb[0].id), if done { nd } else { nd.push(SpecPending { off: noff, ..vb[0] }) }, if blocked { w } else { w + 1 }, if blocked { over + 1 } else { over }),
{
    reveal(fl_at);
    let t = att.len() as int;
    let att2 = att.push(vb[0].id);
    let x = SpecPending { off: noff, ..vb[0] };
    lemma_pump_kept_trans(ca, cb, c0);
    lemma_resets_trans(c0, cb, ca);
    lemma_tried_next(v0, vb, va, t, done, noff);
    assert(vb[0].off <= vb[0].data.len());
    if t < v0.len() {
        assert(vb =~= v0.skip(t) + nd);
        assert(vb[0] == v0[t]);
    }
    lemma_moved_next(c0, v0, cb, vb, ca, va, t, w, given, done, blocked);
    assert forall|j: int| 0 <= j < att2.len() && j < v0.len() implies #[trigger] att2[j] == v0[j].id by {
        if j < t {
            assert(att[j] == v0[j].id);
        }
    }
    if att2.len() <= v0.len() {
        if done {
            assert(va =~= v0.skip(t + 1) + nd);
        } else {
            assert(va =~= v0.skip(t + 1) + nd.push(x));
        }
    }
    assert forall|i: int| 0 <= i < va.len() implies (#[trigger] va[i]).off <= va[i].data.len() by {
        if i < vb.len() - 1 {
            assert(va[i] == vb[i + 1]);
        }
    }
    if (if blocked { w } else { w + 1 }) == 0 && (if blocked { over + 1 } else { over }) == 1 && v0.len() == 1 {
        assert forall|i: int| 0 <= i < va.len() implies pq_some(#[trigger] va[i]) by {
            assert(vb.len() == 1);
            assert(va[i] == x);
        }
    }
}

proof fn lemma_fl_end(c0: SpecConn, v0: Seq<SpecPending>, c: SpecConn, v: Seq<SpecPending>, att: Seq<u64>, nd: Seq<SpecPending>, w: int, over: int)
    requires
        fl_at(c0, v0, c, v, att, nd, w, over),
        w >= F_CALLS || v.len() == 0 || over >= v0.len(),
    ensures
        pump_kept(c, c0),
        resets_new(c0, c, None),
        c.v_events_spec() == c0.v_events_spec(),
        c.lc == c0.lc,
        pq_rr_flush(v0, v, att),
        forall|i: int| 0 <= i < v.len() ==> pq_some(#[trigger] v[i]) && pq_has(v0, v[i].id),
        pq_left(v) <= pq_left(v0),
        forall|j: int| 0 <= j < v0.len() && entry_goes(c0, #[trigger] v0[j]) ==> pq_left(v) < pq_left(v0),
{
    reveal(fl_at);
    if att.len() < 2 && v.len() > 0 {
        assert(v0.len() == 1 && w == 0 && over == 1);
    } else if v.len() == 0 {
        assert(forall|i: int| 0 <= i < v.len() ==> pq_some(#[trigger] v[i]));
    }
    if att.len() >= 2 || v.len() == 0 {
        lemma_tried_all(v0, v, att.len() as int);
    } else {
        lemma_tried_ids(v0, v, att.len() as int);
    }
    assert(att.len() >= F_CALLS || att.len() >= v0.len() || v.len() == 0);
    if v.len() == 0 && att.len() < F_CALLS && att.len() < v0.len() {
        // The queue lost an entry at each try or put it back: none is left only after all were tried.
        assert(att.len() <= v0.len());
        assert(v =~= v0.skip(att.len() as int) + nd);
        assert(false);
    }
    lemma_moved_end(c0, v0, c, v, att.len() as int, w);
    assert forall|k: int| att.len() <= k < v0.len() implies k - att.len() < v.len() && #[trigger] v[k - att.len()] == v0[k] by {
        assert(v == v0.skip(att.len() as int) + nd);
    }
}

/// After `t` entries of the queue `v0` from `c0`, `w` of them written: what is left fell, or none was written, no entry
/// looked at could go and every stream has its room.
#[verifier::opaque]
spec fn flush_moved(c0: SpecConn, v0: Seq<SpecPending>, c: SpecConn, v: Seq<SpecPending>, t: int, w: int) -> bool {
    &&& pq_left(v) <= pq_left(v0)
    &&& pq_left(v) == pq_left(v0) ==> {
        &&& w == 0
        &&& v.len() == v0.len()
        &&& forall|x: u64| #[trigger] c.v_send_room_spec(x) == c0.v_send_room_spec(x)
        &&& forall|j: int| 0 <= j < t && j < v0.len() ==> !entry_goes(c0, #[trigger] v0[j])
    }
}

proof fn lemma_moved_none(c0: SpecConn, v0: Seq<SpecPending>)
    ensures
        flush_moved(c0, v0, c0, v0, 0, 0),
{
    reveal(flush_moved);
}

proof fn lemma_moved_next(c0: SpecConn, v0: Seq<SpecPending>, cb: SpecConn, vb: Seq<SpecPending>, ca: SpecConn, va: Seq<SpecPending>, t: int, w: int, given: int, done: bool, blocked: bool)
    requires
        flush_moved(c0, v0, cb, vb, t, w),
        front_moved(cb, vb, ca, va, given, done),
        !done ==> va.len() == vb.len(),
        0 <= t,
        0 <= w,
        t < v0.len() ==> vb[0] == v0[t],
        0 <= given <= vb[0].data.len() - vb[0].off,
        vb[0].off < vb[0].data.len() ==> given > 0,
        vb[0].off <= vb[0].data.len(),
        blocked ==> vb[0].off < vb[0].data.len(),
        !blocked && vb[0].off < vb[0].data.len() ==> cb.v_send_room_spec(vb[0].id) > 0,
        blocked ==> cb.v_send_room_spec(vb[0].id) == 0,
    ensures
        flush_moved(c0, v0, ca, va, t + 1, if blocked { w } else { w + 1 }),
{
    reveal(flush_moved);
    reveal(front_moved);
    if blocked {
        assert(!entry_goes(cb, vb[0]));
    }
    if pq_left(va) == pq_left(v0) {
        assert(pq_left(vb) == pq_left(v0) && pq_left(va) == pq_left(vb) && !done);
        assert(given > 0);
        assert(blocked);
        assert forall|x: u64| #[trigger] ca.v_send_room_spec(x) == c0.v_send_room_spec(x) by {
            assert(cb.v_send_room_spec(x) == c0.v_send_room_spec(x));
        }
        assert forall|j: int| 0 <= j < t + 1 && j < v0.len() implies !entry_goes(c0, #[trigger] v0[j]) by {
            if j == t {
                assert(vb[0] == v0[j]);
                assert(cb.v_send_room_spec(v0[j].id) == c0.v_send_room_spec(v0[j].id));
            }
        }
    }
}

proof fn lemma_moved_end(c0: SpecConn, v0: Seq<SpecPending>, c: SpecConn, v: Seq<SpecPending>, t: int, w: int)
    requires
        flush_moved(c0, v0, c, v, t, w),
        forall|i: int| 0 <= i < v0.len() ==> (#[trigger] v0[i]).off <= v0[i].data.len(),
        w > 0 || t >= v0.len() || v.len() == 0,
    ensures
        pq_left(v) <= pq_left(v0),
        forall|j: int| 0 <= j < v0.len() && entry_goes(c0, #[trigger] v0[j]) ==> pq_left(v) < pq_left(v0),
{
    reveal(flush_moved);
}

/// `sweep`'s cost per entry: the queue scans, the question to the transport, and a release.
pub open spec fn x_sweep_one() -> nat {
    F_STEP as nat + 0x4_0000 + x_rel()
}

/// `sweep`'s bound, at most `H3S_PENDING_CAP` entries.
pub open spec fn x_sweep() -> nat {
    H3S_PENDING_CAP as nat * x_sweep_one()
}

/// The next entry looked at (`sweep`): kept, or the last one put in its place.
proof fn lemma_swept_next(c0: SpecConn, c1: SpecConn, p0: Seq<SpecPending>, p1: Seq<SpecPending>, i: int, dropped: bool)
    requires
        0 <= i < p0.len(),
        swept_to(c0, p0, i),
        c1 == c0 || (exists|id: u64| #[trigger] conn_step_stream_release(c0, c1, id)),
        dropped ==> pq_swapped(p0, p1, i),
        !dropped ==> p1 == p0 && c1 == c0 && (p0[i].id % 4 == 0 ==> (c0.streams.streams matches Some(s) ==> !s.send_reset(p0[i].id))),
    ensures
        swept_to(c1, p1, if dropped { i } else { i + 1 }),
{
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert forall|x: u64| #[trigger] s1.send_reset(x) implies s0.send_reset(x) by {
            if c1 != c0 {
                let id = choose|id: u64| #[trigger] conn_step_stream_release(c0, c1, id);
                assert(!crate::streams::stop_in(Seq::<SpecStreamEvent>::empty(), x));
            }
        }
        if dropped {
            assert forall|j: int| 0 <= j < i && j < p1.len() && (#[trigger] p1[j]).id % 4 == 0 implies !s1.send_reset(p1[j].id) by {
                assert(p1[j] == p0[pq_src(j, i, p0.len() - 1)]);
            }
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// `sweep`'s look at entry `i`: dropped (the last entry takes its place) if its request stream was reset.
    fn sweep_one(&mut self, i: usize, Tracked(b): Tracked<&mut Budget>) -> (dropped: bool)
        requires
            old(self).wf(),
            i < old(self).pend.view().len(),
            old(b).n() >= x_sweep_one(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            dropped ==> pq_swapped(old(self).pend.view(), final(self).pend.view(), i as int),
            !dropped ==> *final(self) == *old(self),
            swept_to(old(self).conn.view(), old(self).pend.view(), i as int) ==> swept_to(
                final(self).conn.view(),
                final(self).pend.view(),
                if dropped { i as int } else { i + 1 },
            ),
            old(b).n() - final(b).n() <= x_sweep_one(),
    {
        let ghost v0 = self.pend.view();
        let ghost c0 = self.conn.view();
        let id = self.pend.at(i).id;
        tick(Tracked(b), F_STEP);
        proof {
            lemma_conn_cost_values();
            lemma_pump_kept_refl(c0);
        }
        if id % 4 != 0 {
            return false;
        }
        let gone = self.conn.stream_was_reset(id, Tracked(b));
        proof {
            lemma_swept_ask(c0, self.h3.view(), self.es@, v0, self.emitted@, i as int);
        }
        if !gone {
            return false;
        }
        self.pend.remove_id(id);
        proof {
            let v1 = self.pend.view();
            let (h, es) = (self.h3.view(), self.es@);
            assert(v0[i as int].id == id);
            assert(pq_has(v0, id));
            let k = choose|k: int| 0 <= k < v0.len() && v0[k].id == id && pq_swapped(v0, v1, k);
            assert(pq_same(v0, i as int, k));
            assert(h3s_entry_ok(c0, h, es, v0[k].id, v0[k].data.len()));
            lemma_within_swapped(v0, v1, k);
            lemma_lag_swapped(v0, v1, k);
            lemma_qsize_within(v0, v1, self.goaways as nat);
            lemma_pend_within(c0, h, es, v0, v1, Seq::empty());
            lemma_ra_ex(c0, h, es, v0, Seq::empty(), id);
            lemma_held_ex(h, held_view(self.held), id);
            lemma_ra_swapped(c0, h, es, v0, v1, k, Seq::empty(), Some(id));
            lemma_tx_dropped(v0, v1, id);
            lemma_tx_swept(c0, h, es, v0, v1, self.emitted@, Seq::empty(), Some(id), id);
        }
        self.release_done(id, Tracked(b));
        proof {
            if swept_to(c0, v0, i as int) {
                lemma_swept_next(c0, self.conn.view(), v0, self.pend.view(), i as int, true);
            }
        }
        true
    }

    /// Drops the queued output of each request stream reset already, by us or by the client's STOP_SENDING (RFC 9000
    /// §3.5), so that `flush` spends its tries on streams that can take a write. Such an entry can be queued after the
    /// reset: h3 answers a request it refuses though the client has stopped listening. A client could add them faster
    /// than `F_CALLS` a pump, and every response waits behind them.
    #[verifier::spinoff_prover]
    pub fn sweep(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_sweep(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + H3S_PENDING_CAP * m_c_small(),
            final(self).wf(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            swept_to(final(self).conn.view(), final(self).pend.view(), final(self).pend.view().len() as int),
            old(b).n() - final(b).n() <= x_sweep(),
    {
        let ghost c0 = self.conn.view();
        let ghost v0 = self.pend.view();
        let ghost n0 = b.n();
        let ghost mut path = seq![v0];
        let mut i: usize = 0;
        let ghost mut k: nat = H3S_PENDING_CAP as nat;
        proof {
            lemma_pump_kept_refl(c0);
            lemma_path_refl(v0);
            assert(x_sweep_one() == 0x9_0070);
        }
        while i < self.pend.len
            invariant
                sized() && C::capped() ==> b.asked() + k * 0x800 <= old(b).asked() + H3S_PENDING_CAP * 0x800,
                self.wf(),
                i <= self.pend.view().len(),
                self.pend.view().len() - i <= k <= H3S_PENDING_CAP,
                b.n() >= k * 0x9_0070,
                n0 + k * 0x9_0070 <= b.n() + H3S_PENDING_CAP * 0x9_0070,
                x_sweep_one() == 0x9_0070,
                pump_kept(self.conn.view(), c0),
                self.conn.view().lc == c0.lc,
                self.conn.view().v_events_spec() == c0.v_events_spec(),
                self.h3.view() == old(self).h3.view(),
                self.started == old(self).started,
                self.turned@ == old(self).turned@,
                self.emitted@ == old(self).emitted@,
                self.heard@ == old(self).heard@,
                self.goaways == old(self).goaways,
                self.held == old(self).held,
                pq_path(v0, self.pend.view(), path),
                swept_to(self.conn.view(), self.pend.view(), i as int),
            decreases self.pend.view().len() - i,
        {
            let ghost v1 = self.pend.view();
            let ghost c1 = self.conn.view();
            let dropped = self.sweep_one(i, Tracked(b));
            proof {
                if dropped {
                    lemma_order_swapped(v1, self.pend.view(), i as int);
                    lemma_path_one(v1, self.pend.view());
                    lemma_path_cat(v0, v1, self.pend.view(), path, seq![v1, self.pend.view()]);
                    path = path + seq![v1, self.pend.view()].skip(1);
                    lemma_pump_kept_trans(self.conn.view(), c1, c0);
                }
                k = (k - 1) as nat;
            }
            if !dropped {
                i = i + 1;
            }
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// How each call that may write ends: the streams reset already leave the queue, the rest is flushed, and what is
    /// left then waits for a reason (`pend_live`).
    #[verifier::spinoff_prover]
    pub fn sweep_flush(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_sweep() + x_flush(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_flush(),
            final(self).wf(),
            pend_live(final(self).conn.view(), final(self).pend.view()),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            // Ruling H34F6-R9: stream writes and releases leave the lifecycle (phase, close) alone.
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            pq_call(old(self).pend.view(), final(self).pend.view()),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).goaways == old(self).goaways,
            final(self).held == old(self).held,
            old(b).n() - final(b).n() <= x_sweep() + x_flush(),
    {
        let ghost c0 = self.conn.view();
        let ghost v0 = self.pend.view();
        self.sweep(Tracked(b));
        let ghost c1 = self.conn.view();
        let ghost v1 = self.pend.view();
        let ghost path = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(v0, v1, path);
        let att = self.flush(Tracked(b));
        proof {
            lemma_call_of(v0, v1, self.pend.view(), path, att@);
            lemma_pump_kept_trans(self.conn.view(), c1, c0);
            lemma_live_flushed(c1, self.conn.view(), v1, self.pend.view());
        }
    }
}

/// The glue's own scans per output: the queue lookups and the byte count.
pub const A_STEP: u64 = 512;

/// `apply_one`'s bound: the glue's scans and at most two connection calls.
pub open spec fn x_apply() -> nat {
    A_STEP as nat + 0x8_0000
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20
//# QUIC transport error codes and application error codes are 62-bit
//# unsigned integers.
//= https://www.rfc-editor.org/rfc/rfc9114#section-8.1
//# H3_INTERNAL_ERROR (0x0102):  An internal error has occurred in the
//# HTTP stack.
/// `r` is the wire form of h3's code `c`: `c` itself when it fits the 62-bit space, else H3_INTERNAL_ERROR (an h3 code
/// that does not fit would be an internal error of the HTTP stack). h3's Reset and STOP_SENDING codes carry no bound
/// in `H3Api`, so a caller cannot prove `c` fits.
pub open spec fn allowed_h3s_wire_err(c: u64, r: u64) -> bool {
    ||| c <= VARINT_MAX && r == c
    ||| c > VARINT_MAX && r == H3_INTERNAL_ERROR
}

/// `allowed_h3s_wire_err` is not vacuous: a code that fits is not replaced.
pub proof fn lemma_allowed_h3s_wire_err_rejects()
    ensures
        !allowed_h3s_wire_err(0x0101, H3_INTERNAL_ERROR),
{
}

pub fn h3s_wire_code(c: u64) -> (r: u64)
    ensures
        r <= VARINT_MAX,
        allowed_h3s_wire_err(c, r),
{
    if c <= VARINT_MAX {
        c
    } else {
        H3_INTERNAL_ERROR
    }
}

/// A reset among the first `k + 1` outputs is the last of them or among the first `k`.
proof fn lemma_resets_take(o: Seq<SpecOutput>, k: int, id: u64)
    requires
        0 <= k < o.len(),
        h3_resets_only(o, id),
    ensures
        h3_resets(o.take(k + 1), id) ==> h3_resets(o.take(k), id) || (o[k] is ResetStream && o[k]->ResetStream_stream_id == id),
{
    if h3_resets(o.take(k + 1), id) {
        let i = choose|i: int|
            0 <= i < o.take(k + 1).len() && (#[trigger] o.take(k + 1)[i]) is ResetStream && o.take(k + 1)[i]->ResetStream_stream_id == id;
        if i < k {
            assert(o.take(k)[i] == o[i]);
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    //= https://www.rfc-editor.org/rfc/rfc9114#section-8
    //# Similar to stream errors, an HTTP/3 implementation can terminate a
    //# QUIC connection and communicate the reason using an error code from
    //# Section 8.1.
    /// Closes the connection with `code` (an application close, no reason).
    pub fn close_with(
        &mut self,
        code: u64,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ex): Ghost<Option<u64>>,
        Ghost(tail): Ghost<Seq<SpecStreamEvent>>,
        Ghost(nw): Ghost<SpecOutput>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_at(rest, ex),
            h3s_batch_ok(old(self).es@, rest),
            h3s_write_ok(old(self).conn.view(), old(self).h3.view(), old(self).es@, old(self).pend.view(), tail, nw),
            code <= VARINT_MAX,
            old(b).n() >= 0x8_0000,
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_close(0),
            rest.len() > 0 ==> outs_kept(old(self).conn.view(), final(self).conn.view()),
            // Rule 6 (RFC 9114 §8): Closing with exactly this HTTP/3 code, an application close.
            closed_with(old(self).conn.view(), final(self).conn.view(), true, code),
            final(self).wf_at(rest, ex),
            ans_kept(old(self).conn.view(), old(self).es@, final(self).conn.view(), final(self).es@),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            h3s_batch_ok(final(self).es@, rest),
            h3s_write_ok(final(self).conn.view(), final(self).h3.view(), final(self).es@, final(self).pend.view(), tail, nw),
            final(self).pend.view() == old(self).pend.view(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).h3_closed == old(self).h3_closed,
            final(self).held == old(self).held,
            final(self).emitted == old(self).emitted,
            !(final(self).conn.view().v_phase_spec() is Open),
            forall|y: u64| tx_ready(old(self).conn.view(), old(self).es@, y) ==> #[trigger] tx_ready(final(self).conn.view(), final(self).es@, y),
            old(b).n() - final(b).n() <= 0x8_0000,
    {
        proof {
            lemma_conn_cost_values();
        }
        let ghost c0 = self.conn.view();
        let now = self.conn.now(Tracked(b));
        let none: Vec<u8> = Vec::new();
        self.conn.close(code, true, none.as_slice(), now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_link_ended(c0, self.h3.view(), self.es@, rest);
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
            lemma_write_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), tail, nw);
            let c1 = self.conn.view();
            lemma_pump_kept_close(c0, c1, code, true, none@, now);
            assert(none@ =~= Seq::<u8>::empty());
            assert(crate::conn::reason_cap(none@) =~= none@);
            lemma_batch_step(c0, c1, self.h3.view(), self.es@, rest);
            lemma_tx_ready_step(c0, c1, self.h3.view(), self.es@);
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    /// `apply_one`'s reset: drops the stream's queued writes, then resets it.
    fn reset_with(
        &mut self,
        stream_id: u64,
        code: u64,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ex): Ghost<Option<u64>>,
        Ghost(tail): Ghost<Seq<SpecStreamEvent>>,
        Ghost(nw): Ghost<SpecOutput>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_at(rest, ex),
            ex == Some(stream_id),
            stream_id != 3,
            h3s_batch_ok(old(self).es@, rest),
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), tail),
            h3s_write_ok(old(self).conn.view(), old(self).h3.view(), old(self).es@, old(self).pend.view(), tail, nw),
            out_why(old(self).conn.view(), crate::h3s_why::grounds_of(old(self).h3.view(), old(self).turned@), SpecOutput::ResetStream { stream_id, code }),
            old(b).n() >= 0x8_0000,
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            rest.len() > 0 ==> outs_kept(old(self).conn.view(), final(self).conn.view()),
            final(self).wf_at(rest, ex),
            ans_kept(old(self).conn.view(), old(self).es@, final(self).conn.view(), final(self).es@),
            // The stream's sending part has ended (RFC 9000 §3.1), if it was open.
            crate::h3s_quits::had(old(self).es@, stream_id) ==> crate::h3s_quits::quit_at(final(self).conn.view(), stream_id),
            // RFC 9114 §8: the reset is queued and recorded with h3's code.
            code <= VARINT_MAX ==> crate::conn::conn_reset_queued(old(self).conn.view(), final(self).conn.view(), stream_id, code),
            code <= VARINT_MAX ==> crate::conn::conn_reset_recorded(old(self).conn.view(), final(self).conn.view(), stream_id, code),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), tail),
            h3s_write_ok(final(self).conn.view(), final(self).h3.view(), final(self).es@, final(self).pend.view(), tail, nw),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).h3_closed == old(self).h3_closed,
            final(self).held == old(self).held,
            final(self).emitted == old(self).emitted,
            forall|y: u64| tx_ready(old(self).conn.view(), old(self).es@, y) ==> #[trigger] tx_ready(final(self).conn.view(), final(self).es@, y),
            pq_kept_order(old(self).pend.view(), final(self).pend.view()),
            old(b).n() - final(b).n() <= 0x8_0000,
    {
        proof {
            lemma_conn_cost_values();
        }
        let ghost c0 = self.conn.view();
        let ghost v0 = self.pend.view();
        proof {
            self.conn.lemma_wf();
        }
        self.pend.remove_id(stream_id);
        proof {
            let v1 = self.pend.view();
            if pq_has(v0, stream_id) {
                let k = choose|k: int|
                    0 <= k < v0.len() && v0[k].id == stream_id && pq_swapped(v0, v1, k);
                lemma_lag_swapped(v0, v1, k);
            }
            crate::h3s_shed::lemma_queue_cut(c0, self.h3.view(), self.es@, v0, self.pend.view(), stream_id, self.goaways as nat, rest, tail, nw);
        }
        let c = h3s_wire_code(code);
        let ghost c1 = self.conn.view();
        self.conn.stream_reset(stream_id, c, Tracked(b));
        proof {
            self.conn.lemma_wf();
            crate::h3s_shed::lemma_reset_kept(
                c1, self.conn.view(), self.h3.view(), crate::h3s_why::grounds_of(self.h3.view(), self.turned@), self.es@, v0, self.pend.view(), self.emitted@, rest, tail, nw, stream_id, code, c,
            );
        }
        self.es = Ghost(h3s_es_next(c1, self.conn.view(), self.es@));
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-8
    //# Similar to stream errors, an HTTP/3 implementation can terminate a
    //# QUIC connection and communicate the reason using an error code from
    //# Section 8.1.
    /// Carries out one of h3's outputs: a write joins the pending queue (it always fits: `h3s_write_ok`, rulings
    /// H34F-R16, H34F-R17), a reset drops the stream's queued writes and resets it, the rest go to the connection or the
    /// application. `tail` is the batch still to feed, `nw` the next write among h3's outputs (kept joinable while `o`
    /// is no write).
    pub fn apply_one(
        &mut self,
        o: Output,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ex): Ghost<Option<u64>>,
        Ghost(tail): Ghost<Seq<SpecStreamEvent>>,
        Ghost(nw): Ghost<SpecOutput>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: bool)
        requires
            old(self).wf_at(rest, ex),
            // Ruling H3W-R18a: a reset is of the exempt stream (h3 resets only the stream it was fed).
            o@ is ResetStream ==> ex == Some(o@->ResetStream_stream_id),
            // A request handed out is the one its stream's bytes carry.
            h3_heads_ok(old(self).h3.view(), seq![o@]),
            h3s_batch_ok(old(self).es@, rest),
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), tail),
            h3s_write_ok(old(self).conn.view(), old(self).h3.view(), old(self).es@, old(self).pend.view(), tail, o@),
            !(o@ is StreamWrite) ==> h3s_write_ok(
                old(self).conn.view(),
                old(self).h3.view(),
                old(self).es@,
                old(self).pend.view(),
                tail,
                nw,
            ),
            // Master clause A: h3 answers a stream once.
            tx_write_ok(old(self).h3.view(), ex, o@),
            o@ is StreamWrite ==> o@->StreamWrite_data.len() > 0 && o@->StreamWrite_fin,
            o@ is StreamWrite && o@->StreamWrite_stream_id % 4 == 0 ==> tx_ready(
                old(self).conn.view(),
                old(self).es@,
                o@->StreamWrite_stream_id,
            ),
            old(app).wf(),
            old(app)@.len() < old(app).cap(),
            o is CloseConnection ==> o->CloseConnection_code <= VARINT_MAX,
            // RFC 9114 §4.1, §4.1.1: a reset has a reason in what the stream received.
            out_why(old(self).conn.view(), crate::h3s_why::grounds_of(old(self).h3.view(), old(self).turned@), o@),
            old(b).n() >= x_apply(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_out(),
            rest.len() > 0 ==> outs_kept(old(self).conn.view(), final(self).conn.view()),
            // Rule 6 (RFC 9114 §8): h3's close is the connection's, with h3's code.
            o@ matches SpecOutput::CloseConnection { code } ==> closed_with(
                old(self).conn.view(),
                final(self).conn.view(),
                true,
                code,
            ),
            // RFC 9114 §4.1.2, §8: h3's stream error is the transport's RESET_STREAM and STOP_SENDING, with h3's code.
            o@ matches SpecOutput::ResetStream { stream_id, code } ==> code <= VARINT_MAX ==> crate::conn::conn_reset_queued(
                old(self).conn.view(),
                final(self).conn.view(),
                stream_id,
                code,
            ) && crate::conn::conn_reset_recorded(old(self).conn.view(), final(self).conn.view(), stream_id, code),
            o@ matches SpecOutput::StopSending { stream_id, code } ==> code <= VARINT_MAX ==> crate::conn::conn_stop_recorded(
                old(self).conn.view(),
                final(self).conn.view(),
                stream_id,
                code,
            ),
            // Only a CloseConnection moves the lifecycle.
            !(o@ is CloseConnection) ==> final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).wf_at(rest, ex),
            ans_kept(old(self).conn.view(), old(self).es@, final(self).conn.view(), final(self).es@),
            o@ is ResetStream && crate::h3s_quits::had(old(self).es@, o@->ResetStream_stream_id) ==> crate::h3s_quits::quit_at(
                final(self).conn.view(),
                o@->ResetStream_stream_id,
            ),
            final(self).heard@ == old(self).heard@,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), tail),
            !(o@ is StreamWrite) ==> h3s_write_ok(
                final(self).conn.view(),
                final(self).h3.view(),
                final(self).es@,
                final(self).pend.view(),
                tail,
                nw,
            ),
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 1,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).h3_closed == old(self).h3_closed,
            r == (o is CloseConnection),
            r ==> !(final(self).conn.view().v_phase_spec() is Open),
            final(self).emitted@ == em_put(old(self).emitted@, o@),
            forall|y: u64| tx_ready(old(self).conn.view(), old(self).es@, y) ==> #[trigger] tx_ready(final(self).conn.view(), final(self).es@, y),
            pq_kept_order(old(self).pend.view(), final(self).pend.view()),
            // C34 (ruling COORD-R6): a request h3 tracks (h3 open) is held; no head leaves.
            forall|y: u64| #[trigger] held_view(old(self).held).contains_key(y) ==> held_view(final(self).held).contains_key(y),
            o@ is Request && !old(self).h3.view().v_closed() && old(self).h3.view().v_req_answerable(o@->Request_stream_id)
                ==> held_view(final(self).held).contains_key(o@->Request_stream_id),
            old(b).n() - final(b).n() <= x_apply(),
    {
        proof {
            lemma_order_refl(self.pend.view());
        }
        proof {
            lemma_conn_cost_values();
            lemma_pump_kept_refl(self.conn.view());
            lemma_ans_refl(self.conn.view(), self.es@);
            lemma_outs_kept_refl(self.conn.view());
            lemma_link_ended(self.conn.view(), self.h3.view(), self.es@, rest);
        }
        tick(Tracked(b), A_STEP);
        let ghost c0 = self.conn.view();
        let ghost ov = o@;
        match o {
            Output::StreamWrite { stream_id, data, fin } => {
                proof {
                    lemma_write_push(c0, self.h3.view(), self.es@, self.pend.view(), tail, ov, self.goaways as nat);
                }
                let ghost v0 = self.pend.view();
                self.pend.push_new(PEntry { id: stream_id, data, off: 0, fin });
                proof {
                    lemma_order_push(v0, self.pend.view().last());
                    lemma_lag_push(v0, self.pend.view().last());
                    assert(v0.push(self.pend.view().last()) =~= self.pend.view());
                    lemma_ra_push(c0, self.h3.view(), self.es@, v0, self.pend.view().last(), rest, ex);
                    assert(self.pend.view().last() == h3s_out_entry(ov));
                    lemma_tx_push(c0, self.h3.view(), self.es@, v0, self.emitted@, ov, rest, ex);
                }
                self.emitted = Ghost(em_put(self.emitted@, ov));
            },
            Output::ResetStream { stream_id, code } => {
                self.reset_with(stream_id, code, Ghost(rest), Ghost(ex), Ghost(tail), Ghost(nw), Tracked(b));
            },
            Output::StopSending { stream_id, code } => {
                let c = h3s_wire_code(code);
                self.conn.stream_stop_sending(stream_id, c, Tracked(b));
                proof {
                    self.conn.lemma_wf();
                    lemma_rx_step_of_stop(c0, self.conn.view(), stream_id);
                    lemma_why_stopped(c0, self.conn.view(), crate::h3s_why::grounds_of(self.h3.view(), self.turned@), stream_id, c);
                    lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
                    lemma_write_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), tail, nw);
                    lemma_pump_kept_stop(c0, self.conn.view(), stream_id, c);
                    lemma_batch_step(c0, self.conn.view(), self.h3.view(), self.es@, rest);
                    lemma_tx_ready_step(c0, self.conn.view(), self.h3.view(), self.es@);
                }
                self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
            },
            Output::CloseConnection { code } => {
                self.close_with(code, Ghost(rest), Ghost(ex), Ghost(tail), Ghost(nw), Tracked(b));
                return true;
            },
            Output::Request { stream_id, head } => {
                // C34 (ruling COORD-R6): the head is held for `next_request` while h3 lets it be answered (else it
                // drops).
                proof {
                    self.h3.lemma_wf();
                    h3::api::lemma_h3_cost_values();
                    lemma_log2_mem(self.h3.mem_len());
                    assert(x_h3_call(self.h3.mem_len()) <= 0x5A00);
                    lemma_held_values();
                    lemma_held_max(self.held);
                }
                if !self.h3_closed && self.h3.answerable(stream_id, Tracked(b)) {
                    proof {
                        let h = self.h3.view();
                        reveal(h3s_held_at);
                        assert(h.v_req_known(stream_id));
                        assert(stream_id % 4 == 0) by {
                            assert(h3_inv(h));
                        }
                        assert forall|k: u64| #[trigger] held_view(self.held).contains_key(k) implies h.rstate.dom().contains(k) by {
                            assert(h.v_req_answerable(k));
                        }
                        lemma_held_room(self.held, h.rstate.dom(), stream_id);
                    }
                    let ghost hv0 = held_view(self.held);
                    proof {
                        Budget::ask(b, HELD_BOX as nat);
                        lemma_asks();
                        if sized() {
                            lemma_sized();
                        }
                    }
                    held_put(&mut self.held, stream_id, Box::new(head), Tracked(b));
                    proof {
                        reveal(h3s_held_at);
                        assert(held_view(self.held) == hv0.insert(stream_id, head@));
                        assert(seq![ov][0] is Request);
                    }
                } else {
                    head.discard(Tracked(b));
                }
            },
            Output::RequestBody { stream_id, data } => {
                app.push(AppEvent::H3(Output::RequestBody { stream_id, data }));
            },
            Output::RequestEnd { stream_id, trailers } => {
                app.push(AppEvent::H3(Output::RequestEnd { stream_id, trailers }));
            },
        }
        false
    }

    /// Carries out h3's outputs, in order; whether one of them was the CloseConnection. At most one is a write, and it
    /// may join the queue (`h3s_outs_ok`). `outs` drops here; `x_feed` pays its slots and its free (`feed_*`), since this
    /// bound is nothing for an empty list.
    #[verifier::spinoff_prover]
    pub fn apply_outs(
        &mut self,
        outs: CapVec<Output>,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ex): Ghost<Option<u64>>,
        Ghost(tail): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (closed: bool)
        requires
            old(self).wf_at(rest, ex),
            ex is Some,
            rest.len() > 0,
            h3_resets_only(outs_view(outs@), ex->0),
            h3_heads_ok(old(self).h3.view(), outs_view(outs@)),
            h3s_batch_ok(old(self).es@, rest),
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), tail),
            h3s_outs_ok(old(self).conn.view(), old(self).h3.view(), old(self).es@, old(self).pend.view(), tail, outs_view(outs@), 0),
            forall|i: int| 0 <= i < outs@.len() ==> tx_write_ok(old(self).h3.view(), ex, #[trigger] outs_view(outs@)[i]),
            writes_say(outs_view(outs@)),
            h3_written(outs_view(outs@), ex->0) && ex->0 % 4 == 0 ==> tx_ready(old(self).conn.view(), old(self).es@, ex->0),
            outs.wf(),
            outs@.len() <= MAX_OUTS,
            h3_close_codes_ok(outs_view(outs@)),
            old(app).wf(),
            old(app)@.len() + outs@.len() <= old(app).cap(),
            // RFC 9114 §4.1, §4.1.1: each reset has a reason in what the stream received.
            outs_why(old(self).conn.view(), crate::h3s_why::grounds_of(old(self).h3.view(), old(self).turned@), outs_view(outs@)),
            old(b).n() >= outs@.len() * x_apply(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_outs(),
            // Rule 6 (RFC 9114 §8): the CloseConnection that ends the outputs closes with its code; without one the
            // lifecycle stays.
            outs_close_last(outs_view(outs@)) ==> h3s_outs_conn(
                old(self).conn.view(),
                final(self).conn.view(),
                outs_view(outs@),
            ),
            final(self).wf_at(rest, ex),
            ans_kept(old(self).conn.view(), old(self).es@, final(self).conn.view(), final(self).es@),
            // A stream the outputs reset, which delivered something, has its sending part ended.
            h3_resets(outs_view(outs@), ex->0) && crate::h3s_quits::had(old(self).es@, ex->0) ==> crate::h3s_quits::quit_at(final(self).conn.view(), ex->0),
            final(self).emitted@.to == emitted_after(old(self).emitted@.to, outs_view(outs@)),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == old(self).heard@,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), tail),
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + outs@.len(),
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            final(self).h3.view() == old(self).h3.view(),
            final(self).started == old(self).started,
            final(self).turned@ == old(self).turned@,
            final(self).h3_closed == old(self).h3_closed,
            closed == exists|i: int| 0 <= i < outs@.len() && #[trigger] outs@[i] is CloseConnection,
            closed ==> !(final(self).conn.view().v_phase_spec() is Open),
            h3s_em_step(old(self).emitted@.to, outs_view(outs@), final(self).emitted@.to),
            outs@.len() == 0 ==> final(self).conn.view() == old(self).conn.view() && final(self).es@ == old(self).es@
                && final(self).pend.view() == old(self).pend.view() && final(self).emitted@ == old(self).emitted@,
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            // C34 (ruling COORD-R6): every request among the outputs that h3 tracks (h3 open) is held; no head leaves.
            forall|y: u64| #[trigger] held_view(old(self).held).contains_key(y) ==> held_view(final(self).held).contains_key(y),
            forall|j: int|
                0 <= j < outs@.len() && #[trigger] outs_view(outs@)[j] is Request && !old(self).h3.view().v_closed()
                    && old(self).h3.view().v_req_answerable(outs_view(outs@)[j]->Request_stream_id) ==> held_view(
                    final(self).held,
                ).contains_key(outs_view(outs@)[j]->Request_stream_id),
            old(b).n() - final(b).n() <= outs@.len() * x_apply(),
    {
        let ghost s = outs@;
        let ghost mut path = seq![self.pend.view()];
        let ghost sv = outs_view(s);
        let ghost a0 = app@;
        let mut outs = outs;
        let n = outs.len();
        let mut k: usize = 0;
        let mut closed = false;
        proof {
            lemma_pump_kept_refl(self.conn.view());
            lemma_ans_refl(self.conn.view(), self.es@);
            assert(sv.take(0) =~= Seq::<SpecOutput>::empty());
            lemma_emitted_none(self.emitted@.to, sv.take(0));
            assert(x_apply() == 0x8_0200);
            assert(sv.take(0) =~= Seq::<SpecOutput>::empty());
            lemma_em_none(self.emitted@.to);
        }
        while k < n
            invariant
                sized() && C::capped() ==> b.asked() <= old(b).asked() + k * m_h3s_out(),
                n == s.len(),
                sv == outs_view(s),
                k <= n,
                outs.wf(),
                outs@.len() == s.len(),
                forall|m: int| k <= m < s.len() ==> #[trigger] outs@[m] == s[m],
                h3_close_codes_ok(outs_view(s)),
                self.wf_at(rest, ex),
                ans_kept(old(self).conn.view(), old(self).es@, self.conn.view(), self.es@),
                crate::h3s_quits::had(old(self).es@, ex->0) ==> crate::h3s_quits::had(self.es@, ex->0),
                crate::h3s_quits::had(old(self).es@, ex->0) && h3_resets(sv.take(k as int), ex->0) ==> crate::h3s_quits::quit_at(self.conn.view(), ex->0),
                self.heard@ == old(self).heard@,
                ex is Some,
                rest.len() > 0,
                h3_resets_only(sv, ex->0),
                h3_heads_ok(self.h3.view(), sv),
                outs_why(self.conn.view(), crate::h3s_why::grounds_of(self.h3.view(), self.turned@), sv),
                h3s_batch_ok(self.es@, rest),
                h3s_batch_pend(self.h3.view(), self.pend.view(), tail),
                h3s_outs_ok(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), tail, sv, k as int),
                forall|i: int| 0 <= i < sv.len() ==> tx_write_ok(self.h3.view(), ex, #[trigger] sv[i]),
                writes_say(sv),
                h3_written(sv, ex->0) && ex->0 % 4 == 0 ==> tx_ready(self.conn.view(), self.es@, ex->0),
                app.wf(),
                app.cap() == old(app).cap(),
                app@.len() + (n - k) <= app.cap(),
                app@.len() <= old(app)@.len() + k,
                app_grew(a0, app@),
                pump_kept(self.conn.view(), old(self).conn.view()),
                self.conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
                self.h3.view() == old(self).h3.view(),
                self.started == old(self).started,
                self.turned@ == old(self).turned@,
                self.h3_closed == old(self).h3_closed,
                closed == exists|i: int| 0 <= i < k && #[trigger] s[i] is CloseConnection,
                closed ==> !(self.conn.view().v_phase_spec() is Open),
                h3s_em_step(old(self).emitted@.to, sv.take(k as int), self.emitted@.to),
                self.emitted@.parts == old(self).emitted@.parts,
                (forall|i: int| 0 <= i < k ==> !(#[trigger] sv[i] is CloseConnection)) ==> self.conn.view().lc
                    == old(self).conn.view().lc,
                k == n && outs_close_last(sv) ==> h3s_outs_conn(old(self).conn.view(), self.conn.view(), sv),
                n == 0 ==> self.conn.view() == old(self).conn.view() && self.es@ == old(self).es@ && self.pend.view()
                    == old(self).pend.view(),
                n == 0 ==> self.emitted@ == old(self).emitted@,
                pq_path(old(self).pend.view(), self.pend.view(), path),
                forall|y: u64| #[trigger] held_view(old(self).held).contains_key(y) ==> held_view(self.held).contains_key(y),
                forall|j: int|
                    0 <= j < k && #[trigger] sv[j] is Request && !old(self).h3.view().v_closed()
                        && old(self).h3.view().v_req_answerable(sv[j]->Request_stream_id) ==> held_view(self.held).contains_key(
                        sv[j]->Request_stream_id,
                    ),
                n <= MAX_OUTS,
                b.n() >= (n - k) * 0x8_0200,
                old(b).n() - b.n() <= k * 0x8_0200,
                old(b).n() >= n * 0x8_0200,
            decreases n - k,
        {
            let o = outs.replace(k, Output::CloseConnection { code: 0 });
            let ghost a1 = app@;
            let ghost c0 = self.conn.view();
            let ghost es0 = self.es@;
            let ghost p0 = self.pend.view();
            let ghost nw = h3s_next_write(sv, k as int);
            let ghost hv0 = held_view(self.held);
            proof {
                lemma_em_next(old(self).emitted@.to, sv, k as int, self.emitted@.to);
                assert(o == s[k as int]);
                assert(sv[k as int] == o@);
                assert(out_why(c0, crate::h3s_why::grounds_of(self.h3.view(), self.turned@), o@)) by {
                    reveal(outs_why);
                }
                assert(o is CloseConnection ==> o->CloseConnection_code <= VARINT_MAX);
                lemma_outs_at(c0, self.h3.view(), es0, p0, tail, sv, k as int);
                assert(sv[k as int] is ResetStream ==> sv[k as int]->ResetStream_stream_id == ex->0);
                assert(h3_heads_ok(self.h3.view(), seq![o@])) by {
                    assert(seq![o@][0] == sv[k as int]);
                }
            }
            let r = self.apply_one(o, app, Ghost(rest), Ghost(ex), Ghost(tail), Ghost(nw), Tracked(b));
            proof {
                assert(outs_why(self.conn.view(), crate::h3s_why::grounds_of(self.h3.view(), self.turned@), sv)) by {
                    reveal(outs_kept);
                }
                lemma_outs_next(c0, self.h3.view(), es0, p0, self.conn.view(), self.es@, self.pend.view(), tail, sv, k as int);
                lemma_pump_kept_trans(self.conn.view(), c0, old(self).conn.view());
                if forall|i: int| 0 <= i < k ==> !(#[trigger] sv[i] is CloseConnection) {
                    lemma_lc_same(old(self).conn.view(), c0);
                }
                lemma_ans_trans(old(self).conn.view(), old(self).es@, c0, es0, self.conn.view(), self.es@);
                if crate::h3s_quits::had(es0, ex->0) {
                    crate::h3s_quits::lemma_quit_kept(c0, es0, self.conn.view(), self.es@, ex->0);
                    lemma_resets_take(sv, k as int, ex->0);
                }
                lemma_pump_kept_ensures(self.conn.view(), c0);
                lemma_app_trans(a0, a1, app@);
                lemma_path_one(p0, self.pend.view());
                lemma_path_cat(old(self).pend.view(), p0, self.pend.view(), path, seq![p0, self.pend.view()]);
                path = path + seq![p0, self.pend.view()].skip(1);
            }
            proof {
                assert forall|j: int|
                    0 <= j < k + 1 && #[trigger] sv[j] is Request && !old(self).h3.view().v_closed()
                        && old(self).h3.view().v_req_answerable(sv[j]->Request_stream_id) implies held_view(self.held).contains_key(
                        sv[j]->Request_stream_id,
                    ) by {
                    if j < k {
                        assert(hv0.contains_key(sv[j]->Request_stream_id));
                    }
                }
            }
            if r {
                closed = true;
            }
            proof {
                lemma_asks_step(k as nat, m_h3s_out(), 6);
            }
            k = k + 1;
        }
        proof {
            assert(pq_path(old(self).pend.view(), self.pend.view(), path));
            assert(sv.take(n as int) =~= sv);
            let e1 = emitted_after(old(self).emitted@.to, sv);
            assert forall|j: u64| #[trigger] (self.emitted@.to)(j) == e1(j) by {}
            assert(self.emitted@.to =~= e1);
        }
        proof {
            lemma_asks_step(k as nat, m_h3s_out(), 6);
        }
        closed
    }
}

/// The tree-height term is small for any state the glue holds.
pub proof fn lemma_log2_le(n: nat, k: nat)
    requires
        n < vstd::arithmetic::power2::pow2(k),
    ensures
        cost_log2(n) <= k,
    decreases k,
{
    if k == 0 {
        vstd::arithmetic::power2::lemma2_to64();
        assert(n == 0);
    } else if n > 1 {
        vstd::arithmetic::power2::lemma_pow2_unfold(k);
        lemma_log2_le(n / 2, (k - 1) as nat);
    }
}

pub proof fn lemma_log2_mem(n: nat)
    requires
        n <= 0x104_0000,
    ensures
        cost_log2(n) <= 25,
{
    vstd::arithmetic::power2::lemma2_to64();
    lemma_log2_le(n, 25);
}

/// The load one event puts on the pump: a data event its bytes and one, any other event one.
pub open spec fn ev_load(e: SpecStreamEvent) -> nat {
    match e {
        SpecStreamEvent::Data { data, .. } => data.len() + 1,
        _ => 1nat,
    }
}

/// `feed_event`'s bound: h3's call, the application of at most `MAX_OUTS` outputs and their list's drop, a byte of the
/// event at most `c_h3s_byte`.
pub open spec fn x_feed(l: nat) -> nat {
    0x1_0000 * l + 0x40_0000
}

/// `feed_all`'s step in bytes: event `k`'s share of the batch's.
proof fn lemma_fed_asks(rest: Seq<SpecStreamEvent>, k: int)
    requires
        0 <= k < rest.len(),
    ensures
        (k + 1) * m_h3s_event() + 16 * h3s_events_load(rest.take(k + 1)) == k * m_h3s_event() + 16 * h3s_events_load(rest.take(k))
            + m_h3s_fed(ev_load(rest[k])) + m_c_small(),
{
    let t = rest.take(k + 1);
    assert(t.drop_last() =~= rest.take(k));
    assert(t.last() == rest[k]);
    lemma_asks_step(k as nat, m_h3s_event(), 0);
}

pub open spec fn outs_have_close(o: Seq<Output>) -> bool {
    exists|i: int| 0 <= i < o.len() && #[trigger] o[i] is CloseConnection
}

/// h3's call on an open connection that closed it ended with its CloseConnection, and only then.
pub proof fn lemma_closed_iff(h0: SpecH3, h1: SpecH3, o1: Seq<Output>)
    requires
        !h0.v_closed(),
        h3::api_spec::h3_vocab::v_step(h0, h1, Seq::empty(), o1),
    ensures
        h1.v_closed() == outs_have_close(o1),
{
    assert(o1.skip(0) =~= o1);
    assert(added(Seq::<Output>::empty(), o1) =~= outs_view(o1));
    if h1.v_closed() {
        let a = outs_view(o1);
        assert(a.len() > 0 && a.last() is CloseConnection);
        let i = a.len() - 1;
        assert(o1[i] is CloseConnection);
    } else {
        assert forall|i: int| 0 <= i < o1.len() implies !(#[trigger] o1[i] is CloseConnection) by {
            assert(outs_view(o1)[i] == o1[i]@);
        }
    }
}

/// Room for the bytes of a Data event at h3 (`lemma_g1_room`, `lemma_feed_room`).
proof fn lemma_data_room(s: crate::streams::Streams, h: SpecH3, e: SpecStreamEvent)
    requires
        s.wf(),
        h3_inv(h),
        !h.v_closed(),
        h3s_g1_core(h, Some(s)),
        h3s_held_one(s, e),
        e is Data,
    ensures
        h3s_in_room(s, h),
        e->Data_id % 4 == 0 && !h.v_req_known(e->Data_id) ==> h.v_req_count() < h3::limits::H3_MAX_PEER_STREAMS,
        e->Data_id % 4 == 2 && !h.v_uni_known(e->Data_id) ==> h.v_uni_count() < h3::limits::H3_MAX_PEER_UNI,
{
    lemma_g1_room(s, h);
    lemma_feed_room(s, h, e);
}

/// `v_one_call`, from h3's own ensures for each event kind (one event, the call's outputs).
pub proof fn lemma_one_call_data(h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3::api::h3_writes_new(h0, h1, outs_view(o1)),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
    ensures
        v_one_call(h0, h1, SpecStreamEvent::Data { id, data, fin }, Seq::empty(), o1),
{
    reveal(h3s_let_go);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
}

pub proof fn lemma_one_call_reset(h0: SpecH3, h1: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3::api::h3_writes_new(h0, h1, outs_view(o1)),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
    ensures
        v_one_call(h0, h1, SpecStreamEvent::Reset { id, code }, Seq::empty(), o1),
{
    reveal(h3s_let_go);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
}

pub proof fn lemma_one_call_stop(h0: SpecH3, h1: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3::api::h3_writes_new(h0, h1, outs_view(o1)),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
    ensures
        v_one_call(h0, h1, SpecStreamEvent::StopSending { id, code }, Seq::empty(), o1),
{
    reveal(h3s_let_go);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
}

/// A skipped call (h3 closed, or a STOP_SENDING h3 has no state for) meets `v_one_call` with h3 unchanged.
pub proof fn lemma_one_call_skip(h: SpecH3, e: SpecStreamEvent)
    requires
        h.v_closed() || (e is StopSending && (e->StopSending_id % 4 == 1 || e->StopSending_id % 4 == 2)
            && h3_inv(h)),
    ensures
        v_one_call(h, h, e, Seq::empty(), Seq::empty()),
{
    reveal(h3s_let_go);
    assert(Seq::<Output>::empty().skip(0) =~= Seq::<Output>::empty());
    assert(added(Seq::<Output>::empty(), Seq::<Output>::empty()) =~= Seq::<h3::conn::SpecOutput>::empty());
    assert(Seq::<Output>::empty().take(0) =~= Seq::<Output>::empty());
    assert(h.v_ctrl_bytes() + h3::conn::writes_on(Seq::<h3::conn::SpecOutput>::empty(), 3) =~= h.v_ctrl_bytes());
    assert(h.v_goaways().take(h.v_goaways().len() as int) =~= h.v_goaways());
    if e is StopSending && !h.v_closed() {
        let id = e->StopSending_id;
        assert(h.v_req_known(id) ==> id % 4 == 0);
        assert(!h.v_req_known(id));
        assert(!h.v_req_respondable(id));
    }
}

/// A fed event's outputs carried out: the stream they reset, if any, is one our sending part of ended.
proof fn lemma_quits_applied(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es0: Option<crate::streams::Streams>,
    es1: Option<crate::streams::Streams>,
    p: Seq<SpecPending>,
    rest: Seq<SpecStreamEvent>,
    em: Emitted,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    o: Seq<SpecOutput>,
)
    requires
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        h3s_batch_ok(es0, rest),
        ans_kept(c0, es0, c1, es1),
        ans_ok(c0, h, es0, rest.skip(1), em.to, hd),
        crate::h3s_quits::quits_ok(c0, h, es0, rest.skip(1), em.to, hd, Some(id)),
        !h3_resets(o, id) ==> crate::h3s_quits::quits_ok(c0, h, es0, rest.skip(1), em.to, hd, None),
        h3s_tx_all(c1, h, es1, p, em, rest, Some(id)),
        h3_resets(o, id) && crate::h3s_quits::had(es0, id) ==> crate::h3s_quits::quit_at(c1, id),
    ensures
        crate::h3s_quits::quits_ok(c1, h, es1, rest.skip(1), em.to, hd, None),
{
    assert(es0 is Some);
    if h3_resets(o, id) {
        let s = es0->0;
        assert(h3s_suf_one(s, rest, id));
        lemma_rx_of_nonempty(rest, 0, id);
        assert(crate::h3s_quits::had(es0, id));
        crate::h3s_quits::lemma_quits_keep(c0, es0, c1, es1, h, rest.skip(1), em.to, hd, Some(id));
        crate::h3s_quits::lemma_quits_done(c1, h, es1, p, rest.skip(1), em, hd, rest, Some(id), id);
    } else {
        crate::h3s_quits::lemma_quits_keep(c0, es0, c1, es1, h, rest.skip(1), em.to, hd, None);
    }
}

/// Whether one of the outputs is the CloseConnection.
pub fn has_close(outs: &CapVec<Output>) -> (r: bool)
    requires
        outs.wf(),
    ensures
        r == outs_have_close(outs@),
{
    let n = outs.len();
    let mut k: usize = 0;
    while k < n
        invariant
            outs.wf(),
            n == outs@.len(),
            k <= n,
            forall|i: int| 0 <= i < k ==> !(#[trigger] outs@[i] is CloseConnection),
        decreases n - k,
    {
        if let Output::CloseConnection { .. } = outs.index(k) {
            return true;
        }
        k += 1;
    }
    false
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// One held event to its h3 method, then the outputs: the call meets `v_one_call`. h3 is not called once it has
    /// closed, nor for a STOP_SENDING on a stream it has no state for (a skipped call meets `v_one_call` too).
    pub fn feed_event(
        &mut self,
        e: StreamEvent,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_at(rest, None),
            old(self).ans_at(rest),
            old(self).started,
            old(app).wf(),
            old(app)@.len() + 7 <= old(app).cap(),
            rest.len() > 0,
            rest[0] == e@,
            h3s_batch_ok(old(self).es@, rest),
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rest),
            h3s_batch_fin(old(self).h3.view(), rest),
            old(b).n() >= x_feed(ev_load(e@)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_fed(ev_load(e@)),
            // S3: h3's call and its outputs carried out; an error h3 reports closes with its code.
            h3s_fed_one(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                old(self).conn.view(),
                final(self).conn.view(),
            ),
            // Ruling H3W-R18a: the fed event's stream is the one release owed (`release_fed`); after a STOP_SENDING h3
            // did not drop a request stream at, none is.
            final(self).wf_at(rest, Some(h3s_ev_id(e@))),
            // What h3 wrote on its own is the answer the stream's bytes ask for.
            final(self).ans_at(rest.skip(1)),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == heard_after(old(self).heard@, e@),
            h3s_cut(old(self).h3.view(), old(self).heard@, seq![e@], final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            // C34: no request lost once the call's outputs are applied (`release_fed` then owes no exemption).
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            e@ is StopSending && !(e@->StopSending_id % 4 == 0 && !old(self).h3.view().v_closed()
                && old(self).h3.view().v_req_known(e@->StopSending_id)) ==> final(self).wf_at(rest, None),
            // Master clause A: a stream fed without FIN stays h3's.
            (e@ is Data && !e@->Data_fin && e@->Data_id % 4 == 0) ==> final(self).h3.view().v_closed() || final(self).h3.view().v_req_known(
                e@->Data_id,
            ),
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), rest.skip(1)),
            h3s_batch_fin(final(self).h3.view(), rest.skip(1)),
            // Ruling H34F-R18: a STOP_SENDING at which h3 drops a request stream finds it drained.
            e@ is StopSending && e@->StopSending_id % 4 == 0 && old(self).h3.view().v_req_known(e@->StopSending_id)
                && !final(self).h3.view().v_req_known(e@->StopSending_id) && !final(self).h3.view().v_closed()
                ==> h3s_drained(final(self).conn.view(), final(self).es@, e@->StopSending_id) && rx_of(
                rest.skip(1),
                e@->StopSending_id,
            ).len() == 0,
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                o0,
                o1,
            ) && h3s_em_step(old(self).emitted@.to, added(o0, o1), final(self).emitted@.to),
            // h3 closes only with the connection.
            final(self).h3.view().v_closed() ==> old(self).h3.view().v_closed() || !(final(self).conn.view().v_phase_spec() is Open),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feed(ev_load(e@)),
    {
        match e {
            StreamEvent::Data { .. } => self.feed_data(e, app, Ghost(rest), Tracked(b)),
            StreamEvent::Reset { .. } => self.feed_reset(e, app, Ghost(rest), Tracked(b)),
            StreamEvent::StopSending { .. } => self.feed_stop(e, app, Ghost(rest), Tracked(b)),
        }
    }

    /// `feed_event` on a Data event (split for rlimit).
    #[verifier::spinoff_prover]
    fn feed_data(
        &mut self,
        e: StreamEvent,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            e@ is Data,
            old(self).wf_at(rest, None),
            old(self).ans_at(rest),
            old(self).started,
            old(app).wf(),
            old(app)@.len() + 7 <= old(app).cap(),
            rest.len() > 0,
            rest[0] == e@,
            h3s_batch_ok(old(self).es@, rest),
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rest),
            h3s_batch_fin(old(self).h3.view(), rest),
            old(b).n() >= x_feed(ev_load(e@)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_fed(ev_load(e@)),
            // S3: h3's call and its outputs carried out; an error h3 reports closes with its code.
            h3s_fed_one(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                old(self).conn.view(),
                final(self).conn.view(),
            ),
            // Ruling H3W-R18a: the fed event's stream is the one release owed (`release_fed`); after a STOP_SENDING h3
            // did not drop a request stream at, none is.
            final(self).wf_at(rest, Some(h3s_ev_id(e@))),
            // What h3 wrote on its own is the answer the stream's bytes ask for.
            final(self).ans_at(rest.skip(1)),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == heard_after(old(self).heard@, e@),
            h3s_cut(old(self).h3.view(), old(self).heard@, seq![e@], final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            // C34: no request lost once the call's outputs are applied (`release_fed` then owes no exemption).
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            e@ is StopSending && !(e@->StopSending_id % 4 == 0 && !old(self).h3.view().v_closed()
                && old(self).h3.view().v_req_known(e@->StopSending_id)) ==> final(self).wf_at(rest, None),
            // Master clause A: a stream fed without FIN stays h3's.
            (e@ is Data && !e@->Data_fin && e@->Data_id % 4 == 0) ==> final(self).h3.view().v_closed() || final(self).h3.view().v_req_known(
                e@->Data_id,
            ),
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), rest.skip(1)),
            h3s_batch_fin(final(self).h3.view(), rest.skip(1)),
            // Ruling H34F-R18: a STOP_SENDING at which h3 drops a request stream finds it drained.
            e@ is StopSending && e@->StopSending_id % 4 == 0 && old(self).h3.view().v_req_known(e@->StopSending_id)
                && !final(self).h3.view().v_req_known(e@->StopSending_id) && !final(self).h3.view().v_closed()
                ==> h3s_drained(final(self).conn.view(), final(self).es@, e@->StopSending_id) && rx_of(
                rest.skip(1),
                e@->StopSending_id,
            ).len() == 0,
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                o0,
                o1,
            ) && h3s_em_step(old(self).emitted@.to, added(o0, o1), final(self).emitted@.to),
            // h3 closes only with the connection.
            final(self).h3.view().v_closed() ==> old(self).h3.view().v_closed() || !(final(self).conn.view().v_phase_spec() is Open),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feed(ev_load(e@)),
    {
        let ghost h0 = self.h3.view();
        let ghost es0 = self.es@;
        let ghost cf = self.conn.view();
        let ghost pf = self.pend.view();
        let ghost em0 = self.emitted@.to;
        let ghost hd0 = self.heard@;
        proof {
            lemma_asks();
            lemma_path_refl(pf);
            lemma_ra_ex(cf, h0, es0, pf, rest, h3s_ev_id(e@));
            lemma_held_ex(h0, held_view(self.held), h3s_ev_id(e@));
        }
        let ghost ev = e@;
        let ghost a0 = app@;
        let ghost b0 = b.n();
        let ghost b_pre_entry = b0;
        proof {
            lemma_pump_kept_refl(self.conn.view());
            lemma_app_trans(a0, a0, a0);
            self.h3.lemma_wf();
            assert(h3s_held_one(es0->0, ev));
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            assert(x_apply() == 0x8_0200);
        }
        match e {
            StreamEvent::Data { id, data, fin } => {
                if self.h3_closed {
                    proof {
                        lemma_one_call_skip(h0, ev);
                        h3::api_spec::h3_codes::lemma_added_empty(Seq::<Output>::empty());
                        lemma_em_none(self.emitted@.to);
                        lemma_fed_skip(h0, ev, cf);
                        lemma_feed_skip(h0, pf, rest);
                        lemma_fin_skip(h0, rest);
                        lemma_ans_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_quits::lemma_quits_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_unsaid::lemma_unsaid_heard(h0, em0, hd0, heard_after(hd0, ev), self.turned@.rejected);
                        lemma_cut_skip(h0, hd0, ev, cf);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                } else {
                    proof {
                        assert(h3s_g1_core(h0, es0));
                        lemma_data_room(es0->0, h0, ev);
                    }
                    let ghost b_pre = b.n();
                    let ghost n_pre = self.h3.mem_len();
                    proof {
                        assert(b_pre == b0);
                        self.h3.lemma_wf();
                        lemma_feed_h3_bound(n_pre, data@.len());
                    }
                    let outs = self.h3.on_stream_data(id, data.as_slice(), fin, Tracked(b));
                    let ghost h1 = self.h3.view();
                    proof {
                        self.h3.lemma_wf();
                        lemma_one_call_data(h0, h1, id, data@, fin, outs@);
                        lemma_closed_iff(h0, h1, outs@);
                        lemma_feed_data(cf, h0, h1, es0, pf, rest, id, data@, fin, outs@);
                        lemma_fin_feed_data(cf, h0, h1, es0, rest, id, data@, fin, outs@);
                        lemma_g1_after(h0, h1, es0, ev);
                        lemma_hh_data(h0, h1, id, data@, fin, outs@);
                        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), outs@);
                        lemma_ra_frame(cf, h0, h1, es0, pf, rest, id);
                        lemma_rx_data(cf, h0, h1, es0, rest, id, data@, fin, outs@);
                        lemma_why_data(cf, h0, h1, es0, rest, id, data@, fin, outs@, self.turned@);
                        assert(crate::conn::conn_peer_inv(cf)) by { self.conn.lemma_wf() }
                        crate::h3s_unsaid::lemma_turned_more(self.turned@, outs_view(outs@), id);
                        crate::h3s_why::lemma_why_told(cf, h0, h1, id, data@, fin, outs@, self.turned@, crate::h3s_unsaid::turned_next(self.turned@, outs_view(outs@), id));
                        lemma_spoken_data(h0, h1, id, data@, fin, outs@);
                        if id % 4 == 0 {
                            lemma_own_says(h0, h1, id, data@, fin, outs@);
                        }
                        lemma_tx_feed(cf, h0, h1, es0, pf, self.emitted@, rest, id, outs_view(outs@));
                        if id % 4 == 0 && !fin && !h1.v_closed() && !h1.v_req_known(id) {
                            lemma_batch_head(es0, rest, id);
                            assert(false);
                        }
                    }
                    let cl = has_close(&outs);
                    self.h3_closed = cl;
                    // C34: the held heads stay within h3's streams.
                    let ghost hv0 = held_view(self.held);
                    let ghost b_s = b.n();
                    proof {
                        assert(v_frame(h0, h1, Some(id)));
                        lemma_held_values();
                        lemma_feed_h3_bound(self.h3.mem_len(), 0);
                    }
                    self.held_sync(id, Tracked(b));
                    // `outs` drops at the end of `apply_outs`: its slots visited and its buffer freed (`cap() + 1`, ruling 13).
                    assert(outs.cap() == MAX_OUTS);
                    tick(Tracked(b), MAX_OUTS as u64 + 1);
                    proof {
                        lemma_held_call(h0, h1, hv0, held_view(self.held), id);
                    }
                    let ghost ov = outs_view(outs@);
                    let ghost os = outs@;
                    let ghost hv1 = held_view(self.held);
                    let ghost b_mid = b.n();
                    let ghost kk = outs@.len();
                    proof {
                        assert(b_pre - b_s <= x_h3_stream_data(data@.len() as nat, n_pre));
                        assert(b_s - b_mid <= 0x8000 + MAX_OUTS + 1);
                        assert(ev_load(ev) == data@.len() + 1);
                        lemma_feed_arith1(ev_load(ev), b_pre_entry, b_mid, (0x100 * ev_load(ev) + 0xE000), kk);
                    }
                    proof {
                        lemma_ans_begun(cf, h0, es0, rest, em0, hd0, id, data@, fin);
                        lemma_ans_uni(cf, h0, es0, rest, em0, hd0);
                        lemma_ans_data(cf, h0, h1, es0, rest, em0, hd0, id, data@, fin, os);
                        crate::h3s_quits::lemma_quits_data(cf, h0, h1, es0, rest, em0, hd0, id, data@, fin, os);
                        crate::h3s_unsaid::lemma_unsaid_data(cf, h0, h1, es0, rest, em0, hd0, id, data@, fin, os, self.turned@);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                    self.turned = Ghost(crate::h3s_unsaid::turned_next(self.turned@, ov, id));
                    let _ = self.apply_outs(outs, app, Ghost(rest), Ghost(Some(id)), Ghost(rest.skip(1)), Tracked(b));
                    proof {
                        lemma_ans_keep(cf, es0, self.conn.view(), self.es@, h1, rest.skip(1), self.emitted@.to, self.heard@);
                        lemma_quits_applied(cf, self.conn.view(), h1, es0, self.es@, self.pend.view(), rest, self.emitted@, self.heard@, id, ov);
                    }
                    proof {
                        h3::api_spec::h3_codes::lemma_added_empty(os);
                        lemma_an_data(h0, h1, id, data@, fin, os);
                        lemma_fed_data(h0, h1, id, data@, fin, os, cf, self.conn.view());
                        lemma_cut_data(h0, hd0, id, data@, fin, h1, os, cf, self.conn.view());
                        lemma_held_after(h0, h1, hv0, hv1, held_view(self.held), id, ov);
                    }
                    proof {
                        lemma_feed_arith2(ev_load(ev), b_pre_entry, b_mid, b.n(), (0x100 * ev_load(ev) + 0xE000), kk);
                    }
                }
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
    }

    /// `feed_event` on a Reset event (split for rlimit).
    fn feed_reset(
        &mut self,
        e: StreamEvent,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            e@ is Reset,
            old(self).wf_at(rest, None),
            old(self).ans_at(rest),
            old(self).started,
            old(app).wf(),
            old(app)@.len() + 7 <= old(app).cap(),
            rest.len() > 0,
            rest[0] == e@,
            h3s_batch_ok(old(self).es@, rest),
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rest),
            h3s_batch_fin(old(self).h3.view(), rest),
            old(b).n() >= x_feed(ev_load(e@)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_fed(ev_load(e@)),
            // S3: h3's call and its outputs carried out; an error h3 reports closes with its code.
            h3s_fed_one(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                old(self).conn.view(),
                final(self).conn.view(),
            ),
            // Ruling H3W-R18a: the fed event's stream is the one release owed (`release_fed`); after a STOP_SENDING h3
            // did not drop a request stream at, none is.
            final(self).wf_at(rest, Some(h3s_ev_id(e@))),
            // What h3 wrote on its own is the answer the stream's bytes ask for.
            final(self).ans_at(rest.skip(1)),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == heard_after(old(self).heard@, e@),
            h3s_cut(old(self).h3.view(), old(self).heard@, seq![e@], final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            // C34: no request lost once the call's outputs are applied (`release_fed` then owes no exemption).
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            e@ is StopSending && !(e@->StopSending_id % 4 == 0 && !old(self).h3.view().v_closed()
                && old(self).h3.view().v_req_known(e@->StopSending_id)) ==> final(self).wf_at(rest, None),
            // Master clause A: a stream fed without FIN stays h3's.
            (e@ is Data && !e@->Data_fin && e@->Data_id % 4 == 0) ==> final(self).h3.view().v_closed() || final(self).h3.view().v_req_known(
                e@->Data_id,
            ),
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), rest.skip(1)),
            h3s_batch_fin(final(self).h3.view(), rest.skip(1)),
            // Ruling H34F-R18: a STOP_SENDING at which h3 drops a request stream finds it drained.
            e@ is StopSending && e@->StopSending_id % 4 == 0 && old(self).h3.view().v_req_known(e@->StopSending_id)
                && !final(self).h3.view().v_req_known(e@->StopSending_id) && !final(self).h3.view().v_closed()
                ==> h3s_drained(final(self).conn.view(), final(self).es@, e@->StopSending_id) && rx_of(
                rest.skip(1),
                e@->StopSending_id,
            ).len() == 0,
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                o0,
                o1,
            ) && h3s_em_step(old(self).emitted@.to, added(o0, o1), final(self).emitted@.to),
            // h3 closes only with the connection.
            final(self).h3.view().v_closed() ==> old(self).h3.view().v_closed() || !(final(self).conn.view().v_phase_spec() is Open),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feed(ev_load(e@)),
    {
        let ghost h0 = self.h3.view();
        let ghost es0 = self.es@;
        let ghost cf = self.conn.view();
        let ghost pf = self.pend.view();
        let ghost em0 = self.emitted@.to;
        let ghost hd0 = self.heard@;
        proof {
            lemma_asks();
            lemma_path_refl(pf);
            lemma_ra_ex(cf, h0, es0, pf, rest, h3s_ev_id(e@));
            lemma_held_ex(h0, held_view(self.held), h3s_ev_id(e@));
        }
        let ghost ev = e@;
        let ghost a0 = app@;
        let ghost b0 = b.n();
        let ghost b_pre_entry = b0;
        proof {
            lemma_pump_kept_refl(self.conn.view());
            lemma_app_trans(a0, a0, a0);
            self.h3.lemma_wf();
            assert(h3s_held_one(es0->0, ev));
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            assert(x_apply() == 0x8_0200);
        }
        match e {
            StreamEvent::Reset { id, code } => {
                if self.h3_closed {
                    proof {
                        lemma_one_call_skip(h0, ev);
                        h3::api_spec::h3_codes::lemma_added_empty(Seq::<Output>::empty());
                        lemma_em_none(self.emitted@.to);
                        lemma_fed_skip(h0, ev, cf);
                        lemma_feed_skip(h0, pf, rest);
                        lemma_fin_skip(h0, rest);
                        lemma_ans_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_quits::lemma_quits_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_unsaid::lemma_unsaid_heard(h0, em0, hd0, heard_after(hd0, ev), self.turned@.rejected);
                        lemma_cut_skip(h0, hd0, ev, cf);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                } else {
                    proof {
                        assert(h3s_g1_core(h0, es0));
                    }
                    let ghost b_pre = b.n();
                    let ghost n_pre = self.h3.mem_len();
                    proof {
                        assert(b_pre == b0);
                        self.h3.lemma_wf();
                        lemma_feed_h3_bound(n_pre, 0);
                    }
                    // RFC 9114 §4.1: h3 cannot know a request from bytes it was never handed, so the transport says.
                    proof {
                        crate::api::cost::lemma_conn_cost_values();
                    }
                    let unread = self.conn.stream_unread(id, Tracked(b));
                    let outs = self.h3.on_stream_reset(id, code, unread, Tracked(b));
                    let ghost h1 = self.h3.view();
                    proof {
                        self.h3.lemma_wf();
                        lemma_one_call_reset(h0, h1, id, code, unread, outs@);
                        lemma_closed_iff(h0, h1, outs@);
                        lemma_feed_reset(cf, h0, h1, es0, pf, rest, id, code, unread, outs@);
                        lemma_fin_feed_reset(cf, h0, h1, es0, rest, id, code, unread, outs@);
                        lemma_g1_after(h0, h1, es0, ev);
                        lemma_hh_reset(h0, h1, id, code, unread, outs@);
                        lemma_heads_on_stream_reset(h0, h1, id, code, unread, outs@);
                        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), outs@);
                        lemma_ra_frame(cf, h0, h1, es0, pf, rest, id);
                        lemma_rx_reset(cf, h0, h1, es0, rest, id, code, unread, outs@);
                        lemma_why_client(cf, h0, h1, es0, rest, id, code, unread, outs@, self.turned@);
                        assert(crate::conn::conn_peer_inv(cf)) by { self.conn.lemma_wf() }
                        crate::h3s_why::lemma_why_untold(cf, h0, h1, self.turned@);
                        lemma_spoken_reset(h0, h1, id, code, unread, outs@);
                        lemma_an_reset(h0, h1, id, code, unread, outs@);
                        lemma_tx_feed(cf, h0, h1, es0, pf, self.emitted@, rest, id, outs_view(outs@));
                    }
                    let cl = has_close(&outs);
                    self.h3_closed = cl;
                    // C34: the held heads stay within h3's streams.
                    let ghost hv0 = held_view(self.held);
                    let ghost b_s = b.n();
                    proof {
                        assert(v_frame(h0, h1, Some(id)));
                        lemma_held_values();
                        lemma_feed_h3_bound(self.h3.mem_len(), 0);
                    }
                    self.held_sync(id, Tracked(b));
                    // `outs` drops at the end of `apply_outs`: its slots visited and its buffer freed (`cap() + 1`, ruling 13).
                    assert(outs.cap() == MAX_OUTS);
                    tick(Tracked(b), MAX_OUTS as u64 + 1);
                    proof {
                        lemma_held_call(h0, h1, hv0, held_view(self.held), id);
                    }
                    let ghost ov = outs_view(outs@);
                    let ghost os = outs@;
                    let ghost hv1 = held_view(self.held);
                    let ghost b_mid = b.n();
                    let ghost kk = outs@.len();
                    proof {
                        assert(b_pre - b_s <= x_h3_call(n_pre) + crate::api::cost::x_conn(0));
                        assert(b_s - b_mid <= 0x8000 + MAX_OUTS + 1);
                        lemma_feed_arith1(ev_load(ev), b_pre_entry, b_mid, (0x100 * ev_load(ev) + 0x4_E000), kk);
                    }
                    proof {
                        lemma_ans_reset(cf, h0, h1, es0, rest, em0, hd0, id, code, unread, os);
                        crate::h3s_quits::lemma_quits_reset(cf, h0, h1, es0, rest, em0, hd0, id, code, unread, os);
                        crate::h3s_unsaid::lemma_unsaid_shut(h0, h1, em0, hd0, ev, id, code, unread, os, self.turned@);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                    let _ = self.apply_outs(outs, app, Ghost(rest), Ghost(Some(id)), Ghost(rest.skip(1)), Tracked(b));
                    proof {
                        lemma_ans_keep(cf, es0, self.conn.view(), self.es@, h1, rest.skip(1), self.emitted@.to, self.heard@);
                        lemma_quits_applied(cf, self.conn.view(), h1, es0, self.es@, self.pend.view(), rest, self.emitted@, self.heard@, id, ov);
                    }
                    proof {
                        h3::api_spec::h3_codes::lemma_added_empty(os);
                        lemma_an_reset(h0, h1, id, code, unread, os);
                        lemma_fed_reset(h0, h1, id, code, unread, os, cf, self.conn.view());
                        lemma_ans_uni(cf, h0, es0, rest, em0, hd0);
                        lemma_cut_reset(h0, hd0, id, code, unread, h1, os, cf, self.conn.view());
                        lemma_an_none_new(h0, h1, ov);
                        lemma_held_after(h0, h1, hv0, hv1, held_view(self.held), id, ov);
                    }
                    proof {
                        lemma_feed_arith2(ev_load(ev), b_pre_entry, b_mid, b.n(), (0x100 * ev_load(ev) + 0x4_E000), kk);
                    }
                    if id % 4 == 0 {
                        let ghost a1 = app@;
                        app.push(AppEvent::Aborted(id));
                        proof {
                            assert(app_grew(a1, app@));
                            lemma_app_trans(a0, a1, app@);
                        }
                    }
                }
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
    }

    /// `feed_event` on a StopSending event (split for rlimit).
    fn feed_stop(
        &mut self,
        e: StreamEvent,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            e@ is StopSending,
            old(self).wf_at(rest, None),
            old(self).ans_at(rest),
            old(self).started,
            old(app).wf(),
            old(app)@.len() + 7 <= old(app).cap(),
            rest.len() > 0,
            rest[0] == e@,
            h3s_batch_ok(old(self).es@, rest),
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rest),
            h3s_batch_fin(old(self).h3.view(), rest),
            old(b).n() >= x_feed(ev_load(e@)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_fed(ev_load(e@)),
            // S3: h3's call and its outputs carried out; an error h3 reports closes with its code.
            h3s_fed_one(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                old(self).conn.view(),
                final(self).conn.view(),
            ),
            // Ruling H3W-R18a: the fed event's stream is the one release owed (`release_fed`); after a STOP_SENDING h3
            // did not drop a request stream at, none is.
            final(self).wf_at(rest, Some(h3s_ev_id(e@))),
            // What h3 wrote on its own is the answer the stream's bytes ask for.
            final(self).ans_at(rest.skip(1)),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == heard_after(old(self).heard@, e@),
            h3s_cut(old(self).h3.view(), old(self).heard@, seq![e@], final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            // C34: no request lost once the call's outputs are applied (`release_fed` then owes no exemption).
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            e@ is StopSending && !(e@->StopSending_id % 4 == 0 && !old(self).h3.view().v_closed()
                && old(self).h3.view().v_req_known(e@->StopSending_id)) ==> final(self).wf_at(rest, None),
            // Master clause A: a stream fed without FIN stays h3's.
            (e@ is Data && !e@->Data_fin && e@->Data_id % 4 == 0) ==> final(self).h3.view().v_closed() || final(self).h3.view().v_req_known(
                e@->Data_id,
            ),
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            h3s_batch_ok(final(self).es@, rest),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), rest.skip(1)),
            h3s_batch_fin(final(self).h3.view(), rest.skip(1)),
            // Ruling H34F-R18: a STOP_SENDING at which h3 drops a request stream finds it drained.
            e@ is StopSending && e@->StopSending_id % 4 == 0 && old(self).h3.view().v_req_known(e@->StopSending_id)
                && !final(self).h3.view().v_req_known(e@->StopSending_id) && !final(self).h3.view().v_closed()
                ==> h3s_drained(final(self).conn.view(), final(self).es@, e@->StopSending_id) && rx_of(
                rest.skip(1),
                e@->StopSending_id,
            ).len() == 0,
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().v_events_spec() == old(self).conn.view().v_events_spec(),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(
                old(self).h3.view(),
                final(self).h3.view(),
                e@,
                o0,
                o1,
            ) && h3s_em_step(old(self).emitted@.to, added(o0, o1), final(self).emitted@.to),
            // h3 closes only with the connection.
            final(self).h3.view().v_closed() ==> old(self).h3.view().v_closed() || !(final(self).conn.view().v_phase_spec() is Open),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feed(ev_load(e@)),
    {
        let ghost h0 = self.h3.view();
        let ghost es0 = self.es@;
        let ghost cf = self.conn.view();
        let ghost pf = self.pend.view();
        let ghost em0 = self.emitted@.to;
        let ghost hd0 = self.heard@;
        proof {
            lemma_asks();
            lemma_path_refl(pf);
            lemma_ra_ex(cf, h0, es0, pf, rest, h3s_ev_id(e@));
            lemma_held_ex(h0, held_view(self.held), h3s_ev_id(e@));
        }
        let ghost ev = e@;
        let ghost a0 = app@;
        let ghost b0 = b.n();
        let ghost b_pre_entry = b0;
        proof {
            lemma_pump_kept_refl(self.conn.view());
            lemma_app_trans(a0, a0, a0);
            self.h3.lemma_wf();
            assert(h3s_held_one(es0->0, ev));
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            assert(x_apply() == 0x8_0200);
        }
        match e {
            StreamEvent::StopSending { id, code } => {
                if self.h3_closed || id % 4 == 1 || id % 4 == 2 {
                    proof {
                        lemma_one_call_skip(h0, ev);
                        h3::api_spec::h3_codes::lemma_added_empty(Seq::<Output>::empty());
                        lemma_em_none(self.emitted@.to);
                        lemma_fed_skip(h0, ev, cf);
                        lemma_feed_skip(h0, pf, rest);
                        lemma_fin_skip(h0, rest);
                        lemma_ans_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_quits::lemma_quits_skip(cf, h0, es0, rest, em0, hd0);
                        crate::h3s_unsaid::lemma_unsaid_heard(h0, em0, hd0, heard_after(hd0, ev), self.turned@.rejected);
                        lemma_cut_skip(h0, hd0, ev, cf);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                } else {
                    proof {
                        assert(h3s_g1_core(h0, es0));
                    }
                    let ghost b_pre = b.n();
                    let ghost n_pre = self.h3.mem_len();
                    proof {
                        assert(b_pre == b0);
                        self.h3.lemma_wf();
                        lemma_feed_h3_bound(n_pre, 0);
                    }
                    let outs = self.h3.on_stop_sending(id, code, Tracked(b));
                    let ghost h1 = self.h3.view();
                    proof {
                        self.h3.lemma_wf();
                        lemma_one_call_stop(h0, h1, id, code, outs@);
                        lemma_closed_iff(h0, h1, outs@);
                        lemma_feed_stop(cf, h0, h1, es0, pf, rest, id, code, outs@);
                        lemma_fin_feed_stop(cf, h0, h1, es0, rest, id, code, outs@);
                        assert(id != 3 ==> (h1.v_req_known(id) ==> h0.v_req_known(id)));
                        assert(h1.v_req_known(id) ==> id % 4 == 0);
                        lemma_g1_after(h0, h1, es0, ev);
                        lemma_hh_stop(h0, h1, id, code, outs@);
                        lemma_heads_on_stop_sending(h0, h1, id, code, outs@);
                        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), outs@);
                        lemma_ra_frame(cf, h0, h1, es0, pf, rest, id);
                        lemma_rx_send(cf, h0, h1, es0, rest, id);
                        lemma_rx_ex(cf, h1, es0, rest, id);
                        lemma_why_stop(cf, h0, h1, id, code, outs@, self.turned@);
                        assert(crate::conn::conn_peer_inv(cf)) by { self.conn.lemma_wf() }
                        crate::h3s_why::lemma_why_untold(cf, h0, h1, self.turned@);
                        lemma_spoken_stop(h0, h1, id, code, outs@);
                        lemma_tx_h3(cf, h0, h1, es0, pf, self.emitted@, rest, id);
                    }
                    let cl = has_close(&outs);
                    self.h3_closed = cl;
                    // C34: the held heads stay within h3's streams.
                    let ghost hv0 = held_view(self.held);
                    let ghost b_s = b.n();
                    proof {
                        assert(v_frame(h0, h1, Some(id)));
                        lemma_held_values();
                        lemma_feed_h3_bound(self.h3.mem_len(), 0);
                    }
                    self.held_sync(id, Tracked(b));
                    // `outs` drops at the end of `apply_outs`: its slots visited and its buffer freed (`cap() + 1`, ruling 13).
                    assert(outs.cap() == MAX_OUTS);
                    tick(Tracked(b), MAX_OUTS as u64 + 1);
                    proof {
                        lemma_held_call(h0, h1, hv0, held_view(self.held), id);
                    }
                    let ghost ov = outs_view(outs@);
                    let ghost os = outs@;
                    let ghost hv1 = held_view(self.held);
                    let ghost b_mid = b.n();
                    let ghost kk = outs@.len();
                    proof {
                        assert(b_pre - b_s <= x_h3_call(n_pre));
                        assert(b_s - b_mid <= 0x8000 + MAX_OUTS + 1);
                        lemma_feed_arith1(ev_load(ev), b_pre_entry, b_mid, (0x100 * ev_load(ev) + 0xE000), kk);
                    }
                    proof {
                        lemma_ans_stop(cf, h0, h1, es0, rest, em0, hd0, id, code, os);
                        crate::h3s_quits::lemma_quits_stop(cf, h0, h1, es0, rest, em0, hd0, id, code, os);
                        crate::h3s_unsaid::lemma_unsaid_shut(h0, h1, em0, hd0, ev, id, code, false, os, self.turned@);
                    }
                    self.heard = Ghost(heard_after(hd0, ev));
                    let _ = self.apply_outs(outs, app, Ghost(rest), Ghost(Some(id)), Ghost(rest.skip(1)), Tracked(b));
                    proof {
                        lemma_ans_keep(cf, es0, self.conn.view(), self.es@, h1, rest.skip(1), self.emitted@.to, self.heard@);
                        crate::h3s_quits::lemma_quits_keep(cf, es0, self.conn.view(), self.es@, h1, rest.skip(1), self.emitted@.to, self.heard@, None);
                    }
                    proof {
                        h3::api_spec::h3_codes::lemma_added_empty(os);
                        lemma_an_stop(h0, h1, id, code, os);
                        lemma_fed_stop(h0, h1, id, code, os, cf, self.conn.view());
                        lemma_cut_stop(h0, hd0, id, code, h1, os, cf, self.conn.view());
                        lemma_an_none_new(h0, h1, ov);
                        lemma_held_after(h0, h1, hv0, hv1, held_view(self.held), id, ov);
                    }
                    proof {
                        lemma_feed_arith2(ev_load(ev), b_pre_entry, b_mid, b.n(), (0x100 * ev_load(ev) + 0xE000), kk);
                    }
                    proof {
                        if !(id % 4 == 0 && !h0.v_closed() && h0.v_req_known(id)) {
                            if id % 4 == 0 {
                                assert(!h0.v_uni_known(id));
                                assert(self.pend.view() == pf && self.conn.view() == cf && self.es@ == es0);
                                lemma_ra_keep_id(cf, h0, h1, es0, pf, rest, id);
                            } else {
                                lemma_ra_unex(self.conn.view(), h1, self.es@, self.pend.view(), rest, id);
                            }
                        }
                    }
                }
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
    }
}

/// The load of a prefix grows by the next event's.
pub proof fn lemma_load_take_step(r: Seq<SpecStreamEvent>, k: int)
    requires
        0 <= k < r.len(),
    ensures
        h3s_events_load(r.take(k + 1)) == h3s_events_load(r.take(k)) + ev_load(r[k]),
{
    assert(r.take(k + 1).drop_last() =~= r.take(k));
    assert(r.take(k + 1).last() == r[k]);
}

/// A longer prefix has at least the load.
pub proof fn lemma_load_take_mono(r: Seq<SpecStreamEvent>, k: int, j: int)
    requires
        0 <= k <= j <= r.len(),
    ensures
        h3s_events_load(r.take(k)) <= h3s_events_load(r.take(j)),
    decreases j - k,
{
    if k < j {
        lemma_load_take_mono(r, k, j - 1);
        lemma_load_take_step(r, j - 1);
    }
}

/// Every event weighs at least one.
pub proof fn lemma_load_ge_len(r: Seq<SpecStreamEvent>)
    ensures
        r.len() <= h3s_events_load(r),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_load_ge_len(r.drop_last());
    }
}

/// `feed_all`'s bound: per event its bytes and a fixed charge (h3's call, its outputs, the stream's release).
pub open spec fn x_feedall(r: Seq<SpecStreamEvent>) -> nat {
    0x1_0000 * h3s_events_load(r) + 0x45_0000 * r.len()
}

/// The most a stream's release costs: h3's `tracked` and the connection's `stream_release`.
pub open spec fn x_rel() -> nat {
    0x5_0000
}

/// Event `k`'s cost in the batch: its feed and its release fit its share of `x_feedall` (split from `feed_all` for the
/// rlimit).
proof fn lemma_feed_cost(rest: Seq<SpecStreamEvent>, k: int)
    requires
        0 <= k < rest.len(),
    ensures
        ev_load(rest[k]) <= h3s_events_load(rest) - h3s_events_load(rest.take(k)),
        h3s_events_load(rest.take(k + 1)) == h3s_events_load(rest.take(k)) + ev_load(rest[k]),
        x_feed(ev_load(rest[k])) + x_rel() <= 0x1_0000 * ev_load(rest[k]) + 0x45_0000,
        0x1_0000 * h3s_events_load(rest.take(k + 1)) + 0x45_0000 * (k + 1) <= x_feedall(rest),
{
    lemma_load_take_step(rest, k);
    lemma_load_take_mono(rest, k + 1, rest.len() as int);
    assert(rest.take(rest.len() as int) =~= rest);
}

/// The share of `x_feedall` the first `k` events of the batch have.
#[verifier::opaque]
pub open spec fn x_fed(rest: Seq<SpecStreamEvent>, k: int) -> nat {
    x_feedall(rest.take(k))
}

/// `lemma_feed_cost` over `x_fed`: nothing before the first event, and event `k`'s step within `x_feedall`.
proof fn lemma_fed_cost(rest: Seq<SpecStreamEvent>, k: int)
    requires
        0 <= k < rest.len(),
    ensures
        x_fed(rest, k) + x_feed(ev_load(rest[k])) + x_rel() <= x_fed(rest, k + 1) <= x_feedall(rest),
{
    reveal(x_fed);
    lemma_feed_cost(rest, k);
}

/// The whole batch's share.
proof fn lemma_fed_ends(rest: Seq<SpecStreamEvent>)
    ensures
        x_fed(rest, 0) == 0,
        x_fed(rest, rest.len() as int) == x_feedall(rest),
{
    reveal(x_fed);
    assert(rest.take(0) =~= Seq::<SpecStreamEvent>::empty());
    assert(rest.take(rest.len() as int) =~= rest);
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// `feed_all` after `k` events: `self` can take event `k`, and what the batch did so far meets its contract, `s0` the
    /// server and `a0` the application's events it began with.
    #[verifier::opaque]
    spec fn fed_to(&self, s0: Self, rest: Seq<SpecStreamEvent>, k: int, a0: Seq<AppEvent>, a: Seq<AppEvent>, path: Seq<Seq<SpecPending>>) -> bool {
        let rk = rest.skip(k);
        &&& self.wf_at(rk, None)
        &&& self.ans_at(rk)
        &&& h3s_talked(s0.emitted@.to, s0.heard@, self.emitted@.to, self.heard@)
        &&& self.emitted@.parts == s0.emitted@.parts
        &&& self.started
        &&& self.turned@.by == s0.turned@.by
        &&& self.conn.view().streams.events.len() == 0
        &&& h3s_batch_ok(self.es@, rk)
        &&& h3s_batch_pend(self.h3.view(), self.pend.view(), rk)
        &&& h3s_batch_fin(self.h3.view(), rk)
        &&& app_grew(a0, a)
        &&& pump_kept(self.conn.view(), s0.conn.view())
        &&& v_fed(s0.h3.view(), rest.take(k), self.h3.view())
        &&& h3s_fed_em(s0.h3.view(), s0.emitted@.to, rest.take(k), self.h3.view(), self.emitted@.to)
        &&& h3s_run(s0.h3.view(), rest.take(k), self.h3.view(), s0.conn.view(), self.conn.view())
        &&& self.heard@ == heard_through(s0.heard@, rest.take(k))
        &&& h3s_cut(s0.h3.view(), s0.heard@, rest.take(k), self.h3.view(), s0.conn.view(), self.conn.view())
        &&& s0.h3.view().v_closed() ==> self.h3.view().v_closed()
        &&& h3s_shut_ok(self.view())
        &&& pq_path(s0.pend.view(), self.pend.view(), path)
    }

    /// `fed_to` one event on, by what `feed_one` ensures.
    proof fn lemma_fed_to(
        &self,
        m: Self,
        s0: Self,
        rest: Seq<SpecStreamEvent>,
        k: int,
        a0: Seq<AppEvent>,
        a1: Seq<AppEvent>,
        a2: Seq<AppEvent>,
        path: Seq<Seq<SpecPending>>,
    ) -> (path2: Seq<Seq<SpecPending>>)
        requires
            0 <= k < rest.len(),
            m.fed_to(s0, rest, k, a0, a1, path),
            self.wf_at(rest.skip(k).skip(1), None),
            self.ans_at(rest.skip(k).skip(1)),
            h3s_talked(m.emitted@.to, m.heard@, self.emitted@.to, self.heard@),
            self.emitted@.parts == m.emitted@.parts,
            self.heard@ == heard_after(m.heard@, rest[k]),
            h3s_cut(m.h3.view(), m.heard@, seq![rest[k]], self.h3.view(), m.conn.view(), self.conn.view()),
            m.h3.view().v_closed() ==> self.h3.view().v_closed() && self.conn.view().lc == m.conn.view().lc,
            self.started,
            self.turned@.by == m.turned@.by,
            self.conn.view().streams.events.len() == 0,
            h3s_batch_ok(self.es@, rest.skip(k).skip(1)),
            h3s_batch_pend(self.h3.view(), self.pend.view(), rest.skip(k).skip(1)),
            h3s_batch_fin(self.h3.view(), rest.skip(k).skip(1)),
            app_grew(a1, a2),
            pump_kept(self.conn.view(), m.conn.view()),
            h3s_shut_ok(self.view()),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(m.h3.view(), self.h3.view(), rest[k], o0, o1)
                && h3s_em_step(m.emitted@.to, added(o0, o1), self.emitted@.to),
            exists|c: SpecConn| #[trigger] h3s_fed_one(m.h3.view(), self.h3.view(), rest[k], m.conn.view(), c) && self.conn.view().lc == c.lc,
            exists|pe: Seq<Seq<SpecPending>>| #[trigger] pq_path(m.pend.view(), self.pend.view(), pe),
        ensures
            self.fed_to(s0, rest, k + 1, a0, a2, path2),
    {
        hide(v_one_call);
        reveal(H3ServerG::fed_to);
        assert(rest.skip(k).skip(1) =~= rest.skip(k + 1));
        assert(rest.take(k + 1) =~= rest.take(k).push(rest[k]));
        lemma_pump_kept_trans(self.conn.view(), m.conn.view(), s0.conn.view());
        lemma_app_trans(a0, a1, a2);
        lemma_talked_trans(s0.emitted@.to, s0.heard@, m.emitted@.to, m.heard@, self.emitted@.to, self.heard@);
        let (o0, o1) = choose|o0: Seq<Output>, o1: Seq<Output>|
            #[trigger] v_one_call(m.h3.view(), self.h3.view(), rest[k], o0, o1)
                && h3s_em_step(m.emitted@.to, added(o0, o1), self.emitted@.to);
        crate::h3_server_compose::lemma_h3s_fed_push(
            s0.h3.view(), rest.take(k), m.h3.view(), rest[k], self.h3.view(), o0, o1,
        );
        crate::h3_server_compose::lemma_h3s_fed_em_push(
            s0.h3.view(), s0.emitted@.to, rest.take(k), m.h3.view(), m.emitted@.to, rest[k], self.h3.view(), self.emitted@.to, o0, o1,
        );
        let c = choose|c: SpecConn| #[trigger] h3s_fed_one(m.h3.view(), self.h3.view(), rest[k], m.conn.view(), c) && self.conn.view().lc == c.lc;
        lemma_run_push(
            s0.h3.view(), rest.take(k), m.h3.view(), rest[k], self.h3.view(), s0.conn.view(), m.conn.view(), c, self.conn.view(),
        );
        lemma_cut_push(
            s0.h3.view(), s0.heard@, rest.take(k), m.h3.view(), rest[k], self.h3.view(), s0.conn.view(), m.conn.view(), self.conn.view(),
        );
        let pe = choose|pe: Seq<Seq<SpecPending>>| #[trigger] pq_path(m.pend.view(), self.pend.view(), pe);
        lemma_path_cat(s0.pend.view(), m.pend.view(), self.pend.view(), path, pe);
        path + pe.skip(1)
    }

    /// `feed_all`'s step (split for the rlimit): `e`, the first of the events left (`rk`), to h3, and its stream's release.
    #[verifier::spinoff_prover]
    fn feed_one(&mut self, e: StreamEvent, app: &mut CapVec<AppEvent>, Ghost(rk): Ghost<Seq<SpecStreamEvent>>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_at(rk, None),
            old(self).ans_at(rk),
            h3s_shut_ok(old(self).view()),
            old(self).started,
            rk.len() > 0,
            e@ == rk[0],
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_ok(old(self).es@, rk),
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rk),
            h3s_batch_fin(old(self).h3.view(), rk),
            old(app).wf(),
            old(app)@.len() + 7 <= old(app).cap(),
            old(b).n() >= x_feed(ev_load(rk[0])) + x_rel(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_fed(ev_load(rk[0])) + m_c_small(),
            final(self).wf_at(rk.skip(1), None),
            final(self).ans_at(rk.skip(1)),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            final(self).conn.view().streams.events.len() == 0,
            h3s_batch_ok(final(self).es@, rk.skip(1)),
            h3s_batch_pend(final(self).h3.view(), final(self).pend.view(), rk.skip(1)),
            h3s_batch_fin(final(self).h3.view(), rk.skip(1)),
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7,
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            exists|o0: Seq<Output>, o1: Seq<Output>| #[trigger] v_one_call(
                old(self).h3.view(),
                final(self).h3.view(),
                rk[0],
                o0,
                o1,
            ) && h3s_em_step(old(self).emitted@.to, added(o0, o1), final(self).emitted@.to),
            // The connection closed for an error h3 reported, with its code, and for nothing else (`h3s_fed_one`).
            exists|c: SpecConn| #[trigger] h3s_fed_one(old(self).h3.view(), final(self).h3.view(), rk[0], old(self).conn.view(), c)
                && final(self).conn.view().lc == c.lc,
            final(self).heard@ == heard_after(old(self).heard@, rk[0]),
            h3s_cut(old(self).h3.view(), old(self).heard@, seq![rk[0]], final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            old(self).h3.view().v_closed() ==> final(self).h3.view().v_closed() && final(self).conn.view().lc == old(self).conn.view().lc,
            h3s_shut_ok(final(self).view()),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feed(ev_load(rk[0])) + x_rel(),
    {
        let ghost c0 = self.conn.view();
        let ghost h_cur = self.h3.view();
        let ghost bk = b.n();
        let (id_t, term, stop) = match &e {
            StreamEvent::Data { id, fin, .. } => (*id, *fin, false),
            StreamEvent::Reset { id, .. } => (*id, true, false),
            StreamEvent::StopSending { id, .. } => (*id, false, true),
        };
        proof {
            self.h3.lemma_wf();
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            assert(x_h3_call(self.h3.mem_len()) <= 0x5A00);
        }
        // Ruling H34F-R18: whether h3 tracked the stream a STOP_SENDING names, to release it if h3 drops it.
        let tr0 = if stop && id_t % 4 == 0 && !self.h3_closed {
            self.h3.tracked(id_t, Tracked(b))
        } else {
            false
        };
        proof {
            assert(bk - b.n() <= 0x5A00);
            self.h3.lemma_wf();
            assert(tr0 ==> h_cur.v_req_known(id_t));
        }
        self.feed_event(e, app, Ghost(rk), Tracked(b));
        proof {
            lemma_unfold_v_events_spec(self.conn.view());
            lemma_unfold_v_events_spec(c0);
        }
        let ghost c_mid = self.conn.view();
        proof {
            crate::api_spec::h3s_closes::lemma_fed_closed(h_cur, self.h3.view(), rk[0], c0, c_mid);
            if rk[0] is StopSending && id_t == 3 && !h_cur.v_closed() {
                crate::api_spec::h3s_closes::lemma_fed_stop3(h_cur, self.h3.view(), rk[0], c0, c_mid);
            }
        }
        self.release_fed(id_t, term, tr0, Ghost(rk), Ghost(h_cur), Tracked(b));
        proof {
            lemma_pump_kept_trans(self.conn.view(), c_mid, c0);
            // open now, so open before: h3 closes only with the connection
            lemma_pump_kept_ensures(self.conn.view(), c_mid);
            lemma_pump_kept_ensures(self.conn.view(), c0);
            reveal(h3s_cut);
            crate::api_spec::h3s_closes::lemma_lc_same(c_mid, self.conn.view());
        }
    }

    /// Feeds `evs` (the events `poll_stream_events` took, `rest` their views), in order: each to h3 (`feed_event`), and
    /// after a terminal event h3 no longer tracks, its stream's release (the transport credits the slot once both parts
    /// are terminal, H34-R1).
    #[verifier::spinoff_prover]
    pub fn feed_all(
        &mut self,
        evs: CapVec<StreamEvent>,
        app: &mut CapVec<AppEvent>,
        Ghost(rest): Ghost<Seq<SpecStreamEvent>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_at(rest, None),
            old(self).ans_at(rest),
            h3s_shut_ok(old(self).view()),
            old(self).started,
            evs.wf(),
            event_views(evs@) == rest,
            old(self).conn.view().streams.events.len() == 0,
            h3s_batch_ok(old(self).es@, rest),
            h3s_batch_pend(old(self).h3.view(), old(self).pend.view(), rest),
            h3s_batch_fin(old(self).h3.view(), rest),
            old(app).wf(),
            old(app)@.len() + 7 * rest.len() <= old(app).cap(),
            old(b).n() >= x_feedall(rest),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + rest.len() * m_h3s_event() + 16 * h3s_events_load(rest),
            final(self).wf(),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            final(self).conn.view().streams.events.len() == 0,
            final(app).wf(),
            final(app).cap() == old(app).cap(),
            final(app)@.len() <= old(app)@.len() + 7 * rest.len(),
            app_grew(old(app)@, final(app)@),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            v_fed(old(self).h3.view(), rest, final(self).h3.view()),
            h3s_fed_em(old(self).h3.view(), old(self).emitted@.to, rest, final(self).h3.view(), final(self).emitted@.to),
            h3s_run(old(self).h3.view(), rest, final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            h3s_cut(old(self).h3.view(), old(self).heard@, rest, final(self).h3.view(), old(self).conn.view(), final(self).conn.view()),
            // Rulings H34F-R18, H34F-R19: the queue changes only by order-keeping operations (`crate::h3s_rr`).
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_feedall(rest),
    {
        let ghost s0 = *self;
        let ghost mut path = seq![self.pend.view()];
        let ghost a0 = app@;
        let ghost n0 = b.n();
        let m = evs.len();
        let mut evs = evs;
        let mut k: usize = 0;
        proof {
            assert(event_views(evs@) == rest);
            assert(self.fed_to(s0, rest, 0, a0, a0, path)) by {
                reveal(H3ServerG::fed_to);
                lemma_pump_kept_refl(self.conn.view());
                lemma_talked_refl(self.emitted@.to, self.heard@);
                assert(rest.take(0) =~= Seq::<SpecStreamEvent>::empty());
                assert(rest.skip(0) =~= rest);
                lemma_run_empty(self.h3.view(), self.conn.view());
                lemma_cut_empty(self.h3.view(), self.heard@, self.conn.view());
                crate::h3_server_compose::lemma_h3s_fed_em_none(self.h3.view(), self.emitted@.to);
            }
            lemma_fed_ends(rest);
        }
        while k < m
            invariant
                sized() && C::capped() ==> b.asked() <= old(b).asked() + k * m_h3s_event() + 16 * h3s_events_load(rest.take(k as int)),
                m == rest.len(),
                k <= m,
                evs.wf(),
                evs@.len() == m,
                forall|j: int| k <= j < m ==> #[trigger] evs@[j]@ == rest[j],
                self.fed_to(s0, rest, k as int, a0, app@, path),
                app.wf(),
                app.cap() == old(app).cap(),
                app@.len() + 7 * (m - k) <= app.cap(),
                app@.len() <= old(app)@.len() + 7 * k,
                n0 >= x_feedall(rest),
                n0 - b.n() <= x_fed(rest, k as int) <= x_feedall(rest),
            decreases m - k,
        {
            let ghost rk = rest.skip(k as int);
            let ghost a1 = app@;
            let ghost s1 = *self;
            let e = evs.replace(k, StreamEvent::Reset { id: 0, code: 0 });
            proof {
                reveal(H3ServerG::fed_to);
                assert(rk[0] == rest[k as int]);
                assert(e@ == rest[k as int]);
                lemma_fed_cost(rest, k as int);
            }
            self.feed_one(e, app, Ghost(rk), Tracked(b));
            proof {
                path = self.lemma_fed_to(s1, s0, rest, k as int, a0, a1, app@, path);
            }
            proof {
                lemma_fed_asks(rest, k as int);
            }
            k = k + 1;
        }
        proof {
            assert(rest.take(rest.len() as int) =~= rest);
        }
        proof {
            reveal(H3ServerG::fed_to);
            assert(rest.take(m as int) =~= rest);
            assert(rest.skip(m as int) =~= Seq::<SpecStreamEvent>::empty());
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// After the batch's event `rk[0]` on stream `id` was fed: releases the stream if h3 no longer tracks it and no
    /// write of it is queued, after a terminal event (`term`, H34-R1) or after a STOP_SENDING at which h3 dropped the
    /// request stream it tracked (`tr0`, ruling H34F-R18). A queued stream is released by `flush` (H34F-R17).
    fn release_fed(
        &mut self,
        id: u64,
        term: bool,
        tr0: bool,
        Ghost(rk): Ghost<Seq<SpecStreamEvent>>,
        Ghost(h_pre): Ghost<SpecH3>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_at(rk, Some(id)),
            old(self).ans_at(rk.skip(1)),
            h3s_held_at(old(self).h3.view(), held_view(old(self).held), None),
            rk[0] is StopSending && !tr0 ==> old(self).wf_at(rk, None),
            old(self).started,
            old(self).conn.view().streams.events.len() == 0,
            rk.len() > 0,
            h3s_batch_ok(old(self).es@, rk),
            term == ends_stream(rk[0]),
            rk[0] is Data && !term && id % 4 == 0 ==> old(self).h3.view().v_closed() || old(self).h3.view().v_req_known(id),
            rx_event_id(rk[0]) is Some ==> rx_event_id(rk[0]) == Some(id),
            rk[0] is StopSending ==> rk[0]->StopSending_id == id,
            // RFC 9114 §6.2.1: h3 closed at a STOP_SENDING for our control stream.
            rk[0] is StopSending && id == 3 ==> old(self).h3.view().v_closed(),
            tr0 == (rk[0] is StopSending && id % 4 == 0 && !h_pre.v_closed() && h_pre.v_req_known(id)),
            tr0 && !old(self).h3.view().v_req_known(id) && !old(self).h3.view().v_closed() ==> h3s_drained(
                old(self).conn.view(),
                old(self).es@,
                id,
            ) && rx_of(rk.skip(1), id).len() == 0,
            old(b).n() >= 0x4_5C00,
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf_at(rk.skip(1), None),
            final(self).ans_at(rk.skip(1)),
            final(self).emitted@ == old(self).emitted@,
            final(self).heard@ == old(self).heard@,
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            final(self).conn.view().streams.events.len() == 0,
            h3s_batch_ok(final(self).es@, rk.skip(1)),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).h3.view() == old(self).h3.view(),
            final(self).pend.view() == old(self).pend.view(),
            final(self).emitted == old(self).emitted,
            // Rulings H34-R1, H34F-R18: a request stream h3 let go of at this event (its last receive event, or a
            // STOP_SENDING after its FIN) with no write queued is handed back to the transport.
            id % 4 == 0 && (ends_stream(rk[0]) || (rk[0] is StopSending && !h_pre.v_closed() && h_pre.v_req_known(id)
                && !final(self).h3.view().v_closed())) && !h3s_tracks(final(self).h3.view(), id) && !pq_has(
                final(self).pend.view(),
                id,
            ) ==> h3s_freed(final(self).conn.view(), final(self).es@, id),
            old(b).n() - final(b).n() <= 0x4_5C00,
    {
        proof {
            lemma_pump_kept_refl(self.conn.view());
            self.h3.lemma_wf();
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            lemma_conn_cost_values();
            assert(x_h3_call(self.h3.mem_len()) <= 0x5A00);
            assert(A_STEP == 512);
        }
        if !term && !tr0 {
            proof {
                lemma_batch_skip(self.es@, rk);
                if rk[0] is StopSending {
                    lemma_ra_skip(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk, None);
                } else {
                    lemma_ra_nonterm(self.conn.view(), self.es@, rk, id);
                    lemma_ra_skip(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk, Some(id));
                    lemma_ra_unex(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk.skip(1), id);
                }
            }
            return;
        }
        let tr = self.h3.tracked(id, Tracked(b));
        tick(Tracked(b), A_STEP);
        let fq = self.pend.find(id);
        let queued = fq.is_some();
        if tr || queued || (!term && self.h3_closed) {
            proof {
                if term {
                    lemma_batch_terminal(self.es@, rk, id);
                }
                lemma_batch_skip(self.es@, rk);
                if let Some(i) = fq {
                    assert(self.pend.view()[i as int].id == id);
                }
                lemma_ra_skip(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk, Some(id));
                lemma_ra_unex(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk.skip(1), id);
            }
            return;
        }
        let ghost c1 = self.conn.view();
        proof {
            lemma_ra_skip(c1, self.h3.view(), self.es@, self.pend.view(), rk, Some(id));
        }
        self.conn.stream_release(id, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_unfold_v_events_spec(self.conn.view());
            lemma_unfold_v_events_spec(c1);
            lemma_pump_kept_release(c1, self.conn.view(), id);
            crate::h3s_resets::lemma_resets_release(c1, self.conn.view(), id);
            lemma_pump_kept_ensures(self.conn.view(), c1);
            assert(!h3s_tracks(self.h3.view(), id));
            lemma_ans_release(c1, self.conn.view(), self.h3.view(), self.es@, id);
            lemma_ans_keep(c1, self.es@, self.conn.view(), h3s_es_next(c1, self.conn.view(), self.es@), self.h3.view(), rk.skip(1), self.emitted@.to, self.heard@);
                crate::h3s_quits::lemma_quits_keep(c1, self.es@, self.conn.view(), h3s_es_next(c1, self.conn.view(), self.es@), self.h3.view(), rk.skip(1), self.emitted@.to, self.heard@, None);
            if term {
                lemma_batch_terminal(self.es@, rk, id);
                lemma_es_release(c1, self.conn.view(), self.h3.view(), self.es@, id, rk);
            } else {
                lemma_es_release_drained(c1, self.conn.view(), self.h3.view(), self.es@, id);
                lemma_batch_skip(self.es@, rk);
                lemma_batch_release(c1, self.conn.view(), self.es@, id, rk.skip(1));
            }
            lemma_pend_release(c1, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), id);
            if id % 4 == 0 {
                lemma_release_frees(c1, self.conn.view(), self.es@, id);
            }
            assert(self.conn.view().streams.events == c1.streams.events);
            lemma_ra_release(c1, self.conn.view(), self.h3.view(), self.es@, self.pend.view(), rk.skip(1), id);
        }
        self.es = Ghost(h3s_es_next(c1, self.conn.view(), self.es@));
    }
}

/// h3's calls cost at most their bytes and a fixed charge on any state h3 holds.
pub proof fn lemma_feed_h3_bound(n: nat, d: nat)
    requires
        n <= 0x40_0000,
    ensures
        x_h3_stream_data(d, n) <= 0x100 * (d + 1) + 0x5A00,
        x_h3_call(n) <= 0x5A00,
{
    h3::api::lemma_h3_cost_values();
    lemma_log2_mem(n);
}

/// What is left after h3's call pays for its (at most `MAX_OUTS`) outputs.
pub proof fn lemma_feed_arith1(l: nat, b0: nat, b1: nat, c: nat, k: nat)
    requires
        b0 >= x_feed(l),
        b0 - b1 <= c,
        c <= 0x100 * l + 0x4_E000,
        k <= 6,
    ensures
        b1 >= k * x_apply(),
{
    assert(x_apply() == 0x8_0200);
    assert(0x1_0000 * l >= 0x100 * l) by (nonlinear_arith);
    assert(k * 0x8_0200 <= 6 * 0x8_0200) by (nonlinear_arith)
        requires k <= 6;
}

/// The whole call stays within `x_feed`.
pub proof fn lemma_feed_arith2(l: nat, b0: nat, b1: nat, b2: nat, c: nat, k: nat)
    requires
        b0 >= x_feed(l),
        b0 - b1 <= c,
        c <= 0x100 * l + 0x4_E000,
        k <= 6,
        b1 - b2 <= k * x_apply(),
    ensures
        b0 - b2 <= x_feed(l),
{
    assert(x_apply() == 0x8_0200);
    assert(0x1_0000 * l >= 0x100 * l) by (nonlinear_arith);
    assert(k * 0x8_0200 <= 6 * 0x8_0200) by (nonlinear_arith)
        requires k <= 6;
}

/// C34: an h3 call on stream `x` (h3 open before it) that keeps every other stream (`v_frame`), with the held heads of
/// the other streams kept and `x`'s dropped once h3 no longer lets it be answered (`held_sync`), keeps `h3s_held_at`
/// with `x` exempt (its `Request`, if any, is still to be applied).
pub proof fn lemma_held_call(
    h0: SpecH3,
    h1: SpecH3,
    hv0: Map<u64, h3::message::SpecRequest>,
    hv1: Map<u64, h3::message::SpecRequest>,
    x: u64,
)
    requires
        h3s_held_at(h0, hv0, None),
        !h0.v_closed(),
        v_frame(h0, h1, Some(x)),
        hv1 == hv0 || hv1 == hv0.remove(x),
        !h1.v_req_answerable(x) ==> !hv1.contains_key(x),
        h1.v_req_answerable(x) ==> h3_head_kept(h0, h1, x),
    ensures
        h3s_held_at(h1, hv1, Some(x)),
{
    reveal(h3s_held_at);
    lemma_an_kept(h0, h1, Some(x));
}

/// C34: `h3s_held_at` with no exemption gives it with one.
pub proof fn lemma_held_ex(h: SpecH3, hv: Map<u64, h3::message::SpecRequest>, x: u64)
    requires
        h3s_held_at(h, hv, None),
    ensures
        h3s_held_at(h, hv, Some(x)),
{
    reveal(h3s_held_at);
}

/// C34: a call that keeps every stream's answerability and whether h3 is closed keeps `h3s_held_at`.
pub proof fn lemma_held_same(h0: SpecH3, h1: SpecH3, hv: Map<u64, h3::message::SpecRequest>)
    requires
        h3s_held_at(h0, hv, None),
        h1.v_closed() == h0.v_closed(),
        forall|y: u64| #[trigger] h1.v_req_answerable(y) == h0.v_req_answerable(y),
        forall|y: u64| #[trigger] h1.v_req_answerable(y) ==> h1.v_req_hist(y) == h0.v_req_hist(y),
    ensures
        h3s_held_at(h1, hv, None),
{
    reveal(h3s_held_at);
    assert forall|id: u64| #[trigger] hv.contains_key(id) && !h1.v_closed() implies rfc_request_head(
        h1.v_req_hist(id).0,
    ) == Some(hv[id]) by {
        assert(h1.v_req_answerable(id) == h0.v_req_answerable(id));
    }
}

/// C34: `start` and `shutdown` (every stream's state kept) keep `h3s_held_at`.
pub proof fn lemma_held_frame(h0: SpecH3, h1: SpecH3, hv: Map<u64, h3::message::SpecRequest>)
    requires
        h3s_held_at(h0, hv, None),
        h1.v_closed() == h0.v_closed(),
        v_frame(h0, h1, None::<u64>),
    ensures
        h3s_held_at(h1, hv, None),
{
    lemma_an_kept(h0, h1, None);
    lemma_held_same(h0, h1, hv);
}

/// C34: a head h3 no longer lets the application answer (or h3 closed) may go.
pub proof fn lemma_held_drop(h: SpecH3, hv: Map<u64, h3::message::SpecRequest>, id: u64)
    requires
        h3s_held_at(h, hv, None),
        h.v_closed() || !h.v_req_answerable(id),
    ensures
        h3s_held_at(h, hv.remove(id), None),
{
    reveal(h3s_held_at);
}

/// C34: a send-like h3 step on `id` (a response, or the cancel's `on_stop_sending`) followed by `held_sync(id)` keeps
/// `h3s_held_at`: no request becomes answerable, and `id`'s head stays only while h3 still lets it be answered.
pub proof fn lemma_held_send(
    h0: SpecH3,
    h1: SpecH3,
    hv0: Map<u64, h3::message::SpecRequest>,
    hv1: Map<u64, h3::message::SpecRequest>,
    id: u64,
)
    requires
        h3s_held_at(h0, hv0, None),
        h3_send_step(h0, h1, id),
        hv1 == hv0 || hv1 == hv0.remove(id),
        !h1.v_req_answerable(id) ==> !hv1.contains_key(id),
        h1.v_req_answerable(id) ==> hv1 == hv0,
    ensures
        h3s_held_at(h1, hv1, None),
{
    reveal(h3s_held_at);
    lemma_an_send(h0, h1, id);
    lemma_an_kept(h0, h1, Some(id));
}

/// C34: after the call's outputs are applied, stream `x` too: a request it made answerable had its `Request` among
/// the outputs (`h3_ans_new`), which the glue held; one answerable before was held (or answered) and stays.
pub proof fn lemma_held_after(
    h0: SpecH3,
    h1: SpecH3,
    hv0: Map<u64, h3::message::SpecRequest>,
    hv1: Map<u64, h3::message::SpecRequest>,
    hv2: Map<u64, h3::message::SpecRequest>,
    x: u64,
    ov: Seq<SpecOutput>,
)
    requires
        h3s_held_at(h0, hv0, None),
        h3s_held_at(h1, hv2, Some(x)),
        !h0.v_closed(),
        h3_ans_new(h0, h1, ov),
        h1.v_req_answerable(x) ==> hv1 == hv0,
        forall|y: u64| #[trigger] hv1.contains_key(y) ==> hv2.contains_key(y),
        forall|j: int|
            0 <= j < ov.len() && #[trigger] ov[j] is Request && !h1.v_closed() && h1.v_req_answerable(
                ov[j]->Request_stream_id,
            ) ==> hv2.contains_key(ov[j]->Request_stream_id),
    ensures
        h3s_held_at(h1, hv2, None),
{
    reveal(h3s_held_at);
    if h1.v_req_answerable(x) && !h1.v_closed() {
        if h0.v_req_answerable(x) {
            assert(hv0.contains_key(x));
            if hv0.contains_key(x) {
                assert(hv1.contains_key(x));
            }
        } else {
            assert(h3_req_out(ov, x));
            let j = choose|j: int| 0 <= j < ov.len() && (#[trigger] ov[j]) is Request && ov[j]->Request_stream_id == x;
            assert(hv2.contains_key(ov[j]->Request_stream_id));
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// C34: drops stream `x`'s held head once h3 no longer lets it be answered.
    pub(crate) fn held_sync(&mut self, x: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).h3.wf(),
            held_wf(old(self).held),
            x_h3_call(old(self).h3.mem_len()) <= 0x5A00,
            old(b).n() >= 0x8000,
        ensures
            final(b).asked() <= old(b).asked(),
            *final(self) == (H3ServerG { held: final(self).held, ..*old(self) }),
            held_wf(final(self).held),
            forall|y: u64| y != x ==> (#[trigger] held_view(final(self).held).contains_key(y) == held_view(old(self).held).contains_key(y)),
            !old(self).h3.view().v_req_answerable(x) ==> !held_view(final(self).held).contains_key(x)
                && held_view(final(self).held) == held_view(old(self).held).remove(x),
            old(self).h3.view().v_req_answerable(x) ==> final(self).held == old(self).held,
            old(b).n() - final(b).n() <= 0x8000,
    {
        proof {
            lemma_held_values();
        }
        if !self.h3.answerable(x, Tracked(b)) {
            held_remove(&mut self.held, x, Tracked(b));
        }
    }
}

} // verus!
