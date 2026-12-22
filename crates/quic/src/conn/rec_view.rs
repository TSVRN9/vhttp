//! CONN-IF (ruling QC6A2-R10): the budgeted chain's recovery (`rs`, design D18) over the view, so `ConnApi`'s
//! `conn_has_backlog` and `backlog_step`'s progress clause see the recovery backlog the pump drains (RFC 9002 §6,
//! A.7: acknowledged and lost records are processed after OnAckReceived; lazily here, one bounded step per call, rule
//! 7). The shell calls `backlog_step` while `conn_has_backlog` holds, so a recovery backlog alone keeps it called.
use super::*;
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{rec_has_backlog, rec_weight, stale_left};
#[cfg(verus_keep_ghost)]
use crate::{rec_link::store_link, sent_store::recs_view};

verus! {

/// The view's recovery has records or teardown nodes left for the pump (D18's `rec_has_backlog`); none on a
/// connection without the budgeted chain's recovery.
pub open spec fn v_rec_backlog(v: SpecConn) -> bool {
    match v.rs {
        Some(r) => rec_has_backlog(r) || rec_one_rtt_left(v.v_phase_spec() is Closed, r),
        None => false,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// N8 (C33): a Closed connection's 1-RTT recovery space still holds records (its store, or its live batches) that no
/// discard has moved to the teardown yet: work for the pump (`retire_rs_one_rtt_b`, one O(1) move), so a connection
/// is droppable only once its records are in the teardown and freed a node per step (rule 7).
pub open spec fn rec_one_rtt_left(closed: bool, r: crate::api_spec::conn_api::SpecRecovery) -> bool {
    &&& closed
    &&& r.space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0
    &&& r.space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0
}

/// The pump's progress measure over the view (D18's `rec_measure`: records left in the backlog's batches, teardown
/// nodes); 0 without the budgeted chain's recovery.
pub open spec fn v_rec_measure(v: SpecConn) -> nat {
    match v.rs {
        Some(r) => rec_weight(r),
        None => 0,
    }
}

/// `backlog_step`'s recovery half: the pump never raises its measure, and lowers it while the recovery has a backlog
/// (with `v_rx_measure` not rising, so the sum `v_rx_measure + v_rec_measure` falls: ruling CIF-R2, K = 1).
pub open spec fn conn_rec_step(old: SpecConn, new: SpecConn) -> bool {
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& v_rec_backlog(old) ==> v_rec_measure(new) < v_rec_measure(old)
    &&& (new.rs is Some) == (old.rs is Some)
}

/// An op that does not send leaves the recovery's weight no higher (QC6CUT2-R3): batching, a pump step, a discard
/// (`api::recovery::rec_weight`), and the burst gate live (`burst_live`); it takes no packet number (RFC 9000 §12.3).
#[verifier::opaque]
pub open spec fn conn_rec_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& old.v_burst_live() ==> new.v_burst_live()
    &&& (new.rs is Some) == (old.rs is Some)
    &&& new.v_pns_same(old)
}

/// `rs_left` is `conn_rec_kept` over the views. Broadcast inside conn only (the modules that ensure it), so the
/// relation stays opaque to quictls.
pub proof fn lemma_rs_kept_view(o: Connection, c: Connection)
    requires
        Connection::rs_left(o, c),
    ensures
        #[trigger] conn_rec_kept(o.view_spec(), c.view_spec()),
{
    reveal(conn_rec_kept);
    super::bridge::lemma_bridge_phase_spec();
    assert(o.view_spec().v_phase_spec() == o.phase_spec());
    assert(c.view_spec().v_phase_spec() == c.phase_spec());
    super::bridge::lemma_bridge_pns_same();
    assert(c.view_spec().v_pns_same(o.view_spec()) == c.pns_same(o));
}

/// A view is `conn_rec_kept` of itself (the satisfiability witnesses' no-op steps).
pub proof fn lemma_rec_kept_refl(z: SpecConn)
    ensures
        conn_rec_kept(z, z),
{
    reveal(conn_rec_kept);
}

/// Views with the same recovery are `conn_rec_kept` (every op of the satisfiability trace but the send and the pump).
pub proof fn lemma_rec_kept_same(a: SpecConn, b: SpecConn)
    requires
        a.rs == b.rs,
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.v_pns_same(a),
    ensures
        conn_rec_kept(a, b),
{
    reveal(conn_rec_kept);
}

impl Connection {
    /// QC-6b: every space's packet numbers (`sent`) as in `o`: each store's next and largest acknowledged.
    pub(super) open(super) spec fn pns_kept(c: Connection, o: Connection) -> bool {
        forall|k: PacketKind| #[trigger] c.rs.store(k).next_pn_spec() == o.rs.store(k).next_pn_spec()
            && c.rs.store(k).largest_acked_spec() == o.rs.store(k).largest_acked_spec()
    }

    /// `pns_kept` composes.
    pub(super) proof fn lemma_pns_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::pns_kept(b, a),
            Connection::pns_kept(c, b),
        ensures
            Connection::pns_kept(c, a),
    {
    }

    /// `pns_kept` is every space's `sent` as in `o`.
    pub(super) proof fn lemma_pns_sent(c: Connection, o: Connection)
        requires
            Connection::pns_kept(c, o),
        ensures
            forall|k: PacketKind| #[trigger] c.sent(k) == o.sent(k),
    {
        reveal(Connection::sent);
        assert forall|k: PacketKind| #[trigger] c.sent(k) == o.sent(k) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// What an op that does not send leaves of the budgeted chain's recovery (QC6CUT2-R3): its presence, and its
    /// weight no higher, and the burst gate live. `conn_rec_kept` over the views.
    pub open(super) spec fn rs_left(o: Connection, c: Connection) -> bool {
        &&& c.rec_w() <= o.rec_w()
        &&& Connection::burst_kept(o, c)
        &&& c.pns_same(o)
    }

    /// `rs_left`, and no packet logged as processed: every op but `on_datagram`, whose log is written last.
    pub open(super) spec fn rs_kept(o: Connection, c: Connection) -> bool {
        Connection::rs_left(o, c) && c.rx_log == o.rx_log && c.rx_open == o.rx_open
    }

    /// The burst gate is live on an Open connection (RFC 9002 §7.7, `burst_ok`): while the limit leaves no room for a
    /// packet, a record is in flight, so an ACK or a timer that opens a new allowance is still to come. A connection that
    /// is not Open sends nothing the limit gates.
    pub open spec fn burst_live(&self) -> bool {
        self.phase_spec() is Open ==> crate::api::recovery::burst_ok_opt(self.rs_view())
    }

    /// An op leaves the burst gate live.
    pub open(super) spec fn burst_kept(o: Connection, c: Connection) -> bool {
        o.burst_live() ==> c.burst_live()
    }

    /// `rs_kept`'s weight half: what a frame of a packet in progress leaves. Its ACK may take the last record out of flight
    /// with the burst spent; the packet's own allowance (`after_frames_b`) then opens the gate, or the connection closes.
    pub open(super) spec fn rw_kept(o: Connection, c: Connection) -> bool {
        &&& c.rec_w() <= o.rec_w()
        &&& c.pns_same(o)
    }

    /// `rec_measure_spec`, readable in conn.
    pub open(super) spec fn rec_w(&self) -> nat {
        rec_weight(self.rs.view())
    }

    /// `v_rec_backlog` of the view, for specs outside conn (quictls's `has_backlog_spec`).
    pub closed spec fn rec_backlog_spec(&self) -> bool {
        self.rec_pump_spec() || self.rec_left_spec()
    }

    /// The recovery pump's own work (D18's `rec_has_backlog`).
    pub closed spec fn rec_pump_spec(&self) -> bool {
        rec_has_backlog(self.rs.view())
    }

    /// N8: a Closed connection's 1-RTT records not yet moved to the teardown (`rec_one_rtt_left`).
    pub closed spec fn rec_left_spec(&self) -> bool {
        rec_one_rtt_left(self.phase_spec() is Closed, self.rs.view())
    }

    /// `v_rec_measure` of the view, for specs outside conn (quictls's `backlog_measure`).
    pub closed spec fn rec_measure_spec(&self) -> nat {
        rec_weight(self.rs.view())
    }

    /// Both are the view's (`v_rec_backlog`, `v_rec_measure`).
    pub proof fn lemma_rec_view(&self)
        ensures
            v_rec_backlog(self.view_spec()) == self.rec_backlog_spec(),
            v_rec_measure(self.view_spec()) == self.rec_measure_spec(),
    {
        super::bridge::lemma_bridge_phase_spec();
        assert(self.view_spec().v_phase_spec() == self.phase_spec());
    }

    /// D18: the recovery pump has work (`rec_backlog_spec`, O(1)).
    pub fn has_rec_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.rec_backlog_spec(),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            reveal(Connection::phase_spec);
        }
        let closed = matches!(self.lc.phase(), Phase::Closed);
        let r = &self.rs;
        r.has_backlog_core() || (closed && r.space_live(PacketKind::OneRtt) && r.space_count_core(PacketKind::OneRtt) > 0)
    }

    /// The pump's progress over the views (`conn_rec_step`): the weight no higher, and lower while there is a backlog.
    pub(super) proof fn lemma_rec_step_w(o: Connection, c: Connection)
        requires
            c.rec_w() <= o.rec_w(),
            o.rec_backlog_spec() ==> c.rec_w() < o.rec_w(),
        ensures
            conn_rec_step(o.view_spec(), c.view_spec()),
            c.rec_measure_spec() <= o.rec_measure_spec(),
            o.rec_backlog_spec() ==> c.rec_measure_spec() < o.rec_measure_spec(),
    {
        o.lemma_rec_view();
        c.lemma_rec_view();
    }

    /// `rs_kept` composes.
    pub proof fn lemma_rs_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rs_kept(a, b),
            Connection::rs_kept(b, c),
        ensures
            Connection::rs_kept(a, c),
    {
    }

    /// `rs_kept` is reflexive.
    pub proof fn lemma_rs_kept_refl(a: Connection)
        ensures
            Connection::rs_left(a, a),
            Connection::rs_kept(a, a),
    {
    }

    /// The recovery's backlog and weight depend on `rs` alone.
    pub(super) proof fn lemma_rec_same(a: Connection, b: Connection)
        requires
            a.rs == b.rs,
            a.phase_spec() == b.phase_spec(),
        ensures
            a.rec_backlog_spec() == b.rec_backlog_spec(),
            a.rec_w() == b.rec_w(),
    {
    }

    /// The recovery's work, by part: the pump's and a Closed connection's 1-RTT records left (N8).
    pub(super) proof fn lemma_rec_parts(&self)
        ensures
            self.rec_backlog_spec() == (self.rec_pump_spec() || self.rec_left_spec()),
            self.rec_pump_spec() == rec_has_backlog(self.rs.view()),
            self.rec_left_spec() == rec_one_rtt_left(self.phase_spec() is Closed, self.rs.view()),
    {
    }

    /// `rec_backlog_spec` is `rec_has_backlog` of the recovery's view.
    pub(super) proof fn lemma_rec_backlog_rs(&self)
        ensures
            self.rec_pump_spec() == rec_has_backlog(self.rs.view()),
    {
    }
}

} // verus!
