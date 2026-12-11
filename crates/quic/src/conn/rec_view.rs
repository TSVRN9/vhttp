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
/// (`api::recovery::rec_weight`).
#[verifier::opaque]
pub open spec fn conn_rec_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& (new.rs is Some) == (old.rs is Some)
}

/// `rs_kept` is `conn_rec_kept` over the views. Broadcast inside conn only (the modules that ensure it), so the
/// relation stays opaque to quictls.
pub proof fn lemma_rs_kept_view(o: Connection, c: Connection)
    requires
        Connection::rs_kept(o, c),
    ensures
        #[trigger] conn_rec_kept(o.view_spec(), c.view_spec()),
{
    reveal(conn_rec_kept);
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
    ensures
        conn_rec_kept(a, b),
{
    reveal(conn_rec_kept);
}

impl Connection {
    /// What an op that does not send leaves of the budgeted chain's recovery (QC6CUT2-R3): its presence, and its
    /// weight no higher. `conn_rec_kept` over the views.
    pub open(super) spec fn rs_kept(o: Connection, c: Connection) -> bool {
        &&& c.budgeted() == o.budgeted()
        &&& c.rec_w() <= o.rec_w()
    }

    /// `rec_measure_spec`, readable in conn.
    pub open(super) spec fn rec_w(&self) -> nat {
        match self.rs {
            Some(r) => rec_weight(r.view()),
            None => 0,
        }
    }

    /// `v_rec_backlog` of the view, for specs outside conn (quictls's `has_backlog_spec`).
    pub closed spec fn rec_backlog_spec(&self) -> bool {
        self.rec_pump_spec() || self.rec_left_spec()
    }

    /// The recovery pump's own work (D18's `rec_has_backlog`).
    pub closed spec fn rec_pump_spec(&self) -> bool {
        match self.rs {
            Some(r) => rec_has_backlog(r.view()),
            None => false,
        }
    }

    /// N8: a Closed connection's 1-RTT records not yet moved to the teardown (`rec_one_rtt_left`).
    pub closed spec fn rec_left_spec(&self) -> bool {
        match self.rs {
            Some(r) => rec_one_rtt_left(self.phase_spec() is Closed, r.view()),
            None => false,
        }
    }

    /// `v_rec_measure` of the view, for specs outside conn (quictls's `backlog_measure`).
    pub closed spec fn rec_measure_spec(&self) -> nat {
        match self.rs {
            Some(r) => rec_weight(r.view()),
            None => 0,
        }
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
        match &self.rs {
            Some(r) => r.has_backlog_core() || (closed && r.space_live(PacketKind::OneRtt) && r.space_count_core(
                PacketKind::OneRtt,
            ) > 0),
            None => false,
        }
    }

    /// The pump's progress over the views (`conn_rec_step`): the weight no higher, and lower while there is a backlog.
    pub(super) proof fn lemma_rec_step_w(o: Connection, c: Connection)
        requires
            c.rec_w() <= o.rec_w(),
            o.rec_backlog_spec() ==> c.rec_w() < o.rec_w(),
            c.budgeted() == o.budgeted(),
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
            self.rs matches Some(r) ==> self.rec_pump_spec() == rec_has_backlog(r.view()),
            self.rs matches Some(r) ==> self.rec_left_spec() == rec_one_rtt_left(self.phase_spec() is Closed, r.view()),
            self.rs is None ==> !self.rec_pump_spec() && !self.rec_left_spec(),
    {
    }

    /// `rec_backlog_spec` is `rec_has_backlog` of the recovery's view.
    pub(super) proof fn lemma_rec_backlog_rs(&self)
        ensures
            self.rs matches Some(r) ==> self.rec_pump_spec() == rec_has_backlog(r.view()),
            self.rs is None ==> !self.rec_pump_spec() && !self.rec_backlog_spec(),
    {
    }

    /// A connection without the budgeted chain's recovery has no recovery backlog and a zero measure (QC6CUT2-R4: the
    /// pre-cutover `pump_backlog` and `retire_closed` run on those only).
    pub proof fn lemma_rec_none_c(&self)
        requires
            !self.budgeted(),
        ensures
            !self.rec_backlog_spec(),
            self.rec_measure_spec() == 0,
    {
        self.lemma_rec_view();
    }
}

/// `rs_kept` is the measure's: the budgeted chain stays and the recovery's measure does not rise (for specs outside
/// conn: quictls's `backlog_measure`). A broadcast, so the sequence of calls composes without a lemma call per step.
pub broadcast proof fn lemma_rs_kept_measure(a: Connection, c: Connection)
    requires
        #[trigger] Connection::rs_kept(a, c),
    ensures
        c.budgeted() == a.budgeted(),
        c.rec_measure_spec() <= a.rec_measure_spec(),
{
}

} // verus!
