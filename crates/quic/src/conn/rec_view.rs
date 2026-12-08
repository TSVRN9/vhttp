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
        Some(r) => rec_has_backlog(r),
        None => false,
    }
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
}

/// An op that does not send leaves the recovery's weight no higher (QC6CUT2-R3): batching, a pump step, a discard
/// (`api::recovery::rec_weight`).
#[verifier::opaque]
pub open spec fn conn_rec_kept(old: SpecConn, new: SpecConn) -> bool {
    v_rec_measure(new) <= v_rec_measure(old)
}

/// `rs` records nothing yet (`wf_pn`'s tie, QC6A2-R10): no record in any store, no batch, no teardown node. The
/// cutover that sends on `rs` and pumps it replaces this tie. Opaque: `reveal(wf_pn)` sites never unfold it.
#[verifier::opaque]
pub open spec fn rs_idle(rs: Option<RecSpaces>) -> bool {
    rs matches Some(r) ==> {
        &&& r.view().backlog.len() == 0
        &&& r.view().teardown == 0
        &&& forall|k: PacketKind| #[trigger] r.store(k).ents().len() == 0
    }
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
        match self.rs {
            Some(r) => rec_has_backlog(r.view()),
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
        }
        match &self.rs {
            Some(r) => r.has_backlog_core(),
            None => false,
        }
    }

    /// `lemma_rec_idle` for specs outside conn: no recovery backlog, a zero measure (the tie, until the cutover).
    pub proof fn lemma_rec_idle_c(&self)
        requires
            self.wf(),
        ensures
            !self.rec_backlog_spec(),
            self.rec_measure_spec() == 0,
    {
        self.lemma_rec_idle();
        self.lemma_rec_view();
    }

    /// A well-formed connection's recovery has no backlog and a zero measure (the tie, until the cutover).
    pub proof fn lemma_rec_idle(&self)
        requires
            self.wf(),
        ensures
            !v_rec_backlog(self.view_spec()),
            v_rec_measure(self.view_spec()) == 0,
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        if let Some(r) = self.rs {
            assert(self.view_spec().rs == Some(r.view()));
            assert(rs_idle(self.rs));
            reveal(rs_idle);
            assert(r.view().backlog =~= Seq::empty());
            r.lemma_wf();
            let v = r.view();
            assert forall|k: PacketKind| #[trigger] r.store(k).ents().len() == 0 by {}
            assert(v.space_count[0] == 0 && v.space_count[1] == 0 && v.space_count[2] == 0) by {
                assert(store_link(v, PacketKind::Initial, recs_view(r.store(PacketKind::Initial).ents())));
                assert(store_link(v, PacketKind::Handshake, recs_view(r.store(PacketKind::Handshake).ents())));
                assert(store_link(v, PacketKind::OneRtt, recs_view(r.store(PacketKind::OneRtt).ents())));
                assert(recs_view(r.store(PacketKind::Initial).ents()).len() == 0);
                assert(recs_view(r.store(PacketKind::Handshake).ents()).len() == 0);
                assert(recs_view(r.store(PacketKind::OneRtt).ents()).len() == 0);
            }
            assert(stale_left(v) == 0);
        }
    }

    /// Any op between well-formed connections takes `conn_rec_step` (both measures are 0 under the tie).
    pub proof fn lemma_rec_step(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
        ensures
            conn_rec_step(o.view_spec(), c.view_spec()),
    {
        o.lemma_rec_idle();
        c.lemma_rec_idle();
    }
}

/// `take_pn_at` keeps the tie: it changes no view and no store's records.
pub proof fn lemma_rs_idle_take(r0: RecSpaces, r1: RecSpaces, k: PacketKind)
    requires
        rs_idle(Some(r0)),
        r1.view() == r0.view(),
        r1.others_same(r0, k),
        r1.store(k).ents() == r0.store(k).ents(),
    ensures
        rs_idle(Some(r1)),
{
    reveal(rs_idle);
    assert forall|k2: PacketKind| #[trigger] r1.store(k2).ents().len() == 0 by {
        if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
            assert(r1.store(k2) == r0.store(k2));
        } else {
            assert(k2 == k);
        }
    }
}

/// `add_path_core` keeps the tie: the stores and the backlog are as they were.
pub proof fn lemma_rs_idle_path(r0: RecSpaces, r1: RecSpaces)
    requires
        rs_idle(Some(r0)),
        r1.view().backlog == r0.view().backlog,
        r1.view().teardown == r0.view().teardown,
        forall|k: PacketKind| #[trigger] r1.store(k) == r0.store(k),
    ensures
        rs_idle(Some(r1)),
{
    reveal(rs_idle);
}

/// A discard keeps the tie: the space's store had no record, so no teardown node is added, and no batch.
pub proof fn lemma_rs_idle_discard(r0: RecSpaces, r1: RecSpaces, k: PacketKind)
    requires
        rs_idle(Some(r0)),
        crate::api::recovery::rec_step_discard(r0.view(), r1.view(), k, r0.store(k).ents().len()),
        r1.others_same(r0, k),
        r1.store(k).ents().len() == 0,
    ensures
        rs_idle(Some(r1)),
{
    reveal(rs_idle);
    assert(r0.store(k).ents().len() == 0);
    assert forall|k2: PacketKind| #[trigger] r1.store(k2).ents().len() == 0 by {
        if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
            assert(r1.store(k2) == r0.store(k2));
        } else {
            assert(k2 == k);
        }
    }
}

} // verus!
