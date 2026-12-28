//! The table of packets sent is full and a PATH_RESPONSE is owed (row echo-held-records, ruled 2026-12-28). A response may take
//! the records kept for probes, but not the last one: with all `MAX_RECORDS` in flight none is free, and no packet of it goes until the
//! client acknowledges one. RFC 9000 §8.2.2 lets only congestion control delay it, so the glue ends the connection instead
//! (`table_stuck`). Recovery's queue is empty then, so every record is of a packet in flight.
use super::*;
use crate::api::recovery::MAX_RECORDS;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::rec_has_backlog;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;

verus! {

/// Open, every record of a packet in flight, and a PATH_RESPONSE queued on a path.
pub open spec fn conn_table_stuck(v: SpecConn) -> bool {
    &&& v.v_phase_spec() is Open
    &&& v.rs matches Some(r) && r.records_total >= MAX_RECORDS && !rec_has_backlog(r)
    &&& exists|p: PathId| #[trigger] owed_ch(v, p) > 0
}

impl Connection {
    /// Whether the connection is `conn_table_stuck`: `MAX_PATHS` paths are looked at, no more.
    pub(super) fn table_stuck_b(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == conn_table_stuck(self.view_spec()),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            reveal(Connection::phase_spec);
            super::bridge::lemma_bridge_stuck(*self);
            self.paths.lemma_wf();
        }
        if !matches!(self.lc.phase(), Phase::Open) || !self.rs.table_full_core() || self.rs.has_backlog_core() {
            return false;
        }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                self.paths.wf(),
                self.phase_spec() is Open,
                self.rs.view().records_total >= MAX_RECORDS,
                !rec_has_backlog(self.rs.view()),
                n == self.paths.ids().len(),
                i <= n,
                forall|j: int| 0 <= j < i ==> self.paths.path(#[trigger] self.paths.ids()[j]).responses.len() == 0,
            decreases n - i,
        {
            let q = self.paths.id_at(i);
            assert(self.paths.has(q)) by {
                assert(self.paths.ids()[i as int] == q);
            }
            if self.paths.has_response(q) {
                proof {
                    super::bridge::lemma_bridge_stuck(*self);
                    assert(owed_ch(self.view_spec(), q) > 0);
                }
                return true;
            }
            i += 1;
        }
        assert forall|p: PathId| #[trigger] owed_ch(self.view_spec(), p) == 0 by {
            super::bridge::lemma_bridge_stuck(*self);
            if self.paths.has(p) {
                let j = choose|j: int| 0 <= j < self.paths.ids().len() && self.paths.ids()[j] == p;
                assert(self.paths.ids()[j] == p);
            }
        }
        false
    }
}

} // verus!
