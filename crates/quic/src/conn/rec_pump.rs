//! QC6-CUT2 (ruling QC6CUT2-R1): the recovery pump's step on a connection. One record's descriptors are reported
//! per `backlog_step`; a record holds at most `MAX_REC_FRAMES` (D19: `SentRecord::rec_ok`), so the call's cost is a
//! constant (rule 7).
use super::*;

verus! {

/// The pump's part of a `backlog_step`: the pump (`x_rec(2)`), at most `MAX_REC_FRAMES` descriptors at `c_ack_part()`
/// each, and their removals (`(n_live + 1) · c_gc()` at most `(max_entries() + 1) · c_gc()`).
pub open spec fn c_pump_rec() -> nat {
    crate::api::cost::x_rec(2) + (max_entries() + 1) * c_gc() + (crate::sent::MAX_REC_FRAMES as nat) * c_ack_part()
}

/// One `backlog_step`: the streams' delivery and the teardown (`B_PUMP + c_dsome()`), and the recovery pump's.
pub open spec fn c_bstep() -> nat {
    B_PUMP as nat + c_dsome() + c_pump_rec()
}

/// `c_bstep()` is within `ConnApi::backlog_step`'s bound.
pub proof fn lemma_bstep_fits()
    ensures
        c_bstep() <= crate::api::cost::x_bstep(),
{
    crate::api::cost::lemma_conn_cost_values();
    crate::api::cost::lemma_rec_cost_values();
    assert(c_bstep() <= 0x14_0000) by (compute);
}

} // verus!
