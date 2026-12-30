//! An ended connection's state goes (RFC 9000 §10.2): what is left to free of a Closed connection (`conn_left`), the
//! pumps' measure, is nothing exactly when the pumps have nothing to do (`conn_left_ok`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{bl_count, bl_count_s, left_of, rec_has_backlog, rec_weight, sp, stale_left, stale_left_s};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::rec_view::{rec_one_rtt_left, v_rec_backlog, v_rec_measure};

verus! {

/// What is left to free of a connection that is no longer Open: D13's measure at the connection.
pub open spec fn conn_left(v: SpecConn) -> nat {
    v.v_crypto_backlog() + v.v_rx_measure() + v_rec_measure(v)
}

/// A Closed, retired connection has nothing left to free exactly when no pump has work on it.
#[verifier::opaque]
pub open spec fn conn_left_ok(v: SpecConn) -> bool {
    v.v_phase_spec() is Closed && v.v_closed_retired() ==> {
        &&& conn_left(v) == 0 <==> !v.v_td_pending() && !v_rec_backlog(v)
        // Closed teardown: the recovery's part alone, whatever teardown is left.
        &&& v_rec_measure(v) == 0 <==> !v_rec_backlog(v)
    }
}

/// A retired connection has no stream event left to hand up (N8, RFC 9000 §10.2).
pub proof fn lemma_retired_events(v: SpecConn)
    ensures
        v.v_closed_retired() ==> v.v_events_spec().len() == 0,
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closed_retired(v);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v);
}

/// The recovery's weight is zero exactly when it has no batch, no teardown node and no record in flight.
proof fn lemma_weight_zero(r: SpecRecovery)
    requires
        crate::api::recovery::rec_inv(r),
        crate::api::recovery_inv::rec_acct(r),
    ensures
        rec_weight(r) == 0 <==> !rec_has_backlog(r) && r.space_count[0] == 0 && r.space_count[1] == 0
            && r.space_count[2] == 0,
{
    if r.backlog.len() > 0 {
        let b = r.backlog[0];
        let k = crate::api::recovery_inv::kind_of(b.space as int);
        assert(sp(k) == b.space);
        assert(left_of(b).len() > 0);
        assert(bl_count(r, k) <= r.space_count[sp(k)]);
        reveal_with_fuel(bl_count_s, 2);
        reveal_with_fuel(stale_left_s, 2);
    } else {
        assert(stale_left(r) == 0);
    }
}

impl Connection {
    /// `conn_left_ok` from `wf`: a retired connection's Initial and Handshake spaces are discarded, and hold no record.
    pub(super) proof fn lemma_left_ok(&self)
        requires
            self.wf(),
        ensures
            conn_left_ok(self.view_spec()),
    {
        reveal(conn_left_ok);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_rx_measure();
        super::bridge::lemma_bridge_crypto_backlog();
        super::bridge::lemma_bridge_closed_retired();
        super::bridge::lemma_bridge_td_pending();
        self.lemma_rec_view();
        self.lemma_rec_parts();
        if self.phase_spec() is Closed && self.closed_retired() {
            reveal(parts::wf_parts);
            reveal(parts::wf_streams);
            reveal(parts::wf_pn);
            assert(self.wf_streams());
            assert(self.wf_pn());
            let r = self.rs.view();
            self.rs.lemma_wf();
            lemma_weight_zero(r);
            let (i, h) = (PacketKind::Initial, PacketKind::Handshake);
            assert(crate::rec_link::store_link(r, i, crate::sent_store::recs_view(self.rs.store(i).ents())));
            assert(crate::rec_link::store_link(r, h, crate::sent_store::recs_view(self.rs.store(h).ents())));
            assert(self.crypto_held(i) == 0 && self.crypto_held(h) == 0 && self.crypto_held(PacketKind::OneRtt) == 0);
            crate::crypto_stream::lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
            if let Some(d) = self.dead {
                d.lemma_measure();
            }
            if !rec_has_backlog(r) {
                assert(bl_count(r, i) == 0 && bl_count(r, h) == 0);
            }
            assert(rec_one_rtt_left(true, r) == (r.space_gen[2] == 0 && r.space_count[2] > 0));
            assert(r.space_gen[2] > 0 ==> r.space_count[2] == 0);
        }
    }
}

} // verus!
