//! The bytes each call of `ConnApi` asks the allocator for (row mem-turn-peak), from the forms its budgeted twin states in
//! the sizes of its nodes and slots to the caps of `api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;

verus! {

/// Each twin's constant within its cap, at the sizes rustc gives the types.
pub(super) proof fn lemma_conn_asks()
    requires
        sized(),
    ensures
        m_conn_new() + crate::api::recovery::rec_new_ask() <= m_c_accept(0),
        6 * node_bytes::<crate::sent::SentRecord>() + 32 + 2 * crate::ask::m_cid() <= m_c_timeout(),
        2 * CRYPTO_SEND_CAP <= m_c_crypto_write(),
        2 * STREAM_SEND_CAP + crate::streams::entry_node() + 12 * node_bytes::<()>() <= m_c_write(0),
        crate::ask::m_cid() <= m_c_params(),
        2 * (m_pns() + crate::ask::m_cid()) + 32 <= m_c_complete(),
        6 * node_bytes::<()>() <= m_c_small(),
        3 * m_pns() + 2 * crate::ask::m_cid() <= m_c_small(),
        6 * node_bytes::<()>() + B_PUMP + rec_ask() <= m_c_backlog(),
{
    lemma_sized();
    assert(m_conn_new() <= 0x5000) by (compute);
    assert(m_pns() == 528) by (compute);
}

/// `poll_stream_events` on `n` events.
pub(super) proof fn lemma_events_ask(n: nat)
    requires
        sized(),
        n <= EV_CAP,
    ensures
        n * (3 * slot_bytes::<StreamEvent>() + 6 * node_bytes::<()>()) <= m_c_events(),
{
    lemma_sized();
    let x = 3 * slot_bytes::<StreamEvent>() + 6 * node_bytes::<()>();
    assert(n * x <= 336 * 312) by (nonlinear_arith)
        requires
            n <= 336,
            x <= 312,
    ;
}

/// `poll_cid_updates` with `n` updates queued.
pub(super) proof fn lemma_cids_ask(n: nat)
    requires
        sized(),
        n <= CID_UPDATES_CAP,
    ensures
        3 * ((n + 2 * PEER_CID_CAP) * slot_bytes::<CidUpdate>()) + PEER_CID_CAP * slot_bytes::<[u8; 16]>() <= m_c_cids(),
{
    lemma_sized();
    let (k, x) = (n + 2 * PEER_CID_CAP, slot_bytes::<CidUpdate>());
    assert(k * x <= 34 * 32) by (nonlinear_arith)
        requires
            k <= 34,
            x <= 32,
    ;
}

} // verus!
