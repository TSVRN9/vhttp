//! What `conn_inv` says of every datagram sent (`out_log`), in the RFC's terms, whatever happened to the streams since: the
//! packet numbers, and the client's credit. Spec only; `Connection::lemma_sent_log` (conn/ev.rs) proves both from `wf`.
use vstd::prelude::*;

use super::conn_view::*;
#[cfg(verus_keep_ghost)]
use super::grants::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{log_frames, log_pns};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::streams::tx_init;

verus! {

/// The logged packet numbers of each space only grow, so none is used twice.
#[verifier::opaque]
pub open spec fn pns_once(v: SpecConn) -> bool {
    forall|k: PacketKind, i: int, j: int|
        #![trigger log_pns(v.out_log, k)[i], log_pns(v.out_log, k)[j]]
        0 <= i < j < log_pns(v.out_log, k).len() ==> log_pns(v.out_log, k)[i] < log_pns(v.out_log, k)[j]
}

/// While the streams are there, every byte of stream data ever sent is within the client's credit: its transport parameters
/// (§18.2) and the MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS frames received (`Streams::grants_spec`; that they were received
/// is `credit::lemma_credit_dgram`). Streams since removed count (§19.9).
#[verifier::opaque]
pub open spec fn sent_within(v: SpecConn) -> bool {
    v.streams.streams matches Some(s) ==> {
        let g = s.grants_spec();
        let fs = log_frames(v.out_log);
        &&& rfc_high_all(fs) <= rfc_max_data(g.fs, g.data)
        &&& forall|id: u64| #[trigger] rfc_high(fs, id) > 0 ==> {
            &&& rfc_high(fs, id) <= rfc_max_stream_data(g.fs, id, tx_init(id, g.bidi, g.uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g.fs, false, g.streams)
            &&& id % 4 == 0 || id % 4 == 3
        }
    }
}

/// Nothing sent.
pub proof fn lemma_sent_none(v: SpecConn)
    requires
        v.out_log.len() == 0,
    ensures
        pns_once(v),
        sent_within(v),
{
    reveal(pns_once);
    reveal(sent_within);
    reveal_with_fuel(log_pns, 1);
}

} // verus!
