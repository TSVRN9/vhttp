//! What `conn_inv` says of every datagram sent (`out_log`), in the RFC's terms, whatever happened to the streams since: the
//! packet numbers, the client's credit, and where a stream was reset. Spec only; `Connection::lemma_sent_log` (conn/ev.rs) proves them from `wf`.
use vstd::prelude::*;

use super::conn_view::*;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use super::grants::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{log_frames, log_pns};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::streams::{is_blocked, tx_init};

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

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.4
//# Final Size:  A variable-length integer indicating the final size of
//# the stream by the RESET_STREAM sender, in units of bytes; see
//# Section 4.5.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send a STREAM or
//# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
//# any terminal state -- that is, after sending a RESET_STREAM frame.
/// Of the frames `fs`, in the order sent: a RESET_STREAM's final size is exactly how far its stream was sent, and no STREAM
/// frame follows its stream's RESET_STREAM (§3.3; nor a STREAM_DATA_BLOCKED, `unblocked`).
pub open spec fn resets_ok(fs: Seq<SpecFrame>) -> bool {
    &&& forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> final_size
        == rfc_high(fs.take(i), stream_id))
    &&& forall|i: int, k: int| 0 <= k < i < fs.len() ==> (#[trigger] fs[i] matches SpecFrame::Stream { stream_id, .. } ==> !reset_of(#[trigger] fs[k], stream_id))
}

/// `f` resets stream `id`.
pub open spec fn reset_of(f: SpecFrame, id: u64) -> bool {
    f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id
}

/// `fs` holds no DATA_BLOCKED, STREAM_DATA_BLOCKED or STREAMS_BLOCKED frame.
pub open spec fn unblocked(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !is_blocked(#[trigger] fs[i])
}

/// `resets_ok` of every frame ever sent, streams since removed included, and none of them reports a limit reached.
#[verifier::opaque]
pub open spec fn resets_exact(v: SpecConn) -> bool {
    resets_ok(log_frames(v.out_log)) && unblocked(log_frames(v.out_log))
}

/// Nothing sent.
pub proof fn lemma_sent_none(v: SpecConn)
    requires
        v.out_log.len() == 0,
    ensures
        pns_once(v),
        sent_within(v),
        resets_exact(v),
{
    reveal(resets_exact);
    reveal(pns_once);
    reveal(sent_within);
    reveal_with_fuel(log_pns, 1);
}

} // verus!
