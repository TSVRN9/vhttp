//! The credit a client gives us to send (RFC 9000 §4, §19.9 to §19.11): each limit is the largest value received, starting
//! from its transport parameter. Folds over the frames received, so a statement over the history can use the same ones.
use vstd::prelude::*;

use crate::frame::SpecFrame;

verus! {

/// MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS: the frames that give credit.
pub open spec fn is_grant(f: SpecFrame) -> bool {
    f is MaxData || f is MaxStreamData || f is MaxStreams
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# A sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do
//# not increase flow control limits.
/// The connection's limit: the largest of `m` and the MAX_DATA frames in `fs`.
pub open spec fn rfc_max_data(fs: Seq<SpecFrame>, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = rfc_max_data(fs.drop_last(), m);
        match fs.last() {
            SpecFrame::MaxData(x) if x > r => x,
            _ => r,
        }
    }
}

/// Stream `id`'s limit: the largest of `m` and the MAX_STREAM_DATA frames for it in `fs`.
pub open spec fn rfc_max_stream_data(fs: Seq<SpecFrame>, id: u64, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = rfc_max_stream_data(fs.drop_last(), id, m);
        match fs.last() {
            SpecFrame::MaxStreamData { stream_id, max } if stream_id == id && max > r => max,
            _ => r,
        }
    }
}

/// How many streams of one direction we may open: the largest of `m` and the MAX_STREAMS frames for it in `fs`.
pub open spec fn rfc_max_streams(fs: Seq<SpecFrame>, bidi: bool, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = rfc_max_streams(fs.drop_last(), bidi, m);
        match fs.last() {
            SpecFrame::MaxStreams { bidi: b, max } if b == bidi && max > r => max,
            _ => r,
        }
    }
}

/// The credit frames received so far, after frame `f`.
pub open spec fn granted(fs: Seq<SpecFrame>, f: SpecFrame) -> Seq<SpecFrame> {
    if is_grant(f) {
        fs.push(f)
    } else {
        fs
    }
}

/// No frame of `fs` names stream `id`: its limit is the initial one.
pub proof fn lemma_grants_none(fs: Seq<SpecFrame>, id: u64, m: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) matches SpecFrame::MaxStreamData { stream_id, .. } && stream_id == id),
    ensures
        rfc_max_stream_data(fs, id, m) == m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]) matches SpecFrame::MaxStreamData {
            stream_id,
            ..
        } && stream_id == id) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_grants_none(fs.drop_last(), id, m);
    }
}

} // verus!
