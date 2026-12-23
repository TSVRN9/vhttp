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

/// The credit frames of `g`, in order.
pub open spec fn credits(g: Seq<SpecFrame>) -> Seq<SpecFrame>
    decreases g.len(),
{
    if g.len() == 0 {
        Seq::empty()
    } else {
        granted(credits(g.drop_last()), g.last())
    }
}

/// Only credit frames move a limit: over the frames received or over the credit frames among them, it is the same.
pub proof fn lemma_credits_limits(g: Seq<SpecFrame>, id: u64, b: bool, m: u64)
    ensures
        rfc_max_data(credits(g), m) == rfc_max_data(g, m),
        rfc_max_stream_data(credits(g), id, m) == rfc_max_stream_data(g, id, m),
        rfc_max_streams(credits(g), b, m) == rfc_max_streams(g, b, m),
    decreases g.len(),
{
    if g.len() > 0 {
        let c = credits(g.drop_last());
        lemma_credits_limits(g.drop_last(), id, b, m);
        assert(c.push(g.last()).drop_last() =~= c);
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

/// The end of the data a frame carries or declares for stream `id` (RFC 9000 §4.5's final size included).
pub open spec fn end_on(f: SpecFrame, id: u64) -> nat {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => (offset + data.len()) as nat,
        SpecFrame::ResetStream { stream_id, final_size, .. } if stream_id == id => final_size as nat,
        _ => 0,
    }
}

/// The largest offset of a sequence's two parts.
pub proof fn lemma_high_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    ensures
        rfc_high(a + b, id) == if rfc_high(a, id) > rfc_high(b, id) { rfc_high(a, id) } else { rfc_high(b, id) },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_high_cat(a, b.drop_last(), id);
    }
}

/// The largest offset is that of one of the frames.
pub proof fn lemma_high_le(fs: Seq<SpecFrame>, id: u64, m: nat)
    requires
        forall|i: int| 0 <= i < fs.len() ==> end_on(#[trigger] fs[i], id) <= m,
    ensures
        rfc_high(fs, id) <= m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let q = fs.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies end_on(#[trigger] q[i], id) <= m by {
            assert(q[i] == fs[i]);
        }
        lemma_high_le(q, id, m);
        assert(end_on(fs[fs.len() - 1], id) <= m);
    }
}

/// The stream whose flow control a frame spends.
pub open spec fn stream_of(f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Stream { stream_id, .. } | SpecFrame::ResetStream { stream_id, .. } => Some(stream_id),
        _ => None,
    }
}

/// The largest offset `fs` reach on stream `id`.
pub open spec fn rfc_high(fs: Seq<SpecFrame>, id: u64) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let (q, e) = (rfc_high(fs.drop_last(), id), end_on(fs.last(), id));
        if e > q {
            e
        } else {
            q
        }
    }
}

/// `fs` have a STREAM or RESET_STREAM frame of stream `id`, whatever it carries.
pub open spec fn on_stream(fs: Seq<SpecFrame>, id: u64) -> bool
    decreases fs.len(),
{
    fs.len() > 0 && (stream_of(fs.last()) == Some(id) || on_stream(fs.drop_last(), id))
}

pub proof fn lemma_on_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    ensures
        on_stream(a + b, id) == (on_stream(a, id) || on_stream(b, id)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_on_cat(a, b.drop_last(), id);
    }
}

/// Some frame is the stream's.
pub proof fn lemma_on_where(fs: Seq<SpecFrame>, id: u64) -> (i: int)
    requires
        on_stream(fs, id),
    ensures
        0 <= i < fs.len(),
        stream_of(fs[i]) == Some(id),
    decreases fs.len(),
{
    if stream_of(fs.last()) == Some(id) {
        fs.len() - 1
    } else {
        lemma_on_where(fs.drop_last(), id)
    }
}

/// An offset reached is a frame's.
pub proof fn lemma_on_high(fs: Seq<SpecFrame>, id: u64)
    ensures
        rfc_high(fs, id) > 0 ==> on_stream(fs, id),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_on_high(fs.drop_last(), id);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
//# The sum of
//# the final sizes on all streams -- including streams in terminal
//# states -- MUST NOT exceed the value advertised by a receiver.
/// The sum over all streams of the largest offsets `fs` reach: what connection flow control counts.
pub open spec fn rfc_high_all(fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let q = fs.drop_last();
        rfc_high_all(q) + match stream_of(fs.last()) {
            Some(id) => (rfc_high(fs, id) - rfc_high(q, id)) as nat,
            None => 0,
        }
    }
}

/// The sum of a finite map's values.
pub open spec fn ends_sum(m: Map<u64, nat>) -> nat
    decreases m.dom().len(),
    when m.dom().finite()
{
    if m.dom().len() == 0 {
        0
    } else {
        let k = m.dom().choose();
        m[k] + ends_sum(m.remove(k))
    }
}

/// Any key may be summed first.
pub proof fn lemma_ends_remove(m: Map<u64, nat>, k: u64)
    requires
        m.dom().finite(),
        m.contains_key(k),
    ensures
        ends_sum(m) == m[k] + ends_sum(m.remove(k)),
    decreases m.dom().len(),
{
    let c = m.dom().choose();
    assert(m.dom().contains(k));
    assert(m.dom().len() > 0) by {
        if m.dom().len() == 0 {
            assert(m.dom() =~= Set::<u64>::empty());
        }
    }
    assert(m.dom().contains(c));
    if c != k {
        assert(m.remove(c).dom() =~= m.dom().remove(c));
        assert(m.remove(k).dom() =~= m.dom().remove(k));
        lemma_ends_remove(m.remove(c), k);
        lemma_ends_remove(m.remove(k), c);
        assert(m.remove(c).remove(k) =~= m.remove(k).remove(c));
    }
}

/// One value set anew.
pub proof fn lemma_ends_insert(m: Map<u64, nat>, k: u64, v: nat)
    requires
        m.dom().finite(),
    ensures
        m.insert(k, v).dom().finite(),
        ends_sum(m.insert(k, v)) + (if m.contains_key(k) { m[k] } else { 0 }) == ends_sum(m) + v,
{
    let t = m.insert(k, v);
    assert(t.dom() =~= m.dom().insert(k));
    lemma_ends_remove(t, k);
    if m.contains_key(k) {
        lemma_ends_remove(m, k);
        assert(t.remove(k) =~= m.remove(k));
    } else {
        assert(t.remove(k) =~= m);
    }
}

/// A larger map has the larger sum.
pub proof fn lemma_ends_le(a: Map<u64, nat>, b: Map<u64, nat>)
    requires
        a.dom().finite(),
        b.dom().finite(),
        forall|k: u64| #[trigger] a.contains_key(k) && a[k] > 0 ==> b.contains_key(k) && a[k] <= b[k],
    ensures
        ends_sum(a) <= ends_sum(b),
    decreases a.dom().len(),
{
    if a.dom().len() > 0 {
        let k = a.dom().choose();
        assert(a.dom().contains(k)) by {
            if forall|x: u64| !a.dom().contains(x) {
                assert(a.dom() =~= Set::<u64>::empty());
            }
        }
        assert(a.contains_key(k));
        assert(a.remove(k).dom() =~= a.dom().remove(k));
        if b.contains_key(k) {
            assert(b.remove(k).dom() =~= b.dom().remove(k));
            lemma_ends_remove(b, k);
            assert forall|x: u64| #[trigger] a.remove(k).contains_key(x) && a.remove(k)[x] > 0 implies b.remove(k).contains_key(x)
                && a.remove(k)[x] <= b.remove(k)[x] by {
                assert(a.contains_key(x));
            }
            lemma_ends_le(a.remove(k), b.remove(k));
        } else {
            assert forall|x: u64| #[trigger] a.remove(k).contains_key(x) && a.remove(k)[x] > 0 implies b.contains_key(x)
                && a.remove(k)[x] <= b[x] by {
                assert(a.contains_key(x));
            }
            lemma_ends_le(a.remove(k), b);
        }
    }
}

/// The largest offsets of the streams `fs` name.
pub open spec fn highs(fs: Seq<SpecFrame>) -> Map<u64, nat>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Map::empty()
    } else {
        match stream_of(fs.last()) {
            Some(id) => highs(fs.drop_last()).insert(id, rfc_high(fs, id)),
            None => highs(fs.drop_last()),
        }
    }
}

proof fn lemma_highs(fs: Seq<SpecFrame>)
    ensures
        highs(fs).dom().finite(),
        forall|id: u64| #[trigger] highs(fs).contains_key(id) ==> highs(fs)[id] == rfc_high(fs, id),
        forall|id: u64| !#[trigger] highs(fs).contains_key(id) ==> rfc_high(fs, id) == 0,
        rfc_high_all(fs) == ends_sum(highs(fs)),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let q = fs.drop_last();
        lemma_highs(q);
        if let Some(id) = stream_of(fs.last()) {
            lemma_ends_insert(highs(q), id, rfc_high(fs, id));
        }
        assert forall|j: u64| #[trigger] highs(fs).contains_key(j) implies highs(fs)[j] == rfc_high(fs, j) by {
            if stream_of(fs.last()) != Some(j) {
                assert(highs(q).contains_key(j));
            }
        }
        assert forall|j: u64| !#[trigger] highs(fs).contains_key(j) implies rfc_high(fs, j) == 0 by {
            assert(!highs(q).contains_key(j));
        }
    }
}

/// Frames that reach at most `m[id]` on each stream spend at most `m`'s sum.
pub proof fn lemma_high_all(fs: Seq<SpecFrame>, m: Map<u64, nat>)
    requires
        m.dom().finite(),
        forall|id: u64| #[trigger] rfc_high(fs, id) > 0 ==> m.contains_key(id) && rfc_high(fs, id) <= m[id],
    ensures
        rfc_high_all(fs) <= ends_sum(m),
{
    lemma_highs(fs);
    assert forall|k: u64| #[trigger] highs(fs).contains_key(k) && highs(fs)[k] > 0 implies m.contains_key(k) && highs(fs)[k] <= m[k] by {
        assert(rfc_high(fs, k) > 0);
    }
    lemma_ends_le(highs(fs), m);
}

} // verus!
