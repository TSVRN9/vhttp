//! STREAM flow control and final size above `RecvStream` (RFC 9000 §4.1, §4.5): the connection credit every stream
//! consumed (`conn_credit`), the limits we sent (`credits_sent`: what `poll_frames` returned is what is enforced), and
//! the two directions between a violation and the error `Streams` raises (`theorem_stream_fc`).
use super::*;

verus! {

/// Every stream id is below this.
pub open spec fn id_space() -> nat {
    0x1_0000_0000_0000_0000
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
//# All data sent in STREAM frames counts toward this limit.  The sum of
//# the final sizes on all streams -- including streams in terminal states
//# -- MUST NOT exceed the value advertised by a receiver.
/// The flow control credit the streams of id below `n` consumed, given each one's inputs `tr`: the sum of their final
/// sizes, else of their largest received offsets (`credit_before`, §4.5, §19.9), terminal and removed streams included.
pub open spec fn credit_sum(tr: spec_fn(u64) -> Seq<SpecRecvIn>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        credit_sum(tr, (n - 1) as nat) + credit_before(tr((n - 1) as u64))
    }
}

/// The inputs recorded in `rtr` for stream `j`: none before it opens.
spec fn rec_in(rtr: Map<u64, Seq<SpecRecvIn>>) -> spec_fn(u64) -> Seq<SpecRecvIn> {
    |j: u64|
        if rtr.contains_key(j) {
            rtr[j]
        } else {
            Seq::empty()
        }
}

/// `Streams::wf`'s anchor of the connection-level receive count (§4.5): it is the credit all streams consumed, removed
/// ones included, read off the frames received.
#[verifier::opaque]
pub(super) closed spec fn wf_credit(rtr: Map<u64, Seq<SpecRecvIn>>, conn_counted: nat) -> bool {
    conn_counted == credit_sum(rec_in(rtr), id_space())
}

/// `b` is `a` but for stream `x`: the sums differ by its credit.
proof fn lemma_credit_sum_at(a: spec_fn(u64) -> Seq<SpecRecvIn>, b: spec_fn(u64) -> Seq<SpecRecvIn>, x: u64, n: nat)
    requires
        n <= id_space(),
        forall|j: u64| j != x ==> #[trigger] b(j) == a(j),
    ensures
        credit_sum(b, n) + (if x < n {
            credit_before(a(x))
        } else {
            0
        }) == credit_sum(a, n) + (if x < n {
            credit_before(b(x))
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_credit_sum_at(a, b, x, (n - 1) as nat);
        let j = (n - 1) as u64;
        if j != x {
            assert(b(j) == a(j));
        }
    }
}

/// Each stream consumed as much in `a` as in `b`, but for `x`: the sums differ by its credit.
pub proof fn lemma_credit_moved(a: Streams, b: Streams, x: u64)
    requires
        forall|j: u64| j != x ==> credit_before(#[trigger] b.rx_trace(j)) == credit_before(a.rx_trace(j)),
    ensures
        b.conn_credit() + credit_before(a.rx_trace(x)) == a.conn_credit() + credit_before(b.rx_trace(x)),
{
    lemma_credit_sum_moved(|j: u64| a.rx_trace(j), |j: u64| b.rx_trace(j), x, id_space());
}

proof fn lemma_credit_sum_moved(a: spec_fn(u64) -> Seq<SpecRecvIn>, b: spec_fn(u64) -> Seq<SpecRecvIn>, x: u64, n: nat)
    requires
        n <= id_space(),
        forall|j: u64| j != x ==> credit_before(#[trigger] b(j)) == credit_before(a(j)),
    ensures
        credit_sum(b, n) + (if x < n { credit_before(a(x)) } else { 0 }) == credit_sum(a, n) + (if x < n {
            credit_before(b(x))
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_credit_sum_moved(a, b, x, (n - 1) as nat);
        let j = (n - 1) as u64;
        assert(j != x ==> credit_before(b(j)) == credit_before(a(j)));
    }
}

/// Every stream's term is within the sum.
proof fn lemma_credit_sum_ge(a: spec_fn(u64) -> Seq<SpecRecvIn>, x: u64, n: nat)
    requires
        x < n <= id_space(),
    ensures
        credit_before(a(x)) <= credit_sum(a, n),
    decreases n,
{
    if x < n - 1 {
        lemma_credit_sum_ge(a, x, (n - 1) as nat);
    } else {
        assert((n - 1) as u64 == x);
    }
}

proof fn lemma_credit_sum_zero(a: spec_fn(u64) -> Seq<SpecRecvIn>, n: nat)
    requires
        n <= id_space(),
        forall|j: u64| #[trigger] a(j) == Seq::<SpecRecvIn>::empty(),
    ensures
        credit_sum(a, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_credit_sum_zero(a, (n - 1) as nat);
        reveal(credit_before);
        assert(a((n - 1) as u64) == Seq::<SpecRecvIn>::empty());
        reveal_with_fuel(rfc_final_size, 1);
        reveal_with_fuel(stream_frames, 1);
        reveal_with_fuel(largest_received_offset, 1);
    }
}

/// No stream received anything.
pub proof fn lemma_credit_none(s: Streams)
    requires
        forall|j: u64| #[trigger] s.rx_trace(j) == Seq::<SpecRecvIn>::empty(),
    ensures
        s.conn_credit() == 0,
{
    lemma_credit_sum_zero(|j: u64| s.rx_trace(j), id_space());
}

/// No stream opened: nothing counted.
pub(super) proof fn lemma_wf_credit_new()
    ensures
        wf_credit(Map::empty(), 0),
{
    reveal(wf_credit);
    lemma_credit_sum_zero(rec_in(Map::empty()), id_space());
}

/// A stream opens with no input: nothing more is counted.
pub(super) proof fn lemma_wf_credit_open(rtr: Map<u64, Seq<SpecRecvIn>>, x: u64, c: nat)
    requires
        wf_credit(rtr, c),
        !rtr.contains_key(x),
    ensures
        wf_credit(rtr.insert(x, Seq::empty()), c),
{
    reveal(wf_credit);
    lemma_credit_sum_at(rec_in(rtr), rec_in(rtr.insert(x, Seq::empty())), x, id_space());
}

/// Stream `x`'s receiving part moved from `r0` to `r1`: the count moves by what `r1` counts past `r0`.
pub(super) proof fn lemma_wf_credit_step(rtr: Map<u64, Seq<SpecRecvIn>>, x: u64, r0: RecvStream, r1: RecvStream, c0: nat, c1: nat)
    requires
        wf_credit(rtr, c0),
        rtr.contains_key(x),
        rtr[x] == r0.trace(),
        r0.wf(),
        r1.wf(),
        c1 + counted(r0.rfc()) == c0 + counted(r1.rfc()),
    ensures
        wf_credit(rtr.insert(x, r1.trace()), c1),
{
    reveal(wf_credit);
    r0.lemma_wf();
    r1.lemma_wf();
    lemma_recv_anchor(r0.id_spec(), r0.window_spec(), r0.trace());
    lemma_recv_anchor(r1.id_spec(), r1.window_spec(), r1.trace());
    lemma_credit_sum_at(rec_in(rtr), rec_in(rtr.insert(x, r1.trace())), x, id_space());
}

// ---- The limits we sent ----

/// The largest maximum data we sent (§19.9): `m` before the frames `fs`, or a MAX_DATA value among them.
pub open spec fn max_data_after(m: u64, fs: Seq<SpecFrame>) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let p = max_data_after(m, fs.drop_last());
        match fs.last() {
            SpecFrame::MaxData(v) => if v > p {
                v
            } else {
                p
            },
            _ => p,
        }
    }
}

/// The largest maximum stream data we sent for stream `j` (§19.10): `m` before the frames `fs`, or a MAX_STREAM_DATA
/// value for `j` among them.
pub open spec fn max_stream_data_after(j: u64, m: nat, fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let p = max_stream_data_after(j, m, fs.drop_last());
        match fs.last() {
            SpecFrame::MaxStreamData { stream_id, max } => if stream_id == j && max > p {
                max as nat
            } else {
                p
            },
            _ => p,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.11
//# MAX_STREAMS frames that do not increase
//# the stream limit MUST be ignored.
/// The largest cumulative stream count we sent for peer streams of this type (§19.11): `m` before the frames `fs`, or
/// a MAX_STREAMS value for the type among them.
pub open spec fn max_streams_after(bidi: bool, m: u64, fs: Seq<SpecFrame>) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let p = max_streams_after(bidi, m, fs.drop_last());
        match fs.last() {
            SpecFrame::MaxStreams { bidi: b, max } => if b == bidi && max > p {
                max
            } else {
                p
            },
            _ => p,
        }
    }
}

/// Frame `f`, sent when the largest limits sent were `d` for the connection, `w(j)` for stream `j` and `m(b)` for the streams of each
/// type, lowers none (§4.1, §4.6), and gives credit only to a stream the client may open. We send no frame that says we are blocked.
pub open spec fn grant_fine(f: SpecFrame, d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64) -> bool {
    match f {
        SpecFrame::MaxData(v) => d <= v,
        SpecFrame::MaxStreams { bidi, max } => m(bidi) <= max,
        SpecFrame::MaxStreamData { stream_id, max } => w(stream_id) <= max && stream_id % 2 == 0 && stream_id / 4 < m(stream_id % 4 == 0),
        SpecFrame::DataBlocked(_) | SpecFrame::StreamDataBlocked { .. } | SpecFrame::StreamsBlocked { .. } => false,
        _ => true,
    }
}

/// Frame `i` of `fs` is `grant_fine` after those before it, from the limits `d`, `w` and `m`.
pub open spec fn grant_at(d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64, fs: Seq<SpecFrame>, i: int) -> bool {
    let p = fs.take(i);
    grant_fine(fs[i], max_data_after(d, p), |j: u64| max_stream_data_after(j, w(j), p), |b: bool| max_streams_after(b, m(b), p))
}

pub open spec fn grants_rise(d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64, fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> #[trigger] grant_at(d, w, m, fs, i)
}

/// `grants_rise` of `fs` from the limits the streams `s` enforce.
pub open spec fn grants_from_state(s: Streams, fs: Seq<SpecFrame>) -> bool {
    grants_rise(s.conn_recv_spec().limit_spec(), |j: u64| s.rx_spec(j).limit, |b: bool| s.peer_limit(b), fs)
}

/// From `s0` to `s1` the frames `fs` were returned to be sent, and the limits enforced moved exactly to what they
/// advertise: the connection's to the largest MAX_DATA, each stream's to its largest MAX_STREAM_DATA, each type's stream
/// count to its largest MAX_STREAMS. No limit is enforced before its frame is returned, and none returned is not
/// enforced. Nothing else frames are judged by moved: no stream received anything and we opened none.
#[verifier::opaque]
pub open spec fn credits_sent(s0: Streams, s1: Streams, fs: Seq<SpecFrame>) -> bool {
    &&& s1.conn_recv_spec().limit_spec() == max_data_after(s0.conn_recv_spec().limit_spec(), fs)
    &&& forall|j: u64| #[trigger]
        s1.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, fs)
    &&& forall|b: bool| #[trigger] s1.peer_limit(b) == max_streams_after(b, s0.peer_limit(b), fs)
    &&& forall|j: u64| rx_size_same(s0.rx_spec(j), #[trigger] s1.rx_spec(j))
    &&& local_uni_kept(s0, s1)
    &&& grants_kept(s0, s1)
    &&& got_kept(s0, s1)
    &&& tidy_kept(s0, s1)
    &&& grants_from_state(s0, fs)
    &&& grants_read(s0, fs)
}

/// More credit goes only to a stream of which bytes came (§4.1).
pub open spec fn grants_read(s: Streams, fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> ((#[trigger] fs[i]) matches SpecFrame::MaxStreamData { stream_id, .. } ==> crate::recv_stream::counted(s.rx_spec(stream_id)) > 0)
}

/// The same largest offset and final size (§4.5).
pub open spec fn rx_size_same(a: SpecRecv, b: SpecRecv) -> bool {
    b.high == a.high && b.final_size == a.final_size && stop_stays(a, b)
}

/// Every limit enforced is the same, and everything else frames are judged by.
pub open spec fn limits_kept(s1: Streams, s2: Streams) -> bool {
    peer_limits_kept(s1, s2) && rx_judges_kept(s1, s2) && local_uni_kept(s1, s2) && grants_kept(s1, s2) && got_kept(s1, s2)
}

/// ... and nothing more was sent.
pub open spec fn limits_same(s1: Streams, s2: Streams) -> bool {
    limits_kept(s1, s2) && told_same(s1, s2)
}

/// `credits_sent` and `told_sent` for `poll_frames`'s output `out` from index `n` on.
#[verifier::opaque]
pub(super) open spec fn credit_tx(s0: Streams, s: Streams, n: int, out: Seq<Frame>) -> bool {
    &&& credits_sent(s0, s, frames_view(out.skip(n)))
    // §13.3: what more counts as sent, they say.
    &&& told_sent(s0, s, frames_view(out.skip(n)))
}

/// Nothing returned, nothing moved.
pub(super) proof fn lemma_credit_tx_none(s: Streams, n: int, out: Seq<Frame>)
    requires
        n == out.len(),
    ensures
        credit_tx(s, s, n, out),
{
    lemma_tidy_refl(s);
    reveal(credit_tx);
    reveal(credits_sent);
    assert(frames_view(out.skip(n)) =~= Seq::<SpecFrame>::empty());
}

/// `credit_tx` at the end of `poll_frames`.
pub(super) proof fn lemma_credit_tx_final(s0: Streams, s: Streams, n: int, out: Seq<Frame>)
    requires
        credit_tx(s0, s, n, out),
    ensures
        credits_sent(s0, s, frames_view(out.skip(n))),
        told_sent(s0, s, frames_view(out.skip(n))),
{
    reveal(credit_tx);
}

/// Frames that advertise no limit move none.
proof fn lemma_after_none(j: u64, bidi: bool, m: u64, w: nat, b: Seq<SpecFrame>)
    requires
        forall|k: int| 0 <= k < b.len() ==> !((#[trigger] b[k]) is MaxData) && !(b[k] is MaxStreamData) && !(b[k] is MaxStreams),
    ensures
        max_data_after(m, b) == m,
        max_stream_data_after(j, w, b) == w,
        max_streams_after(bidi, m, b) == m,
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_after_none(j, bidi, m, w, b.drop_last());
        assert(b.last() == b[b.len() - 1]);
    }
}

/// Same limits, and the frames of `o2` past `o1` advertise none; what more counts as sent, they say.
pub(super) proof fn lemma_credit_tx_other(s0: Streams, s1: Streams, s2: Streams, n: int, o1: Seq<Frame>, o2: Seq<Frame>)
    requires
        credit_tx(s0, s1, n, o1),
        0 <= n <= o1.len() <= o2.len(),
        o2.subrange(0, o1.len() as int) == o1,
        limits_kept(s1, s2),
        told_sent(s1, s2, frames_view(o2.skip(o1.len() as int))),
        forall|k: int|
            o1.len() <= k < o2.len() ==> #[trigger] o2[k]@ is Stream,
    ensures
        credit_tx(s0, s2, n, o2),
{
    let a = frames_view(o1.skip(n));
    let b = frames_view(o2.skip(o1.len() as int));
    let c = frames_view(o2.skip(n));
    assert(c =~= a + b) by {
        assert forall|k: int| 0 <= k < o1.len() implies o2[k] == o1[k] by {
            assert(o2.subrange(0, o1.len() as int)[k] == o2[k]);
        }
    }
    assert forall|k: int| 0 <= k < b.len() implies (#[trigger] b[k]) is Stream by {
        assert(b[k] == o2[o1.len() + k]@);
    }
    assert(credits_sent(s1, s2, b)) by {
        reveal(credits_sent);
        lemma_after_none(0, true, s1.conn_recv_spec().limit_spec(), 0, b);
        assert forall|j: u64| #[trigger] s2.rx_spec(j).limit == max_stream_data_after(j, s1.rx_spec(j).limit, b) by {
            lemma_after_none(j, true, 0, s1.rx_spec(j).limit, b);
        }
        assert forall|t: bool| #[trigger] s2.peer_limit(t) == max_streams_after(t, s1.peer_limit(t), b) by {
            lemma_after_none(0, t, s1.peer_limit(t), 0, b);
        }
    }
    reveal(credit_tx);
    lemma_credits_sent_trans(s0, s1, s2, a, b);
    lemma_told_sent_add(s0, s1, s2, a, b);
}

/// One more frame returned: the limits it advertises, if it does, are enforced.
pub(super) proof fn lemma_credit_tx_push(s0: Streams, s1: Streams, s2: Streams, n: int, o: Seq<Frame>, f: Frame)
    requires
        tidy_kept(s1, s2),
        credit_tx(s0, s1, n, o),
        0 <= n <= o.len(),
        grant_fine(f@, s1.conn_recv_spec().limit_spec(), |j: u64| s1.rx_spec(j).limit, |b: bool| s1.peer_limit(b)),
        f@ matches SpecFrame::MaxStreamData { stream_id, .. } ==> crate::recv_stream::counted(s1.rx_spec(stream_id)) > 0,
        f@ matches SpecFrame::MaxData(v) ==> s2.conn_recv_spec().limit_spec() == v,
        !(f@ is MaxData) ==> s2.conn_recv_spec().limit_spec() == s1.conn_recv_spec().limit_spec(),
        forall|j: u64| #[trigger]
            s2.rx_spec(j).limit == match f@ {
                SpecFrame::MaxStreamData { stream_id, max } => if stream_id == j && max > s1.rx_spec(j).limit {
                    max as nat
                } else {
                    s1.rx_spec(j).limit
                },
                _ => s1.rx_spec(j).limit,
            },
        forall|b: bool| #[trigger]
            s2.peer_limit(b) == match f@ {
                SpecFrame::MaxStreams { bidi, max } => if bidi == b && max > s1.peer_limit(b) {
                    max
                } else {
                    s1.peer_limit(b)
                },
                _ => s1.peer_limit(b),
            },
        forall|j: u64| rx_size_same(s1.rx_spec(j), #[trigger] s2.rx_spec(j)),
        local_uni_kept(s1, s2),
        grants_kept(s1, s2),
        s2.marks_spec() == s1.marks_spec().sent(f@) || s2.marks_spec() == s1.marks_spec() && crate::rec_frames::desc_spec(f@) is None,
    ensures
        credit_tx(s0, s2, n, o.push(f)),
{
    lemma_tidy_after(s0, s1, s2);
    reveal(credit_tx);
    reveal(credits_sent);
    let a = frames_view(o.skip(n));
    let b = frames_view(o.push(f).skip(n));
    assert(b =~= a.push(f@));
    assert(b.drop_last() =~= a);
    let (d, w, m) = (s0.conn_recv_spec().limit_spec(), |j: u64| s0.rx_spec(j).limit, |b: bool| s0.peer_limit(b));
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] grant_at(d, w, m, b, i) by {
        assert(b.take(i) =~= a.take(i));
        if i < a.len() {
            assert(grant_at(d, w, m, a, i));
        } else {
            assert(a.take(i) =~= a);
            if let SpecFrame::MaxStreamData { stream_id, .. } = f@ {
                assert(s1.rx_spec(stream_id).limit == max_stream_data_after(stream_id, w(stream_id), a));
                assert(s1.peer_limit(stream_id % 4 == 0) == max_streams_after(stream_id % 4 == 0, m(stream_id % 4 == 0), a));
            }
            if let SpecFrame::MaxStreams { bidi, .. } = f@ {
                assert(s1.peer_limit(bidi) == max_streams_after(bidi, m(bidi), a));
            }
        }
    }
    lemma_told_sent_one(s0, s1, s2, a, f@);
}

/// `credits_sent` reads only the enforced limits.
pub(super) proof fn lemma_credits_sent_same(s0: Streams, s1: Streams, s2: Streams, fs: Seq<SpecFrame>)
    requires
        credits_sent(s0, s1, fs),
        limits_same(s1, s2),
    ensures
        credits_sent(s0, s2, fs),
{
    lemma_tidy_after(s0, s1, s2);
    reveal(credit_tx);
    reveal(credits_sent);
    assert(s2.peer_limit(true) == s1.peer_limit(true) && s2.peer_limit(false) == s1.peer_limit(false));
}

/// The frames of `b` after those of `a`: each limit is the largest sent in either.
proof fn lemma_after_add(j: u64, bidi: bool, m: u64, w: nat, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        max_data_after(m, a + b) == max_data_after(max_data_after(m, a), b),
        max_stream_data_after(j, w, a + b) == max_stream_data_after(j, max_stream_data_after(j, w, a), b),
        max_streams_after(bidi, m, a + b) == max_streams_after(bidi, max_streams_after(bidi, m, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_after_add(j, bidi, m, w, a, b.drop_last());
    }
}

/// Frames that rise go on by frames that rise from where they left the limits; and what begins them does.
pub proof fn lemma_rise_cat(d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        grants_rise(d, w, m, a + b) <==> grants_rise(d, w, m, a) && grants_rise(
            max_data_after(d, a),
            |j: u64| max_stream_data_after(j, w(j), a),
            |t: bool| max_streams_after(t, m(t), a),
            b,
        ),
{
    let c = a + b;
    let (d1, w1, m1) = (max_data_after(d, a), |j: u64| max_stream_data_after(j, w(j), a), |t: bool| max_streams_after(t, m(t), a));
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] grant_at(d, w, m, a, i) == grant_at(d, w, m, c, i) by {
        assert(c.take(i) =~= a.take(i));
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] grant_at(d1, w1, m1, b, i) == grant_at(d, w, m, c, a.len() + i) by {
        let q = b.take(i);
        assert(c.take(a.len() + i) =~= a + q);
        assert(c[a.len() + i] == b[i]);
        lemma_after_add(0, true, d, 0, a, q);
        match b[i] {
            SpecFrame::MaxStreamData { stream_id: j, .. } => {
                lemma_after_add(j, j % 4 == 0, m(j % 4 == 0), w(j), a, q);
            },
            SpecFrame::MaxStreams { bidi, .. } => {
                lemma_after_add(0, bidi, m(bidi), 0, a, q);
            },
            _ => {},
        }
    }
    if grants_rise(d, w, m, a) && grants_rise(d1, w1, m1, b) {
        assert forall|i: int| 0 <= i < c.len() implies #[trigger] grant_at(d, w, m, c, i) by {
            if i < a.len() {
                assert(grant_at(d, w, m, a, i));
            } else {
                assert(grant_at(d1, w1, m1, b, i - a.len()));
            }
        }
    }
    if grants_rise(d, w, m, c) {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] grant_at(d, w, m, a, i) by {
            assert(grant_at(d, w, m, c, i));
        }
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] grant_at(d1, w1, m1, b, i) by {
            assert(grant_at(d, w, m, c, a.len() + i));
        }
    }
}

/// The limits decide.
pub proof fn lemma_rise_same(d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64, w2: spec_fn(u64) -> nat, m2: spec_fn(bool) -> u64, a: Seq<SpecFrame>)
    requires
        grants_rise(d, w, m, a),
        forall|j: u64| j % 2 == 0 ==> #[trigger] w(j) == w2(j),
        forall|b: bool| #[trigger] m(b) == m2(b),
    ensures
        grants_rise(d, w2, m2, a),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] grant_at(d, w2, m2, a, i) by {
        assert(grant_at(d, w, m, a, i));
        if let SpecFrame::MaxStreamData { stream_id: j, .. } = a[i] {
            assert(w(j) == w2(j) && m(j % 4 == 0) == m2(j % 4 == 0));
        }
        if let SpecFrame::MaxStreams { bidi, .. } = a[i] {
            assert(m(bidi) == m2(bidi));
        }
    }
}

/// Frames of no credit.
pub proof fn lemma_rise_plain(d: u64, w: spec_fn(u64) -> nat, m: spec_fn(bool) -> u64, a: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !is_stream_layer_frame(#[trigger] a[i]),
    ensures
        grants_rise(d, w, m, a),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] grant_at(d, w, m, a, i) by {
        assert(!is_stream_layer_frame(a[i]));
    }
}

/// `credits_sent` composes.
pub proof fn lemma_credits_sent_trans(s0: Streams, s1: Streams, s2: Streams, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        credits_sent(s0, s1, a),
        credits_sent(s1, s2, b),
    ensures
        credits_sent(s0, s2, a + b),
{
    lemma_tidy_after(s0, s1, s2);
    reveal(credits_sent);
    let m = s0.conn_recv_spec().limit_spec();
    lemma_after_add(0, true, m, 0, a, b);
    assert forall|j: u64| #[trigger]
        s2.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, a + b) by {
        lemma_after_add(j, true, m, s0.rx_spec(j).limit, a, b);
        assert(s1.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, a));
    }
    assert forall|t: bool| #[trigger] s2.peer_limit(t) == max_streams_after(t, s0.peer_limit(t), a + b) by {
        lemma_after_add(0, t, s0.peer_limit(t), 0, a, b);
        assert(s1.peer_limit(t) == max_streams_after(t, s0.peer_limit(t), a));
    }
    assert forall|j: u64| rx_size_same(s0.rx_spec(j), #[trigger] s2.rx_spec(j)) by {
        assert(rx_size_same(s0.rx_spec(j), s1.rx_spec(j)));
    }
    let (w0, m0) = (|j: u64| s0.rx_spec(j).limit, |t: bool| s0.peer_limit(t));
    lemma_rise_same(
        s1.conn_recv_spec().limit_spec(),
        |j: u64| s1.rx_spec(j).limit,
        |t: bool| s1.peer_limit(t),
        |j: u64| max_stream_data_after(j, w0(j), a),
        |t: bool| max_streams_after(t, m0(t), a),
        b,
    );
    lemma_rise_cat(m, w0, m0, a, b);
}

/// Nothing sent, every limit as it was.
pub proof fn lemma_credits_sent_none(s0: Streams, s1: Streams)
    requires
        limits_kept(s0, s1),
    ensures
        credits_sent(s0, s1, Seq::empty()),
{
    reveal(credits_sent);
    assert(s1.peer_limit(true) == s0.peer_limit(true) && s1.peer_limit(false) == s0.peer_limit(false));
}

/// The stream a frame we send opens to the client (§3.1), if it is one of its sending part's.
pub open spec fn frame_opens(f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Stream { stream_id, .. } => Some(stream_id),
        SpecFrame::ResetStream { stream_id, .. } => Some(stream_id),
        _ => None,
    }
}

/// Each unidirectional stream of ours that a frame of `s` opens is created: the client learns of no other.
pub open spec fn own_seen_made(s: Seq<SpecFrame>, t: Streams) -> bool {
    forall|i: int| 0 <= i < s.len() ==> match frame_opens(#[trigger] s[i]) {
        Some(j) => j % 4 == 3 ==> j / 4 < t.ids_spec().local_uni_spec().used_spec(),
        None => true,
    }
}

/// `own_seen_made` for what `poll_frames` returned: a stream with a sending part is created.
pub proof fn lemma_polled_made(t: Streams, fs: Seq<SpecFrame>)
    requires
        t.wf(),
        forall|k: int| 0 <= k < fs.len() ==> tx_ok(t, #[trigger] fs[k]),
    ensures
        own_seen_made(fs, t),
{
    assert forall|i: int| 0 <= i < fs.len() implies match frame_opens(#[trigger] fs[i]) {
        Some(j) => j % 4 == 3 ==> j / 4 < t.ids_spec().local_uni_spec().used_spec(),
        None => true,
    } by {
        if let Some(j) = frame_opens(fs[i]) {
            assert(tx_ok(t, fs[i]));
            if j % 4 == 3 {
                t.lemma_tx_part_made(j);
            }
        }
    }
}

/// The frames polled went from `p0` to `p1`, and the limits enforced moved to what the ones added say (T4).
#[verifier::opaque]
pub open spec fn polled_credits(s0: Streams, s1: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>) -> bool {
    &&& p0.len() <= p1.len() && p1.take(p0.len() as int) == p0
    &&& credits_sent(s0, s1, p1.skip(p0.len() as int))
    &&& own_seen_made(p1.skip(p0.len() as int), s1)
}

pub proof fn lemma_polled_same(s0: Streams, s1: Streams, p: Seq<SpecFrame>)
    requires
        limits_kept(s0, s1),
    ensures
        polled_credits(s0, s1, p, p),
{
    reveal(polled_credits);
    lemma_credits_sent_none(s0, s1);
    assert(p.take(p.len() as int) =~= p);
    assert(p.skip(p.len() as int) =~= Seq::<SpecFrame>::empty());
}

/// HANDSHAKE_DONE moves no limit.
proof fn lemma_done_after(j: u64, bidi: bool, m: u64, w: nat)
    ensures
        ({
            let d = Seq::<SpecFrame>::empty().push(SpecFrame::HandshakeDone);
            &&& max_data_after(m, d) == m
            &&& max_stream_data_after(j, w, d) == w
            &&& max_streams_after(bidi, m, d) == m
        }),
{
    let e = Seq::<SpecFrame>::empty();
    assert(e.push(SpecFrame::HandshakeDone).drop_last() =~= e);
    reveal_with_fuel(max_data_after, 2);
    reveal_with_fuel(max_stream_data_after, 2);
    reveal_with_fuel(max_streams_after, 2);
}

/// A HANDSHAKE_DONE joined the frames polled.
pub proof fn lemma_polled_done(s: Streams, p: Seq<SpecFrame>)
    ensures
        polled_credits(s, s, p, p.push(SpecFrame::HandshakeDone)),
{
    lemma_tidy_refl(s);
    reveal(polled_credits);
    reveal(credits_sent);
    let q = p.push(SpecFrame::HandshakeDone);
    let d = Seq::<SpecFrame>::empty().push(SpecFrame::HandshakeDone);
    assert(q.take(p.len() as int) =~= p);
    assert(q.skip(p.len() as int) =~= d);
    lemma_done_after(0, true, s.conn_recv_spec().limit_spec(), 0);
    assert forall|j: u64| #[trigger] s.rx_spec(j).limit == max_stream_data_after(j, s.rx_spec(j).limit, d) by {
        lemma_done_after(j, true, 0, s.rx_spec(j).limit);
    }
    assert forall|b: bool| #[trigger] s.peer_limit(b) == max_streams_after(b, s.peer_limit(b), d) by {
        lemma_done_after(0, b, s.peer_limit(b), 0);
    }
}

/// `credits_sent` without the HANDSHAKE_DONE the frames start with.
pub proof fn lemma_credits_undone(s0: Streams, s1: Streams, p: Seq<SpecFrame>)
    requires
        credits_sent(s0, s1, p),
        own_seen_made(p, s1),
        p.len() > 0,
        p[0] is HandshakeDone,
    ensures
        credits_sent(s0, s1, p.skip(1)),
        own_seen_made(p.skip(1), s1),
{
    reveal(credits_sent);
    let d = Seq::<SpecFrame>::empty().push(SpecFrame::HandshakeDone);
    let q = p.skip(1);
    assert(p =~= d + q);
    let m = s0.conn_recv_spec().limit_spec();
    lemma_done_after(0, true, m, 0);
    lemma_after_add(0, true, m, 0, d, q);
    assert forall|j: u64| #[trigger] s1.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, q) by {
        lemma_done_after(j, true, 0, s0.rx_spec(j).limit);
        lemma_after_add(j, true, 0, s0.rx_spec(j).limit, d, q);
        assert(s1.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, p));
    }
    assert forall|b: bool| #[trigger] s1.peer_limit(b) == max_streams_after(b, s0.peer_limit(b), q) by {
        lemma_done_after(0, b, s0.peer_limit(b), 0);
        lemma_after_add(0, b, s0.peer_limit(b), 0, d, q);
        assert(s1.peer_limit(b) == max_streams_after(b, s0.peer_limit(b), p));
    }
    let (w0, m0) = (|j: u64| s0.rx_spec(j).limit, |b: bool| s0.peer_limit(b));
    lemma_rise_cat(m, w0, m0, d, q);
    assert forall|j: u64| j % 2 == 0 implies #[trigger] max_stream_data_after(j, w0(j), d) == w0(j) by {
        lemma_done_after(j, true, 0, w0(j));
    }
    assert forall|b: bool| #[trigger] max_streams_after(b, m0(b), d) == m0(b) by {
        lemma_done_after(0, b, m0(b), 0);
    }
    lemma_rise_same(m, |j: u64| max_stream_data_after(j, w0(j), d), |b: bool| max_streams_after(b, m0(b), d), w0, m0, q);
    assert forall|i: int| 0 <= i < q.len() implies match frame_opens(#[trigger] q[i]) {
        Some(j) => j % 4 == 3 ==> j / 4 < s1.ids_spec().local_uni_spec().used_spec(),
        None => true,
    } by {
        assert(q[i] == p[i + 1]);
    }
}

/// `Streams::poll_frames`' frames `fs` joined those polled.
pub proof fn lemma_polled_from(s0: Streams, s1: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>, fs: Seq<SpecFrame>)
    requires
        credits_sent(s0, s1, fs),
        own_seen_made(fs, s1),
        p1 =~= p0 + fs,
    ensures
        polled_credits(s0, s1, p0, p1),
{
    reveal(polled_credits);
    assert(p1.take(p0.len() as int) =~= p0);
    assert(p1.skip(p0.len() as int) =~= fs);
}

pub proof fn lemma_polled_trans(s0: Streams, s1: Streams, s2: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>, p2: Seq<SpecFrame>)
    requires
        polled_credits(s0, s1, p0, p1),
        polled_credits(s1, s2, p1, p2),
    ensures
        polled_credits(s0, s2, p0, p2),
{
    reveal(polled_credits);
    let (n0, n1) = (p0.len() as int, p1.len() as int);
    assert(p2.take(n0) =~= p2.take(n1).take(n0));
    assert(p2.skip(n0) =~= p1.skip(n0) + p2.skip(n1)) by {
        assert(p2.take(n1) == p1);
        assert forall|i: int| 0 <= i < n1 implies p2[i] == p1[i] by {
            assert(p2.take(n1)[i] == p2[i]);
        }
    }
    lemma_credits_sent_trans(s0, s1, s2, p1.skip(n0), p2.skip(n1));
    reveal(credits_sent);
    let q = p2.skip(n0);
    assert forall|i: int| 0 <= i < q.len() implies match frame_opens(#[trigger] q[i]) {
        Some(j) => j % 4 == 3 ==> j / 4 < s2.ids_spec().local_uni_spec().used_spec(),
        None => true,
    } by {
        if i < n1 - n0 {
            assert(q[i] == p1.skip(n0)[i]);
        } else {
            assert(q[i] == p2.skip(n1)[i - (n1 - n0)]);
        }
    }
}

// ---- Violation and error, both ways ----

/// The offset a STREAM or RESET_STREAM frame claims for its stream: the offset plus the length, or the Final Size.
pub open spec fn frame_end(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { offset, data, .. } => (offset + data.len()) as nat,
        SpecFrame::ResetStream { final_size, .. } => final_size as nat,
        _ => 0,
    }
}

/// The frame carries its stream's final size (§4.5): a STREAM frame with a FIN, or a RESET_STREAM frame.
pub open spec fn frame_final(f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { fin, .. } => fin,
        SpecFrame::ResetStream { .. } => true,
        _ => false,
    }
}

/// The two directions between a violation and the error for the STREAM or RESET_STREAM frame `f` received in `s`, its
/// result `r`: an error has its violation; a final-size violation is FINAL_SIZE_ERROR; any other violation of a limit
/// we sent is FLOW_CONTROL_ERROR (with both, §11 lets either code stand).
pub open spec fn stream_fc_post(s: Streams, f: SpecFrame, r: Result<(), u64>) -> bool {
    let id = frame_stream_id(f)->0;
    &&& r matches Err(c) ==> (c == FINAL_SIZE_ERROR && s.final_size_bad(id, f)) || (c == FLOW_CONTROL_ERROR
        && s.flow_bad(id, f))
    &&& s.final_size_bad(id, f) ==> r == Err::<(), u64>(FINAL_SIZE_ERROR)
    &&& (s.flow_bad(id, f) && !s.final_size_bad(id, f)) ==> r == Err::<(), u64>(FLOW_CONTROL_ERROR)
}

impl Streams {
    /// The flow control credit consumed on the connection: over every stream, its final size once known, else its
    /// largest received offset (§4.5, §19.9).
    pub open spec fn conn_credit(&self) -> nat {
        credit_sum(|j: u64| self.rx_trace(j), id_space())
    }

    /// `conn_credit` once the STREAM or RESET_STREAM frame `f` on stream `id` is received: `id`'s term replaced.
    pub open spec fn conn_credit_with(&self, id: u64, f: SpecFrame) -> int {
        self.conn_credit() - credit_before(self.rx_trace(id)) + crate::recv_stream::credit_after(
            self.rx_trace(id),
            frame_end(f),
            frame_final(f),
        )
    }

    /// The frame `f` on stream `id` is a final-size error (§4.5, §20.1), judged on the frames received.
    pub open spec fn final_size_bad(&self, id: u64, f: SpecFrame) -> bool {
        final_size_trigger(self.rx_trace(id), frame_end(f), frame_final(f))
    }

    /// The frame `f` on stream `id` exceeds a limit we sent (§4.1): the largest maximum stream data sent for `id`
    /// (§19.10), or, over all streams, the largest maximum data sent (§19.9).
    pub open spec fn flow_bad(&self, id: u64, f: SpecFrame) -> bool {
        ||| frame_end(f) > limit_sent(self.rx_window(id), self.rx_trace(id))
        ||| self.conn_credit_with(id, f) > self.conn_recv_spec().limit_spec()
    }

    /// The STREAM or RESET_STREAM frame `f` reaches a receiving part: its stream passes the direction, creation and
    /// limit table, and is not removed (§4.5: "Generating these errors is not mandatory" for closed streams).
    pub open spec fn fc_judged(&self, f: SpecFrame) -> bool {
        &&& frame_recv_in(f) is Some
        &&& rfc_stream_frame_check(self.ids_spec(), f) is None
        &&& !self.is_removed(frame_stream_id(f)->0)
    }

    /// `final_size_bad` and `flow_bad` over stream `id`'s largest offset, final size and limit (`rx_spec`).
    pub proof fn lemma_fc_terms(&self, id: u64, f: SpecFrame)
        requires
            self.wf(),
        ensures
            ({
                let (r, e, fin) = (self.rx_spec(id), frame_end(f), frame_final(f));
                let h = counted(r);
                &&& self.final_size_bad(id, f) <==> (r.final_size matches Some(n) && (e > n || fin && e != n)) || fin && e < h
                &&& self.flow_bad(id, f) <==> e > r.limit || self.conn_credit() - h + (if fin {
                    e
                } else if r.final_size is Some || h > e {
                    h
                } else {
                    e
                }) > self.conn_recv_spec().limit_spec()
            }),
    {
        let t = self.rx_trace(id);
        self.lemma_rx_history();
        assert(self.rx_spec(id).err is None);
        lemma_recv_anchor(id, self.rx_window(id), t);
        lemma_recv_inv(id, self.rx_window(id), t);
        reveal(final_size_trigger);
        reveal(credit_before);
        reveal(crate::recv_stream::credit_after);
    }

    /// A stream is removed only once its final size is known (§3.2, §4.5).
    pub proof fn lemma_removed_final(&self, id: u64)
        requires
            self.wf(),
            self.is_removed(id),
        ensures
            self.rx_spec(id).final_size is Some,
            terminal(self.rx_spec(id).state),
    {
        self.lemma_rx_history();
        assert(self.rx_ended(id) && self.rx_spec(id).err is None);
        lemma_recv_inv(id, self.rx_window(id), self.rx_trace(id));
    }

    /// What the connection's credit count is: the sum over the streams, and what is left of the MAX_DATA sent.
    pub proof fn lemma_conn_credit(&self)
        requires
            self.wf(),
        ensures
            self.conn_counted_spec() == self.conn_credit(),
            self.conn_room() == self.conn_recv_spec().limit_spec() - self.conn_credit(),
            self.conn_room() >= 0,
            forall|id: u64| credit_before(#[trigger] self.rx_trace(id)) <= self.conn_credit(),
    {
        reveal(wf_credit);
        reveal(wf_flow);
        let a = rec_in(self.rtr@);
        let b = |j: u64| self.rx_trace(j);
        assert(a =~= b);
        assert forall|id: u64| credit_before(#[trigger] self.rx_trace(id)) <= self.conn_credit() by {
            lemma_credit_sum_ge(b, id, id_space());
        }
    }

    /// A stream not removed has met no error.
    proof fn lemma_no_err(&self, id: u64)
        requires
            self.wf(),
            !self.is_removed(id),
        ensures
            self.rx_spec(id).err is None,
    {
        reveal(wf_entries);
        if self.rtr@.contains_key(id) {
            assert(has_id(self.entries@, id));
            let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
            assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
            reveal(wf_limits);
            self.ids.lemma_wf();
            assert(self.ids.peer_created_spec(id) && (id % 4 == 0 || id % 4 == 2));
            assert(self.rx_trace(id) == self.entries@[k].recv->0.trace());
            self.entries@[k].recv->0.lemma_wf();
        }
    }

    /// `recv_allowed_err`'s reasons are the RFC's triggers over the connection (§4.1, §4.5), so a judged frame with one
    /// always fails (`theorem_stream_fc`).
    pub proof fn lemma_recv_allowed_fails(&self, f: SpecFrame, c: u64)
        requires
            self.wf(),
            self.fc_judged(f),
            recv_allowed_err(
                self.rx_window(frame_stream_id(f)->0),
                self.rx_trace(frame_stream_id(f)->0),
                frame_end(f),
                0,
                frame_final(f),
                self.conn_room() as nat,
                c,
            ),
        ensures
            rx_outcome(*self, f) is Err,
    {
        self.lemma_conn_credit();
        self.theorem_stream_fc(f);
        reveal(flow_trigger);
        reveal(recv_allowed_err);
    }

    /// Rule 5 for the receive path: an error `rx_outcome` gives is one `recv_allowed_err` allows the frame, a RESET_STREAM
    /// judged as a FIN at its Final Size.
    pub proof fn lemma_rx_outcome_err(&self, f: SpecFrame)
        requires
            self.wf(),
        ensures
            rx_outcome(*self, f) matches Err(c) ==> frame_stream_id(f) matches Some(id) && recv_allowed_err(
                self.rx_window(id),
                self.rx_trace(id),
                frame_end(f),
                0,
                frame_final(f),
                self.conn_room() as nat,
                c,
            ),
    {
        if rx_outcome(*self, f) is Err {
            let id = frame_stream_id(f)->0;
            let w = self.rx_window(id);
            let t = self.rx_trace(id);
            let room = self.conn_room() as nat;
            self.lemma_conn_credit();
            self.lemma_no_err(id);
            lemma_recv_push(id, w, t, frame_recv_in(f)->0);
            reveal(recv_allowed_err);
            match f {
                SpecFrame::Stream { offset, data, fin, .. } => {
                    lemma_recv_err_rfc(id, w, t, offset as nat, data, fin, room);
                },
                SpecFrame::ResetStream { error_code, final_size, .. } => {
                    lemma_reset_err_rfc(id, w, t, error_code, final_size as nat, room);
                },
                _ => {},
            }
        }
    }

    /// STREAM flow control and final size, both ways (§4.1, §4.5, §19.9, §19.10): a STREAM or RESET_STREAM frame that
    /// reaches a receiving part (`fc_judged`) fails only if it breaks the final size or a limit we sent, with that
    /// error's code; one that breaks the final size always fails with FINAL_SIZE_ERROR, and any other that exceeds a
    /// limit always fails with FLOW_CONTROL_ERROR.
    pub proof fn theorem_stream_fc(&self, f: SpecFrame)
        requires
            self.wf(),
            self.fc_judged(f),
        ensures
            stream_fc_post(*self, f, rx_outcome(*self, f)),
    {
        let id = frame_stream_id(f)->0;
        let w = self.rx_window(id);
        let t = self.rx_trace(id);
        let room = self.conn_room() as nat;
        self.lemma_conn_credit();
        self.lemma_no_err(id);
        lemma_recv_push(id, w, t, frame_recv_in(f)->0);
        reveal(flow_trigger);
        reveal(recv_allowed_err);
        match f {
            SpecFrame::Stream { offset, data, fin, .. } => {
                lemma_recv_err_rfc(id, w, t, offset as nat, data, fin, room);
            },
            SpecFrame::ResetStream { error_code, final_size, .. } => {
                lemma_reset_err_rfc(id, w, t, error_code, final_size as nat, room);
            },
            _ => {},
        }
    }
}

} // verus!
