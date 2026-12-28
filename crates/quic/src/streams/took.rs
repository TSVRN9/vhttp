//! Master clause A1, received side: the pieces each receiving part holds are the STREAM frames of the packets processed,
//! in the order they came. `rx_took(s0, s1, fs)` says it of one step given the frames `fs`; it composes
//! (`lemma_took_trans`), so over a connection's life `rx_spec(x).ins` is `chunks_in` of every frame taken so far, or a
//! prefix of it once the part is terminal (RFC 9000 §3.2: "Data Read" or "Reset Read"; later frames change nothing).
use super::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# STREAM frames (Section 19.8) encapsulate data sent by an application.  An
//# endpoint uses the Stream ID and Offset fields in STREAM frames to place
//# data in order.
/// The pieces (offset, bytes) the STREAM frames of `fs` carry for stream `id`, in order.
pub open spec fn chunks_in(fs: Seq<SpecFrame>, id: u64) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        match fs.last() {
            SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => chunks_in(fs.drop_last(), id).push(
                (offset as nat, data),
            ),
            _ => chunks_in(fs.drop_last(), id),
        }
    }
}

/// No frame of `fs` is a STREAM frame, a RESET_STREAM or a STOP_SENDING: none carries a piece, none ends a part.
pub open spec fn no_chunk(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is Stream || fs[i] is ResetStream || fs[i] is StopSending)
}

/// A STREAM frame of `fs` ends stream `id` at `n` bytes (RFC 9000 §4.5).
pub open spec fn fin_in(fs: Seq<SpecFrame>, id: u64, n: nat) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id
        == id && fin && offset + data.len() == n)
}

/// `fs` holds a RESET_STREAM of stream `id`.
pub open spec fn rst_in(fs: Seq<SpecFrame>, id: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
}

/// `fs` holds a STOP_SENDING for stream `id`.
pub open spec fn stop_asked(fs: Seq<SpecFrame>, id: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
}

/// A RESET_STREAM of stream `id`.
pub open spec fn is_rst(f: SpecFrame, id: u64) -> bool {
    f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id
}

/// Stream `id`, whose receiving part was `r0` before the frames `gs`, ends at `n` bytes.
pub open spec fn end_at(r0: SpecRecv, gs: Seq<SpecFrame>, id: u64, n: nat) -> bool {
    r0.final_size == Some(n) || fin_in(gs, id, n)
}

/// All its bytes up to its end came by them ("Data Recvd", RFC 9000 §3.2).
pub open spec fn had_all(r0: SpecRecv, gs: Seq<SpecFrame>, id: u64) -> bool {
    exists|n: nat| #[trigger] end_at(r0, gs, id, n) && n <= rfc_contiguous(rfc_received(r0.ins + chunks_in(gs, id)))
}

/// A RESET_STREAM of `fs` cut stream `id` off: it came before all the bytes had.
#[verifier::opaque]
pub open spec fn cut_off(r0: SpecRecv, fs: Seq<SpecFrame>, id: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && is_rst(#[trigger] fs[i], id) && !had_all(r0, fs.take(i), id)
}

/// Receiving part `r0` of stream `id` became `r1` by the frames `fs`: their pieces appended, none dropped unless the part
/// is terminal, and a terminal part stays as it was. A final size is a FIN's of `fs`, or a reset's, which is in `fs`; until the
/// part is terminal it is that of every FIN taken; and a reset left the part over exactly if it cut the stream off.
pub open spec fn part_took(r0: SpecRecv, r1: SpecRecv, fs: Seq<SpecFrame>, id: u64) -> bool {
    &&& r0.ins.is_prefix_of(r1.ins)
    &&& r1.ins.is_prefix_of(r0.ins + chunks_in(fs, id))
    &&& r1.ins == r0.ins + chunks_in(fs, id) || terminal(r1.state)
    &&& terminal(r0.state) ==> r1.ins == r0.ins && r1.state == r0.state && r1.final_size == r0.final_size
    &&& match r1.final_size {
        Some(n) => r0.final_size == Some(n) || r1.state is ResetRead || fin_in(fs, id, n),
        None => r0.final_size is None,
    }
    &&& r1.state is ResetRead ==> r0.state is ResetRead || rst_in(fs, id)
    &&& cut_off(r0, fs, id) ==> terminal(r1.state)
    &&& r1.state is ResetRead ==> r0.state is ResetRead || cut_off(r0, fs, id)
    &&& fins_known(r0, r1, fs, id)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint that receives a STOP_SENDING frame
//# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
//# "Send" state.
/// Request stream or stream of ours `id`, whose sending part had ended or not (`e0`, then `e1`; `Streams::send_ended`: by our FIN or a
/// reset) as the frames `fs` were taken: an end stays, and a STOP_SENDING leaves no part that has not ended.
pub open spec fn end_took(e0: bool, e1: bool, fs: Seq<SpecFrame>, id: u64) -> bool {
    e0 || (id % 4 == 0 || id % 4 == 3) && stop_asked(fs, id) ==> e1
}

/// Until the part is terminal, its final size stays, and is that of each FIN of `fs`.
pub open spec fn fins_known(r0: SpecRecv, r1: SpecRecv, fs: Seq<SpecFrame>, id: u64) -> bool {
    !terminal(r1.state) ==> {
        &&& r0.final_size is Some ==> r1.final_size == r0.final_size
        &&& forall|n: nat| #[trigger] fin_in(fs, id, n) ==> r1.final_size == Some(n)
    }
}

/// The record of stream `id`'s reset went from `r0` to `r1` as the frames `fs` were taken: once made it stays, and one the
/// application's word did not make is of a STOP_SENDING in `fs` (RFC 9000 §3.5).
pub open spec fn reset_took(r0: Option<(u64, bool)>, r1: Option<(u64, bool)>, fs: Seq<SpecFrame>, id: u64) -> bool {
    match r0 {
        Some(_) => r1 == r0,
        None => stop_rec(r1, id, frame_set(fs)),
    }
}

pub proof fn lemma_reset_trans(
    r0: Option<(u64, bool)>,
    r1: Option<(u64, bool)>,
    r2: Option<(u64, bool)>,
    a: Seq<SpecFrame>,
    b: Seq<SpecFrame>,
    id: u64,
)
    requires
        reset_took(r0, r1, a, id),
        reset_took(r1, r2, b, id),
    ensures
        reset_took(r0, r2, a + b, id),
{
    lemma_frame_set_add(a, b);
    if r0 is None && (r2 matches Some(c) && !c.1) {
        let c = (r2->0).0;
        let src = if r1 is Some { frame_set(a) } else { frame_set(b) };
        assert(stop_echoed(src, id, c));
        let e = choose|e: u64| #[trigger] src.contains(SpecFrame::StopSending { stream_id: id, error_code: e }) && c == crate::send_stream::echo_code(e);
        assert(frame_set(a + b).contains(SpecFrame::StopSending { stream_id: id, error_code: e }));
    }
}

/// `part_took`, `reset_took` and `end_took` of every stream.
#[verifier::opaque]
pub open spec fn rx_took(s0: Streams, s1: Streams, fs: Seq<SpecFrame>) -> bool {
    &&& forall|x: u64| part_took(s0.rx_spec(x), #[trigger] s1.rx_spec(x), fs, x)
    &&& forall|x: u64| reset_took(s0.reset_rec(x), #[trigger] s1.reset_rec(x), fs, x)
    &&& forall|x: u64| end_took(s0.send_ended(x), #[trigger] s1.send_ended(x), fs, x)
}

/// The streams of a connection that stayed open took the frames `fs`: before it has streams it takes no STREAM
/// or STOP_SENDING frame.
pub open spec fn streams_took(o: Option<Streams>, c: Option<Streams>, fs: Seq<SpecFrame>) -> bool {
    match (o, c) {
        (Some(s0), Some(s1)) => rx_took(s0, s1, fs),
        (None, None) => no_chunk(fs),
        _ => false,
    }
}

/// A stop in either of two lists is in both, one after the other, and the other way.
pub proof fn lemma_end_trans(e0: bool, e1: bool, e2: bool, a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    requires
        end_took(e0, e1, a, id),
        end_took(e1, e2, b, id),
    ensures
        end_took(e0, e2, a + b, id),
{
    let c = a + b;
    if stop_asked(c, id) {
        let i = choose|i: int| 0 <= i < c.len() && (#[trigger] c[i] matches SpecFrame::StopSending { stream_id, .. } && stream_id == id);
        if i < a.len() {
            assert(a[i] == c[i]);
        } else {
            assert(b[i - a.len()] == c[i]);
        }
    }
}

/// Cut off by the second of two lists: so it is by that list alone, seen from the part between, unless that one was over.
proof fn lemma_cut_cat(r0: SpecRecv, r1: SpecRecv, a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    requires
        cut_off(r0, a + b, id),
        !terminal(r1.state),
        part_took(r0, r1, a, id),
    ensures
        cut_off(r1, b, id),
{
    reveal(cut_off);
    let c = a + b;
    let i = choose|i: int| 0 <= i < c.len() && is_rst(#[trigger] c[i], id) && !had_all(r0, c.take(i), id);
    if i < a.len() {
        assert(c.take(i) =~= a.take(i));
        assert(a[i] == c[i]);
        assert(cut_off(r0, a, id));
    } else {
        let j = i - a.len();
        assert(b[j] == c[i]);
        let (g, d) = (b.take(j), c.take(i));
        assert(d =~= a + g);
        lemma_chunks_cat(a, g, id);
        assert(r1.ins + chunks_in(g, id) =~= r0.ins + chunks_in(d, id));
        if had_all(r1, g, id) {
            let n = choose|n: nat| #[trigger] end_at(r1, g, id, n) && n <= rfc_contiguous(rfc_received(r1.ins + chunks_in(g, id)));
            if fin_in(g, id, n) {
                let k = choose|k: int| 0 <= k < g.len() && (#[trigger] g[k] matches SpecFrame::Stream { stream_id, offset, data, fin }
                    && stream_id == id && fin && offset + data.len() == n);
                assert(d[a.len() + k] == g[k]);
            } else if fin_in(a, id, n) {
                let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k] matches SpecFrame::Stream { stream_id, offset, data, fin }
                    && stream_id == id && fin && offset + data.len() == n);
                assert(d[k] == a[k]);
            }
            assert(end_at(r0, d, id, n));
        }
    }
}

/// Cut off by either of two lists: so it is by one after the other.
proof fn lemma_cut_on(r0: SpecRecv, r1: SpecRecv, a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    requires
        part_took(r0, r1, a, id),
        cut_off(r0, a, id) || !terminal(r1.state) && cut_off(r1, b, id),
    ensures
        cut_off(r0, a + b, id),
{
    reveal(cut_off);
    let c = a + b;
    if cut_off(r0, a, id) {
        let i = choose|i: int| 0 <= i < a.len() && is_rst(#[trigger] a[i], id) && !had_all(r0, a.take(i), id);
        assert(c.take(i) =~= a.take(i));
        assert(c[i] == a[i]);
    } else {
        let j = choose|j: int| 0 <= j < b.len() && is_rst(#[trigger] b[j], id) && !had_all(r1, b.take(j), id);
        let (i, g) = (a.len() + j, b.take(j));
        let d = c.take(i);
        assert(c[i] == b[j]);
        assert(d =~= a + g);
        lemma_chunks_cat(a, g, id);
        assert(r1.ins + chunks_in(g, id) =~= r0.ins + chunks_in(d, id));
        if had_all(r0, d, id) {
            let n = choose|n: nat| #[trigger] end_at(r0, d, id, n) && n <= rfc_contiguous(rfc_received(r0.ins + chunks_in(d, id)));
            if fin_in(d, id, n) {
                let k = choose|k: int| 0 <= k < d.len() && (#[trigger] d[k] matches SpecFrame::Stream { stream_id, offset, data, fin }
                    && stream_id == id && fin && offset + data.len() == n);
                if k < a.len() {
                    assert(a[k] == d[k]);
                    assert(fin_in(a, id, n));
                } else {
                    assert(g[k - a.len()] == d[k]);
                    assert(fin_in(g, id, n));
                }
            }
            assert(end_at(r1, g, id, n));
        }
    }
}

/// What it takes for one frame to cut the stream off.
proof fn lemma_cut_one(r0: SpecRecv, f: SpecFrame, id: u64)
    ensures
        is_rst(f, id) && !(r0.final_size matches Some(n) && n <= rfc_contiguous(rfc_received(r0.ins))) ==> cut_off(r0, seq![f], id),
        cut_off(r0, seq![f] + seq![SpecFrame::Ping], id) ==> cut_off(r0, seq![f], id),
        cut_off(r0, seq![f], id) ==> is_rst(f, id) && !(r0.final_size matches Some(n) && n <= rfc_contiguous(rfc_received(r0.ins))),
        cut_off(r0, seq![f], id) ==> cut_off(r0, seq![f] + seq![SpecFrame::Ping], id),
{
    reveal(cut_off);
    let (e, p) = (Seq::<SpecFrame>::empty(), seq![f] + seq![SpecFrame::Ping]);
    assert(seq![f].take(0) =~= e && p.take(0) =~= e);
    assert(seq![f][0] == f && p[0] == f);
    assert(chunks_in(e, id) =~= Seq::<(nat, Seq<u8>)>::empty());
    assert(r0.ins + chunks_in(e, id) =~= r0.ins);
    if had_all(r0, e, id) {
        let n = choose|n: nat| #[trigger] end_at(r0, e, id, n) && n <= rfc_contiguous(rfc_received(r0.ins + chunks_in(e, id)));
        assert(r0.final_size == Some(n));
    }
    if cut_off(r0, p, id) {
        let i = choose|i: int| 0 <= i < p.len() && is_rst(#[trigger] p[i], id) && !had_all(r0, p.take(i), id);
        assert(i == 0);
    }
    if cut_off(r0, seq![f], id) {
        assert(seq![f].take(0) =~= e);
        assert(chunks_in(e, id) =~= Seq::<(nat, Seq<u8>)>::empty());
        assert(r0.ins + chunks_in(e, id) =~= r0.ins);
        if let Some(n) = r0.final_size {
            assert(end_at(r0, e, id, n));
        }
        let p = seq![f] + seq![SpecFrame::Ping];
        assert(p.take(0) =~= e);
        assert(p[0] == f);
    }
}

pub proof fn lemma_chunks_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    ensures
        chunks_in(a + b, id) == chunks_in(a, id) + chunks_in(b, id),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(chunks_in(a, id) + chunks_in(b, id) =~= chunks_in(a, id));
    } else {
        lemma_chunks_cat(a, b.drop_last(), id);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(chunks_in(a + b, id) =~= chunks_in(a, id) + chunks_in(b, id));
    }
}

/// Frames none of which is a STREAM frame carry no piece.
pub proof fn lemma_chunks_none(fs: Seq<SpecFrame>, id: u64)
    requires
        no_chunk(fs),
    ensures
        chunks_in(fs, id) == Seq::<(nat, Seq<u8>)>::empty(),
        forall|r: SpecRecv| !#[trigger] cut_off(r, fs, id),
    decreases fs.len(),
{
    reveal(cut_off);
    if fs.len() > 0 {
        assert(!(fs[fs.len() - 1] is Stream));
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !(#[trigger] fs.drop_last()[i] is Stream) by {
            assert(!(fs[i] is Stream));
        }
        lemma_chunks_none(fs.drop_last(), id);
    }
}

pub proof fn lemma_part_trans(r0: SpecRecv, r1: SpecRecv, r2: SpecRecv, a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    requires
        part_took(r0, r1, a, id),
        part_took(r1, r2, b, id),
    ensures
        part_took(r0, r2, a + b, id),
{
    lemma_chunks_cat(a, b, id);
    if cut_off(r0, a + b, id) && !terminal(r1.state) {
        lemma_cut_cat(r0, r1, a, b, id);
    }
    if r2.state is ResetRead && !(r0.state is ResetRead) {
        lemma_cut_on(r0, r1, a, b, id);
    }
    let (ca, cb) = (chunks_in(a, id), chunks_in(b, id));
    assert(r0.ins + (ca + cb) =~= r0.ins + ca + cb);
    if let Some(n) = r2.final_size {
        if fin_in(a, id, n) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i] matches SpecFrame::Stream { stream_id, offset, data, fin }
                && stream_id == id && fin && offset + data.len() == n);
            assert((a + b)[i] == a[i]);
        } else if fin_in(b, id, n) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches SpecFrame::Stream { stream_id, offset, data, fin }
                && stream_id == id && fin && offset + data.len() == n);
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
    if !terminal(r2.state) {
        assert forall|n: nat| #[trigger] fin_in(a + b, id, n) implies r2.final_size == Some(n) by {
            let i = choose|i: int| 0 <= i < (a + b).len() && (#[trigger] (a + b)[i] matches SpecFrame::Stream { stream_id, offset, data, fin }
                && stream_id == id && fin && offset + data.len() == n);
            if i < a.len() {
                assert(a[i] == (a + b)[i]);
                assert(fin_in(a, id, n));
            } else {
                assert(b[i - a.len()] == (a + b)[i]);
                assert(fin_in(b, id, n));
            }
        }
    }
    if r2.state is ResetRead && !(r0.state is ResetRead) {
        if rst_in(a, id) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
            assert((a + b)[i] == a[i]);
        } else {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

pub proof fn lemma_took_trans(s0: Streams, s1: Streams, s2: Streams, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        rx_took(s0, s1, a),
        rx_took(s1, s2, b),
    ensures
        rx_took(s0, s2, a + b),
{
    reveal(rx_took);
    assert forall|x: u64| part_took(s0.rx_spec(x), #[trigger] s2.rx_spec(x), a + b, x) by {
        assert(part_took(s0.rx_spec(x), s1.rx_spec(x), a, x));
        lemma_part_trans(s0.rx_spec(x), s1.rx_spec(x), s2.rx_spec(x), a, b, x);
    }
    assert forall|x: u64| reset_took(s0.reset_rec(x), #[trigger] s2.reset_rec(x), a + b, x) by {
        assert(reset_took(s0.reset_rec(x), s1.reset_rec(x), a, x));
        lemma_reset_trans(s0.reset_rec(x), s1.reset_rec(x), s2.reset_rec(x), a, b, x);
    }
    assert forall|x: u64| end_took(s0.send_ended(x), #[trigger] s2.send_ended(x), a + b, x) by {
        assert(end_took(s0.send_ended(x), s1.send_ended(x), a, x));
        lemma_end_trans(s0.send_ended(x), s1.send_ended(x), s2.send_ended(x), a, b, x);
    }
}

pub proof fn lemma_streams_took_trans(
    o: Option<Streams>,
    b: Option<Streams>,
    c: Option<Streams>,
    f1: Seq<SpecFrame>,
    f2: Seq<SpecFrame>,
)
    requires
        streams_took(o, b, f1),
        streams_took(b, c, f2),
    ensures
        streams_took(o, c, f1 + f2),
{
    match (o, b, c) {
        (Some(s0), Some(s1), Some(s2)) => lemma_took_trans(s0, s1, s2, f1, f2),
        _ => {},
    }
}

/// A part whose pieces, final size and state are as they were took any frames that carry no piece.
pub proof fn lemma_took_same(s0: Streams, s1: Streams, fs: Seq<SpecFrame>)
    requires
        rx_same(s0, s1),
        codes_kept(s0, s1),
        stops_from(s0, s1, ISet::empty()),
        s1.tx_hist() == s0.tx_hist(),
        no_chunk(fs),
    ensures
        rx_took(s0, s1, fs),
{
    reveal(rx_took);
    assert forall|x: u64| part_took(s0.rx_spec(x), #[trigger] s1.rx_spec(x), fs, x) by {
        lemma_chunks_none(fs, x);
        assert(s0.rx_spec(x).ins + chunks_in(fs, x) =~= s0.rx_spec(x).ins);
    }
    assert forall|x: u64| end_took(s0.send_ended(x), #[trigger] s1.send_ended(x), fs, x) by {
        assert(s0.reset_rec(x) is Some ==> s1.reset_rec(x) == s0.reset_rec(x));
    }
}

/// The same streams took any frames that carry no piece.
pub proof fn lemma_streams_took_same(o: Option<Streams>, fs: Seq<SpecFrame>)
    requires
        no_chunk(fs),
    ensures
        streams_took(o, o, fs),
{
    if let Some(s) = o {
        assert forall|x: u64| s.reset_rec(x) is None implies stop_rec(#[trigger] s.reset_rec(x), x, ISet::empty()) by {}
        lemma_took_same(s, s, fs);
    }
}

/// An op given no frame (`hist_quiet`) took frames that carry no piece.
pub proof fn lemma_took_quiet(s0: Streams, s1: Streams, fs: Seq<SpecFrame>)
    requires
        hist_quiet(s0, s1),
        no_chunk(fs),
    ensures
        rx_took(s0, s1, fs),
{
    reveal(hist_core);
    lemma_took_same(s0, s1, fs);
}

/// One input of a receiving part that did not fail.
proof fn lemma_input_took(id: u64, w: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn, f: SpecFrame)
    requires
        rfc_recv(id, w, t.push(i)).err is None,
        match i {
            SpecRecvIn::Data { off, data, fin } => f matches SpecFrame::Stream { stream_id, offset, data: d, fin: e } && stream_id
                == id && offset == off && d == data && e == fin,
            SpecRecvIn::Reset { .. } => f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id,
            _ => !(f is Stream || f is ResetStream),
        },
    ensures
        part_took(rfc_recv(id, w, t), rfc_recv(id, w, t.push(i)), seq![f], id),
{
    let (r0, r1) = (rfc_recv(id, w, t), rfc_recv(id, w, t.push(i)));
    lemma_recv_push(id, w, t, i);
    lemma_recv_inv(id, w, t);
    // An end known and not reached: the bytes in order stop short of it.
    lemma_contiguous_le(rfc_received(r0.ins), r0.high);
    lemma_cut_one(r0, f, id);
    assert(seq![f].drop_last() =~= Seq::<SpecFrame>::empty());
    assert(chunks_in(seq![f].drop_last(), id) =~= Seq::<(nat, Seq<u8>)>::empty());
    assert(seq![f].last() == f);
    match i {
        SpecRecvIn::Data { off, data, .. } => {
            assert(chunks_in(seq![f], id) =~= seq![(off, data)]);
            assert(r0.ins + seq![(off, data)] =~= r0.ins.push((off, data)));
            assert(seq![f][0] == f);
        },
        _ => {
            if let SpecRecvIn::Deliver { max } = i {
                lemma_deliver_fields(id, r0, max);
            }
            assert(seq![f][0] == f);
            assert(chunks_in(seq![f], id) =~= Seq::<(nat, Seq<u8>)>::empty());
            assert(r0.ins + chunks_in(seq![f], id) =~= r0.ins);
        },
    }
}

/// An accepted STOP_SENDING for a request stream or a stream of ours ends its sending part, unless it had ended: it has an entry until then.
proof fn lemma_stop_ends(s0: Streams, s1: Streams, f: SpecFrame, x: u64)
    requires
        s0.wf(),
        f is StopSending && frame_stream_id(f) == Some(x),
        x % 4 == 0 || x % 4 == 3,
        rfc_stream_frame_check(s0.ids_spec(), f) is None,
        stop_resets(s0, s1, f, Ok(())),
        s0.send_ended(x) ==> s1.send_ended(x),
    ensures
        s1.send_ended(x),
{
    if x % 4 == 3 {
        assert(s0.ids.local_uni_created_spec(x));
    }
    if has_id(s0.entries@, x) {
        let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == x;
        lemma_send_pre(s0, k);
        let p = s0.entries@[k].send->0;
        p.lemma_wf();
        reveal(wf_fins);
        assert(fin_of(s0.entries@[k]) ==> ended_rec(s0.fins@.fins, s0.resets@, x));
    } else if x % 4 == 0 {
        reveal(wf_entries);
        reveal(wf_fins);
        if s1.reset_code(x) is None {
            assert(s0.ids_spec().peer_created_spec(x));
            assert(s0.rtr@.contains_key(x));
            assert(s0.removed@.contains(x));
            assert(s0.send_ended(x));
        }
    } else {
        reveal(wf_fins);
        reveal(wf_wrote);
        assert(s0.fins@.wrote.contains_key(x));
        assert(ended_rec(s0.fins@.fins, s0.resets@, x));
    }
}

/// One frame accepted (`on_frame`'s `frame_post`).
pub(super) proof fn lemma_frame_took(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    v0: Seq<SpecStreamEvent>,
    v1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
)
    requires
        s0.wf(),
        s1.wf(),
        frame_post(s0, s1, f, v0, v1, r),
        forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j),
        forall|j: u64| #[trigger] s0.fin_sent(j) ==> s1.fin_sent(j),
        r is Ok,
    ensures
        rx_took(s0, s1, seq![f]),
{
    reveal(rx_took);
    assert forall|x: u64| end_took(s0.send_ended(x), #[trigger] s1.send_ended(x), seq![f], x) by {
        assert(s0.send_reset(x) ==> s1.send_reset(x));
        if (x % 4 == 0 || x % 4 == 3) && stop_asked(seq![f], x) {
            assert(f is StopSending && frame_stream_id(f) == Some(x));
            lemma_stop_ends(s0, s1, f, x);
        }
    }
    assert forall|x: u64| reset_took(s0.reset_rec(x), #[trigger] s1.reset_rec(x), seq![f], x) by {
        assert(seq![f][0] == f);
        assert(iset![f].subset_of(frame_set(seq![f])));
    }
    s0.lemma_rx_history();
    s1.lemma_rx_history();
    assert forall|x: u64| part_took(s0.rx_spec(x), #[trigger] s1.rx_spec(x), seq![f], x) by {
        let w = s0.rx_window(x);
        let t0 = s0.rx_trace(x);
        let (r0, r1) = (s0.rx_spec(x), s1.rx_spec(x));
        assert(s1.rx_window(x) == w);
        assert(s1.rx_trace(x) == rx_trace_after(s0, f, r, x) + stop_ins(s0, s1, f, x));
        assert(r1.err is None);
        lemma_cut_one(r0, f, x);
        assert(seq![f].drop_last() =~= Seq::<SpecFrame>::empty());
        assert(chunks_in(seq![f].drop_last(), x) =~= Seq::<(nat, Seq<u8>)>::empty());
        assert(seq![f].last() == f);
        if frame_stream_id(f) == Some(x) && frame_recv_in(f) is Some && !s0.is_removed(x) {
            let u = frame_recv_ins(f);
            assert(s1.rx_trace(x) =~= t0 + u);
            if u.len() == 1 {
                assert(t0 + u =~= t0.push(u[0]));
                lemma_input_took(x, w, t0, u[0], f);
            } else {
                assert(u.len() == 2);
                assert(t0 + u =~= t0.push(u[0]).push(u[1]));
                let m = t0.push(u[0]);
                lemma_recv_push(x, w, m, u[1]);
                assert(rfc_recv(x, w, m).err is None);
                lemma_input_took(x, w, t0, u[0], f);
                lemma_input_took(x, w, m, u[1], SpecFrame::Ping);
                lemma_part_trans(r0, rfc_recv(x, w, m), r1, seq![f], seq![SpecFrame::Ping], x);
                lemma_part_drop(r0, r1, f, x);
            }
        } else if stop_ins(s0, s1, f, x).len() > 0 {
            assert(s1.rx_trace(x) =~= t0.push(SpecRecvIn::PeerStop));
            lemma_input_took(x, w, t0, SpecRecvIn::PeerStop, f);
        } else {
            // Another stream's frame, or one on a removed stream, whose receiving part is terminal.
            assert(s1.rx_trace(x) =~= t0);
            if f is Stream && frame_stream_id(f) == Some(x) {
                assert(s0.is_removed(x));
                assert(s0.rx_ended(x));
                assert(r0.ins.is_prefix_of(r0.ins + chunks_in(seq![f], x)));
            } else {
                assert(chunks_in(seq![f], x) =~= Seq::<(nat, Seq<u8>)>::empty());
                assert(r0.ins + chunks_in(seq![f], x) =~= r0.ins);
            }
        }
    }
}

/// A PING after `f` adds nothing.
proof fn lemma_part_drop(r0: SpecRecv, r1: SpecRecv, f: SpecFrame, id: u64)
    requires
        part_took(r0, r1, seq![f] + seq![SpecFrame::Ping], id),
    ensures
        part_took(r0, r1, seq![f], id),
{
    lemma_chunks_cat(seq![f], seq![SpecFrame::Ping], id);
    lemma_chunks_none(seq![SpecFrame::Ping], id);
    assert(chunks_in(seq![f], id) + Seq::<(nat, Seq<u8>)>::empty() =~= chunks_in(seq![f], id));
    let p = seq![f] + seq![SpecFrame::Ping];
    if let Some(n) = r1.final_size {
        if fin_in(p, id, n) {
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i] matches SpecFrame::Stream { stream_id, offset, data, fin }
                && stream_id == id && fin && offset + data.len() == n);
            assert(i == 0);
            assert(seq![f][0] == f);
        }
    }
    lemma_cut_one(r0, f, id);
    assert forall|n: nat| #[trigger] fin_in(seq![f], id, n) implies fin_in(p, id, n) by {
        let i = choose|i: int| 0 <= i < seq![f].len() && (#[trigger] seq![f][i] matches SpecFrame::Stream { stream_id, offset, data, fin }
            && stream_id == id && fin && offset + data.len() == n);
        assert(p[0] == f);
    }
    if rst_in(p, id) {
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
        assert(i == 0);
        assert(seq![f][0] == f);
    }
}

} // verus!
