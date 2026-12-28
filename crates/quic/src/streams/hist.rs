//! Master clause A: what one Streams op does to the two byte histories an application depends on.
//!
//! - Received: the STREAM frames each receiving part holds (`rx_spec(x).ins`). An op adds only frames it was given (`src`:
//!   `on_frame`'s frame; none for every other op).
//! - Written: the bytes the application wrote on each stream (`wrote(x)`). Only `write` adds to one, and only its own
//!   bytes (`w`).
//!
//! - Sent: the most each sending part sent (`sent_end_spec`), which only a send moves, to where one of its frames ends
//!   (`tops_moved`).
//! - Reset: the code each sending part was reset with (`reset_code`). It never changes (RFC 9000 §13.3).
//!
//! `hist_step` composes, so a connection op states the same relation over the datagram's frames (`conn_hist_step`,
//! conn/stream_count.rs).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{end_on, stream_of};

verus! {

/// A STREAM frame of `src` on stream `id` carries `d.1` at offset `d.0`.
pub open spec fn frame_in(src: ISet<SpecFrame>, id: u64, d: (nat, Seq<u8>)) -> bool {
    exists|f: SpecFrame| #[trigger] src.contains(f) && (f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id
        == id && offset == d.0 && data == d.1)
}

/// Every piece stream `id`'s receiving part holds in `i1` was held in `i0` or is a frame of `src`.
pub open spec fn ins_from(i0: Seq<(nat, Seq<u8>)>, i1: Seq<(nat, Seq<u8>)>, id: u64, src: ISet<SpecFrame>) -> bool {
    forall|k: int| 0 <= k < i1.len() ==> i0.contains(#[trigger] i1[k]) || frame_in(src, id, i1[k])
}

/// A STOP_SENDING of stream `x` in `src` is what a reset with code `c` answers (`echo_code`).
pub open spec fn stop_echoed(src: ISet<SpecFrame>, x: u64, c: u64) -> bool {
    exists|e: u64| #[trigger] src.contains(SpecFrame::StopSending { stream_id: x, error_code: e }) && c == crate::send_stream::echo_code(e)
}

/// The record `r` of stream `x`'s reset, if the application's word did not make it, is of a STOP_SENDING in `src`.
pub open spec fn stop_rec(r: Option<(u64, bool)>, x: u64, src: ISet<SpecFrame>) -> bool {
    r matches Some(c) ==> !c.1 ==> stop_echoed(src, x, c.0)
}

/// The bytes `w` writes on stream `x`.
pub open spec fn write_on(w: Option<(u64, Seq<u8>)>, x: u64) -> Seq<u8> {
    match w {
        Some((id, d)) => if id == x {
            d
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    }
}

/// A sending part once reset stays reset, with the same code.
pub open spec fn codes_kept(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| s0.reset_rec(x) is Some ==> #[trigger] s1.reset_rec(x) == s0.reset_rec(x)
}

/// The resets on record are the same.
pub open spec fn codes_same(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| #[trigger] s1.reset_rec(x) == s0.reset_rec(x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint that receives a STOP_SENDING frame
//# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
//# "Send" state.
/// A sending part the op reset, if not on the application's word, was reset by a STOP_SENDING among `src`, with its code.
pub open spec fn stops_from(s0: Streams, s1: Streams, src: ISet<SpecFrame>) -> bool {
    forall|x: u64| s0.reset_rec(x) is None ==> stop_rec(#[trigger] s1.reset_rec(x), x, src)
}

/// The frames `out` take the most sent on stream `x` from `e0` to `e1`: each STREAM frame of `x` ends at or before `e1`, and
/// one ends there unless `e1` is `e0`.
pub open spec fn top_moved(out: ISet<SpecFrame>, x: u64, e0: u64, e1: u64) -> bool {
    &&& e0 <= e1
    &&& forall|f: SpecFrame| #[trigger] out.contains(f) ==> (f matches SpecFrame::Stream { stream_id, offset, data, .. } ==> stream_id
        == x ==> offset + data.len() <= e1)
    &&& e1 == e0 || exists|f: SpecFrame| #[trigger] out.contains(f) && ends_at(f, x, e1)
}

/// `f` is a STREAM frame of stream `x` ending at `e`.
pub open spec fn ends_at(f: SpecFrame, x: u64, e: u64) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == x && offset + data.len() == e
}

/// The most each sending part sent, after an op that sent the frames `out`. A part made by the op sent nothing before it.
pub open spec fn tops_moved(s0: Streams, s1: Streams, out: ISet<SpecFrame>) -> bool {
    &&& forall|x: u64| tops_at(s0, #[trigger] s1.tx_part(x), s1.wrote(x).len(), out, x)
    &&& tops_within(s0)
}

/// No sending part sent more than the application wrote on its stream.
pub open spec fn tops_within(s: Streams) -> bool {
    forall|x: u64| #[trigger] s.tx_part(x) matches Some(p) ==> p.sent_end_spec() <= s.wrote(x).len()
}

/// `tops_moved` of stream `x`, whose sending part the op leaves as `q`, `w` bytes written on it. With no part left the
/// frames are still of written bytes.
pub open spec fn tops_at(s0: Streams, q: Option<SendStream>, w: nat, out: ISet<SpecFrame>, x: u64) -> bool {
    match (s0.tx_part(x), q) {
        (_, None) => forall|f: SpecFrame| #[trigger] out.contains(f) ==> (f matches SpecFrame::Stream { stream_id, offset, data, .. }
            ==> stream_id == x ==> offset + data.len() <= w),
        (Some(p), Some(q)) => top_moved(out, x, p.sent_end_spec(), q.sent_end_spec()),
        (None, Some(q)) => s0.wrote(x).len() == 0 && top_moved(out, x, 0, q.sent_end_spec()),
    }
}

/// The frames of `sf`.
pub open spec fn frame_set(sf: Seq<SpecFrame>) -> ISet<SpecFrame> {
    ISet::new(|f: SpecFrame| exists|i: int| 0 <= i < sf.len() && sf[i] == f)
}

pub proof fn lemma_frame_set_add(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        frame_set(a + b) == frame_set(a).union(frame_set(b)),
{
    let c = a + b;
    assert forall|f: SpecFrame| #[trigger] frame_set(c).contains(f) == (frame_set(a).contains(f) || frame_set(b).contains(f)) by {
        if frame_set(a).contains(f) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == f;
            assert(c[i] == f);
        }
        if frame_set(b).contains(f) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == f;
            assert(c[a.len() + i] == f);
        }
        if frame_set(c).contains(f) {
            let i = choose|i: int| 0 <= i < c.len() && c[i] == f;
            if i < a.len() {
                assert(a[i] == f);
            } else {
                assert(b[i - a.len()] == f);
            }
        }
    }
    assert(frame_set(c) =~= frame_set(a).union(frame_set(b)));
}

/// `poll_frames`'s step: nothing received or written, the frames `sf` sent (`tx_gained`).
pub proof fn lemma_hist_poll(s0: Streams, s1: Streams, sf: Seq<SpecFrame>)
    requires
        turn_by(s0, s1),
        rx_kept(s0, s1),
        s1.tx_hist() == s0.tx_hist(),
        codes_same(s0, s1),
        tops_moved(s0, s1, frame_set(sf)),
    ensures
        hist_sent(s0, s1, ISet::empty(), None, frame_set(sf)),
{
    reveal(hist_core);
    assert forall|x: u64| rx_part_same(s0.rx_spec(x), #[trigger] s1.rx_spec(x)) && stop_moved(s0.rx_spec(x).stop, s1.rx_spec(x).stop, false) by {
        assert(rx_part_kept(s0.rx_spec(x), s1.rx_spec(x)));
    }
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, ISet::empty()) by {
        assert forall|k: int| 0 <= k < s1.rx_spec(x).ins.len() implies s0.rx_spec(x).ins.contains(
            #[trigger] s1.rx_spec(x).ins[k],
        ) by {
            assert(s0.rx_spec(x).ins[k] == s1.rx_spec(x).ins[k]);
        }
    }
    assert forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(None, x) by {
        lemma_same_writes(s0, s1, x);
        assert(s0.wrote(x) + write_on(None, x) =~= s0.wrote(x));
    }
}

/// Entry `i` replaced by one of its stream, whose frames `out` are; every other entry as it was.
pub(super) proof fn lemma_moved_at(s0: Streams, s1: Streams, i: int, out: ISet<SpecFrame>)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len() == s1.entries@.len(),
        forall|k: int| 0 <= k < s0.entries@.len() && k != i ==> #[trigger] s1.entries@[k] == s0.entries@[k],
        s1.entries@[i].id == s0.entries@[i].id,
        s0.entries@[i].send is Some && s1.entries@[i].send is Some,
        forall|f: SpecFrame| #[trigger] out.contains(f) ==> (f matches SpecFrame::Stream { stream_id, .. } ==> stream_id
            == s0.entries@[i].id),
        top_moved(out, s0.entries@[i].id, s0.entries@[i].send->0.sent_end_spec(), s1.entries@[i].send->0.sent_end_spec()),
    ensures
        tops_moved(s0, s1, out),
{
    reveal(wf_entries);
    lemma_tops_within(s0);
    lemma_part_at(s0, i);
    assert forall|x: u64| tops_at(s0, #[trigger] s1.tx_part(x), s1.wrote(x).len(), out, x) by {
        if s1.tx_part(x) is Some {
            let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == x;
            lemma_part_at(s0, k);
        }
    }
}

/// An op that sends nothing: no sending part's most sent moves.
#[verifier::opaque]
pub open spec fn tops_kept(s0: Streams, s1: Streams) -> bool {
    tops_moved(s0, s1, ISet::empty())
}

/// `tops_kept`, entry by entry: each sending part is one `s0` had, its most sent the same, or one made since on a stream
/// nothing was written on.
pub(super) proof fn lemma_tops_entries(s0: Streams, s1: Streams)
    requires
        s0.wf(),
        forall|k: int| 0 <= k < s1.entries@.len() ==> top_from(s0, #[trigger] s1.entries@[k]),
    ensures
        tops_kept(s0, s1),
{
    reveal(tops_kept);
    lemma_tops_within(s0);
    assert forall|x: u64| tops_at(s0, #[trigger] s1.tx_part(x), s1.wrote(x).len(), ISet::empty(), x) by {
        if s1.tx_part(x) is Some {
            let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == x;
            assert(top_from(s0, s1.entries@[k]));
            if has_id(s0.entries@, x) && s0.tx_part(x) is Some {
                let j = choose|j: int| 0 <= j < s0.entries@.len() && (#[trigger] s0.entries@[j]).id == x;
                lemma_part_at(s0, j);
            }
        }
    }
}

/// `lemma_tops_entries`' condition on one entry.
pub(super) open(super) spec fn top_from(s0: Streams, e: Entry) -> bool {
    e.send matches Some(q) ==> match s0.tx_part(e.id) {
        Some(p) => q.sent_end_spec() == p.sent_end_spec(),
        None => s0.wrote(e.id).len() == 0 && q.sent_end_spec() == 0,
    }
}

/// Entry `i` replaced by one of its stream, its most sent kept; every other entry as it was.
pub(super) proof fn lemma_tops_swap(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len() == s1.entries@.len(),
        forall|k: int| 0 <= k < s0.entries@.len() && k != i ==> #[trigger] s1.entries@[k] == s0.entries@[k],
        top_from(s0, s1.entries@[i]),
    ensures
        tops_kept(s0, s1),
{
    assert forall|k: int| 0 <= k < s1.entries@.len() implies top_from(s0, #[trigger] s1.entries@[k]) by {
        if k != i {
            lemma_part_at(s0, k);
        }
    }
    lemma_tops_entries(s0, s1);
}

/// `lemma_tops_within`, for the glue.
pub proof fn lemma_wf_tops(s: Streams)
    requires
        s.wf(),
    ensures
        tops_within(s),
{
    lemma_tops_within(s);
}

/// What the application wrote on a request stream whose sending part has not ended fits a stream (RFC 9000 §4.5).
pub proof fn lemma_wrote_fits(s: Streams, id: u64)
    requires
        s.wf(),
        id % 4 == 0,
        !s.send_ended(id),
    ensures
        s.wrote(id).len() <= VARINT_MAX,
{
    reveal(wf_entries);
    reveal(wf_fins);
    reveal(wf_wrote);
    if has_id(s.entries@, id) {
        let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
        assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
        assert(wrote_ok(s.entries@[k], s.fins@));
        s.entries@[k].send->0.lemma_wf();
    } else if s.ids_spec().peer_created_spec(id) {
        assert(s.rtr@.contains_key(id));
        assert(s.removed@.contains(id));
        assert(ended_rec(s.fins@.fins, s.resets@, id));
    } else {
        reveal(wf_limits);
        s.ids.lemma_wf();
        assert(!created(s.ids, id));
        assert(wrote_at(s.fins@, id) == Seq::<u8>::empty());
    }
}

/// A receiving part of no known final size is in the "Recv" state (RFC 9000 §3.2).
pub proof fn lemma_wf_recv(s: Streams)
    requires
        s.wf(),
    ensures
        forall|x: u64| (#[trigger] s.rx_spec(x)).final_size is None ==> s.rx_spec(x).state is Recv,
{
    s.lemma_rx_history();
    assert forall|x: u64| (#[trigger] s.rx_spec(x)).final_size is None implies s.rx_spec(x).state is Recv by {
        crate::recv_stream::lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    }
}

pub(super) proof fn lemma_tops_refl(s0: Streams, s1: Streams)
    requires
        s0.wf(),
        s1.entries == s0.entries,
    ensures
        tops_kept(s0, s1),
{
    reveal(tops_kept);
    lemma_tops_within(s0);
    assert forall|x: u64| #[trigger] s1.tx_part(x) == s0.tx_part(x) by {}
}

proof fn lemma_tops_within(s: Streams)
    requires
        s.wf(),
    ensures
        tops_within(s),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert forall|x: u64| #[trigger] s.tx_part(x) matches Some(_) implies s.tx_part(x)->0.sent_end_spec() <= s.wrote(x).len() by {
        let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == x;
        lemma_part_at(s, k);
        lemma_wrote_part(s.entries@, k, s.resets@, s.removed@, s.fins@);
        assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
        s.entries@[k].send->0.lemma_wf();
    }
}

pub(super) broadcast proof fn lemma_tops_self(s0: Streams, s1: Streams)
    requires
        s0.wf(),
        s1.entries == s0.entries,
    ensures
        #[trigger] tops_kept(s0, s1),
{
    lemma_tops_refl(s0, s1);
}

pub(super) broadcast proof fn lemma_tops_steps(s0: Streams, s1: Streams, s2: Streams)
    requires
        #[trigger] tops_kept(s0, s1),
        #[trigger] tops_kept(s1, s2),
        s1.fins == s0.fins,
    ensures
        tops_kept(s0, s2),
{
    lemma_tops_trans(s0, s1, s2);
}

pub proof fn lemma_tops_trans(s0: Streams, s1: Streams, s2: Streams)
    requires
        tops_kept(s0, s1),
        tops_kept(s1, s2),
        forall|x: u64| #[trigger] s0.wrote(x).len() <= s1.wrote(x).len(),
    ensures
        tops_kept(s0, s2),
{
    reveal(tops_kept);
    let e = ISet::<SpecFrame>::empty();
    assert(e.union(e) =~= e);
    lemma_moved_trans(s0, s1, s2, e, e, e);
}

/// `tops_moved` composes: the frames of both.
pub proof fn lemma_moved_trans(s0: Streams, s1: Streams, s2: Streams, a: ISet<SpecFrame>, b: ISet<SpecFrame>, out: ISet<SpecFrame>)
    requires
        tops_moved(s0, s1, a),
        tops_moved(s1, s2, b),
        out == a.union(b),
        forall|x: u64| #[trigger] s0.wrote(x).len() <= s1.wrote(x).len(),
        a == ISet::<SpecFrame>::empty() || forall|x: u64| #[trigger] s1.wrote(x).len() <= s2.wrote(x).len(),
    ensures
        tops_moved(s0, s2, out),
{
    assert forall|x: u64| tops_at(s0, #[trigger] s2.tx_part(x), s2.wrote(x).len(), out, x) by {
        assert(s0.wrote(x).len() <= s1.wrote(x).len());
        assert(tops_at(s0, s1.tx_part(x), s1.wrote(x).len(), a, x));
        assert(tops_at(s1, s2.tx_part(x), s2.wrote(x).len(), b, x));
        if a != ISet::<SpecFrame>::empty() {
            assert(s1.wrote(x).len() <= s2.wrote(x).len());
        }
        assert forall|f: SpecFrame| #[trigger] out.contains(f) == (a.contains(f) || b.contains(f)) by {}
        if let Some(q) = s2.tx_part(x) {
            let e0 = match s0.tx_part(x) {
                Some(p) => p.sent_end_spec(),
                None => 0,
            };
            let e1 = match s1.tx_part(x) {
                Some(p) => p.sent_end_spec(),
                None => e0,
            };
            if s1.tx_part(x) is None {
                assert(e0 == 0);
                assert(top_moved(a, x, 0, 0));
                assert(top_moved(b, x, 0, q.sent_end_spec()));
            }
            lemma_top_trans(a, b, x, e0, e1, q.sent_end_spec());
        } else if let Some(p) = s1.tx_part(x) {
            assert(p.sent_end_spec() <= s1.wrote(x).len());
        }
    }
}

/// `top_moved` composes.
proof fn lemma_top_trans(a: ISet<SpecFrame>, b: ISet<SpecFrame>, x: u64, e0: u64, e1: u64, e2: u64)
    requires
        top_moved(a, x, e0, e1),
        top_moved(b, x, e1, e2),
    ensures
        top_moved(a.union(b), x, e0, e2),
{
    let u = a.union(b);
    assert forall|f: SpecFrame| #[trigger] u.contains(f) == (a.contains(f) || b.contains(f)) by {}
    if e2 != e1 {
        let f = choose|f: SpecFrame| #[trigger] b.contains(f) && ends_at(f, x, e2);
        assert(u.contains(f));
    } else if e1 != e0 {
        let f = choose|f: SpecFrame| #[trigger] a.contains(f) && ends_at(f, x, e1);
        assert(u.contains(f));
    }
}

/// One op from `s0` to `s1` that sends nothing, given the frames `src` and writing `w` (module doc).
pub open spec fn hist_step(s0: Streams, s1: Streams, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>) -> bool {
    hist_sent(s0, s1, src, w, ISet::empty())
}

/// One op from `s0` to `s1` that sends the frames `out`, given the frames `src` and writing `w` (module doc).
pub open spec fn hist_sent(s0: Streams, s1: Streams, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>) -> bool {
    hist_by(s0, s1, src, w, out, None)
}

/// `hist_sent` of an op that may stop reading stream `stp` (`stop_sending`; no other op stops one).
pub open spec fn hist_by(
    s0: Streams,
    s1: Streams,
    src: ISet<SpecFrame>,
    w: Option<(u64, Seq<u8>)>,
    out: ISet<SpecFrame>,
    stp: Option<u64>,
) -> bool {
    // No stream waits longer to be read for what the op did (turns.rs).
    hist_core(s0, s1, src, w, out, stp) && turn_by(s0, s1)
}

/// `hist_quiet` of a delivery: what it does to the queue is `turn_served`.
pub open spec fn hist_served(s0: Streams, s1: Streams) -> bool {
    hist_core(s0, s1, ISet::empty(), None, ISet::empty(), None)
}

/// `hist_by` but the queue.
#[verifier::opaque]
pub open spec fn hist_core(
    s0: Streams,
    s1: Streams,
    src: ISet<SpecFrame>,
    w: Option<(u64, Seq<u8>)>,
    out: ISet<SpecFrame>,
    stp: Option<u64>,
) -> bool {
    &&& tops_moved(s0, s1, out)
    &&& forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, src)
    &&& forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x)
    &&& w is None ==> s1.tx_hist() == s0.tx_hist()
    &&& codes_kept(s0, s1)
    &&& stops_from(s0, s1, src)
    // An op given no frame leaves every receiving part's pieces, final size and state.
    &&& src == ISet::<SpecFrame>::empty() ==> rx_same(s0, s1)
    &&& stopped_by(s0, s1, stp)
}

/// Every receiving part's STOP_SENDING code is as it was, but for a first one on stream `stp`.
pub open spec fn stopped_by(s0: Streams, s1: Streams, stp: Option<u64>) -> bool {
    forall|x: u64| stop_moved(s0.rx_spec(x).stop, (#[trigger] s1.rx_spec(x)).stop, stp == Some(x))
}

pub open spec fn stop_moved(a: Option<u64>, b: Option<u64>, may: bool) -> bool {
    b == a || may && a is None
}

/// `rx_same`, and no receiving part stopped.
pub open spec fn rx_kept(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| rx_part_kept(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
}

pub open spec fn rx_part_kept(a: SpecRecv, b: SpecRecv) -> bool {
    rx_part_same(a, b) && b.stop == a.stop
}

/// Every receiving part holds the same pieces with the same final size, in the same state but for a delivery of the last
/// byte (RFC 9000 §3.2, "Data Recvd" to "Data Read").
pub open spec fn rx_same(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| rx_part_same(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
}

pub open spec fn rx_part_same(a: SpecRecv, b: SpecRecv) -> bool {
    b.ins == a.ins && b.final_size == a.final_size && (b.state == a.state || (a.state is DataRecvd && b.state is DataRead))
}

/// `c`'s streams, if it has any, are `o`'s with nothing more written, none more reset or stopped, and no acknowledgement forgotten.
pub open spec fn writes_kept(o: Option<Streams>, c: Option<Streams>) -> bool {
    match (o, c) {
        (_, None) => true,
        (Some(s0), Some(s1)) => {
            &&& s1.tx_hist() == s0.tx_hist()
            &&& forall|x: u64| #[trigger] s1.reset_code(x) == s0.reset_code(x)
            &&& forall|x: u64| (#[trigger] s1.rx_spec(x)).stop == s0.rx_spec(x).stop
            &&& s0.marks_spec().heard.subset_of(s1.marks_spec().heard)
        },
        (None, Some(_)) => false,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send a STREAM or
//# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
//# any terminal state -- that is, after sending a RESET_STREAM frame.
/// Master clause A, sent bytes: a STREAM frame `f` carries what the application wrote on its stream (`stream_from`), which
/// is not reset; a RESET_STREAM frame carries the code its stream was reset with, and the client acknowledged neither one nor all the
/// stream sent (`over_heard`); a STOP_SENDING the code it was stopped
/// with. We send no STREAM_DATA_BLOCKED. Nor does a STREAM frame begin with what the client acknowledged (`unheard`).
pub open spec fn frame_written(s: Option<Streams>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, fin } => match s {
            Some(s0) => stream_from(s0, stream_id, offset, data, fin) && s0.reset_code(stream_id) is None && unheard(s0.marks_spec(), f),
            None => false,
        },
        SpecFrame::ResetStream { stream_id, error_code, final_size } => match s {
            Some(s0) => s0.reset_code(stream_id) == Some(error_code) && !over_heard(stream_id, final_size as nat, s0.marks_spec()),
            None => false,
        },
        SpecFrame::StreamDataBlocked { .. } => false,
        SpecFrame::StopSending { stream_id, error_code } => match s {
            Some(s0) => s0.rx_spec(stream_id).stop == Some(error_code),
            None => false,
        },
        _ => true,
    }
}

/// `frame_written` of every frame of `sf`.
pub open spec fn frames_written(s: Option<Streams>, sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> frame_written(s, #[trigger] sf[i])
}

/// `sf` holds none of the frames a sending part sends.
pub open spec fn no_stream(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is Stream || sf[i] is ResetStream || sf[i] is StreamDataBlocked || sf[i]
        is StopSending)
}

/// `s` counts the bytes `f` sent (`Streams::ends_spec`), so that the client's credit covers them
/// (`Streams::lemma_send_limits`); and the stream of a RESET_STREAM or a STOP_SENDING sent is reset, at that size, or stopped.
#[verifier::opaque]
pub open spec fn end_counted(s: Streams, f: SpecFrame) -> bool {
    &&& stream_of(f) matches Some(id) ==> s.ends_spec().contains_key(id) && end_on(f, id) <= s.ends_spec()[id]
    &&& f matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> s.send_reset(stream_id) && s.ends_spec()[stream_id] == final_size
    &&& f matches SpecFrame::StopSending { stream_id, .. } ==> s.rx_spec(stream_id).stop is Some
}

/// `end_counted` of every frame of `sf`.
pub open spec fn ends_counted(s: Streams, sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> end_counted(s, #[trigger] sf[i])
}

/// What was counted stays so: no byte sent is forgotten.
pub proof fn lemma_ends_kept(s: Streams, s2: Streams, sf: Seq<SpecFrame>)
    requires
        ends_counted(s, sf),
        ends_up(s, s2),
        forall|j: u64| super::count::stop_stays(s.rx_spec(j), #[trigger] s2.rx_spec(j)),
    ensures
        ends_counted(s2, sf),
{
    reveal(end_counted);
    assert forall|i: int| 0 <= i < sf.len() implies end_counted(s2, #[trigger] sf[i]) by {
        assert(end_counted(s, sf[i]));
        if let SpecFrame::StopSending { stream_id, .. } = sf[i] {
            assert(super::count::stop_stays(s.rx_spec(stream_id), s2.rx_spec(stream_id)));
        }
        if let Some(id) = stream_of(sf[i]) {
            assert(s.ends_spec().contains_key(id));
        }
    }
}

/// A frame the sending part may send is counted.
pub proof fn lemma_end_counted(s: Streams, f: SpecFrame)
    requires
        s.wf(),
        tx_ok(s, f),
    ensures
        end_counted(s, f),
{
    reveal(end_counted);
    s.lemma_send_limits();
    if let Some(id) = stream_of(f) {
        assert(s.tx_part(id) is Some);
    }
}

/// `f` is a frame of a stream's sending part.
pub open spec fn tx_data(f: SpecFrame) -> bool {
    f is Stream || f is ResetStream
}

/// What a frame the streams gave says of them as they then are: a RESET_STREAM's Final Size is the most sent (`tx_ok`).
pub open spec fn frame_held(s: Option<Streams>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { .. } => s matches Some(t) && end_counted(t, f),
        SpecFrame::ResetStream { .. } | SpecFrame::StopSending { .. } => s matches Some(t) && tx_ok(t, f) && end_counted(t, f),
        _ => true,
    }
}

pub open spec fn frames_held(s: Option<Streams>, sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> frame_held(s, #[trigger] sf[i])
}

/// What a STREAM frame may carry depends only on what was written.
pub proof fn lemma_written_kept(o: Option<Streams>, c: Option<Streams>, sf: Seq<SpecFrame>)
    requires
        writes_kept(o, c),
        frames_written(c, sf),
    ensures
        frames_written(o, sf),
{
    assert forall|i: int| 0 <= i < sf.len() implies frame_written(o, #[trigger] sf[i]) by {
        assert(frame_written(c, sf[i]));
        if let SpecFrame::StopSending { stream_id, .. } = sf[i] {
            assert(c->0.rx_spec(stream_id).stop == o->0.rx_spec(stream_id).stop);
        }
        if let SpecFrame::Stream { stream_id, .. } = sf[i] {
            lemma_same_writes(o->0, c->0, stream_id);
            assert(c->0.reset_code(stream_id) == o->0.reset_code(stream_id));
        }
        if let SpecFrame::ResetStream { stream_id, .. } = sf[i] {
            assert(c->0.reset_code(stream_id) == o->0.reset_code(stream_id));
        }
    }
}

pub proof fn lemma_same_writes(s0: Streams, s1: Streams, x: u64)
    requires
        s1.tx_hist() == s0.tx_hist(),
    ensures
        s1.wrote(x) == s0.wrote(x),
        s1.fin_sent(x) == s0.fin_sent(x),
{
}

pub proof fn lemma_quiet_writes(s0: Streams, s1: Streams)
    requires
        hist_quiet(s0, s1),
    ensures
        s1.tx_hist() == s0.tx_hist(),
{
    lemma_sent_writes(s0, s1, ISet::empty());
}

/// A send writes nothing.
pub proof fn lemma_sent_writes(s0: Streams, s1: Streams, out: ISet<SpecFrame>)
    requires
        hist_sent(s0, s1, ISet::empty(), None, out),
    ensures
        s1.tx_hist() == s0.tx_hist(),
{
    reveal(hist_core);
}

/// Streams left alone, under frames none of which is a STREAM frame.
pub proof fn lemma_sent_none(s: Streams, out: ISet<SpecFrame>)
    requires
        s.wf(),
        forall|f: SpecFrame| #[trigger] out.contains(f) ==> !(f is Stream),
    ensures
        hist_sent(s, s, ISet::empty(), None, out),
{
    lemma_tops_within(s);
    lemma_tops_refl(s, s);
    lemma_turn_refl(s);
    lemma_hist_same(s, s, ISet::empty());
    reveal(hist_core);
}

pub proof fn lemma_frame_set_empty()
    ensures
        frame_set(Seq::<SpecFrame>::empty()) == ISet::<SpecFrame>::empty(),
{
    assert(frame_set(Seq::<SpecFrame>::empty()) =~= ISet::<SpecFrame>::empty());
}

/// An op given no frame and writing nothing.
pub open spec fn hist_quiet(s0: Streams, s1: Streams) -> bool {
    hist_step(s0, s1, ISet::empty(), None)
}

/// Fresh streams: nothing held, nothing written, nothing sent, none reset or stopped.
pub open spec fn hist_fresh(s: Streams) -> bool {
    &&& forall|x: u64| (#[trigger] s.rx_spec(x)).ins.len() == 0 && s.rx_spec(x).final_size is None && s.rx_spec(x).state is Recv && s.wrote(x).len() == 0
    &&& tops_within(s)
    &&& forall|x: u64| #[trigger] s.reset_rec(x) is None
    &&& forall|x: u64| (#[trigger] s.rx_spec(x)).stop is None
}

/// The same pieces and the same writes: a quiet step.
pub proof fn lemma_hist_same(s0: Streams, s1: Streams, src: ISet<SpecFrame>)
    requires
        turn_by(s0, s1),
        rx_kept(s0, s1),
        s1.tx_hist() == s0.tx_hist(),
        codes_same(s0, s1),
        tops_kept(s0, s1),
    ensures
        hist_step(s0, s1, src, None),
{
    assert(rx_same(s0, s1)) by {
        assert forall|x: u64| rx_part_same(s0.rx_spec(x), #[trigger] s1.rx_spec(x)) by {
            assert(rx_part_kept(s0.rx_spec(x), s1.rx_spec(x)));
        }
    }
    assert(stopped_by(s0, s1, None)) by {
        assert forall|x: u64| stop_moved(s0.rx_spec(x).stop, (#[trigger] s1.rx_spec(x)).stop, false) by {
            assert(rx_part_kept(s0.rx_spec(x), s1.rx_spec(x)));
        }
    }
    lemma_hist_stop(s0, s1, src, None);
}

/// `lemma_hist_same` of an op that may stop reading stream `stp`.
pub proof fn lemma_hist_stop(s0: Streams, s1: Streams, src: ISet<SpecFrame>, stp: Option<u64>)
    requires
        turn_by(s0, s1),
        rx_same(s0, s1),
        stopped_by(s0, s1, stp),
        s1.tx_hist() == s0.tx_hist(),
        codes_same(s0, s1),
        tops_kept(s0, s1),
    ensures
        hist_by(s0, s1, src, None, ISet::empty(), stp),
{
    lemma_core_stop(s0, s1, src, stp);
}

/// `lemma_hist_stop` but the queue.
pub proof fn lemma_core_stop(s0: Streams, s1: Streams, src: ISet<SpecFrame>, stp: Option<u64>)
    requires
        rx_same(s0, s1),
        stopped_by(s0, s1, stp),
        s1.tx_hist() == s0.tx_hist(),
        codes_same(s0, s1),
        tops_kept(s0, s1),
    ensures
        hist_core(s0, s1, src, None, ISet::empty(), stp),
{
    reveal(hist_core);
    reveal(tops_kept);
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, src) by {
        assert forall|k: int| 0 <= k < s1.rx_spec(x).ins.len() implies s0.rx_spec(x).ins.contains(
            #[trigger] s1.rx_spec(x).ins[k],
        ) by {
            assert(s0.rx_spec(x).ins[k] == s1.rx_spec(x).ins[k]);
        }
    }
    assert forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(None, x) by {
        lemma_same_writes(s0, s1, x);
        assert(s0.wrote(x) + write_on(None, x) =~= s0.wrote(x));
    }
}

/// `lemma_hist_same` but the queue: a delivery.
pub proof fn lemma_core_same(s0: Streams, s1: Streams)
    requires
        rx_kept(s0, s1),
        s1.tx_hist() == s0.tx_hist(),
        codes_same(s0, s1),
        tops_kept(s0, s1),
    ensures
        hist_served(s0, s1),
{
    assert(rx_same(s0, s1)) by {
        assert forall|x: u64| rx_part_same(s0.rx_spec(x), #[trigger] s1.rx_spec(x)) by {
            assert(rx_part_kept(s0.rx_spec(x), s1.rx_spec(x)));
        }
    }
    assert(stopped_by(s0, s1, None)) by {
        assert forall|x: u64| stop_moved(s0.rx_spec(x).stop, (#[trigger] s1.rx_spec(x)).stop, false) by {
            assert(rx_part_kept(s0.rx_spec(x), s1.rx_spec(x)));
        }
    }
    lemma_core_stop(s0, s1, ISet::empty(), None);
}

pub proof fn lemma_tops_id(s: Streams)
    requires
        s.wf(),
    ensures
        tops_kept(s, s),
{
    lemma_tops_refl(s, s);
}

/// Streams left alone: a quiet step.
pub proof fn lemma_hist_refl(s: Streams, src: ISet<SpecFrame>)
    requires
        s.wf(),
    ensures
        hist_step(s, s, src, None),
{
    lemma_tops_refl(s, s);
    lemma_turn_refl(s);
    lemma_hist_same(s, s, src);
}

/// Nothing received, `w` written: a step.
pub proof fn lemma_hist_app(s0: Streams, s1: Streams, w: Option<(u64, Seq<u8>)>)
    requires
        turn_by(s0, s1),
        forall|x: u64| #[trigger] s1.rx_spec(x) == s0.rx_spec(x),
        forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x),
        w is None ==> s1.tx_hist() == s0.tx_hist(),
        codes_kept(s0, s1),
        stops_from(s0, s1, ISet::empty()),
        tops_kept(s0, s1),
    ensures
        hist_step(s0, s1, ISet::empty(), w),
{
    reveal(hist_core);
    reveal(tops_kept);
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, ISet::empty()) by {
        assert forall|k: int| 0 <= k < s1.rx_spec(x).ins.len() implies s0.rx_spec(x).ins.contains(
            #[trigger] s1.rx_spec(x).ins[k],
        ) by {
            assert(s0.rx_spec(x).ins[k] == s1.rx_spec(x).ins[k]);
        }
    }
}

/// A quiet step writes the empty write.
pub proof fn lemma_hist_empty_write(s0: Streams, s1: Streams, w: Option<(u64, Seq<u8>)>)
    requires
        hist_quiet(s0, s1),
        w matches Some(d) ==> d.1.len() == 0,
    ensures
        hist_step(s0, s1, ISet::empty(), w),
{
    reveal(hist_core);
    assert forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x) by {
        assert(s1.wrote(x) == s0.wrote(x) + write_on(None, x));
        assert(write_on(w, x) =~= write_on(None, x));
    }
}

/// `hist_sent` composes: the frames of both, the write of whichever writes.
pub proof fn lemma_sent_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    src1: ISet<SpecFrame>,
    src2: ISet<SpecFrame>,
    src: ISet<SpecFrame>,
    w1: Option<(u64, Seq<u8>)>,
    w2: Option<(u64, Seq<u8>)>,
    a: ISet<SpecFrame>,
    b: ISet<SpecFrame>,
)
    requires
        hist_sent(s0, s1, src1, w1, a),
        hist_sent(s1, s2, src2, w2, b),
        src1.subset_of(src),
        src2.subset_of(src),
        w1 is None || w2 is None,
    ensures
        hist_sent(s0, s2, src, if w1 is Some { w1 } else { w2 }, a.union(b)),
{
    lemma_core_trans(s0, s1, s2, src1, src2, src, w1, w2, a, b);
    lemma_turn_trans(s0, s1, s2);
}

/// `lemma_sent_trans` but the queue.
pub proof fn lemma_core_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    src1: ISet<SpecFrame>,
    src2: ISet<SpecFrame>,
    src: ISet<SpecFrame>,
    w1: Option<(u64, Seq<u8>)>,
    w2: Option<(u64, Seq<u8>)>,
    a: ISet<SpecFrame>,
    b: ISet<SpecFrame>,
)
    requires
        hist_core(s0, s1, src1, w1, a, None),
        hist_core(s1, s2, src2, w2, b, None),
        src1.subset_of(src),
        src2.subset_of(src),
        w1 is None || w2 is None,
    ensures
        hist_core(s0, s2, src, if w1 is Some { w1 } else { w2 }, a.union(b), None),
{
    reveal(hist_core);
    assert forall|x: u64| #[trigger] s0.wrote(x).len() <= s1.wrote(x).len() by {
        assert(s1.wrote(x) == s0.wrote(x) + write_on(w1, x));
    }
    assert forall|x: u64| #[trigger] s1.wrote(x).len() <= s2.wrote(x).len() by {
        assert(s2.wrote(x) == s1.wrote(x) + write_on(w2, x));
    }
    lemma_moved_trans(s0, s1, s2, a, b, a.union(b));
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s2.rx_spec(x).ins, x, src) by {
        let i0 = s0.rx_spec(x).ins;
        let i1 = s1.rx_spec(x).ins;
        let i2 = s2.rx_spec(x).ins;
        assert(ins_from(i0, i1, x, src1));
        assert forall|k: int| 0 <= k < i2.len() implies i0.contains(#[trigger] i2[k]) || frame_in(src, x, i2[k]) by {
            if i1.contains(i2[k]) {
                let j = choose|j: int| 0 <= j < i1.len() && i1[j] == i2[k];
                assert(i0.contains(i1[j]) || frame_in(src1, x, i1[j]));
                if !i0.contains(i1[j]) {
                    lemma_frame_in_mono(src1, src, x, i1[j]);
                }
            } else {
                lemma_frame_in_mono(src2, src, x, i2[k]);
            }
        }
    }
    assert forall|x: u64| stop_moved(s0.rx_spec(x).stop, (#[trigger] s2.rx_spec(x)).stop, false) by {
        assert(stop_moved(s0.rx_spec(x).stop, s1.rx_spec(x).stop, false));
    }
    if src == ISet::<SpecFrame>::empty() {
        assert(src1 =~= src);
        assert(src2 =~= src);
        assert forall|x: u64| rx_part_same(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
            assert(rx_part_same(s0.rx_spec(x), s1.rx_spec(x)));
        }
    }
    assert(codes_kept(s0, s2) && stops_from(s0, s2, src)) by {
        assert forall|x: u64| s0.reset_rec(x) is Some implies #[trigger] s2.reset_rec(x) == s0.reset_rec(x) by {
            assert(s1.reset_rec(x) == s0.reset_rec(x));
        }
        assert forall|x: u64| s0.reset_rec(x) is None implies stop_rec(#[trigger] s2.reset_rec(x), x, src) by {
            if s1.reset_rec(x) is Some {
                assert(s2.reset_rec(x) == s1.reset_rec(x));
            }
        }
    }
    let w = if w1 is Some { w1 } else { w2 };
    assert forall|x: u64| #[trigger] s2.wrote(x) == s0.wrote(x) + write_on(w, x) by {
        assert(s1.wrote(x) == s0.wrote(x) + write_on(w1, x));
        assert(s2.wrote(x) =~= s0.wrote(x) + write_on(w, x));
    }
}

/// A delivery, then anything that takes, writes and sends nothing.
pub proof fn lemma_hist_served_quiet(s0: Streams, s1: Streams, s2: Streams)
    requires
        hist_served(s0, s1),
        turn_served(s0, s1),
        hist_quiet(s1, s2),
    ensures
        hist_served(s0, s2),
        turn_served(s0, s2),
{
    let e = ISet::<SpecFrame>::empty();
    lemma_core_trans(s0, s1, s2, e, e, e, None, None, e, e);
    assert(e.union(e) =~= e);
    lemma_served_then(s0, s1, s2);
}

/// `hist_sent`, then a quiet step.
pub proof fn lemma_sent_quiet(s0: Streams, s1: Streams, s2: Streams, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>)
    requires
        hist_sent(s0, s1, src, w, out),
        hist_quiet(s1, s2),
    ensures
        hist_sent(s0, s2, src, w, out),
{
    let e = ISet::<SpecFrame>::empty();
    lemma_sent_trans(s0, s1, s2, src, e, src, w, None, out, e);
    assert(out.union(e) =~= out);
}

/// `hist_step` composes: the frames of both, the write of whichever writes.
pub proof fn lemma_hist_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    src1: ISet<SpecFrame>,
    src2: ISet<SpecFrame>,
    src: ISet<SpecFrame>,
    w1: Option<(u64, Seq<u8>)>,
    w2: Option<(u64, Seq<u8>)>,
)
    requires
        hist_step(s0, s1, src1, w1),
        hist_step(s1, s2, src2, w2),
        src1.subset_of(src),
        src2.subset_of(src),
        w1 is None || w2 is None,
    ensures
        hist_step(s0, s2, src, if w1 is Some { w1 } else { w2 }),
{
    let e = ISet::<SpecFrame>::empty();
    lemma_sent_trans(s0, s1, s2, src1, src2, src, w1, w2, e, e);
    assert(e.union(e) =~= e);
}

pub proof fn lemma_frame_in_mono(a: ISet<SpecFrame>, b: ISet<SpecFrame>, id: u64, d: (nat, Seq<u8>))
    requires
        frame_in(a, id, d),
        a.subset_of(b),
    ensures
        frame_in(b, id, d),
{
    let f = choose|f: SpecFrame| #[trigger] a.contains(f) && (f matches SpecFrame::Stream { stream_id, offset, data, .. }
        && stream_id == id && offset == d.0 && data == d.1);
    assert(b.contains(f));
}

/// A step given fewer frames is one given more.
pub proof fn lemma_hist_more(s0: Streams, s1: Streams, a: ISet<SpecFrame>, b: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>)
    requires
        hist_step(s0, s1, a, w),
        a.subset_of(b),
    ensures
        hist_step(s0, s1, b, w),
{
    reveal(hist_core);
    if b == ISet::<SpecFrame>::empty() {
        assert(a =~= b);
    }
    assert forall|x: u64| s0.reset_rec(x) is None implies stop_rec(#[trigger] s1.reset_rec(x), x, b) by {
        assert(stop_rec(s1.reset_rec(x), x, a));
    }
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, b) by {
        let i1 = s1.rx_spec(x).ins;
        assert(ins_from(s0.rx_spec(x).ins, i1, x, a));
        assert forall|k: int| 0 <= k < i1.len() implies s0.rx_spec(x).ins.contains(#[trigger] i1[k]) || frame_in(b, x, i1[k]) by {
            if !s0.rx_spec(x).ins.contains(i1[k]) {
                lemma_frame_in_mono(a, b, x, i1[k]);
            }
        }
    }
}

pub proof fn lemma_hist_quiet_trans(s0: Streams, s1: Streams, s2: Streams)
    requires
        hist_quiet(s0, s1),
        hist_quiet(s1, s2),
    ensures
        hist_quiet(s0, s2),
{
    let e = ISet::<SpecFrame>::empty();
    lemma_hist_trans(s0, s1, s2, e, e, e, None, None);
}

/// A send that pushes no event resets and stops nothing.
pub proof fn lemma_sent_codes(s0: Streams, s1: Streams, out: ISet<SpecFrame>)
    requires
        hist_sent(s0, s1, ISet::empty(), None, out),
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
    ensures
        forall|x: u64| #[trigger] s1.reset_code(x) == s0.reset_code(x),
        forall|x: u64| (#[trigger] s1.rx_spec(x)).stop == s0.rx_spec(x).stop,
{
    reveal(hist_core);
    reveal(peer_step);
    assert forall|x: u64| #[trigger] s1.reset_code(x) == s0.reset_code(x) by {
        if s1.reset_code(x) is Some && s0.reset_code(x) is None {
            assert(s1.send_reset(x) && !s0.send_reset(x));
        }
    }
}

/// A write a request stream refuses (`stream_writable`'s condition, at `n` bytes), its sending part made and not removed:
/// that part ended, or `n` more bytes would pass the largest stream offset (RFC 9000 §4.5).
pub proof fn lemma_refused_ended(s: Streams, id: u64, n: nat)
    requires
        s.wf(),
        id % 4 == 0,
        s.rx_spec(id).events.len() > 0,
        !s.is_removed(id),
        !(match s.tx_part(id) {
            Some(p) => write_ok(p, n),
            None => s.uni_openable(id) && n <= VARINT_MAX,
        }),
    ensures
        s.send_ended(id) || s.wrote(id).len() + n > VARINT_MAX,
{
    reveal(wf_entries);
    reveal(wf_fins);
    let a = s.entries@;
    assert(s.rx_trace(id).len() > 0);
    assert(s.rtr@.contains_key(id));
    assert(has_id(a, id));
    let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == id;
    lemma_part_at(s, k);
    assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
    let p = a[k].send->0;
    p.lemma_wf();
    assert(wrote_ok(a[k], s.fins@));
    if fin_of(a[k]) {
        assert(ended_rec(s.fins@.fins, s.resets@, id));
    }
}

/// A request stream whose sending part was made and not removed: it was reset exactly if its entry says so.
pub proof fn lemma_reset_flag(s: Streams, id: u64)
    requires
        s.wf(),
        id % 4 == 0,
        s.rx_spec(id).events.len() > 0,
        !s.is_removed(id),
    ensures
        s.part_reset(id) == s.send_reset(id),
{
    reveal(wf_entries);
    let a = s.entries@;
    assert(s.rx_trace(id).len() > 0);
    assert(s.rtr@.contains_key(id));
    assert(has_id(a, id));
    let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == id;
    lemma_part_at(s, k);
    assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
    let p = a[k].send->0;
    p.lemma_wf();
}

/// A write our own first stream refuses, the peer allowing one: the stream ended, or `n` more bytes would pass the largest
/// stream offset.
pub proof fn lemma_own_refused(s: Streams, n: nat)
    requires
        s.wf(),
        s.ids_spec().local_uni_limit_spec() > 0,
        !(match s.tx_part(3) {
            Some(p) => write_ok(p, n),
            None => s.uni_openable(3) && n <= VARINT_MAX,
        }),
    ensures
        s.send_ended(3) || s.wrote(3).len() + n > VARINT_MAX,
{
    reveal(wf_limits);
    reveal(wf_entries);
    reveal(wf_fins);
    reveal(wf_wrote);
    let a = s.entries@;
    s.ids.lemma_wf();
    s.ids.local_uni_spec().lemma_wf();
    if has_id(a, 3) {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == 3;
        lemma_part_at(s, k);
        assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
        let p = a[k].send->0;
        p.lemma_wf();
        assert(wrote_ok(a[k], s.fins@));
        if fin_of(a[k]) {
            assert(ended_rec(s.fins@.fins, s.resets@, 3));
        }
    } else if s.ids.local_uni_created_spec(3) {
        assert(s.fins@.wrote.contains_key(3));
        assert(ended_rec(s.fins@.fins, s.resets@, 3));
    }
}

/// A stream that takes a write was not reset.
pub proof fn lemma_written_open(s: Streams, id: u64, n: nat)
    requires
        s.wf(),
        match s.tx_part(id) {
            Some(p) => write_ok(p, n),
            None => s.uni_openable(id) && n <= VARINT_MAX,
        },
    ensures
        !s.send_reset(id),
{
    reveal(wf_entries);
    let a = s.entries@;
    if has_id(a, id) && s.tx_part(id) is Some {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == id;
        lemma_part_at(s, k);
        assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
        a[k].send->0.lemma_wf();
    } else {
        // Opened by this write: only a stream already created has a reset recorded.
        reveal(wf_limits);
        s.ids.lemma_wf();
        assert(!created(s.ids, id));
    }
}

/// After our reset of a request stream (`conn_reset_queued`: RESET_STREAM pending from any state that may still send),
/// its sending part has an end recorded.
pub proof fn lemma_reset_recorded(s0: Streams, s1: Streams, id: u64)
    requires
        s0.wf(),
        s1.wf(),
        id % 4 == 0,
        s0.rx_spec(id).events.len() > 0,
        !s0.is_removed(id),
        s0.tx_part(id) matches Some(p) ==> (p.state() is Ready || p.state() is Send || p.state() is DataSent
            ==> s1.reset_pending(id) is Some),
    ensures
        s0.send_ended(id) || s1.send_reset(id),
{
    reveal(wf_entries);
    reveal(wf_fins);
    let a = s0.entries@;
    assert(s0.rx_trace(id).len() > 0);
    assert(s0.rtr@.contains_key(id));
    assert(has_id(a, id));
    let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == id;
    lemma_part_at(s0, k);
    assert(entry_ok(a[k], s0.rx_bidi, s0.rx_uni));
    let p = a[k].send->0;
    p.lemma_wf();
    if fin_of(a[k]) {
        assert(ended_rec(s0.fins@.fins, s0.resets@, id));
    }
    if s1.reset_pending(id) is Some {
        let b = s1.entries@;
        assert(has_id(b, id));
        let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).id == id;
        lemma_part_at(s1, j);
        assert(entry_ok(b[j], s1.rx_bidi, s1.rx_uni));
        b[j].send->0.lemma_wf();
    }
}

/// A sending part is reset exactly when its reset is on record.
pub proof fn lemma_reset_rec(s: Streams, id: u64)
    ensures
        s.reset_rec(id) is Some == s.send_reset(id),
{
}

} // verus!
