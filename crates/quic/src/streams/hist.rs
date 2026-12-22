//! Master clause A: what one Streams op does to the two byte histories an application depends on.
//!
//! - Received: the STREAM frames each receiving part holds (`rx_spec(x).ins`). An op adds only frames it was given (`src`:
//!   `on_frame`'s frame; none for every other op).
//! - Written: the bytes the application wrote on each stream (`wrote(x)`). Only `write` adds to one, and only its own
//!   bytes (`w`).
//!
//! - Reset: the code each sending part was reset with (`reset_code`). It never changes (RFC 9000 §13.3).
//!
//! `hist_step` composes, so a connection op states the same relation over the datagram's frames (`conn_hist_step`,
//! conn/stream_count.rs).
use super::*;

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
    forall|x: u64| s0.reset_code(x) is Some ==> #[trigger] s1.reset_code(x) == s0.reset_code(x)
}

/// One op from `s0` to `s1`, given the frames `src` and writing `w` (module doc).
#[verifier::opaque]
pub open spec fn hist_step(s0: Streams, s1: Streams, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>) -> bool {
    &&& forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, src)
    &&& forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x)
    &&& w is None ==> s1.tx_hist() == s0.tx_hist()
    &&& codes_kept(s0, s1)
}

/// `c`'s streams, if it has any, are `o`'s with nothing more written and none more reset.
pub open spec fn writes_kept(o: Option<Streams>, c: Option<Streams>) -> bool {
    match (o, c) {
        (_, None) => true,
        (Some(s0), Some(s1)) => s1.tx_hist() == s0.tx_hist() && forall|x: u64| #[trigger] s1.reset_code(x) == s0.reset_code(x),
        (None, Some(_)) => false,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send a STREAM or
//# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
//# any terminal state -- that is, after sending a RESET_STREAM frame.
/// Master clause A, sent bytes: a STREAM frame `f` carries what the application wrote on its stream (`stream_from`), which
/// is not reset; a RESET_STREAM frame carries the code its stream was reset with. We send no STREAM_DATA_BLOCKED.
pub open spec fn frame_written(s: Option<Streams>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, fin } => match s {
            Some(s0) => stream_from(s0, stream_id, offset, data, fin) && s0.reset_code(stream_id) is None,
            None => false,
        },
        SpecFrame::ResetStream { stream_id, error_code, .. } => match s {
            Some(s0) => s0.reset_code(stream_id) == Some(error_code),
            None => false,
        },
        SpecFrame::StreamDataBlocked { .. } => false,
        _ => true,
    }
}

/// `frame_written` of every frame of `sf`.
pub open spec fn frames_written(s: Option<Streams>, sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> frame_written(s, #[trigger] sf[i])
}

/// `sf` holds none of the frames a sending part sends.
pub open spec fn no_stream(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is Stream || sf[i] is ResetStream || sf[i] is StreamDataBlocked)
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
    reveal(hist_step);
}

/// An op given no frame and writing nothing.
pub open spec fn hist_quiet(s0: Streams, s1: Streams) -> bool {
    hist_step(s0, s1, ISet::empty(), None)
}

/// Fresh streams: nothing held, nothing written.
pub open spec fn hist_fresh(s: Streams) -> bool {
    forall|x: u64| (#[trigger] s.rx_spec(x)).ins.len() == 0 && s.wrote(x).len() == 0
}

/// The same pieces and the same writes: a quiet step.
pub proof fn lemma_hist_same(s0: Streams, s1: Streams, src: ISet<SpecFrame>)
    requires
        forall|x: u64| #[trigger] s1.rx_spec(x).ins == s0.rx_spec(x).ins,
        s1.tx_hist() == s0.tx_hist(),
        codes_kept(s0, s1),
    ensures
        hist_step(s0, s1, src, None),
{
    reveal(hist_step);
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

/// Nothing received, `w` written: a step.
pub proof fn lemma_hist_app(s0: Streams, s1: Streams, w: Option<(u64, Seq<u8>)>)
    requires
        forall|x: u64| #[trigger] s1.rx_spec(x) == s0.rx_spec(x),
        forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x),
        w is None ==> s1.tx_hist() == s0.tx_hist(),
        codes_kept(s0, s1),
    ensures
        hist_step(s0, s1, ISet::empty(), w),
{
    reveal(hist_step);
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
    reveal(hist_step);
    assert forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x) by {
        assert(s1.wrote(x) == s0.wrote(x) + write_on(None, x));
        assert(write_on(w, x) =~= write_on(None, x));
    }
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
    reveal(hist_step);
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
    assert forall|x: u64| s0.reset_code(x) is Some implies #[trigger] s2.reset_code(x) == s0.reset_code(x) by {
        assert(s1.reset_code(x) == s0.reset_code(x));
    }
    let w = if w1 is Some { w1 } else { w2 };
    assert forall|x: u64| #[trigger] s2.wrote(x) == s0.wrote(x) + write_on(w, x) by {
        assert(s1.wrote(x) == s0.wrote(x) + write_on(w1, x));
        assert(s2.wrote(x) =~= s0.wrote(x) + write_on(w, x));
    }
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
    lemma_hist_same(s0, s0, b);
    lemma_hist_trans(s0, s0, s1, b, a, b, None, w);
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

/// A quiet step that pushes no event resets nothing.
pub proof fn lemma_quiet_codes(s0: Streams, s1: Streams)
    requires
        hist_quiet(s0, s1),
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
    ensures
        forall|x: u64| #[trigger] s1.reset_code(x) == s0.reset_code(x),
{
    reveal(hist_step);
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

} // verus!
