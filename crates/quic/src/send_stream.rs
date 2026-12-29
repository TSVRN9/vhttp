//! The sending part of a stream (RFC 9000 §3.1): buffered application data sent in STREAM
//! chunks under the peer's stream data limit (§4.1), retransmitted unchanged when lost (§2.2),
//! and abandoned with RESET_STREAM (§3.3, §3.5).
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
use byteq::budget::{tick, Budget};
use byteq::queue::ByteQueue;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::conn::allowed_stream_write_err;
use crate::after_reset::*;
use crate::flow::*;
use crate::ranges::*;
use wire::varint::*;

verus! {

/// Figure 2's send states.
#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum SendState {
    Ready,
    Send,
    DataSent,
    DataRecvd,
    ResetSent,
    ResetRecvd,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# Sending the first STREAM or STREAM_DATA_BLOCKED frame causes a
//# sending part of a stream to enter the "Send" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# After the application indicates that all stream data has been sent
//# and a STREAM frame containing the FIN bit is sent, the sending part
//# of the stream enters the "Data Sent" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# Once all stream data has been successfully acknowledged, the sending
//# part of the stream enters the "Data Recvd" state, which is a terminal
//# state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# From any state that is one of "Ready", "Send", or "Data Sent", an
//# application can signal that it wishes to abandon transmission of
//# stream data.  Alternatively, an endpoint might receive a STOP_SENDING
//# frame from its peer.  In either case, the endpoint sends a
//# RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
//# state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# Once a packet containing a RESET_STREAM has been acknowledged, the
//# sending part of the stream enters the "Reset Recvd" state, which is a
//# terminal state.
/// Figure 2's edges.
pub open spec fn send_edge(a: SendState, b: SendState) -> bool {
    ||| a is Ready && b is Send
    ||| a is Send && b is DataSent
    ||| a is DataSent && b is DataRecvd
    ||| (a is Ready || a is Send || a is DataSent) && b is ResetSent
    ||| a is ResetSent && b is ResetRecvd
}

/// One call moves along at most two edges: one emission may take Ready to Send to Data Sent.
pub open spec fn send_step_ok(a: SendState, b: SendState) -> bool {
    a == b || send_edge(a, b) || exists|c: SendState| send_edge(a, c) && send_edge(c, b)
}

/// One STREAM frame's worth of data: `new_bytes` of it were never sent before.
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub struct Chunk {
    pub off: u64,
    pub data: Vec<u8>,
    pub fin: bool,
    pub new_bytes: u64,
}

pub struct SpecChunk {
    pub off: u64,
    pub data: Seq<u8>,
    pub fin: bool,
    pub new_bytes: u64,
}

impl View for Chunk {
    type V = SpecChunk;

    open spec fn view(&self) -> SpecChunk {
        SpecChunk { off: self.off, data: self.data@, fin: self.fin, new_bytes: self.new_bytes }
    }
}

/// The cost constants of the ACK, loss and poll workers: `c_ss1() · (h + 1) + c_ss2() · MAX_FLUSH` (D10 (e)).
pub open spec fn c_ss1() -> nat {
    400
}

pub open spec fn c_ss2() -> nat {
    10
}

/// D10 (a), (d) over the views of a part not reset: the acked, lost and in-flight sets lie in `[ab, se)`, pairwise
/// apart, and cover it; the open slots ascend, each ending in `(ab, se]`; every item is at least `FLOOR` long or holds
/// a whole open slot. Opaque: revealed only by the lemmas below.
#[verifier::opaque]
pub open spec fn parts(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
) -> bool {
    &&& in_bounds(a, ab, se)
    &&& in_bounds(l, ab, se)
    &&& in_bounds(f, ab, se)
    &&& apart(a, l)
    &&& apart(a, f)
    &&& apart(l, f)
    &&& forall|x: nat|
        #![trigger covers(a, x)]
        #![trigger covers(l, x)]
        #![trigger covers(f, x)]
        ab <= x < se ==> covers(a, x) || covers(l, x) || covers(f, x)
    &&& disjoint(sp)
    &&& forall|k: int| 0 <= k < sp.len() ==> ab < #[trigger] sp[k].1 <= se
    &&& items_ok(a, sp)
    &&& items_ok(l, sp)
    &&& items_ok(f, sp)
}

/// Of a part being reset: the pieces in flight are apart from each other and from the bytes acknowledged, and every byte is of one or the
/// other unless some were lost.
#[verifier::spinoff_prover]
proof fn lemma_reset_pieces(a: Seq<(u64, u64)>, l: Seq<(u64, u64)>, f: Seq<(u64, u64)>, sp: Seq<(u64, u64)>, ab: u64, se: u64, g: ISet<nat>)
    requires
        parts(a, l, f, sp, ab, se),
        disjoint(f),
        capped(f),
        capped(l),
        forall|o: nat| #[trigger] g.contains(o) == (o < ab || covers(a, o)),
    ensures
        f.to_set().len() == f.len(),
        pieces_apart(f.to_set(), g, se),
        l.len() == 0 ==> forall|o: nat| o < se ==> #[trigger] g.contains(o) || aloft(f.to_set(), o),
        l.len() > 0 ==> exists|o: nat| o < se && !#[trigger] g.contains(o) && !aloft(f.to_set(), o),
{
    reveal(parts);
    let s = f.to_set();
    f.to_set_ensures();
    f.unique_seq_to_set();
    assert forall|q: (u64, u64)| #[trigger] s.contains(q) implies q.0 < q.1 <= se && forall|o: nat| q.0 <= o < q.1 ==> !#[trigger] g.contains(o) by {
        let i = choose|i: int| 0 <= i < f.len() && f[i] == q;
        assert forall|o: nat| q.0 <= o < q.1 implies !#[trigger] g.contains(o) by {
            assert(inr(f[i], o));
            assert(covers(f, o));
            if covers(a, o) {
                let j = choose|j: int| 0 <= j < a.len() && #[trigger] inr(a[j], o);
                assert(inr(f[i], o));
            }
        }
    }
    assert forall|p: (u64, u64), q: (u64, u64)| #[trigger] s.contains(p) && #[trigger] s.contains(q) && p != q implies off_piece(p, q) by {
        let i = choose|i: int| 0 <= i < f.len() && f[i] == p;
        let j = choose|j: int| 0 <= j < f.len() && f[j] == q;
        assert(i < j || j < i);
    }
    if l.len() == 0 {
        assert forall|o: nat| o < se implies #[trigger] g.contains(o) || aloft(s, o) by {
            if ab <= o && !covers(a, o) {
                assert(covers(l, o) || covers(f, o));
                let i = choose|i: int| 0 <= i < f.len() && #[trigger] inr(f[i], o);
                assert(s.contains(f[i]));
            }
        }
    } else {
        let o = l[0].0 as nat;
        assert(l[0].0 < l[0].1);
        assert(inr(l[0], o));
        assert(covers(l, o));
        if covers(a, o) {
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] inr(a[j], o);
        }
        if aloft(s, o) {
            let q = choose|q: (u64, u64)| #[trigger] s.contains(q) && q.0 <= o < q.1;
            let i = choose|i: int| 0 <= i < f.len() && f[i] == q;
            assert(inr(f[i], o));
            assert(covers(f, o));
        }
        assert(o < se && !g.contains(o) && !aloft(s, o));
    }
}

/// No acked range starts at `ab`: one `drop_front` per ACK takes the whole acknowledged prefix (Task 8 review Minor 3).
pub open spec fn starts_past(a: Seq<(u64, u64)>, ab: u64) -> bool {
    forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i].0 > ab
}

/// A range of `v` lies in `[lo, hi)`, so its bytes do.
proof fn lemma_covers_in(v: Seq<(u64, u64)>, lo: u64, hi: u64)
    requires
        in_bounds(v, lo, hi),
    ensures
        forall|x: nat| #[trigger] covers(v, x) ==> lo <= x < hi,
{
    assert forall|x: nat| #[trigger] covers(v, x) implies lo <= x < hi by {
        let i = choose|i: int| 0 <= i < v.len() && #[trigger] inr(v[i], x);
        assert(lo <= v[i].0 < v[i].1 <= hi);
    }
}

/// Each range of `w` is a range of `v` or `q`: `w` is in bounds and its items ok when those of `v` and `q` are.
proof fn lemma_sub(v: Seq<(u64, u64)>, w: Seq<(u64, u64)>, q: (u64, u64), sp: Seq<(u64, u64)>, lo: u64, hi: u64)
    requires
        forall|p: (u64, u64)| #[trigger] w.contains(p) ==> v.contains(p) || p == q,
        in_bounds(v, lo, hi),
        items_ok(v, sp),
        lo <= q.0 < q.1 <= hi,
        item_ok(q, sp),
    ensures
        in_bounds(w, lo, hi),
        items_ok(w, sp),
{
    assert forall|i: int| 0 <= i < w.len() implies lo <= #[trigger] w[i].0 < w[i].1 <= hi && item_ok(w[i], sp) by {
        assert(w.contains(w[i]));
        if v.contains(w[i]) {
            let j = choose|j: int| 0 <= j < v.len() && v[j] == w[i];
            assert(item_ok(v[j], sp));
        }
    }
}

/// An item holding an ok item is ok.
proof fn lemma_item_grow(p: (u64, u64), q: (u64, u64), sp: Seq<(u64, u64)>)
    requires
        item_ok(p, sp),
        q.0 <= p.0,
        p.1 <= q.1,
        p.0 < p.1,
    ensures
        item_ok(q, sp),
{
    if !(p.1 - p.0 >= FLOOR) {
        let j = choose|j: int| 0 <= j < sp.len() && p.0 <= #[trigger] sp[j].0 && sp[j].1 <= p.1;
        assert(q.0 <= sp[j].0 && sp[j].1 <= q.1);
    }
}

/// An ok item stays ok against `sp` with slots added after.
proof fn lemma_items_push(v: Seq<(u64, u64)>, sp: Seq<(u64, u64)>, sp2: Seq<(u64, u64)>)
    requires
        items_ok(v, sp),
        sp.len() <= sp2.len(),
        forall|k: int| 0 <= k < sp.len() ==> #[trigger] sp2[k] == sp[k],
    ensures
        items_ok(v, sp2),
{
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] item_ok(v[i], sp2) by {
        assert(item_ok(v[i], sp));
        if !(v[i].1 - v[i].0 >= FLOOR) {
            let j = choose|j: int| 0 <= j < sp.len() && v[i].0 <= #[trigger] sp[j].0 && sp[j].1 <= v[i].1;
            assert(sp2[j] == sp[j]);
        }
    }
}

/// D10 (d): the bound, from `parts` (`lemma_bound`).
proof fn lemma_parts_bound(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        disjoint(a),
        disjoint(l),
        disjoint(f),
    ensures
        a.len() + l.len() + f.len() <= ((se - ab) as nat) / (FLOOR as nat) + sp.len(),
{
    reveal(parts);
    lemma_bound(a, l, f, sp, ab, se);
}

/// A new piece `[se, e2)` past every item: in flight, with its own slot if short.
proof fn lemma_new_piece(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    f2: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    sp2: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    e2: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        ab <= se < e2,
        forall|x: nat| #[trigger] covers(f2, x) <==> covers(f, x) || (se <= x && x < e2),
        forall|p: (u64, u64)| #[trigger] f2.contains(p) <==> f.contains(p) || p == (se, e2),
        sp2 == sp.push((se, e2)) || (sp2 == sp && e2 - se >= FLOOR),
    ensures
        parts(a, l, f2, sp2, ab, e2),
{
    reveal(parts);
    lemma_covers_in(a, ab, se);
    lemma_covers_in(l, ab, se);
    lemma_covers_in(f, ab, se);
    assert forall|k: int| 0 <= k < sp.len() implies #[trigger] sp2[k] == sp[k] by {}
    lemma_items_push(a, sp, sp2);
    lemma_items_push(l, sp, sp2);
    lemma_items_push(f, sp, sp2);
    assert(item_ok((se, e2), sp2)) by {
        if sp2 != sp {
            assert(sp2[sp.len() as int] == (se, e2));
        }
    }
    lemma_sub(f, f2, (se, e2), sp2, ab, e2);
    assert(in_bounds(a, ab, e2));
    assert(in_bounds(l, ab, e2));
    assert(in_bounds(f, ab, e2));
    assert(disjoint(sp2)) by {
        assert forall|i: int, j: int| 0 <= i < j < sp2.len() implies #[trigger] sp2[i].1 <= #[trigger] sp2[j].0 by {
            if j == sp.len() {
                assert(sp2[i] == sp[i]);
            }
        }
    }
}

/// A resent piece `[s, s + k)` off the first lost range `[s, e)`: whole, or a cut leaving both parts at least FLOOR.
proof fn lemma_resend(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    l2: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    f2: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    k: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        disjoint(l),
        l.len() > 0,
        0 < k <= l[0].1 - l[0].0,
        k == l[0].1 - l[0].0 || (k >= FLOOR && l[0].1 - l[0].0 - k >= FLOOR),
        forall|x: nat| #[trigger] covers(l2, x) <==> covers(l, x) && !(l[0].0 <= x && x < l[0].0 + k),
        l2 == (if k == l[0].1 - l[0].0 {
            l.skip(1)
        } else {
            l.update(0, ((l[0].0 + k) as u64, l[0].1))
        }),
        forall|x: nat| #[trigger] covers(f2, x) <==> covers(f, x) || (l[0].0 <= x && x < l[0].0 + k),
        forall|p: (u64, u64)| #[trigger] f2.contains(p) <==> f.contains(p) || p == (l[0].0, (l[0].0 + k) as u64),
    ensures
        parts(a, l2, f2, sp, ab, se),
{
    reveal(parts);
    let (s, e) = l[0];
    let q = (s, (s + k) as u64);
    assert(inr(l[0], s as nat));
    assert(item_ok(l[0], sp));
    assert(item_ok(q, sp));
    lemma_sub(f, f2, q, sp, ab, se);
    assert forall|i: int| 0 <= i < l2.len() implies ab <= #[trigger] l2[i].0 < l2[i].1 <= se && item_ok(l2[i], sp) by {
        if k == e - s {
            assert(l2[i] == l[i + 1]);
            assert(item_ok(l[i + 1], sp));
        } else if i > 0 {
            assert(l2[i] == l[i]);
            assert(item_ok(l[i], sp));
        }
    }
    assert forall|x: nat| #![trigger covers(a, x), covers(f2, x)] !(covers(a, x) && covers(f2, x)) by {
        if covers(f2, x) && !covers(f, x) {
            assert(inr(l[0], x));
            assert(covers(l, x));
        }
    }
    assert forall|x: nat| #![trigger covers(l2, x), covers(f2, x)] !(covers(l2, x) && covers(f2, x)) by {
        if covers(l2, x) {
            assert(covers(l, x));
        }
    }
    assert forall|x: nat| #![trigger covers(a, x), covers(l2, x)] !(covers(a, x) && covers(l2, x)) by {
        if covers(l2, x) {
            assert(covers(l, x));
        }
    }
    assert forall|x: nat|
        #![trigger covers(a, x)]
        #![trigger covers(l2, x)]
        #![trigger covers(f2, x)]
        ab <= x < se implies covers(a, x) || covers(l2, x) || covers(f2, x) by {
        if covers(l, x) {
        }
    }
}

/// No byte of an in-flight piece is acked or lost.
proof fn lemma_piece_free(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    o: u64,
    e: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        f.contains((o, e)),
    ensures
        ab <= o < e <= se,
        forall|x: nat| o <= x < e ==> !covers(a, x) && !covers(l, x),
        item_ok((o, e), sp),
{
    reveal(parts);
    let i = choose|i: int| 0 <= i < f.len() && f[i] == (o, e);
    assert(item_ok(f[i], sp));
    assert forall|x: nat| o <= x < e implies !covers(a, x) && !covers(l, x) by {
        assert(inr(f[i], x));
        assert(covers(f, x));
    }
}

/// The piece `(o, e)` leaves flight and joins the merged set `v`, as `w` (the merged range `(am, bm)`); `u` is the
/// third set. Shared by ACK (`v` acked) and loss (`v` lost).
proof fn lemma_move(
    v: Seq<(u64, u64)>,
    w: Seq<(u64, u64)>,
    u: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    f2: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    o: u64,
    e: u64,
    am: u64,
    bm: u64,
)
    requires
        in_bounds(v, ab, se),
        in_bounds(u, ab, se),
        in_bounds(f, ab, se),
        apart(v, u),
        apart(v, f),
        apart(u, f),
        forall|x: nat|
            #![trigger covers(v, x)]
            #![trigger covers(u, x)]
            #![trigger covers(f, x)]
            ab <= x < se ==> covers(v, x) || covers(u, x) || covers(f, x),
        items_ok(v, sp),
        items_ok(f, sp),
        f.contains((o, e)),
        ab <= o < e <= se,
        item_ok((o, e), sp),
        forall|x: nat| #[trigger] covers(f2, x) <==> covers(f, x) && !(o <= x && x < e),
        forall|p: (u64, u64)| #[trigger] f2.contains(p) <==> f.contains(p) && p != (o, e),
        forall|x: nat| #[trigger] covers(w, x) <==> covers(v, x) || (o <= x && x < e),
        w.contains((am, bm)),
        am <= o,
        e <= bm,
        am == o || v.contains((am, o)),
        bm == e || v.contains((e, bm)),
        forall|p: (u64, u64)| #[trigger] w.contains(p) && p != (am, bm) ==> v.contains(p),
    ensures
        in_bounds(w, ab, se),
        in_bounds(f2, ab, se),
        apart(w, u),
        apart(w, f2),
        apart(u, f2),
        forall|x: nat|
            #![trigger covers(w, x)]
            #![trigger covers(u, x)]
            #![trigger covers(f2, x)]
            ab <= x < se ==> covers(w, x) || covers(u, x) || covers(f2, x),
        items_ok(w, sp),
        items_ok(f2, sp),
        ab <= am,
{
    let q = (am, bm);
    if am != o {
        let j = choose|j: int| 0 <= j < v.len() && v[j] == (am, o);
        assert(ab <= v[j].0);
    }
    if bm != e {
        let j = choose|j: int| 0 <= j < v.len() && v[j] == (e, bm);
        assert(v[j].1 <= se);
    }
    lemma_item_grow((o, e), q, sp);
    lemma_sub(v, w, q, sp, ab, se);
    lemma_sub(f, f2, (o, e), sp, ab, se);
    let i = choose|i: int| 0 <= i < f.len() && f[i] == (o, e);
    assert forall|x: nat| o <= x < e implies covers(f, x) by {
        assert(inr(f[i], x));
    }
    assert forall|x: nat| #![trigger covers(w, x), covers(u, x)] !(covers(w, x) && covers(u, x)) by {
        if covers(w, x) && !covers(v, x) {
            assert(covers(f, x));
        }
    }
    assert forall|x: nat| #![trigger covers(w, x), covers(f2, x)] !(covers(w, x) && covers(f2, x)) by {
        if covers(f2, x) {
            assert(covers(f, x));
        }
    }
    assert forall|x: nat| #![trigger covers(u, x), covers(f2, x)] !(covers(u, x) && covers(f2, x)) by {
        if covers(f2, x) {
            assert(covers(f, x));
        }
    }
    assert forall|x: nat|
        #![trigger covers(w, x)]
        #![trigger covers(u, x)]
        #![trigger covers(f2, x)]
        ab <= x < se implies covers(w, x) || covers(u, x) || covers(f2, x) by {
        if covers(v, x) {
        }
        if covers(f, x) {
        }
    }
}

/// An ACK moves the piece to `acked` (`a2`, its merged range `(am, bm)`); the start clause holds but for `(am, bm)`.
proof fn lemma_ack(
    a: Seq<(u64, u64)>,
    a2: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    f2: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    o: u64,
    e: u64,
    am: u64,
    bm: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        starts_past(a, ab),
        f.contains((o, e)),
        forall|x: nat| #[trigger] covers(f2, x) <==> covers(f, x) && !(o <= x && x < e),
        forall|p: (u64, u64)| #[trigger] f2.contains(p) <==> f.contains(p) && p != (o, e),
        forall|x: nat| #[trigger] covers(a2, x) <==> covers(a, x) || (o <= x && x < e),
        a2.contains((am, bm)),
        am <= o,
        e <= bm,
        am == o || a.contains((am, o)),
        bm == e || a.contains((e, bm)),
        forall|p: (u64, u64)| #[trigger] a2.contains(p) && p != (am, bm) ==> a.contains(p),
    ensures
        parts(a2, l, f2, sp, ab, se),
        ab <= am,
        am > ab ==> starts_past(a2, ab),
        forall|p: (u64, u64)| #[trigger] a2.contains(p) && p != (am, bm) ==> p.0 > ab,
{
    lemma_piece_free(a, l, f, sp, ab, se, o, e);
    reveal(parts);
    lemma_move(a, a2, l, f, f2, sp, ab, se, o, e, am, bm);
    assert forall|p: (u64, u64)| #[trigger] a2.contains(p) && p != (am, bm) implies p.0 > ab by {
        let j = choose|j: int| 0 <= j < a.len() && a[j] == p;
        assert(a[j].0 > ab);
    }
    if am > ab {
        assert forall|i: int| 0 <= i < a2.len() implies #[trigger] a2[i].0 > ab by {
            assert(a2.contains(a2[i]));
        }
    }
}

/// A loss moves the piece to `lost` (`l2`, its merged range `(am, bm)`).
proof fn lemma_lose(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    l2: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    f2: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    o: u64,
    e: u64,
    am: u64,
    bm: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        f.contains((o, e)),
        forall|x: nat| #[trigger] covers(f2, x) <==> covers(f, x) && !(o <= x && x < e),
        forall|p: (u64, u64)| #[trigger] f2.contains(p) <==> f.contains(p) && p != (o, e),
        forall|x: nat| #[trigger] covers(l2, x) <==> covers(l, x) || (o <= x && x < e),
        l2.contains((am, bm)),
        am <= o,
        e <= bm,
        am == o || l.contains((am, o)),
        bm == e || l.contains((e, bm)),
        forall|p: (u64, u64)| #[trigger] l2.contains(p) && p != (am, bm) ==> l.contains(p),
    ensures
        parts(a, l2, f2, sp, ab, se),
{
    lemma_piece_free(a, l, f, sp, ab, se, o, e);
    reveal(parts);
    lemma_move(l, l2, a, f, f2, sp, ab, se, o, e, am, bm);
}

/// Two distinct ranges of a merged sequence: one ends before the other starts.
proof fn lemma_merged_pair(v: Seq<(u64, u64)>, p: (u64, u64), q: (u64, u64))
    requires
        merged(v),
        v.contains(p),
        v.contains(q),
        p != q,
    ensures
        p.1 < q.0 || q.1 < p.0,
{
    let i = choose|i: int| 0 <= i < v.len() && v[i] == p;
    let j = choose|j: int| 0 <= j < v.len() && v[j] == q;
    if i < j {
        assert(v[i].1 < v[j].0);
    } else {
        assert(v[j].1 < v[i].0);
    }
}

/// The acked prefix `(ab, b)` leaves `acked` (`a3`), `acked_base` moves to `b`, and the slots ending at or below `b`
/// (the first `c`) close.
proof fn lemma_drop(
    a2: Seq<(u64, u64)>,
    a3: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    sp3: Seq<(u64, u64)>,
    ab: u64,
    b: u64,
    se: u64,
    c: int,
)
    requires
        parts(a2, l, f, sp, ab, se),
        merged(a2),
        a2.contains((ab, b)),
        forall|p: (u64, u64)| #[trigger] a2.contains(p) && p != (ab, b) ==> p.0 > ab,
        forall|x: nat| #[trigger] covers(a3, x) <==> covers(a2, x) && !(ab <= x && x < b),
        forall|p: (u64, u64)| #[trigger] a3.contains(p) ==> a2.contains(p) && p != (ab, b),
        0 <= c <= sp.len(),
        forall|k: int| 0 <= k < c ==> #[trigger] sp[k].1 <= b,
        forall|k: int| c <= k < sp.len() ==> #[trigger] sp[k].1 > b,
        sp3 == sp.skip(c),
    ensures
        parts(a3, l, f, sp3, b, se),
        starts_past(a3, b),
        ab < b <= se,
{
    reveal(parts);
    let i0 = choose|i: int| 0 <= i < a2.len() && a2[i] == (ab, b);
    assert(a2[i0].0 < a2[i0].1 <= se);
    assert forall|x: nat| ab <= x < b implies covers(a2, x) by {
        assert(inr(a2[i0], x));
    }
    // What stays lies at or past b, so in `[b, se)`, and holds only slots ending past b.
    assert forall|i: int| 0 <= i < a3.len() implies #[trigger] a3[i].0 > b && a3[i].1 <= se && a3[i].0 < a3[i].1 && item_ok(
        a3[i],
        sp,
    ) by {
        assert(a3.contains(a3[i]));
        let j = choose|j: int| 0 <= j < a2.len() && a2[j] == a3[i];
        assert(a2.contains(a3[i]));
        lemma_merged_pair(a2, a3[i], (ab, b));
        assert(item_ok(a2[j], sp));
    }
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] l[i].0 >= b by {
        if l[i].0 < b {
            assert(inr(l[i], l[i].0 as nat));
            assert(covers(l, l[i].0 as nat) && covers(a2, l[i].0 as nat));
        }
    }
    assert forall|i: int| 0 <= i < f.len() implies #[trigger] f[i].0 >= b by {
        if f[i].0 < b {
            assert(inr(f[i], f[i].0 as nat));
            assert(covers(f, f[i].0 as nat) && covers(a2, f[i].0 as nat));
        }
    }
    // An item past b holds no closed slot.
    assert forall|it: (u64, u64)| it.0 >= b && it.0 < it.1 && #[trigger] item_ok(it, sp) implies item_ok(it, sp3) by {
        if !(it.1 - it.0 >= FLOOR) {
            let j = choose|j: int| 0 <= j < sp.len() && it.0 <= #[trigger] sp[j].0 && sp[j].1 <= it.1;
            assert(sp[j].0 < sp[j].1);
            assert(j >= c);
            assert(sp3[j - c] == sp[j]);
        }
    }
    assert forall|i: int| 0 <= i < a3.len() implies #[trigger] item_ok(a3[i], sp3) by {
        assert(item_ok(a3[i], sp));
    }
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] item_ok(l[i], sp3) by {
        assert(item_ok(l[i], sp));
    }
    assert forall|i: int| 0 <= i < f.len() implies #[trigger] item_ok(f[i], sp3) by {
        assert(item_ok(f[i], sp));
    }
    assert forall|x: nat| #![trigger covers(a3, x), covers(l, x)] !(covers(a3, x) && covers(l, x)) by {}
    assert forall|x: nat| #![trigger covers(a3, x), covers(f, x)] !(covers(a3, x) && covers(f, x)) by {}
    assert forall|x: nat|
        #![trigger covers(a3, x)]
        #![trigger covers(l, x)]
        #![trigger covers(f, x)]
        b <= x < se implies covers(a3, x) || covers(l, x) || covers(f, x) by {
        if covers(a2, x) {
        }
    }
    assert(disjoint(sp3)) by {
        assert forall|i: int, j: int| 0 <= i < j < sp3.len() implies #[trigger] sp3[i].1 <= #[trigger] sp3[j].0 by {
            assert(sp3[i] == sp[i + c] && sp3[j] == sp[j + c]);
        }
        assert forall|i: int| 0 <= i < sp3.len() implies #[trigger] sp3[i].0 < sp3[i].1 by {
            assert(sp3[i] == sp[i + c]);
        }
    }
    assert forall|k: int| 0 <= k < sp3.len() implies b < #[trigger] sp3[k].1 <= se by {
        assert(sp3[k] == sp[k + c]);
    }
}

/// `parts`' bounds, outside its opaque body.
proof fn lemma_parts_end(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
    ensures
        in_bounds(a, ab, se),
        in_bounds(l, ab, se),
        in_bounds(f, ab, se),
        forall|x: nat| #[trigger] covers(f, x) ==> ab <= x < se,
        disjoint(sp),
        forall|k: int| 0 <= k < sp.len() ==> ab < #[trigger] sp[k].1 <= se,
{
    reveal(parts);
    lemma_covers_in(f, ab, se);
}

/// The head `[l[0].0, end)` of the first lost range holds no byte in flight.
proof fn lemma_piece_space(
    a: Seq<(u64, u64)>,
    l: Seq<(u64, u64)>,
    f: Seq<(u64, u64)>,
    sp: Seq<(u64, u64)>,
    ab: u64,
    se: u64,
    end: u64,
)
    requires
        parts(a, l, f, sp, ab, se),
        l.len() > 0,
        l[0].0 < end <= l[0].1,
    ensures
        ab <= l[0].0,
        l[0].1 <= se,
        forall|x: nat| l[0].0 <= x < end ==> !covers(f, x),
        !covers(a, l[0].0 as nat),
{
    reveal(parts);
    assert forall|x: nat| l[0].0 <= x < end implies !covers(f, x) && !covers(a, x) by {
        assert(inr(l[0], x));
        assert(covers(l, x));
    }
    assert(l[0].0 <= l[0].0 as nat);
}

/// A piece over bytes no piece in flight covers is not in flight: a poll's piece is fresh (D10 (b)).
proof fn lemma_fresh(f: Seq<(u64, u64)>, s: u64, e: u64)
    requires
        s < e,
        forall|x: nat| s <= x < e ==> !covers(f, x),
    ensures
        !f.to_set().contains((s, e)),
{
    f.to_set_ensures();
    if f.contains((s, e)) {
        let i = choose|i: int| 0 <= i < f.len() && f[i] == (s, e);
        assert(inr(f[i], s as nat));
        assert(covers(f, s as nat));
    }
}

/// The bytes `retransmit` takes off a lost range of `r` (D10 (c)): all of it if it fits in `m`, else `min(m, r −
/// FLOOR)` when both parts stay at least `FLOOR`, else none (split from `retransmit` for the rlimit).
fn resend_len(r: u64, m: u64) -> (k: Option<u64>)
    ensures
        k is None ==> r > m && (r < 2 * FLOOR || m < FLOOR),
        k matches Some(k) ==> 0 < k <= r || r == 0,
        k matches Some(k) ==> k <= m,
        k matches Some(k) ==> k == r || (k >= FLOOR && r - k >= FLOOR),
{
    if r <= m {
        Some(r)
    } else if r >= 2 * FLOOR && m >= FLOOR {
        if m < r - FLOOR {
            Some(m)
        } else {
            Some(r - FLOOR)
        }
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint SHOULD copy the error
//# code from the STOP_SENDING frame to the RESET_STREAM frame it sends,
//# but it can use any application error code.
/// The code we reset a stream with when the peer stops it with `c`: its own, but H3_REQUEST_CANCELLED for H3_REQUEST_REJECTED,
/// which would tell it that a request we answered was not processed (docs/rca/2026-12-28-rejected-echoed.md).
pub open spec fn echo_code(c: u64) -> u64 {
    if c == h3::codes::H3_REQUEST_REJECTED {
        h3::codes::H3_REQUEST_CANCELLED
    } else {
        c
    }
}

/// `poll_data` sends new data only while the acked and lost sets hold fewer ranges than this in all. A throttle on new
/// data only, not the bound: the bound is `wf`'s, from piece edges (D10 (d)).
pub const MAX_SEND_RANGES: usize = 64;

/// The reservation a send queue of peak `pk` holds against `MAX_SEND_BUFFER` (owner decision
/// 2026-11-17, option (b)): none while empty, else `max(128, 6·pk)`. Since the byteq fill a queue's peak is its fixed
/// capacity while it holds a buffer, and the buffer is `2·pk` bytes (`ByteQueue`'s mirror), within it; `res_of` also
/// prices a teardown slot's window (`Streams`), so it keeps its form.
pub open spec fn res_of(pk: nat) -> nat {
    if pk == 0 {
        0
    } else if 6 * pk < 128 {
        128
    } else {
        6 * pk
    }
}

/// The send queue's fixed capacity for an application stream (scaffold spec §6.6: made at that full size on the first
/// write to an empty part, never grown). Its reservation `res_of(STREAM_SEND_CAP)` is 96 KiB, so at least 10 streams
/// hold data at once under `MAX_SEND_BUFFER`; a write takes at most what is left of it (`Streams::send_room`).
pub const STREAM_SEND_CAP: usize = 16384;

/// A CRYPTO send context's queue capacity (`SendStream::with_cap`): the bytes TLS writes at one level, buffered until
/// acknowledged. TLS writes at most `TLS_SEND_MAX` (0x1_06FA) bytes over a connection, its certificate chain included;
/// this is that, rounded up to a multiple of 256, so `Connection::crypto_write` requires the write to fit (`tls_left`) and drops none.
pub const CRYPTO_SEND_CAP: usize = 0x1_0800;

/// The most bytes a write may take into an application stream's queue of length `len` with `b` bytes of reservation
/// to spend: the queue's room, when `b` covers its reservation.
pub open spec fn res_room(b: nat, len: nat) -> nat {
    if res_of(STREAM_SEND_CAP as nat) <= b && len <= STREAM_SEND_CAP {
        (STREAM_SEND_CAP - len) as nat
    } else {
        0
    }
}

/// `res_room(b, 0)`: what a write may take into a part not yet made.
pub fn fresh_room(b: u64) -> (r: u64)
    ensures
        r == res_room(b as nat, 0),
{
    if 6 * (STREAM_SEND_CAP as u64) <= b {
        STREAM_SEND_CAP as u64
    } else {
        0
    }
}

/// A teardown slot's trees (D10 (e)): the acked, lost and in-flight sets `reset` or `retire` moved out of a part.
pub struct TdSets {
    acked: RangeSet,
    lost: RangeSet,
    flight: PieceSet,
}

/// The nodes in a teardown slot.
pub closed spec fn td_count(td: TdSets) -> nat {
    td.acked@.len() + td.lost@.len() + td.flight@.len()
}

/// The teardown slot `td` with window `w`, of a part reset or not (`reset`): its sets well formed, empty exactly
/// when `w` is 0, empty unless reset (each move runs once, onto an empty slot), and bounded by the window as the
/// part's own sets were (D10 (d)). Opaque: `wf` carries it as one atom; `lemma_td` states it.
#[verifier::opaque]
pub closed spec fn td_ok(td: TdSets, w: u64, reset: bool) -> bool {
    &&& td.acked.wf()
    &&& td.lost.wf()
    &&& td.flight.wf()
    &&& (td_count(td) == 0 <==> w == 0)
    &&& td_count(td) > 0 ==> reset
    &&& td_count(td) <= (w as nat) / (FLOOR as nat) + MAX_FLUSH
    &&& w <= byteq::queue::MAX_QUEUE
}

/// The frees of dropping a part whose sets and slot are empty: its queue's buffer (one since the byteq fill; 2 kept as
/// the stated bound); the empty trees are `None`.
pub open spec fn c_sfree() -> nat {
    2
}

/// `res_of` does not fall as the peak grows.
pub proof fn lemma_res_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        res_of(a) <= res_of(b),
{
}

/// The sending part of one stream.
pub struct SendStream {
    state: SendState,
    /// The bytes `[acked_base, written)`.
    buf: ByteQueue,
    /// `buf`'s capacity, kept in exec for the reservation: `cap` while it holds a buffer, else 0.
    peak: u64,
    /// The capacity `buf` is made with on the first write to an empty part.
    cap: usize,
    acked_base: u64,
    written: u64,
    sent_end: u64,
    fin_written: bool,
    fin_acked: bool,
    /// Acknowledged bytes past `acked_base`, merged (D10 (a)).
    acked: RangeSet,
    /// Bytes declared lost and not yet resent, merged.
    lost: RangeSet,
    /// The pieces sent and neither acknowledged nor lost, each exactly as `poll_data` returned it.
    flight: PieceSet,
    /// The open slots: the short new pieces sent, `slots[..nslots]`, until `acked_base` reaches their end (D10 (c)).
    slots: [(u64, u64); MAX_FLUSH],
    nslots: u8,
    /// The flush point: new bytes below it go out as a short piece (D10 (c)).
    flush_to: u64,
    fin_lost: bool,
    credit: SendCredit,
    /// The RESET_STREAM's error code and final size, once reset.
    reset: Option<(u64, u64)>,
    reset_pending: bool,
    /// The teardown slot (D10 (e)): the sets `reset` or `retire` moved out in O(1), freed by `reap`.
    td: TdSets,
    /// The window `sent_end - acked_base` at the move, charged until the slot is empty (`Streams::tx_dead`); 0 then.
    td_w: u64,
    /// What of the data was in flight at a reset, and what of it came through since.
    after: AfterReset,
    all_written: Ghost<Seq<u8>>,
}

pub open spec fn is_reset(a: SendState) -> bool {
    a is ResetSent || a is ResetRecvd
}

/// The client was told nothing more: an op that sends nothing and hears of nothing.
pub open spec fn tx_claims_kept(a: SendStream, b: SendStream) -> bool {
    &&& b.claim_reset() is Some ==> b.claim_reset() == a.claim_reset()
    &&& b.state() is ResetRecvd == a.state() is ResetRecvd
    &&& b.state() is ResetRecvd ==> b.sent_end_spec() == a.sent_end_spec()
    &&& tx_data_kept(a, b)
}

/// ... of its RESET_STREAM;
pub open spec fn tx_reset_kept(a: SendStream, b: SendStream) -> bool {
    &&& b.claim_reset() is Some ==> b.claim_reset() == a.claim_reset()
    &&& b.state() is ResetRecvd == a.state() is ResetRecvd
    &&& b.state() is ResetRecvd ==> b.sent_end_spec() == a.sent_end_spec()
}

/// ... or of its bytes and their end.
pub open spec fn tx_data_kept(a: SendStream, b: SendStream) -> bool {
    &&& cuts_kept(a, b)
    &&& forall|o: nat| #[trigger] b.ackd(o) ==> a.ackd(o)
    &&& b.fin_acked_spec() ==> a.fin_acked_spec()
    &&& b.end_out() ==> a.end_out()
    // and it forgot nothing, a reset included
    &&& is_reset(a.state()) ==> is_reset(b.state())
    &&& forall|o: nat| #[trigger] a.ackd(o) ==> b.ackd(o)
    &&& a.fin_acked_spec() ==> b.fin_acked_spec()
    &&& a.ended_spec() ==> b.ended_spec()
    &&& a.fin_written_spec() ==> b.fin_written_spec()
}

/// An acknowledgement of STREAM frames: of a part that was reset it may be the last of them, and then the part is over, its RESET_STREAM
/// owed no more (RFC 9000 §13.3).
pub open spec fn tx_ack_kept(a: SendStream, b: SendStream) -> bool {
    if a.state() is ResetSent && b.state() is ResetRecvd {
        b.fin_acked_spec() && b.fin_written_spec() && forall|o: nat| o < b.sent_end_spec() ==> #[trigger] b.ackd(o)
    } else {
        tx_reset_kept(a, b)
    }
}

/// No short piece more takes a place.
pub open spec fn cuts_kept(a: SendStream, b: SendStream) -> bool {
    forall|q: (u64, u64)| #[trigger] b.shorts().contains(q) ==> a.shorts().contains(q)
}

/// ... but the chunk `c`, if shorter than `FLOOR`.
pub open spec fn cuts_by(a: SendStream, b: SendStream, c: Option<SpecChunk>) -> bool {
    forall|q: (u64, u64)| #[trigger] b.shorts().contains(q) ==> a.shorts().contains(q) || (c matches Some(x) && q == (x.off, (x.off
        + x.data.len()) as u64) && 0 < x.data.len() < FLOOR)
}

pub open spec fn of_chunk(c: Option<Chunk>) -> Option<SpecChunk> {
    match c {
        Some(x) => Some(x@),
        None => None,
    }
}

/// What is left of the open slots is of them.
proof fn lemma_skip_in(s: Seq<(u64, u64)>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        forall|q: (u64, u64)| #[trigger] s.skip(n).contains(q) ==> s.contains(q),
{
    assert forall|q: (u64, u64)| #[trigger] s.skip(n).contains(q) implies s.contains(q) by {
        let i = choose|i: int| 0 <= i < s.skip(n).len() && s.skip(n)[i] == q;
        assert(s[i + n] == q);
    }
}

/// Nothing was sent of a part.
pub open spec fn tx_untold(p: SendStream) -> bool {
    &&& forall|q: (u64, u64)| !#[trigger] p.shorts().contains(q)
    &&& p.claim_reset() is None && !(p.state() is ResetRecvd)
    &&& forall|o: nat| !#[trigger] p.ackd(o)
    &&& !p.fin_acked_spec() && !p.end_out()
}

/// STREAM frames were sent of a part, with its end if `fin`.
pub open spec fn tx_polled(a: SendStream, b: SendStream, fin: bool) -> bool {
    &&& tx_reset_kept(a, b)
    &&& a.flushed() ==> b.flushed()
    &&& forall|o: nat| #[trigger] b.ackd(o) == a.ackd(o)
    &&& b.fin_acked_spec() == a.fin_acked_spec()
    &&& b.end_out() ==> a.end_out() || fin
    &&& is_reset(b.state()) == is_reset(a.state())
    &&& a.ended_spec() || fin ==> b.ended_spec()
    &&& a.fin_written_spec() || fin ==> b.fin_written_spec()
}

/// No STREAM frames are sent from these states (§3.3).
pub open spec fn no_data(a: SendState) -> bool {
    a is DataRecvd || is_reset(a)
}

/// What a returned chunk guarantees, between the stream before (`s1`) and after (`s2`).
pub open spec fn chunk_ok(
    s1: SendStream,
    s2: SendStream,
    c: SpecChunk,
    max_len: u64,
    conn_avail: u64,
) -> bool {
    let end = c.off + c.data.len();
    &&& end <= s1.all_written().len()
    &&& c.data == s1.all_written().subrange(c.off as int, end)
    &&& c.fin ==> end == s1.all_written().len() && s1.fin_written_spec()
    &&& c.data.len() > 0 || c.fin
    &&& c.data.len() <= max_len
    &&& c.new_bytes <= conn_avail
    &&& s2.sent_end_spec() == s1.sent_end_spec() + c.new_bytes
    &&& end <= s2.sent_end_spec()
    &&& c.new_bytes > 0 ==> end == s2.sent_end_spec()
    &&& s1.next_off_spec() == Some(c.off)
    &&& !(s2.state() is Ready)
    &&& not_heard(s1, c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A sender SHOULD avoid retransmitting information from packets once
//# they are acknowledged.
/// What chunk `c` of part `p` begins with is not acknowledged: its first byte, or the end if it has none.
pub open spec fn not_heard(p: SendStream, c: SpecChunk) -> bool {
    if c.data.len() > 0 { !p.ackd(c.off as nat) } else { !p.fin_acked_spec() }
}

impl SendStream {
    /// Every byte the application has written, in order.
    pub closed spec fn all_written(&self) -> Seq<u8> {
        self.all_written@
    }

    pub closed spec fn state(&self) -> SendState {
        self.state
    }

    pub closed spec fn fin_written_spec(&self) -> bool {
        self.fin_written
    }

    pub closed spec fn acked_base_spec(&self) -> u64 {
        self.acked_base
    }

    pub closed spec fn fin_acked_spec(&self) -> bool {
        self.fin_acked
    }

    /// Byte `o` is acknowledged.
    pub closed spec fn ackd(&self, o: nat) -> bool {
        if is_reset(self.state) {
            self.after.got_spec().contains(o)
        } else {
            o < self.acked_base || covers(self.acked@, o)
        }
    }

    /// The FIN went out, once at least.
    pub closed spec fn ended_spec(&self) -> bool {
        if is_reset(self.state) {
            self.after.ended_spec()
        } else {
            self.state is DataSent || self.state is DataRecvd
        }
    }

    /// The FIN went out, and is neither lost nor acknowledged.
    pub closed spec fn end_out(&self) -> bool {
        self.state is DataSent && !self.fin_lost && !self.fin_acked
    }

    /// The RESET_STREAM's `(code, final size)`, once reset.
    pub closed spec fn reset_spec(&self) -> Option<(u64, u64)> {
        self.reset
    }

    /// The end of the acknowledged prefix: each ACK drops it from the buffer at once, so it is the
    /// buffer's start (that no acked range starts there is Task 8a's `wf` clause, on merged sets).
    pub closed spec fn acked_point_spec(&self) -> u64 {
        self.acked_base
    }

    pub closed spec fn buffered_spec(&self) -> nat {
        self.buf@.len()
    }

    /// The queue's capacity: `cap_spec()` while it holds a buffer (from the first write of a byte to an empty part until
    /// an ack drains it or a reset), else 0.
    pub closed spec fn peak_spec(&self) -> nat {
        self.peak as nat
    }

    /// The reservation the stream holds against `MAX_SEND_BUFFER` (`res_of` its peak); its queue's buffers are within
    /// it (`lemma_held`), so the connection's sum bounds memory (9b2 Task 8, `Streams::lemma_wf`).
    pub closed spec fn held_spec(&self) -> nat {
        res_of(self.peak as nat)
    }

    /// The bytes the send queue's buffer requested from the allocator (`2·peak`).
    pub closed spec fn capacity_spec(&self) -> nat {
        self.buf.requested()
    }

    /// T7: the bytes the part holds: its queue's buffer and one tree node per range or piece, the teardown slot's
    /// included.
    pub open spec fn heap_bytes(&self) -> nat {
        self.capacity_spec() + (crate::mem::U64_NODE_BYTES as nat) * (self.ranges_held() + self.td_nodes())
    }

    /// T7: what bounds `heap_bytes`: a buffer of twice the peak, the peak within the capacity, and the nodes within
    /// the windows (D10 (d)), the teardown slot's within the capacity too.
    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.capacity_spec() == 2 * self.peak_spec(),
            self.peak_spec() <= self.cap_spec(),
            self.ranges_held() <= self.peak_spec() / (FLOOR as nat) + MAX_FLUSH,
            self.td_nodes() <= self.td_window() / (FLOOR as nat) + MAX_FLUSH,
            self.td_window() <= self.cap_spec(),
    {
        self.lemma_wf();
        self.lemma_held();
        self.lemma_td();
        self.buf.lemma_wf();
        vstd::arithmetic::div_mod::lemma_div_is_ordered(
            self.buffered_spec() as int,
            self.peak_spec() as int,
            FLOOR as int,
        );
    }

    /// The most bytes a `write` may take with the reservation within `b`.
    pub closed spec fn room_spec(&self, b: nat) -> nat {
        if res_of(self.cap as nat) <= b && self.buf@.len() <= self.cap {
            (self.cap - self.buf@.len()) as nat
        } else {
            0
        }
    }

    /// The capacity the part's queue is made with.
    pub closed spec fn cap_spec(&self) -> nat {
        self.cap as nat
    }

    /// The reservation after a write of `d` bytes: the full queue's once it holds a buffer.
    pub closed spec fn held_after(&self, d: nat) -> nat {
        if self.peak > 0 || d > 0 {
            res_of(self.cap as nat)
        } else {
            0
        }
    }

    /// Ranges held in the acked and lost sets.
    pub closed spec fn range_count(&self) -> nat {
        self.acked@.len() + self.lost@.len()
    }

    /// Ranges and pieces held in the three sets: one tree node each.
    pub closed spec fn ranges_held(&self) -> nat {
        self.acked@.len() + self.lost@.len() + self.flight@.len()
    }

    /// The acked and lost sets' and the in-flight set's lengths.
    pub closed spec fn range_counts_spec(&self) -> (nat, nat, nat) {
        (self.acked@.len(), self.lost@.len(), self.flight@.len())
    }

    /// The nodes in the teardown slot.
    pub closed spec fn td_nodes(&self) -> nat {
        td_count(self.td)
    }

    /// The window charged for the teardown slot until it is empty; 0 exactly when it is.
    pub closed spec fn td_window(&self) -> nat {
        self.td_w as nat
    }

    /// `self` is `o` but for the teardown slot (`reap`).
    pub closed spec fn same_but_td(&self, o: SendStream) -> bool {
        *self == (SendStream { td: self.td, td_w: self.td_w, ..o })
    }

    /// The largest of the three trees' heights: per-call costs are in it (D10 (e)).
    pub closed spec fn ht(&self) -> nat {
        let (a, l, f) = (self.acked.ht(), self.lost.ht(), self.flight.ht());
        if a >= l && a >= f {
            a
        } else if l >= f {
            l
        } else {
            f
        }
    }

    /// Each of the part's three trees (acked, lost, in flight) is at most 126 high: avl's `wf` caps a stored height at
    /// 126, and each set's `wf` carries avl's `wf`. So the ACK, loss and poll workers' `c_ss1() · (ht + 1) + c_ss2() ·
    /// MAX_FLUSH` is a constant (L-QS concern 2).
    pub proof fn lemma_ht_le(&self)
        requires
            self.wf(),
        ensures
            self.ht() <= 126,
    {
        self.acked.lemma_wf();
        self.lost.lemma_wf();
        self.flight.lemma_wf();
    }

    /// The part's reservation (`reserved()`: the queue's and the teardown slot's) is at most two full queues'.
    pub proof fn lemma_res_le(&self)
        requires
            self.wf(),
        ensures
            self.held_spec() + res_of(self.td_window()) <= 2 * res_of(byteq::queue::MAX_QUEUE as nat),
    {
        self.lemma_td();
        assert(self.peak as nat <= byteq::queue::MAX_QUEUE as nat);
        lemma_res_mono(self.peak as nat, byteq::queue::MAX_QUEUE as nat);
        lemma_res_mono(self.td_window(), byteq::queue::MAX_QUEUE as nat);
    }

    /// `[off, off + len)` is a piece in flight, exactly.
    pub closed spec fn in_flight(&self, off: u64, len: u64) -> bool {
        off + len <= VARINT_MAX && match self.state {
            SendState::ResetRecvd => false,
            SendState::ResetSent => self.after.out_spec().contains((off, (off + len) as u64)),
            _ => self.flight@.contains((off, (off + len) as u64)),
        }
    }

    /// The pieces in flight (Task 8b's `tx_flight` reads it): of a part that was reset, those that were then and are still, until it is over.
    pub closed spec fn flight_spec(&self) -> Set<(u64, u64)> {
        match self.state {
            SendState::ResetRecvd => Set::empty(),
            SendState::ResetSent => self.after.out_spec(),
            _ => self.flight@.to_set(),
        }
    }

    /// The flush point: new bytes below it go out as a short piece.
    pub closed spec fn flush_point(&self) -> u64 {
        self.flush_to
    }

    /// All that was written may go, in a short piece too, unless the part was reset.
    pub open spec fn flushed(&self) -> bool {
        self.reset_spec() is None ==> self.flush_point() == self.all_written().len()
    }

    /// The pieces shorter than `FLOOR` that take one of the `MAX_FLUSH` places.
    pub closed spec fn shorts(&self) -> Seq<(u64, u64)> {
        self.open_slots()
    }

    /// The open slots.
    closed spec fn open_slots(&self) -> Seq<(u64, u64)> {
        self.slots@.subrange(0, self.nslots as int)
    }

    /// The three sets (D10 (a), (d)): the partition, the start clause, the slots and the bound.
    closed spec fn sets_ok(&self) -> bool {
        &&& self.acked.wf()
        &&& self.lost.wf()
        &&& self.flight.wf()
        &&& self.nslots <= MAX_FLUSH
        &&& !is_reset(self.state) ==> parts(
            self.acked@,
            self.lost@,
            self.flight@,
            self.open_slots(),
            self.acked_base,
            self.sent_end,
        ) && starts_past(self.acked@, self.acked_base)
        &&& is_reset(self.state) ==> self.acked@.len() == 0 && self.lost@.len() == 0 && self.flight@.len() == 0
            && self.nslots == 0
        &&& self.ranges_held() <= ((self.sent_end - self.acked_base) as nat) / (FLOOR as nat) + self.nslots
    }

    pub closed spec fn sent_end_spec(&self) -> u64 {
        self.sent_end
    }

    pub closed spec fn max_spec(&self) -> u64 {
        self.credit.max_spec()
    }

    /// A FIN is still to be sent: not yet, or again after a loss.
    pub closed spec fn fin_owed(&self) -> bool {
        self.fin_written && (self.state is DataSent ==> self.fin_lost)
    }

    pub closed spec fn next_off_spec(&self) -> Option<u64> {
        if no_data(self.state) {
            None
        } else if self.lost@.len() > 0 {
            Some(self.lost@[0].0)
        } else if self.sent_end < self.written || self.fin_owed() {
            Some(self.sent_end)
        } else {
            None
        }
    }

    pub closed spec fn pending_reset_spec(&self) -> Option<(u64, u64)> {
        if self.reset_pending && self.state is ResetSent {
            self.reset
        } else {
            None
        }
    }

    /// Our RESET_STREAM's code and final size, while it is not pending: the client was told it.
    pub open spec fn claim_reset(&self) -> Option<(u64, u64)> {
        if self.pending_reset_spec() is None {
            self.reset_spec()
        } else {
            None
        }
    }

    /// A lost range or a lone FIN is owed: `poll_data` sends it given room for `want_spec` bytes (or `2 · FLOOR`).
    pub closed spec fn data_owed_spec(&self) -> bool {
        !no_data(self.state) && (self.lost@.len() > 0 || (self.fin_owed() && self.sent_end == self.written))
    }

    /// The bytes `poll_data` sends next if nothing else limits it: the first lost range, else the written bytes not
    /// yet sent (`want`).
    pub closed spec fn want_spec(&self) -> u64 {
        if self.lost@.len() > 0 {
            (self.lost@[0].1 - self.lost@[0].0) as u64
        } else {
            (self.written - self.sent_end) as u64
        }
    }

    /// The new-data gate (3d D4) is open.
    pub closed spec fn new_ok_spec(&self) -> bool {
        self.acked@.len() < MAX_SEND_RANGES && self.lost@.len() < MAX_SEND_RANGES - self.acked@.len()
    }

    /// The end of the short piece (below `FLOOR`) `new_len` cuts at `a` bytes: a credit cut, the FIN's end or a flush
    /// point.
    pub closed spec fn short_end(&self, a: u64) -> u64 {
        let off = self.sent_end;
        if a < self.written - off || (off + a == self.written && self.fin_written) || off + a <= self.flush_to {
            (off + a) as u64
        } else if off < self.flush_to {
            self.flush_to
        } else {
            off
        }
    }

    /// `new_len`'s piece is non-empty at the stream's own credit: `FLOOR` bytes or more, or a short piece with a slot.
    pub closed spec fn dat_piece_spec(&self) -> bool {
        let a = if self.written - self.sent_end <= self.credit.available_spec() {
            (self.written - self.sent_end) as u64
        } else {
            self.credit.available_spec()
        };
        a >= FLOOR || (a > 0 && self.short_end(a) > self.sent_end && self.nslots < MAX_FLUSH)
    }

    /// ruling POLLC-R1: new bytes `poll_data` sends given room and `FLOOR` bytes of connection credit: no lost range,
    /// the gate open and `new_len`'s piece non-empty (RFC 9000 §4.1: within the stream's credit).
    pub closed spec fn dat_due_spec(&self) -> bool {
        &&& !no_data(self.state)
        &&& self.lost@.len() == 0
        &&& self.new_ok_spec()
        &&& self.dat_piece_spec()
    }

    /// A place is free for a piece shorter than `FLOOR`.
    pub closed spec fn slot_free(&self) -> bool {
        self.nslots < MAX_FLUSH
    }

    /// New bytes `poll_data` sends given room and `av` bytes of connection credit: `FLOOR` of them, or a piece as short as they are.
    pub open spec fn dat_goes(&self, av: u64) -> bool {
        self.dat_due_spec() && (av >= FLOOR || av > 0 && self.slot_free())
    }

    /// ruling POLLC-R1: a part owing data, or with new bytes due, has an offset to send from and is not done.
    pub proof fn lemma_due_next(&self)
        requires
            self.wf(),
        ensures
            (self.data_owed_spec() || self.dat_due_spec()) ==> self.next_off_spec() is Some && !no_data(self.state()),
            self.next_off_spec() is Some ==> !no_data(self.state()),
    {
    }

    /// A part given no byte and no FIN has nothing to send.
    pub proof fn lemma_unwritten(&self)
        requires
            self.wf(),
            self.all_written().len() == 0,
            !self.fin_written_spec(),
        ensures
            self.next_off_spec() is None,
            !self.data_owed_spec() && !self.dat_due_spec(),
    {
        if self.lost@.len() > 0 {
            reveal(parts);
            self.lost.lemma_wf();
            let l = self.lost@[0];
            assert(l.0 < l.1 <= self.sent_end);
        }
    }

    /// A flushed part with credit for all it holds and nothing in flight has what it owes ready to go: neither the cap on
    /// ranges nor the short pieces' slots hold a byte back but behind another in flight.
    pub proof fn lemma_idle_due(&self)
        requires
            self.wf(),
            self.flush_point() == self.all_written().len(),
            self.max_spec() >= self.all_written().len(),
            self.flight_spec() =~= Set::<(u64, u64)>::empty(),
            self.next_off_spec() is Some,
        ensures
            self.data_owed_spec() || self.dat_due_spec(),
    {
        let (a, l, f, sp) = (self.acked@, self.lost@, self.flight@, self.open_slots());
        let (ab, se) = (self.acked_base, self.sent_end);
        if f.len() > 0 {
            f.to_set_ensures();
            assert(self.flight_spec().contains(f[0]));
        }
        if l.len() == 0 && se < self.written {
            reveal(parts);
            if ab < se {
                assert(covers(a, ab as nat) || covers(l, ab as nat) || covers(f, ab as nat));
                assert(!covers(l, ab as nat) && !covers(f, ab as nat));
                let i = choose|i: int| 0 <= i < a.len() && #[trigger] inr(a[i], ab as nat);
                assert(a[i].0 > ab);
            }
            if a.len() > 0 {
                assert(ab <= a[0].0 && a[0].0 < a[0].1 && a[0].1 <= se);
            }
            if sp.len() > 0 {
                assert(ab < sp[0].1 && sp[0].1 <= se);
            }
            self.credit.lemma_wf();
        }
    }

    /// Of a part that owes nothing sent before: byte `ab`, the first the client has yet to acknowledge, is in flight.
    pub proof fn lemma_base_flies(&self) -> (p: (u64, u64))
        requires
            self.wf(),
            self.reset_spec() is None,
            !self.data_owed_spec(),
            self.acked_point_spec() < self.sent_end_spec(),
        ensures
            self.flight_spec().contains(p),
            p.0 <= self.acked_point_spec() < p.1,
            !self.ackd(self.acked_point_spec() as nat),
    {
        let (a, l, f, ab) = (self.acked@, self.lost@, self.flight@, self.acked_base);
        reveal(parts);
        assert(!covers(a, ab as nat)) by {
            if covers(a, ab as nat) {
                let i = choose|i: int| 0 <= i < a.len() && #[trigger] inr(a[i], ab as nat);
                assert(a[i].0 > ab);
            }
        }
        assert(covers(a, ab as nat) || covers(l, ab as nat) || covers(f, ab as nat));
        let i = choose|i: int| 0 <= i < f.len() && #[trigger] inr(f[i], ab as nat);
        f.to_set_ensures();
        assert(f.contains(f[i]));
        f[i]
    }

    /// Bytes never sent, with credit for some, do not go: fewer than `FLOOR` may, behind `MAX_FLUSH` short pieces, or the record of the
    /// ranges acknowledged is full.
    pub proof fn lemma_new_held(&self, av: u64) -> (s: Seq<nat>)
        requires
            self.wf(),
            self.flushed(),
            self.reset_spec() is None,
            !self.data_owed_spec(),
            !self.dat_goes(av),
            av > 0,
            self.sent_end_spec() < self.all_written().len(),
            self.sent_end_spec() < self.max_spec(),
        ensures
            self.acked_point_spec() < self.sent_end_spec(),
            self.shorts_full() && (self.all_written().len() - self.sent_end_spec() < FLOOR || self.max_spec() - self.sent_end_spec() < FLOOR || av < FLOOR)
                || self.gaps_full(s),
    {
        self.credit.lemma_wf();
        self.acked.lemma_wf();
        let (a, ab, se) = (self.acked@, self.acked_base, self.sent_end);
        reveal(parts);
        if self.new_ok_spec() {
            assert(self.nslots == MAX_FLUSH);
            self.lemma_shorts();
            Seq::empty()
        } else {
            let s = Seq::new(MAX_SEND_RANGES as nat, |i: int| a[i].0 as nat);
            assert(ab <= a[0].0 && a[0].0 < a[0].1 && a[0].1 <= se);
            assert forall|i: int| 0 <= i < s.len() implies ab < #[trigger] s[i] < se && self.ackd(s[i]) && !self.ackd((s[i] - 1) as nat) by {
                assert(a[i].0 > ab && a[i].0 < a[i].1 && a[i].1 <= se);
                assert(inr(a[i], s[i]));
                let x = (s[i] - 1) as nat;
                if covers(a, x) {
                    let j = choose|j: int| 0 <= j < a.len() && #[trigger] inr(a[j], x);
                    if j < i {
                        assert(a[j].1 < a[i].0);
                    } else if j > i {
                        assert(a[i].1 < a[j].0);
                    }
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] s[i] < #[trigger] s[j] by {
                assert(a[i].0 < a[i].1 && a[i].1 < a[j].0);
            }
            s
        }
    }

    /// One whose credit alone keeps it, though `dat_due_spec`: behind `MAX_FLUSH` short pieces.
    pub proof fn lemma_shorts(&self)
        requires
            self.wf(),
            self.reset_spec() is None,
            !self.slot_free(),
        ensures
            self.shorts_full(),
            self.acked_point_spec() < self.sent_end_spec(),
    {
        reveal(parts);
        assert(self.acked_base < self.open_slots()[0].1 <= self.sent_end);
    }

    /// Each place is taken by a short piece that ends past the bytes acknowledged, in order.
    pub open spec fn shorts_full(&self) -> bool {
        &&& self.shorts().len() == MAX_FLUSH && disjoint(self.shorts())
        &&& forall|k: int| 0 <= k < self.shorts().len() ==> self.acked_point_spec() < #[trigger] self.shorts()[k].1 <= self.sent_end_spec()
    }

    /// Each of `s` begins a range of bytes acknowledged, `MAX_SEND_RANGES` of them past the first byte that is not.
    pub open spec fn gaps_full(&self, s: Seq<nat>) -> bool {
        &&& s.len() == MAX_SEND_RANGES
        &&& forall|i: int| 0 <= i < s.len() ==> self.acked_point_spec() < #[trigger] s[i] < self.sent_end_spec() && self.ackd(s[i]) && !self.ackd((s[i] - 1) as nat)
        &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    }

    /// One that can take no byte more though a whole queue's reservation is left has the queue full.
    pub proof fn lemma_queue_full(&self, b: nat)
        requires
            self.wf(),
            self.reset_spec() is None,
            self.cap_spec() == STREAM_SEND_CAP,
            b >= res_of(STREAM_SEND_CAP as nat),
            self.room_spec(b) == 0,
        ensures
            self.all_written().len() - self.acked_point_spec() >= STREAM_SEND_CAP,
    {
    }

    /// A part that was reset holds nothing, so it has room where the buffers do.
    pub proof fn lemma_cut_room(&self, b: nat)
        requires
            self.wf(),
            self.reset_spec() is Some,
            self.cap_spec() == STREAM_SEND_CAP,
            b >= res_of(STREAM_SEND_CAP as nat),
        ensures
            self.room_spec(b) > 0,
    {
        self.lemma_wf();
        assert(self.buf@.len() == 0);
    }

    /// Bytes are due only where some were never sent.
    pub proof fn lemma_due_left(&self)
        requires
            self.wf(),
            self.dat_due_spec(),
        ensures
            self.sent_end_spec() < self.all_written().len(),
            self.reset_spec() is None,
    {
    }

    /// All that was sent is acknowledged, and no piece takes a place.
    pub closed spec fn idle(&self) -> bool {
        self.slot_free() && self.acked@.len() == 0 && self.acked_base == self.sent_end
    }

    /// A part that holds some of `MAX_SEND_BUFFER` was reset, or has bytes the client has yet to acknowledge: in flight, or not sent.
    pub proof fn lemma_unsent_why(&self)
        requires
            self.wf(),
            self.held_spec() > 0 || self.td_window() > 0,
            !self.data_owed_spec(),
            self.reset_spec() is None,
        ensures
            self.sent_end_spec() < self.all_written().len() || exists|p: (u64, u64)| #[trigger] self.flight_spec().contains(p) && p.0 < p.1,
    {
        self.lemma_td();
        if forall|p: (u64, u64)| #[trigger] self.flight_spec().contains(p) ==> p.0 >= p.1 {
            self.lemma_idle_parts();
            assert(self.buf@.len() == self.written - self.acked_base);
        }
    }

    /// A part reserves at most its whole queue's: what it holds, or what it held when it was reset; nothing if neither.
    pub proof fn lemma_reserve(&self)
        requires
            self.wf(),
        ensures
            self.held_spec() + res_of(self.td_window()) <= res_of(self.cap_spec()),
            self.held_spec() + res_of(self.td_window()) > 0 ==> self.held_spec() > 0 || self.td_window() > 0,
            self.td_window() > 0 ==> self.reset_spec() is Some,
            self.reset_spec() is Some ==> self.held_spec() == 0,
            self.held_spec() > 0 ==> self.all_written().len() > 0,
            self.reset_spec() is None && self.idle() && self.sent_end_spec() == self.all_written().len() ==> self.held_spec() == 0,
    {
        self.lemma_td();
        self.lemma_wf();
        lemma_res_mono(self.td_window(), self.cap_spec());
        if self.td_window() > 0 {
            assert(is_reset(self.state));
            assert(self.buf@.len() == 0);
        }
    }

    /// With nothing in flight and nothing lost, all that was sent is acknowledged and no place is taken.
#[verifier::spinoff_prover]
    pub proof fn lemma_idle_parts(&self)
        requires
            self.wf(),
            self.reset_spec() is None,
            forall|p: (u64, u64)| #[trigger] self.flight_spec().contains(p) ==> p.0 >= p.1,
        ensures
            self.data_owed_spec() || self.idle() && self.slot_free(),
    {
        let (a, l, f) = (self.acked@, self.lost@, self.flight@);
        let (ab, se) = (self.acked_base, self.sent_end);
        reveal(parts);
        if f.len() > 0 {
            f.to_set_ensures();
            assert(self.flight_spec().contains(f[0]));
            assert(f[0].0 < f[0].1);
        }
        if l.len() == 0 {
            assert(f.len() == 0);
            if ab < se {
                assert(covers(a, ab as nat) || covers(l, ab as nat) || covers(f, ab as nat));
                assert(!covers(l, ab as nat) && !covers(f, ab as nat));
                let i = choose|i: int| 0 <= i < a.len() && #[trigger] inr(a[i], ab as nat);
                assert(a[i].0 > ab);
            }
            assert(ab == se);
            self.lemma_empty_window();
        } else if self.state() is DataRecvd {
            self.lemma_sets_idle();
        }
    }

    /// `wf` but the sets and the clauses `on_data_acked` restores only at its end.
    closed spec fn core(&self) -> bool {
        &&& self.buf.wf()
        &&& self.cap <= byteq::queue::MAX_QUEUE
        &&& self.buf.cap() == 0 || self.buf.cap() == self.cap
        &&& self.peak == self.buf.cap()
        // A drained queue holds no buffer.
        &&& self.buf@.len() == 0 ==> self.peak == 0
        &&& self.credit.wf()
        &&& self.credit.used_spec() == self.sent_end
        &&& self.sent_end <= self.credit.max_spec()
        &&& self.sent_end <= self.written
        &&& self.written == self.all_written@.len()
        &&& self.written <= VARINT_MAX
        &&& self.acked_base <= self.sent_end
        &&& !is_reset(self.state) ==> self.buf@ == self.all_written@.subrange(
            self.acked_base as int,
            self.written as int,
        )
        &&& is_reset(self.state) ==> self.buf@.len() == 0 && !self.fin_lost
        &&& self.state is Ready ==> self.sent_end == 0
        &&& (self.state is DataSent || self.state is DataRecvd) ==> self.fin_written
            && self.sent_end == self.written
        &&& self.fin_lost ==> self.state is DataSent && !self.fin_acked
        &&& self.fin_acked ==> self.state is DataSent || self.state is DataRecvd || is_reset(self.state)
        &&& self.state is DataRecvd ==> self.acked_base == self.written && self.fin_acked
        &&& (self.reset is Some <==> is_reset(self.state))
        &&& self.reset matches Some(r) ==> r.0 <= VARINT_MAX && r.1 == self.sent_end
        &&& self.reset_pending ==> self.state is ResetSent
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.core()
        &&& self.sets_ok()
        &&& self.flush_to <= self.written
        &&& self.state is DataSent ==> !(self.acked_base == self.written && self.fin_acked)
        // A reset part whose data all came through is over (§3.3): it owes no RESET_STREAM.
        &&& self.state is ResetSent ==> self.after.ok(self.sent_end) && !(self.after.whole_spec() && self.fin_acked) && (self.after.ended_spec()
            ==> self.fin_written)
        // Memory: the buffer holds exactly the bytes past the acknowledged prefix (none once reset).
        &&& !is_reset(self.state) ==> self.buf@.len() == self.written - self.acked_base
        &&& td_ok(self.td, self.td_w, is_reset(self.state))
        // T7: the teardown slot's window was the queue's at the reset, so within its capacity.
        &&& self.td_w <= self.cap
    }

    /// A part not reset whose window `[acked_base, sent_end)` is empty holds no set item and no open slot.
    proof fn lemma_empty_window(&self)
        requires
            self.wf(),
            !is_reset(self.state),
            self.sent_end == self.acked_base,
        ensures
            self.ranges_held() == 0,
            self.nslots == 0,
    {
        lemma_parts_end(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
        if self.acked@.len() > 0 {
            assert(self.acked_base <= self.acked@[0].0 < self.acked@[0].1 <= self.sent_end);
        }
        if self.lost@.len() > 0 {
            assert(self.acked_base <= self.lost@[0].0 < self.lost@[0].1 <= self.sent_end);
        }
        if self.flight@.len() > 0 {
            assert(self.acked_base <= self.flight@[0].0 < self.flight@[0].1 <= self.sent_end);
        }
        if self.nslots > 0 {
            assert(self.acked_base < self.open_slots()[0].1 <= self.sent_end);
        }
    }

    /// A terminal or reset part holds nothing in its sets: everything acknowledged, or moved to the slot.
    pub proof fn lemma_sets_idle(&self)
        requires
            self.wf(),
            self.state() is DataRecvd || is_reset(self.state()),
        ensures
            self.ranges_held() == 0,
    {
        if !is_reset(self.state) {
            self.lemma_empty_window();
        }
    }

    pub proof fn lemma_none_flying(&self)
        requires
            self.ranges_held() == 0,
            !(self.state() is ResetSent),
        ensures
            self.flight_spec() == Set::<(u64, u64)>::empty(),
    {
        assert(self.flight@ =~= Seq::empty());
        self.flight@.to_set_ensures();
        assert(self.flight_spec() =~= Set::empty());
    }

    /// A piece in flight has bytes, all sent.
    pub proof fn lemma_flight_low(&self, q: (u64, u64))
        requires
            self.wf(),
            self.flight_spec().contains(q),
        ensures
            q.0 < q.1 <= self.sent_end_spec(),
    {
        reveal(parts);
        self.flight@.to_set_ensures();
        if self.state() is ResetSent {
            self.after.lemma_out(self.sent_end);
            return;
        }
        if self.ranges_held() == 0 {
            self.lemma_none_flying();
        } else if is_reset(self.state()) || self.state() is DataRecvd {
            self.lemma_sets_idle();
        }
        let i = choose|i: int| 0 <= i < self.flight@.len() && self.flight@[i] == q;
        assert(self.flight@[i].0 < self.flight@[i].1);
    }

    /// A part not reset with no lost range: every byte sent is acknowledged or in a piece in flight.
    pub proof fn lemma_byte_at(&self, o: nat)
        requires
            self.wf(),
            !is_reset(self.state()),
            !self.data_owed_spec(),
            o < self.sent_end_spec(),
        ensures
            self.ackd(o) || exists|q: (u64, u64)| #[trigger] self.flight_spec().contains(q) && q.0 <= o < q.1,
    {
        reveal(parts);
        if self.state is DataRecvd {
            assert(o < self.acked_base);
        } else if o >= self.acked_base && !covers(self.acked@, o) {
            assert(covers(self.lost@, o) || covers(self.flight@, o));
            let i = choose|i: int| 0 <= i < self.flight@.len() && #[trigger] inr(self.flight@[i], o);
            self.flight@.to_set_ensures();
            assert(self.flight_spec().contains(self.flight@[i]));
        }
    }

    /// A part that has nothing to send and nothing in flight: every byte written is acknowledged.
    pub proof fn lemma_all_got(&self)
        requires
            self.wf(),
            self.reset_spec() is None,
            !self.fin_written_spec(),
            self.next_off_spec() is None,
            self.flight_spec() == Set::<(u64, u64)>::empty(),
        ensures
            forall|o: nat| o < self.all_written().len() ==> #[trigger] self.ackd(o),
    {
        self.lemma_wf();
        reveal(parts);
        assert forall|o: nat| o < self.all_written().len() implies #[trigger] self.ackd(o) by {
            self.lemma_byte_at(o);
        }
    }

    /// The end of a part all of whose bytes were sent is in flight or acknowledged.
    pub proof fn lemma_end_at(&self)
        requires
            self.wf(),
            !is_reset(self.state()),
            !self.data_owed_spec(),
            self.fin_written_spec(),
            self.sent_end_spec() == self.all_written().len(),
        ensures
            self.end_out() || self.fin_acked_spec(),
    {
        reveal(parts);
    }

    /// A part whose end and every byte are acknowledged is at its end (RFC 9000 §3.1 "Data Recvd").
    pub proof fn lemma_all_heard(&self)
        requires
            self.wf(),
            !is_reset(self.state()),
            self.fin_acked_spec(),
            forall|o: nat| o < self.sent_end_spec() ==> #[trigger] self.ackd(o),
        ensures
            self.state() is DataRecvd,
    {
        if !(self.state is DataRecvd) {
            let o = self.acked_base as nat;
            assert(self.ackd(o));
            let i = choose|i: int| 0 <= i < self.acked@.len() && #[trigger] inr(self.acked@[i], o);
            assert(false);
        }
    }

    /// Nor has a part that owes its RESET_STREAM, or waits for its acknowledgement, all its data acknowledged and its end.
    pub proof fn lemma_cut_short(&self)
        requires
            self.wf(),
            self.state() is ResetSent,
            self.ended_spec(),
            self.fin_acked_spec(),
        ensures
            exists|o: nat| o < self.sent_end_spec() && !#[trigger] self.ackd(o),
    {
        self.after.lemma_whole(self.sent_end);
        if forall|o: nat| o < self.sent_end_spec() ==> #[trigger] self.ackd(o) {
            assert forall|o: nat| o < self.sent_end implies #[trigger] self.after.got_spec().contains(o) by {
                assert(self.ackd(o));
            }
        }
    }

    /// Everything of a part that ended is acknowledged.
    pub proof fn lemma_all_acked(&self)
        requires
            self.wf(),
            self.state() is DataRecvd,
        ensures
            self.fin_acked_spec(),
            self.sent_end_spec() == self.all_written().len(),
            forall|o: nat| o < self.sent_end_spec() ==> #[trigger] self.ackd(o),
    {
    }

    /// The teardown slot's invariant (`td_ok`).
    pub proof fn lemma_td(&self)
        requires
            self.wf(),
        ensures
            self.td_nodes() > 0 ==> is_reset(self.state()),
            (self.td_nodes() == 0) == (self.td_window() == 0),
            self.td_nodes() <= self.td_window() / (FLOOR as nat) + MAX_FLUSH,
            self.td_window() <= byteq::queue::MAX_QUEUE,
    {
        reveal(td_ok);
    }

    /// Everything but the slot is as in `o`.
    pub proof fn lemma_same_but_td(&self, o: SendStream)
        requires
            self.same_but_td(o),
        ensures
            self.state() == o.state(),
            self.all_written() == o.all_written(),
            self.fin_written_spec() == o.fin_written_spec(),
            self.acked_base_spec() == o.acked_base_spec(),
            self.fin_acked_spec() == o.fin_acked_spec(),
            self.reset_spec() == o.reset_spec(),
            self.buffered_spec() == o.buffered_spec(),
            self.peak_spec() == o.peak_spec(),
            self.held_spec() == o.held_spec(),
            self.capacity_spec() == o.capacity_spec(),
            forall|b: nat| #[trigger] self.room_spec(b) == o.room_spec(b),
            self.range_count() == o.range_count(),
            self.ranges_held() == o.ranges_held(),
            forall|b: nat| #[trigger] self.ackd(b) == o.ackd(b),
            self.ended_spec() == o.ended_spec(),
            self.flight_spec() == o.flight_spec(),
            self.flush_point() == o.flush_point(),
            self.sent_end_spec() == o.sent_end_spec(),
            self.max_spec() == o.max_spec(),
            self.next_off_spec() == o.next_off_spec(),
            self.pending_reset_spec() == o.pending_reset_spec(),
    {
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.sent_end_spec() <= self.max_spec(),
            self.sent_end_spec() <= self.all_written().len() <= VARINT_MAX,
            self.acked_base_spec() <= self.sent_end_spec(),
            self.buffered_spec() == if is_reset(self.state()) {
                0
            } else {
                self.all_written().len() - self.acked_base_spec()
            },
            self.state() is Ready ==> self.sent_end_spec() == 0,
            (self.state() is DataSent || self.state() is DataRecvd) ==> self.fin_written_spec()
                && self.sent_end_spec() == self.all_written().len(),
            self.state() is DataSent ==> !(self.acked_base_spec() == self.all_written().len()
                && self.fin_acked_spec()),
            self.state() is DataRecvd ==> self.acked_base_spec() == self.all_written().len()
                && self.fin_acked_spec(),
            self.reset_spec() is Some <==> is_reset(self.state()),
            !is_reset(self.state()) ==> self.ended_spec() == (self.state() is DataSent || self.state() is DataRecvd),
            self.reset_spec() matches Some(r) ==> r.0 <= VARINT_MAX && r.1 == self.sent_end_spec(),
            self.pending_reset_spec() is Some ==> self.state() is ResetSent && self.pending_reset_spec()
                == self.reset_spec(),
            self.next_off_spec() matches Some(o) ==> o <= self.all_written().len(),
            self.acked_base_spec() <= self.acked_point_spec() <= self.all_written().len(),
            self.buffered_spec() <= 2 * (self.all_written().len() - self.acked_point_spec()),
            self.acked_point_spec() == self.all_written().len() <==> self.acked_base_spec()
                == self.all_written().len(),
            // D10 (d)/(f): at most `W / FLOOR + MAX_FLUSH` nodes, `W` the bytes buffered.
            self.ranges_held() <= self.buffered_spec() / (FLOOR as nat) + MAX_FLUSH,
            self.flush_point() <= self.all_written().len(),
    {
        self.credit.lemma_wf();
        if !is_reset(self.state) {
            lemma_parts_end(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
            if self.lost@.len() > 0 {
                assert(self.lost@[0].0 < self.sent_end);
            }
            vstd::arithmetic::div_mod::lemma_div_is_ordered(
                (self.sent_end - self.acked_base) as int,
                self.buf@.len() as int,
                FLOOR as int,
            );
        }
    }

    /// The queue's buffers are within the reservation, the second buffer of a migration included.
    pub proof fn lemma_held(&self)
        requires
            self.wf(),
        ensures
            self.buffered_spec() <= self.peak_spec(),
            self.capacity_spec() <= self.held_spec(),
            self.peak_spec() == 0 ==> self.buffered_spec() == 0,
            self.held_spec() == res_of(self.peak_spec()),
            self.capacity_spec() == 2 * self.peak_spec(),
    {
        self.buf.lemma_wf();
    }

    /// T7: the part's bytes within three eighths of its reservation (`held_spec() + res_of(td_window())`, what
    /// `Streams` sums against `MAX_SEND_BUFFER`) and `2 * MAX_FLUSH` nodes: the buffer is `2·peak`, at most a node per
    /// `FLOOR` bytes buffered or in the teardown window, and `res_of` is at least `6·` its argument (or 128).
    pub proof fn lemma_heap_bytes(&self)
        requires
            self.wf(),
        ensures
            8 * self.heap_bytes() <= 3 * (self.held_spec() + res_of(self.td_window())) + 2560,
    {
        self.lemma_held();
        self.lemma_wf();
        self.lemma_td();
        let pk = self.peak_spec();
        let tw = self.td_window();
        let r = self.ranges_held();
        let t = self.td_nodes();
        vstd::arithmetic::div_mod::lemma_div_is_ordered(self.buffered_spec() as int, pk as int, FLOOR as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(pk as int, FLOOR as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(tw as int, FLOOR as int);
        let a = pk / 256;
        let b = tw / 256;
        assert(r <= a + 4);
        assert(t <= b + 4);
        assert(256 * a <= pk);
        assert(256 * b <= tw);
        assert(8 * self.heap_bytes() == 16 * pk + 320 * (r + t));
        assert(16 * pk + 320 * (a + 4) <= 3 * res_of(pk) + 1280) by (nonlinear_arith)
            requires
                256 * a <= pk,
                res_of(pk) == (if pk == 0 { 0 } else if 6 * pk < 128 { 128 } else { 6 * pk }),
                pk == 0 ==> a == 0,
        ;
        assert(320 * (b + 4) <= 3 * res_of(tw) + 1280) by (nonlinear_arith)
            requires
                256 * b <= tw,
                res_of(tw) == (if tw == 0 { 0 } else if 6 * tw < 128 { 128 } else { 6 * tw }),
                tw == 0 ==> b == 0,
        ;
    }

    /// `in_flight` in terms of `flight_spec`.
    pub proof fn lemma_in_flight(&self, off: u64, len: u64)
        ensures
            self.in_flight(off, len) <==> off + len <= VARINT_MAX && self.flight_spec().contains(
                (off, (off + len) as u64),
            ),
    {
        self.flight@.to_set_ensures();
    }

    /// No piece is in flight in Ready, Data Recvd or a reset state: nothing sent, or everything acknowledged, or the
    /// trees cleared (D10 (b): a removed or reset part's flight is empty).
    pub proof fn lemma_flight_idle(&self)
        requires
            self.wf(),
        ensures
            self.state() is Ready || self.state() is DataRecvd || self.state() is ResetRecvd ==> self.flight_spec()
                == Set::<(u64, u64)>::empty(),
    {
        self.flight@.to_set_ensures();
        if self.state is Ready || self.state is DataRecvd || self.state is ResetRecvd {
            if !is_reset(self.state) {
                reveal(parts);
                if self.flight@.len() > 0 {
                    assert(self.acked_base <= self.flight@[0].0 < self.flight@[0].1 <= self.sent_end);
                }
            }
            assert(self.flight_spec() =~= Set::<(u64, u64)>::empty());
        }
    }

    /// A write of at most `room_spec(b)` bytes fits the queue and leaves the reservation within `b`; one of
    /// `room_spec(b) + 1` bytes would not. An application stream's room is `res_room`'s.
    pub proof fn lemma_room(&self, b: nat, d: nat)
        requires
            self.wf(),
            self.held_spec() <= b,
        ensures
            d <= self.room_spec(b) ==> self.buffered_spec() + d <= self.cap_spec() && self.buffered_spec() + d <= b
                && self.held_after(d) <= b,
            d == self.room_spec(b) + 1 ==> self.buffered_spec() + d > self.cap_spec() || self.held_after(d) > b,
            self.room_spec(b) <= b,
            self.cap_spec() == STREAM_SEND_CAP ==> self.room_spec(b) == res_room(b, self.buffered_spec()),
    {
        self.lemma_held();
    }

    pub fn held(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.held_spec(),
    {
        proof {
            self.buf.lemma_wf();
        }
        if self.peak == 0 {
            0
        } else if 6 * self.peak < 128 {
            128
        } else {
            6 * self.peak
        }
    }

    /// The reservation the part holds against `MAX_SEND_BUFFER`: its queue's (`held_spec`) and its teardown slot's
    /// window (`res_of(td_window())`, D10 (e)), so `send_room` recovers only when the slot is freed.
    pub fn reserved(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.held_spec() + res_of(self.td_window()),
    {
        proof {
            self.lemma_td();
            self.buf.lemma_wf();
        }
        let h = self.held();
        let d = if self.td_w == 0 {
            0
        } else if 6 * self.td_w < 128 {
            128
        } else {
            6 * self.td_w
        };
        h + d
    }

    /// The part's nodes, those held weighing twice (a move to the slot halves them; D13's measure), within its
    /// reservation: at most 2058 under `MAX_SEND_BUFFER` (686 per side, `⌊2^20/6/256⌋ + MAX_FLUSH`).
    pub proof fn lemma_weight(&self)
        requires
            self.wf(),
            self.held_spec() + res_of(self.td_window()) <= 1048576,
        ensures
            2 * self.ranges_held() + self.td_nodes() <= 2058,
    {
        self.lemma_wf();
        self.lemma_held();
        self.lemma_td();
        vstd::arithmetic::div_mod::lemma_div_is_ordered(self.buffered_spec() as int, 174762, FLOOR as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(self.td_window() as int, 174762, FLOOR as int);
        assert(174762int / (FLOOR as int) == 682) by (compute_only);
    }

    /// The part's weighted nodes, from the queue's bound alone (a CRYPTO context, under no `MAX_SEND_BUFFER`).
    pub proof fn lemma_weight_max(&self)
        requires
            self.wf(),
        ensures
            2 * self.ranges_held() + self.td_nodes() <= 3 * ((byteq::queue::MAX_QUEUE as nat) / (FLOOR as nat) + MAX_FLUSH),
    {
        self.lemma_wf();
        self.lemma_td();
        self.buf.lemma_wf();
        vstd::arithmetic::div_mod::lemma_div_is_ordered(
            self.buffered_spec() as int,
            byteq::queue::MAX_QUEUE as int,
            FLOOR as int,
        );
        vstd::arithmetic::div_mod::lemma_div_is_ordered(
            self.td_window() as int,
            byteq::queue::MAX_QUEUE as int,
            FLOOR as int,
        );
    }

    /// Test support: the acked and lost sets' and the in-flight set's lengths.
    #[doc(hidden)]
    pub fn range_counts(&self) -> (r: (usize, usize, usize))
        requires
            self.wf(),
        ensures
            r.0 == self.range_counts_spec().0 && r.1 == self.range_counts_spec().1 && r.2 == self.range_counts_spec().2,
            r.0 + r.1 + r.2 == self.ranges_held(),
    {
        proof {
            self.lemma_weight_max();
        }
        (self.acked.len() as usize, self.lost.len() as usize, self.flight.len() as usize)
    }

    /// Test support: the nodes in the teardown slot.
    #[doc(hidden)]
    pub fn td_len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.td_nodes(),
    {
        proof {
            self.lemma_weight_max();
            reveal(td_ok);
        }
        (self.td.acked.len() + self.td.lost.len() + self.td.flight.len()) as usize
    }

    pub fn room(&self, b: u64) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.room_spec(b as nat),
    {
        proof {
            self.buf.lemma_wf();
        }
        let c = self.cap as u64;
        let res = if c == 0 {
            0
        } else if 6 * c < 128 {
            128
        } else {
            6 * c
        };
        let len = self.buf.len() as u64;
        if res <= b && len <= c {
            c - len
        } else {
            0
        }
    }

    /// The send buffer's length: the bytes written past `acked_base`, none once reset.
    pub fn buffered(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.buffered_spec(),
    {
        self.buf.len()
    }

    /// An application stream's part: its queue's capacity `STREAM_SEND_CAP`, made on the first write. Allocates
    /// nothing.
    pub fn new(max: u64) -> (r: SendStream)
        ensures
            tx_untold(r),
            r.wf(),
            r.state() is Ready,
            r.all_written() == Seq::<u8>::empty(),
            !r.fin_written_spec(),
            r.sent_end_spec() == 0,
            r.max_spec() == max,
            r.reset_spec() is None,
            r.buffered_spec() == 0,
            r.held_spec() == 0,
            r.peak_spec() == 0,
            r.cap_spec() == STREAM_SEND_CAP,
            r.flight_spec() == Set::<(u64, u64)>::empty(),
            r.flush_point() == 0,
            r.td_nodes() == 0,
            r.td_window() == 0,
            r.pending_reset_spec() is None && !r.data_owed_spec() && !r.dat_due_spec(),
            r.ranges_held() == 0,
    {
        Self::with_cap(max, STREAM_SEND_CAP)
    }

    /// A part whose queue's capacity is `cap` (a CRYPTO send context's, sized by the flight it carries). Allocates
    /// nothing: the queue is made at `cap` on the first write.
    pub fn with_cap(max: u64, cap: usize) -> (r: SendStream)
        requires
            cap <= byteq::queue::MAX_QUEUE,
        ensures
            r.wf(),
            r.state() is Ready,
            r.all_written() == Seq::<u8>::empty(),
            !r.fin_written_spec(),
            r.sent_end_spec() == 0,
            r.max_spec() == max,
            r.reset_spec() is None,
            r.buffered_spec() == 0,
            r.held_spec() == 0,
            r.peak_spec() == 0,
            r.cap_spec() == cap,
            r.flight_spec() == Set::<(u64, u64)>::empty(),
            r.flush_point() == 0,
            r.td_nodes() == 0,
            r.td_window() == 0,
            r.pending_reset_spec() is None && !r.data_owed_spec() && !r.dat_due_spec(),
            r.ranges_held() == 0,
            tx_untold(r),
    {
        let r = SendStream {
            state: SendState::Ready,
            buf: ByteQueue::new(0),
            peak: 0,
            cap,
            acked_base: 0,
            written: 0,
            sent_end: 0,
            fin_written: false,
            fin_acked: false,
            acked: RangeSet::new(),
            lost: RangeSet::new(),
            flight: PieceSet::new(),
            slots: [(0, 0), (0, 0), (0, 0), (0, 0)],
            nslots: 0,
            flush_to: 0,
            fin_lost: false,
            credit: SendCredit::new(max),
            reset: None,
            reset_pending: false,
            td: TdSets { acked: RangeSet::new(), lost: RangeSet::new(), flight: PieceSet::new() },
            td_w: 0,
            after: AfterReset::none(),
            all_written: Ghost(Seq::empty()),
        };
        proof {
            assert(r.buf@ =~= r.all_written@.subrange(0, 0));
            reveal(parts);
            assert(r.open_slots() =~= Seq::<(u64, u64)>::empty());
            r.flight@.to_set_ensures();
            assert(r.flight_spec() =~= Set::<(u64, u64)>::empty());
            reveal(td_ok);
        }
        r
    }

    pub fn state_exec(&self) -> (r: SendState)
        ensures
            r == self.state(),
    {
        self.state
    }

    pub fn sent_end(&self) -> (r: u64)
        ensures
            r == self.sent_end_spec(),
    {
        self.sent_end
    }

    /// The bytes written so far.
    pub fn written_len(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.all_written().len(),
    {
        self.written
    }

    /// The peer's stream data limit.
    pub fn max(&self) -> (r: u64)
        ensures
            r == self.max_spec(),
    {
        self.credit.max()
    }

    pub fn is_terminal(&self) -> (r: bool)
        ensures
            r == (self.state() is DataRecvd || self.state() is ResetRecvd),
            // ruling POLLC-R1: a terminal part owes no frame.
            r ==> self.pending_reset_spec() is None && !self.data_owed_spec() && !self.dat_due_spec(),
    {
        match self.state {
            SendState::DataRecvd | SendState::ResetRecvd => true,
            _ => false,
        }
    }

    /// Sets the flush point at the bytes written: new bytes below it go out as a short piece (D10 (c)). O(1).
    pub fn flush(&mut self)
        requires
            old(self).wf(),
        ensures
            tx_claims_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            final(self).flush_point() == final(self).all_written().len(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).acked_base_spec() == old(self).acked_base_spec(),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).buffered_spec() == old(self).buffered_spec(),
            final(self).peak_spec() == old(self).peak_spec(),
            final(self).held_spec() == old(self).held_spec(),
            final(self).capacity_spec() == old(self).capacity_spec(),
            forall|b: nat| #[trigger] final(self).room_spec(b) == old(self).room_spec(b),
            final(self).range_count() == old(self).range_count(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).next_off_spec() == old(self).next_off_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).flight_spec() == old(self).flight_spec(),
    {
        self.flush_to = self.written;
    }

    /// The next chunk to send, at most `max_len` bytes, with `conn_avail` bytes of connection
    /// credit left: lost ranges first, then new data, then a lone FIN.
    pub fn poll_data(&mut self, max_len: u64, conn_avail: u64) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            old(self).ended_spec() || (r matches Some(c) && c@.fin) ==> final(self).ended_spec(),
            tx_reset_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            no_data(old(self).state()) ==> r is None,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            r matches Some(c) && c@.off >= old(self).sent_end_spec() && c@.data.len() > 0
                ==> old(self).range_count() < MAX_SEND_RANGES,
            r matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r is None || r->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
    {
        let (r, Ghost(c)) = self.poll_data_w(max_len, conn_avail);
        proof {
            assert(c <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len);
        }
        r
    }

    /// `poll_data`, with its cost: one tree op per set touched and one unit per byte copied.
    fn poll_data_w(&mut self, max_len: u64, conn_avail: u64) -> (r: (Option<Chunk>, Ghost<nat>))
        requires
            old(self).wf(),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r.0 matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r.0)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r.0 matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            no_data(old(self).state()) ==> r.0 is None,
            r.0 is None ==> *final(self) == *old(self),
            r.0 matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            r.0 matches Some(c) && c@.off >= old(self).sent_end_spec() && c@.data.len() > 0
                ==> old(self).range_count() < MAX_SEND_RANGES,
            r.0 matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r.0 is None || r.0->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r.0 matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
            r.1@ <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len,
    {
        let ghost mut work: nat = 0;
        match self.state {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
            //# A sender MUST NOT send any of these frames from a terminal state
            //# ("Data Recvd" or "Reset Recvd").
            //= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
            //# A sender MUST NOT send a STREAM or
            //# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
            //# any terminal state -- that is, after sending a RESET_STREAM frame.
            SendState::DataRecvd | SendState::ResetSent | SendState::ResetRecvd => return (None, Ghost(work)),
            _ => {},
        }
        proof {
            assert(c_ss1() == 400 && c_ss2() == 10);
            self.acked.lemma_wf();
            self.lost.lemma_wf();
        }
        if self.lost.len() > 0 {
            let (r, Ghost(c)) = self.retransmit(max_len);
            proof {
                work = work + c;
            }
            (r, Ghost(work))
        } else {
            // The new-data gate (3d D4), a throttle only: a lone FIN still goes.
            let new_ok = self.acked.len() < MAX_SEND_RANGES as u64 && self.lost.len() < MAX_SEND_RANGES as u64
                - self.acked.len();
            let (r, Ghost(c)) = self.send_new(max_len, conn_avail, new_ok);
            proof {
                work = work + c;
            }
            (r, Ghost(work))
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
    //# The data at a given offset MUST NOT change if it is sent multiple
    //# times; an endpoint MAY treat receipt of different data at the same
    //# offset within a stream as a connection error of type
    //# PROTOCOL_VIOLATION.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# Application data sent in STREAM frames is retransmitted in new STREAM
    //# frames unless the endpoint has sent a RESET_STREAM for that stream.
    /// The start of the first lost range `[s, e)` again, from the buffer of written bytes: the whole range if it fits,
    /// else a cut leaving both parts at least `FLOOR` (D10 (c)), else nothing; never new data past it.
    fn retransmit(&mut self, max_len: u64) -> (r: (Option<Chunk>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).lost@.len() > 0,
            !no_data(old(self).state),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r.0 matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r.0)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r.0 matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            r.0 is None ==> *final(self) == *old(self),
            r.0 matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, 0),
            final(self).buffered_spec() == old(self).buffered_spec(),
            final(self).held_spec() == old(self).held_spec(),
            r.0 matches Some(c) ==> c@.off < old(self).sent_end_spec(),
            r.0 matches Some(c) ==> c@.data.len() > 0,
            r.0 matches Some(c) ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            ),
            r.0 matches Some(c) ==> !old(self).flight_spec().contains((c@.off, (c@.off + c@.data.len()) as u64)),
            final(self).flush_point() == old(self).flush_point(),
            ({
                let (s, e) = old(self).lost@[0];
                &&& r.0 is None ==> e - s > max_len && (e - s < 2 * FLOOR || max_len < FLOOR)
                &&& r.0 matches Some(c) ==> c@.data.len() == e - s || (c@.data.len() >= FLOOR && e - s
                    - c@.data.len() >= FLOOR)
            }),
            r.1@ <= c_ss1() * (old(self).ht() + 1) + max_len,
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400);
            assert(s0.flight.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.acked.lemma_wf();
        }
        let (lf, Ghost(c0)) = self.lost.first();
        proof {
            work = work + c0;
        }
        let (s, e) = match lf {
            Some(p) => p,
            None => return (None, Ghost(work)),
        };
        let k = match resend_len(e - s, max_len) {
            Some(k) => k,
            None => return (None, Ghost(work)),
        };
        let end = s + k;
        let ghost aw = self.all_written@;
        let ghost ab = self.acked_base;
        proof {
            assert(s0.lost@[0] == (s, e));
            lemma_piece_space(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), ab, s0.sent_end, end);
        }
        let data = slice_to_vec(
            slice_subrange(
                self.buf.as_slice(),
                (s - self.acked_base) as usize,
                (end - self.acked_base) as usize,
            ),
        );
        proof {
            assert(data@ =~= aw.subrange(s as int, end as int));
            work = work + k as nat;
        }
        let Ghost(c1) = self.resend_piece(k);
        proof {
            work = work + c1;
        }
        let fin = end == self.written && self.fin_written;
        if fin {
            self.fin_lost = false;
            self.state = SendState::DataSent;
        }
        (Some(Chunk { off: s, data, fin, new_bytes: 0 }), Ghost(work))
    }

    /// `[s, s + k)` off the first lost range `[s, e)` goes in flight: `k` the whole range, or a cut leaving both parts
    /// at least `FLOOR` (split from `retransmit` for the rlimit).
    fn resend_piece(&mut self, k: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !is_reset(old(self).state),
            old(self).lost@.len() > 0,
            0 < k <= old(self).lost@[0].1 - old(self).lost@[0].0,
            k == old(self).lost@[0].1 - old(self).lost@[0].0 || (k >= FLOOR && old(self).lost@[0].1 - old(
                self,
            ).lost@[0].0 - k >= FLOOR),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream { lost: final(self).lost, flight: final(self).flight, ..*old(self) }),
            final(self).sets_ok(),
            final(self).flight_spec() == old(self).flight_spec().insert(
                (old(self).lost@[0].0, (old(self).lost@[0].0 + k) as u64),
            ),
            !old(self).flight_spec().contains((old(self).lost@[0].0, (old(self).lost@[0].0 + k) as u64)),
            r@ <= c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(
                self,
            ).flight.ht() + 1),
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        proof {
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.acked.lemma_wf();
        }
        let (lf, Ghost(c0)) = self.lost.first();
        proof {
            work = work + c0;
        }
        let s = match lf {
            Some(p) => p.0,
            None => return Ghost(work),
        };
        proof {
            lemma_piece_space(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, (s
                + k) as u64);
            lemma_fresh(s0.flight@, s, (s + k) as u64);
        }
        let Ghost(c1) = self.lost.take_first(k);
        let Ghost(c2) = self.flight.insert_piece(s, s + k);
        proof {
            work = work + c1 + c2;
            lemma_resend(s0.acked@, s0.lost@, self.lost@, s0.flight@, self.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, k);
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), s0.acked_base, s0.sent_end);
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().insert((s, (s + k) as u64)));
        }
        Ghost(work)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
    //# An endpoint MUST NOT send data on a stream at or beyond the final
    //# size.
    /// New bytes from `sent_end`, within every limit and only if `new_ok`, coalesced (D10 (c)): `a` bytes sendable,
    /// a piece of `min(a, max_len)` if `a` and it are at least `FLOOR`; below `FLOOR` a short piece to a credit cut,
    /// the FIN's end or the flush point, if it fits and a slot is free; else a lone FIN that is owed.
    fn send_new(&mut self, max_len: u64, conn_avail: u64, new_ok: bool) -> (r: (Option<Chunk>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).lost@.len() == 0,
            !no_data(old(self).state),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r.0 matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r.0)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r.0 matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            r.0 is None ==> *final(self) == *old(self),
            r.0 matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() == old(self).buffered_spec(),
            final(self).held_spec() == old(self).held_spec(),
            r.0 matches Some(c) && c@.data.len() > 0 ==> new_ok,
            r.0 matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r.0 is None || r.0->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r.0 matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
            r.1@ <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len,
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10);
            assert(s0.flight.ht() <= s0.ht());
            self.credit.lemma_wf();
        }
        let off = self.sent_end;
        proof {
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, off);
            lemma_covers_in(s0.acked@, s0.acked_base, off);
            assert(!s0.ackd(off as nat));
        }
        let (len, short) = self.new_len(max_len, conn_avail, new_ok);
        let end = off + len;
        let owed = self.fin_written && match self.state {
            SendState::DataSent => self.fin_lost,
            _ => true,
        };
        let fin = end == self.written && owed;
        if len == 0 && !fin {
            return (None, Ghost(work));
        }
        let ghost aw = self.all_written@;
        let ghost old_state = self.state;
        let data = slice_to_vec(
            slice_subrange(
                self.buf.as_slice(),
                (off - self.acked_base) as usize,
                (end - self.acked_base) as usize,
            ),
        );
        proof {
            assert(data@ =~= aw.subrange(off as int, end as int));
            work = work + len as nat;
        }
        if len > 0 {
            let Ghost(c1) = self.push_piece(end, short);
            proof {
                work = work + c1;
            }
        }
        let ghost s1 = *self;
        if fin {
            self.fin_lost = false;
            self.state = SendState::DataSent;
        } else {
            self.state = SendState::Send;
        }
        proof {
            assert(self.shorts() == s1.shorts());
            assert(cuts_by(s0, *self, Some(SpecChunk { off, data: data@, fin, new_bytes: len })));
            self.credit.lemma_wf();
            if old_state is Ready && fin {
                assert(send_edge(SendState::Ready, SendState::Send) && send_edge(
                    SendState::Send,
                    SendState::DataSent,
                ));
            }
        }
        (Some(Chunk { off, data, fin, new_bytes: len }), Ghost(work))
    }

    /// The new bytes `send_new` sends (D10 (c)): `a` sendable, a piece of `min(a, max_len)` if `a` and it are at
    /// least `FLOOR`; below `FLOOR` a short piece (`r.1`) to a credit cut, the FIN's end or the flush point, if it fits
    /// and a slot is free; else none.
    fn new_len(&self, max_len: u64, conn_avail: u64, new_ok: bool) -> (r: (u64, bool))
        requires
            self.wf(),
        ensures
            r.0 <= self.written - self.sent_end,
            r.0 <= self.credit.available_spec(),
            r.0 <= conn_avail,
            r.0 <= max_len,
            r.0 > 0 ==> new_ok,
            r.0 > 0 ==> r.0 >= FLOOR || (r.1 && self.nslots < MAX_FLUSH),
            r.1 ==> r.0 > 0,
            new_ok && (conn_avail >= FLOOR || conn_avail > 0 && self.slot_free()) && (max_len >= FLOOR || max_len >= self.written - self.sent_end)
                && self.dat_piece_spec() ==> r.0 > 0,
    {
        proof {
            self.credit.lemma_wf();
        }
        let off = self.sent_end;
        let mut a = self.written - off;
        if !new_ok {
            a = 0;
        }
        let avail = self.credit.available();
        if a > avail {
            a = avail;
        }
        if a > conn_avail {
            a = conn_avail;
        }
        if a >= FLOOR {
            let len = if a < max_len {
                a
            } else {
                max_len
            };
            if len < FLOOR {
                (0, false)
            } else {
                (len, false)
            }
        } else if a > 0 {
            // A credit cut, the FIN's end or a flush point ends a short piece; flushed bytes never wait behind an
            // unflushed tail (review M1).
            let e = if a < self.written - off || (off + a == self.written && self.fin_written) || off + a
                <= self.flush_to {
                off + a
            } else if off < self.flush_to {
                self.flush_to
            } else {
                off
            };
            if e > off && e - off <= max_len && (self.nslots as usize) < MAX_FLUSH {
                (e - off, true)
            } else {
                (0, false)
            }
        } else {
            (0, false)
        }
    }

    /// The new piece `[sent_end, end)` goes in flight, opening a slot if `short` (split from `send_new` for the
    /// rlimit).
    fn push_piece(&mut self, end: u64, short: bool) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !no_data(old(self).state),
            old(self).sent_end < end <= old(self).written,
            end - old(self).sent_end <= old(self).credit.available_spec(),
            end - old(self).sent_end >= FLOOR || (short && old(self).nslots < MAX_FLUSH),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream {
                flight: final(self).flight,
                slots: final(self).slots,
                nslots: final(self).nslots,
                credit: final(self).credit,
                sent_end: end,
                ..*old(self)
            }),
            final(self).sets_ok(),
            final(self).credit.wf(),
            final(self).credit.used_spec() == end,
            final(self).credit.max_spec() == old(self).credit.max_spec(),
            final(self).flight_spec() == old(self).flight_spec().insert((old(self).sent_end, end)),
            !old(self).flight_spec().contains((old(self).sent_end, end)),
            forall|q: (u64, u64)| #[trigger] final(self).shorts().contains(q) ==> old(self).shorts().contains(q) || q == (old(self).sent_end, end)
                && end - old(self).sent_end < FLOOR,
            r@ <= c_rs() * (old(self).flight.ht() + 1),
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        let off = self.sent_end;
        proof {
            self.flight.lemma_wf();
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.credit.lemma_wf();
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, off);
            lemma_fresh(s0.flight@, off, end);
        }
        let Ghost(c1) = self.flight.insert_piece(off, end);
        proof {
            work = work + c1;
        }
        let ghost sp0 = s0.open_slots();
        if short && end - off < FLOOR {
            self.slots[self.nslots as usize] = (off, end);
            self.nslots = self.nslots + 1;
        }
        self.credit.consume(end - off);
        self.sent_end = end;
        proof {
            let sp = self.open_slots();
            assert(sp =~= sp0.push((off, end)) || sp =~= sp0);
            assert(sp != sp0 ==> sp =~= sp0.push((off, end)));
            assert forall|q: (u64, u64)| #[trigger] self.shorts().contains(q) implies s0.shorts().contains(q) || q == (off, end) && end - off < FLOOR by {
                let i = choose|i: int| 0 <= i < sp.len() && sp[i] == q;
                assert(i < sp0.len() ==> sp0[i] == q);
            }
            lemma_new_piece(s0.acked@, s0.lost@, s0.flight@, self.flight@, sp0, sp, s0.acked_base, off, end);
            self.flight.lemma_wf();
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, sp, self.acked_base, end);
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().insert((off, end)));
        }
        Ghost(work)
    }

    /// The offset `poll_data` would send at next, if it sends anything. `Some` does not mean
    /// `poll_data` will send: credit may be 0, or the room short of the floor. Loop on `poll_data`'s result, not on this.
    pub fn next_off(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.next_off_spec(),
            r matches Some(o) ==> o <= self.all_written().len(),
    {
        match self.state {
            SendState::DataRecvd | SendState::ResetSent | SendState::ResetRecvd => return None,
            _ => {},
        }
        let (lf, Ghost(c)) = self.lost.first();
        proof {
            assert(c <= c_rs() * (self.lost.ht() + 1));
            if self.lost@.len() > 0 {
                lemma_parts_end(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
                assert(self.lost@[0].0 < self.sent_end);
            }
        }
        if let Some((s, _)) = lf {
            return Some(s);
        }
        let owed = self.fin_written && match self.state {
            SendState::DataSent => self.fin_lost,
            _ => true,
        };
        if self.sent_end < self.written || owed {
            Some(self.sent_end)
        } else {
            None
        }
    }

    /// How many bytes `poll_data` would send next if nothing else limited it: the first lost
    /// range, else the written bytes not yet sent.
    pub fn want(&self) -> u64
        requires
            self.wf(),
    {
        let (lf, Ghost(c)) = self.lost.first();
        proof {
            assert(c <= c_rs() * (self.lost.ht() + 1));
            self.lost.lemma_wf();
        }
        match lf {
            Some((s, e)) => e - s,
            None => self.written - self.sent_end,
        }
    }

    /// Whether `write` of `n` bytes would succeed.
    pub fn writable(&self, n: usize) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == ((self.state() is Ready || self.state() is Send) && !self.fin_written_spec()
                && self.all_written().len() + n <= VARINT_MAX),
    {
        let open = match self.state {
            SendState::Ready | SendState::Send => true,
            _ => false,
        };
        open && !self.fin_written && n as u64 <= VARINT_MAX - self.written
    }

    /// Abandons the stream with RESET_STREAM `code` (final size: the bytes sent). `fresh`:
    /// the stream was not already reset or fully acknowledged. O(1): the three sets move to the teardown slot,
    /// freed by `reap` (D10 (e)).
    pub fn reset(&mut self, code: u64) -> (fresh: bool)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
        ensures
            tx_claims_kept(*old(self), *final(self)),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            fresh == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            fresh ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (code, old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((code, old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            fresh ==> final(self).flight_spec() == old(self).flight_spec(),
            // The move: the sets to the slot, the window charged no more than the reservation it leaves.
            fresh ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !fresh ==> *final(self) == *old(self),
    {
        let (fresh, Ghost(c)) = self.reset_w(code);
        proof {
            assert(c <= c_sfree());
        }
        fresh
    }

    /// What a reset now keeps of the part's data. O(1).
    fn after_reset(&self) -> (r: AfterReset)
        requires
            self.wf(),
            !no_data(self.state()),
        ensures
            r.ok(self.sent_end),
            r.out_spec() == self.flight_spec(),
            r.ended_spec() == self.ended_spec(),
            forall|o: nat| #[trigger] r.got_spec().contains(o) == self.ackd(o),
            !(r.whole_spec() && self.fin_acked),
    {
        let ended = match self.state {
            SendState::DataSent => true,
            _ => false,
        };
        let left = self.flight.len();
        let torn = !ended || self.lost.len() > 0;
        let ghost g = ISet::new(|o: nat| self.ackd(o));
        let ghost f = self.flight_spec();
        proof {
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            assert((byteq::queue::MAX_QUEUE as nat) / (FLOOR as nat) + MAX_FLUSH < TORN) by (compute);
            self.buf.lemma_wf();
            assert(self.sent_end - self.acked_base <= self.buf@.len());
            vstd::arithmetic::div_mod::lemma_div_is_ordered((self.sent_end - self.acked_base) as int, byteq::queue::MAX_QUEUE as int, FLOOR as int);
            lemma_reset_pieces(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end, g);
            if left == 0 && !torn && self.fin_acked {
                self.lemma_idle_parts();
            }
        }
        AfterReset::begin(left, torn, Ghost(f), Ghost(g), Ghost(ended), Ghost(self.sent_end))
    }

    /// `on_data_acked` of a reset part: the last of its data, with the end, ends it. O(1).
    fn cut_acked(&mut self, off: u64, len: u64, fin: bool)
        requires
            old(self).wf(),
            old(self).state() is ResetSent,
            len > 0 ==> old(self).in_flight(off, len),
        ensures
            final(self).wf(),
            *final(self) == (SendStream {
                after: final(self).after,
                fin_acked: old(self).fin_acked || fin,
                state: final(self).state,
                reset_pending: old(self).reset_pending && !(final(self).state is ResetRecvd),
                ..*old(self)
            }),
            is_reset(final(self).state()),
            forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || off <= o < off + len),
            final(self).ended_spec() == old(self).ended_spec(),
            tx_ack_kept(*old(self), *final(self)),
            final(self).state() is ResetSent ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
    {
        if len > 0 {
            self.after.hit(off, off + len, Ghost(self.sent_end));
        }
        if fin {
            self.fin_acked = true;
        }
        if self.fin_acked && self.after.whole() {
            proof {
                self.after.lemma_whole(self.sent_end);
            }
            self.state = SendState::ResetRecvd;
            self.reset_pending = false;
        }
    }

    /// `on_data_lost` of a reset part: that piece is not sent again. O(1).
    fn cut_lost(&mut self, off: u64, len: u64)
        requires
            old(self).wf(),
            old(self).state() is ResetSent,
            len > 0 ==> old(self).in_flight(off, len),
        ensures
            final(self).wf(),
            *final(self) == (SendStream { after: final(self).after, ..*old(self) }),
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).ended_spec() == old(self).ended_spec(),
            final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
    {
        if len > 0 {
            self.after.miss(off, off + len, Ghost(self.sent_end));
        }
    }

    /// `reset`, with its cost: the old queue's buffers freed; the sets move whole.
    fn reset_w(&mut self, code: u64) -> (r: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            code <= VARINT_MAX,
        ensures
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            r.0 == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            r.0 ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (code, old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((code, old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            r.0 ==> final(self).flight_spec() == old(self).flight_spec(),
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).ended_spec() == old(self).ended_spec(),
            r.0 ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !r.0 ==> *final(self) == *old(self),
            r.1@ <= c_sfree(),
    {
        let ghost mut work: nat = 0;
        match self.state {
            SendState::Ready | SendState::Send | SendState::DataSent => {},
            _ => return (false, Ghost(work)),
        }
        proof {
            reveal(td_ok);
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.buf.lemma_wf();
            assert(self.sent_end - self.acked_base <= self.buf@.len());
            if self.sent_end == self.acked_base {
                self.lemma_empty_window();
            }
        }
        let after = self.after_reset();
        let n = self.acked.len() + self.lost.len() + self.flight.len();
        let w = self.sent_end - self.acked_base;
        let mut acked = RangeSet::new();
        let mut lost = RangeSet::new();
        let mut flight = PieceSet::new();
        core::mem::swap(&mut self.acked, &mut acked);
        core::mem::swap(&mut self.lost, &mut lost);
        core::mem::swap(&mut self.flight, &mut flight);
        // The slot is empty (`td_ok`: a part not reset holds none), so nothing is dropped here.
        self.td = TdSets { acked, lost, flight };
        self.td_w = if n == 0 {
            0
        } else {
            w
        };
        self.state = SendState::ResetSent;
        self.reset = Some((code, self.sent_end));
        self.reset_pending = true;
        // The old queue's buffer is freed here (at most one).
        self.buf = ByteQueue::new(0);
        proof {
            work = work + c_sfree();
        }
        self.peak = 0;
        self.nslots = 0;
        self.fin_lost = false;
        self.after = after;
        proof {
            self.flight@.to_set_ensures();
            assert(self.flight_spec() == old(self).flight_spec());
            vstd::arithmetic::div_mod::lemma_div_is_ordered(
                (old(self).sent_end - old(self).acked_base) as int,
                w as int,
                FLOOR as int,
            );
            assert(self.td_nodes() == old(self).ranges_held());
            reveal(td_ok);
        }
        (true, Ghost(work))
    }

    /// Retires a CRYPTO context at key discard (RFC 9001 §4.9), once: its three sets move to the teardown slot in
    /// O(1), its queue is freed, and it ends in Reset Recvd, terminal, with no RESET_STREAM owed, so nothing is sent
    /// from it again and no later `reset` meets a full slot.
    pub fn retire(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).state() is ResetRecvd || final(self).state() is DataRecvd,
            final(self).pending_reset_spec() is None,
            final(self).flight_spec() == Set::<(u64, u64)>::empty(),
            final(self).ranges_held() == 0,
            final(self).buffered_spec() == 0,
            final(self).all_written() == old(self).all_written(),
            final(self).td_nodes() == old(self).td_nodes() + old(self).ranges_held(),
            final(self).heap_bytes() <= old(self).heap_bytes(),
            r@ <= c_sfree(),
    {
        let (fresh, Ghost(c)) = self.reset_w(0);
        proof {
            if fresh {
                self.lemma_held();
            }
        }
        proof {
            self.lemma_flight_idle();
            if !is_reset(self.state) {
                // Data Recvd: everything acknowledged, nothing held.
                self.lemma_empty_window();
            }
        }
        if let SendState::ResetSent = self.state {
            self.state = SendState::ResetRecvd;
            self.reset_pending = false;
        }
        proof {
            reveal(td_ok);
        }
        Ghost(c)
    }

    /// The teardown slot holds nodes. O(1).
    pub fn has_td(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.td_nodes() > 0),
    {
        proof {
            reveal(td_ok);
        }
        self.td_w > 0
    }

    /// Frees part of the teardown slot within `budget` (`avl::pop_some`, D7(d)): at least one node while any remain.
    /// Nothing else changes, but the window, which goes to 0 with the last node.
    pub fn reap(&mut self, budget: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            crate::avl::c_pop() * 127 + 2 <= budget,
        ensures
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).same_but_td(*old(self)),
            final(self).td_nodes() <= old(self).td_nodes(),
            old(self).td_nodes() > 0 ==> final(self).td_nodes() < old(self).td_nodes(),
            final(self).td_window() <= old(self).td_window(),
            final(self).heap_bytes() <= old(self).heap_bytes(),
            r@ <= budget,
    {
        proof {
            reveal(td_ok);
        }
        let Ghost(c) = if self.td.acked.len() > 0 {
            self.td.acked.reap_some(budget)
        } else if self.td.lost.len() > 0 {
            self.td.lost.reap_some(budget)
        } else {
            self.td.flight.reap_some(budget)
        };
        if self.td.acked.len() == 0 && self.td.lost.len() == 0 && self.td.flight.len() == 0 {
            self.td_w = 0;
        }
        proof {
            reveal(td_ok);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(0, self.td_w as int, FLOOR as int);
        }
        Ghost(c)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
    //# An endpoint that receives a STOP_SENDING frame
    //# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
    //# "Send" state.
    /// The peer's STOP_SENDING with `code`: reset at once with `echo_code(code)`, in Ready, Send and
    /// Data Sent alike; with whether it was fresh, the reset's cost.
    pub fn on_stop_sending(&mut self, code: u64) -> (r: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            code <= VARINT_MAX,
        ensures
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            r.0 == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            r.0 ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (echo_code(code), old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((echo_code(code), old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            r.0 ==> final(self).flight_spec() == old(self).flight_spec(),
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).ended_spec() == old(self).ended_spec(),
            r.0 ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !r.0 ==> *final(self) == *old(self),
            // The old queue's buffers freed (`reset_w`), charged on the frame path (9b2 Task 10d).
            r.1@ <= c_sfree(),
    {
        let (fresh, Ghost(c)) = self.reset_w(if code == h3::codes::H3_REQUEST_REJECTED { h3::codes::H3_REQUEST_CANCELLED } else { code });
        (fresh, Ghost(c))
    }

    /// The peer's MAX_STREAM_DATA.
    pub fn on_max_stream_data(&mut self, max: u64)
        requires
            old(self).wf(),
        ensures
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).next_off_spec() == old(self).next_off_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).max_spec() == if max > old(self).max_spec() {
                max
            } else {
                old(self).max_spec()
            },
            final(self).flight_spec() == old(self).flight_spec(),
    {
        self.credit.on_max(max);
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
    //# A sender MUST NOT send any of these frames from a terminal state
    //# ("Data Recvd" or "Reset Recvd").
    /// The RESET_STREAM `(code, final size)` to send, if any: only in Reset Sent.
    pub fn pending_reset(&self) -> (r: Option<(u64, u64)>)
        ensures
            r == self.pending_reset_spec(),
    {
        match self.state {
            SendState::ResetSent => if self.reset_pending {
                self.reset
            } else {
                None
            },
            _ => None,
        }
    }

    /// `(pending_reset_spec() is Some, data_owed_spec(), dat_due_spec())` in O(1): the streams' pending index reads
    /// them at every entry change (ruling POLLC-R1).
    pub fn due_bits(&self) -> (r: (bool, bool, bool))
        requires
            self.wf(),
        ensures
            r.0 == (self.pending_reset_spec() is Some),
            r.1 == self.data_owed_spec(),
            r.2 == self.dat_due_spec(),
    {
        proof {
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.credit.lemma_wf();
        }
        let open = match self.state {
            SendState::DataRecvd | SendState::ResetSent | SendState::ResetRecvd => false,
            _ => true,
        };
        let rp = match self.state {
            SendState::ResetSent => self.reset_pending && self.reset.is_some(),
            _ => false,
        };
        let nl = self.lost.len();
        let na = self.acked.len();
        let owed = self.fin_written && match self.state {
            SendState::DataSent => self.fin_lost,
            _ => true,
        };
        let own = open && (nl > 0 || (owed && self.sent_end == self.written));
        let off = self.sent_end;
        let mut a = self.written - off;
        let avail = self.credit.available();
        if a > avail {
            a = avail;
        }
        let piece = if a >= FLOOR {
            true
        } else if a > 0 {
            let e = if a < self.written - off || (off + a == self.written && self.fin_written) || off + a
                <= self.flush_to {
                off + a
            } else if off < self.flush_to {
                self.flush_to
            } else {
                off
            };
            e > off && (self.nslots as usize) < MAX_FLUSH
        } else {
            false
        };
        let dat = open && nl == 0 && na < MAX_SEND_RANGES as u64 && nl < MAX_SEND_RANGES as u64 - na && piece;
        (rp, own, dat)
    }

    /// The pending RESET_STREAM was sent.
    pub fn commit_reset(&mut self)
        requires
            old(self).wf(),
        ensures
            tx_data_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).claim_reset() matches Some(x) ==> old(self).pending_reset_spec() == Some(x) || old(self).claim_reset() == Some(x),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).next_off_spec() == old(self).next_off_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() is None,
            final(self).flight_spec() == old(self).flight_spec(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
    {
        self.reset_pending = false;
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# The content of a RESET_STREAM frame MUST NOT change when it is sent
    //# again.
    /// The frame carrying our RESET_STREAM was lost: send it again, unchanged (§13.3).
    pub fn on_reset_lost(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).state() is ResetSent ==> final(self).claim_reset() is None,
            final(self).claim_reset() is Some ==> final(self).state() is ResetRecvd || final(self).state() is ResetSent,
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).next_off_spec() == old(self).next_off_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == if old(self).state() is ResetSent {
                old(self).reset_spec()
            } else {
                old(self).pending_reset_spec()
            },
            final(self).flight_spec() == old(self).flight_spec(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
    {
        if let SendState::ResetSent = self.state {
            self.reset_pending = true;
        }
    }

    /// The RESET_STREAM was acknowledged.
    pub fn on_reset_acked(&mut self)
        requires
            old(self).wf(),
        ensures
            old(self).state() is ResetSent || *final(self) == *old(self),
            cuts_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).state() == if old(self).state() is ResetSent {
                SendState::ResetRecvd
            } else {
                old(self).state()
            },
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() is None
                || final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == old(self).flight_spec(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
    {
        if let SendState::ResetSent = self.state {
            self.state = SendState::ResetRecvd;
            self.reset_pending = false;
        }
    }

    /// Closes the open slots ending at or below `b` (D10 (c)): at most `MAX_FLUSH`, the rest shifted down.
    fn close_slots(&mut self, b: u64) -> (r: (usize, Ghost<nat>))
        requires
            old(self).nslots <= MAX_FLUSH,
            disjoint(old(self).open_slots()),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream { slots: final(self).slots, nslots: final(self).nslots, ..*old(self) }),
            r.0 <= old(self).nslots,
            final(self).nslots == old(self).nslots - r.0,
            final(self).open_slots() == old(self).open_slots().skip(r.0 as int),
            forall|k: int| 0 <= k < r.0 ==> #[trigger] old(self).open_slots()[k].1 <= b,
            forall|k: int| r.0 <= k < old(self).nslots ==> #[trigger] old(self).open_slots()[k].1 > b,
            r.1@ <= 2 * MAX_FLUSH + 1,
    {
        let ghost mut work: nat = 1;
        let ghost sp = self.open_slots();
        let ghost s0 = self.slots@;
        let n = self.nslots as usize;
        let mut c: usize = 0;
        while c < n && self.slots[c].1 <= b
            invariant
                c <= n,
                n == self.nslots,
                n <= MAX_FLUSH,
                self.slots@ == s0,
                sp == s0.subrange(0, n as int),
                forall|k: int| 0 <= k < c ==> #[trigger] sp[k].1 <= b,
                work == 1 + c,
            decreases n - c,
        {
            c = c + 1;
            proof {
                work = work + 1;
            }
        }
        proof {
            if c < n {
                assert(sp[c as int].1 > b);
                assert forall|k: int| c <= k < n implies #[trigger] sp[k].1 > b by {
                    if k > c {
                        assert(sp[c as int].1 <= sp[k].0);
                        assert(sp[k].0 < sp[k].1);
                    }
                }
            }
        }
        let mut i: usize = 0;
        while i + c < n
            invariant
                i + c <= n,
                n <= MAX_FLUSH,
                self.slots@.len() == MAX_FLUSH,
                forall|k: int| 0 <= k < i ==> #[trigger] self.slots@[k] == s0[k + c],
                forall|k: int| i <= k < MAX_FLUSH ==> #[trigger] self.slots@[k] == s0[k],
                work <= 1 + c + i,
            decreases n - c - i,
        {
            let v = self.slots[i + c];
            self.slots[i] = v;
            i = i + 1;
            proof {
                work = work + 1;
            }
        }
        self.nslots = (n - c) as u8;
        proof {
            assert(self.open_slots() =~= sp.skip(c as int));
        }
        (c, Ghost(work))
    }

    /// Drops the acknowledged prefix `[acked_base, b)`, the first acked range, from the set and the queue at once (no
    /// byte copied), and closes the slots it passes.
    fn drop_prefix(&mut self, b: u64) -> (r: Ghost<nat>)
        requires
            old(self).core(),
            !is_reset(old(self).state),
            old(self).acked.wf(),
            old(self).lost.wf(),
            old(self).flight.wf(),
            old(self).nslots <= MAX_FLUSH,
            old(self).flush_to <= old(self).written,
            !is_reset(old(self).state) ==> old(self).buf@.len() == old(self).written - old(self).acked_base,
            parts(
                old(self).acked@,
                old(self).lost@,
                old(self).flight@,
                old(self).open_slots(),
                old(self).acked_base,
                old(self).sent_end,
            ),
            old(self).acked@.contains((old(self).acked_base, b)),
            forall|p: (u64, u64)|
                #[trigger] old(self).acked@.contains(p) && p != (old(self).acked_base, b) ==> p.0 > old(
                    self,
                ).acked_base,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).core(),
            final(self).sets_ok(),
            final(self).flush_to <= final(self).written,
            final(self).buf@.len() == final(self).written - final(self).acked_base,
            *final(self) == (SendStream {
                buf: final(self).buf,
                peak: final(self).peak,
                acked: final(self).acked,
                acked_base: final(self).acked_base,
                slots: final(self).slots,
                nslots: final(self).nslots,
                ..*old(self)
            }),
            final(self).acked_base == b,
            final(self).acked_base > old(self).acked_base,
            final(self).buf@.len() <= old(self).buf@.len(),
            final(self).peak <= old(self).peak,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).acked.ht() <= old(self).acked.ht() + 1,
            r@ <= c_rs() * (old(self).acked.ht() + 1) + 2 * MAX_FLUSH + 3,
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        let ab = self.acked_base;
        proof {
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), ab, s0.sent_end);
            s0.acked.lemma_wf();
            let j = choose|j: int| 0 <= j < s0.acked@.len() && s0.acked@[j] == (ab, b);
            assert(ab < b <= s0.sent_end);
            self.buf.lemma_wf();
        }
        let Ghost(c1) = self.acked.remove_range(ab, b);
        let ghost aw = self.all_written@;
        let Ghost(c2) = self.buf.drop_front((b - ab) as usize);
        proof {
            work = work + c1 + c2;
            self.buf.lemma_wf();
        }
        // A drained queue frees its buffer (one free); the next write makes it anew.
        if self.buf.len() == 0 {
            self.buf = ByteQueue::new(0);
            self.peak = 0;
            proof {
                work = work + 1;
            }
        }
        self.acked_base = b;
        let (_closed, Ghost(c3)) = self.close_slots(b);
        proof {
            work = work + c3;
            assert(self.buf@ =~= aw.subrange(b as int, self.written as int));
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            lemma_skip_in(s0.open_slots(), _closed as int);
            lemma_drop(
                s0.acked@,
                self.acked@,
                s0.lost@,
                s0.flight@,
                s0.open_slots(),
                self.open_slots(),
                ab,
                b,
                s0.sent_end,
                _closed as int,
            );
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), b, self.sent_end);
            assert forall|o: nat| #[trigger] self.ackd(o) == s0.ackd(o) by {
                if ab <= o < b {
                    let j = choose|j: int| 0 <= j < s0.acked@.len() && s0.acked@[j] == (ab, b);
                    assert(inr(s0.acked@[j], o));
                }
            }
        }
        Ghost(work)
    }

    /// The piece `[off, off + len)`, and the FIN if `fin`, was acknowledged.
    pub fn on_data_acked(&mut self, off: u64, len: u64, fin: bool)
        requires
            old(self).wf(),
            // D10 (b): conn hands back the edges of a piece it sent; checked past the Send/Data Sent gate.
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || !(old(self).state() is ResetRecvd) && off <= o < off + len),
            final(self).fin_acked_spec() ==> old(self).fin_acked_spec() || fin,
            final(self).fin_acked_spec() == (old(self).fin_acked_spec() || fin && (old(self).state() is DataSent || old(self).state() is ResetSent)),
            final(self).ended_spec() == old(self).ended_spec(),
            tx_ack_kept(*old(self), *final(self)),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            old(self).state() is DataRecvd ==> final(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out(),
            cuts_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == if final(self).state() is ResetRecvd { None } else { old(self).pending_reset_spec() },
            final(self).acked_base_spec() >= old(self).acked_base_spec(),
            old(self).state() is DataSent ==> (final(self).state() is DataRecvd <==> (
                final(self).acked_base_spec() == final(self).all_written().len()
                && final(self).fin_acked_spec())),
            old(self).state() is ResetSent ==> is_reset(final(self).state()),
            !(old(self).state() is DataSent || old(self).state() is ResetSent) ==> final(self).state() == old(self).state(),
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
    {
        let Ghost(c) = self.on_data_acked_w(off, len, fin);
        proof {
            assert(c <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH);
        }
    }

    /// `on_data_acked`, with its cost: the piece found and removed, merged with at most two neighbours, the prefix
    /// dropped and at most `MAX_FLUSH` slots closed; independent of `len` and of the number of ranges (D10 (e)).
    fn on_data_acked_w(&mut self, off: u64, len: u64, fin: bool) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || !(old(self).state() is ResetRecvd) && off <= o < off + len),
            final(self).fin_acked_spec() ==> old(self).fin_acked_spec() || fin,
            final(self).fin_acked_spec() == (old(self).fin_acked_spec() || fin && (old(self).state() is DataSent || old(self).state() is ResetSent)),
            final(self).ended_spec() == old(self).ended_spec(),
            tx_ack_kept(*old(self), *final(self)),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            old(self).state() is DataRecvd ==> final(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out(),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == if final(self).state() is ResetRecvd { None } else { old(self).pending_reset_spec() },
            final(self).acked_base_spec() >= old(self).acked_base_spec(),
            old(self).state() is DataSent ==> (final(self).state() is DataRecvd <==> (
                final(self).acked_base_spec() == final(self).all_written().len()
                && final(self).fin_acked_spec())),
            old(self).state() is ResetSent ==> is_reset(final(self).state()),
            !(old(self).state() is DataSent || old(self).state() is ResetSent) ==> final(self).state() == old(self).state(),
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            r@ <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        match self.state {
            SendState::Send | SendState::DataSent => {},
            SendState::ResetSent => {
                self.cut_acked(off, len, fin);
                return Ghost(work);
            },
            _ => {
                proof {
                    s0.lemma_flight_idle();
                    s0.lemma_in_flight(off, len);
                }
                return Ghost(work);
            },
        }
        if len > 0 {
            // The piece is in flight (the requires): `take` finds it, so no miss branch.
            let (_hit, Ghost(c)) = self.ack_piece(off, off + len);
            proof {
                work = work + c;
                assert(_hit);
            }
        }
        let ghost s1 = *self;
        proof {
            assert(cuts_kept(s0, s1));
        }
        if fin {
            if let SendState::DataSent = self.state {
                self.fin_acked = true;
                self.fin_lost = false;
            }
        }
        if let SendState::DataSent = self.state {
            if self.acked_base == self.written && self.fin_acked {
                self.state = SendState::DataRecvd;
            }
        }
        proof {
            assert(self.shorts() == s1.shorts());
            assert forall|o: nat| #[trigger] self.ackd(o) == (s0.ackd(o) || off <= o < off + len) by {
                assert(self.ackd(o) == s1.ackd(o));
            }
        }
        Ghost(work)
    }

    /// The piece `[off, end)`, if it is one in flight, leaves flight and joins `acked`; a merged range that starts at
    /// `acked_base` is dropped at once (split from `on_data_acked_w` for the rlimit).
    fn ack_piece(&mut self, off: u64, end: u64) -> (r: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).state is Send || old(self).state is DataSent,
            off < end <= VARINT_MAX,
        ensures
            r.0 ==> forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || off <= o < end),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).core(),
            final(self).sets_ok(),
            final(self).flush_to <= final(self).written,
            final(self).buf@.len() == final(self).written - final(self).acked_base,
            *final(self) == (SendStream {
                buf: final(self).buf,
                peak: final(self).peak,
                acked: final(self).acked,
                flight: final(self).flight,
                acked_base: final(self).acked_base,
                slots: final(self).slots,
                nslots: final(self).nslots,
                ..*old(self)
            }),
            final(self).acked_base >= old(self).acked_base,
            final(self).buf@.len() <= old(self).buf@.len(),
            final(self).peak <= old(self).peak,
            final(self).ranges_held() <= old(self).ranges_held(),
            old(self).flight@.contains((off, end)) ==> final(self).flight_spec() == old(self).flight_spec().remove(
                (off, end),
            ),
            !old(self).flight@.contains((off, end)) ==> final(self).flight_spec() == old(self).flight_spec()
                && final(self).ranges_held() == old(self).ranges_held() && final(self).acked_base
                == old(self).acked_base,
            r.0 == old(self).flight@.contains((off, end)),
            r.1@ <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
    {
        let ghost mut work: nat = 0;
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10 && crate::avl::c_free() == 1);
            assert(s0.flight.ht() <= s0.ht() && s0.acked.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
            self.flight.lemma_wf();
            self.acked.lemma_wf();
            self.lost.lemma_wf();
        }
        let (hit, Ghost(c1)) = self.flight.take_piece(off, end);
        proof {
            work = work + c1;
        }
        if !hit {
            proof {
                self.flight@.to_set_ensures();
                s0.flight@.to_set_ensures();
                assert(self.flight_spec() =~= s0.flight_spec());
            }
            return (false, Ghost(work));
        }
        proof {
            lemma_piece_free(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, off, end);
        }
        let ((am, bm), Ghost(c2)) = self.acked.add(off, end);
        proof {
            work = work + c2;
            lemma_ack(
                s0.acked@,
                self.acked@,
                s0.lost@,
                s0.flight@,
                self.flight@,
                s0.open_slots(),
                s0.acked_base,
                s0.sent_end,
                off,
                end,
                am,
                bm,
            );
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().remove((off, end)));
        }
        if am == self.acked_base {
            let Ghost(c3) = self.drop_prefix(bm);
            proof {
                work = work + c3;
            }
        } else {
            proof {
                self.acked.lemma_wf();
                self.flight.lemma_wf();
                lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
            }
        }
        (true, Ghost(work))
    }

    /// The piece `[off, off + len)`, and the FIN if `fin`, was lost: queue it again.
    pub fn on_data_lost(&mut self, off: u64, len: u64, fin: bool)
        requires
            old(self).wf(),
            // D10 (b): conn hands back the edges of a piece it sent; checked past the Send/Data Sent gate.
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
        ensures
            fin ==> !final(self).end_out(),
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).acked_base_spec() == old(self).acked_base_spec(),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
    {
        let Ghost(c) = self.on_data_lost_w(off, len, fin);
        proof {
            assert(c <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH);
        }
    }

    /// `on_data_lost`, with its cost: the piece found and removed, merged into `lost` with at most two neighbours.
    fn on_data_lost_w(&mut self, off: u64, len: u64, fin: bool) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
        ensures
            tx_data_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            fin ==> !final(self).end_out(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).acked_base_spec() == old(self).acked_base_spec(),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            r@ <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
    {
        let ghost mut work: nat = 0;
        match self.state {
            SendState::Send | SendState::DataSent => {},
            SendState::ResetSent => {
                self.cut_lost(off, len);
                return Ghost(work);
            },
            _ => {
                proof {
                    self.lemma_flight_idle();
                    self.lemma_in_flight(off, len);
                }
                return Ghost(work);
            },
        }
        if len > 0 {
            let ghost s0 = *self;
            proof {
                assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10 && crate::avl::c_free() == 1);
                assert(s0.flight.ht() <= s0.ht() && s0.acked.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
                self.flight.lemma_wf();
                self.lost.lemma_wf();
                self.acked.lemma_wf();
            }
            // The piece is in flight (the requires): `take` finds it, so no miss branch.
            let (_hit, Ghost(c1)) = self.flight.take_piece(off, off + len);
            proof {
                work = work + c1;
                assert(_hit);
            }
            proof {
                lemma_piece_free(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, off, (
                off + len) as u64);
            }
            let ((_am, _bm), Ghost(c2)) = self.lost.add(off, off + len);
            proof {
                work = work + c2;
                lemma_lose(
                    s0.acked@,
                    s0.lost@,
                    self.lost@,
                    s0.flight@,
                    self.flight@,
                    s0.open_slots(),
                    s0.acked_base,
                    s0.sent_end,
                    off,
                    (off + len) as u64,
                    _am,
                    _bm,
                );
                self.lost.lemma_wf();
                self.flight.lemma_wf();
                lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
                self.flight@.to_set_ensures();
                s0.flight@.to_set_ensures();
                assert(self.flight_spec() =~= s0.flight_spec().remove((off, (off + len) as u64)));
            }
        }
        if fin && !self.fin_acked {
            if let SendState::DataSent = self.state {
                self.fin_lost = true;
            }
        }
        Ghost(work)
    }
}

// ---- The budget forms (FD-7, T17-template.md): each `NAME_b` is `NAME` with its ghost cost replaced by ticks on
// `bud`; the old fns above stay for the callers that have not converted.

/// The data bytes of a polled chunk: what `poll_data_b` copies and charges (0 for none or a lone FIN).
pub open spec fn chunk_len(r: Option<Chunk>) -> nat {
    match r {
        Some(c) => c@.data.len(),
        None => 0,
    }
}

/// The bytes `poll_data_b` asks of the allocator: the chunk's data and two nodes of the ranges, or none without a chunk.
pub open spec fn chunk_ask(r: Option<Chunk>) -> nat {
    match r {
        Some(c) => c@.data.len() + 2 * node_bytes::<u64>(),
        None => 0,
    }
}

impl SendStream {
    pub fn write_b(&mut self, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            old(self).buffered_spec() + data@.len() <= old(self).cap_spec(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).cap_spec() + 1,
        ensures
            tx_claims_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).ranges_held() == old(self).ranges_held(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            r is Err <==> (!(old(self).state() is Ready || old(self).state() is Send)
                || old(self).fin_written_spec() || old(self).all_written().len() + data@.len()
                > VARINT_MAX),
            // Rule 5: a sending part past its final size (RFC 9000 §4.5) or its last offset (§19.8) takes no write.
            r is Err ==> allowed_stream_write_err(true, crate::streams::write_ok(*old(self), data@.len())),
            r is Err ==> *final(self) == *old(self),
            r is Ok ==> final(self).buffered_spec() == old(self).buffered_spec() + data@.len(),
            r is Ok ==> final(self).peak_spec() == if old(self).peak_spec() > 0 || data@.len() > 0 {
                old(self).cap_spec()
            } else {
                0
            },
            r is Ok ==> final(self).held_spec() == old(self).held_after(data@.len() as nat),
            final(self).cap_spec() == old(self).cap_spec(),
            r is Ok ==> {
                &&& final(self).all_written() == old(self).all_written() + data@
                &&& final(self).fin_written_spec() == fin
                &&& final(self).state() == old(self).state()
                &&& final(self).sent_end_spec() == old(self).sent_end_spec()
                &&& final(self).max_spec() == old(self).max_spec()
                &&& final(self).reset_spec() == old(self).reset_spec()
            },
            final(self).flight_spec() == old(self).flight_spec(),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).cap_spec() + 1,
            final(bud).asked() <= old(bud).asked() + 2 * old(self).cap_spec(),
    {
        let open = match self.state {
            SendState::Ready | SendState::Send => true,
            _ => false,
        };
        if !open || self.fin_written || data.len() as u64 > VARINT_MAX - self.written {
            return Err(());
        }
        let ghost aw = self.all_written@;
        proof {
            self.buf.lemma_wf();
        }
        if data.len() > 0 && self.peak == 0 {
            let ghost v0 = self.buf@;
            // The queue's allocation: `2·cap` zero-filled bytes and the allocation (ruling R8), charged here.
            tick(Tracked(bud), 2 * self.cap as u64 + 1);
            proof {
                Budget::ask(bud, 2 * self.cap as nat);
            }
            self.buf = ByteQueue::new(self.cap);
            self.peak = self.cap as u64;
            assert(self.buf@ =~= v0);
        }
        // It fits (the requires); 2 per byte.
        let Ghost(w) = self.buf.push_slice_b(data, Tracked(bud));
        proof {
            assert(w == 2 * data@.len());
        }
        self.written = self.written + data.len() as u64;
        self.all_written = Ghost(aw + data@);
        self.fin_written = fin;
        proof {
            assert(self.buf@ =~= self.all_written@.subrange(
                self.acked_base as int,
                self.written as int,
            ));
        }
        Ok(())
    }

    pub fn poll_data_b(&mut self, max_len: u64, conn_avail: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            old(self).ended_spec() || (r matches Some(c) && c@.fin) ==> final(self).ended_spec(),
            tx_reset_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            // ruling POLLC-R1: an owed range or FIN, or new bytes with `FLOOR` bytes of connection credit, goes out
            // given room for it.
            (max_len >= 2 * FLOOR || max_len >= old(self).want_spec()) && (old(self).data_owed_spec() || (
            old(self).dat_goes(conn_avail))) ==> r is Some,
            no_data(old(self).state()) ==> r is None,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            r matches Some(c) && c@.off >= old(self).sent_end_spec() && c@.data.len() > 0
                ==> old(self).range_count() < MAX_SEND_RANGES,
            r matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r is None || r->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + chunk_len(r),
            final(bud).asked() <= old(bud).asked() + chunk_ask(r),
    {
        self.poll_data_w_b(max_len, conn_avail, Tracked(bud))
    }

    fn poll_data_w_b(&mut self, max_len: u64, conn_avail: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            old(self).ended_spec() || (r matches Some(c) && c@.fin) ==> final(self).ended_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            // ruling POLLC-R1: an owed range or FIN, or new bytes with `FLOOR` bytes of connection credit, goes out
            // given room for it.
            (max_len >= 2 * FLOOR || max_len >= old(self).want_spec()) && (old(self).data_owed_spec() || (
            old(self).dat_goes(conn_avail))) ==> r is Some,
            no_data(old(self).state()) ==> r is None,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            r matches Some(c) && c@.off >= old(self).sent_end_spec() && c@.data.len() > 0
                ==> old(self).range_count() < MAX_SEND_RANGES,
            r matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r is None || r->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + chunk_len(r),
            final(bud).asked() <= old(bud).asked() + chunk_ask(r),
    {
        match self.state {
            SendState::DataRecvd | SendState::ResetSent | SendState::ResetRecvd => return None,
            _ => {},
        }
        proof {
            assert(c_ss1() == 400 && c_ss2() == 10);
            self.acked.lemma_wf();
            self.lost.lemma_wf();
        }
        if self.lost.len() > 0 {
            self.retransmit_b(max_len, Tracked(bud))
        } else {
            // The new-data gate (3d D4), a throttle only: a lone FIN still goes.
            let new_ok = self.acked.len() < MAX_SEND_RANGES as u64 && self.lost.len() < MAX_SEND_RANGES as u64
                - self.acked.len();
            self.send_new_b(max_len, conn_avail, new_ok, Tracked(bud))
        }
    }

    fn retransmit_b(&mut self, max_len: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            old(self).lost@.len() > 0,
            !no_data(old(self).state),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + max_len,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            old(self).ended_spec() || (r matches Some(c) && c@.fin) ==> final(self).ended_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, 0),
            final(self).buffered_spec() == old(self).buffered_spec(),
            final(self).held_spec() == old(self).held_spec(),
            r matches Some(c) ==> c@.off < old(self).sent_end_spec(),
            r matches Some(c) ==> c@.data.len() > 0,
            r matches Some(c) ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            ),
            r matches Some(c) ==> !old(self).flight_spec().contains((c@.off, (c@.off + c@.data.len()) as u64)),
            final(self).flush_point() == old(self).flush_point(),
            ({
                let (s, e) = old(self).lost@[0];
                &&& r is None ==> e - s > max_len && (e - s < 2 * FLOOR || max_len < FLOOR)
                &&& r matches Some(c) ==> c@.data.len() == e - s || (c@.data.len() >= FLOOR && e - s
                    - c@.data.len() >= FLOOR)
            }),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + chunk_len(r),
            final(bud).asked() <= old(bud).asked() + chunk_ask(r),
    {
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400);
            assert(s0.flight.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.acked.lemma_wf();
        }
        let lf = self.lost.first_b(Tracked(bud));
        let (s, e) = match lf {
            Some(p) => p,
            None => return None,
        };
        let k = match resend_len(e - s, max_len) {
            Some(k) => k,
            None => return None,
        };
        let end = s + k;
        let ghost aw = self.all_written@;
        let ghost ab = self.acked_base;
        proof {
            assert(s0.lost@[0] == (s, e));
            assert(s < e);
            lemma_piece_space(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), ab, s0.sent_end, end);
        }
        let data = slice_to_vec(
            slice_subrange(
                self.buf.as_slice(),
                (s - self.acked_base) as usize,
                (end - self.acked_base) as usize,
            ),
        );
        proof {
            assert(data@ =~= aw.subrange(s as int, end as int));
        }
        tick(Tracked(bud), k);
        proof {
            Budget::ask(bud, k as nat);
        }
        self.resend_piece_b(k, Tracked(bud));
        let fin = end == self.written && self.fin_written;
        if fin {
            self.fin_lost = false;
            self.state = SendState::DataSent;
        }
        Some(Chunk { off: s, data, fin, new_bytes: 0 })
    }

    fn resend_piece_b(&mut self, k: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_reset(old(self).state),
            old(self).lost@.len() > 0,
            0 < k <= old(self).lost@[0].1 - old(self).lost@[0].0,
            k == old(self).lost@[0].1 - old(self).lost@[0].0 || (k >= FLOOR && old(self).lost@[0].1 - old(
                self,
            ).lost@[0].0 - k >= FLOOR),
            old(bud).n() >= c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(
                self,
            ).flight.ht() + 1),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream { lost: final(self).lost, flight: final(self).flight, ..*old(self) }),
            final(self).sets_ok(),
            final(self).flight_spec() == old(self).flight_spec().insert(
                (old(self).lost@[0].0, (old(self).lost@[0].0 + k) as u64),
            ),
            !old(self).flight_spec().contains((old(self).lost@[0].0, (old(self).lost@[0].0 + k) as u64)),
            old(bud).n() - final(bud).n() <= c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(self).lost.ht() + 1) + c_rs() * (old(
                self,
            ).flight.ht() + 1),
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<u64>(),
    {
        let ghost s0 = *self;
        proof {
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.acked.lemma_wf();
        }
        let lf = self.lost.first_b(Tracked(bud));
        let s = match lf {
            Some(p) => p.0,
            None => return,
        };
        proof {
            lemma_piece_space(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, (s
                + k) as u64);
            lemma_fresh(s0.flight@, s, (s + k) as u64);
        }
        self.lost.take_first_b(k, Tracked(bud));
        self.flight.insert_piece_b(s, s + k, Tracked(bud));
        proof {
            lemma_resend(s0.acked@, s0.lost@, self.lost@, s0.flight@, self.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, k);
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), s0.acked_base, s0.sent_end);
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().insert((s, (s + k) as u64)));
        }
    }

    fn send_new_b(&mut self, max_len: u64, conn_avail: u64, new_ok: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            old(self).lost@.len() == 0,
            !no_data(old(self).state),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + max_len,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out() || (r matches Some(c) && c@.fin),
            cuts_by(*old(self), *final(self), of_chunk(r)),
            no_data(final(self).state()) ==> no_data(old(self).state()),
            is_reset(final(self).state()) == is_reset(old(self).state()),
            old(self).state() is DataSent || (r matches Some(c) && c@.fin) ==> final(self).state() is DataSent,
            old(self).ended_spec() || (r matches Some(c) && c@.fin) ==> final(self).ended_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).wf(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            old(self).fin_owed() && old(self).sent_end == old(self).written ==> r is Some,
            new_ok == old(self).new_ok_spec() && old(self).dat_goes(conn_avail) && (max_len >= FLOOR
                || max_len >= old(self).written - old(self).sent_end) ==> r is Some,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> chunk_ok(*old(self), *final(self), c@, max_len, conn_avail),
            final(self).buffered_spec() == old(self).buffered_spec(),
            final(self).held_spec() == old(self).held_spec(),
            r matches Some(c) && c@.data.len() > 0 ==> new_ok,
            r matches Some(c) ==> (c@.data.len() > 0 ==> final(self).flight_spec() == old(self).flight_spec().insert(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            (r is None || r->0@.data.len() == 0) ==> final(self).flight_spec() == old(self).flight_spec(),
            r matches Some(c) ==> (c@.data.len() > 0 ==> !old(self).flight_spec().contains(
                (c@.off, (c@.off + c@.data.len()) as u64),
            )),
            final(self).flush_point() == old(self).flush_point(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH + chunk_len(r),
            final(bud).asked() <= old(bud).asked() + chunk_ask(r),
    {
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10);
            assert(s0.flight.ht() <= s0.ht());
            self.credit.lemma_wf();
        }
        let off = self.sent_end;
        proof {
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, off);
            lemma_covers_in(s0.acked@, s0.acked_base, off);
            assert(!s0.ackd(off as nat));
        }
        let (len, short) = self.new_len(max_len, conn_avail, new_ok);
        let end = off + len;
        let owed = self.fin_written && match self.state {
            SendState::DataSent => self.fin_lost,
            _ => true,
        };
        let fin = end == self.written && owed;
        if len == 0 && !fin {
            return None;
        }
        let ghost aw = self.all_written@;
        let ghost old_state = self.state;
        let data = slice_to_vec(
            slice_subrange(
                self.buf.as_slice(),
                (off - self.acked_base) as usize,
                (end - self.acked_base) as usize,
            ),
        );
        proof {
            assert(data@ =~= aw.subrange(off as int, end as int));
        }
        proof {
            Budget::ask(bud, len as nat);
        }
        if len > 0 {
            tick(Tracked(bud), len);
            self.push_piece_b(end, short, Tracked(bud));
        }
        let ghost s1 = *self;
        if fin {
            self.fin_lost = false;
            self.state = SendState::DataSent;
        } else {
            self.state = SendState::Send;
        }
        proof {
            assert(self.shorts() == s1.shorts());
            assert(cuts_by(s0, *self, Some(SpecChunk { off, data: data@, fin, new_bytes: len })));
            self.credit.lemma_wf();
            if old_state is Ready && fin {
                assert(send_edge(SendState::Ready, SendState::Send) && send_edge(
                    SendState::Send,
                    SendState::DataSent,
                ));
            }
        }
        Some(Chunk { off, data, fin, new_bytes: len })
    }

    fn push_piece_b(&mut self, end: u64, short: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !no_data(old(self).state),
            old(self).sent_end < end <= old(self).written,
            end - old(self).sent_end <= old(self).credit.available_spec(),
            end - old(self).sent_end >= FLOOR || (short && old(self).nslots < MAX_FLUSH),
            old(bud).n() >= c_rs() * (old(self).flight.ht() + 1),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream {
                flight: final(self).flight,
                slots: final(self).slots,
                nslots: final(self).nslots,
                credit: final(self).credit,
                sent_end: end,
                ..*old(self)
            }),
            final(self).sets_ok(),
            final(self).credit.wf(),
            final(self).credit.used_spec() == end,
            final(self).credit.max_spec() == old(self).credit.max_spec(),
            final(self).flight_spec() == old(self).flight_spec().insert((old(self).sent_end, end)),
            !old(self).flight_spec().contains((old(self).sent_end, end)),
            forall|q: (u64, u64)| #[trigger] final(self).shorts().contains(q) ==> old(self).shorts().contains(q) || q == (old(self).sent_end, end)
                && end - old(self).sent_end < FLOOR,
            old(bud).n() - final(bud).n() <= c_rs() * (old(self).flight.ht() + 1),
            final(bud).asked() <= old(bud).asked() + node_bytes::<u64>(),
    {
        let ghost s0 = *self;
        let off = self.sent_end;
        proof {
            self.flight.lemma_wf();
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.credit.lemma_wf();
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, off);
            lemma_fresh(s0.flight@, off, end);
        }
        self.flight.insert_piece_b(off, end, Tracked(bud));
        let ghost sp0 = s0.open_slots();
        if short && end - off < FLOOR {
            self.slots[self.nslots as usize] = (off, end);
            self.nslots = self.nslots + 1;
        }
        self.credit.consume(end - off);
        self.sent_end = end;
        proof {
            let sp = self.open_slots();
            assert(sp =~= sp0.push((off, end)) || sp =~= sp0);
            assert(sp != sp0 ==> sp =~= sp0.push((off, end)));
            assert forall|q: (u64, u64)| #[trigger] self.shorts().contains(q) implies s0.shorts().contains(q) || q == (off, end) && end - off < FLOOR by {
                let i = choose|i: int| 0 <= i < sp.len() && sp[i] == q;
                assert(i < sp0.len() ==> sp0[i] == q);
            }
            lemma_new_piece(s0.acked@, s0.lost@, s0.flight@, self.flight@, sp0, sp, s0.acked_base, off, end);
            self.flight.lemma_wf();
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, sp, self.acked_base, end);
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().insert((off, end)));
        }
    }

    pub fn next_off_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(bud).n() >= c_rs() * (self.ht() + 1),
        ensures
            r == self.next_off_spec(),
            r matches Some(o) ==> o <= self.all_written().len(),
            old(bud).n() - final(bud).n() <= c_rs() * (self.ht() + 1),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            assert(c_rs() == 100);
            assert(self.lost.ht() <= self.ht());
        }
        match self.state {
            SendState::DataRecvd | SendState::ResetSent | SendState::ResetRecvd => return None,
            _ => {},
        }
        let lf = self.lost.first_b(Tracked(bud));
        proof {
            if self.lost@.len() > 0 {
                lemma_parts_end(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
                assert(self.lost@[0].0 < self.sent_end);
            }
        }
        if let Some((s, _)) = lf {
            return Some(s);
        }
        let owed = self.fin_written && match self.state {
            SendState::DataSent => self.fin_lost,
            _ => true,
        };
        if self.sent_end < self.written || owed {
            Some(self.sent_end)
        } else {
            None
        }
    }

    pub fn want_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(bud).n() >= c_rs() * (self.ht() + 1),
        ensures
            r == self.want_spec(),
            old(bud).n() - final(bud).n() <= c_rs() * (self.ht() + 1),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            assert(c_rs() == 100);
            assert(self.lost.ht() <= self.ht());
        }
        let lf = self.lost.first_b(Tracked(bud));
        proof {
            self.lost.lemma_wf();
        }
        match lf {
            Some((s, e)) => e - s,
            None => self.written - self.sent_end,
        }
    }

    pub fn reset_b(&mut self, code: u64, Tracked(bud): Tracked<&mut Budget>) -> (fresh: bool)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree(),
        ensures
            tx_claims_kept(*old(self), *final(self)),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            fresh == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            fresh ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (code, old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((code, old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            fresh ==> final(self).flight_spec() == old(self).flight_spec(),
            // The move: the sets to the slot, the window charged no more than the reservation it leaves.
            fresh ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !fresh ==> *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_sfree(),
            final(bud).asked() <= old(bud).asked(),
    {
        self.reset_w_b(code, Tracked(bud))
    }

    fn reset_w_b(&mut self, code: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree(),
        ensures
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            r == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            r ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (code, old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((code, old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            r ==> final(self).flight_spec() == old(self).flight_spec(),
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).ended_spec() == old(self).ended_spec(),
            r ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !r ==> *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_sfree(),
            final(bud).asked() <= old(bud).asked(),
    {
        match self.state {
            SendState::Ready | SendState::Send | SendState::DataSent => {},
            _ => return false,
        }
        proof {
            reveal(td_ok);
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            self.buf.lemma_wf();
            assert(self.sent_end - self.acked_base <= self.buf@.len());
            if self.sent_end == self.acked_base {
                self.lemma_empty_window();
            }
        }
        let after = self.after_reset();
        let n = self.acked.len() + self.lost.len() + self.flight.len();
        let w = self.sent_end - self.acked_base;
        let mut acked = RangeSet::new();
        let mut lost = RangeSet::new();
        let mut flight = PieceSet::new();
        core::mem::swap(&mut self.acked, &mut acked);
        core::mem::swap(&mut self.lost, &mut lost);
        core::mem::swap(&mut self.flight, &mut flight);
        // The slot is empty (`td_ok`: a part not reset holds none), so nothing is dropped here.
        self.td = TdSets { acked, lost, flight };
        self.td_w = if n == 0 {
            0
        } else {
            w
        };
        self.state = SendState::ResetSent;
        self.reset = Some((code, self.sent_end));
        self.reset_pending = true;
        // The old queue's buffer is freed here (at most one).
        self.buf = ByteQueue::new(0);
        proof {
            assert(c_sfree() == 2);
        }
        tick(Tracked(bud), 2);
        self.peak = 0;
        self.nslots = 0;
        self.fin_lost = false;
        self.after = after;
        proof {
            self.flight@.to_set_ensures();
            assert(self.flight_spec() == old(self).flight_spec());
            vstd::arithmetic::div_mod::lemma_div_is_ordered(
                (old(self).sent_end - old(self).acked_base) as int,
                w as int,
                FLOOR as int,
            );
            assert(self.td_nodes() == old(self).ranges_held());
            reveal(td_ok);
        }
        true
    }

    pub fn retire_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_sfree(),
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).all_written() == old(self).all_written(),
            final(self).wf(),
            final(self).state() is ResetRecvd || final(self).state() is DataRecvd,
            final(self).pending_reset_spec() is None,
            final(self).flight_spec() == Set::<(u64, u64)>::empty(),
            forall|o: nat| #[trigger] final(self).ackd(o) ==> old(self).ackd(o),
            final(self).ranges_held() == 0,
            final(self).buffered_spec() == 0,
            final(self).all_written() == old(self).all_written(),
            final(self).td_nodes() == old(self).td_nodes() + old(self).ranges_held(),
            final(self).heap_bytes() <= old(self).heap_bytes(),
            old(bud).n() - final(bud).n() <= c_sfree(),
            final(bud).asked() <= old(bud).asked(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
    {
        let fresh = self.reset_w_b(0, Tracked(bud));
        proof {
            if fresh {
                self.lemma_held();
            }
        }
        proof {
            self.lemma_flight_idle();
            if !is_reset(self.state) {
                // Data Recvd: everything acknowledged, nothing held.
                self.lemma_empty_window();
            }
        }
        let ghost mid = *self;
        if let SendState::ResetSent = self.state {
            self.state = SendState::ResetRecvd;
            self.reset_pending = false;
        }
        proof {
            assert forall|o: nat| #[trigger] self.ackd(o) implies old(self).ackd(o) by {
                assert(mid.ackd(o));
            }
            reveal(td_ok);
        }
    }

    pub fn reap_b(&mut self, budget: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            crate::avl::c_pop() * 127 + 2 <= budget,
            old(bud).n() >= budget,
        ensures
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).same_but_td(*old(self)),
            final(self).td_nodes() <= old(self).td_nodes(),
            old(self).td_nodes() > 0 ==> final(self).td_nodes() < old(self).td_nodes(),
            final(self).td_window() <= old(self).td_window(),
            final(self).heap_bytes() <= old(self).heap_bytes(),
            old(bud).n() - final(bud).n() <= budget,
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            reveal(td_ok);
        }
        if self.td.acked.len() > 0 {
            self.td.acked.reap_some_b(budget, Tracked(bud));
        } else if self.td.lost.len() > 0 {
            self.td.lost.reap_some_b(budget, Tracked(bud));
        } else {
            self.td.flight.reap_some_b(budget, Tracked(bud));
        }
        if self.td.acked.len() == 0 && self.td.lost.len() == 0 && self.td.flight.len() == 0 {
            self.td_w = 0;
        }
        proof {
            reveal(td_ok);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(0, self.td_w as int, FLOOR as int);
        }
    }

    pub fn on_stop_sending_b(&mut self, code: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree(),
        ensures
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            r == (old(self).state() is Ready || old(self).state() is Send
                || old(self).state() is DataSent),
            r ==> final(self).state() is ResetSent && final(self).reset_spec() == Some(
                (echo_code(code), old(self).sent_end_spec()),
            ) && final(self).pending_reset_spec() == Some((echo_code(code), old(self).sent_end_spec()))
                && final(self).buffered_spec() == 0,
            r ==> final(self).flight_spec() == old(self).flight_spec(),
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            final(self).fin_acked_spec() == old(self).fin_acked_spec(),
            final(self).ended_spec() == old(self).ended_spec(),
            r ==> final(self).ranges_held() == 0 && final(self).td_nodes() == old(self).ranges_held()
                && old(self).td_nodes() == 0 && final(self).td_window() <= old(self).peak_spec()
                && final(self).held_spec() == 0,
            !r ==> *final(self) == *old(self),
            // The old queue's buffers freed (`reset_w`), charged on the frame path (9b2 Task 10d).
            old(bud).n() - final(bud).n() <= c_sfree(),
            final(bud).asked() <= old(bud).asked(),
    {
        self.reset_w_b(if code == h3::codes::H3_REQUEST_REJECTED { h3::codes::H3_REQUEST_CANCELLED } else { code }, Tracked(bud))
    }

    fn close_slots_b(&mut self, b: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
        requires
            old(self).nslots <= MAX_FLUSH,
            disjoint(old(self).open_slots()),
            old(bud).n() >= 2 * MAX_FLUSH + 1,
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            *final(self) == (SendStream { slots: final(self).slots, nslots: final(self).nslots, ..*old(self) }),
            r <= old(self).nslots,
            final(self).nslots == old(self).nslots - r,
            final(self).open_slots() == old(self).open_slots().skip(r as int),
            forall|k: int| 0 <= k < r ==> #[trigger] old(self).open_slots()[k].1 <= b,
            forall|k: int| r <= k < old(self).nslots ==> #[trigger] old(self).open_slots()[k].1 > b,
            old(bud).n() - final(bud).n() <= 2 * MAX_FLUSH + 1,
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost b0 = bud.n();
        tick(Tracked(bud), 1);
        let ghost sp = self.open_slots();
        let ghost s0 = self.slots@;
        let n = self.nslots as usize;
        let mut c: usize = 0;
        while c < n && self.slots[c].1 <= b
            invariant
                bud.asked() <= old(bud).asked(),
                c <= n,
                n == self.nslots,
                n <= MAX_FLUSH,
                self.slots@ == s0,
                sp == s0.subrange(0, n as int),
                forall|k: int| 0 <= k < c ==> #[trigger] sp[k].1 <= b,
                b0 >= 2 * MAX_FLUSH + 1,
                b0 - bud.n() == 1 + c,
            decreases n - c,
        {
            c = c + 1;
            tick(Tracked(bud), 1);
        }
        proof {
            if c < n {
                assert(sp[c as int].1 > b);
                assert forall|k: int| c <= k < n implies #[trigger] sp[k].1 > b by {
                    if k > c {
                        assert(sp[c as int].1 <= sp[k].0);
                        assert(sp[k].0 < sp[k].1);
                    }
                }
            }
        }
        let mut i: usize = 0;
        while i + c < n
            invariant
                bud.asked() <= old(bud).asked(),
                i + c <= n,
                n <= MAX_FLUSH,
                self.slots@.len() == MAX_FLUSH,
                forall|k: int| 0 <= k < i ==> #[trigger] self.slots@[k] == s0[k + c],
                forall|k: int| i <= k < MAX_FLUSH ==> #[trigger] self.slots@[k] == s0[k],
                b0 >= 2 * MAX_FLUSH + 1,
                b0 - bud.n() == 1 + c + i,
            decreases n - c - i,
        {
            tick(Tracked(bud), 1);
            let v = self.slots[i + c];
            self.slots[i] = v;
            i = i + 1;
        }
        self.nslots = (n - c) as u8;
        proof {
            assert(self.open_slots() =~= sp.skip(c as int));
        }
        c
    }

    fn drop_prefix_b(&mut self, b: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).core(),
            !is_reset(old(self).state),
            old(self).acked.wf(),
            old(self).lost.wf(),
            old(self).flight.wf(),
            old(self).nslots <= MAX_FLUSH,
            old(self).flush_to <= old(self).written,
            !is_reset(old(self).state) ==> old(self).buf@.len() == old(self).written - old(self).acked_base,
            parts(
                old(self).acked@,
                old(self).lost@,
                old(self).flight@,
                old(self).open_slots(),
                old(self).acked_base,
                old(self).sent_end,
            ),
            old(self).acked@.contains((old(self).acked_base, b)),
            forall|p: (u64, u64)|
                #[trigger] old(self).acked@.contains(p) && p != (old(self).acked_base, b) ==> p.0 > old(
                    self,
                ).acked_base,
            old(bud).n() >= c_rs() * (old(self).acked.ht() + 1) + 2 * MAX_FLUSH + 3,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == old(self).ackd(o),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).core(),
            final(self).sets_ok(),
            final(self).flush_to <= final(self).written,
            final(self).buf@.len() == final(self).written - final(self).acked_base,
            *final(self) == (SendStream {
                buf: final(self).buf,
                peak: final(self).peak,
                acked: final(self).acked,
                acked_base: final(self).acked_base,
                slots: final(self).slots,
                nslots: final(self).nslots,
                ..*old(self)
            }),
            final(self).acked_base == b,
            final(self).acked_base > old(self).acked_base,
            final(self).buf@.len() <= old(self).buf@.len(),
            final(self).peak <= old(self).peak,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).acked.ht() <= old(self).acked.ht() + 1,
            old(bud).n() - final(bud).n() <= c_rs() * (old(self).acked.ht() + 1) + 2 * MAX_FLUSH + 3,
            final(bud).asked() <= old(bud).asked() + node_bytes::<u64>(),
    {
        let ghost s0 = *self;
        let ab = self.acked_base;
        proof {
            lemma_parts_end(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), ab, s0.sent_end);
            s0.acked.lemma_wf();
            let j = choose|j: int| 0 <= j < s0.acked@.len() && s0.acked@[j] == (ab, b);
            assert(ab < b <= s0.sent_end);
            self.buf.lemma_wf();
            assert(c_rs() == 100);
        }
        self.acked.remove_range_b(ab, b, Tracked(bud));
        let ghost aw = self.all_written@;
        let Ghost(_c2) = self.buf.drop_front_b((b - ab) as usize, Tracked(bud));
        proof {
            self.buf.lemma_wf();
        }
        // A drained queue frees its buffer (one free); the next write makes it anew.
        if self.buf.len() == 0 {
            self.buf = ByteQueue::new(0);
            self.peak = 0;
            tick(Tracked(bud), 1);
        }
        self.acked_base = b;
        let _closed = self.close_slots_b(b, Tracked(bud));
        proof {
            assert(self.buf@ =~= aw.subrange(b as int, self.written as int));
            self.acked.lemma_wf();
            self.lost.lemma_wf();
            self.flight.lemma_wf();
            lemma_skip_in(s0.open_slots(), _closed as int);
            lemma_drop(
                s0.acked@,
                self.acked@,
                s0.lost@,
                s0.flight@,
                s0.open_slots(),
                self.open_slots(),
                ab,
                b,
                s0.sent_end,
                _closed as int,
            );
            lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), b, self.sent_end);
            assert forall|o: nat| #[trigger] self.ackd(o) == s0.ackd(o) by {
                if ab <= o < b {
                    let j = choose|j: int| 0 <= j < s0.acked@.len() && s0.acked@[j] == (ab, b);
                    assert(inr(s0.acked@[j], o));
                }
            }
        }
    }

    pub fn on_data_acked_b(&mut self, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            // D10 (b): conn hands back the edges of a piece it sent; checked past the Send/Data Sent gate.
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || !(old(self).state() is ResetRecvd) && off <= o < off + len),
            final(self).fin_acked_spec() ==> old(self).fin_acked_spec() || fin,
            final(self).fin_acked_spec() == (old(self).fin_acked_spec() || fin && (old(self).state() is DataSent || old(self).state() is ResetSent)),
            final(self).ended_spec() == old(self).ended_spec(),
            tx_ack_kept(*old(self), *final(self)),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            old(self).state() is DataRecvd ==> final(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out(),
            cuts_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == if final(self).state() is ResetRecvd { None } else { old(self).pending_reset_spec() },
            final(self).acked_base_spec() >= old(self).acked_base_spec(),
            old(self).state() is DataSent ==> (final(self).state() is DataRecvd <==> (
                final(self).acked_base_spec() == final(self).all_written().len()
                && final(self).fin_acked_spec())),
            old(self).state() is ResetSent ==> is_reset(final(self).state()),
            !(old(self).state() is DataSent || old(self).state() is ResetSent) ==> final(self).state() == old(self).state(),
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
            final(bud).asked() <= old(bud).asked() + 3 * node_bytes::<u64>(),
    {
        self.on_data_acked_w_b(off, len, fin, Tracked(bud));
    }

    fn on_data_acked_w_b(&mut self, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
        ensures
            forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || !(old(self).state() is ResetRecvd) && off <= o < off + len),
            final(self).fin_acked_spec() ==> old(self).fin_acked_spec() || fin,
            final(self).fin_acked_spec() == (old(self).fin_acked_spec() || fin && (old(self).state() is DataSent || old(self).state() is ResetSent)),
            final(self).ended_spec() == old(self).ended_spec(),
            tx_ack_kept(*old(self), *final(self)),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            old(self).state() is DataRecvd ==> final(self).fin_acked_spec(),
            final(self).end_out() ==> old(self).end_out(),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            send_step_ok(old(self).state(), final(self).state()),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == if final(self).state() is ResetRecvd { None } else { old(self).pending_reset_spec() },
            final(self).acked_base_spec() >= old(self).acked_base_spec(),
            old(self).state() is DataSent ==> (final(self).state() is DataRecvd <==> (
                final(self).acked_base_spec() == final(self).all_written().len()
                && final(self).fin_acked_spec())),
            old(self).state() is ResetSent ==> is_reset(final(self).state()),
            !(old(self).state() is DataSent || old(self).state() is ResetSent) ==> final(self).state() == old(self).state(),
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
            final(bud).asked() <= old(bud).asked() + 3 * node_bytes::<u64>(),
    {
        let ghost s0 = *self;
        match self.state {
            SendState::Send | SendState::DataSent => {},
            SendState::ResetSent => {
                self.cut_acked(off, len, fin);
                return;
            },
            _ => {
                proof {
                    s0.lemma_flight_idle();
                    s0.lemma_in_flight(off, len);
                }
                return;
            },
        }
        if len > 0 {
            // The piece is in flight (the requires): `take` finds it, so no miss branch.
            let _hit = self.ack_piece_b(off, off + len, Tracked(bud));
            proof {
                assert(_hit);
            }
        }
        let ghost s1 = *self;
        proof {
            assert(cuts_kept(s0, s1));
        }
        if fin {
            if let SendState::DataSent = self.state {
                self.fin_acked = true;
                self.fin_lost = false;
            }
        }
        if let SendState::DataSent = self.state {
            if self.acked_base == self.written && self.fin_acked {
                self.state = SendState::DataRecvd;
            }
        }
        proof {
            assert(self.shorts() == s1.shorts());
            assert forall|o: nat| #[trigger] self.ackd(o) == (s0.ackd(o) || off <= o < off + len) by {
                assert(self.ackd(o) == s1.ackd(o));
            }
        }
    }

    fn ack_piece_b(&mut self, off: u64, end: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            old(self).state is Send || old(self).state is DataSent,
            off < end <= VARINT_MAX,
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
        ensures
            r ==> forall|o: nat| #[trigger] final(self).ackd(o) == (old(self).ackd(o) || off <= o < end),
            cuts_kept(*old(self), *final(self)),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).core(),
            final(self).sets_ok(),
            final(self).flush_to <= final(self).written,
            final(self).buf@.len() == final(self).written - final(self).acked_base,
            *final(self) == (SendStream {
                buf: final(self).buf,
                peak: final(self).peak,
                acked: final(self).acked,
                flight: final(self).flight,
                acked_base: final(self).acked_base,
                slots: final(self).slots,
                nslots: final(self).nslots,
                ..*old(self)
            }),
            final(self).acked_base >= old(self).acked_base,
            final(self).buf@.len() <= old(self).buf@.len(),
            final(self).peak <= old(self).peak,
            final(self).ranges_held() <= old(self).ranges_held(),
            old(self).flight@.contains((off, end)) ==> final(self).flight_spec() == old(self).flight_spec().remove(
                (off, end),
            ),
            !old(self).flight@.contains((off, end)) ==> final(self).flight_spec() == old(self).flight_spec()
                && final(self).ranges_held() == old(self).ranges_held() && final(self).acked_base
                == old(self).acked_base,
            r == old(self).flight@.contains((off, end)),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
            final(bud).asked() <= old(bud).asked() + 3 * node_bytes::<u64>(),
    {
        let ghost s0 = *self;
        proof {
            assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10 && crate::avl::c_free() == 1);
            assert(s0.flight.ht() <= s0.ht() && s0.acked.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
            self.flight.lemma_wf();
            self.acked.lemma_wf();
            self.lost.lemma_wf();
        }
        let hit = self.flight.take_piece_b(off, end, Tracked(bud));
        if !hit {
            proof {
                self.flight@.to_set_ensures();
                s0.flight@.to_set_ensures();
                assert(self.flight_spec() =~= s0.flight_spec());
            }
            return false;
        }
        proof {
            lemma_piece_free(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, off, end);
        }
        let (am, bm) = self.acked.add_b(off, end, Tracked(bud));
        proof {
            lemma_ack(
                s0.acked@,
                self.acked@,
                s0.lost@,
                s0.flight@,
                self.flight@,
                s0.open_slots(),
                s0.acked_base,
                s0.sent_end,
                off,
                end,
                am,
                bm,
            );
            self.flight@.to_set_ensures();
            s0.flight@.to_set_ensures();
            assert(self.flight_spec() =~= s0.flight_spec().remove((off, end)));
        }
        if am == self.acked_base {
            self.drop_prefix_b(bm, Tracked(bud));
        } else {
            proof {
                self.acked.lemma_wf();
                self.flight.lemma_wf();
                lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
            }
        }
        true
    }

    pub fn on_data_lost_b(&mut self, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            // D10 (b): conn hands back the edges of a piece it sent; checked past the Send/Data Sent gate.
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
        ensures
            fin ==> !final(self).end_out(),
            tx_claims_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td_nodes() == old(self).td_nodes(),
            final(self).td_window() == old(self).td_window(),
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).acked_base_spec() == old(self).acked_base_spec(),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<u64>(),
    {
        self.on_data_lost_w_b(off, len, fin, Tracked(bud));
    }

    fn on_data_lost_w_b(&mut self, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).state() is ResetRecvd) && len > 0 ==> old(self).in_flight(off, len),
            old(bud).n() >= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
        ensures
            tx_data_kept(*old(self), *final(self)),
            old(self).flushed() ==> final(self).flushed(),
            fin ==> !final(self).end_out(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).td == old(self).td,
            final(self).td_w == old(self).td_w,
            final(self).ranges_held() <= old(self).ranges_held(),
            final(self).wf(),
            final(self).buffered_spec() <= old(self).buffered_spec(),
            final(self).held_spec() <= old(self).held_spec(),
            final(self).state() == old(self).state(),
            final(self).all_written() == old(self).all_written(),
            final(self).fin_written_spec() == old(self).fin_written_spec(),
            final(self).sent_end_spec() == old(self).sent_end_spec(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).reset_spec() == old(self).reset_spec(),
            final(self).pending_reset_spec() == old(self).pending_reset_spec(),
            final(self).acked_base_spec() == old(self).acked_base_spec(),
            !(final(self).state() is ResetRecvd) ==> final(self).flight_spec() == if len > 0 {
                old(self).flight_spec().remove((off, (off + len) as u64))
            } else {
                old(self).flight_spec()
            },
            (old(self).state() is DataRecvd || old(self).state() is ResetRecvd || old(self).state() is Ready)
                ==> *final(self) == *old(self),
            final(self).flush_point() == old(self).flush_point(),
            len > 0 && !old(self).in_flight(off, len) ==> final(self).ranges_held() == old(self).ranges_held() && final(self).state() == old(self).state()
                && final(self).acked_base_spec() == old(self).acked_base_spec(),
            old(bud).n() - final(bud).n() <= c_ss1() * (old(self).ht() + 1) + c_ss2() * MAX_FLUSH,
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<u64>(),
    {
        match self.state {
            SendState::Send | SendState::DataSent => {},
            SendState::ResetSent => {
                self.cut_lost(off, len);
                return;
            },
            _ => {
                proof {
                    self.lemma_flight_idle();
                    self.lemma_in_flight(off, len);
                }
                return;
            },
        }
        if len > 0 {
            let ghost s0 = *self;
            proof {
                assert(c_rs() == 100 && c_ss1() == 400 && c_ss2() == 10 && crate::avl::c_free() == 1);
                assert(s0.flight.ht() <= s0.ht() && s0.acked.ht() <= s0.ht() && s0.lost.ht() <= s0.ht());
                self.flight.lemma_wf();
                self.lost.lemma_wf();
                self.acked.lemma_wf();
            }
            // The piece is in flight (the requires): `take` finds it, so no miss branch.
            let _hit = self.flight.take_piece_b(off, off + len, Tracked(bud));
            proof {
                assert(_hit);
            }
            proof {
                lemma_piece_free(s0.acked@, s0.lost@, s0.flight@, s0.open_slots(), s0.acked_base, s0.sent_end, off, (
                off + len) as u64);
            }
            let (_am, _bm) = self.lost.add_b(off, off + len, Tracked(bud));
            proof {
                lemma_lose(
                    s0.acked@,
                    s0.lost@,
                    self.lost@,
                    s0.flight@,
                    self.flight@,
                    s0.open_slots(),
                    s0.acked_base,
                    s0.sent_end,
                    off,
                    (off + len) as u64,
                    _am,
                    _bm,
                );
                self.lost.lemma_wf();
                self.flight.lemma_wf();
                lemma_parts_bound(self.acked@, self.lost@, self.flight@, self.open_slots(), self.acked_base, self.sent_end);
                self.flight@.to_set_ensures();
                s0.flight@.to_set_ensures();
                assert(self.flight_spec() =~= s0.flight_spec().remove((off, (off + len) as u64)));
            }
        }
        if fin && !self.fin_acked {
            if let SendState::DataSent = self.state {
                self.fin_lost = true;
            }
        }
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl SendStream {
    /// Test support: the send queue's allocated capacity.
    #[doc(hidden)]
    pub fn buf_capacity(&self) -> usize {
        self.buf.allocated()
    }

    /// Test support: the acked and lost ranges and the pieces in flight.
    #[doc(hidden)]
    pub fn range_sets(&self) -> (Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>) {
        (self.acked.to_vec(), self.lost.to_vec(), self.flight.to_vec())
    }
}
