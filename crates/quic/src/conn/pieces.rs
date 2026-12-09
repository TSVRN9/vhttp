//! Pieces in flight (D10 (b)).

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

/// Per space, the pieces polled and not yet recorded, or taken with their record and not yet reported: empty between
/// pub calls (`settled`), so it is ghost and bounded by one call (D10 (b); not `polled`, P8's ghost).
pub ghost struct PendPieces {
    pub i: Multiset<PieceKey>,
    pub h: Multiset<PieceKey>,
    pub o: Multiset<PieceKey>,
}

pub open spec fn pend_empty() -> PendPieces {
    PendPieces { i: Multiset::empty(), h: Multiset::empty(), o: Multiset::empty() }
}

pub open spec fn pend_of(p: PendPieces, k: PacketKind) -> Multiset<PieceKey> {
    match k {
        PacketKind::Initial => p.i,
        PacketKind::Handshake => p.h,
        PacketKind::OneRtt => p.o,
    }
}

/// Every space's `pend` but `k`'s as in `p0`.
pub open spec fn pend_kept_but(p0: PendPieces, p1: PendPieces, k: PacketKind) -> bool {
    &&& !(k is Initial) ==> p1.i == p0.i
    &&& !(k is Handshake) ==> p1.h == p0.h
    &&& !(k is OneRtt) ==> p1.o == p0.o
}

/// `a` and `b` together (`Multiset::add`, named apart from the byteq cost fns the cost gate matches by `.add(`).
pub open spec fn msum(a: Multiset<PieceKey>, b: Multiset<PieceKey>) -> Multiset<PieceKey> {
    a.add(b)
}

pub open spec fn pend_with(p: PendPieces, k: PacketKind, m: Multiset<PieceKey>) -> PendPieces {
    match k {
        PacketKind::Initial => PendPieces { i: m, ..p },
        PacketKind::Handshake => PendPieces { h: m, ..p },
        PacketKind::OneRtt => PendPieces { o: m, ..p },
    }
}

/// `p` and `x` together, per space: `pend` and the pieces the budgeted chain's recovery holds (QC-6a1, D15). Opaque:
/// `lemma_padd` gives its algebra.
#[verifier::opaque]
pub open spec fn padd(p: PendPieces, x: PendPieces) -> PendPieces {
    PendPieces { i: msum(p.i, x.i), h: msum(p.h, x.h), o: msum(p.o, x.o) }
}

/// Space `k` of `padd`, and `pend_with` through it.
pub proof fn lemma_padd(p: PendPieces, x: PendPieces, k: PacketKind, m: Multiset<PieceKey>)
    ensures
        pend_of(padd(p, x), k) == msum(pend_of(p, k), pend_of(x, k)),
        padd(pend_with(p, k, m), x) == pend_with(padd(p, x), k, msum(m, pend_of(x, k))),
        padd(p, pend_empty()) == p,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(padd);
    assert(msum(p.i, Multiset::empty()) =~= p.i);
    assert(msum(p.h, Multiset::empty()) =~= p.h);
    assert(msum(p.o, Multiset::empty()) =~= p.o);
}

/// QC6-CUT5: a send recorded on `rs` moves `pend`'s pieces of space `k` (all it holds) to `rs`'s space `k`.
pub proof fn lemma_sent_pend(r0: RecSpaces, r1: RecSpaces, p0: PendPieces, k: PacketKind)
    requires
        pend_kept_but(pend_empty(), p0, k),
        r1.pieces(k) == msum(r0.pieces(k), pend_of(p0, k)),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] r1.pieces(j) == r0.pieces(j),
    ensures
        padd(pend_empty(), rs_pend_of(Some(r1))) == padd(p0, rs_pend_of(Some(r0))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(padd);
    reveal(rs_pend_of);
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => {
            assert(r1.pieces(h) == r0.pieces(h));
            assert(r1.pieces(o) == r0.pieces(o));
        },
        PacketKind::Handshake => {
            assert(r1.pieces(i) == r0.pieces(i));
            assert(r1.pieces(o) == r0.pieces(o));
        },
        PacketKind::OneRtt => {
            assert(r1.pieces(i) == r0.pieces(i));
            assert(r1.pieces(h) == r0.pieces(h));
        },
    }
    assert(msum(Multiset::empty(), r1.pieces(i)) =~= msum(p0.i, r0.pieces(i)));
    assert(msum(Multiset::empty(), r1.pieces(h)) =~= msum(p0.h, r0.pieces(h)));
    assert(msum(Multiset::empty(), r1.pieces(o)) =~= msum(p0.o, r0.pieces(o)));
}

/// The pieces the budgeted chain's recovery holds, per space (QC-6a1, D15): its stores' and its live batches'. Not
/// gated by the spaces' liveness (QC-6a2, ruling QC6A1-R3 (a)): a discard replaces the space's context, whose empty
/// flight `pieces_ok` then matches only if the discard emptied the space here too (`RecSpaces::discard_b`), so a
/// forgotten one fails the proof. Opaque: the connection's fns that leave `rs` alone carry it by congruence.
#[verifier::opaque]
pub open spec fn rs_pend_of(rs: Option<RecSpaces>) -> PendPieces {
    match rs {
        None => pend_empty(),
        Some(r) => PendPieces {
            i: r.pieces(PacketKind::Initial),
            h: r.pieces(PacketKind::Handshake),
            o: r.pieces(PacketKind::OneRtt),
        },
    }
}

/// `r1` is `r0` with space `k` discarded (`RecSpaces::discard_b`): space `k` holds no piece, the others' as before.
pub open spec fn rs_dropped(r0: Option<RecSpaces>, r1: Option<RecSpaces>, k: PacketKind) -> bool {
    match (r0, r1) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            &&& b.pieces(k) == Multiset::<PieceKey>::empty()
            &&& forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] b.pieces(k2) == a.pieces(k2)
        },
        _ => false,
    }
}

/// The pieces of every record's frames, counted.
#[verifier::opaque]
pub open spec fn rec_pieces(rs: Seq<SentPacket>) -> Multiset<PieceKey>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Multiset::empty()
    } else {
        rec_pieces(rs.drop_last()).add(frame_pieces(rs.last()@.frames))
    }
}

/// A CRYPTO space: its pieces, counted, are exactly `f`; no STREAM or out-of-range piece.
pub open spec fn crypto_exact(m: Multiset<PieceKey>, f: Set<(u64, u64)>) -> bool {
    &&& forall|p: (u64, u64)| p != bad_piece() ==> #[trigger] m.count((None, p)) == ind(f, p)
    &&& forall|k: Option<u64>, p: (u64, u64)| k is Some || p == bad_piece() ==> #[trigger] m.count((k, p)) == 0
}

/// 1-RTT: per stream not reset, its pieces, counted, are exactly its flight; none out of range; before the peer's
/// transport parameters, no streams and no STREAM piece.
pub open spec fn stream_exact(m: Multiset<PieceKey>, st: Option<TxView>, no_peer_tp: bool) -> bool {
    &&& forall|k: Option<u64>| #[trigger] m.count((k, bad_piece())) == 0
    &&& st matches Some(v) ==> forall|id: u64, p: (u64, u64)|
        !v(id).0 && p != bad_piece() ==> #[trigger] m.count((Some(id), p)) == ind(v(id).1, p)
    &&& no_peer_tp ==> st is None && forall|id: u64, p: (u64, u64)| #[trigger] m.count((Some(id), p)) == 0
}

pub open spec fn tx_view_of(s: Option<Streams>) -> Option<TxView> {
    match s {
        Some(s) => Some(s.tx_view()),
        None => None,
    }
}

/// D10 (b): the records' pieces plus `pend`, per space, are the pieces in flight, each once (spec D10 (b);
/// re-review F1, F3). Over views, so a fn that leaves them equal keeps it with no lemma.
#[verifier::opaque]
pub open spec fn pieces_ok(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    no_peer_tp: bool,
    pend: PendPieces,
) -> bool {
    &&& crypto_exact(rec_pieces(ri).add(pend.i), fi)
    &&& crypto_exact(rec_pieces(rh).add(pend.h), fh)
    &&& stream_exact(rec_pieces(r1).add(pend.o), st, no_peer_tp)
}

/// The records of space `k` among the three.
pub open spec fn recs_of(ri: Seq<SentPacket>, rh: Seq<SentPacket>, r1: Seq<SentPacket>, k: PacketKind) -> Seq<
    SentPacket,
> {
    match k {
        PacketKind::Initial => ri,
        PacketKind::Handshake => rh,
        PacketKind::OneRtt => r1,
    }
}

/// The piece of a CRYPTO frame with data, sent in space `k` (Initial or Handshake).
pub open spec fn crypto_piece_of(f: SpecFrame) -> Option<(u64, u64)> {
    match f {
        SpecFrame::Crypto { offset, data } => if data.len() > 0 {
            Some((offset, (offset + data.len()) as u64))
        } else {
            None
        },
        _ => None,
    }
}

/// A new connection: no records, no flight, no streams, nothing pending.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_init()
    ensures
        pieces_ok(
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Set::empty(),
            Set::empty(),
            None,
            true,
            pend_empty(),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()).add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
}

/// In the poll window, space `k`'s `pend` grew from `m0` to `m1` by exactly the pieces the frames grew by.
pub open spec fn tracks(sf0: Seq<SpecFrame>, sf1: Seq<SpecFrame>, m0: Multiset<PieceKey>, m1: Multiset<PieceKey>) -> bool {
    frame_pieces(sf1).add(m0) == frame_pieces(sf0).add(m1)
}

/// The frames a record keeps (`record_frames`): the retransmittable ones, in order.
pub open spec fn retained(sf: Seq<SpecFrame>) -> Seq<SpecFrame>
    decreases sf.len(),
{
    if sf.len() == 0 {
        sf
    } else if retransmittable(sf.last()) {
        retained(sf.drop_last()).push(sf.last())
    } else {
        retained(sf.drop_last())
    }
}

/// One frame appended in the poll window: `pend` gains its piece, if it has one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tracks_push(sf: Seq<SpecFrame>, g: SpecFrame, m0: Multiset<PieceKey>)
    ensures
        tracks(sf, sf.push(g), m0, m0.add(ms_of(piece_of(g)))),
        piece_of(g) is None ==> m0.add(ms_of(piece_of(g))) == m0,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_push(sf, g);
    assert(frame_pieces(sf.push(g)).add(m0) =~= frame_pieces(sf).add(m0.add(ms_of(piece_of(g)))));
    assert(m0.add(Multiset::<PieceKey>::empty()) =~= m0);
}

/// Frames appended in the poll window (`poll_frames`): `pend` gains their pieces.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tracks_append(sf: Seq<SpecFrame>, new: Seq<SpecFrame>, m0: Multiset<PieceKey>)
    ensures
        tracks(sf, sf + new, m0, m0.add(frame_pieces(new))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_add(sf, new);
    assert(frame_pieces(sf + new).add(m0) =~= frame_pieces(sf).add(m0.add(frame_pieces(new))));
}

/// The report loop's step: `pend` is the pieces of frames `j..` and `rest`; frame `j`'s piece is in it, and
/// leaving it leaves frames `j + 1..` and `rest`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pend_step(sf: Seq<SpecFrame>, j: int, rest: Multiset<PieceKey>)
    requires
        0 <= j < sf.len(),
    ensures
        piece_of(sf[j]) matches Some(key) ==> frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).count(key) > 0,
        frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).sub(ms_of(piece_of(sf[j]))) == frame_pieces(
            sf.subrange(j + 1, sf.len() as int),
        ).add(rest),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_from(sf, j);
    assert(frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).sub(ms_of(piece_of(sf[j]))) =~= frame_pieces(
        sf.subrange(j + 1, sf.len() as int),
    ).add(rest));
}

/// The record loop's step: `pend` is `base` and the pieces of records `i..`; record `i`'s frames, then the rest.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pend_rec_step(rs: Seq<SentPacket>, i: int, base: Multiset<PieceKey>)
    requires
        0 <= i < rs.len(),
    ensures
        base.add(rec_pieces(rs.subrange(i, rs.len() as int))) == frame_pieces(rs[i]@.frames).add(
            base.add(rec_pieces(rs.subrange(i + 1, rs.len() as int))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_rec_pieces_from(rs, i);
    assert(base.add(rec_pieces(rs.subrange(i, rs.len() as int))) =~= frame_pieces(rs[i]@.frames).add(
        base.add(rec_pieces(rs.subrange(i + 1, rs.len() as int))),
    ));
}

/// The loops' ends: nothing left but `base`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pend_end(sf: Seq<SpecFrame>, rs: Seq<SentPacket>, base: Multiset<PieceKey>)
    ensures
        frame_pieces(sf.subrange(sf.len() as int, sf.len() as int)).add(base) == base,
        base.add(rec_pieces(rs.subrange(rs.len() as int, rs.len() as int))) == base,
        rec_pieces(rs) == rec_pieces(rs).add(rec_pieces(Seq::<SentPacket>::empty())),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(frame_pieces);
    reveal(rec_pieces);
    assert(sf.subrange(sf.len() as int, sf.len() as int) =~= Seq::<SpecFrame>::empty());
    assert(rs.subrange(rs.len() as int, rs.len() as int) =~= Seq::<SentPacket>::empty());
    assert(frame_pieces(Seq::<SpecFrame>::empty()).add(base) =~= base);
    assert(base.add(rec_pieces(Seq::<SentPacket>::empty())) =~= base);
    assert(rec_pieces(rs).add(rec_pieces(Seq::<SentPacket>::empty())) =~= rec_pieces(rs));
}

/// A record of a packet whose frames' pieces are space `k`'s whole `pend`: `pieces_ok` holds after the push, and
/// nothing is pending (`commit_record`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_record(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    x: PendPieces,
    k: PacketKind,
    rec: SentPacket,
    frames: Seq<SpecFrame>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, padd(pend_with(pend_empty(), k, frame_pieces(frames)), x)),
        rec@.frames == retained(frames),
    ensures
        pieces_ok(
            if k is Initial { ri.push(rec) } else { ri },
            if k is Handshake { rh.push(rec) } else { rh },
            if k is OneRtt { r1.push(rec) } else { r1 },
            fi,
            fh,
            st,
            np,
            padd(pend_empty(), x),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let pend = padd(pend_with(pend_empty(), k, frame_pieces(frames)), x);
    lemma_retained_pieces(frames);
    lemma_padd(pend_empty(), x, k, frame_pieces(frames));
    lemma_pieces_commit(ri, rh, r1, fi, fh, st, np, pend, k, rec, pend_of(x, k));
    let q = padd(pend_empty(), x);
    assert(msum(Multiset::<PieceKey>::empty(), pend_of(x, k)) =~= pend_of(x, k));
    assert(pend_of(q, k) == pend_of(x, k));
    assert(pend_with(pend, k, pend_of(x, k)) == q) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

/// `pend` is empty but for space `k`'s; with that empty too, it is settled.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pend_settled(p: PendPieces, k: PacketKind)
    ensures
        pend_kept_but(pend_empty(), p, k) && pend_of(p, k) == Multiset::<PieceKey>::empty() ==> p == pend_empty(),
        p == pend_empty() ==> pend_kept_but(pend_empty(), p, k) && pend_of(p, k) == Multiset::<PieceKey>::empty(),
{
}

/// `p1` is `p0` but for space `k`'s.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pend_kept(p0: PendPieces, p1: PendPieces, k: PacketKind)
    requires
        pend_kept_but(p0, p1, k),
    ensures
        p1 == pend_with(p0, k, pend_of(p1, k)),
        pend_of(p1, k) == pend_of(p0, k) ==> p1 == p0,
{
}

/// A frame without a piece leaves the pieces as they were.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_push_none(sf: Seq<SpecFrame>, f: SpecFrame)
    requires
        piece_of(f) is None,
    ensures
        frame_pieces(sf.push(f)) == frame_pieces(sf),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_push(sf, f);
    assert(frame_pieces(sf).add(Multiset::<PieceKey>::empty()) =~= frame_pieces(sf));
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_tracks_trans(
    a: Seq<SpecFrame>,
    b: Seq<SpecFrame>,
    c: Seq<SpecFrame>,
    m0: Multiset<PieceKey>,
    m1: Multiset<PieceKey>,
    m2: Multiset<PieceKey>,
)
    requires
        tracks(a, b, m0, m1),
        tracks(b, c, m1, m2),
    ensures
        tracks(a, c, m0, m2),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: PieceKey| #[trigger] frame_pieces(c).add(m0).count(x) == frame_pieces(a).add(m2).count(x) by {
        assert(frame_pieces(b).add(m0).count(x) == frame_pieces(a).add(m1).count(x));
        assert(frame_pieces(c).add(m1).count(x) == frame_pieces(b).add(m2).count(x));
    }
    assert(frame_pieces(c).add(m0) =~= frame_pieces(a).add(m2));
}

/// `tracks` from a start with no pieces and an empty `pend`: `pend` is the frames' pieces.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tracks_from_empty(a: Seq<SpecFrame>, b: Seq<SpecFrame>, m1: Multiset<PieceKey>)
    requires
        tracks(a, b, Multiset::empty(), m1),
        frame_pieces(a) == Multiset::<PieceKey>::empty(),
    ensures
        m1 == frame_pieces(b),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: PieceKey| #[trigger] m1.count(x) == frame_pieces(b).count(x) by {
        assert(frame_pieces(b).add(Multiset::<PieceKey>::empty()).count(x) == frame_pieces(a).add(m1).count(x));
    }
    assert(m1 =~= frame_pieces(b));
}

/// A record's frames have the packet's pieces: the frames it drops have none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_retained_pieces(sf: Seq<SpecFrame>)
    ensures
        frame_pieces(retained(sf)) == frame_pieces(sf),
    decreases sf.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if sf.len() > 0 {
        lemma_retained_pieces(sf.drop_last());
        lemma_frame_pieces_push(sf.drop_last(), sf.last());
        assert(sf.drop_last().push(sf.last()) =~= sf);
        if retransmittable(sf.last()) {
            lemma_frame_pieces_push(retained(sf.drop_last()), sf.last());
        } else {
            assert(piece_of(sf.last()) is None);
            assert(frame_pieces(sf.drop_last()).add(Multiset::<PieceKey>::empty()) =~= frame_pieces(sf.drop_last()));
        }
    } else {
        reveal(frame_pieces);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_rec_pieces_push(rs: Seq<SentPacket>, r: SentPacket)
    ensures
        rec_pieces(rs.push(r)) == rec_pieces(rs).add(frame_pieces(r@.frames)),
{
    reveal(rec_pieces);
    assert(rs.push(r).drop_last() =~= rs);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_rec_pieces_add(a: Seq<SentPacket>, b: Seq<SentPacket>)
    ensures
        rec_pieces(a + b) == rec_pieces(a).add(rec_pieces(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(rec_pieces);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rec_pieces(a).add(rec_pieces(b)) =~= rec_pieces(a));
    } else {
        lemma_rec_pieces_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(rec_pieces(a + b) =~= rec_pieces(a).add(rec_pieces(b)));
    }
}

/// The records from `i` on: record `i`'s pieces, then the rest's.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rec_pieces_from(rs: Seq<SentPacket>, i: int)
    requires
        0 <= i < rs.len(),
    ensures
        rec_pieces(rs.subrange(i, rs.len() as int)) == frame_pieces(rs[i]@.frames).add(
            rec_pieces(rs.subrange(i + 1, rs.len() as int)),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let one = seq![rs[i]];
    lemma_rec_pieces_add(one, rs.subrange(i + 1, rs.len() as int));
    assert(one + rs.subrange(i + 1, rs.len() as int) =~= rs.subrange(i, rs.len() as int));
    lemma_rec_pieces_push(Seq::empty(), rs[i]);
    assert(Seq::<SentPacket>::empty().push(rs[i]) =~= one);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()) == Multiset::<PieceKey>::empty());
    assert(rec_pieces(one) =~= frame_pieces(rs[i]@.frames));
}

/// The frames from `j` on: frame `j`'s piece, then the rest's.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_frame_pieces_from(sf: Seq<SpecFrame>, j: int)
    requires
        0 <= j < sf.len(),
    ensures
        frame_pieces(sf.subrange(j, sf.len() as int)) == ms_of(piece_of(sf[j])).add(
            frame_pieces(sf.subrange(j + 1, sf.len() as int)),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let one = seq![sf[j]];
    lemma_frame_pieces_add(one, sf.subrange(j + 1, sf.len() as int));
    assert(one + sf.subrange(j + 1, sf.len() as int) =~= sf.subrange(j, sf.len() as int));
    lemma_frame_pieces_push(Seq::empty(), sf[j]);
    assert(Seq::<SpecFrame>::empty().push(sf[j]) =~= one);
    reveal(frame_pieces);
    assert(frame_pieces(Seq::<SpecFrame>::empty()) == Multiset::<PieceKey>::empty());
}

/// An ACK's split: the acknowledged records' pieces and the rest's are all of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rec_pieces_split(a: SpecAck, s: Seq<SentPacket>)
    ensures
        rec_pieces(s) == rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(rec_pieces);
    if s.len() == 0 {
        assert(rec_pieces(s) =~= rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))));
    } else {
        lemma_rec_pieces_split(a, s.drop_last());
        let x = acked_of(a, s.drop_last());
        let y = unacked_of(a, s.drop_last());
        if ack_contains_capped(a, s.last().pn) {
            assert(x.push(s.last()).drop_last() =~= x);
        } else {
            assert(y.push(s.last()).drop_last() =~= y);
        }
        assert(rec_pieces(s) =~= rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))));
    }
}

/// Every piece of `pend` and the records, in `k`'s space, is counted the same: `pieces_ok` carries over.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_same(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    rk: Seq<SentPacket>,
    mk: Multiset<PieceKey>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        rec_pieces(rk).add(mk) == rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k)),
    ensures
        pieces_ok(
            if k is Initial { rk } else { ri },
            if k is Handshake { rk } else { rh },
            if k is OneRtt { rk } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, mk),
        ),
{
    reveal(pieces_ok);
}

/// A record of space `k`: its pieces leave `pend` for the records (`commit_record`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_commit(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    rec: SentPacket,
    y: Multiset<PieceKey>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        pend_of(pend, k) == msum(frame_pieces(rec@.frames), y),
    ensures
        pieces_ok(
            if k is Initial { ri.push(rec) } else { ri },
            if k is Handshake { rh.push(rec) } else { rh },
            if k is OneRtt { r1.push(rec) } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, y),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let rk = recs_of(ri, rh, r1, k).push(rec);
    lemma_rec_pieces_push(recs_of(ri, rh, r1, k), rec);
    assert(rec_pieces(rk).add(y) =~= rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k)));
    lemma_pieces_same(ri, rh, r1, fi, fh, st, np, pend, k, rk, y);
}

/// Records of space `k` removed in bulk (`on_ack`, `drain_inflight`): their pieces join `pend`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_take(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    out: Seq<SentPacket>,
    rest: Seq<SentPacket>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        rec_pieces(recs_of(ri, rh, r1, k)) == rec_pieces(out).add(rec_pieces(rest)),
    ensures
        pieces_ok(
            if k is Initial { rest } else { ri },
            if k is Handshake { rest } else { rh },
            if k is OneRtt { rest } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, pend_of(pend, k).add(rec_pieces(out))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(rec_pieces(rest).add(pend_of(pend, k).add(rec_pieces(out))) =~= rec_pieces(recs_of(ri, rh, r1, k)).add(
        pend_of(pend, k),
    ));
    lemma_pieces_same(ri, rh, r1, fi, fh, st, np, pend, k, rest, pend_of(pend, k).add(rec_pieces(out)));
}

/// A CRYPTO poll in space `k`: the piece joins that context's flight and `pend`, fresh.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_poll(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    off: u64,
    len: nat,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        !(k is OneRtt),
        len > 0,
        off + len <= VARINT_MAX,
        !(if k is Initial { fi } else { fh }).contains((off, (off + len) as u64)),
    ensures
        pieces_ok(
            ri,
            rh,
            r1,
            if k is Initial { fi.insert((off, (off + len) as u64)) } else { fi },
            if k is Handshake { fh.insert((off, (off + len) as u64)) } else { fh },
            st,
            np,
            pend_with(pend, k, pend_of(pend, k).insert((None, (off, (off + len) as u64)))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let p = (off, (off + len) as u64);
    assert(p != bad_piece());
    let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
    assert(rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k).insert((None, p))) =~= m.insert((None, p)));
}

/// A STREAM poll (`Streams::poll_frames`): `new`'s pieces join `pend`, each stream's flight gains exactly them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_poll_stream(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Streams,
    s1: Streams,
    np: bool,
    pend: PendPieces,
    new: Seq<SpecFrame>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, Some(s0.tx_view()), np, pend),
        tx_gained(s0, s1, new),
        forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j),
    ensures
        pieces_ok(ri, rh, r1, fi, fh, Some(s1.tx_view()), np, PendPieces { o: pend.o.add(frame_pieces(new)), ..pend }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let m = rec_pieces(r1).add(pend.o);
    let m2 = rec_pieces(r1).add(pend.o.add(frame_pieces(new)));
    assert(m2 =~= m.add(frame_pieces(new)));
    let v0 = s0.tx_view();
    let v1 = s1.tx_view();
    assert forall|id: u64, p: (u64, u64)| !v1(id).0 && p != bad_piece() implies #[trigger] m2.count((Some(id), p))
        == ind(v1(id).1, p) by {
        assert(s1.send_reset(id) == s0.send_reset(id));
        assert(m.count((Some(id), p)) == ind(s0.tx_flight(id), p));
        assert(frame_pieces(new).count((Some(id), p)) + ind(s0.tx_flight(id), p) == ind(s1.tx_flight(id), p));
    }
    assert forall|k: Option<u64>| #[trigger] m2.count((k, bad_piece())) == 0 by {
        assert(m.count((k, bad_piece())) == 0);
        assert(frame_pieces(new).count((k, bad_piece())) == 0);
    }
}

/// Before a report of frame `f` of space `k`, which `pend` holds: what its target's `requires` need.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_held(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s: Option<Streams>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    f: SpecFrame,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, tx_view_of(s), np, pend),
        piece_of(f) matches Some(key) ==> pend_of(pend, k).count(key) > 0,
    ensures
        !(k is OneRtt) && crypto_piece_of(f) is Some ==> f->Crypto_offset + f->Crypto_data.len() <= VARINT_MAX
            && (if k is Initial { fi } else { fh }).contains(crypto_piece_of(f)->0),
        s matches Some(a) ==> piece_in_flight(a, f),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    if let Some(key) = piece_of(f) {
        let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
        assert(m.count(key) > 0);
        assert(m.count((key.0, bad_piece())) == 0);
        if let SpecFrame::Crypto { offset, data } = f {
            assert(offset + data.len() <= VARINT_MAX);
        }
        if let SpecFrame::Stream { stream_id, offset, data, .. } = f {
            assert(offset + data.len() <= VARINT_MAX);
            if let Some(a) = s {
                if !a.send_reset(stream_id) {
                    assert(k is OneRtt);
                    assert(m.count(key) == ind(a.tx_flight(stream_id), key.1));
                }
            }
        }
    }
}

/// A reported frame `f` of space `k`: it leaves `pend`; a tracked piece leaves its flight, an orphan's flight is
/// untouched (re-review F5). `fi2`/`fh2` and `s1` are the contexts and streams after the report.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_report(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Option<Streams>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    f: SpecFrame,
    fi2: Set<(u64, u64)>,
    fh2: Set<(u64, u64)>,
    s1: Option<Streams>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, tx_view_of(s0), np, pend),
        piece_of(f) matches Some(key) ==> pend_of(pend, k).count(key) > 0,
        k is Initial && crypto_piece_of(f) is Some ==> fi2 == fi.remove(crypto_piece_of(f)->0),
        !(k is Initial && crypto_piece_of(f) is Some) ==> fi2 == fi,
        k is Handshake && crypto_piece_of(f) is Some ==> fh2 == fh.remove(crypto_piece_of(f)->0),
        !(k is Handshake && crypto_piece_of(f) is Some) ==> fh2 == fh,
        (s0 is Some) == (s1 is Some),
        s0 matches Some(a) ==> tx_kept_but(a, s1->0, piece_stream(f)) && piece_removed(a, s1->0, f) && forall|j: u64|
            #[trigger] (s1->0).send_reset(j) == a.send_reset(j),
    ensures
        pieces_ok(ri, rh, r1, fi2, fh2, tx_view_of(s1), np, pend_with(pend, k, pend_of(pend, k).sub(ms_of(piece_of(f))))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let pend2 = pend_with(pend, k, pend_of(pend, k).sub(ms_of(piece_of(f))));
    let mi = rec_pieces(ri).add(pend.i);
    let mh = rec_pieces(rh).add(pend.h);
    let m1 = rec_pieces(r1).add(pend.o);
    let mi2 = rec_pieces(ri).add(pend2.i);
    let mh2 = rec_pieces(rh).add(pend2.h);
    let m12 = rec_pieces(r1).add(pend2.o);
    assert(mi2 =~= if k is Initial { mi.sub(ms_of(piece_of(f))) } else { mi });
    assert(mh2 =~= if k is Handshake { mh.sub(ms_of(piece_of(f))) } else { mh });
    assert(m12 =~= if k is OneRtt { m1.sub(ms_of(piece_of(f))) } else { m1 });
    if let Some(key) = piece_of(f) {
        let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
        assert(m.count(key) > 0);
        assert(m.count((key.0, bad_piece())) == 0);
        if let SpecFrame::Stream { stream_id, offset, data, .. } = f {
            assert(k is OneRtt);
            if let Some(a) = s0 {
                let b = s1->0;
                if !a.send_reset(stream_id) {
                    assert(m.count(key) == ind(a.tx_flight(stream_id), key.1));
                }
                assert forall|id: u64, p: (u64, u64)| !b.tx_view()(id).0 && p != bad_piece() implies #[trigger] m12.count(
                    (Some(id), p),
                ) == ind(b.tx_view()(id).1, p) by {
                    assert(b.send_reset(id) == a.send_reset(id));
                    assert(m1.count((Some(id), p)) == ind(a.tx_flight(id), p));
                }
            }
        }
    }
    if let Some(a) = s0 {
        let b = s1->0;
        if piece_stream(f) is None {
            assert forall|id: u64, p: (u64, u64)| !b.tx_view()(id).0 && p != bad_piece() implies #[trigger] m12.count(
                (Some(id), p),
            ) == ind(b.tx_view()(id).1, p) by {
                assert(b.send_reset(id) == a.send_reset(id));
                assert(m1.count((Some(id), p)) == ind(a.tx_flight(id), p));
                if k is OneRtt {
                    if let Some(key) = piece_of(f) {
                        assert(key.0 is None);
                    }
                }
            }
        }
    }
}

/// A Streams call outside any window: every stream not reset keeps its flight (`tx_kept_but(.., None)`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_frame(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Streams,
    s1: Streams,
    np: bool,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, Some(s0.tx_view()), np, pend),
        tx_kept_but(s0, s1, None),
    ensures
        pieces_ok(ri, rh, r1, fi, fh, Some(s1.tx_view()), np, pend),
{
    reveal(pieces_ok);
    let m1 = rec_pieces(r1).add(pend.o);
    assert forall|id: u64, p: (u64, u64)| !s1.tx_view()(id).0 && p != bad_piece() implies #[trigger] m1.count(
        (Some(id), p),
    ) == ind(s1.tx_view()(id).1, p) by {
        assert(s1.send_reset(id) == s0.send_reset(id));
    }
}

/// `on_peer_params`: `streams` becomes `Some` of a fresh `Streams` (no flight, no reset) with `peer_tp` known.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_new(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    s: Streams,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, true, pend),
        forall|id: u64| !#[trigger] s.send_reset(id),
        forall|id: u64| #[trigger] s.tx_flight(id) == Set::<(u64, u64)>::empty(),
    ensures
        st is None,
        pieces_ok(ri, rh, r1, fi, fh, Some(s.tx_view()), false, pend),
{
    reveal(pieces_ok);
    let m1 = rec_pieces(r1).add(pend.o);
    assert forall|id: u64, p: (u64, u64)| !s.tx_view()(id).0 && p != bad_piece() implies #[trigger] m1.count(
        (Some(id), p),
    ) == ind(s.tx_view()(id).1, p) by {
        assert(s.tx_flight(id) == Set::<(u64, u64)>::empty());
    }
}

/// `streams` dropped (a close), or `peer_tp` known with `streams` already `None`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_none(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
    ensures
        np ==> st is None,
        pieces_ok(ri, rh, r1, fi, fh, None, np, pend),
{
    reveal(pieces_ok);
}

/// `discard` of space `k` (Initial or Handshake): its records dropped, its context replaced, its pieces held none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pieces_drop(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        !(k is OneRtt),
    ensures
        pieces_ok(
            if k is Initial { Seq::empty() } else { ri },
            if k is Handshake { Seq::empty() } else { rh },
            r1,
            if k is Initial { Set::empty() } else { fi },
            if k is Handshake { Set::empty() } else { fh },
            st,
            np,
            pend_with(pend, k, Multiset::empty()),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()).add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
}

} // verus!
