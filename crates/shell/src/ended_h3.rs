//! For `ended_arms`: what HTTP/3 has read of a stream only grows as acts are added (`master::reads_heard`), and an error in the first bytes of a
//! stream is one in all of them (`h3_req_ends::lemma_bad_on`, `h3_uni_on`). So a reason of HTTP/3's to close the connection lasts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use h3::api_spec::h3_refused::{rfc_h3_close, rfc_opened, rfc_seen};
use h3::api_spec::h3_req_ends::{lemma_bad_on, req_bad};
use h3::api_spec::h3_uni_on::{lemma_type_on, lemma_uni_on, lemma_uni_seen, seen_in};
use h3::request::rfc_request_stream;
use h3::uni::{kind_of_bytes, rfc_uni_stream, UniKind};
use quic::reassembly::{lemma_contiguous_exists, lemma_contiguous_mono, rfc_contiguous, rfc_prefix, rfc_received};
use h3::conn::critical;
use quic::frame::SpecFrame;

verus! {

/// Each `Read` of `a` gives more than HTTP/3 had of a stream of the client's, of what had come.
pub open spec fn reads_fine(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|k: int| 0 <= k < a.len() ==> ((#[trigger] a[k]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(h, a.take(k), id, n, fin))
}

proof fn lemma_fine_front(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
    ensures
        reads_fine(h, a.take(i)),
{
    let b = a.take(i);
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(h, b.take(k), id, n, fin)) by {
        assert(b[k] == a[k]);
        assert(b.take(k) =~= a.take(k));
    }
}

// =====================================================================================================================
// The bytes that came
// =====================================================================================================================

/// The frames taken and sent by the first acts are the first of those by all of them.
pub(crate) proof fn lemma_frames_front(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
    ensures
        frames_in(h, a.take(i)).is_prefix_of(frames_in(h, a)),
        frames_out(h, a.take(i)).is_prefix_of(frames_out(h, a)),
    decreases a.len(),
{
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_frames_front(h, b, i);
        let (fs, gs) = (frames_in(h, b), frames_in(h, a));
        assert(fs.is_prefix_of(gs)) by {
            assert(gs =~= fs + gs.skip(fs.len() as int));
        }
        let (xs, ys) = (frames_out(h, b), frames_out(h, a));
        assert(xs.is_prefix_of(ys)) by {
            assert(ys =~= xs + ys.skip(xs.len() as int));
        }
    }
}

proof fn lemma_chunks_front(fs: Seq<Fr>, gs: Seq<Fr>, id: u64)
    requires
        fs.is_prefix_of(gs),
    ensures
        stream_chunks(fs, id).is_prefix_of(stream_chunks(gs, id)),
    decreases gs.len(),
{
    if gs.len() == fs.len() {
        assert(gs =~= fs);
    } else {
        lemma_chunks_front(fs, gs.drop_last(), id);
    }
}

/// The byte that came first at an offset is the one of that offset.
proof fn lemma_first_wins(x: Seq<(nat, Seq<u8>)>, y: Seq<(nat, Seq<u8>)>)
    requires
        x.is_prefix_of(y),
    ensures
        forall|k: nat| #[trigger] rfc_received(x).contains_key(k) ==> rfc_received(y).contains_key(k) && rfc_received(y)[k] == rfc_received(x)[k],
    decreases y.len(),
{
    if x.len() == y.len() {
        assert(x =~= y);
    } else {
        lemma_first_wins(x, y.drop_last());
    }
}

proof fn lemma_order_front(x: Seq<(nat, Seq<u8>)>, y: Seq<(nat, Seq<u8>)>)
    requires
        x.is_prefix_of(y),
    ensures
        in_order_of(x).is_prefix_of(in_order_of(y)),
{
    let (m, o) = (rfc_received(x), rfc_received(y));
    lemma_contiguous_exists(m);
    lemma_first_wins(x, y);
    lemma_contiguous_mono(m, o);
    let (p, q) = (in_order_of(x), in_order_of(y));
    assert(p =~= q.take(p.len() as int));
}

/// The bytes of a stream that came in order by the first acts are the first of those by all of them.
pub(crate) proof fn lemma_bytes_front(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64)
    requires
        0 <= i <= a.len(),
    ensures
        bytes_in(frames_in(h, a.take(i)), id).is_prefix_of(bytes_in(frames_in(h, a), id)),
{
    let (fs, gs) = (frames_in(h, a.take(i)), frames_in(h, a));
    lemma_frames_front(h, a, i);
    lemma_chunks_front(fs, gs, id);
    lemma_order_front(stream_chunks(fs, id), stream_chunks(gs, id));
}

// =====================================================================================================================
// What HTTP/3 has read
// =====================================================================================================================

/// HTTP/3 has read no more than came, and what it has read it read of a stream of the client's.
proof fn lemma_reads(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        reads_fine(h, a),
    ensures
        h3_read(a, id).0 <= bytes_in(frames_in(h, a), id).len(),
        h3_read(a, id).0 > 0 || h3_read(a, id).1 ==> id % 2 == 0 && read_ids(a).contains(id),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(b =~= a.take(a.len() - 1));
        lemma_fine_front(h, a, a.len() - 1);
        lemma_reads(h, b, id);
        lemma_bytes_front(h, a, a.len() - 1, id);
        assert(a[a.len() - 1] == a.last());
    }
}

/// The reading goes on: more of it, or, once the stream was at its end, the same.
proof fn lemma_read_front(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
    ensures
        h3_read(a.take(i), id).0 <= h3_read(a, id).0,
        h3_read(a.take(i), id).1 ==> h3_read(a, id) == h3_read(a.take(i), id),
        read_ids(a.take(i)).subset_of(read_ids(a)),
    decreases a.len(),
{
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b =~= a.take(a.len() - 1));
        assert(b.take(i) =~= a.take(i));
        lemma_fine_front(h, a, a.len() - 1);
        lemma_read_front(h, b, i, id);
        assert(a[a.len() - 1] == a.last());
    }
}

/// A start of a sequence, taken shorter than a longer start of one that goes on from it, is a start of that.
proof fn lemma_takes_front(u: Seq<u8>, v: Seq<u8>, n: int, m: int)
    requires
        u.is_prefix_of(v),
        0 <= n <= m <= v.len(),
        n <= u.len(),
    ensures
        u.take(n).is_prefix_of(v.take(m)),
{
    assert(u.take(n) =~= v.take(m).take(n));
}

/// The type that the first bytes of a stream give is that of all of them.
proof fn lemma_kind_front(x: Seq<u8>, y: Seq<u8>)
    requires
        x.is_prefix_of(y),
        kind_of_bytes(x) != UniKind::Undetermined,
    ensures
        kind_of_bytes(y) == kind_of_bytes(x),
{
    let d = y.skip(x.len() as int);
    assert(y =~= x + d);
    lemma_type_on(x, d);
}

/// The same of the bytes read.
#[verifier::spinoff_prover]
proof fn lemma_read_bytes_front(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
    ensures
        read_bytes(h, a.take(i), id).is_prefix_of(read_bytes(h, a, id)),
        h3_read(a.take(i), id).1 ==> read_bytes(h, a, id) == read_bytes(h, a.take(i), id) && h3_read(a, id).1,
        kind_of_bytes(read_bytes(h, a.take(i), id)) != UniKind::Undetermined ==> kind_of_bytes(read_bytes(h, a, id)) == kind_of_bytes(
            read_bytes(h, a.take(i), id),
        ),
{
    hide(h3_read);
    hide(frames_in);
    hide(bytes_in);
    hide(reads_fine);
    hide(kind_of_bytes);
    let b = a.take(i);
    lemma_fine_front(h, a, i);
    lemma_reads(h, b, id);
    lemma_reads(h, a, id);
    lemma_read_front(h, a, i, id);
    lemma_bytes_front(h, a, i, id);
    let (u, v) = (bytes_in(frames_in(h, b), id), bytes_in(frames_in(h, a), id));
    let (n, m) = (h3_read(b, id).0 as int, h3_read(a, id).0 as int);
    lemma_takes_front(u, v, n, m);
    let (x, y) = (read_bytes(h, b, id), read_bytes(h, a, id));
    assert(x == u.take(n) && y == v.take(m));
    if h3_read(b, id).1 {
        assert(x =~= y);
    }
    if kind_of_bytes(x) != UniKind::Undetermined {
        lemma_kind_front(x, y);
    }
}

// =====================================================================================================================
// Request streams
// =====================================================================================================================

/// What HTTP/3 needed of a request stream it had read.
proof fn lemma_heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64)
    requires
        reads_fine(h, a),
    ensures
        heeded(h, l, a, id).0 <= h3_read(a, id).0,
        heeded(h, l, a, id).1 ==> h3_read(a, id) == heeded(h, l, a, id),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(b =~= a.take(a.len() - 1));
        lemma_fine_front(h, a, a.len() - 1);
        lemma_heeded(h, l, b, id);
        assert(a[a.len() - 1] == a.last());
    }
}

proof fn lemma_heeded_front(h: Seq<Ev>, l: Life, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
    ensures
        heeded(h, l, a.take(i), id).0 <= heeded(h, l, a, id).0,
        heeded(h, l, a.take(i), id).1 ==> heeded(h, l, a, id) == heeded(h, l, a.take(i), id),
    decreases a.len(),
{
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b =~= a.take(a.len() - 1));
        assert(b.take(i) =~= a.take(i));
        lemma_fine_front(h, a, a.len() - 1);
        lemma_heeded_front(h, l, b, i, id);
        lemma_heeded(h, l, b, id);
        assert(a[a.len() - 1] == a.last());
    }
}

/// A connection error in the first `n` bytes of `v` is one in the first `m`, if those went on or the first were all of the stream.
proof fn lemma_bad_takes(v: Seq<u8>, n: int, f1: bool, m: int, f2: bool)
    requires
        0 <= n <= m <= v.len(),
        f1 ==> n == m && f2,
        req_bad(v.take(n), f1),
    ensures
        req_bad(v.take(m), f2),
{
    if !f1 {
        let (x, y) = (v.take(n), v.take(m));
        let d = y.skip(n);
        assert(y =~= x + d);
        lemma_bad_on(x, d, f2);
    }
}

/// The bytes that it needed, by the first acts, are an error; so are all that it read by all of them.
#[verifier::spinoff_prover]
proof fn lemma_bad_read(h: Seq<Ev>, l: Life, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
        req_bad(bytes_in(frames_in(h, a.take(i)), id).take(heeded(h, l, a.take(i), id).0 as int), heeded(h, l, a.take(i), id).1),
    ensures
        req_bad(bytes_in(frames_in(h, a), id).take(heeded(h, l, a, id).0 as int), heeded(h, l, a, id).1),
        req_bad(read_bytes(h, a, id), h3_read(a, id).1),
{
    hide(frames_in);
    hide(bytes_in);
    hide(h3_read);
    hide(heeded);
    hide(reads_fine);
    let b = a.take(i);
    let (r, s) = (heeded(h, l, b, id), heeded(h, l, a, id));
    let (u, v) = (bytes_in(frames_in(h, b), id), bytes_in(frames_in(h, a), id));
    lemma_fine_front(h, a, i);
    lemma_heeded(h, l, b, id);
    lemma_heeded(h, l, a, id);
    lemma_heeded_front(h, l, a, i, id);
    lemma_read_front(h, a, i, id);
    lemma_reads(h, b, id);
    lemma_reads(h, a, id);
    lemma_bytes_front(h, a, i, id);
    assert(u.take(r.0 as int) =~= v.take(r.0 as int));
    lemma_bad_takes(v, r.0 as int, r.1, s.0 as int, s.1);
    lemma_bad_takes(v, s.0 as int, s.1, h3_read(a, id).0 as int, h3_read(a, id).1);
}

/// A request stream whose needed bytes had to end the connection still has, and so have all of its bytes read.
#[verifier::spinoff_prover]
proof fn lemma_req_on(h: Seq<Ev>, l: Life, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
        id % 4 == 0,
        h3_read(a.take(i), id).0 > 0,
        request_ends(h, l, a.take(i), id),
    ensures
        req_ends(h, l, a),
{
    hide(rfc_request_stream);
    hide(frames_in);
    hide(bytes_in);
    hide(h3_read);
    hide(heeded);
    hide(reads_fine);
    let b = a.take(i);
    reveal(req_bad);
    assert(req_bad(bytes_in(frames_in(h, b), id).take(heeded(h, l, b, id).0 as int), heeded(h, l, b, id).1));
    lemma_bad_read(h, l, a, i, id);
    lemma_fine_front(h, a, i);
    lemma_reads(h, b, id);
    lemma_read_front(h, a, i, id);
    assert(request_ends(h, l, a, id));
    let (z, fin) = (read_bytes(h, a, id), h3_read(a, id).1);
    let c = rfc_request_stream(z, fin).1->0->Connection_0;
    assert(h3_seen(h, l, a).req[id] == z);
    assert(rfc_h3_close(h3_seen(h, l, a), id, fin, c));
}

// =====================================================================================================================
// Unidirectional streams and the critical ones
// =====================================================================================================================

/// The critical streams seen besides `id` are still seen.
proof fn lemma_seen_front(h: Seq<Ev>, l: Life, a: Seq<Act>, i: int, id: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
    ensures
        seen_in(rfc_seen(h3_seen(h, l, a.take(i)), id), rfc_seen(h3_seen(h, l, a), id)),
{
    let b = a.take(i);
    let (s, t) = (h3_seen(h, l, b), h3_seen(h, l, a));
    assert forall|k: UniKind| k != UniKind::Undetermined && #[trigger] rfc_opened(s, id, k) implies rfc_opened(t, id, k) by {
        let y = choose|y: u64| y != id && #[trigger] s.uni.contains_key(y) && kind_of_bytes(s.uni[y]) == k;
        lemma_read_front(h, a, i, y);
        lemma_read_bytes_front(h, a, i, y);
        assert(t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) == k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_uni_front(h: Seq<Ev>, l: Life, a: Seq<Act>, i: int, id: u64, c: u64)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
        id % 4 == 2,
        h3_read(a.take(i), id).0 > 0,
        rfc_h3_close(h3_seen(h, l, a.take(i)), id, h3_read(a.take(i), id).1, c),
    ensures
        uni_ends(h, l, a),
{
    hide(rfc_uni_stream);
    hide(rfc_seen);
    hide(read_bytes);
    hide(h3_read);
    hide(reads_fine);
    let b = a.take(i);
    lemma_fine_front(h, a, i);
    lemma_reads(h, b, id);
    lemma_read_front(h, a, i, id);
    lemma_read_bytes_front(h, a, i, id);
    lemma_seen_front(h, l, a, i, id);
    let (s, t) = (h3_seen(h, l, b), h3_seen(h, l, a));
    let (x, y) = (read_bytes(h, b, id), read_bytes(h, a, id));
    assert(s.uni[id] == x && t.uni[id] == y);
    let (s1, s2) = (rfc_seen(s, id), rfc_seen(t, id));
    let fin = h3_read(a, id).1;
    assert(rfc_uni_stream(x, h3_read(b, id).1, s1).1 == Some(c));
    if h3_read(b, id).1 {
        lemma_uni_seen(x, true, s1, s2);
    } else {
        let d = y.skip(x.len() as int);
        assert(y =~= x + d);
        lemma_uni_on(x, d, fin, s1, s2);
    }
    let e = rfc_uni_stream(y, fin, s2).1->0;
    assert(rfc_h3_close(t, id, fin, e));
}

/// A critical stream that a frame closed stays closed.
#[verifier::spinoff_prover]
proof fn lemma_critical_front(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
        critical_ends(h, a.take(i)),
    ensures
        critical_ends(h, a),
{
    let b = a.take(i);
    let (fs, gs) = (frames_in(h, b), frames_in(h, a));
    let (xs, ys) = (frames_out(h, b), frames_out(h, a));
    lemma_frames_front(h, a, i);
    if stopped_by(fs, 3) && !never_opened(xs, 3) {
        let k = choose|k: int| 0 <= k < fs.len() && ((#[trigger] fs[k]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == 3);
        assert(gs[k] == fs[k]);
        let m = choose|m: int| 0 <= m < xs.len() && !(stream_of((#[trigger] xs[m]).f) != Some(3u64));
        assert(ys[m] == xs[m]);
        assert(stopped_by(gs, 3) && !never_opened(ys, 3));
    } else {
        let id = choose|id: u64| id % 4 == 2 && #[trigger] reset_early(fs, id) && critical(kind_of_bytes(read_bytes(h, b, id)));
        let k = choose|k: int| 0 <= k < fs.len() && ((#[trigger] fs[k]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
            && !whole_in(fs.take(k), id);
        assert(gs[k] == fs[k]);
        assert(gs.take(k) =~= fs.take(k));
        assert(reset_early(gs, id));
        lemma_read_bytes_front(h, a, i, id);
    }
}

/// **What HTTP/3 must close for, it still must with more acts.**
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_app_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        reads_fine(h, a),
        0 <= i <= a.len(),
        crate::still::app_must(h, cfg, l, a.take(i)),
    ensures
        uni_ends(h, l, a) || req_ends(h, l, a) || critical_ends(h, a),
{
    hide(rfc_h3_close);
    hide(request_ends);
    let b = a.take(i);
    lemma_fine_front(h, a, i);
    if critical_ends(h, b) {
        lemma_critical_front(h, a, i);
    } else if uni_ends(h, l, b) {
        let (id, c) = choose|id: u64, c: u64| id % 4 == 2 && h3_read(b, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c);
        lemma_uni_front(h, l, a, i, id, c);
    } else if req_ends(h, l, b) {
        let (id, c) = choose|id: u64, c: u64| id % 4 == 0 && h3_read(b, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c)
            && request_ends(h, l, b, id);
        lemma_req_on(h, l, a, i, id);
    } else {
        let c = choose|c: u64| #[trigger] app_ends(h, cfg, l, b, c);
        assert(app_ends(h, cfg, l, b, c));
        let id = choose|id: u64| h3_read(b, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c) && (id % 4 == 0
            ==> request_ends(h, l, b, id));
        lemma_reads(h, b, id);
        if id % 4 == 0 {
            lemma_req_on(h, l, a, i, id);
        } else {
            assert(id % 4 == 2);
            lemma_uni_front(h, l, a, i, id, c);
        }
    }
}

} // verus!
