//! RFC 9000 §3.3: no RESET_STREAM goes for a stream the client has whole, or whose reset it has (`all_through`), once each acknowledgment
//! of the stream was taken in (`counted_on`): from `hushed::says_new`, for a stream ends where what was written on it does and nothing sent
//! lies past that (`capped`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::hushed::*;
use crate::master::*;
use crate::sent_order::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// Loss recovery took in (`Counted`) each acknowledged packet that carried a frame of stream `id`. An acknowledgment waits its turn for that, as
/// in `told_first`.
#[verifier::opaque]
pub open spec fn counted_on(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    forall|i: int|
        0 <= i < frames_out(h, a).len() && stream_of((#[trigger] frames_out(h, a)[i]).f) == Some(id) && is_acked(
            a,
            frames_out(h, a)[i].k,
            frames_out(h, a)[i].pn,
        ) ==> is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

// =====================================================================================================================
// Where a stream ends
// =====================================================================================================================

/// Of the frames `s`, none goes past the `n` bytes of stream `id`, and its end is there.
#[verifier::opaque]
spec fn capped(s: Seq<Fr>, id: u64, n: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> end_on((#[trigger] s[i]).f, id) <= n && (ends(s[i], id) ==> end_on(s[i].f, id) == n)
}

proof fn lemma_high_capped(s: Seq<Fr>, id: u64, n: nat)
    requires
        capped(s, id, n),
    ensures
        high(s, id) <= n,
    decreases s.len(),
{
    reveal(capped);
    if s.len() > 0 {
        let q = s.drop_last();
        assert(capped(q, id, n)) by {
            assert forall|i: int| 0 <= i < q.len() implies end_on((#[trigger] q[i]).f, id) <= n && (ends(q[i], id) ==> end_on(q[i].f, id) == n) by {
                assert(q[i] == s[i]);
            }
        }
        lemma_high_capped(q, id, n);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The end of any frame of stream `id` is no further than the highest.
proof fn lemma_end_high(s: Seq<Fr>, id: u64, i: int)
    requires
        0 <= i < s.len(),
    ensures
        end_on(s[i].f, id) <= high(s, id),
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_end_high(s.drop_last(), id, i);
        assert(s.drop_last()[i] == s[i]);
    }
}

/// The frames sent before frame `i` of packet `j` of act `n`; those of all its packets with `j` their number and `i` 0.
#[verifier::spinoff_prover]
proof fn lemma_dgram_capped(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int, id: u64)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len() && 0 <= i <= l.acts[n]->Sent_ps[j].frames.len() || j == l.acts[n]->Sent_ps.len() && i == 0,
        capped(frames_out(h, l.acts.take(n)), id, l.out[id].len()),
    ensures
        ({
            let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
            capped(sent_before(h, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i), id, l.out[id].len())
        }),
    decreases j, i,
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let (now, to, z) = (ev_now(h[at]), ev_peer(h[at]), l.out[id].len());
    let s = sent_before(h, a, now, to, ps, j, i);
    if i > 0 {
        lemma_dgram_capped(h, cfg, l, n, j, i - 1, id);
        let q = sent_before(h, a, now, to, ps, j, i - 1);
        let f = ps[j].frames[i - 1];
        let x = Fr { k: ps[j].kind, pn: ps[j].pn, now, peer: to, f };
        assert(s =~= q.push(x)) by {
            assert(ps[j].frames.take(i) =~= ps[j].frames.take(i - 1).push(f));
        }
        lemma_high_capped(q, id, z);
        lemma_ordered_frame(h, cfg, l, n, j, i - 1);
        assert(says_owed(h, cfg, l, a, l.acts[n]));
        assert(stream_said(h, cfg, l, a, f));
        reveal(capped);
        assert forall|y: int| 0 <= y < s.len() implies end_on((#[trigger] s[y]).f, id) <= z && (ends(s[y], id) ==> end_on(s[y].f, id) == z) by {
            if y < q.len() {
                assert(s[y] == q[y]);
            } else {
                assert(s[y] == x);
            }
        }
    } else if j > 0 {
        let p = ps[j - 1];
        lemma_dgram_capped(h, cfg, l, n, j - 1, p.frames.len() as int, id);
        assert(ps.take(j).drop_last() =~= ps.take(j - 1) && ps.take(j).last() == p);
        assert(p.frames.take(p.frames.len() as int) =~= p.frames);
        assert(s =~= sent_before(h, a, now, to, ps, j - 1, p.frames.len() as int));
    } else {
        assert(ps.take(0) =~= Seq::empty());
        assert(s =~= frames_out(h, a));
    }
}

/// The frames of the first `n` acts.
#[verifier::spinoff_prover]
proof fn lemma_acts_capped(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, id: u64)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n <= l.acts.len(),
    ensures
        capped(frames_out(h, l.acts.take(n)), id, l.out[id].len()),
    decreases n,
{
    let a = l.acts.take(n);
    if n == 0 {
        reveal(capped);
    } else {
        let b = l.acts.take(n - 1);
        assert(a.drop_last() =~= b && a.last() == l.acts[n - 1]);
        lemma_acts_capped(h, cfg, l, n - 1, id);
        if let Act::Sent { at, ps, .. } = l.acts[n - 1] {
            lemma_dgram_capped(h, cfg, l, n - 1, ps.len() as int, 0, id);
            assert(ps.take(ps.len() as int) =~= ps);
            assert(sent_before(h, b, ev_now(h[at]), ev_peer(h[at]), ps, ps.len() as int, 0) =~= frames_out(h, a));
        } else {
            assert(frames_out(h, a) =~= frames_out(h, b));
        }
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// What recovery took in of a stream is acknowledged: `says_new` of a RESET_STREAM asks no more than `!all_through` (`n` is its Final Size,
/// after the frames `s`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_through(h: Seq<Ev>, a: Seq<Act>, s: Seq<Fr>, id: u64, n: nat)
    requires
        through_told(h, a, id, n),
        n == high(s, id),
        frames_out(h, a).is_prefix_of(s),
    ensures
        all_through(h, a, id),
{
    reveal(through_told);
    let g = frames_out(h, a);
    let c = |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    if told_them(h, a, |x: Fr| cuts(x, id)) {
        let i = choose|i: int| 0 <= i < g.len() && cuts(#[trigger] g[i], id) && is_acked(a, g[i].k, g[i].pn) && is_counted(a, g[i].k, g[i].pn);
        assert(c(g[i]));
    } else {
        let i = choose|i: int| 0 <= i < g.len() && ends(#[trigger] g[i], id) && is_acked(a, g[i].k, g[i].pn) && is_counted(a, g[i].k, g[i].pn);
        let e = end_on(g[i].f, id);
        assert(s[i] == g[i]);
        lemma_end_high(s, id, i);
        assert(ended_at(g, id, e));
        assert forall|o: nat| o <= e implies #[trigger] byte_reached(h, a, id, o) by {
            let b = |x: Fr| covers(x, id, o);
            if o == e {
                assert(b(g[i]));
            } else {
                assert(byte_told(h, a, id, o));
                let y = choose|y: int| 0 <= y < g.len() && holds_byte(#[trigger] g[y], id, o) && is_acked(a, g[y].k, g[y].pn) && is_counted(a, g[y].k, g[y].pn);
                assert(b(g[y]));
            }
        }
    }
}

/// And no less, once the acknowledgments of the stream were taken in.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
        says_new(h, l.acts.take(n), l.acts[n]->Sent_ps[j].frames[i]),
    ensures
        l.acts[n]->Sent_ps[j].frames[i] matches SpecFrame::ResetStream { stream_id, .. } ==> counted_on(h, l.acts.take(n), stream_id) ==> !all_through(
            h, l.acts.take(n), stream_id),
{
    let a = l.acts.take(n);
    let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    if let SpecFrame::ResetStream { stream_id: id, final_size, .. } = ps[j].frames[i] {
        if counted_on(h, a, id) && all_through(h, a, id) {
            let z = l.out[id].len();
            lemma_acts_capped(h, cfg, l, n, id);
            lemma_dgram_capped(h, cfg, l, n, j, i, id);
            lemma_high_capped(sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), id, z);
            lemma_ordered_frame(h, cfg, l, n, j, i);
            lemma_through_let(h, a, id, z, final_size as nat);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_through_let(h: Seq<Ev>, a: Seq<Act>, id: u64, z: nat, n: nat)
    requires
        counted_on(h, a, id),
        all_through(h, a, id),
        capped(frames_out(h, a), id, z),
        n <= z,
    ensures
        through_told(h, a, id, n),
{
    reveal(through_told);
    reveal(counted_on);
    reveal(capped);
    let g = frames_out(h, a);
    let c = |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    if reached_them(h, a, c) {
        let i = choose|i: int| 0 <= i < g.len() && c(#[trigger] g[i]) && is_acked(a, g[i].k, g[i].pn);
        let t = |x: Fr| cuts(x, id);
        assert(t(g[i]));
        assert(told_them(h, a, t));
    } else {
        let e = choose|e: nat| #[trigger] ended_at(g, id, e) && forall|o: nat| o <= e ==> #[trigger] byte_reached(h, a, id, o);
        let w = choose|w: int| 0 <= w < g.len() && ((#[trigger] g[w]).f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && fin
            && offset + data.len() == e);
        assert(ends(g[w], id));
        assert(e == z);
        assert(byte_reached(h, a, id, e));
        let y = choose|y: int| 0 <= y < g.len() && covers(#[trigger] g[y], id, e) && is_acked(a, g[y].k, g[y].pn);
        let t = |x: Fr| ends(x, id);
        assert(end_on(g[y].f, id) <= z);
        assert(t(g[y]));
        assert(told_them(h, a, t));
        assert forall|o: nat| o < n implies #[trigger] byte_told(h, a, id, o) by {
            assert(byte_reached(h, a, id, o));
            let y = choose|y: int| 0 <= y < g.len() && covers(#[trigger] g[y], id, o) && is_acked(a, g[y].k, g[y].pn);
            assert(ends(g[y], id) ==> end_on(g[y].f, id) == z);
            let b = |x: Fr| holds_byte(x, id, o);
            assert(b(g[y]));
        }
    }
}

/// Once each acknowledgment of the stream was taken in, `says_new` of a STREAM frame asks no less than `!all_through`: a stream whose reset
/// went takes no data, and of one whole the frame's first byte was taken in.
#[verifier::spinoff_prover]
pub proof fn lemma_stream_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, f: SpecFrame)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n <= l.acts.len(),
        f is Stream,
        f->Stream_offset + f->Stream_data.len() <= l.out[f->Stream_stream_id].len(),
        counted_on(h, l.acts.take(n), f->Stream_stream_id),
        !told_first(h, l.acts.take(n), f),
        !reset_by(frames_out(h, l.acts.take(n)), f->Stream_stream_id),
    ensures
        !all_through(h, l.acts.take(n), f->Stream_stream_id),
{
    let a = l.acts.take(n);
    let (id, offset, len) = (f->Stream_stream_id, f->Stream_offset, f->Stream_data.len());
    let z = l.out[id].len();
    let g = frames_out(h, a);
    if all_through(h, a, id) {
        lemma_acts_capped(h, cfg, l, n, id);
        reveal(capped);
        reveal(counted_on);
        let c = |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
        if reached_them(h, a, c) {
            let i = choose|i: int| 0 <= i < g.len() && c(#[trigger] g[i]) && is_acked(a, g[i].k, g[i].pn);
            assert(reset_by(g, id));
        } else {
            let e = choose|e: nat| #[trigger] ended_at(g, id, e) && forall|o: nat| o <= e ==> #[trigger] byte_reached(h, a, id, o);
            let w = choose|w: int| 0 <= w < g.len() && ((#[trigger] g[w]).f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && fin
                && offset + data.len() == e);
            assert(ends(g[w], id));
            assert(end_on(g[w].f, id) <= z);
            assert(e == z);
            let o = if len > 0 { offset as nat } else { e };
            assert(byte_reached(h, a, id, o));
            let y = choose|y: int| 0 <= y < g.len() && covers(#[trigger] g[y], id, o) && is_acked(a, g[y].k, g[y].pn);
            assert(end_on(g[y].f, id) <= z && (ends(g[y], id) ==> end_on(g[y].f, id) == z));
            assert(stream_of(g[y].f) == Some(id));
            assert(says_first(g[y], f));
        }
    }
}

} // verus!
