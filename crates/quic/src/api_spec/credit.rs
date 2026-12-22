//! The credit a datagram gives us (RFC 9000 §4.1, §4.6): `dgram_fx`'s chain of frames, read for the credit alone. Every credit
//! frame counted was in a packet the client sent, so no send limit is above what the client allowed. Spec and proof only.
use vstd::prelude::*;

use super::conn_view::*;
#[cfg(verus_keep_ghost)]
use super::frame_fx::*;
#[cfg(verus_keep_ghost)]
use super::grants::*;
#[cfg(verus_keep_ghost)]
use crate::datagram::PathId;
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;
use crate::streams::Grants;
#[cfg(verus_keep_ghost)]
use crate::streams::{ends_up, grants_after, is_stream_layer_frame};

verus! {

/// The frames of the packets `ps`, in order.
pub open spec fn frames_of(ps: Seq<SpecPlain>) -> Seq<SpecFrame>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        frames_of(ps.drop_last()) + ps.last().frames
    }
}

/// `g1` is `g0` with credit frames out of `fs`.
pub open spec fn grants_grew(g0: Grants, g1: Grants, fs: Seq<SpecFrame>) -> bool {
    &&& g1 == (Grants { fs: g1.fs, ..g0 })
    &&& forall|i: int| 0 <= i < g1.fs.len() ==> g0.fs.contains(#[trigger] g1.fs[i]) || fs.contains(g1.fs[i])
}

/// From `a` to `b`, only frames of `fs` gave credit, and no byte sent is forgotten.
pub open spec fn credit_rx(a: SpecConn, b: SpecConn, fs: Seq<SpecFrame>) -> bool {
    b.streams.streams matches Some(s1) ==> (a.streams.streams matches Some(s0) && ends_up(s0, s1) && grants_grew(
        s0.grants_spec(),
        s1.grants_spec(),
        fs,
    ))
}

proof fn lemma_credit_still(a: SpecConn, b: SpecConn, fs: Seq<SpecFrame>)
    requires
        streams_still(a, b),
    ensures
        credit_rx(a, b, fs),
{
}

proof fn lemma_credit_trans(a: SpecConn, b: SpecConn, c: SpecConn, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>, fs: Seq<SpecFrame>)
    requires
        credit_rx(a, b, f1),
        credit_rx(b, c, f2),
        forall|x: SpecFrame| #[trigger] f1.contains(x) ==> fs.contains(x),
        forall|x: SpecFrame| #[trigger] f2.contains(x) ==> fs.contains(x),
    ensures
        credit_rx(a, c, fs),
{
    if let Some(s2) = c.streams.streams {
        let (s0, s1) = (a.streams.streams->0, b.streams.streams->0);
        crate::streams::lemma_ends_up_trans(s0, s1, s2);
        let (g0, g1, g2) = (s0.grants_spec(), s1.grants_spec(), s2.grants_spec());
        assert forall|i: int| 0 <= i < g2.fs.len() implies g0.fs.contains(#[trigger] g2.fs[i]) || fs.contains(g2.fs[i]) by {
            if g1.fs.contains(g2.fs[i]) {
                let k = g1.fs.index_of(g2.fs[i]);
                assert(g0.fs.contains(g1.fs[k]) || f1.contains(g1.fs[k]));
            } else {
                assert(f2.contains(g2.fs[i]));
            }
        }
    }
}

proof fn lemma_credit_frame(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, f: SpecFrame)
    requires
        frame_fx(a, b, path, dcid, f),
    ensures
        credit_rx(a, b, seq![f]),
{
    reveal(frame_fx);
    if is_stream_layer_frame(f) {
        let (g0, g1) = (a.streams.streams->0.grants_spec(), b.streams.streams->0.grants_spec());
        assert(g1 == grants_after(g0, f));
        assert forall|i: int| 0 <= i < g1.fs.len() implies g0.fs.contains(#[trigger] g1.fs[i]) || seq![f].contains(g1.fs[i]) by {
            if i < g0.fs.len() {
                assert(g0.fs[i] == g1.fs[i]);
            } else {
                assert(seq![f][0] == g1.fs[i]);
            }
        }
    }
}

proof fn lemma_credit_frames(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, fs: Seq<SpecFrame>)
    requires
        frames_fx(a, b, path, dcid, fs),
    ensures
        credit_rx(a, b, fs),
    decreases fs.len(),
{
    reveal(frames_fx);
    if fs.len() > 0 {
        let p = fs.drop_last();
        let m = choose|m: SpecConn| frames_fx(a, m, path, dcid, p) && #[trigger] frame_fx(m, b, path, dcid, fs.last());
        lemma_credit_frames(a, m, path, dcid, p);
        lemma_credit_frame(m, b, path, dcid, fs.last());
        assert forall|x: SpecFrame| #[trigger] p.contains(x) implies fs.contains(x) by {
            assert(fs[p.index_of(x)] == x);
        }
        assert forall|x: SpecFrame| #[trigger] seq![fs.last()].contains(x) implies fs.contains(x) by {
            assert(fs[fs.len() - 1] == x);
        }
        lemma_credit_trans(a, m, b, p, seq![fs.last()], fs);
    }
}

proof fn lemma_credit_one(a: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
    requires
        one_fx(a, b, path, len, first, p),
    ensures
        credit_rx(a, b, p.frames),
{
    reveal(one_fx);
    if b != a {
        let m = choose|m: SpecConn| path_only(a, m) && #[trigger] packet_fx(m, b, path, p);
        reveal(packet_fx);
        reveal(packet_recorded);
        let n = choose|n: SpecConn| #[trigger] frames_done(m, n, path, p.dcid, p.frames) && if n.lc.lc.phase_spec() is Open {
            packet_recorded(n, b, p)
        } else {
            b == n
        };
        reveal(frames_done);
        let k = choose|k: int| 0 <= k <= p.frames.len() && #[trigger] frames_fx(m, n, path, p.dcid, p.frames.take(k))
            && (n.lc.lc.phase_spec() is Open ==> k == p.frames.len());
        let t = p.frames.take(k);
        lemma_credit_frames(m, n, path, p.dcid, t);
        assert forall|x: SpecFrame| #[trigger] t.contains(x) implies p.frames.contains(x) by {
            assert(p.frames[t.index_of(x)] == x);
        }
        lemma_credit_trans(m, n, n, t, t, p.frames);
        assert(credit_rx(m, n, p.frames));
    }
}

proof fn lemma_credit_pkts(a: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>)
    requires
        pkts_fx(a, b, path, len, first, ps),
    ensures
        credit_rx(a, b, frames_of(ps)),
    decreases ps.len(),
{
    reveal(pkts_fx);
    if ps.len() > 0 {
        let q = ps.drop_last();
        let m = choose|m: SpecConn| pkts_fx(a, m, path, len, first, q) && #[trigger] one_fx(m, b, path, len, first, ps.last());
        lemma_credit_pkts(a, m, path, len, first, q);
        lemma_credit_one(m, b, path, len, first, ps.last());
        lemma_in_cat(frames_of(q), ps.last().frames);
        lemma_credit_trans(a, m, b, frames_of(q), ps.last().frames, frames_of(ps));
    }
}

proof fn lemma_in_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        forall|x: SpecFrame| #[trigger] a.contains(x) ==> (a + b).contains(x),
        forall|x: SpecFrame| #[trigger] b.contains(x) ==> (a + b).contains(x),
{
    assert forall|x: SpecFrame| #[trigger] a.contains(x) implies (a + b).contains(x) by {
        assert((a + b)[a.index_of(x)] == x);
    }
    assert forall|x: SpecFrame| #[trigger] b.contains(x) implies (a + b).contains(x) by {
        assert((a + b)[a.len() + b.index_of(x)] == x);
    }
}

proof fn lemma_frames_take(ps: Seq<SpecPlain>, n: int)
    requires
        0 <= n <= ps.len(),
    ensures
        forall|x: SpecFrame| #[trigger] frames_of(ps.take(n)).contains(x) ==> frames_of(ps).contains(x),
    decreases ps.len(),
{
    if n < ps.len() {
        let q = ps.drop_last();
        lemma_frames_take(q, n);
        assert(q.take(n) =~= ps.take(n));
        lemma_in_cat(frames_of(q), ps.last().frames);
    } else {
        assert(ps.take(n) =~= ps);
    }
}

/// `on_datagram`: only the credit frames of the packets handed over give credit, and no byte sent is forgotten.
pub proof fn lemma_credit_dgram(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>)
    requires
        dgram_fx(old, new, path, len, packets),
    ensures
        credit_rx(old, new, frames_of(packets)),
{
    reveal(dgram_fx);
    if new.streams.streams is Some && old.lc.lc.phase_spec() is Open && packets.len() > 0 {
        let (a, l) = choose|a: SpecConn, l: Seq<RxPkt>| path_only(old, a) && #[trigger] pkts_done(a, SpecConn { rx_log: l, ..new }, path, len, packets);
        let new = SpecConn { rx_log: l, ..new };
        reveal(pkts_done);
        let n = choose|n: int| 0 <= n <= packets.len() && #[trigger] pkts_fx(a, new, path, len, packets[0].dcid, packets.take(n)) && (n
            == packets.len() || !(new.lc.lc.phase_spec() is Open) || !new.paths.paths.has(path) && no_slot(new.paths.paths, path));
        lemma_credit_pkts(a, new, path, len, packets[0].dcid, packets.take(n));
        lemma_frames_take(packets, n);
        lemma_credit_trans(a, new, new, frames_of(packets.take(n)), frames_of(packets.take(n)), frames_of(packets));
    }
}

/// Every credit frame of `fs` is in `gs`: no limit `fs` gives is above `gs`'s.
pub proof fn lemma_limits_mono(fs: Seq<SpecFrame>, gs: Seq<SpecFrame>, id: u64, b: bool, m: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> gs.contains(#[trigger] fs[i]),
    ensures
        rfc_max_data(fs, m) <= rfc_max_data(gs, m),
        rfc_max_stream_data(fs, id, m) <= rfc_max_stream_data(gs, id, m),
        rfc_max_streams(fs, b, m) <= rfc_max_streams(gs, b, m),
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_limits_ge(gs, id, b, m, 0);
    } else {
        let q = fs.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies gs.contains(#[trigger] q[i]) by {
            assert(q[i] == fs[i]);
        }
        lemma_limits_mono(q, gs, id, b, m);
        assert(gs.contains(fs[fs.len() - 1]));
        lemma_limits_ge(gs, id, b, m, gs.index_of(fs.last()));
    }
}

/// A limit is at least the initial one and any frame's.
proof fn lemma_limits_ge(gs: Seq<SpecFrame>, id: u64, b: bool, m: u64, k: int)
    ensures
        rfc_max_data(gs, m) >= m,
        rfc_max_stream_data(gs, id, m) >= m,
        rfc_max_streams(gs, b, m) >= m,
        0 <= k < gs.len() ==> match gs[k] {
            SpecFrame::MaxData(x) => rfc_max_data(gs, m) >= x,
            SpecFrame::MaxStreamData { stream_id, max } => stream_id == id ==> rfc_max_stream_data(gs, id, m) >= max,
            SpecFrame::MaxStreams { bidi, max } => bidi == b ==> rfc_max_streams(gs, b, m) >= max,
            _ => true,
        },
    decreases gs.len(),
{
    if gs.len() > 0 {
        lemma_limits_ge(gs.drop_last(), id, b, m, k);
    }
}

} // verus!
