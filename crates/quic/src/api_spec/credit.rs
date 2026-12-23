//! Flow control of what we send (RFC 9000 §4), over the packets received (`SpecConn::rx_log`), the datagrams sent
//! (`SpecConn::out_log`) and the client's transport parameters only.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p9c::{close_carries, close_frame_spec};
#[cfg(verus_keep_ghost)]
use crate::api_spec::sent_log::sent_within;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, conn_tp_kept, packets_frames, rxq_of};
#[cfg(verus_keep_ghost)]
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::rfc_close::streams_tied;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{ends_of, frames_of, lemma_rx_cat, log_frames, no_stream_frame, q_tied, rx_of};
#[cfg(verus_keep_ghost)]
use crate::streams::{grants_from, is_stream_layer_frame, tx_init};
#[cfg(verus_keep_ghost)]
use crate::tp::SpecTp;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
/// The frames `s` sent are within the credit of a client with the transport parameters `p` whose frames were `g`: each
/// stream's data, all streams' together (§19.9: those since ended included), and the streams we opened (§4.6).
pub open spec fn within_credit(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>) -> bool {
    &&& rfc_high_all(s) <= rfc_max_data(g, p.initial_max_data)
    // The count binds a frame that carries nothing too.
    &&& forall|id: u64| #[trigger] on_stream(s, id) ==> {
        &&& rfc_high(s, id) <= rfc_max_stream_data(g, id, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni))
        &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g, false, p.initial_max_streams_uni)
        &&& id % 4 == 0 || id % 4 == 3
    }
}

/// `s` carries no stream's data.
pub open spec fn no_data(s: Seq<SpecFrame>) -> bool {
    rfc_high_all(s) == 0 && forall|id: u64| !#[trigger] on_stream(s, id)
}

/// The packets of `l` processed when at most `m` datagrams had been sent.
pub open spec fn rx_till(l: Seq<RxPkt>, m: int) -> Seq<RxPkt>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else if l.last().sent <= m {
        rx_till(l.drop_last(), m).push(l.last())
    } else {
        rx_till(l.drop_last(), m)
    }
}

pub proof fn lemma_rx_till_more(l: Seq<RxPkt>, a: Seq<RxPkt>, m: int)
    requires
        forall|j: int| 0 <= j < a.len() ==> (#[trigger] a[j]).sent > m,
    ensures
        rx_till(l + a, m) == rx_till(l, m),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(l + a =~= l);
    } else {
        let q = a.drop_last();
        assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).sent > m by {
            assert(q[j] == a[j]);
        }
        lemma_rx_till_more(l, q, m);
        assert((l + a).drop_last() =~= l + q);
        assert((l + a).last() == a[a.len() - 1]);
    }
}

pub proof fn lemma_rx_till_all(l: Seq<RxPkt>, m: int)
    requires
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).sent <= m,
    ensures
        rx_till(l, m) == l,
    decreases l.len(),
{
    if l.len() > 0 {
        let q = l.drop_last();
        assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).sent <= m by {
            assert(q[j] == l[j]);
        }
        lemma_rx_till_all(q, m);
        assert(l[l.len() - 1].sent <= m);
        assert(q.push(l.last()) =~= l);
    } else {
        assert(rx_till(l, m) =~= l);
    }
}

/// The datagrams `log` are within the credit that the packets `l` gave; before the client's transport parameters are
/// known, they carry no data.
pub open spec fn credit_by(v: SpecConn, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>) -> bool {
    match v.hs.peer_tp {
        Some(p) => within_credit(p@, frames_of(rx_of(l)), log_frames(log)),
        None => no_data(log_frames(log)),
    }
}

/// `credit_by` when datagram `m` was sent: the datagrams up to it, by the packets processed before it.
pub open spec fn credit_at(v: SpecConn, m: int) -> bool {
    credit_by(v, rx_till(v.rx_log, m), v.out_log.take(m + 1))
}

/// Everything ever sent is within the client's credit, and was when it was sent.
#[verifier::opaque]
pub open spec fn credit_ok(v: SpecConn) -> bool {
    &&& credit_by(v, v.rx_log, v.out_log)
    &&& forall|m: int| 0 <= m < v.out_log.len() ==> #[trigger] credit_at(v, m)
}

/// What was sent before datagram `n0` was within the credit when it was: no packet taken since came before it.
proof fn lemma_credit_past(old: SpecConn, new: SpecConn)
    requires
        credit_ok(old),
        old.out_log.len() <= new.out_log.len() && new.out_log.take(old.out_log.len() as int) == old.out_log,
        old.rx_log.len() <= new.rx_log.len() && new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        forall|j: int| old.rx_log.len() <= j < new.rx_log.len() ==> (#[trigger] new.rx_log[j]).sent >= old.out_log.len(),
        conn_tp_kept(old, new),
    ensures
        forall|m: int| 0 <= m < old.out_log.len() ==> #[trigger] credit_at(new, m),
{
    reveal(credit_ok);
    let tail = new.rx_log.skip(old.rx_log.len() as int);
    assert(old.rx_log + tail =~= new.rx_log);
    assert forall|m: int| 0 <= m < old.out_log.len() implies #[trigger] credit_at(new, m) by {
        assert(credit_at(old, m));
        assert forall|j: int| 0 <= j < tail.len() implies (#[trigger] tail[j]).sent > m by {
            assert(tail[j] == new.rx_log[old.rx_log.len() + j]);
        }
        lemma_rx_till_more(old.rx_log, tail, m);
        assert(new.out_log.take(m + 1) =~= old.out_log.take(m + 1));
        if old.hs.peer_tp is None {
            assert(forall|id: u64| !#[trigger] on_stream(log_frames(new.out_log.take(m + 1)), id));
        }
    }
}

/// The datagram just sent, the last, is within the credit of every packet processed.
proof fn lemma_credit_last(v: SpecConn)
    requires
        v.out_log.len() > 0,
        credit_by(v, v.rx_log, v.out_log),
        forall|j: int| 0 <= j < v.rx_log.len() ==> (#[trigger] v.rx_log[j]).sent < v.out_log.len(),
    ensures
        credit_at(v, v.out_log.len() - 1),
{
    lemma_rx_till_all(v.rx_log, v.out_log.len() - 1);
    assert(v.out_log.take(v.out_log.len() as int) =~= v.out_log);
}

/// More frames received only raise the limits.
proof fn lemma_limits_more(g: Seq<SpecFrame>, a: Seq<SpecFrame>, id: u64, b: bool, m: u64)
    ensures
        rfc_max_data(g, m) <= rfc_max_data(g + a, m),
        rfc_max_stream_data(g, id, m) <= rfc_max_stream_data(g + a, id, m),
        rfc_max_streams(g, b, m) <= rfc_max_streams(g + a, b, m),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(g + a =~= g);
    } else {
        lemma_limits_more(g, a.drop_last(), id, b, m);
        assert((g + a).drop_last() =~= g + a.drop_last());
        assert((g + a).last() == a.last());
    }
}

/// Frames that carry no stream's data add none.
proof fn lemma_no_data_more(s: Seq<SpecFrame>, a: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Stream) && !(a[i] is ResetStream),
    ensures
        rfc_high_all(s + a) == rfc_high_all(s),
        forall|id: u64| #[trigger] rfc_high(s + a, id) == rfc_high(s, id),
        forall|id: u64| #[trigger] on_stream(s + a, id) == on_stream(s, id),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(s + a =~= s);
    } else {
        let q = a.drop_last();
        lemma_no_data_more(s, q);
        assert((s + a).drop_last() =~= s + q);
        assert((s + a).last() == a[a.len() - 1]);
        assert forall|id: u64| #[trigger] rfc_high(s + a, id) == rfc_high(s, id) by {
            assert(rfc_high(s + q, id) == rfc_high(s, id));
        }
        assert forall|id: u64| #[trigger] on_stream(s + a, id) == on_stream(s, id) by {
            assert(on_stream(s + q, id) == on_stream(s, id));
        }
    }
}

proof fn lemma_no_data(s: Seq<SpecFrame>)
    requires
        no_stream_frame(s),
    ensures
        no_data(s),
{
    let e = Seq::<SpecFrame>::empty();
    assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] is Stream) && !(s[i] is ResetStream) by {
        assert(!is_stream_layer_frame(s[i]));
    }
    lemma_no_data_more(e, s);
    assert(e + s =~= s);
    assert(forall|id: u64| !on_stream(e, id));
}

/// Nothing sent yet.
pub proof fn lemma_credit_new(v: SpecConn)
    requires
        v.out_log.len() == 0,
    ensures
        credit_ok(v),
{
    reveal(credit_ok);
    let s = log_frames(v.out_log);
    assert(no_stream_frame(s));
    lemma_no_data(s);
    assert(forall|id: u64| !#[trigger] on_stream(s, id));
}

/// A step that sends nothing.
pub proof fn lemma_credit_same(old: SpecConn, new: SpecConn)
    requires
        credit_ok(old),
        new.out_log == old.out_log,
        old.rx_log.len() <= new.rx_log.len() && new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        forall|j: int| old.rx_log.len() <= j < new.rx_log.len() ==> (#[trigger] new.rx_log[j]).sent >= old.out_log.len(),
        conn_tp_kept(old, new),
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_credit_past(old, new);
    let s = log_frames(new.out_log);
    if let Some(p) = old.hs.peer_tp {
        let tail = new.rx_log.skip(old.rx_log.len() as int);
        let (g, a) = (frames_of(rx_of(old.rx_log)), frames_of(rx_of(tail)));
        assert(old.rx_log + tail =~= new.rx_log);
        lemma_rx_cat(old.rx_log, tail);
        assert(frames_of(rx_of(new.rx_log)) =~= g + a);
        lemma_limits_more(g, a, 0, false, p@.initial_max_data);
        assert forall|id: u64| #[trigger] on_stream(s, id) implies {
            &&& rfc_high(s, id) <= rfc_max_stream_data(g + a, id, tx_init(id, p@.initial_max_stream_data_bidi_local, p@.initial_max_stream_data_uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g + a, false, p@.initial_max_streams_uni)
            &&& id % 4 == 0 || id % 4 == 3
        } by {
            lemma_limits_more(g, a, id, false, tx_init(id, p@.initial_max_stream_data_bidi_local, p@.initial_max_stream_data_uni));
            lemma_limits_more(g, a, id, false, p@.initial_max_streams_uni);
        }
    } else {
        assert(forall|id: u64| !#[trigger] on_stream(s, id));
    }
}

/// An open connection sends by the credit its streams count, which is that of the frames received (`streams_tied`).
pub proof fn lemma_credit_open(old: SpecConn, v: SpecConn)
    requires
        credit_ok(old),
        v.out_log.len() == old.out_log.len() + 1 && v.out_log.take(old.out_log.len() as int) == old.out_log,
        v.rx_log == old.rx_log,
        forall|j: int| 0 <= j < v.rx_log.len() ==> (#[trigger] v.rx_log[j]).sent <= old.out_log.len(),
        conn_tp_kept(old, v),
        q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v)),
        sent_within(v),
        conn_peer_inv(v),
    ensures
        credit_ok(v),
{
    reveal(credit_ok);
    lemma_credit_now(v);
    assert(v.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_past(old, v);
    lemma_credit_last(v);
}

proof fn lemma_credit_now(v: SpecConn)
    requires
        q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v)),
        sent_within(v),
        conn_peer_inv(v),
    ensures
        credit_by(v, v.rx_log, v.out_log),
{
    reveal(q_tied);
    let (g, s) = (frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    if let Some(t) = v.streams.streams {
        reveal(streams_tied);
        reveal(sent_within);
        let (p, c) = (v.hs.peer_tp->0@, t.grants_spec());
        lemma_credits_limits(g, 0, false, p.initial_max_data);
        assert forall|id: u64| #[trigger] on_stream(s, id) implies {
            &&& rfc_high(s, id) <= rfc_max_stream_data(g, id, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g, false, p.initial_max_streams_uni)
            &&& id % 4 == 0 || id % 4 == 3
        } by {
            lemma_credits_limits(g, id, false, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni));
            lemma_credits_limits(g, id, false, p.initial_max_streams_uni);
        }
    } else {
        lemma_no_data(s);
        assert(forall|id: u64| !#[trigger] on_stream(s, id));
    }
}

proof fn lemma_close_frames(ps: Seq<SpecOutPacket>, c: (bool, u64, Seq<u8>))
    requires
        forall|i: int, j: int|
            0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> #[trigger] ps[i].frames[j] == close_frame_spec(c.0, c.1, c.2, ps[i].kind),
    ensures
        forall|i: int| 0 <= i < packets_frames(ps).len() ==> !(#[trigger] packets_frames(ps)[i] is Stream) && !(packets_frames(ps)[i] is ResetStream),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q[i].frames.len() implies #[trigger] q[i].frames[j]
            == close_frame_spec(c.0, c.1, c.2, q[i].kind) by {
            assert(ps[i].frames[j] == close_frame_spec(c.0, c.1, c.2, ps[i].kind));
        }
        lemma_close_frames(q, c);
        let (a, b) = (packets_frames(q), ps.last().frames);
        assert forall|i: int| 0 <= i < packets_frames(ps).len() implies !(#[trigger] packets_frames(ps)[i] is Stream) && !(packets_frames(ps)[i] is ResetStream) by {
            if i < a.len() {
                assert(packets_frames(ps)[i] == a[i]);
            } else {
                assert(packets_frames(ps)[i] == ps[ps.len() - 1].frames[i - a.len()]);
            }
        }
    }
}

/// A closing connection sends its close alone (§10.2.1).
pub proof fn lemma_credit_close(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        credit_ok(old),
        close_carries(old, d),
        new.out_log == old.out_log.push(d),
        new.rx_log == old.rx_log,
        new.hs.peer_tp == old.hs.peer_tp,
        forall|j: int| 0 <= j < new.rx_log.len() ==> (#[trigger] new.rx_log[j]).sent <= old.out_log.len(),
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    let (s, a) = (log_frames(old.out_log), packets_frames(d.packets));
    assert(new.out_log.drop_last() =~= old.out_log);
    lemma_close_frames(d.packets, old.v_close_spec()->0);
    lemma_no_data_more(s, a);
    assert(log_frames(new.out_log) == s + a);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_past(old, new);
    lemma_credit_last(new);
}

} // verus!
