//! Flow control of what we send (RFC 9000 §4), over the packets received (`SpecConn::rx_log`), the datagrams sent
//! (`SpecConn::out_log`) and the client's transport parameters only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::{RxPkt, SpecConn};
use crate::api_spec::grants::*;
use crate::api_spec::p9c::{close_carries, close_frame_spec};
use crate::conn::{conn_peer_inv, peer_tp_stands, rxq_of, sent_frames};
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::lifecycle::Phase;
use crate::rfc_close::{credit_rises, streams_tied};
use crate::rfc_conn::{ends_of, frames_of, lemma_rx_cat, log_frames, no_stream_frame, q_tied, rx_of};
use crate::streams::{end_counted, ends_counted, grants_from, is_stream_layer_frame, lemma_rise_cat, lemma_rise_plain, tx_init, Streams};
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

/// Everything ever sent is within the client's credit, and was when it was sent; and the credit we gave only rose.
#[verifier::opaque]
pub open spec fn credit_ok(v: SpecConn) -> bool {
    &&& credit_by(v, v.rx_log, v.out_log)
    &&& forall|j: int| 0 <= j < v.rx_log.len() ==> (#[trigger] v.rx_log[j]).sent <= v.out_log.len()
    &&& forall|m: int| 0 <= m < v.out_log.len() ==> #[trigger] credit_at(v, m)
    &&& credit_rises(ends_of(v).us, log_frames(v.out_log))
}

/// Frames of no stream's layer sent after those that rose.
proof fn lemma_rises_plain(p: SpecTp, s: Seq<SpecFrame>, a: Seq<SpecFrame>)
    requires
        s.len() == 0 || credit_rises(p, s),
        no_stream_frame(a),
    ensures
        credit_rises(p, s + a),
{
    let w = |j: u64| if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni } as nat;
    let m = |b: bool| if b { p.initial_max_streams_bidi } else { p.initial_max_streams_uni };
    lemma_rise_cat(p.initial_max_data, w, m, s, a);
    lemma_rise_plain(
        crate::streams::max_data_after(p.initial_max_data, s),
        |j: u64| crate::streams::max_stream_data_after(j, w(j), s),
        |b: bool| crate::streams::max_streams_after(b, m(b), s),
        a,
    );
}

/// What was sent before datagram `n0` was within the credit when it was: no packet taken since came before it.
proof fn lemma_credit_past(old: SpecConn, new: SpecConn)
    requires
        credit_ok(old),
        old.out_log.len() <= new.out_log.len() && new.out_log.take(old.out_log.len() as int) == old.out_log,
        old.rx_log.len() <= new.rx_log.len() && new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        forall|j: int| old.rx_log.len() <= j < new.rx_log.len() ==> (#[trigger] new.rx_log[j]).sent >= old.out_log.len(),
        peer_tp_stands(old, new),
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
        v.rx_log.len() == 0,
    ensures
        credit_ok(v),
{
    reveal(credit_ok);
    let s = log_frames(v.out_log);
    assert(no_stream_frame(s));
    lemma_no_data(s);
    assert(forall|id: u64| !#[trigger] on_stream(s, id));
    lemma_rises_plain(ends_of(v).us, Seq::empty(), s);
    assert(Seq::empty() + s =~= s);
}

/// A step that sends nothing.
pub proof fn lemma_credit_same(old: SpecConn, new: SpecConn)
    requires
        credit_ok(old),
        new.out_log == old.out_log,
        old.rx_log.len() <= new.rx_log.len() && new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        forall|j: int| old.rx_log.len() <= j < new.rx_log.len() ==> (#[trigger] new.rx_log[j]).sent == old.out_log.len(),
        peer_tp_stands(old, new),
        ends_of(new).us == ends_of(old).us,
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_credit_past(old, new);
    assert forall|j: int| 0 <= j < new.rx_log.len() implies (#[trigger] new.rx_log[j]).sent <= new.out_log.len() by {
        if j < old.rx_log.len() {
            assert(new.rx_log.take(old.rx_log.len() as int)[j] == old.rx_log[j]);
        }
    }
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

/// What the streams count sent is within the client's credit as they hold it (`Streams::lemma_send_limits`).
proof fn lemma_counted_high(t: Streams, s: Seq<SpecFrame>)
    requires
        t.wf(),
        ends_counted(t, s),
    ensures
        ({
            let g = t.grants_spec();
            &&& rfc_high_all(s) <= rfc_max_data(g.fs, g.data)
            &&& forall|id: u64| #[trigger] on_stream(s, id) ==> {
                &&& rfc_high(s, id) <= rfc_max_stream_data(g.fs, id, tx_init(id, g.bidi, g.uni))
                &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g.fs, false, g.streams)
                &&& id % 4 == 0 || id % 4 == 3
            }
        }),
{
    t.lemma_send_limits();
    reveal(end_counted);
    let e = t.ends_spec();
    assert forall|id: u64| #[trigger] on_stream(s, id) implies e.contains_key(id) && rfc_high(s, id) <= e[id] by {
        let i = lemma_on_where(s, id);
        assert(end_counted(t, s[i]));
        assert forall|k: int| 0 <= k < s.len() implies end_on(#[trigger] s[k], id) <= e[id] by {
            assert(end_counted(t, s[k]));
        }
        lemma_high_le(s, id, e[id]);
    }
    assert forall|id: u64| #[trigger] rfc_high(s, id) > 0 implies e.contains_key(id) && rfc_high(s, id) <= e[id] by {
        lemma_on_high(s, id);
    }
    lemma_high_all(s, e);
}

/// An open connection sends by the credit its streams count, which is that of the frames received (`streams_tied`).
pub proof fn lemma_credit_open(old: SpecConn, v: SpecConn)
    requires
        credit_ok(old),
        v.out_log.len() == old.out_log.len() + 1 && v.out_log.take(old.out_log.len() as int) == old.out_log,
        v.rx_log == old.rx_log,
        peer_tp_stands(old, v),
        q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v)),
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
        conn_peer_inv(v),
    ensures
        credit_by(v, v.rx_log, v.out_log),
        credit_rises(ends_of(v).us, log_frames(v.out_log)),
{
    reveal(q_tied);
    let (g, s) = (frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    if let Some(t) = v.streams.streams {
        reveal(streams_tied);
        let (p, c) = (v.hs.peer_tp->0@, t.grants_spec());
        lemma_counted_high(t, s);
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
        lemma_rises_plain(ends_of(v).us, Seq::empty(), s);
        assert(Seq::empty() + s =~= s);
    }
}

/// An open connection sent MAX_STREAM_DATA only for streams that the client opened (`rfc_close::credit_asked`).
#[verifier::spinoff_prover]
pub proof fn lemma_credit_asked(v: SpecConn)
    requires
        crate::rfc_conn::conn_tied(v),
        v.v_phase_spec() is Open,
    ensures
        crate::rfc_close::credit_asked(frames_of(rx_of(v.rx_log)), log_frames(v.out_log)),
{
    reveal(q_tied);
    reveal(streams_tied);
    reveal(crate::rfc_close::credit_asked);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
/// The client's transport parameters and the MAX_STREAMS frames received allow us fewer unidirectional streams than HTTP/3 needs.
pub open spec fn few_uni(v: SpecConn) -> bool {
    v.hs.peer_tp matches Some(p) && rfc_max_streams(frames_of(rx_of(v.rx_log)), false, p@.initial_max_streams_uni) < h3::limits::MIN_PEER_UNI_STREAMS
}

/// The limit that an open connection's streams hold is the one that the client gave.
#[verifier::spinoff_prover]
pub proof fn lemma_few_uni(v: SpecConn)
    requires
        crate::rfc_conn::conn_tied(v),
        conn_peer_inv(v),
        v.v_phase_spec() is Open,
        v.streams.streams matches Some(t) && t.ids_spec().local_uni_limit_spec() < h3::limits::MIN_PEER_UNI_STREAMS,
    ensures
        few_uni(v),
{
    reveal(q_tied);
    reveal(streams_tied);
    let (g, t, p) = (frames_of(rx_of(v.rx_log)), v.streams.streams->0, v.hs.peer_tp->0@);
    t.lemma_send_limits();
    lemma_credits_limits(g, 0, false, p.initial_max_streams_uni);
}

/// A client that allows three is not one of those.
pub proof fn lemma_few_uni_rejects(v: SpecConn, p: crate::tp::TransportParams)
    requires
        v.hs.peer_tp == Some(p),
        p@.initial_max_streams_uni >= h3::limits::MIN_PEER_UNI_STREAMS,
    ensures
        !few_uni(v),
{
    lemma_limits_more(Seq::empty(), frames_of(rx_of(v.rx_log)), 0, false, p@.initial_max_streams_uni);
    assert(Seq::<SpecFrame>::empty() + frames_of(rx_of(v.rx_log)) =~= frames_of(rx_of(v.rx_log)));
}

proof fn lemma_close_frames(ps: Seq<SpecOutPacket>, c: (bool, u64, Seq<u8>))
    requires
        forall|i: int, j: int|
            0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> #[trigger] ps[i].frames[j] == close_frame_spec(c.0, c.1, c.2, ps[i].kind),
    ensures
        no_stream_frame(sent_frames(ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q[i].frames.len() implies #[trigger] q[i].frames[j]
            == close_frame_spec(c.0, c.1, c.2, q[i].kind) by {
            assert(ps[i].frames[j] == close_frame_spec(c.0, c.1, c.2, ps[i].kind));
        }
        lemma_close_frames(q, c);
        let (a, b) = (sent_frames(q), ps.last().frames);
        assert forall|i: int| 0 <= i < sent_frames(ps).len() implies !is_stream_layer_frame(#[trigger] sent_frames(ps)[i]) by {
            if i < a.len() {
                assert(sent_frames(ps)[i] == a[i]);
            } else {
                assert(sent_frames(ps)[i] == ps[ps.len() - 1].frames[i - a.len()]);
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
        ends_of(new).us == ends_of(old).us,
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    let (s, a) = (log_frames(old.out_log), sent_frames(d.packets));
    assert(new.out_log.drop_last() =~= old.out_log);
    lemma_close_frames(d.packets, old.v_close_spec()->0);
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Stream) && !(a[i] is ResetStream) by {
        assert(!is_stream_layer_frame(a[i]));
    }
    lemma_no_data_more(s, a);
    lemma_rises_plain(ends_of(old).us, s, a);
    assert(log_frames(new.out_log) == s + a);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_past(old, new);
    lemma_credit_last(new);
}

/// A connection that sent data past what the packets it processed allow is refused, whatever its own books say.
pub proof fn lemma_past_credit_rejects(v: SpecConn, p: crate::tp::TransportParams)
    requires
        v.hs.peer_tp == Some(p),
        rfc_high_all(log_frames(v.out_log)) > rfc_max_data(frames_of(rx_of(v.rx_log)), p@.initial_max_data),
    ensures
        !credit_ok(v),
{
    reveal(credit_ok);
}

/// So is a datagram sent before the credit for it came: `m`'s data counts by the packets processed before `m` only.
pub proof fn lemma_early_send_rejects(v: SpecConn, p: crate::tp::TransportParams, m: int)
    requires
        v.hs.peer_tp == Some(p),
        0 <= m < v.out_log.len(),
        rfc_high_all(log_frames(v.out_log.take(m + 1))) > rfc_max_data(frames_of(rx_of(rx_till(v.rx_log, m))), p@.initial_max_data),
    ensures
        !credit_ok(v),
{
    reveal(credit_ok);
    if credit_ok(v) {
        assert(credit_at(v, m));
    }
}

/// Data on a stream above its own limit, and a stream opened past MAX_STREAMS or by the client's number.
pub proof fn lemma_stream_past_credit_rejects(v: SpecConn, p: crate::tp::TransportParams, id: u64)
    requires
        v.hs.peer_tp == Some(p),
        on_stream(log_frames(v.out_log), id),
        ({
            let g = frames_of(rx_of(v.rx_log));
            ||| rfc_high(log_frames(v.out_log), id) > rfc_max_stream_data(g, id, tx_init(id, p@.initial_max_stream_data_bidi_local, p@.initial_max_stream_data_uni))
            ||| id % 4 == 3 && id / 4 >= rfc_max_streams(g, false, p@.initial_max_streams_uni)
            ||| id % 4 == 1 || id % 4 == 2
        }),
    ensures
        !credit_ok(v),
{
    reveal(credit_ok);
}

} // verus!
