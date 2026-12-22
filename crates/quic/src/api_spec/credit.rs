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
    &&& forall|id: u64| #[trigger] rfc_high(s, id) > 0 ==> {
        &&& rfc_high(s, id) <= rfc_max_stream_data(g, id, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni))
        &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g, false, p.initial_max_streams_uni)
        &&& id % 4 == 0 || id % 4 == 3
    }
}

/// `s` carries no stream's data.
pub open spec fn no_data(s: Seq<SpecFrame>) -> bool {
    rfc_high_all(s) == 0 && forall|id: u64| #[trigger] rfc_high(s, id) == 0
}

/// Everything ever sent is within the client's credit; before its transport parameters are known, no data was sent.
#[verifier::opaque]
pub open spec fn credit_ok(v: SpecConn) -> bool {
    match v.hs.peer_tp {
        Some(p) => within_credit(p@, frames_of(rx_of(v.rx_log)), log_frames(v.out_log)),
        None => no_data(log_frames(v.out_log)),
    }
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
    assert(forall|id: u64| rfc_high(e, id) == 0);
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
    assert(forall|id: u64| #[trigger] rfc_high(s, id) == 0);
}

/// A step that sends nothing.
pub proof fn lemma_credit_same(old: SpecConn, new: SpecConn)
    requires
        credit_ok(old),
        new.out_log == old.out_log,
        old.rx_log.len() <= new.rx_log.len() && new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        conn_tp_kept(old, new),
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    let s = log_frames(new.out_log);
    if let Some(p) = old.hs.peer_tp {
        let tail = new.rx_log.skip(old.rx_log.len() as int);
        let (g, a) = (frames_of(rx_of(old.rx_log)), frames_of(rx_of(tail)));
        assert(old.rx_log + tail =~= new.rx_log);
        lemma_rx_cat(old.rx_log, tail);
        assert(frames_of(rx_of(new.rx_log)) =~= g + a);
        lemma_limits_more(g, a, 0, false, p@.initial_max_data);
        assert forall|id: u64| #[trigger] rfc_high(s, id) > 0 implies {
            &&& rfc_high(s, id) <= rfc_max_stream_data(g + a, id, tx_init(id, p@.initial_max_stream_data_bidi_local, p@.initial_max_stream_data_uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g + a, false, p@.initial_max_streams_uni)
            &&& id % 4 == 0 || id % 4 == 3
        } by {
            lemma_limits_more(g, a, id, false, tx_init(id, p@.initial_max_stream_data_bidi_local, p@.initial_max_stream_data_uni));
            lemma_limits_more(g, a, id, false, p@.initial_max_streams_uni);
        }
    } else {
        assert(forall|id: u64| #[trigger] rfc_high(s, id) == 0);
    }
}

/// An open connection sends by the credit its streams count, which is that of the frames received (`streams_tied`).
pub proof fn lemma_credit_open(v: SpecConn)
    requires
        q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v)),
        sent_within(v),
        conn_peer_inv(v),
    ensures
        credit_ok(v),
{
    reveal(credit_ok);
    reveal(q_tied);
    let (g, s) = (frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    if let Some(t) = v.streams.streams {
        reveal(streams_tied);
        reveal(sent_within);
        let (p, c) = (v.hs.peer_tp->0@, t.grants_spec());
        lemma_credits_limits(g, 0, false, p.initial_max_data);
        assert forall|id: u64| #[trigger] rfc_high(s, id) > 0 implies {
            &&& rfc_high(s, id) <= rfc_max_stream_data(g, id, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g, false, p.initial_max_streams_uni)
            &&& id % 4 == 0 || id % 4 == 3
        } by {
            lemma_credits_limits(g, id, false, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni));
            lemma_credits_limits(g, id, false, p.initial_max_streams_uni);
        }
    } else {
        lemma_no_data(s);
        assert(forall|id: u64| #[trigger] rfc_high(s, id) == 0);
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
    ensures
        credit_ok(new),
{
    reveal(credit_ok);
    let (s, a) = (log_frames(old.out_log), packets_frames(d.packets));
    assert(new.out_log.drop_last() =~= old.out_log);
    lemma_close_frames(d.packets, old.v_close_spec()->0);
    lemma_no_data_more(s, a);
    assert(log_frames(new.out_log) == s + a);
}

} // verus!
