//! What HTTP/3 had read when it closed the connection (D1 of docs/master-theorem.md): of each stream a first part of what the frames
//! carry, no less than it had read before the call, and with those bytes the code it closed with is one RFC 9114 or RFC 9204 gives
//! (`h3_ended`). After the close the connection holds no stream (`h3s_read` is said of open ones), so it is said of the frames alone.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::h3s_closes::*;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::h3s_fed::{lemma_cut_read, lemma_rx_of_at};
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::h3s_g1::lemma_rx_of_add;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_rxall::{h3s_read, h3s_read_on, h3s_rx_ok, rx_fed, rx_over};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use crate::recv_stream::*;
use crate::streams::*;
use h3::codes::H3_CLOSED_CRITICAL_STREAM;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::critical;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::uni::{kind_of_bytes, rfc_uni_stream};

verus! {

/// The first `r(x).0` bytes that the frames `fs` carry on each stream `x`.
pub open spec fn read_of(fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool)) -> spec_fn(u64) -> Seq<u8> {
    |x: u64| rfc_prefix(rfc_received(chunks_in(fs, x)), r(x).0)
}

/// Stream `x` was read up to `r(x)`: bytes that came, in order, an end only where a FIN is, and going on from what was read before
/// (`was`; nothing more of a stream read to its end).
pub open spec fn read_upto(was: (nat, bool), fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool), x: u64) -> bool {
    &&& r(x).0 <= rfc_contiguous(rfc_received(chunks_in(fs, x)))
    &&& r(x).1 ==> fin_in(fs, x, r(x).0)
    &&& was.0 <= r(x).0
    &&& was.1 ==> r(x) == was
}

/// The bytes of stream `x`, read up to `r(x)`, are in error with `c`.
pub open spec fn bytes_end(fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool), x: u64, c: u64) -> bool {
    let hd = read_of(fs, r);
    ||| x % 4 == 0 && rfc_request_stream(hd(x), r(x).1).1 == Some(ReqError::Connection(c))
    ||| x % 4 == 2 && rfc_uni_stream(hd(x), r(x).1, heard_seen(hd, x)).1 == Some(c)
}

/// The client reset stream `x`, which its bytes say is a critical one.
pub open spec fn reset_ends(fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool), x: u64) -> bool {
    x % 4 == 2 && rst_in(fs, x) && critical(kind_of_bytes(read_of(fs, r)(x)))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
/// With the streams of the frames `fs` read up to `r`, HTTP/3 ends the connection with `c`.
pub open spec fn ends_with(fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool), c: u64) -> bool {
    ||| exists|x: u64| #[trigger] bytes_end(fs, r, x, c)
    ||| c == H3_CLOSED_CRITICAL_STREAM && {
        ||| exists|x: u64| #[trigger] reset_ends(fs, r, x)
        ||| exists|e: u64| #[trigger] fs.contains(SpecFrame::StopSending { stream_id: 3, error_code: e })
    }
}

/// HTTP/3, which had read `was` of each stream, read on in what the frames `fs` carry up to `r`, and closed with `c` for it.
pub open spec fn h3_ended(was: spec_fn(u64) -> (nat, bool), fs: Seq<SpecFrame>, r: spec_fn(u64) -> (nat, bool), c: u64) -> bool {
    &&& forall|x: u64| #[trigger] read_upto(was(x), fs, r, x)
    &&& ends_with(fs, r, c)
}

/// What HTTP/3 of `v` has read of stream `x` after the first events `evs` of those the connection holds.
pub open spec fn read_after(v: SpecH3Server, evs: Seq<SpecStreamEvent>, x: u64) -> (nat, bool) {
    let f = conn_read(v.conn, x) + rx_of(evs, x);
    (data_of(f).len(), rx_over(f) && f.last() is Data)
}

/// `read_after` in the frames: `lemma_cut_read`, with the end.
#[verifier::spinoff_prover]
proof fn lemma_after_read(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, k: int, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_on(v),
        0 <= k <= v.conn.v_events_spec().len(),
    ensures
        ({
            let evs = event_views(v.conn.v_events_spec()).take(k);
            let r = read_after(v, evs, x);
            let m = rfc_received(chunks_in(fs, x));
            &&& r.0 <= rfc_contiguous(m)
            &&& r.1 ==> fin_in(fs, x, r.0)
            &&& heard_through(v.heard, evs)(x) == rfc_prefix(m, r.0)
            &&& data_of(conn_read(v.conn, x)).len() <= r.0
            &&& rx_over(conn_read(v.conn, x)) ==> rx_of(evs, x).len() == 0
        }),
{
    let all = event_views(v.conn.v_events_spec());
    let evs = all.take(k);
    lemma_cut_read(c0, v, fs, k, x);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v.conn);
    let (h, u) = (conn_rx(v.conn, x).events, rx_of(all, x));
    let (a, d) = (conn_read(v.conn, x), rx_of(evs, x));
    assert(held_on(v, x)) by { reveal(h3s_held_on) }
    lemma_heard_len(v, evs, x);
    lemma_data_of_add(a, d);
    lemma_rx_of_add(evs, all.skip(k), x);
    assert(evs + all.skip(k) =~= all);
    if rx_over(a) && u.len() > 0 {
        assert(recv_event_ok(h[a.len() - 1], x, a.len() - 1 == h.len() - 1));
        assert(h[a.len() - 1] == a.last());
    }
    if read_after(v, evs, x).1 {
        if d.len() > 0 {
            let i = lemma_last_of(evs, x);
            assert(d.last() == (a + d).last());
        } else {
            // Read to the end before: the end it was, of all the events.
            assert(a + d =~= a);
            lemma_end_there(c0, v, fs, x);
        }
    }
}

/// `heard_through`'s length is what `read_after` counts.
proof fn lemma_heard_len(v: SpecH3Server, evs: Seq<SpecStreamEvent>, x: u64)
    requires
        held_on(v, x),
    ensures
        heard_through(v.heard, evs)(x) == data_of(conn_read(v.conn, x)) + data_of(rx_of(evs, x)),
{
    crate::h3s_fed::lemma_heard_through(v.heard, evs, x);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v.conn);
}

/// Where the last event of `x` stands.
proof fn lemma_last_of(evs: Seq<SpecStreamEvent>, x: u64) -> (i: int)
    requires
        rx_of(evs, x).len() > 0,
    ensures
        0 <= i < evs.len(),
        evs[i] == rx_of(evs, x).last(),
        rx_event_id(evs[i]) == Some(x),
    decreases evs.len(),
{
    if rx_event_id(evs.last()) == Some(x) {
        evs.len() - 1
    } else {
        lemma_last_of(evs.drop_last(), x)
    }
}

/// A stream read to its FIN: a frame carries it.
proof fn lemma_end_there(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        held_on(v, x),
        rx_over(conn_read(v.conn, x)),
        conn_read(v.conn, x).last() is Data,
    ensures
        fin_in(fs, x, data_of(conn_read(v.conn, x)).len()),
{
    let r = conn_rx(v.conn, x);
    let a = conn_read(v.conn, x);
    assert(rx_run_one(c0, v.conn, fs, x)) by { reveal(conn_rx_run) }
    lemma_fresh_part(x);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v.conn);
    assert(recv_event_ok(r.events[a.len() - 1], x, a.len() - 1 == r.events.len() - 1));
    assert(a =~= r.events);
}

/// `read_after` of every stream.
pub open spec fn read_by(v: SpecH3Server, evs: Seq<SpecStreamEvent>) -> spec_fn(u64) -> (nat, bool) {
    |x: u64| read_after(v, evs, x)
}

/// One stream of `lemma_cut_ended`.
#[verifier::spinoff_prover]
proof fn lemma_cut_upto(c0: SpecConn, o: SpecH3Server, v: SpecH3Server, fs: Seq<SpecFrame>, gs: Seq<SpecFrame>, k: int, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        conn_rx_run(o.conn, v.conn, gs),
        v.conn.v_phase_spec() is Open,
        o.conn.streams.streams is Some ==> h3s_rx_ok(o) && !o.h3.v_closed(),
        h3s_held_on(v),
        0 <= k <= v.conn.v_events_spec().len(),
    ensures
        ({
            let evs = event_views(v.conn.v_events_spec()).take(k);
            &&& read_upto(h3s_read(o, x), fs, read_by(v, evs), x)
            &&& read_of(fs, read_by(v, evs))(x) == heard_through(v.heard, evs)(x)
        }),
{
    lemma_after_read(c0, v, fs, k, x);
    assert(held_on(v, x)) by { reveal(h3s_held_on) }
    lemma_was_read(o, v, gs, event_views(v.conn.v_events_spec()).take(k), x);
}

/// The event that ended it ends it by the frames.
#[verifier::spinoff_prover]
proof fn lemma_cut_with(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, k: int, c: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_on(v),
        cut_why(v.heard, event_views(v.conn.v_events_spec()), k, c),
        ({
            let evs = event_views(v.conn.v_events_spec()).take(k + 1);
            read_of(fs, read_by(v, evs)) == heard_through(v.heard, evs)
        }),
    ensures
        ends_with(fs, read_by(v, event_views(v.conn.v_events_spec()).take(k + 1)), c),
{
    let all = event_views(v.conn.v_events_spec());
    let (evs, e) = (all.take(k + 1), all[k]);
    let r = read_by(v, evs);
    assert(evs[k] == e && evs.last() == e);
    match e {
        SpecStreamEvent::Data { id, data, fin } => {
            let (a, d) = (conn_read(v.conn, id), rx_of(evs, id));
            assert(d.last() == e && (a + d).last() == e);
            assert(r(id).1 == fin);
            assert(bytes_end(fs, r, id, c));
        },
        SpecStreamEvent::Reset { id, .. } => {
            lemma_cut_read(c0, v, fs, k + 1, id);
            assert(reset_ends(fs, r, id));
        },
        SpecStreamEvent::StopSending { id, .. } => {
            lemma_cut_read(c0, v, fs, k + 1, 3);
        },
    }
}

/// What HTTP/3 had read when the events up to `k`, a reason to close with `c` (`cut_why`), were given to it, `o` being the server before
/// the call, whose streams took the frames `gs` since.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_ended(
    c0: SpecConn,
    o: SpecH3Server,
    v: SpecH3Server,
    fs: Seq<SpecFrame>,
    gs: Seq<SpecFrame>,
    k: int,
    c: u64,
) -> (r: spec_fn(u64) -> (nat, bool))
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        conn_rx_run(o.conn, v.conn, gs),
        v.conn.v_phase_spec() is Open,
        o.conn.streams.streams is Some ==> h3s_rx_ok(o) && !o.h3.v_closed(),
        h3s_held_on(v),
        cut_why(v.heard, event_views(v.conn.v_events_spec()), k, c),
    ensures
        h3_ended(|x: u64| h3s_read(o, x), fs, r, c),
{
    let evs = event_views(v.conn.v_events_spec()).take(k + 1);
    let r = read_by(v, evs);
    let was = |x: u64| h3s_read(o, x);
    let hd = heard_through(v.heard, evs);
    assert forall|x: u64| #[trigger] read_upto(was(x), fs, r, x) by {
        lemma_cut_upto(c0, o, v, fs, gs, k + 1, x);
    }
    assert(read_of(fs, r) =~= hd) by {
        assert forall|x: u64| #[trigger] read_of(fs, r)(x) == hd(x) by {
            lemma_cut_upto(c0, o, v, fs, gs, k + 1, x);
        }
    }
    lemma_cut_with(c0, v, fs, k, c);
    r
}

/// It goes on from what had been read before the call.
#[verifier::spinoff_prover]
proof fn lemma_was_read(o: SpecH3Server, v: SpecH3Server, gs: Seq<SpecFrame>, evs: Seq<SpecStreamEvent>, x: u64)
    requires
        conn_rx_run(o.conn, v.conn, gs),
        v.conn.v_phase_spec() is Open,
        o.conn.streams.streams is Some ==> h3s_rx_ok(o) && !o.h3.v_closed(),
        held_on(v, x),
        rx_over(conn_read(v.conn, x)) ==> rx_of(evs, x).len() == 0,
    ensures
        h3s_read(o, x).0 <= read_after(v, evs, x).0,
        h3s_read(o, x).1 ==> read_after(v, evs, x) == h3s_read(o, x),
{
    assert(rx_run_one(o.conn, v.conn, gs, x)) by { reveal(conn_rx_run) }
    if let Some(s) = o.conn.streams.streams {
        let none = Seq::<SpecStreamEvent>::empty();
        assert(rx_of(none, x) =~= none);
        assert(h3s_read_on(o, s, x)) by { reveal(h3s_rx_ok) }
        let (a, b, d) = (conn_read(o.conn, x), conn_read(v.conn, x), rx_of(evs, x));
        assert(a == rx_fed(o.conn, s, none, x));
        assert(b =~= a + b.skip(a.len() as int));
        lemma_data_of_add(a, b.skip(a.len() as int));
        lemma_data_of_add(b, d);
        if rx_over(a) {
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v.conn);
            let h = conn_rx(v.conn, x).events;
            let k = a.len() - 1;
            assert(h[k] == b[k] && b[k] == a[k]);
            assert(recv_event_ok(h[k], x, k == h.len() - 1));
            assert(b =~= a);
            assert(b + d =~= a);
        }
    }
}

} // verus!
