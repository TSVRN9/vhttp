//! Nothing received is left unread at rest: of an open connection that holds no stream event and has no delivery queued, HTTP/3 has
//! read of each stream every byte that the STREAM frames taken since `accept` carry in order, and its end if a FIN is there
//! (`lemma_all_read`). It is the other half of `h3s_rxrun::lemma_run_read`, which says that it read no others.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::unfold::*;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::frame::SpecFrame;
use crate::h3s_rxall::*;
use crate::reassembly::{lemma_contiguous_exists, lemma_contiguous_le, rfc_contiguous, rfc_received};
use crate::recv_stream::*;
use crate::streams::{lemma_turns_most, to_read, TURNS_MOST, chunks_in, cut_off, ev_match, fin_in, part_took, rx_of};

verus! {

/// Stream `x` of a connection with no event held and nothing queued to deliver.
#[verifier::spinoff_prover]
pub proof fn lemma_part_rests(c: SpecConn, x: u64)
    requires
        conn_inv(c),
        c.streams.streams matches Some(s) && !s.stream_backlog_spec(),
        c.streams.events.len() == 0,
    ensures
        ({
            let r = c.streams.streams->0.rx_spec(x);
            &&& r.taken == r.events.len()
            &&& !recv_ready(r)
            &&& recv_inv(x, r)
        }),
        c.streams.streams->0.wf(),
{
    let s = c.streams.streams->0;
    s.lemma_none_ready(x);
    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    let q = event_views(c.streams.events);
    assert(q =~= Seq::<SpecStreamEvent>::empty());
    reveal(ev_match);
    assert(rx_of(q, x) == recv_queued(s.rx_spec(x)));
    assert(rx_of(q, x).len() == 0);
}

/// With no event held, the application has taken what was delivered of every stream.
pub proof fn lemma_handed(c: SpecConn)
    requires
        conn_inv(c),
        c.streams.events.len() == 0,
    ensures
        forall|x: u64| (#[trigger] conn_rx(c, x)).taken == conn_rx(c, x).events.len(),
{
    assert forall|x: u64| (#[trigger] conn_rx(c, x)).taken == conn_rx(c, x).events.len() by {
        if let Some(s) = c.streams.streams {
            lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
            let q = event_views(c.streams.events);
            assert(q =~= Seq::<SpecStreamEvent>::empty());
            reveal(ev_match);
            assert(rx_of(q, x) == recv_queued(s.rx_spec(x)));
            assert(rx_of(q, x).len() == 0);
        } else {
            reveal_with_fuel(rfc_recv, 1);
        }
    }
}

/// Byte `n` of stream `x`, or its end there, came and HTTP/3 has not read it: it waits to be handed over (`streams::to_read`), and is at
/// most `TURNS_MOST` deliveries from it.
#[verifier::spinoff_prover]
pub proof fn lemma_waiting(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64, n: nat)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        conn_inv(v.conn),
        v.conn.streams.events.len() == 0,
        !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x),
        !h3s_read(v, x).1,
        h3s_read(v, x).0 <= n,
        n < rfc_contiguous(rfc_received(chunks_in(fs, x))) || h3s_read(v, x).0 == n && fin_in(fs, x, n),
    ensures
        to_read(conn_rx(v.conn, x), n),
        conn_turns(v.conn, x, n) <= TURNS_MOST,
        // RFC 9000 §4.5: one end, whichever frame said it
        forall|m: nat| #[trigger] fin_in(fs, x, m) ==> conn_rx(v.conn, x).final_size == Some(m),
{
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    lemma_handed(v.conn);
    let r = conn_rx(v.conn, x);
    let all = chunks_in(fs, x);
    assert(conn_rx(c0, x).ins + all =~= all);
    lemma_recv_inv(x, 0, Seq::empty());
    if let Some(s) = v.conn.streams.streams {
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        let e = Seq::<SpecStreamEvent>::empty();
        assert(rx_of(e, x) =~= e);
        assert(event_views(v.conn.streams.events) =~= e);
        assert(rx_fed(v.conn, s, e, x) =~= r.events);
        lemma_contiguous_exists(rfc_received(r.ins));
        assert(data_of(r.events).len() == r.delivered);
        assert(!terminal(r.state));
        lemma_turns_most(s, x, n);
    } else {
        let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
        assert(r.ins =~= Seq::<(nat, Seq<u8>)>::empty());
        assert(all =~= r.ins);
        assert(!m.contains_key(0));
        lemma_contiguous_exists(m);
        lemma_contiguous_le(m, 0);
    }
}

/// Of a stream that no reset cut off and that is not read to its end, HTTP/3 has read all the bytes that came in order, and no FIN is there.
#[verifier::spinoff_prover]
pub proof fn lemma_all_read(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        conn_inv(v.conn),
        v.conn.v_events_spec().len() == 0,
        !v.conn.v_stream_backlog(),
        !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x),
        !h3s_read(v, x).1,
    ensures
        h3s_read(v, x).0 == rfc_contiguous(rfc_received(chunks_in(fs, x))),
        !fin_in(fs, x, h3s_read(v, x).0),
{
    lemma_unfold_v_events_spec(v.conn);
    lemma_unfold_v_stream_backlog(v.conn);
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    let r = conn_rx(v.conn, x);
    let all = chunks_in(fs, x);
    assert(conn_rx(c0, x).ins + all =~= all);
    lemma_recv_inv(x, 0, Seq::empty());
    if v.conn.streams.streams is Some {
        lemma_part_rests(v.conn, x);
        let e = Seq::<SpecStreamEvent>::empty();
        assert(rx_of(e, x) =~= e);
        assert(event_views(v.conn.streams.events) =~= e);
        assert(rx_fed(v.conn, v.conn.streams.streams->0, e, x) =~= r.events);
        lemma_contiguous_exists(rfc_received(r.ins));
        assert(data_of(r.events).len() == r.delivered);
        assert(!terminal(r.state));
    } else {
        let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
        assert(r.ins =~= Seq::<(nat, Seq<u8>)>::empty());
        assert(all =~= r.ins);
        assert(!m.contains_key(0));
        lemma_contiguous_exists(m);
        lemma_contiguous_le(m, 0);
    }
}

} // verus!
