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
use crate::streams::{chunks_in, cut_off, ev_match, fin_in, part_took, rx_of};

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
