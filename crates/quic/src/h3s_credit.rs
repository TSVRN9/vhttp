//! RFC 9000 §4.2 at rest: of an open connection that holds no stream event, has no delivery queued and owes no frame, the client can
//! send on. What it sent is read and its credit given back (`lemma_part_back`), so a limit it used up would have been raised
//! (`lemma_not_full`, `lemma_window_not_full`): only the largest limit there is stands.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::unfold::*;
use crate::frame::SpecFrame;
use crate::h3s_rest::lemma_part_rests;
use crate::reassembly::{lemma_contiguous_exists, lemma_contiguous_le, rfc_contiguous, rfc_received};
use crate::recv_stream::*;
use crate::streams::{all_here, chunks_in, lemma_all_back, lemma_data_told, lemma_window_told, Streams};
use wire::varint::VARINT_MAX;

verus! {

/// How many bytes of stream `x` the frames `fs` have in order.
pub open spec fn in_order(fs: Seq<SpecFrame>, x: u64) -> nat {
    rfc_contiguous(rfc_received(chunks_in(fs, x)))
}

/// An open connection that took the frames `fs` since `accept`, at rest.
pub open spec fn rests(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>) -> bool {
    &&& c0.streams.streams is None
    &&& conn_rx_run(c0, c, fs)
    &&& c.v_phase_spec() is Open
    &&& conn_inv(c)
    &&& c.v_events_spec().len() == 0
    &&& !c.v_stream_backlog()
    &&& c.streams.streams is Some
}

/// Every byte of stream `x` that is there in order is read, and once all it sent is, or it was reset, all its credit is given back.
#[verifier::spinoff_prover]
pub proof fn lemma_part_back(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>, x: u64)
    requires
        rests(c0, c, fs),
    ensures
        ({
            let r = c.streams.streams->0.rx_spec(x);
            &&& r.final_size is None ==> polled(r) == in_order(fs, x)
            &&& all_here(r) || counted(r) <= in_order(fs, x) ==> credited(r) == counted(r)
        }),
{
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_stream_backlog(c);
    assert(rx_run_one(c0, c, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    let r = conn_rx(c, x);
    let all = chunks_in(fs, x);
    assert(conn_rx(c0, x).ins + all =~= all);
    lemma_recv_inv(x, 0, Seq::empty());
    lemma_part_rests(c, x);
    assert(recv_queued(r) =~= Seq::<SpecStreamEvent>::empty());
    assert(r.events.take(r.taken as int) =~= r.events);
    assert(data_of(r.events).len() == r.delivered);
}

/// The client has not used up the connection's credit, if nothing it sent is missing, unless there is no more to give.
#[verifier::spinoff_prover]
pub proof fn lemma_not_full(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>)
    requires
        rests(c0, c, fs),
        c.v_owed_clear(),
        c.streams.streams->0.init_max_data() > 0,
        forall|x: u64| all_here(#[trigger] c.streams.streams->0.rx_spec(x)) || counted(c.streams.streams->0.rx_spec(x)) <= in_order(fs, x),
    ensures
        ({
            let t = c.streams.streams->0;
            t.conn_credit() < t.conn_recv_spec().limit_spec() || t.conn_recv_spec().limit_spec() == VARINT_MAX
        }),
{
    let t = c.streams.streams->0;
    lemma_unfold_v_owed_clear(c);
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_stream_backlog(c);
    assert(t.wf()) by {
        lemma_part_rests(c, 0);
    }
    assert forall|x: u64| #[trigger] credited(t.rx_spec(x)) == counted(t.rx_spec(x)) by {
        lemma_part_back(c0, c, fs, x);
    }
    lemma_all_back(t);
    lemma_data_told(t);
}

/// Nor that of stream `x`, whose end is not known and which we did not stop, if all it may send is here in order.
#[verifier::spinoff_prover]
pub proof fn lemma_window_not_full(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>, x: u64)
    requires
        rests(c0, c, fs),
        c.v_owed_clear(),
        c.streams.streams->0.rx_window(x) > 0,
        c.streams.streams->0.rx_trace(x).len() > 0,
        c.streams.streams->0.rx_spec(x).stop is None,
        c.streams.streams->0.rx_spec(x).final_size is None,
    ensures
        ({
            let r = c.streams.streams->0.rx_spec(x);
            in_order(fs, x) < r.limit || r.limit >= VARINT_MAX
        }),
{
    let t = c.streams.streams->0;
    lemma_unfold_v_owed_clear(c);
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_stream_backlog(c);
    assert(t.wf()) by {
        lemma_part_rests(c, 0);
    }
    lemma_part_back(c0, c, fs, x);
    lemma_window_told(t, x);
}

} // verus!
