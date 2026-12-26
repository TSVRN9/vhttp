//! D2 for a critical stream closed by a frame (RFC 9114 §6.2.1, RFC 9204 §4.2), over the server's own lives: of an open connection no RESET_STREAM
//! cut a critical stream of the client's short, and no STOP_SENDING came for our control stream (`master::critical_ends`). HTTP/3 was told all that
//! the streams have for it (quictls `h3_on`), and it closes for either; before it starts the client's packets hold neither frame
//! (quictls `plain_early`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::h3_run::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::master::*;
use crate::master::stopped_by;
use crate::theorem::*;
use h3::conn::critical;
use h3::uni::kind_of_bytes;
use quic::frame::SpecFrame;
use quic::h3s_cut::read_of;
use quic::h3s_fine::{lemma_control_wanted, lemma_critical_whole};
use quic::permitted::gives_up;
use quic::reassembly::{rfc_contiguous, rfc_received};
use quic::recv_stream::rfc_recv;
use quic::streams::{chunks_in, cut_off, end_at, had_all, is_rst, stop_asked};
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::{h3_on, SpecQuicServer};
use quictls::glue::TlsCall;
use quictls::plain_early::{kept_on, lemma_kept_on};

verus! {

/// By the frames of the log, no critical stream of the client's, by what the acts read of it, was cut off, and our control stream was not refused.
#[verifier::opaque]
pub open spec fn uncut(log: Seq<TlsCall>, r: spec_fn(u64) -> (nat, bool)) -> bool {
    let fs = got_frames(log, 0);
    &&& forall|x: u64| x % 4 == 2 && critical(kind_of_bytes(#[trigger] read_of(fs, r)(x))) ==> !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x)
    &&& !stop_asked(fs, 3)
}

/// Before HTTP/3 started no such frame came at all.
#[verifier::spinoff_prover]
proof fn lemma_early_uncut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, r: spec_fn(u64) -> (nat, bool))
    requires
        slot_told(h, cfg, l, q),
        h3_on(q),
        q.h3s.conn.v_phase_spec() is Open,
        !q.h3s.started,
    ensures
        uncut(q.log, r),
{
    reveal(h3_on);
    assert(kept_on(q.log)) by {
        reveal(told_by);
        lemma_kept_on(q.tls, q.log);
    }
    reveal(kept_on);
    reveal(uncut);
    reveal(cut_off);
    let fs = got_frames(q.log, 0);
    assert forall|i: int, x: u64| 0 <= i < fs.len() implies !#[trigger] is_rst(fs[i], x) by {
        assert(!gives_up(fs[i]));
    }
}

/// An open connection's log.
#[verifier::spinoff_prover]
pub proof fn lemma_open_uncut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, r: spec_fn(u64) -> (nat, bool))
    requires
        slot_told(h, cfg, l, q),
        h3_on(q),
        q.h3s.conn.v_phase_spec() is Open,
        quic::h3_server_api::h3s_held_ok(q.h3s),
        streams_took_log(q.h3s.conn, q.log),
        forall|x: u64| x % 4 == 2 ==> #[trigger] read_of(got_frames(q.log, 0), r)(x) == q.h3s.v_heard(x),
    ensures
        uncut(q.log, r),
{
    if q.h3s.started {
        reveal(streams_took_log);
        let fs = got_frames(q.log, 0);
        let c0 = choose|c0: quic::api_spec::conn_view::SpecConn| c0.streams.streams is None && #[trigger] quic::api_spec::conn_rx::conn_rx_run(c0, q.h3s.conn, fs);
        assert(q.h3s.conn.streams.events.len() == 0) by { reveal(h3_on) }
        lemma_control_wanted(c0, q.h3s, fs);
        assert forall|x: u64| x % 4 == 2 && critical(kind_of_bytes(#[trigger] read_of(fs, r)(x))) implies !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x) by {
            lemma_critical_whole(c0, q.h3s, fs, x);
        }
        reveal(uncut);
    } else {
        lemma_early_uncut(h, cfg, l, q, r);
    }
}

/// A stream whole by the acts' frames was so in the connection.
#[verifier::spinoff_prover]
proof fn lemma_whole_bare(g: Seq<Fr>, x: u64)
    requires
        had_all(rfc_recv(x, 0, Seq::empty()), bare(g), x),
    ensures
        whole_in(g, x),
{
    let r0 = rfc_recv(x, 0, Seq::empty());
    let n = choose|n: nat| #[trigger] end_at(r0, bare(g), x, n) && n <= rfc_contiguous(rfc_received(r0.ins + chunks_in(bare(g), x)));
    assert(r0.ins + chunks_in(bare(g), x) =~= chunks_in(bare(g), x));
    lemma_bare_end(g, x, n);
    lemma_bare_chunks(g, x);
    assert(bytes_in(g, x).len() == rfc_contiguous(rfc_received(chunks_in(bare(g), x))));
    assert(ended_at(g, x, n));
}

/// And the other way.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_had(g: Seq<Fr>, x: u64)
    requires
        whole_in(g, x),
    ensures
        had_all(rfc_recv(x, 0, Seq::empty()), bare(g), x),
{
    let r0 = rfc_recv(x, 0, Seq::empty());
    let n = choose|n: nat| #[trigger] ended_at(g, x, n) && n <= bytes_in(g, x).len();
    assert(r0.ins + chunks_in(bare(g), x) =~= chunks_in(bare(g), x));
    lemma_bare_end(g, x, n);
    lemma_bare_chunks(g, x);
    assert(bytes_in(g, x).len() == rfc_contiguous(rfc_received(chunks_in(bare(g), x))));
    assert(end_at(r0, bare(g), x, n));
}

/// A stream cut short by the acts' frames was cut off in the connection.
#[verifier::spinoff_prover]
proof fn lemma_cut_bare(g: Seq<Fr>, x: u64)
    requires
        reset_early(g, x),
    ensures
        cut_off(rfc_recv(x, 0, Seq::empty()), bare(g), x),
{
    let fs = bare(g);
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == x) && !whole_in(
        g.take(i), x);
    assert(fs[i] == g[i].f);
    assert(is_rst(fs[i], x));
    assert(fs.take(i) =~= bare(g.take(i)));
    if had_all(rfc_recv(x, 0, Seq::empty()), fs.take(i), x) {
        lemma_whole_bare(g.take(i), x);
    }
    reveal(cut_off);
}

/// Then no critical stream's closing must end the life.
#[verifier::spinoff_prover]
pub proof fn lemma_uncut_judged(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, r: spec_fn(u64) -> (nat, bool))
    requires
        uncut(log, r),
        got_frames(log, 0) == bare(frames_in(h, a)),
        forall|y: u64| #[trigger] read_of(got_frames(log, 0), r)(y) == read_bytes(h, a, y),
    ensures
        !critical_ends(h, a),
{
    reveal(uncut);
    let (g, fs) = (frames_in(h, a), got_frames(log, 0));
    if stopped_by(g, 3) {
        let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == 3);
        assert(fs[i] == g[i].f);
        assert(stop_asked(fs, 3));
    }
    assert forall|x: u64| x % 4 == 2 && #[trigger] reset_early(g, x) implies !critical(kind_of_bytes(read_bytes(h, a, x))) by {
        lemma_cut_bare(g, x);
        assert(read_of(fs, r)(x) == read_bytes(h, a, x));
    }
}

} // verus!
