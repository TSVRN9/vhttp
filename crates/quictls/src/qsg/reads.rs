//! Master clause A1 across the server's calls (RFC 9000 §2.2, RFC 9114 §4.1): each call keeps what was read of every
//! stream (`conn_rx_run`), and only `receive`, `accept` and the stash's refeed take frames, those of the packets they
//! opened and processed (`v_dgram_took`). `lemma_rx_run_trans` composes the calls, so over a run HTTP/3 has read a
//! prefix of what the frames taken carry, in order (`quic::h3s_rxrun::lemma_run_read`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::h3s_whyrun::{lemma_run_why, resets_reasoned};
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_streams_view};
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_datagram_step, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::conn::taken_frames;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxrun::lemma_run_read;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in};
#[allow(unused_imports)]
use quic::tp::TransportParams;
#[allow(unused_imports)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::rx_over;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::largest3;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::opens_1rtt;
#[cfg(verus_keep_ghost)]
use quic::streams::{end_took, ev_pushed, lemma_chunks_none, part_took, peer_rx, peer_step, reset_took, rx_of, rx_took, streams_took};
#[cfg(verus_keep_ghost)]
use quic::h3s_g1::lemma_rx_of_add;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::{event_views, SpecStreamEvent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_dgram_took;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::pass_due;

verus! {

/// The packets one pass of a datagram opened, and which of them were processed (RFC 9000 §12.3: a number once only).
pub struct Took {
    pub ps: Seq<SpecPlain>,
    pub took: Seq<bool>,
}

pub open spec fn took_none() -> Took {
    Took { ps: Seq::empty(), took: Seq::empty() }
}

impl Took {
    /// The frames processed, in order.
    pub open spec fn frames(self) -> Seq<SpecFrame> {
        taken_frames(self.ps, self.took)
    }
}

/// The frames of a call's two passes: the datagram's, then its refeed's (RFC 9001 §5.7).
pub open spec fn both_frames(a: Took, b: Took) -> Seq<SpecFrame> {
    a.frames() + b.frames()
}

pub proof fn lemma_none_frames()
    ensures
        took_none().frames() == Seq::<SpecFrame>::empty(),
{
    assert(took_none().frames() =~= Seq::<SpecFrame>::empty());
}

/// `settle` takes no frame: h3's pump, then at most `crypto_drop` on a connection not open.
pub proof fn lemma_reads_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        conn_rx_run(o.h3s.conn, n.h3s.conn, Seq::empty()),
{
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m)
        && (n.h3s == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    if n.h3s != m {
        reveal(conn_rx_run);
    }
}

/// AEAD_LIMIT_REACHED's check: nothing, or a close.
pub proof fn lemma_reads_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now) || qs_poll_close(o, n, now),
    ensures
        conn_rx_run(o.h3s.conn, n.h3s.conn, Seq::empty()),
        conn_read_still(o.h3s.conn, n.h3s.conn),
{
    if n == o {
        lemma_still_refl(o.h3s.conn);
        lemma_rx_run_refl(o.h3s.conn);
    } else {
        lemma_rx_run_op(o.h3s.conn, n.h3s.conn, None, None, None);
    }
}

/// `on_reset_candidate`'s step on the reset tail, or none.
proof fn lemma_reads_tail(o: SpecConn, n: SpecConn, tail: Option<Seq<u8>>, now: u64)
    requires
        match tail {
            Some(t) => conn_step_on_reset_candidate(o, n, t, now),
            None => n == o,
        },
    ensures
        conn_rx_run(o, n, Seq::empty()),
{
    if tail is Some {
        lemma_rx_run_op(o, n, None, None, None);
    } else {
        lemma_rx_run_refl(o);
    }
}

/// `fs`, then nothing more.
pub(crate) proof fn lemma_then_quiet(a: SpecConn, b: SpecConn, c: SpecConn, fs: Seq<SpecFrame>)
    requires
        conn_rx_run(a, b, fs),
        conn_rx_run(b, c, Seq::empty()),
    ensures
        conn_rx_run(a, c, fs),
{
    lemma_rx_run_trans(a, b, c, fs, Seq::empty());
    assert(fs + Seq::<SpecFrame>::empty() =~= fs);
}

/// What the passes behind `on_datagram`'s open of `d` from `off` on: each packet its keys open there (RFC 9000 §12.2).
#[verifier::opaque]
pub open spec fn behind(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64, off: nat,
    kp: Option<SpecKeyPhase>, f: nat) -> Seq<SpecPlain>
    decreases d.len() - off,
{
    if off < d.len() && !rx_over(kp, f) {
        let r = open_next_kp(PassCx { d, path: 0, keys, largest, nn, now, pto, rand: Seq::empty() }, off, kp, f);
        if off < r.4 <= d.len() {
            r.0 + behind(d, keys, largest, nn, now, pto, r.4, r.2, r.3)
        } else {
            r.0
        }
    } else {
        Seq::empty()
    }
}

/// With no key phase, a packet opens the same whatever the times and the next keys, and none begins.
#[verifier::spinoff_prover]
proof fn lemma_unprotect_none(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64,
    pto: u64, nn2: SpecKeyPair, now2: u64, pto2: u64)
    ensures
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto) == rfc_unprotect_kp(b, keys, None, f, largest, nn2, now2, pto2),
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto).1 is None,
{
    hide(quic::protect::rfc_open);
    hide(quic::header::rfc_header);
    hide(quic::api_spec::p4d::rfc_open_1rtt);
    hide(quic::api_spec::p4d_pipe::kp_rx_next);
}

/// With no key phase, neither the times nor the next keys are read.
proof fn lemma_behind_none(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64,
    nn2: SpecKeyPair, now2: u64, pto2: u64, off: nat, f: nat)
    ensures
        behind(d, keys, largest, nn, now, pto, off, None, f) == behind(d, keys, largest, nn2, now2, pto2, off, None, f),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    reveal_with_fuel(behind, 2);
    if off < d.len() && !rx_over(None, f) {
        let w = PassCx { d, path: 0, keys, largest, nn, now, pto, rand: Seq::empty() };
        let w2 = PassCx { nn: nn2, now: now2, pto: pto2, ..w };
        lemma_unprotect_none(d.skip(off as int), keys, f, largest, nn, now, pto, nn2, now2, pto2);
        let r = open_next_kp(w, off, None, f);
        assert(open_next_kp(w2, off, None, f) == r && r.2 is None);
        if off < r.4 <= d.len() {
            lemma_behind_none(d, keys, largest, nn, now, pto, nn2, now2, pto2, r.4, r.3);
        }
    }
}

/// The frames of the marked packets of `a`, then of `b`.
proof fn lemma_taken_prefix(a: Seq<SpecPlain>, b: Seq<SpecPlain>, s: Seq<bool>)
    requires
        s.len() <= a.len(),
    ensures
        taken_frames(a + b, s) == taken_frames(a, s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_taken_prefix(a, b, s.drop_last());
        assert((a + b)[s.len() - 1] == a[s.len() - 1]);
    }
}

proof fn lemma_taken_add(a: Seq<SpecPlain>, b: Seq<SpecPlain>, s: Seq<bool>, t: Seq<bool>)
    requires
        a.len() == s.len(),
        b.len() == t.len(),
    ensures
        taken_frames(a + b, s + t) == taken_frames(a, s) + taken_frames(b, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
        lemma_taken_prefix(a, b, s);
        assert(taken_frames(a, s) + taken_frames(b, t) =~= taken_frames(a, s));
    } else {
        let n = t.len() - 1;
        let (b0, t0) = (b.drop_last(), t.drop_last());
        lemma_taken_add(a, b0, s, t0);
        assert(a + b =~= (a + b0) + seq![b[n]]);
        assert((s + t).drop_last() =~= s + t0);
        lemma_taken_prefix(a + b0, seq![b[n]], s + t0);
        lemma_taken_prefix(b0, seq![b[n]], t0);
        assert(b0 + seq![b[n]] =~= b);
        assert((a + b)[s.len() + n] == b[n]);
        assert((s + t)[s.len() + n] == t[n]);
        if t[n] {
            assert((taken_frames(a, s) + taken_frames(b0, t0)) + b[n].frames =~= taken_frames(a, s) + (taken_frames(b0, t0) + b[n].frames));
        }
    }
}

proof fn lemma_taken_none(ps: Seq<SpecPlain>, s: Seq<bool>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !#[trigger] s[i],
    ensures
        taken_frames(ps, s) == Seq::<SpecFrame>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !#[trigger] s.drop_last()[i] by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_taken_none(ps, s.drop_last());
    }
}

/// Events pushed behind those held leave what was read (quic's `lemma_read_pushed`).
proof fn lemma_pushed_read(o: SpecConn, c: SpecConn, n: Seq<SpecStreamEvent>, x: u64)
    requires
        conn_rx(c, x).events == conn_rx(o, x).events + rx_of(n, x),
        event_views(c.streams.events) == event_views(o.streams.events) + n,
    ensures
        still_one(o, c, x),
{
    lemma_rx_of_add(event_views(o.streams.events), n, x);
    if conn_read_ok(o, x) {
        assert(conn_read(c, x) =~= conn_read(o, x));
    }
}

/// One further pass takes the frames of the packet it processed (quic's `lemma_rx_run_dgram`, for any pass).
#[verifier::spinoff_prover]
proof fn lemma_rx_run_pass(o: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool) -> (took: Seq<bool>)
    requires
        conn_step_pass(o, c, path, len, ps, error, now, rand, first),
    ensures
        took.len() == ps.len(),
        conn_rx_run(o, c, taken_frames(ps, took)),
{
    let took = if c.v_phase_spec() is Open {
        choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.v_dgram_took(o, path, ps, took)
    } else {
        Seq::new(ps.len(), |i: int| false)
    };
    reveal(conn_rx_run);
    reveal(peer_step);
    reveal(rx_took);
    if c.v_phase_spec() is Open {
        lemma_unfold_v_dgram_took(c, o, path, ps, took);
        let fs = taken_frames(ps, took);
        let n = ev_pushed(o.streams.events, c.streams.events);
        assert(streams_took(o.streams.streams, c.streams.streams, fs));
        assert forall|x: u64| #[trigger] rx_run_one(o, c, fs, x) by {
            match (o.streams.streams, c.streams.streams) {
                (Some(s0), Some(s1)) => {
                    assert(peer_rx(s0, s1, n));
                    assert(part_took(s0.rx_spec(x), s1.rx_spec(x), fs, x));
                    assert(reset_took(s0.reset_rec(x), s1.reset_rec(x), fs, x));
                    assert(end_took(s0.send_ended(x), s1.send_ended(x), fs, x));
                },
                _ => {
                    assert(n =~= Seq::<SpecStreamEvent>::empty());
                    assert(rx_of(n, x) =~= Seq::<SpecStreamEvent>::empty());
                    assert(conn_rx(o, x).events + rx_of(n, x) =~= conn_rx(o, x).events);
                    lemma_chunks_none(fs, x);
                    assert(conn_rx(o, x).ins + chunks_in(fs, x) =~= conn_rx(o, x).ins);
                },
            }
            lemma_pushed_read(o, c, n, x);
        }
    }
    took
}

/// The passes behind the first take the frames of the packets they processed, of those `behind`.
#[verifier::spinoff_prover]
proof fn lemma_reads_passes(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>,
    f1: nat) -> (took: Seq<bool>)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        took.len() == behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, off, kp, f).len(),
        conn_rx_run(m, n, taken_frames(behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, off, kp, f), took)),
    decreases w.d.len() - off,
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    reveal_with_fuel(behind, 2);
    let all = behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, off, kp, f);
    if !pass_due(w, m, off, kp, f) {
        let took = Seq::new(all.len(), |i: int| false);
        lemma_taken_none(all, took);
        lemma_rx_run_refl(m);
        took
    } else {
        let r = open_next_kp(w, off, kp, f);
        lemma_open_on(w, off, kp, f);
        let rest = behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, r.4, r.2, r.3);
        assert(all =~= r.0 + rest);
        if r.0.len() == 0 && r.1 is None {
            let took = lemma_reads_passes(w, m, r.4, r.2, r.3, n, kp1, f1);
            assert(all =~= rest);
            took
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            let t1 = lemma_rx_run_pass(m, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
            let t2 = lemma_reads_passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_taken_add(r.0, rest, t1, t2);
            lemma_rx_run_trans(m, b, n, taken_frames(r.0, t1), taken_frames(rest, t2));
            t1 + t2
        }
    }
}

/// `on_datagram`'s pass and those behind it, as one run over the packets of both.
#[verifier::spinoff_prover]
proof fn lemma_reads_walk(o: SpecConn, m: SpecConn, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, rand: Seq<u8>, w: PassCx, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> (t: Took)
    requires
        conn_step_on_datagram(o, m, w.path, w.d.len() as usize, ps, error, w.now, rand),
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        t.ps == ps + behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, off, kp, f),
        t.took.len() == t.ps.len(),
        conn_rx_run(o, n, t.frames()),
{
    hide(conn_step_pass);
    hide(passes);
    let took = lemma_rx_run_dgram(o, m, w.path, w.d.len() as usize, ps, error, w.now, rand);
    let later = behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, off, kp, f);
    let took2 = lemma_reads_passes(w, m, off, kp, f, n, kp1, f1);
    lemma_taken_add(ps, later, took, took2);
    lemma_rx_run_trans(o, m, n, taken_frames(ps, took), taken_frames(later, took2));
    Took { ps: ps + later, took: took + took2 }
}

/// A pass ends behind where it began; `behind`'s opening is it, whatever the path and the draw.
proof fn lemma_open_on(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        off < w.d.len(),
    ensures
        off < open_next_kp(w, off, kp, f).4 <= w.d.len(),
        open_next_kp(PassCx { d: w.d, path: 0, keys: w.keys, largest: w.largest, nn: w.nn, now: w.now, pto: w.pto, rand: Seq::empty() }, off,
            kp, f) == open_next_kp(w, off, kp, f),
{
    hide(quic::api_spec::p4d_pipe::rfc_unprotect_at_kp);
}

/// The pipeline's steps between their middle states take the frames of the packets of all its passes.
#[verifier::spinoff_prover]
proof fn lemma_reads_mid(w: PassCx, c0: SpecConn, rx: quic::protect::SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn,
    c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> (t: Took)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
    ensures
        t.ps == rx.packets + behind(w.d, w.keys, w.largest, w.nn, w.now, w.pto, rx.end, kp, f),
        t.took.len() == t.ps.len(),
        conn_rx_run(c0, c2, t.frames()),
{
    hide(conn_step_pass);
    hide(passes);
    hide(conn_inv);
    hide(conn_step_on_reset_candidate);
    let t = lemma_reads_walk(c0, m, rx.packets, rx.error, w.rand, w, rx.end, kp, f, c1, kp1, f1);
    lemma_reads_tail(c1, c2, rx.reset_tail, w.now);
    lemma_then_quiet(c0, c1, c2, t.frames());
    t
}

/// The states between the pipeline's steps of `receive`.
#[verifier::spinoff_prover]
proof fn lemma_pass_states(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer) -> (z: (SpecConn,
    SpecConn))
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        ({
            let c0 = old.h3s.conn;
            let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
            pipe_mid(pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand), c0, x.0, x.1, x.2, z.0, z.1, s1.h3s.conn, s1.kp, s1.failed_lh)
        }),
{
    hide(pipe_mid);
    hide(rfc_open_datagram_kp);
    reveal(h3s_step_receive_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh)
}

/// `receive`'s pipeline pass takes the frames of the packets it processed.
#[verifier::spinoff_prover]
proof fn lemma_reads_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer) -> (t: Took)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        took_first(old, d, now, t),
        conn_rx_run(old.h3s.conn, s1.h3s.conn, t.frames()),
{
    hide(pipe_mid);
    hide(rx_of_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = lemma_pass_states(old, d, path, now, rand, s1);
    lemma_reads_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh)
}

/// The refeed's pass, under the 1-RTT keys: the packets it processed, or none.
pub(crate) proof fn lemma_reads_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer) -> (t: Took)
    requires
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        t == took_none() || t.ps == rx_of_kp(o.h3s.conn, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0.packets,
        t.took.len() == t.ps.len(),
        conn_rx_run(o.h3s.conn, n.h3s.conn, t.frames()),
{
    reveal(h3s_step_refeed_kp);
    let (c0, c1) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(c0, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
    if c1 == c0 {
        lemma_rx_run_refl(c0);
        lemma_none_frames();
        took_none()
    } else {
        let took = lemma_rx_run_dgram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
        Took { ps: rx.packets, took }
    }
}

/// A feed of TLS takes no frame (`v_fed_kept`).
pub proof fn lemma_reads_feed(o: SpecConn, n: SpecConn)
    requires
        v_fed_kept(n, o),
    ensures
        conn_rx_run(o, n, Seq::empty()),
{
}

/// `t` is connection `a`'s passes of the datagram `d`: the packets `a`'s keys open, those `on_datagram` took first and those behind
/// them (RFC 9000 §12.2), some of them processed.
pub open spec fn took_first(a: SpecQuicServer, d: Seq<u8>, now: u64, t: Took) -> bool {
    let c = a.h3s.conn;
    let x = rx_of_kp(c, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    &&& t.took.len() == t.ps.len()
    &&& t.ps == x.0.packets + behind(d, quic::pipeline::rx_keys(a.keys, opens_1rtt(c)), largest3(c), qs_nn(a), now, c.v_pto_spec(), x.0.end,
        x.1, x.2)
}

/// `t` is `v`'s second pass of the datagram `d`, under its 1-RTT keys (RFC 9001 §5.7), or none.
pub open spec fn took_again(v: SpecQuicServer, d: Seq<u8>, now: u64, t: Took) -> bool {
    &&& t.took.len() == t.ps.len()
    &&& t == took_none() || t.ps == rx_of_kp(v.h3s.conn, seq![None, None, v.keys[2]], v.kp, v.failed_lh, qs_nn(v), d, now).0.packets
}

/// `t` is the accepting passes of the datagram `d`: the packets the client's Initial keys open.
pub open spec fn took_open(d: Seq<u8>, t: Took) -> bool {
    let rx = accept_rx(d, accept_keys(d));
    &&& t.took.len() == t.ps.len()
    &&& t.ps == rx.packets + behind(d, quic::pipeline::rx_keys(accept_keys(d), false), seq![None, None, None], arbitrary(), 0, 0, rx.end,
        None, accept_failed(d, accept_keys(d)))
}

/// `receive`: the datagram's frames, then its refeed's (by the connection's state `v` then), once TLS completed on it.
#[verifier::spinoff_prover]
pub proof fn lemma_reads_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    -> (t: (Took, SpecQuicServer, Took))
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        took_first(old, d, now, t.0),
        took_again(t.1, d, now, t.2),
        conn_rx_run(old.h3s.conn, new.h3s.conn, both_frames(t.0, t.2)),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (c0, c2) = (old.h3s.conn, s2.h3s.conn);
    let t0 = lemma_reads_pass(old, d, path, now, r.conn, s1);
    lemma_reads_feed(s1.h3s.conn, c2);
    lemma_then_quiet(c0, s1.h3s.conn, c2, t0.frames());
    let t1 = if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        let t1 = lemma_reads_refeed(s2, d, path, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_then_quiet(c2, s2b.h3s.conn, s3.h3s.conn, t1.frames());
        t1
    } else {
        lemma_rx_run_refl(c2);
        lemma_none_frames();
        took_none()
    };
    lemma_reads_aead(s3, s3c, now);
    lemma_reads_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_rx_run_quiet(s3.h3s.conn, s3c.h3s.conn, new.h3s.conn);
    lemma_then_quiet(c2, s3.h3s.conn, new.h3s.conn, t1.frames());
    lemma_rx_run_trans(c0, c2, new.h3s.conn, t0.frames(), t1.frames());
    (t0, s2, t1)
}

/// `transmit`: none.
pub proof fn lemma_reads_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        conn_read_still(old.h3s.conn, new.h3s.conn),
        new.h3s.emitted == old.h3s.emitted,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_reads_aead(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_reads_send(m.h3s, new.h3s, now, dg);
    lemma_still_trans(old.h3s.conn, m.h3s.conn, new.h3s.conn);
    lemma_rx_run_quiet(old.h3s.conn, m.h3s.conn, new.h3s.conn);
}

/// The glue's part of `transmit`.
proof fn lemma_reads_send(o: quic::api_spec::h3s_view::SpecH3Server, n: quic::api_spec::h3s_view::SpecH3Server, now: u64, dg: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(o, n, now, dg),
    ensures
        conn_rx_run(o.conn, n.conn, Seq::empty()),
        conn_read_still(o.conn, n.conn),
        n.emitted == o.emitted,
{
    reveal(h3s_step_transmit);
    lemma_rx_run_op(o.conn, n.conn, None, None, None);
}

/// `on_timeout`: none.
pub proof fn lemma_reads_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_rx_run_op(old.h3s.conn, m.conn, None, None, None);
    lemma_rx_run_quiet(old.h3s.conn, m.conn, new.h3s.conn);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_reads_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand) -> (t: Took)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        t.took.len() == t.ps.len(),
        t == took_none() || v2.stash is Some && t.ps == rx_of_kp(v2.h3s.conn, seq![None, None, v2.keys[2]], v2.kp, v2.failed_lh,
            qs_nn(v2), v2.stash->Some_0.0, now).0.packets,
        conn_rx_run(v2.h3s.conn, v3.h3s.conn, t.frames()),
{
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_rx_run_refl(v2.h3s.conn);
        lemma_none_frames();
        took_none()
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        let t = lemma_reads_refeed(v2, d, p, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_reads_aead(s3, v3, now);
        lemma_rx_run_quiet(s2b.h3s.conn, s3.h3s.conn, v3.h3s.conn);
        lemma_then_quiet(v2.h3s.conn, s2b.h3s.conn, v3.h3s.conn, t.frames());
        t
    }
}

/// A pump of an open connection, through its steps' states.
#[verifier::spinoff_prover]
proof fn lemma_reads_pump_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer) -> (t: Took)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        t.took.len() == t.ps.len(),
        t == took_none() || took_stash(old, v2, now, t),
        conn_rx_run(old.h3s.conn, new.h3s.conn, t.frames()),
{
    lemma_rx_run_op(old.h3s.conn, v1.h3s.conn, None, None, None);
    if v2 == v1 {
        lemma_rx_run_refl(v1.h3s.conn);
    } else {
        reveal(pump_feed);
        lemma_reads_feed(v1.h3s.conn, v2.h3s.conn);
    }
    lemma_rx_run_quiet(old.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    let t = lemma_reads_stash(v2, v3, now, r);
    lemma_reads_settle(v3, new, Seq::empty(), ev);
    lemma_then_quiet(v2.h3s.conn, v3.h3s.conn, new.h3s.conn, t.frames());
    lemma_rx_run_trans(old.h3s.conn, v2.h3s.conn, new.h3s.conn, Seq::empty(), t.frames());
    assert(Seq::<SpecFrame>::empty() + t.frames() =~= t.frames());
    t
}

/// `t` is the pass of the datagram `old` had stashed (RFC 9001 §5.7), under the 1-RTT keys of `v2`.
pub open spec fn took_stash(old: SpecQuicServer, v2: SpecQuicServer, now: u64, t: Took) -> bool {
    old.stash matches Some((d, _)) && took_again(v2, d, now, t)
}

/// `pump_backlog`: the stash's frames, once TLS completed in this pump (`v2`, the state it is refed in).
#[verifier::spinoff_prover]
pub proof fn lemma_reads_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    -> (t: (SpecQuicServer, Took))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        t.1.took.len() == t.1.ps.len(),
        t.1 == took_none() || took_stash(old, t.0, now, t.1),
        conn_rx_run(old.h3s.conn, new.h3s.conn, t.1.frames()),
{
    reveal(pump_step);
    if old.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        (v2, lemma_reads_pump_mid(old, now, r, new, ev, v1, v2, v3))
    } else {
        reveal(conn_rx_run);
        (old, took_none())
    }
}

/// `on_reset_candidate`: none.
pub proof fn lemma_reads_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_rx_run_op(old.h3s.conn, m.conn, None, None, None);
    lemma_rx_run_quiet(old.h3s.conn, m.conn, new.h3s.conn);
}

/// The shell's own calls (`poll_cid_updates`, `retire`, `send_response`, `send_body`): none.
pub proof fn lemma_reads_shell(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, id: u64, resp: SpecResponse, data: Seq<u8>,
    fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>, rb: Result<usize, SendError>)
    ensures
        qs_poll_cids_step(old, new, out) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        qs_retire_step(old, new) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        respond_step(old, id, resp, fin, new, ev, rr) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        send_body_step(old, id, data, fin, new, ev, rb) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        crate::api::qs_count_step(old, new) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
{
    if crate::api::qs_count_step(old, new) {
        lemma_rx_run_op(old.h3s.conn, new.h3s.conn, None, None, None);
    }
    reveal(respond_step);
    reveal(send_body_step);
    reveal(h3s_step_send_response);
    reveal(h3s_step_send_body);
    if qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(new.h3s.conn);
        lemma_rx_run_same(old.h3s.conn, new.h3s.conn);
    }
    if qs_retire_step(old, new) {
        if old.v_conn_spec().v_phase_spec() is Closed {
            reveal(conn_rx_run);
        } else {
            lemma_rx_run_refl(old.h3s.conn);
        }
    }
}

/// A stopping server's calls (`goaway`, `end`): none.
pub proof fn lemma_reads_part(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>, now: u64)
    ensures
        qs_goaway_step(old, new, ev) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
        qs_end_step(old, new, now) ==> conn_rx_run(old.h3s.conn, new.h3s.conn, Seq::empty()),
{
    reveal(h3s_step_shutdown);
    if qs_end_step(old, new, now) {
        reveal(conn_rx_run);
    }
}

/// The accepting datagram's frames, from the accepted connection, which has no stream.
#[verifier::spinoff_prover]
proof fn lemma_reads_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    -> (t: (SpecConn, Took))
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        t.0.streams.streams is None,
        k == accept_keys(d) ==> took_open(d, t.1),
        conn_rx_run(t.0, c, t.1.frames()),
{
    hide(quic::protect::rfc_open_datagram);
    hide(conn_step_pass);
    hide(conn_inv);
    hide(passes);
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    reveal(accept_datagram_step);
    let c0 = x.c0;
    let rx = accept_rx(d, k);
    let w = accept_cx(d, path, now, rand, k, x.nn);
    lemma_unfold_v_streams_view(c0);
    let f0 = accept_failed(d, k);
    let t = lemma_reads_walk(c0, x.m, rx.packets, rx.error, rand, w, rx.end, None, f0, c, x.kp, x.f);
    lemma_behind_none(d, w.keys, w.largest, w.nn, w.now, w.pto, arbitrary(), 0, 0, rx.end, f0);
    (c0, t)
}

/// `accept`: from the accepted connection, which has no stream, the frames of the client's first datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_reads_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (t: (SpecConn, Took))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        t.0.streams.streams is None,
        took_open(d, t.1),
        conn_rx_run(t.0, q.h3s.conn, t.1.frames()),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let (c0, t) = lemma_reads_first(d, path, now, r.conn, tp, k, c);
    lemma_reads_feed(c, s2.h3s.conn);
    lemma_reads_settle(s2, q, Seq::empty(), ev);
    lemma_rx_run_quiet(c, s2.h3s.conn, q.h3s.conn);
    lemma_then_quiet(c0, c, q.h3s.conn, t.frames());
    (c0, t)
}

/// The STREAM frames `fs` are all the connection took since it was accepted, in order.
#[verifier::opaque]
pub open spec fn took_all(q: SpecQuicServer, fs: Seq<SpecFrame>) -> bool {
    exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, fs)
}

/// `took_all` begins with `accept`'s datagram.
pub proof fn lemma_took_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (t: Took)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        took_open(d, t),
        took_all(q, t.frames()),
{
    reveal(took_all);
    let (c0, t) = lemma_reads_accept(d, path, now, r, tp, q, ev);
    assert(conn_rx_run(c0, q.h3s.conn, t.frames()));
    t
}

/// `took_all` across a call that took `gs` (the `lemma_reads_` of this file).
pub proof fn lemma_took_step(o: SpecQuicServer, n: SpecQuicServer, fs: Seq<SpecFrame>, gs: Seq<SpecFrame>)
    requires
        took_all(o, fs),
        conn_rx_run(o.h3s.conn, n.h3s.conn, gs),
    ensures
        took_all(n, fs + gs),
{
    reveal(took_all);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, o.h3s.conn, fs);
    lemma_rx_run_trans(c0, o.h3s.conn, n.h3s.conn, fs, gs);
}

/// Every RESET_STREAM an open connection sent has a reason in the frames it took and the GOAWAYs it sent.
pub proof fn lemma_took_why(q: SpecQuicServer, fs: Seq<SpecFrame>)
    requires
        took_all(q, fs),
        h3s_held_ok(q.h3s),
    ensures
        resets_reasoned(q.h3s, fs),
{
    reveal(took_all);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, fs);
    lemma_run_why(c0, q.h3s, fs);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// Master clause A1: of stream `x` of an open connection, HTTP/3 has read the first `n` bytes that the STREAM frames
/// taken since `accept` carry, in order, and an end read is a FIN's.
pub proof fn lemma_took_read(q: SpecQuicServer, fs: Seq<SpecFrame>, x: u64)
    requires
        took_all(q, fs),
        q.h3s.conn.v_phase_spec() is Open,
        h3s_held_ok(q.h3s),
    ensures
        ({
            let v = q.h3s;
            let m = rfc_received(chunks_in(fs, x));
            let (n, fin) = h3s_read(v, x);
            let b = rfc_prefix(m, n);
            &&& n <= rfc_contiguous(m)
            &&& fin ==> fin_in(fs, x, n)
            &&& v.v_heard(x) == b
            &&& v.conn.streams.streams is Some ==> {
                &&& x % 4 == 0 && v.h3.v_req_receiving(x) ==> v.h3.v_req_hist(x).0 == b
                &&& x % 4 == 0 && v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.head ==> v.h3.v_req_hist(x).0.is_prefix_of(b)
                &&& x % 4 == 2 && v.h3.v_uni_known(x) ==> v.h3.v_uni_hist(x).0 == b
            }
        }),
{
    reveal(took_all);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, fs);
    lemma_run_read(c0, q.h3s, fs, x);
    quic::h3s_heard::lemma_run_heard(c0, q.h3s, fs, x);
}

} // verus!
