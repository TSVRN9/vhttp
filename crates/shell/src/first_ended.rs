//! D1 of frames, "never passed over for a milder code" (`master::first_ended`): the frame that a life's connection closed for came before
//! every other that had to end it. From quic's record of the packets it processed (`conn_lawful`): none before the last broke a MUST, and in
//! the last none before the frame it closed for. Row mm-close-milder.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::*;
use crate::credit::{bare, lemma_pkts_norm};
use crate::frame_ends::{lemma_frame_must, lemma_none_ends, lemma_seqs};
use crate::grounds::*;
use crate::heard::*;
use crate::judged::*;
use crate::master::*;
use crate::outs::*;
use crate::exact::*;
use crate::heard_fold::*;
use crate::theorem::*;
use crate::tls_judged::*;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use quic::api_spec::conn_paths::tp_rest;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::rfc_cids::{active_seqs, told_prior};
use quic::rfc_conn::{all_judged, conn_lawful, ends_of, frame_may, frame_must, lawful_at, none_closes, none_must, pkt_closes, pkt_cut, pkt_frames, rx_of, unclosed, Ends, RxFr};
use quic::tp::SpecTp;
use quictls::api_spec::qs_acts::scid_of;
use quictls::api_spec::qs_link::{ends_told, pkts_told};
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// quic's count of the client's IDs, by the frames as the master theorem has them.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_over(cfg: SpecConfig, g: Seq<Fr>, x: Fr, c: u64)
    requires
        frame_excepted(cfg, g, x, c),
    ensures
        c == quic::codes::CONNECTION_ID_LIMIT_ERROR,
        ids_over(cfg, g.push(x)),
{
    let g = g.push(x);
    lemma_seqs(g);
    assert(active_seqs(bare(g)) =~= seqs_issued(g).filter(|q: u64| !told_to_retire(g, q))) by {
        assert forall|q: u64| #![auto] active_seqs(bare(g)).contains(q) <==> seqs_issued(g).filter(|q: u64| !told_to_retire(g, q)).contains(q) by {
            assert(told_to_retire(g, q) <==> q < told_prior(bare(g)));
        }
    }
    assert(told_to_retire(g, 16u64) <==> 16u64 < told_prior(bare(g)));
}

proof fn lemma_so_why(cfg: SpecConfig, tp: Seq<u8>, cs: Seq<u8>, dcid: Seq<u8>, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64)
    requires
        frame_so(cfg, tp, cs, dcid, g, s, x, c),
    ensures
        frame_why(cfg, tp, cs, dcid, g, s, x, c),
{
    hide(frame_broken);
    hide(ids_contradict);
    hide(retires_own);
    hide(past_buffer);
    hide(ids_over);
    reveal(frame_so);
    if frame_excepted(cfg, g, x, c) {
        lemma_counted_over(cfg, g, x, c);
    }
}

/// `lawful_at` of the frame that ended the connection, opened.
#[verifier::spinoff_prover]
proof fn lemma_at_frame(v: SpecConn, j: int, app: bool, c: u64)
    requires
        lawful_at(v, Some(j)),
        v.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
    ensures
        ({
            let (l0, x, p) = (v.rx_log.drop_last(), v.rx_log.last(), ends_of(v));
            let (add, out) = (pkt_frames(pkt_cut(x, j + 1)), v.out_log.take(x.sent as int));
            &&& !app && v.rx_log.len() > 0 && 0 <= j < x.p.frames.len() && x.sent <= v.out_log.len()
            &&& all_judged(p, l0, v.out_log)
            &&& none_must(p, rx_of(l0), out, rx_of(l0) + add.drop_last())
            &&& frame_may(p, rx_of(l0) + add.drop_last(), out, add.last(), c)
        }),
{
    hide(none_must);
    hide(all_judged);
    hide(frame_may);
}

/// No act but `n`, the last to open a packet, took in a frame that had to end the connection.
#[verifier::spinoff_prover]
proof fn lemma_others(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, p: Ends, rx: Seq<RxPkt>, log: Seq<SpecOutDatagram>, n: int, k: int)
    requires
        rx.len() > 0,
        all_judged(p, rx.drop_last(), log),
        placed(a, rx),
        0 <= n < a.len(),
        a[n] is Opened,
        took(h, a.take(n), rx.drop_last()),
        packets_opened(a.take(n)) == rx.len() - 1,
        sents(a).is_prefix_of(log.map_values(|l: SpecOutDatagram| l.packets)),
        tp_rest(p.us, cfg.params@),
        p.cs == first_scid(a),
        k != n,
    ensures
        !act_ends(h, cfg, a, k),
{
    hide(all_judged);
    hide(frame_ends);
    let (b, r) = (a.take(n), rx.drop_last());
    if act_ends(h, cfg, a, k) {
        if k > n {
            let d = a.take(k);
            assert(packets_opened(a) == rx.len()) by { reveal(placed) }
            lemma_counts(a, k);
            lemma_counts(d, n);
            assert(d.take(n) =~= b && d[n] == a[n]);
            assert(false);
        }
        assert(placed(b, r)) by {
            assert forall|j: int| 0 <= j < b.len() implies #[trigger] placed_at(b, r, j) by {
                assert(b.take(j) =~= a.take(j));
                assert(placed_at(a, rx, j)) by { reveal(placed) }
                lemma_counts(b, j);
            }
            reveal(placed);
        }
        lemma_sent_start(h, a, n);
        assert(first_scid(b) == first_scid(a)) by {
            assert(b[0] == a[0]);
        }
        lemma_none_ends(h, cfg, b, p, r, log, k);
        assert(b.take(k) =~= a.take(k) && b.take(k + 1) =~= a.take(k + 1));
    }
}

/// No frame before the `j`th of the last packet had to end the connection.
#[verifier::spinoff_prover]
proof fn lemma_none_sooner(cfg: SpecConfig, p: Ends, g0: Seq<RxFr>, log: Seq<SpecOutDatagram>, y: Seq<RxFr>, all: Seq<Fr>, s: Seq<Fr>, i: int, m: int)
    requires
        none_must(p, g0, log, y),
        y.len() == i <= all.len(),
        alike(y, all.take(i)),
        g0.len() <= m < i,
        tp_rest(p.us, cfg.params@),
        bare(s) == quic::rfc_conn::log_frames(log),
    ensures
        !frame_ends(cfg, p.cs.len() == 0, all.take(m), s, all[m]),
{
    hide(frame_ends);
    hide(frame_must);
    if frame_ends(cfg, p.cs.len() == 0, all.take(m), s, all[m]) {
        assert(y[m].k == all.take(i)[m].k && y[m].f == all.take(i)[m].f);
        assert(alike(y.take(m), all.take(m))) by {
            assert forall|j: int| 0 <= j < m implies (#[trigger] y.take(m)[j]).k == all.take(m)[j].k && y.take(m)[j].f == all.take(m)[j].f by {
                assert(y[j].k == all.take(i)[j].k);
            }
        }
        let c = lemma_frame_must(cfg, p, y.take(m), log, y[m], all.take(m), s, all[m]);
        assert(!frame_must(p, y.take(m), log, y[m], c));
    }
}

/// The connection `v`, whose packets `a` took in, closed for frame `j` of its last packet: act `n`'s, in which that is frame `i` of all.
#[verifier::spinoff_prover]
proof fn lemma_end_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, j: int, app: bool, c: u64) -> (at: (int, int))
    requires
        lawful_at(v, Some(j)),
        v.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
        took(h, a, v.rx_log),
        placed(a, v.rx_log),
        sents(a).is_prefix_of(v.out_log.map_values(|l: SpecOutDatagram| l.packets)),
        quic::tp::rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(ends_of(v).us),
        tp_rest(ends_of(v).us, cfg.params@),
        ends_of(v).cs == first_scid(a),
        opened_none(frames_out(h, a)),
    ensures
        !app,
        frame_closed(h, cfg, l, a, at.0, at.1, c),
        a[at.0]->Opened_p == v.rx_log.last().p,
        at.1 == frames_in(h, a.take(at.0)).len() + j,
        frames_in(h, a.take(at.0 + 1)) == frames_in(h, a),
        took(h, a.take(at.0), v.rx_log.drop_last()),
{
    hide(all_judged);
    hide(none_must);
    hide(frame_may);
    hide(frame_ends);
    hide(frame_why);
    hide(act_ends);
    let (rx, log, p) = (v.rx_log, v.out_log, ends_of(v));
    lemma_at_frame(v, j, app, c);
    let (l0, x) = (rx.drop_last(), rx.last());
    let out = log.take(x.sent as int);
    let n = lemma_took_end(h, a, rx);
    lemma_sent_then(h, a, rx, log, n, out);
    lemma_none_start(h, a, n);
    lemma_before(h, a, n, l0, x, j);
    lemma_took_alike(h, a.take(n), l0);
    let add = pkt_frames(pkt_cut(x, j + 1));
    let (g, all, s) = (frames_in(h, a.take(n)), frames_in(h, a), frames_out(h, a.take(n)));
    let i = g.len() + j;
    lemma_frame_judged(cfg, l.tp, p, rx_of(l0) + add.drop_last(), out, add.last(), all.take(i), s, all[i], c);
    lemma_so_why(cfg, l.tp, p.cs, x.p.dcid, all.take(i), s, all[i], c);
    assert forall|k: int| k != n implies !#[trigger] act_ends(h, cfg, a, k) by {
        lemma_others(h, cfg, a, p, rx, log, n, k);
    }
    assert forall|m: int| g.len() <= m < i implies !frame_ends(cfg, first_scid(a).len() == 0, all.take(m), s, #[trigger] all[m]) by {
        lemma_none_sooner(cfg, p, rx_of(l0), out, rx_of(l0) + add.drop_last(), all, s, i, m);
    }
    assert(frame_closed(h, cfg, l, a, n, i, c));
    (n, i)
}

/// The connection `v`, whose packets `a` took in, closed for the first frame that had to end it, or one before.
#[verifier::spinoff_prover]
proof fn lemma_first_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, app: bool, c: u64)
    requires
        conn_lawful(v),
        v.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
        took(h, a, v.rx_log),
        placed(a, v.rx_log),
        sents(a).is_prefix_of(v.out_log.map_values(|l: SpecOutDatagram| l.packets)),
        quic::tp::rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(ends_of(v).us),
        tp_rest(ends_of(v).us, cfg.params@),
        ends_of(v).cs == first_scid(a),
        opened_none(frames_out(h, a)),
    ensures
        first_ended(h, cfg, l, a, app, c),
{
    hide(all_judged);
    hide(frame_closed);
    hide(act_ends);
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(v, end);
    if let Some(j) = end {
        let (n, i) = lemma_end_frame(h, cfg, l, a, v, j, app, c);
        assert(frame_closed(h, cfg, l, a, n, i, c));
    } else {
        assert forall|n: int| !#[trigger] act_ends(h, cfg, a, n) by {
            lemma_none_ends(h, cfg, a, ends_of(v), v.rx_log, v.out_log, n);
        }
    }
}

/// No CONNECTION_CLOSE among the frames.
proof fn lemma_unclosed(fs: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is ConnectionClose),
    ensures
        last_close(fs) is None,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_unclosed(fs.drop_last());
    }
}

/// Packets with no close have none among their frames.
pub proof fn lemma_no_close(l: Seq<RxPkt>, i: int)
    requires
        none_closes(l),
        0 <= i < rx_of(l).len(),
    ensures
        !(rx_of(l)[i].f is ConnectionClose),
    decreases l.len(),
{
    let (b, x) = (l.drop_last(), l.last());
    let n = rx_of(b).len();
    if i < n {
        assert forall|j: int| 0 <= j < b.len() implies !#[trigger] pkt_closes(b[j]) by {
            assert(b[j] == l[j]);
        }
        lemma_no_close(b, i);
    } else {
        assert(!pkt_closes(l[l.len() - 1]));
        assert(x.p.frames[i - n] == rx_of(l)[i].f);
    }
}

/// None among the first `j + 1` frames of act `n`'s packet, nor before it.
#[verifier::spinoff_prover]
proof fn lemma_close_behind(h: Seq<Ev>, a: Seq<Act>, l0: Seq<RxPkt>, n: int, j: int)
    requires
        0 <= n < a.len() && a[n] is Opened,
        0 <= j < a[n]->Opened_p.frames.len(),
        frames_in(h, a.take(n + 1)) == frames_in(h, a),
        took(h, a.take(n), l0),
        none_closes(l0),
        unclosed(a[n]->Opened_p.frames, j + 1),
    ensures
        last_close(frames_in(h, a).take(frames_in(h, a.take(n)).len() + j + 1)) is None,
{
    lemma_took_alike(h, a.take(n), l0);
    lemma_frame_place(h, a, n);
    let (g, fs) = (frames_in(h, a.take(n)), a[n]->Opened_p.frames);
    let t = frames_in(h, a).take(g.len() + j + 1);
    assert forall|i: int| 0 <= i < t.len() implies !((#[trigger] t[i]).f is ConnectionClose) by {
        if i < g.len() {
            assert(frames_in(h, a)[i] == g[i]);
            assert(rx_of(l0)[i].f == g[i].f);
            lemma_no_close(l0, i);
        } else {
            assert(!(fs[i - g.len()] is ConnectionClose));
        }
    }
    lemma_unclosed(t);
}

/// The connection `v` took in the client's close, and closed for a frame in front of it (RFC 9000 §10.2.2).
#[verifier::spinoff_prover]
proof fn lemma_broke_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, app: bool, c: u64)
    requires
        conn_lawful(v),
        !none_closes(v.rx_log),
        last_close(frames_in(h, a)) is Some,
        v.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
        took(h, a, v.rx_log),
        placed(a, v.rx_log),
        sents(a).is_prefix_of(v.out_log.map_values(|l: SpecOutDatagram| l.packets)),
        quic::tp::rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(ends_of(v).us),
        tp_rest(ends_of(v).us, cfg.params@),
        ends_of(v).cs == first_scid(a),
        opened_none(frames_out(h, a)),
    ensures
        broke_first(h, cfg, l, a, c),
{
    hide(frame_closed);
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(v, end);
    assert(end is Some);
    let j = end->0;
    let (n, i) = lemma_end_frame(h, cfg, l, a, v, j, app, c);
    assert(0 <= n < a.len() && a[n] is Opened && i < frames_in(h, a).len()) by {
        reveal(frame_closed);
    }
    lemma_close_behind(h, a, v.rx_log.drop_last(), n, j);
    assert(before_theirs(h, cfg, l, a, n, i, c));
}

/// So of the connection behind a close.
#[verifier::spinoff_prover]
pub proof fn lemma_ground_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer, app: bool, c: u64)
    requires
        ground(h, cfg.chains, l.tp, a, ps, q),
        conn_lawful(q.h3s.conn),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        q.h3s.conn.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        first_ended(h, cfg, l, a, app, c),
        last_close(frames_in(h, a)) is Some && !none_closes(q.h3s.conn.rx_log) ==> broke_first(h, cfg, l, a, c),
{
    hide(first_ended);
    hide(broke_first);
    reveal(ground);
    let v = q.h3s.conn;
    assert(first_scid(a) == scid_of(q.log)) by {
        reveal(first_rx);
        lemma_scid_first(h, a, q.log);
    }
    assert(took(h, a, v.rx_log)) by {
        reveal(pkts_told);
        lemma_pkts_norm(raw(h, a));
        lemma_pkts_norm(q.log);
    }
    lemma_unfold_v_out_log(v);
    reveal(ends_told);
    reveal(ids_told);
    lemma_first_frame(h, cfg, l, a, v, app, c);
    if last_close(frames_in(h, a)) is Some && !none_closes(v.rx_log) {
        lemma_broke_first(h, cfg, l, a, v, app, c);
    }
}

} // verus!
