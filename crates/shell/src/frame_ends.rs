//! D2 for frames (docs/master-theorem.md), the other way round than `judged.rs`: a frame that must end the connection as the master theorem
//! has it (`frame_ends`) is one that quic says must (`rfc_conn::frame_must`). So a connection that no frame ended (`all_judged`) took in
//! none (`lemma_none_ends`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::*;
use crate::credit::*;
use crate::heard::*;
use crate::judged::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::why_run::*;
use quic::api_spec::conn_paths::tp_rest;
use quic::api_spec::conn_view::RxPkt;
use quic::codes::*;
use quic::conn::ids_of;
use quic::datagram::SpecOutDatagram;
use quic::frame::SpecFrame;
use quic::rfc_cids::*;
use quic::rfc_close::*;
use quic::rfc_conn::frames_of as rx_specs;
use quic::rfc_conn::rx_of;
use quic::rfc_conn::*;
use quic::streams::*;
use quic::tp::SpecTp;

verus! {

// ---- streams ----

/// What the record says of stream `id` is what its frames reach.
pub open spec fn got_all(g: Seq<Fr>, id: u64) -> bool {
    got(bare(g), id).0 == high(g, id) && (got(bare(g), id).1 matches Some(n) ==> n == high(g, id))
}

/// While no frame goes against a final size, that is so of each stream.
proof fn lemma_got_all(g: Seq<Fr>, id: u64)
    requires
        sizes_kept(g),
    ensures
        got_all(g, id),
    decreases g.len(),
{
    if g.len() > 0 {
        let (q, x) = (g.drop_last(), g.last());
        lemma_sizes_start(g);
        lemma_got_all(q, id);
        lemma_got(q, id);
        assert(bare(g).drop_last() =~= bare(q));
        assert(!size_broken(g.take(g.len() - 1), g[g.len() - 1]));
        assert(g.take(g.len() - 1) =~= q);
        if stream_of(x.f) == Some(id) {
            if let Some(n) = got(bare(q), id).1 {
                assert(final_size(q, id, n));
            }
        }
    }
}

proof fn lemma_sizes_start(g: Seq<Fr>)
    requires
        sizes_kept(g),
        g.len() > 0,
    ensures
        sizes_kept(g.drop_last()),
{
    let q = g.drop_last();
    assert forall|i: int| 0 <= i < q.len() implies !size_broken(q.take(i), #[trigger] q[i]) by {
        assert(q.take(i) =~= g.take(i));
        assert(!size_broken(g.take(i), g[i]));
    }
}

/// So the credit counted is what the frames reach.
proof fn lemma_used_all(g: Seq<Fr>)
    requires
        sizes_kept(g),
    ensures
        used(bare(g)) == high_all(g),
    decreases g.len(),
{
    if g.len() > 0 {
        let q = g.drop_last();
        lemma_sizes_start(g);
        lemma_used_all(q);
        assert(bare(g).drop_last() =~= bare(q));
        if let Some(id) = frame_stream_id(g.last().f) {
            lemma_got_all(q, id);
            lemma_got_all(g, id);
        }
    }
}

/// A frame of a stream.
#[verifier::spinoff_prover]
proof fn lemma_stream_ends(cfg: SpecConfig, us: SpecTp, g: Seq<Fr>, s: Seq<Fr>, x: Fr, no_id: bool, c: u64)
    requires
        tp_rest(us, cfg.params@),
        is_stream_layer_frame(x.f),
        frame_broken(cfg, no_id, g, s, x, c),
        !may_pass(cfg, g, s, x, c),
    ensures
        stream_must(us, bare(g), bare(s), x.f, c),
{
    let id = frame_stream_id(x.f)->0;
    let p = cfg.params@;
    lemma_given(s, id, true, p.initial_max_streams_bidi);
    lemma_given(s, id, false, p.initial_max_streams_uni);
    lemma_given(s, id, false, p.initial_max_data);
    lemma_given(s, id, false, p.initial_max_stream_data_bidi_remote);
    lemma_given(s, id, false, p.initial_max_stream_data_uni);
    if c == FLOW_CONTROL_ERROR && (x.f is Stream || x.f is ResetStream) {
        assert(stream_of(x.f) == Some(id));
        lemma_got(g, id);
        if sizes_kept(g) {
            lemma_got_all(g, id);
            lemma_used_all(g);
        }
        if let Some(n) = got(bare(g), id).1 {
            assert(final_size(g, id, n));
        }
    }
}

// ---- connection IDs ----

pub proof fn lemma_seqs(g: Seq<Fr>)
    ensures
        seqs_issued(g) == given_seqs(bare(g)),
        forall|q: u64| #[trigger] told_to_retire(g, q) <==> q < told_prior(bare(g)),
    decreases g.len(),
{
    if g.len() > 0 {
        let p = g.drop_last();
        lemma_seqs(p);
        assert(bare(g).drop_last() =~= bare(p));
        assert forall|q: u64| #[trigger] told_to_retire(g, q) <==> q < told_prior(bare(g)) by {
            assert(told_to_retire(p, q) <==> q < told_prior(bare(p)));
            if told_to_retire(p, q) {
                let i = choose|i: int| 0 <= i < p.len() && ((#[trigger] p[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && q
                    < retire_prior_to);
                assert(g[i] == p[i]);
            }
            if told_to_retire(g, q) {
                let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && q
                    < retire_prior_to);
                if i < p.len() {
                    assert(p[i] == g[i]);
                }
            }
            assert(g[g.len() - 1] == g.last());
        }
    } else {
        assert(bare(g) =~= Seq::empty());
    }
}

/// The client's IDs that the master theorem counts are among the active ones.
proof fn lemma_ids_within(g: Seq<Fr>, s: Seq<Fr>)
    ensures
        their_seqs(g, s).len() <= active_seqs(bare(g)).len(),
{
    lemma_seqs(g);
    let (a, b) = (their_seqs(g, s), active_seqs(bare(g)));
    assert(a.subset_of(b)) by {
        assert forall|q: u64| #[trigger] a.contains(q) implies b.contains(q) by {
            assert(!told_to_retire(g, q));
        }
    }
    vstd::set_lib::lemma_len_subset(a, b);
}

// ---- one frame ----

/// The frame `x`, as the acts have it, and `y`, as quic has it.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_must(cfg: SpecConfig, p: Ends, l: Seq<RxFr>, log: Seq<SpecOutDatagram>, y: RxFr, g: Seq<Fr>, s: Seq<Fr>, x: Fr) -> (c: u64)
    requires
        frame_ends(cfg, p.cs.len() == 0, g, s, x),
        tp_rest(p.us, cfg.params@),
        alike(l, g),
        y.k == x.k && y.f == x.f,
        bare(s) == log_frames(log),
    ensures
        frame_must(p, l, log, y, c),
{
    hide(stream_must);
    hide(may_pass);
    assert(rx_specs(l) =~= bare(g)) by {
        assert forall|i: int| 0 <= i < l.len() implies rx_specs(l)[i] == bare(g)[i] by {
            assert(l[i].f == g[i].f);
        }
    }
    let no_id = p.cs.len() == 0;
    let c = choose|c: u64| #[trigger] frame_broken(cfg, no_id, g, s, x, c) && !may_pass(cfg, g, s, x, c);
    if x.f is Ack {
        assert(may_pass(cfg, g, s, x, c)) by {
            reveal(may_pass);
        }
    } else if x.f is NewConnectionId {
        lemma_ids_within(g.push(x), s);
        assert(bare(g.push(x)) =~= bare(g).push(x.f));
    } else if let SpecFrame::RetireConnectionId(q) = x.f {
        lemma_ids_from(s);
        let t = ids_of(bare(s));
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).0 < q by {
            let i = choose|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq, cid) == t[j]);
            assert(!(s[i].f matches SpecFrame::NewConnectionId { seq, .. } && seq >= q));
        }
    } else {
        lemma_stream_ends(cfg, p.us, g, s, x, no_id, c);
    }
    c
}

// ---- over the acts ----

/// The packet of act `n` in the record.
pub proof fn lemma_took_at(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, n: int) -> (m: int)
    requires
        took(h, a, rx),
        0 <= n < a.len(),
        a[n] is Opened,
    ensures
        m == packets_opened(a.take(n)),
        0 <= m < rx.len(),
        took(h, a.take(n), rx.take(m)),
        took(h, a.take(n + 1), rx.take(m + 1)),
        rx[m].p == a[n]->Opened_p,
    decreases a.len(),
{
    let b = a.drop_last();
    lemma_took_last(h, a, rx);
    if n == a.len() - 1 {
        let r = rx.drop_last();
        lemma_opened_count(h, b);
        assert(r.map_values(|x: RxPkt| x.p).len() == r.len());
        assert(a.take(n) =~= b && a.take(n + 1) =~= a);
        assert(rx.take(rx.len() - 1) =~= r && rx.take(rx.len() as int) =~= rx);
        rx.len() - 1
    } else {
        let r = if a.last() is Opened { rx.drop_last() } else { rx };
        let m = lemma_took_at(h, b, r, n);
        assert(b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1));
        assert(r.take(m) =~= rx.take(m) && r.take(m + 1) =~= rx.take(m + 1));
        m
    }
}

/// What the life had sent when it took in act `n`'s packet.
#[verifier::spinoff_prover]
proof fn lemma_sent_at(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, log: Seq<SpecOutDatagram>, n: int, m: int)
    requires
        placed(a, rx),
        0 <= n < a.len(),
        a[n] is Opened,
        m == packets_opened(a.take(n)),
        0 <= m < rx.len(),
        rx[m].sent <= log.len(),
        sents(a).is_prefix_of(log.map_values(|l: SpecOutDatagram| l.packets)),
    ensures
        bare(frames_out(h, a.take(n))) == log_frames(log.take(rx[m].sent as int)),
{
    let (b, r) = (a.take(n + 1), rx.take(m + 1));
    assert(b.take(n) =~= a.take(n) && b.drop_last() =~= a.take(n));
    assert(packets_opened(b) == m + 1);
    assert(placed(b, r)) by {
        assert forall|j: int| 0 <= j < b.len() implies #[trigger] placed_at(b, r, j) by {
            assert(b.take(j) =~= a.take(j));
            assert(placed_at(a, rx, j)) by {
                reveal(placed);
            }
            lemma_counts(b, j);
        }
        reveal(placed);
    }
    lemma_sent_start(h, a, n + 1);
    lemma_sent_then(h, b, r, log, n, log.take(rx[m].sent as int));
}

/// A life whose connection no frame ended took in none that must end it.
#[verifier::spinoff_prover]
pub proof fn lemma_none_ends(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, p: Ends, rx: Seq<RxPkt>, log: Seq<SpecOutDatagram>, n: int)
    requires
        all_judged(p, rx, log),
        took(h, a, rx),
        placed(a, rx),
        sents(a).is_prefix_of(log.map_values(|l: SpecOutDatagram| l.packets)),
        tp_rest(p.us, cfg.params@),
        p.cs == first_scid(a),
    ensures
        !act_ends(h, cfg, a, n),
{
    hide(frame_ends);
    hide(frame_must);
    if act_ends(h, cfg, a, n) {
        let m = lemma_took_at(h, a, rx, n);
        let (l, x) = (rx.take(m), rx[m]);
        assert(pkt_judged(p, l, log, x));
        lemma_sent_at(h, a, rx, log, n, m);
        lemma_took_alike(h, a.take(n), l);
        lemma_took_alike(h, a.take(n + 1), rx.take(m + 1));
        let (g, all, s) = (frames_in(h, a.take(n)), frames_in(h, a.take(n + 1)), frames_out(h, a.take(n)));
        let y = rx_of(l) + pkt_frames(x);
        assert(rx.take(m + 1).drop_last() =~= l);
        assert(rx_of(rx.take(m + 1)) == y);
        let i = choose|i: int| g.len() <= i < all.len() && frame_ends(cfg, first_scid(a).len() == 0, all.take(i), s, #[trigger] all[i]);
        assert(y[i].k == all[i].k);
        assert(alike(y.take(i), all.take(i))) by {
            assert forall|j: int| 0 <= j < i implies (#[trigger] y.take(i)[j]).k == all.take(i)[j].k && y.take(i)[j].f == all.take(i)[j].f by {
                assert(y[j].k == all[j].k);
            }
        }
        let c = lemma_frame_must(cfg, p, y.take(i), log.take(x.sent as int), y[i], all.take(i), s, all[i]);
        assert(!frame_must(p, y.take(i), log.take(x.sent as int), y[i], c));
    }
}

} // verus!
