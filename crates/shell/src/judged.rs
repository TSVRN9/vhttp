//! D1 for frames (docs/master-theorem.md), read off frames alone: what quic says a frame may end the connection with (`rfc_conn::frame_may`,
//! of the frames it processed and sent) is a violation or a permission as the master theorem has them (`frame_broken`, `may_close`), but for
//! the count of the client's connection IDs to be retired (`ids_counted`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::master::*;
use crate::theorem::*;
use crate::tls_judged::lemma_in_chunk;
use quic::ack::ack_contains;
use quic::api_spec::conn_paths::tp_rest;
use quic::cid::PEER_CID_CAP;
use quic::codes::*;
use quic::conn::{ids_of, log_pns};
use quic::datagram::SpecOutDatagram;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::reassembly::{lemma_contiguous_exists, lemma_received_push, rfc_contiguous, rfc_received};
use quic::rfc_cids::*;
use quic::rfc_close::*;
use quic::rfc_conn::frames_of as rx_specs;
use quic::rfc_conn::*;
use quic::rfc_crypto::*;
use quic::streams::*;
use quic::tp::SpecTp;

verus! {

// ---- limits and what was used of them ----

/// The largest limits that the frames sent give.
pub proof fn lemma_given(s: Seq<Fr>, id: u64, two_way: bool, m: u64)
    ensures
        max_data(s, m) == max_data_after(m, bare(s)),
        max_stream_data(s, id, m) == max_stream_data_after(id, m as nat, bare(s)),
        max_streams(s, two_way, m) == max_streams_after(two_way, m, bare(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_given(s.drop_last(), id, two_way, m);
        assert(bare(s).drop_last() =~= bare(s.drop_last()));
    }
}

/// What a stream's record says of it: no more than its frames reach, all of it while no frame has the final size; and a frame has the size
/// that the record does.
pub proof fn lemma_got(g: Seq<Fr>, id: u64)
    ensures
        got(bare(g), id).0 <= high(g, id),
        got(bare(g), id).1 is None ==> got(bare(g), id).0 == high(g, id),
        got(bare(g), id).1 matches Some(n) ==> final_size(g, id, n),
    decreases g.len(),
{
    if g.len() > 0 {
        let q = g.drop_last();
        lemma_got(q, id);
        assert(bare(g).drop_last() =~= bare(q));
        if let Some(n) = got(bare(g), id).1 {
            if got(bare(q), id).1 is Some {
                lemma_final_more(q, g, id, n);
            } else {
                assert(g[g.len() - 1] == g.last());
            }
        }
    }
}

proof fn lemma_final_more(q: Seq<Fr>, g: Seq<Fr>, id: u64, n: nat)
    requires
        g.len() > 0,
        q == g.drop_last(),
        final_size(q, id, n),
    ensures
        final_size(g, id, n),
{
    assert forall|i: int| 0 <= i < q.len() implies q[i] == #[trigger] g[i] by {}
    if ended_at(q, id, n) {
        let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]).f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id
            == id && fin && offset + data.len() == n);
        assert(g[i].f is Stream);
        assert(ended_at(g, id, n));
    } else {
        let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]).f matches SpecFrame::ResetStream { stream_id, final_size, .. } && stream_id
            == id && final_size == n);
        assert(g[i].f is ResetStream);
    }
}

/// The credit counted is no more than the frames reach.
proof fn lemma_used(g: Seq<Fr>)
    ensures
        used(bare(g)) <= high_all(g),
    decreases g.len(),
{
    if g.len() > 0 {
        let q = g.drop_last();
        lemma_used(q);
        assert(bare(g).drop_last() =~= bare(q));
        if let Some(id) = frame_stream_id(g.last().f) {
            lemma_got(q, id);
            lemma_got(g, id);
        }
    }
}

/// The server opens no two-way stream.
pub open spec fn opened_none(s: Seq<Fr>) -> bool {
    forall|id: u64| #![trigger never_opened(s, id)] id % 4 == 1 ==> never_opened(s, id)
}

/// A frame of a stream.
#[verifier::spinoff_prover]
proof fn lemma_stream_judged(cfg: SpecConfig, us: SpecTp, g: Seq<Fr>, s: Seq<Fr>, x: Fr, no_id: bool, c: u64)
    requires
        tp_rest(us, cfg.params@),
        opened_none(s),
        is_stream_layer_frame(x.f),
        stream_may(us, bare(g), bare(s), x.f, c),
    ensures
        frame_broken(cfg, no_id, g, s, x, c),
{
    let f = x.f;
    let id = frame_stream_id(f)->0;
    let p = cfg.params@;
    lemma_given(s, id, true, p.initial_max_streams_bidi);
    lemma_given(s, id, false, p.initial_max_streams_uni);
    lemma_given(s, id, false, p.initial_max_data);
    lemma_given(s, id, false, p.initial_max_stream_data_bidi_remote);
    lemma_given(s, id, false, p.initial_max_stream_data_uni);
    lemma_got(g, id);
    lemma_used(g);
    if id % 4 == 1 {
        assert(never_opened(s, id));
    }
    if unseen(bare(s), id) {
        assert(never_opened(s, id)) by {
            assert forall|i: int| 0 <= i < s.len() implies stream_of((#[trigger] s[i]).f) != Some(id) by {
                assert(frame_opens(bare(s)[i]) != Some(id));
            }
        }
    }
    if f is Stream || f is ResetStream {
        if c == FINAL_SIZE_ERROR {
            if let Some(n) = got(bare(g), id).1 {
                assert(final_size(g, id, n));
            }
        }
    }
}

// ---- acknowledgments ----

/// Each packet that a frame sent was in is one the log has.
pub open spec fn pns_logged(s: Seq<Fr>, log: Seq<SpecOutDatagram>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> log_pns(log, (#[trigger] s[i]).k).contains(s[i].pn)
}

proof fn lemma_ack_judged(cfg: SpecConfig, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, log: Seq<SpecOutDatagram>, x: Fr, c: u64)
    requires
        pns_logged(s, log),
        x.f matches SpecFrame::Ack(a) && c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
    ensures
        frame_broken(cfg, no_id, g, s, x, c),
{
    let a = x.f->Ack_0;
    let pn = choose|pn: u64| #[trigger] ack_contains(a, pn) && !log_pns(log, x.k).contains(pn);
    assert(!(exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).k == x.k && s[i].pn == pn));
}

// ---- connection IDs ----

/// Each ID in the record is a frame's.
pub proof fn lemma_ids_from(s: Seq<Fr>)
    ensures
        forall|j: int| 0 <= j < ids_of(bare(s)).len() ==> exists|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId {
            seq,
            cid,
            ..
        } && (seq, cid) == #[trigger] ids_of(bare(s))[j]),
        forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> ids_of(bare(s)).contains((seq, cid))),
    decreases s.len(),
{
    if s.len() > 0 {
        let q = s.drop_last();
        lemma_ids_from(q);
        assert(bare(s).drop_last() =~= bare(q));
        let (a, b) = (ids_of(bare(q)), ids_of(bare(s)));
        assert(a.is_prefix_of(b));
        assert forall|j: int| 0 <= j < b.len() implies exists|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId {
            seq,
            cid,
            ..
        } && (seq, cid) == #[trigger] b[j]) by {
            if j < a.len() {
                assert(a[j] == b[j]);
                let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq, cid) == a[j]);
                assert(s[i] == q[i]);
            } else {
                assert(s[s.len() - 1] == s.last());
            }
        }
        assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> b.contains((seq, cid))) by {
            if s[i].f is NewConnectionId {
                if i < q.len() {
                    assert(q[i] == s[i]);
                    let e = (s[i].f->NewConnectionId_seq, s[i].f->NewConnectionId_cid);
                    assert(a.contains(e));
                    let j = choose|j: int| 0 <= j < a.len() && a[j] == e;
                    assert(b[j] == e);
                } else {
                    assert(b[b.len() - 1] == (s[i].f->NewConnectionId_seq, s[i].f->NewConnectionId_cid));
                }
            }
        }
    }
}

/// What may end the connection at a RETIRE_CONNECTION_ID frame for the ID its own packet went to, `dcid`: `s` are the frames sent, `tp` our
/// transport parameters.
pub open spec fn retires_own(tp: Seq<u8>, s: Seq<Fr>, dcid: Seq<u8>, q: u64) -> bool {
    ||| q == 0 && names_id(tp, dcid)
    ||| exists|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && seq == q && cid == dcid)
}

proof fn lemma_retire_judged(cfg: SpecConfig, no_id: bool, tp: Seq<u8>, us: SpecTp, g: Seq<Fr>, s: Seq<Fr>, x: Fr, dcid: Seq<u8>, c: u64)
    requires
        quic::tp::rfc_transport_params(tp, false) == Ok::<SpecTp, u64>(us),
        x.f matches SpecFrame::RetireConnectionId(q) && retire_may(us.initial_source_connection_id, bare(s), dcid, q, c),
    ensures
        frame_broken(cfg, no_id, g, s, x, c) || c == PROTOCOL_VIOLATION && retires_own(tp, s, dcid, x.f->RetireConnectionId_0),
{
    lemma_ids_from(s);
    let q = x.f->RetireConnectionId_0;
    let t = ids_of(bare(s));
    if retire_must(bare(s), q, c) {
        assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, .. } && seq >= q) by {
            if let SpecFrame::NewConnectionId { seq, cid, .. } = s[i].f {
                let j = choose|j: int| 0 <= j < t.len() && t[j] == (seq, cid);
                assert(t[j].0 < q);
            }
        }
    } else if t.contains((q, dcid)) {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == (q, dcid);
        assert(t[j] == (q, dcid));
    }
}

/// The client made us retire more of its IDs than twice our limit; whether it acknowledged that is not asked.
pub open spec fn ids_counted(limit: u64, g: Seq<Fr>, x: Fr, c: u64) -> bool {
    c == CONNECTION_ID_LIMIT_ERROR && told_prior(bare(g.push(x))) > 2 * limit
}

/// A NEW_CONNECTION_ID frame among `g` contradicts another, or the ID `cs` of the client's first packet.
pub open spec fn ids_contradict(cs: Seq<u8>, g: Seq<Fr>) -> bool {
    ||| exists|i: int, j: int| 0 <= i < j < g.len() && (#[trigger] g[i].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && (
    #[trigger] g[j].f matches SpecFrame::NewConnectionId { seq: q, cid: d, reset_token: t, .. } && !(seq == q && cid == d && reset_token == t) && (
    seq == q || cid == d || reset_token == t)))
    ||| exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid == cs))
}

/// We retired no ID unasked, so the master theorem counts the active ones as quic does.
#[verifier::spinoff_prover]
proof fn lemma_active_same(g: Seq<Fr>, s: Seq<Fr>, x: Fr)
    requires
        rets_told(bare(s), bare(g)),
    ensures
        their_seqs(g.push(x), s) == active_seqs(bare(g.push(x))),
{
    let all = g.push(x);
    crate::frame_ends::lemma_seqs(all);
    assert(bare(all).drop_last() =~= bare(g));
    assert forall|q: u64| their_seqs(all, s).contains(q) <==> #[trigger] active_seqs(bare(all)).contains(q) by {
        assert(told_to_retire(all, q) <==> q < told_prior(bare(all)));
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).f == SpecFrame::RetireConnectionId(q) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).f == SpecFrame::RetireConnectionId(q);
            assert(bare(s)[i] == s[i].f);
        }
    }
    assert(their_seqs(all, s) =~= active_seqs(bare(all)));
}

#[verifier::spinoff_prover]
proof fn lemma_new_judged(cfg: SpecConfig, cs: Seq<u8>, limit: u64, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64)
    requires
        x.f is NewConnectionId,
        new_cid_may(cs, limit, bare(g), x.f, c),
        limit == cfg.params@.active_connection_id_limit <= PEER_CID_CAP,
        rets_told(bare(s), bare(g)),
    ensures
        frame_broken(cfg, cs.len() == 0, g, s, x, c) || c == PROTOCOL_VIOLATION && ids_contradict(cs, g.push(x)) || ids_counted(limit, g, x, c),
{
    let all = g.push(x);
    assert(bare(all) =~= bare(g).push(x.f));
    lemma_active_same(g, s, x);
    let (n, d, t) = (x.f->NewConnectionId_seq, x.f->NewConnectionId_cid, x.f->reset_token);
    if c == PROTOCOL_VIOLATION && cs.len() != 0 {
        assert(contradicts(cs, bare(g), n, d, t));
        let (s0, c0, t0) = choose|s0: u64, c0: Seq<u8>, t0: Option<Seq<u8>>| #[trigger] gave(cs, bare(g), s0, c0, t0) && if s0 == n {
            !(c0 == d && t0 == Some(t))
        } else {
            c0 == d || t0 == Some(t)
        };
        let k = all.len() - 1;
        assert(all[k] == x);
        if s0 == 0 && c0 == cs && t0 is None {
            assert(all[k].f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid == cs));
        } else {
            let i = choose|i: int| 0 <= i < bare(g).len() && t0 is Some && gives(#[trigger] bare(g)[i], s0, c0, t0->0);
            assert(all[i].f == bare(g)[i]);
            assert(all[i].f is NewConnectionId && all[k].f is NewConnectionId);
        }
    }
}

// ---- CRYPTO ----

/// `g`'s frames are `f`'s, with their packets' kinds.
pub open spec fn alike(g: Seq<RxFr>, f: Seq<Fr>) -> bool {
    g.len() == f.len() && forall|i: int| 0 <= i < g.len() ==> (#[trigger] g[i]).k == f[i].k && g[i].f == f[i].f
}

proof fn lemma_crypto_same(g: Seq<RxFr>, f: Seq<Fr>, k: PacketKind)
    requires
        alike(g, f),
    ensures
        forall|p: nat| #[trigger] crypto_got(g, k).contains(p) <==> rfc_received(crypto_chunks(f, k)).contains_key(p),
    decreases g.len(),
{
    broadcast use vstd::set_lib::range_set_properties;
    if g.len() > 0 {
        let (a, b) = (g.drop_last(), f.drop_last());
        assert(alike(a, b)) by {
            assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]).k == b[i].k && a[i].f == b[i].f by {
                assert(g[i].k == f[i].k);
            }
        }
        lemma_crypto_same(a, b, k);
        assert(g[g.len() - 1].f == f[f.len() - 1].f && g[g.len() - 1].k == f[f.len() - 1].k);
        if let SpecFrame::Crypto { offset, data } = g.last().f {
            if g.last().k == k {
                lemma_received_push(crypto_chunks(b, k), offset as nat, data);
                assert forall|p: nat| #[trigger] crypto_got(g, k).contains(p) <==> rfc_received(crypto_chunks(f, k)).contains_key(p) by {
                    assert(crypto_got(g, k).contains(p) <==> crypto_got(a, k).contains(p) || offset <= p < offset + data.len());
                }
            }
        }
    } else {
        assert(crypto_chunks(f, k) =~= Seq::empty());
    }
}

/// More than 4096 bytes out of order: a chunk ends more than 4096 past what came in order.
#[verifier::spinoff_prover]
proof fn lemma_crypto_judged(g: Seq<RxFr>, f: Seq<Fr>, k: PacketKind) -> (i: int)
    requires
        alike(g, f),
        out_of_order(crypto_got(g, k)).len() > 4096,
    ensures
        past_buffer(f, k, i),
{
    let x = crypto_chunks(f, k);
    let m = rfc_received(x);
    let n = rfc_contiguous(m);
    let s = out_of_order(crypto_got(g, k));
    lemma_crypto_same(g, f, k);
    lemma_contiguous_exists(m);
    let r = Set::<nat>::range(n, n + 4096);
    broadcast use vstd::set_lib::range_set_properties;
    if exists|p: nat| #[trigger] s.contains(p) && p >= n + 4096 {
        let p = choose|p: nat| #[trigger] s.contains(p) && p >= n + 4096;
        let i = lemma_in_chunk(x, p);
        i
    } else {
        assert(s.subset_of(r)) by {
            assert forall|p: nat| #[trigger] s.contains(p) implies r.contains(p) by {
                if p < n {
                    let q = choose|q: nat| q < p && !#[trigger] crypto_got(g, k).contains(q);
                    assert(m.contains_key(q));
                }
            }
        }
        vstd::set_lib::lemma_len_subset(s, r);
        arbitrary()
    }
}

// ---- one frame ----

/// The frame `x`, received after `g`, ends the connection with `c`, and the master theorem counts otherwise (`ids_counted`).
pub open spec fn frame_excepted(cfg: SpecConfig, g: Seq<Fr>, x: Fr, c: u64) -> bool {
    x.f is NewConnectionId && ids_counted(cfg.params@.active_connection_id_limit, g, x, c)
}

/// Frame `x` of a packet to `dcid`, received after `g` when `s` had been sent, is a violation or a permission with code `c`, or excepted;
/// `cs`: the client's first connection ID.
#[verifier::opaque]
pub open spec fn frame_so(cfg: SpecConfig, tp: Seq<u8>, cs: Seq<u8>, dcid: Seq<u8>, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64) -> bool {
    ||| frame_broken(cfg, cs.len() == 0, g, s, x, c)
    ||| c == PROTOCOL_VIOLATION && x.f is RetireConnectionId && retires_own(tp, s, dcid, x.f->RetireConnectionId_0)
    ||| c == PROTOCOL_VIOLATION && ids_contradict(cs, g.push(x))
    ||| c == CRYPTO_BUFFER_EXCEEDED && exists|k: PacketKind, i: int| #[trigger] past_buffer(g.push(x), k, i)
    ||| frame_excepted(cfg, g, x, c)
}

/// What quic lets the frame `y` end the connection with is, of the same frames as the master theorem has them (`g`, `s`, `x`), one of these.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_judged(cfg: SpecConfig, tp: Seq<u8>, p: Ends, l: Seq<RxFr>, log: Seq<SpecOutDatagram>, y: RxFr, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64)
    requires
        frame_may(p, l, log, y, c),
        quic::tp::rfc_transport_params(tp, false) == Ok::<SpecTp, u64>(p.us),
        tp_rest(p.us, cfg.params@),
        alike(l, g),
        y.k == x.k && y.f == x.f,
        bare(s) == log_frames(log),
        pns_logged(s, log),
        opened_none(s),
    ensures
        frame_so(cfg, tp, p.cs, y.dcid, g, s, x, c),
{
    hide(frame_broken);
    hide(new_cid_may);
    hide(retire_may);
    hide(stream_may);
    reveal(frame_so);
    assert(rx_specs(l) =~= bare(g)) by {
        assert forall|i: int| 0 <= i < l.len() implies rx_specs(l)[i] == bare(g)[i] by {
            assert(l[i].f == g[i].f);
        }
    }
    let no_id = p.cs.len() == 0;
    match x.f {
        SpecFrame::Ack(_) => {
            lemma_ack_judged(cfg, no_id, g, s, log, x, c);
        },
        SpecFrame::NewConnectionId { .. } => {
            lemma_new_judged(cfg, p.cs, p.us.active_connection_id_limit, g, s, x, c);
        },
        SpecFrame::RetireConnectionId(_) => {
            lemma_retire_judged(cfg, no_id, tp, p.us, g, s, x, y.dcid, c);
        },
        SpecFrame::Crypto { .. } => {
            assert(alike(l.push(y), g.push(x))) by {
                assert forall|i: int| 0 <= i < l.push(y).len() implies (#[trigger] l.push(y)[i]).k == g.push(x)[i].k && l.push(y)[i].f == g.push(x)[i].f by {
                    if i < l.len() {
                        assert(l[i].k == g[i].k);
                    }
                }
            }
            let i = lemma_crypto_judged(l.push(y), g.push(x), y.k);
            assert(past_buffer(g.push(x), y.k, i));
        },
        _ => {
            lemma_stream_judged(cfg, p.us, g, s, x, no_id, c);
        },
    }
}

} // verus!
