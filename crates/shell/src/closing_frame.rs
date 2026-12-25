//! D1 for frames, over the acts of a life (docs/master-theorem.md): the frame that quic says ended the connection (`frame_ended`) is one of
//! the last packet that the life opened, and the violation or permission it is (`judged.rs`) is one in the acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::heard::*;
use crate::judged::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::why_run::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_paths::tp_rest;
use quic::codes::*;
use quic::conn::{log_pns, packets_pns};
use quic::datagram::{SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::rfc_conn::{ends_of, frame_ended, frame_may, lawful_at, log_frames, pkt_cut, pkt_frames, rx_judged, rx_of, RxFr};
use quic::tp::SpecTp;
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};

verus! {

/// The packets a life took in are those the connection processed.
pub open spec fn took(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>) -> bool {
    got_pkts(raw(h, a)) == rx.map_values(|x: RxPkt| x.p)
}

/// One more act.
pub proof fn lemma_took_last(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>)
    requires
        took(h, a, rx),
        a.len() > 0,
    ensures
        a.last() matches Act::Opened { p, .. } ==> rx.len() > 0 && rx.last().p == p && took(h, a.drop_last(), rx.drop_last()),
        !(a.last() is Opened) ==> took(h, a.drop_last(), rx),
{
    let q = a.drop_last();
    assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
    lemma_got_push(raw(h, q), raw1(h, a.last()));
    let m = rx.map_values(|x: RxPkt| x.p);
    if let Act::Opened { p, .. } = a.last() {
        let g = got_pkts(raw(h, q));
        assert(m == g.push(p));
        assert(m.len() == rx.len() && m.last() == p);
        assert(m.drop_last() =~= g);
        assert(m.drop_last() =~= rx.drop_last().map_values(|x: RxPkt| x.p));
    }
}

/// The frames are alike too.
pub proof fn lemma_took_alike(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>)
    requires
        took(h, a, rx),
    ensures
        alike(rx_of(rx), frames_in(h, a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_took_last(h, a, rx);
        if let Act::Opened { at, p, .. } = a.last() {
            let r = rx.drop_last();
            lemma_took_alike(h, q, r);
            let (x, y) = (rx_of(r), frames_in(h, q));
            assert forall|i: int| 0 <= i < rx_of(rx).len() implies (#[trigger] rx_of(rx)[i]).k == frames_in(h, a)[i].k && rx_of(rx)[i].f
                == frames_in(h, a)[i].f by {
                if i < x.len() {
                    assert(x[i].k == y[i].k);
                }
            }
        } else {
            lemma_took_alike(h, q, rx);
            assert(frames_in(h, a) =~= frames_in(h, q));
        }
    } else {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(rx.len() == 0);
    }
}

/// The last packet is act `n`'s, and those before it were taken in before.
pub proof fn lemma_took_end(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>) -> (n: int)
    requires
        took(h, a, rx),
        rx.len() > 0,
    ensures
        0 <= n < a.len(),
        a[n] matches Act::Opened { p, .. } && p == rx.last().p,
        took(h, a.take(n), rx.drop_last()),
        frames_in(h, a.take(n + 1)) == frames_in(h, a),
        packets_opened(a.take(n)) == rx.len() - 1,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(false);
        0
    } else {
        let q = a.drop_last();
        lemma_took_last(h, a, rx);
        if a.last() is Opened {
            let n = a.len() - 1;
            assert(a.take(n) =~= q && a.take(n + 1) =~= a);
            lemma_opened_count(h, q);
            assert(rx.drop_last().map_values(|x: RxPkt| x.p).len() == rx.len() - 1);
            n
        } else {
            let n = lemma_took_end(h, q, rx);
            assert(q.take(n) =~= a.take(n) && q.take(n + 1) =~= a.take(n + 1));
            assert(frames_in(h, a) =~= frames_in(h, q));
            n
        }
    }
}

// ---- what was sent -------------------------------------------------------------------------------------------------------

proof fn lemma_pns_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        forall|i: int| 0 <= i < frames_of(now, to, ps).len() ==> packets_pns(ps, (#[trigger] frames_of(now, to, ps)[i]).k).contains(
            frames_of(now, to, ps)[i].pn),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let (q, x) = (ps.drop_last(), ps.last());
        lemma_pns_of(now, to, q);
        let (f, f0) = (frames_of(now, to, ps), frames_of(now, to, q));
        assert forall|i: int| 0 <= i < f.len() implies packets_pns(ps, (#[trigger] f[i]).k).contains(f[i].pn) by {
            let k = f[i].k;
            let (u, v) = (packets_pns(q, k), packets_pns(ps, k));
            if i < f0.len() {
                assert(f0[i] == f[i]);
                let j = choose|j: int| 0 <= j < u.len() && u[j] == f[i].pn;
                assert(v[j] == u[j]);
            } else {
                assert(v[v.len() - 1] == x.pn);
            }
        }
    }
}

proof fn lemma_pns_out(h: Seq<Ev>, a: Seq<Act>, out: Seq<SpecOutDatagram>)
    requires
        sents(a) == out.map_values(|l: SpecOutDatagram| l.packets),
    ensures
        pns_logged(frames_out(h, a), out),
    decreases a.len(),
{
    let m = out.map_values(|l: SpecOutDatagram| l.packets);
    if a.len() > 0 {
        let q = a.drop_last();
        if let Act::Sent { at, ps, .. } = a.last() {
            assert(m.len() == out.len() && m.last() == ps);
            assert(m.drop_last() =~= out.drop_last().map_values(|l: SpecOutDatagram| l.packets));
            assert(sents(a).drop_last() =~= sents(q));
            lemma_pns_out(h, q, out.drop_last());
            let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
            lemma_pns_of(now, to, ps);
            let (f, f0, d) = (frames_out(h, a), frames_out(h, q), frames_of(now, to, ps));
            assert forall|i: int| 0 <= i < f.len() implies log_pns(out, (#[trigger] f[i]).k).contains(f[i].pn) by {
                let k = f[i].k;
                let (u, v, w) = (log_pns(out.drop_last(), k), packets_pns(ps, k), log_pns(out, k));
                if i < f0.len() {
                    assert(f0[i] == f[i]);
                    let j = choose|j: int| 0 <= j < u.len() && u[j] == f[i].pn;
                    assert(w[j] == u[j]);
                } else {
                    assert(d[i - f0.len()] == f[i]);
                    let j = choose|j: int| 0 <= j < v.len() && v[j] == f[i].pn;
                    assert(w[u.len() + j] == v[j]);
                }
            }
        } else {
            lemma_pns_out(h, q, out);
            assert(frames_out(h, a) =~= frames_out(h, q));
        }
    }
}

/// What the life had sent by act `n` is a start of what it sent, and of its frames.
pub proof fn lemma_sent_start(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        sents(a.take(n)).len() <= sents(a).len(),
        sents(a.take(n)) == sents(a).take(sents(a.take(n)).len() as int),
        frames_out(h, a.take(n)).len() <= frames_out(h, a).len(),
        forall|i: int| 0 <= i < frames_out(h, a.take(n)).len() ==> #[trigger] frames_out(h, a.take(n))[i] == frames_out(h, a)[i],
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
        assert(sents(a).take(sents(a).len() as int) =~= sents(a));
    } else {
        let q = a.drop_last();
        assert(q.take(n) =~= a.take(n));
        lemma_sent_start(h, q, n);
        let k = sents(a.take(n)).len() as int;
        assert(sents(a).take(k) =~= sents(q).take(k));
    }
}

pub proof fn lemma_none_start(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        opened_none(frames_out(h, a)),
    ensures
        opened_none(frames_out(h, a.take(n))),
{
    lemma_sent_start(h, a, n);
    let (s, t) = (frames_out(h, a), frames_out(h, a.take(n)));
    assert forall|id: u64| id % 4 == 1 implies #[trigger] never_opened(t, id) by {
        assert(never_opened(s, id));
        assert forall|i: int| 0 <= i < t.len() implies stream_of((#[trigger] t[i]).f) != Some(id) by {
            assert(s[i] == t[i]);
        }
    }
}

// ---- the frame ------------------------------------------------------------------------------------------------------------

/// Among the acts `a`, a NEW_CONNECTION_ID frame ended the connection by a count of the client's IDs that the master theorem does not
/// make (`ids_counted`).
pub open spec fn ids_excepted(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, c: u64) -> bool {
    exists|i: int| 0 <= i < frames_in(h, a).len() && frame_excepted(cfg, frames_in(h, a).take(i), #[trigger] frames_in(h, a)[i], c)
}

/// A close with code `c` after `a` is for a violation or by a permission, or `ids_excepted`.
#[verifier::opaque]
pub open spec fn acts_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    broken(h, cfg, l, a, false, c) || may_close(h, cfg, l, a, false, c) || ids_excepted(h, cfg, a, c)
}

/// Frame `j` of act `n`'s packet retires the ID that the packet went to.
#[verifier::spinoff_prover]
proof fn lemma_retire_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, j: int)
    requires
        0 <= n < a.len(),
        a[n] is Opened,
        0 <= j < a[n]->Opened_p.frames.len(),
        a[n]->Opened_p.frames[j] is RetireConnectionId,
        retires_own(l.tp, frames_out(h, a.take(n)), a[n]->Opened_p.dcid, a[n]->Opened_p.frames[j]->RetireConnectionId_0),
    ensures
        acts_so(h, cfg, l, a, PROTOCOL_VIOLATION),
{
    hide(tls);
    reveal(acts_so);
    let (p, s) = (a[n]->Opened_p, frames_out(h, a.take(n)));
    let q = p.frames[j]->RetireConnectionId_0;
    lemma_sent_start(h, a, n);
    if !(q == 0 && names_id(l.tp, p.dcid)) {
        let m = choose|m: int| 0 <= m < s.len() && ((#[trigger] s[m]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && seq == q && cid
            == p.dcid);
        assert(frames_out(h, a)[m] == s[m]);
        assert(our_id(h, a, q, p.dcid));
    }
    assert(a[n]->Opened_p.frames[j] matches SpecFrame::RetireConnectionId(q) && (our_id(h, a, q, a[n]->Opened_p.dcid) || q == 0 && names_id(
        l.tp, a[n]->Opened_p.dcid)));
}

#[verifier::spinoff_prover]
proof fn lemma_clash_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 <= m <= frames_in(h, a).len(),
        ids_contradict(first_scid(a), frames_in(h, a).take(m)),
    ensures
        acts_so(h, cfg, l, a, PROTOCOL_VIOLATION),
{
    hide(tls);
    reveal(acts_so);
    let (all, t) = (frames_in(h, a), frames_in(h, a).take(m));
    if exists|i: int| 0 <= i < t.len() && ((#[trigger] t[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid
        == first_scid(a))) {
        let i = choose|i: int| 0 <= i < t.len() && ((#[trigger] t[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && (seq == 0 || cid
            == first_scid(a)));
        assert(frames_in(h, a)[i] == t[i]);
    } else {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < t.len() && (#[trigger] t[i].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && (
        #[trigger] t[j].f matches SpecFrame::NewConnectionId { seq: q, cid: d, reset_token: r, .. } && !(seq == q && cid == d && reset_token == r) && (
        seq == q || cid == d || reset_token == r)));
        assert(frames_in(h, a)[i].f == t[i].f && frames_in(h, a)[j].f == t[j].f);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_buffer_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, k: PacketKind, i: int)
    requires
        0 <= m <= frames_in(h, a).len(),
        past_buffer(frames_in(h, a).take(m), k, i),
    ensures
        acts_so(h, cfg, l, a, CRYPTO_BUFFER_EXCEEDED),
{
    reveal(acts_so);
    assert(may_close(h, cfg, l, a, false, CRYPTO_BUFFER_EXCEEDED));
}

#[verifier::spinoff_prover]
proof fn lemma_broken_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, c: u64)
    requires
        act_broken(h, cfg, a, n, c),
    ensures
        acts_so(h, cfg, l, a, c),
{
    reveal(acts_so);
    assert(broken(h, cfg, l, a, false, c));
}

proof fn lemma_excepted_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, c: u64)
    requires
        0 <= i < frames_in(h, a).len(),
        frame_excepted(cfg, frames_in(h, a).take(i), frames_in(h, a)[i], c),
    ensures
        acts_so(h, cfg, l, a, c),
{
    hide(tls);
    reveal(acts_so);
}

/// Where frame `j` of the packet of act `n`, the last to open one, is among all received.
pub proof fn lemma_frame_place(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n < a.len(),
        a[n] is Opened,
        frames_in(h, a.take(n + 1)) == frames_in(h, a),
    ensures
        ({
            let (fs, all, g0) = (a[n]->Opened_p.frames, frames_in(h, a), frames_in(h, a.take(n)));
            &&& all.len() == g0.len() + fs.len()
            &&& forall|m: int| 0 <= m < g0.len() ==> #[trigger] all[m] == g0[m]
            &&& forall|m: int| g0.len() <= m < all.len() ==> (#[trigger] all[m]).f == fs[m - g0.len()] && all[m].k == a[n]->Opened_p.kind
        }),
{
    let b = a.take(n + 1);
    assert(b.drop_last() =~= a.take(n) && b.last() == a[n]);
}

/// Frame `j` of the packet that act `n`, the last to open one, took in: what `lemma_frame_judged` says of it is said of the acts.
#[verifier::spinoff_prover]
proof fn lemma_frame_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, j: int, c: u64)
    requires
        0 <= n < a.len(),
        a[n] is Opened,
        0 <= j < a[n]->Opened_p.frames.len(),
        frames_in(h, a.take(n + 1)) == frames_in(h, a),
        ({
            let i = frames_in(h, a.take(n)).len() + j;
            frame_so(cfg, l.tp, first_scid(a), a[n]->Opened_p.dcid, frames_in(h, a).take(i), frames_out(h, a.take(n)), frames_in(h, a)[i], c)
        }),
    ensures
        acts_so(h, cfg, l, a, c),
{
    reveal(frame_so);
    lemma_frame_place(h, a, n);
    let (all, g0) = (frames_in(h, a), frames_in(h, a.take(n)));
    let i = g0.len() + j;
    let (g, x, s) = (all.take(i), all[i], frames_out(h, a.take(n)));
    assert(g.push(x) =~= all.take(i + 1));
    if frame_broken(cfg, first_scid(a).len() == 0, g, s, x, c) {
        assert(act_broken(h, cfg, a, n, c));
        lemma_broken_acts(h, cfg, l, a, n, c);
    } else if c == PROTOCOL_VIOLATION && x.f is RetireConnectionId && retires_own(l.tp, s, a[n]->Opened_p.dcid, x.f->RetireConnectionId_0) {
        lemma_retire_acts(h, cfg, l, a, n, j);
    } else if c == PROTOCOL_VIOLATION && ids_contradict(first_scid(a), g.push(x)) {
        lemma_clash_acts(h, cfg, l, a, i + 1);
    } else if frame_excepted(cfg, g, x, c) {
        lemma_excepted_acts(h, cfg, l, a, i, c);
    } else {
        let (k, m) = choose|k: PacketKind, m: int| #[trigger] past_buffer(g.push(x), k, m);
        lemma_buffer_acts(h, cfg, l, a, i + 1, k, m);
    }
}

/// `a` had sent `out` when it took in its last packet, act `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_then(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, log: Seq<SpecOutDatagram>, n: int, out: Seq<SpecOutDatagram>)
    requires
        placed(a, rx),
        0 <= n < a.len(),
        a[n] is Opened,
        packets_opened(a.take(n)) == rx.len() - 1,
        sents(a).is_prefix_of(log.map_values(|l: SpecOutDatagram| l.packets)),
        rx.last().sent <= log.len(),
        out == log.take(rx.last().sent as int),
    ensures
        bare(frames_out(h, a.take(n))) == log_frames(out),
        pns_logged(frames_out(h, a.take(n)), out),
{
    let q = a.take(n);
    assert(placed_at(a, rx, n)) by {
        reveal(placed);
    }
    lemma_sent_start(h, a, n);
    let ps = log.map_values(|l: SpecOutDatagram| l.packets);
    assert(sents(q) =~= out.map_values(|l: SpecOutDatagram| l.packets)) by {
        assert forall|i: int| 0 <= i < sents(q).len() implies #[trigger] sents(q)[i] == ps[i] by {
            assert(sents(q)[i] == sents(a)[i]);
        }
    }
    lemma_out_log(h, q, out);
    lemma_pns_out(h, q, out);
}

/// The frames before the `j`th of the last packet, as quic and the acts have them.
#[verifier::spinoff_prover]
pub proof fn lemma_before(h: Seq<Ev>, a: Seq<Act>, n: int, l0: Seq<RxPkt>, x: RxPkt, j: int)
    requires
        0 <= n < a.len(),
        a[n] matches Act::Opened { p, .. } && p == x.p,
        frames_in(h, a.take(n + 1)) == frames_in(h, a),
        took(h, a.take(n), l0),
        0 <= j < x.p.frames.len(),
    ensures
        ({
            let (all, i, add) = (frames_in(h, a), frames_in(h, a.take(n)).len() + j, pkt_frames(pkt_cut(x, j + 1)));
            &&& i < all.len()
            &&& alike(rx_of(l0) + add.drop_last(), all.take(i))
            &&& add.last() == (RxFr { k: x.p.kind, dcid: x.p.dcid, f: x.p.frames[j] })
            &&& all[i].k == x.p.kind && all[i].f == x.p.frames[j]
        }),
{
    lemma_took_alike(h, a.take(n), l0);
    lemma_frame_place(h, a, n);
    let add = pkt_frames(pkt_cut(x, j + 1));
    let (g0, all) = (frames_in(h, a.take(n)), frames_in(h, a));
    let i = g0.len() + j;
    let y = rx_of(l0) + add.drop_last();
    assert forall|m: int| 0 <= m < y.len() implies (#[trigger] y[m]).k == all.take(i)[m].k && y[m].f == all.take(i)[m].f by {
        if m < g0.len() {
            assert(rx_of(l0)[m].k == g0[m].k);
        }
    }
}

/// What `frame_ended` says, opened.
#[verifier::spinoff_prover]
proof fn lemma_ended_by(v: SpecConn, c: u64) -> (j: int)
    requires
        frame_ended(v),
        v.v_close_spec() matches Some((app, x, _)) && x == c,
    ensures
        ({
            let (x, add) = (v.rx_log.last(), pkt_frames(pkt_cut(v.rx_log.last(), j + 1)));
            &&& v.rx_log.len() > 0 && 0 <= j < x.p.frames.len() && x.sent <= v.out_log.len()
            &&& frame_may(ends_of(v), rx_of(v.rx_log.drop_last()) + add.drop_last(), v.out_log.take(x.sent as int), add.last(), c)
        }),
{
    hide(quic::rfc_conn::none_must);
    hide(quic::rfc_conn::all_judged);
    hide(frame_may);
    reveal(frame_ended);
    choose|j: int| #[trigger] lawful_at(v, Some(j))
}

/// The frame that ended the connection `v`, whose packets `a` took in, is a violation or a permission in `a`.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, c: u64)
    requires
        frame_ended(v),
        v.v_close_spec() matches Some((app, x, _)) && x == c,
        took(h, a, v.rx_log),
        placed(a, v.rx_log),
        sents(a).is_prefix_of(v.out_log.map_values(|l: SpecOutDatagram| l.packets)),
        quic::tp::rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(ends_of(v).us),
        tp_rest(ends_of(v).us, cfg.params@),
        ends_of(v).cs == first_scid(a),
        opened_none(frames_out(h, a)),
    ensures
        acts_so(h, cfg, l, a, c),
{
    let j = lemma_ended_by(v, c);
    let (rx, log) = (v.rx_log, v.out_log);
    let (l0, x) = (rx.drop_last(), rx.last());
    let out = log.take(x.sent as int);
    let n = lemma_took_end(h, a, rx);
    lemma_sent_then(h, a, rx, log, n, out);
    lemma_none_start(h, a, n);
    lemma_before(h, a, n, l0, x, j);
    let add = pkt_frames(pkt_cut(x, j + 1));
    let (all, i) = (frames_in(h, a), frames_in(h, a.take(n)).len() + j);
    lemma_frame_judged(cfg, l.tp, ends_of(v), rx_of(l0) + add.drop_last(), out, add.last(), all.take(i), frames_out(h, a.take(n)), all[i], c);
    lemma_frame_acts(h, cfg, l, a, n, j, c);
}

} // verus!
