//! The record of packet numbers, read off a life's acts: the reasons quic refuses a number for (`quic::api_spec::refusals::refused_for`, over its logs)
//! are those that `master::progress::full_record` knows, or the packet was opened before.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_last, took};
use crate::heard::raw;
use crate::heard_fold::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::outs::sents;
use crate::theorem::*;
use quic::ack::ack_contains;
use quic::ack_track::MAX_ACK_RANGES;
use quic::api_spec::refusals::{acked_pn, acks_pn, awaits_ack, got_pns, let_go_at, owed_pn, refused_for, rose_at};
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::api_spec::conn_view::RxPkt;

verus! {

/// The packets sent by the acts are those of the log.
pub open spec fn sent_as(a: Seq<Act>, out: Seq<SpecOutDatagram>) -> bool {
    sents(a) == out.map_values(|d: SpecOutDatagram| d.packets)
}

/// A number processed is one opened.
#[verifier::spinoff_prover]
pub proof fn lemma_got_opened(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, k: PacketKind, n: u64)
    requires
        took(h, a, rx),
    ensures
        got_pns(rx, k).contains(n) == was_opened(a, k, n),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(raw(h, a) =~= Seq::empty());
        assert(rx.map_values(|x: RxPkt| x.p).len() == 0);
        assert(rx.len() == 0);
    } else {
        let b = a.drop_last();
        lemma_took_last(h, a, rx);
        assert(was_opened(a, k, n) == (was_opened(b, k, n) || (a.last() matches Act::Opened { p, .. } && p.kind == k && p.pn == n))) by {
            if was_opened(b, k, n) {
                let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == n);
                assert(a[i] == b[i]);
            }
            if was_opened(a, k, n) {
                let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == n);
                if i < b.len() {
                    assert(b[i] == a[i]);
                }
            }
            assert(a[a.len() - 1] == a.last());
        }
        if a.last() is Opened {
            lemma_got_opened(h, b, rx.drop_last(), k, n);
        } else {
            lemma_got_opened(h, b, rx, k, n);
        }
    }
}

/// The acts by which the first `i` packets were taken.
#[verifier::spinoff_prover]
pub proof fn lemma_acts_cut(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, i: int) -> (m: int)
    requires
        took(h, a, rx),
        0 <= i <= rx.len(),
    ensures
        0 <= m <= a.len(),
        took(h, a.take(m), rx.take(i)),
        // the longest such prefix
        m < a.len() ==> a[m] is Opened,
    decreases a.len(),
{
    if i == rx.len() {
        assert(a.take(a.len() as int) =~= a);
        assert(rx.take(i) =~= rx);
        a.len() as int
    } else {
        if a.len() == 0 {
            assert(raw(h, a) =~= Seq::empty());
            assert(rx.map_values(|x: RxPkt| x.p).len() == 0);
        }
        let b = a.drop_last();
        lemma_took_last(h, a, rx);
        let r = if a.last() is Opened { rx.drop_last() } else { rx };
        let m = lemma_acts_cut(h, b, r, i);
        assert(b.take(m) =~= a.take(m));
        assert(r.take(i) =~= rx.take(i));
        m
    }
}

/// And the packets that the first `m` acts took.
#[verifier::spinoff_prover]
pub proof fn lemma_pkts_cut(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, m: int) -> (i: int)
    requires
        took(h, a, rx),
        0 <= m <= a.len(),
    ensures
        0 <= i <= rx.len(),
        took(h, a.take(m), rx.take(i)),
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m) =~= a);
        assert(rx.take(rx.len() as int) =~= rx);
        rx.len() as int
    } else {
        let b = a.drop_last();
        lemma_took_last(h, a, rx);
        let r = if a.last() is Opened { rx.drop_last() } else { rx };
        let i = lemma_pkts_cut(h, b, r, m);
        assert(b.take(m) =~= a.take(m));
        assert(r.take(i) =~= rx.take(i));
        i
    }
}

/// `MAX_ACK_RANGES` runs above `n`, by both.
proof fn lemma_below(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, k: PacketKind, n: u64, lows: Seq<u64>)
    requires
        took(h, a, rx),
        quic::ack_runs::runs_of(got_pns(rx, k), lows),
        n < lows[0],
    ensures
        below_runs(a, k, n),
{
    assert forall|i: int| 0 <= i < lows.len() implies n < #[trigger] lows[i] && was_opened(a, k, lows[i]) && !was_opened(a, k, (lows[i] - 1) as u64) by {
        lemma_got_opened(h, a, rx, k, lows[i]);
        lemma_got_opened(h, a, rx, k, (lows[i] - 1) as u64);
        if i > 0 {
            assert(lows[0] < lows[i]);
        }
    }
}

/// The minimum rose past it: it may be forgotten.
#[verifier::spinoff_prover]
proof fn lemma_rose(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, k: PacketKind, i: int, m: u64, n: u64)
    requires
        took(h, a, rx),
        rose_at(rx, k, i, m),
        n < m,
    ensures
        forgotten(a, k, n),
{
    let x = lemma_acts_cut(h, a, rx, i);
    let lows = choose|lows: Seq<u64>| #[trigger] quic::ack_runs::runs_of(got_pns(rx.take(i), k), lows) && m <= lows[0];
    lemma_below(h, a.take(x), rx.take(i), k, n, lows);
}

/// What the acts let go of, the logs did.
#[verifier::spinoff_prover]
proof fn lemma_let_go(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, k: PacketKind, n: u64)
    requires
        took(h, a, rx),
        let_go(a, k, n),
    ensures
        quic::api_spec::refusals::let_go(rx, k, n),
{
    let m = choose|m: int| 0 <= m <= a.len() && #[trigger] below_runs(a.take(m), k, n) && was_opened(a.take(m), k, n);
    let (b, i) = (a.take(m), lemma_pkts_cut(h, a, rx, m));
    let g = got_pns(rx.take(i), k);
    lemma_got_opened(h, b, rx.take(i), k, n);
    let s = choose|s: Seq<u64>| #[trigger] s.len() == MAX_ACK_RANGES && (forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j])
        && forall|i: int| 0 <= i < s.len() ==> n < #[trigger] s[i] && was_opened(b, k, s[i]) && !was_opened(b, k, (s[i] - 1) as u64);
    assert forall|x: int| 0 <= x < s.len() implies g.contains(#[trigger] s[x]) && (s[x] == 0 || !g.contains((s[x] - 1) as u64)) by {
        lemma_got_opened(h, b, rx.take(i), k, s[x]);
        lemma_got_opened(h, b, rx.take(i), k, (s[x] - 1) as u64);
    }
    assert(quic::ack_runs::runs_of(g, s) && n < s[0]);
    assert(let_go_at(rx, k, i, n));
}

/// An ACK frame among those of some packets.
proof fn lemma_acks_in(now: u64, to: Addr, ps: Seq<SpecOutPacket>, k: PacketKind, n: u64, j: int)
    requires
        0 <= j < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[j].k == k,
        frames_of(now, to, ps)[j].f matches SpecFrame::Ack(x) && ack_contains(x, n),
    ensures
        acks_pn(ps, k, n),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        let z = frames_of(now, to, q).len() as int;
        if j < z {
            lemma_acks_in(now, to, q, k, n, j);
            let (x, y) = choose|x: int, y: int| 0 <= x < q.len() && 0 <= y < q[x].frames.len() && q[x].kind == k && ((#[trigger] q[x].frames[y]) matches SpecFrame::Ack(
                a,
            ) && ack_contains(a, n));
            assert(ps[x].frames[y] == q[x].frames[y]);
        } else {
            let y = j - z;
            assert(ps[ps.len() - 1].frames[y] == frames_of(now, to, ps)[j].f);
        }
    }
}

/// What the acts acknowledged, the log did.
#[verifier::spinoff_prover]
proof fn lemma_acked(h: Seq<Ev>, a: Seq<Act>, out: Seq<SpecOutDatagram>, k: PacketKind, n: u64)
    requires
        sent_as(a, out),
        acked_out(h, a, k, n),
    ensures
        acked_pn(out, k, n),
    decreases a.len(),
{
    let g = frames_out(h, a);
    let j = choose|j: int| 0 <= j < g.len() && (#[trigger] g[j]).k == k && (g[j].f matches SpecFrame::Ack(x) && ack_contains(x, n));
    if a.len() > 0 {
        let b = a.drop_last();
        let z = frames_out(h, b).len() as int;
        let f = |d: SpecOutDatagram| d.packets;
        if let Act::Sent { at, ps, .. } = a.last() {
            assert(out.len() > 0 && out.map_values(f).last() == out.last().packets) by {
                assert(out.map_values(f).len() == sents(b).len() + 1);
            }
            let o = out.drop_last();
            assert(sents(b) =~= o.map_values(f)) by {
                assert(sents(a).drop_last() =~= sents(b));
                assert(out.map_values(f).drop_last() =~= o.map_values(f));
            }
            if j < z {
                assert(frames_out(h, b)[j] == g[j]);
                lemma_acked(h, b, o, k, n);
                let i = choose|i: int| 0 <= i < o.len() && acks_pn((#[trigger] o[i]).packets, k, n);
                assert(out[i] == o[i]);
            } else {
                lemma_acks_in(ev_now(h[at]), ev_peer(h[at]), ps, k, n, j - z);
                assert(out[out.len() - 1].packets == ps);
            }
        } else {
            assert(frames_out(h, b)[j] == g[j]);
            lemma_acked(h, b, out, k, n);
        }
    }
}

/// The act that opened entry `j`.
proof fn lemma_act_at(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, j: int) -> (i: int)
    requires
        took(h, a, rx),
        0 <= j < rx.len(),
    ensures
        0 <= i < a.len(),
        a[i] matches Act::Opened { p, .. } && p == rx[j].p,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(raw(h, a) =~= Seq::empty());
        assert(rx.map_values(|x: RxPkt| x.p).len() == 0);
        0
    } else {
        lemma_took_last(h, a, rx);
        let b = a.drop_last();
        if a.last() is Opened {
            if j == rx.len() - 1 {
                a.len() - 1
            } else {
                let i = lemma_act_at(h, b, rx.drop_last(), j);
                assert(a[i] == b[i]);
                i
            }
        } else {
            let i = lemma_act_at(h, b, rx, j);
            assert(a[i] == b[i]);
            i
        }
    }
}

/// The record is full, and the lowest run holds a number that waits for its one ACK.
#[verifier::spinoff_prover]
proof fn lemma_awaited(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, out: Seq<SpecOutDatagram>, k: PacketKind, lows: Seq<u64>, u: u64) -> (i: int)
    requires
        took(h, a, rx),
        sent_as(a, out),
        awaits_ack(rx, out, k, lows, u),
    ensures
        ack_awaited(h, a, k, lows, i),
{
    let j = choose|j: int| 0 <= j < rx.len() && (#[trigger] rx[j]).p.kind == k && rx[j].p.pn == u && quic::payload::frames_elicit(rx[j].p.frames);
    let i = lemma_act_at(h, a, rx, j);
    assert forall|x: int| 0 <= x < lows.len() implies was_opened(a, k, #[trigger] lows[x]) && (lows[x] == 0 || !was_opened(a, k, (lows[x] - 1) as u64)) by {
        lemma_got_opened(h, a, rx, k, lows[x]);
        lemma_got_opened(h, a, rx, k, (lows[x] - 1) as u64);
    }
    if let_go(a, k, u) {
        lemma_let_go(h, a, rx, k, u);
    }
    if acked_out(h, a, k, u) {
        lemma_acked(h, a, out, k, u);
    }
    assert forall|q: u64| lows[0] <= q <= u implies #[trigger] was_opened(a, k, q) by {
        lemma_got_opened(h, a, rx, k, q);
    }
    assert(eliciting(rx[j].p.frames));
    i
}

/// A number that the connection refuses, with the logs `rx` and `out`, was opened, or the record that the acts give has no room for it.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_acts(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, out: Seq<SpecOutDatagram>, k: PacketKind, n: u64)
    requires
        took(h, a, rx),
        sent_as(a, out),
        refused_for(rx, out, k, n),
    ensures
        was_opened(a, k, n) || full_record(h, a, k, n),
{
    reveal(refused_for);
    quic::api_spec::refusals::lemma_got_pns(rx, k, n);
    lemma_got_opened(h, a, rx, k, n);
    if !got_pns(rx, k).contains(n) {
        if exists|i: int, m: u64| #[trigger] rose_at(rx, k, i, m) && n < m {
            let (i, m) = choose|i: int, m: u64| #[trigger] rose_at(rx, k, i, m) && n < m;
            lemma_rose(h, a, rx, k, i, m, n);
        } else {
            let (lows, u) = choose|lows: Seq<u64>, u: u64| #[trigger] awaits_ack(rx, out, k, lows, u);
            let i = lemma_awaited(h, a, rx, out, k, lows, u);
            lemma_got_opened(h, a, rx, k, (n - 1) as u64);
            lemma_got_opened(h, a, rx, k, (n + 1) as u64);
            assert(begins_run(a, k, n));
        }
    }
}

} // verus!
