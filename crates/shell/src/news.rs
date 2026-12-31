//! Of each datagram a life sent, the clause of `master::sent_allowed` that no packet goes out for want of a reason: it elicits an
//! acknowledgement, or closes the connection, or acknowledges an ack-eliciting packet that came since the last ACK frame of its space (RFC
//! 9000 §13.2.1). quic's `refusals::rec_tied` says it over the connection's own logs; here it is read off the life. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_last, took};
use crate::exact::*;
use crate::frame_ends::lemma_took_at;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::heard::*;
use crate::credit::lemma_pkts_norm;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::chain_of;
use crate::shut::lemma_sent_place;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use crate::when_came::lemma_poll_same;
use crate::why_run::{all_led, led_ok, lemma_counts, placed, placed_at};
use quic::ack::ack_contains;
use quic::ack_track::RecvPns;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::refusals::{news_from, news_pn, rec_of, rec_plain, rec_tied, recs_plain};
use quic::conn::{ack_tells, acks_told, has_ack, only_acks, only_close};
use quic::datagram::*;
use quic::frame::{spec_frame_type, SpecFrame};
use quic::payload::{ack_eliciting, PacketKind};
use quic::route::ConnId;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_step::{both_kept, transmit_step};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

/// The datagram `ps`, sent after the acts `a`, elicits an ACK, only closes, or acknowledges news.
#[verifier::opaque]
pub open spec fn dgram_news(a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames)) || only_closes(ps) || acks_news(a, ps)
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_news(l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_news(l.acts.take(n), ps))
}

// =====================================================================================================================
// From the poll
// =====================================================================================================================

/// What `o` had when it gave `d`: a packet that elicits nothing told of number `n` of its space, for which no ACK had gone since it came.
#[verifier::opaque]
pub open spec fn told_news(o: SpecConn, ps: Seq<SpecOutPacket>, j: int, n: u64) -> bool {
    0 <= j < ps.len() && acks_number(ps[j], n) && news_pn(o.rx_log, o.out_log, ps[j].kind, n)
}

#[verifier::spinoff_prover]
proof fn lemma_poll_parts(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, c, now, Some(d)),
    ensures
        quic::api_spec::conn_vocab::v_transmit_ok(o, c, d),
        o.v_phase_spec() is Closing ==> only_close(d),
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(only_close);
}

#[verifier::spinoff_prover]
proof fn lemma_ok_parts(o: SpecConn, c: SpecConn, d: SpecOutDatagram)
    requires
        quic::api_spec::conn_vocab::v_transmit_ok(o, c, d),
    ensures
        d.packets.len() > 0,
        o.v_tx_keyed(d.packets[0].kind) || d.packets[0].kind is OneRtt,
        forall|k: PacketKind| #[trigger] acks_told(o.v_recv(k), c.v_recv(k), k, d.packets),
        o.v_phase_spec() is Open ==> quic::conn::no_close(d),
{
    lemma_unfold_v_transmit_ok(o, c, d);
}

/// A packet of an open connection that elicits nothing holds only ACK frames.
proof fn lemma_plain_acks(d: SpecOutDatagram, i: int)
    requires
        quic::conn::no_close(d),
        0 <= i < d.packets.len(),
        !eliciting(d.packets[i].frames),
    ensures
        only_acks(d.packets[i]),
{
    let p = d.packets[i];
    assert forall|j: int| 0 <= j < p.frames.len() implies #[trigger] p.frames[j] is Ack || p.frames[j] is Padding by {
        assert(!ack_eliciting(spec_frame_type(p.frames[j])));
        if let SpecFrame::Stream { offset, fin, .. } = p.frames[j] {
            quic::frame::lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
        }
        assert(!(d.packets[i].frames[j] is ConnectionClose));
    }
}

/// Space `k`, whose record was `a` before the packets `ps` and is `b` after: a lone ACK among them has news.
#[verifier::spinoff_prover]
proof fn lemma_space_news(a: RecvPns, b: RecvPns, k: PacketKind, ps: Seq<SpecOutPacket>, rx: Seq<RxPkt>, log: Seq<SpecOutDatagram>) -> (r: (int, u64))
    requires
        acks_told(a, b, k, ps),
        rec_plain(a),
        rec_of(a, rx, log, k),
        ps.len() > 0,
        ps[0].kind == k,
        only_acks(ps[0]),
    ensures
        0 <= r.0 < ps.len(),
        ps[r.0].kind == k,
        acks_number(ps[r.0], r.1),
        news_pn(rx, log, k, r.1),
{
    a.lemma_lone_owes();
    reveal(acks_told);
    assert(a.ack_only_allowed_spec() && !b.ack_only_allowed_spec());
    let n = choose|n: u64| #[trigger] a.unreported().contains(n);
    let j = choose|j: int| 0 <= j < ps.len() && ack_tells(#[trigger] ps[j], k, a);
    assert(ps[j].frames[0] is Ack);
    assert(a.unreported().contains(n));
    (j, n)
}

/// A level that sends is in use.
#[verifier::spinoff_prover]
proof fn lemma_keyed_plain(o: SpecConn, k: PacketKind)
    requires
        o.v_phase_spec() is Open,
        o.v_tx_keyed(k) || k is OneRtt,
        rec_tied(o) && recs_plain(o),
    ensures
        rec_plain(o.v_recv(k)),
        rec_of(o.v_recv(k), o.rx_log, o.out_log, k),
{
    hide(rec_plain);
    hide(rec_of);
    lemma_unfold_v_tx_keyed(o, k);
    lemma_unfold_v_tx_live(o, k);
    lemma_unfold_v_live(o, k);
    assert(quic::api_spec::refusals::in_use(o, k));
    reveal(recs_plain);
    reveal(rec_tied);
}

#[verifier::spinoff_prover]
proof fn lemma_poll_news(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram) -> (r: (int, u64))
    requires
        poll_gave(o, c, now, d),
        o.v_phase_spec() is Open ==> rec_tied(o) && recs_plain(o),
        forall|i: int| 0 <= i < d.packets.len() ==> !eliciting((#[trigger] d.packets[i]).frames),
        !only_closes(d.packets),
    ensures
        o.v_phase_spec() is Open,
        told_news(o, d.packets, r.0, r.1),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(conn_step_poll_transmit);
    hide(rec_plain);
    hide(rec_of);
    hide(news_pn);
    assert(conn_step_poll_transmit(o, c, now, Some(d))) by {
        reveal(poll_gave);
    }
    lemma_poll_parts(o, c, now, d);
    lemma_ok_parts(o, c, d);
    let ps = d.packets;
    let k = ps[0].kind;
    assert(o.v_phase_spec() is Open);
    lemma_plain_acks(d, 0);
    lemma_keyed_plain(o, k);
    assert(acks_told(o.v_recv(k), c.v_recv(k), k, ps));
    let r = lemma_space_news(o.v_recv(k), c.v_recv(k), k, ps, o.rx_log, o.out_log);
    reveal(told_news);
    r
}

// =====================================================================================================================
// In the life
// =====================================================================================================================

/// The act that took in packet `j` of `rx`.
proof fn lemma_opened_nth(a: Seq<Act>, j: int) -> (i: int)
    requires
        0 <= j < packets_opened(a),
    ensures
        0 <= i < a.len(),
        a[i] is Opened,
        packets_opened(a.take(i)) == j,
    decreases a.len(),
{
    let b = a.drop_last();
    assert(a.take(a.len() - 1) =~= b);
    if j < packets_opened(b) {
        let i = lemma_opened_nth(b, j);
        assert(b.take(i) =~= a.take(i));
        i
    } else {
        a.len() - 1
    }
}

/// What the logs of `v` say, the life's acts do.
#[verifier::spinoff_prover]
proof fn lemma_news_there(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, ps: Seq<SpecOutPacket>, j: int, n: u64)
    requires
        told_news(v, ps, j, n),
        took(h, a, v.rx_log),
        placed(a, v.rx_log),
        sents(a) == v.out_log.map_values(|d: SpecOutDatagram| d.packets),
    ensures
        acks_news(a, ps),
{
    reveal(told_news);
    let (rx, log, k) = (v.rx_log, v.out_log, ps[j].kind);
    let m = choose|m: int| #[trigger] news_from(rx, log, k, n, m);
    assert(packets_opened(a) == rx.len()) by {
        reveal(placed);
    }
    let i = lemma_opened_nth(a, m);
    let e = lemma_took_at(h, a, rx, i);
    assert(e == m);
    assert(rx[m].sent == sents(a.take(i)).len()) by {
        reveal(placed);
        assert(placed_at(a, rx, i));
    }
    assert forall|y: int, x: int| #![trigger a[y]->Sent_ps[x]]
        i < y < a.len() && a[y] is Sent && 0 <= x < a[y]->Sent_ps.len() && a[y]->Sent_ps[x].kind == ps[j].kind implies !holds_ack(a[y]->Sent_ps[x]) by {
        lemma_sent_place(a, y);
        let z = sents(a.take(y)).len() as int;
        lemma_counts(a.take(y), i);
        assert(a.take(y).take(i) =~= a.take(i));
        assert(sents(a)[z] == log[z].packets);
        assert(!has_ack(log[z].packets[x].frames));
    }
    assert(news_at(a, ps, i, j));
}

/// The datagram that act `n` sent, from the state `o` that gave it.
#[verifier::spinoff_prover]
proof fn lemma_news_stood(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        placed(l.acts.take(n), o.h3s.conn.rx_log),
        pkts_told(o),
    ensures
        dgram_news(l.acts.take(n), l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    reveal(stood);
    let (now, d) = (ev_now(h[at]), last_dgram(q));
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    reveal(dgram_news);
    if (forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames)) && !only_closes(ps) {
        let v = o.h3s.conn;
        assert(c.v_phase_spec() is Open ==> c == v) by {
            if c.v_phase_spec() is Open {
                lemma_same_open(v, c, now);
            }
        }
        assert(v.v_phase_spec() is Open ==> rec_tied(v) && recs_plain(v)) by {
            if v.v_phase_spec() is Open {
                lemma_step_tied(o, now, q, p, ev_data(h[at]));
            }
        }
        let (j, m) = lemma_poll_news(c, q.h3s.conn, now, d);
        assert(took(h, a, v.rx_log)) by {
            reveal(pkts_told);
            reveal(told_by);
            lemma_pkts_norm(raw(h, a));
            lemma_pkts_norm(o.log);
        }
        lemma_unfold_v_out_log(v);
        assert(sent_log(o) =~= v.out_log.map_values(|d: SpecOutDatagram| d.packets));
        lemma_news_there(h, a, v, ps, j, m);
    }
}

proof fn lemma_same_open(v: SpecConn, c: SpecConn, now: u64)
    requires
        poll_from(v, c, now),
        c.v_phase_spec() is Open,
    ensures
        c == v,
{
    reveal(poll_from);
    if c != v {
        assert(conn_step_close(v, c, quic::codes::AEAD_LIMIT_REACHED, false, Seq::empty(), now) || conn_step_close(v, c, quic::codes::INTERNAL_ERROR, false,
            Seq::empty(), now));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_tied(o: SpecQuicServer, now: u64, q: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(o, now, q, Some(p), out),
        o.h3s.conn.v_phase_spec() is Open,
    ensures
        rec_tied(o.h3s.conn),
        recs_plain(o.h3s.conn),
{
    reveal(transmit_step);
    reveal(both_kept);
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// The polls of a unit process no packet.
proof fn lemma_chain_rx(h1: Seq<Ev>, n: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h1, n, s0, now, paths, chain, x),
        s0.q.h3s.conn.rs is Some,
        pkts_told(s0.q),
    ensures
        chain[i].h3s.conn.rx_log == s0.q.h3s.conn.rx_log,
        chain[i].h3s.conn.rs is Some,
        pkts_told(chain[i]),
    decreases i,
{
    if i > 0 {
        let y = i - 1;
        lemma_chain_rx(h1, n, s0, now, paths, chain, k, y);
        assert(sent_at(h1, n, s0, now, paths, chain, y));
        let z = lemma_poll_same(chain[y], now, chain[i], paths[y], ev_data(h1[n + y]));
        crate::sent_from::lemma_log_same(chain[y].h3s.conn, z);
        assert(pkts_told(chain[i])) by {
            reveal(transmit_step);
            reveal(pkts_told);
        }
    }
}

/// Acts that only sent.
proof fn lemma_placed_sends(a: Seq<Act>, xs: Seq<Act>, rx: Seq<RxPkt>)
    requires
        placed(a, rx),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        placed(a + xs, rx),
    decreases xs.len(),
{
    let b = a + xs;
    if xs.len() == 0 {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert(c =~= a + xs.drop_last());
        lemma_placed_sends(a, xs.drop_last(), rx);
        assert(b.last() == xs[xs.len() - 1]);
        reveal(placed);
        assert forall|n: int| 0 <= n < b.len() implies #[trigger] placed_at(b, rx, n) by {
            if n < c.len() {
                assert(placed_at(c, rx, n));
                assert(c.take(n) =~= b.take(n));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_news_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        dgram_news(ls[j].acts.take(n), ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let l = ls[j];
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    lemma_news_ready(h, cfg, run, units, l, j, n, k, i);
    lemma_news_stood(h, cfg, l, n, s, o, q, p);
}

#[verifier::spinoff_prover]
proof fn lemma_news_ready(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        sent_in(run, units, l, j, n, k, i),
    ensures
        ({
            let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
            let o = chain_of(run[k], c, now, run[k + 1]).0[i];
            placed(l.acts.take(n), o.h3s.conn.rx_log) && pkts_told(o)
        }),
{
    hide(server_ok_run);
    reveal(sent_in);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    assert(unit_ok(old, units[k], new));
    let q0 = old.slots[c].q;
    assert(led_ok(w.ls[j], q0)) by {
        reveal(all_led);
        assert(w.who.contains_key(c));
    }
    assert(q0.h3s.conn.rs is Some) by {
        reveal(crate::amps::amps_told);
        assert(crate::amps::slot_amp(h, old, w, c));
        reveal(crate::amps::amp_told);
    }
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_rx(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, new.hist.len() - old.hist.len(), i);
    let xs = chain_acts(old, c, now, new).take(i);
    assert forall|m: int| 0 <= m < xs.len() implies (#[trigger] xs[m]) is Sent by {
        reveal(chain_acts);
    }
    lemma_placed_sends(w.ls[j].acts, xs, q0.h3s.conn.rx_log);
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_news(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        dgrams_news(ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_news(l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            lemma_news_at(h, cfg, run, units, ls, j, n);
        }
    }
    reveal(dgrams_news);
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_news_whole(l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_news(l),
    ensures
        dgrams_news(m),
{
    reveal(dgrams_news);
    reveal(same_life);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_news(m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_place(l.acts, m.acts, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_news_blind(l.acts.take(n), m.acts.take(i), ps);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_news_blind(a: Seq<Act>, b: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        strip(a) == strip(b),
        dgram_news(a, ps),
    ensures
        dgram_news(b, ps),
{
    reveal(dgram_news);
    if acks_news(a, ps) {
        let (i, j) = choose|i: int, j: int| #[trigger] news_at(a, ps, i, j);
        let y = lemma_place(b, a, i);
        assert forall|n: int, m: int| #![trigger b[n]->Sent_ps[m]]
            y < n < b.len() && b[n] is Sent && 0 <= m < b[n]->Sent_ps.len() && b[n]->Sent_ps[m].kind == ps[j].kind implies !holds_ack(b[n]->Sent_ps[m]) by {
            let x = lemma_place(a, b, n);
            assert(a[x] == b[n]);
            lemma_place_order(a, b, y, n, i, x);
            assert(!holds_ack(a[x]->Sent_ps[m]));
        }
        assert(news_at(b, ps, y, j));
    }
}

} // verus!
