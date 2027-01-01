//! `master::gone_known` of the server's own lives: the state of a connection goes only in the unit that finds it Closed (`lemma_gone_unit`),
//! where gone.rs has the reasons in the connection's state (`gone::over_told`); here each is one in the life's acts. The packets taken and
//! the datagrams sent are the acts' own (`client_reset::life_like`); a timer that ran out, and a clock read that found a close held back,
//! are units of the run before, after which the life does nothing that an open connection does (`slept::lemma_quiet_on`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, asked_to, ev_at, lemma_amps_upto, slot_amp};
use crate::client_reset::{life_like, lemma_view_told};
use crate::closing_frame::{lemma_took_last, took};
use crate::exact::*;
use crate::gone::*;
#[cfg(verus_keep_ghost)]
use crate::still::{all_within, within};
#[cfg(verus_keep_ghost)]
use crate::strip::strip;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_rtt::*;
use crate::home_unit::acts_as;
use crate::why_run::lemma_counts;
use crate::idled::{idled_at, lemma_idled};
use crate::judged_run::unit_at;
use crate::lives::*;
use crate::master::*;
use crate::moved_over::{else_said_moved, end_moves, failed_moved};
use crate::blind_gone::lemma_rest_last;
use crate::strip::same_life;
use crate::woven::whole;
use crate::outs::*;
use crate::slept::*;
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::theorem::*;
use crate::wrote::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::above_all;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::{spent_all, spent_count};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::conn::log_pns;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::{expired, timed};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{pkt_closes, pkt_retires};
#[cfg(verus_keep_ghost)]
use quic::rfc_cids::gave;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{again_at, pkt_cut, pkt_retires_again, rx_of};
#[cfg(verus_keep_ghost)]
use quic::rfc_tokens::{token_at, token_told};
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::shut::closes_it;

verus! {

// =====================================================================================================================
// The logs in the acts
// =====================================================================================================================

/// Frame `i` of packet `n` that the connection took is one the acts received.
pub proof fn lemma_frame_came(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, n: int, i: int) -> (m: int)
    requires
        took(h, a, rx),
        0 <= n < rx.len(),
        0 <= i < rx[n].p.frames.len(),
    ensures
        0 <= m < frames_in(h, a).len(),
        frames_in(h, a)[m].f == rx[n].p.frames[i],
    decreases a.len(),
{
    if a.len() == 0 {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(raw(h, a) =~= Seq::<quictls::glue::TlsCall>::empty());
        assert(false);
        0
    } else {
        let q = a.drop_last();
        lemma_took_last(h, a, rx);
        if a.last() is Opened && n == rx.len() - 1 {
            frames_in(h, q).len() as int + i
        } else if a.last() is Opened {
            assert(rx.drop_last()[n] == rx[n]);
            lemma_frame_came(h, q, rx.drop_last(), n, i)
        } else {
            assert(frames_in(h, a) =~= frames_in(h, q));
            lemma_frame_came(h, q, rx, n, i)
        }
    }
}

/// The last packet that the connection took is the last act that opened one.
pub proof fn lemma_last_took(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>) -> (n: int)
    requires
        took(h, a, rx),
        rx.len() > 0,
    ensures
        0 <= n < a.len(),
        a[n] matches Act::Opened { p, .. } && p == rx.last().p,
        forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened),
        took(h, a.take(n), rx.drop_last()),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(raw(h, a) =~= Seq::<quictls::glue::TlsCall>::empty());
        assert(false);
        0
    } else {
        lemma_took_last(h, a, rx);
        if a.last() is Opened {
            assert(a.take(a.len() - 1) =~= a.drop_last());
            a.len() - 1
        } else {
            let q = a.drop_last();
            let n = lemma_last_took(h, q, rx);
            assert(q[n] == a[n]);
            assert(q.take(n) =~= a.take(n));
            assert forall|m: int| n < m < a.len() implies !((#[trigger] a[m]) is Opened) by {
                if m < q.len() {
                    assert(q[m] == a[m]);
                }
            }
            n
        }
    }
}

/// The act that opened packet `x` of those the connection took.
pub proof fn lemma_packet_came(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, x: int) -> (m: int)
    requires
        took(h, a, rx),
        0 <= x < rx.len(),
    ensures
        0 <= m < a.len(),
        a[m] matches Act::Opened { p, .. } && p == rx[x].p,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(raw(h, a) =~= Seq::<quictls::glue::TlsCall>::empty());
        assert(false);
        0
    } else {
        let q = a.drop_last();
        lemma_took_last(h, a, rx);
        if a.last() is Opened && x == rx.len() - 1 {
            a.len() - 1
        } else if a.last() is Opened {
            assert(rx.drop_last()[x] == rx[x]);
            let m = lemma_packet_came(h, q, rx.drop_last(), x);
            assert(q[m] == a[m]);
            m
        } else {
            let m = lemma_packet_came(h, q, rx, x);
            assert(q[m] == a[m]);
            m
        }
    }
}

/// Where frame `k` of those of the packets `l` stands.
proof fn lemma_rx_place(l: Seq<RxPkt>, k: int) -> (r: (int, int))
    requires
        0 <= k < quic::rfc_conn::frames_of(rx_of(l)).len(),
    ensures
        0 <= r.0 < l.len(),
        0 <= r.1 < l[r.0].p.frames.len(),
        quic::rfc_conn::frames_of(rx_of(l))[k] == l[r.0].p.frames[r.1],
    decreases l.len(),
{
    let b = rx_of(l.drop_last());
    if k < b.len() {
        assert(rx_of(l)[k] == b[k]);
        let (x, i) = lemma_rx_place(l.drop_last(), k);
        assert(l.drop_last()[x] == l[x]);
        (x, i)
    } else {
        (l.len() - 1, k - b.len())
    }
}

/// The last packet's frame that had us retire and gave nothing new is one of the acts'.
pub proof fn lemma_again_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn)
    requires
        took(h, a, c.rx_log),
        c.rx_log.len() > 0,
        pkt_retires_again(c.hs.ids@.client_scid, c.rx_log),
        first_scid(a) == c.hs.ids@.client_scid,
    ensures
        told_retire_again(a),
{
    let (rx, cs) = (c.rx_log, c.hs.ids@.client_scid);
    let n = lemma_last_took(h, a, rx);
    reveal(pkt_retires_again);
    let j = choose|j: int| #[trigger] again_at(cs, rx, j);
    let f = rx.last().p.frames[j];
    let seq = f->NewConnectionId_seq;
    let cid = f->NewConnectionId_cid;
    let l2 = rx.drop_last().push(pkt_cut(rx.last(), j));
    assert(above_all(l2, f));
    let (s, x, t) = choose|s: u64, x: Seq<u8>, t: Option<Seq<u8>>| #[trigger] gave(cs, quic::rfc_conn::frames_of(rx_of(l2)), s, x, t) && (s == seq || x == cid);
    if !(s == 0 && x == cs && t is None) {
        let g = quic::rfc_conn::frames_of(rx_of(l2));
        let k = choose|k: int| 0 <= k < g.len() && t is Some && quic::rfc_cids::gives(#[trigger] g[k], s, x, t->0);
        let (y, i) = lemma_rx_place(l2, k);
        if y < l2.len() - 1 {
            assert(l2[y] == rx.drop_last()[y]);
            let m = lemma_packet_came(h, a.take(n), rx.drop_last(), y);
            assert(a.take(n)[m] == a[m]);
            assert(given_at(a, m, i, seq, cid));
        } else {
            assert(l2[y] == pkt_cut(rx.last(), j));
            assert(l2[y].p.frames[i] == rx.last().p.frames[i]);
            assert(given_at(a, n, i, seq, cid));
        }
    }
    let r = f->NewConnectionId_retire_prior_to;
    assert forall|m: int, i: int| 0 <= m && (m < n || m == n && i < j) implies !#[trigger] asked_below(a, m, i, r) by {
        if asked_below(a, m, i, r) {
            if m < n {
                assert(a.take(n)[m] == a[m]);
                let y = lemma_took_act(h, a.take(n), rx.drop_last(), m, m);
                assert(l2[y] == rx.drop_last()[y]);
                assert(quic::conn::frame_retires_below(l2[y].p.frames[i], (r - 1) as u64));
            } else {
                let y = rx.len() - 1;
                assert(l2[y] == pkt_cut(rx.last(), j));
                assert(l2[y].p.frames[i] == rx.last().p.frames[i]);
                assert(quic::conn::frame_retires_below(l2[y].p.frames[i], (r - 1) as u64));
            }
        }
    }
    assert(none_asked(a, n, j, r));
    assert(repeats_at(a, n, j));
}

proof fn lemma_close_there(fs: Seq<Fr>, m: int)
    requires
        0 <= m < fs.len(),
        fs[m].f is ConnectionClose,
    ensures
        last_close(fs) is Some,
    decreases fs.len(),
{
    if m < fs.len() - 1 {
        assert(fs.drop_last()[m] == fs[m]);
        lemma_close_there(fs.drop_last(), m);
    }
}

/// The first frame of a datagram's first packet is its first frame.
proof fn lemma_first_frame(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        ps.len() > 0,
        ps[0].frames.len() > 0,
    ensures
        frames_of(now, to, ps).len() > 0,
        frames_of(now, to, ps)[0].f == ps[0].frames[0],
    decreases ps.len(),
{
    if ps.len() > 1 {
        assert(ps.drop_last()[0] == ps[0]);
        lemma_first_frame(now, to, ps.drop_last());
    } else {
        assert(frames_of(now, to, ps.drop_last()).len() == 0);
    }
}

/// A CONNECTION_CLOSE sent.
pub(crate) proof fn lemma_close_sent(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n < sents(a).len(),
        sents(a)[n].len() > 0 && sents(a)[n][0].frames.len() > 0 && sents(a)[n][0].frames[0] is ConnectionClose,
    ensures
        closed_by_us(h, a) is Some,
    decreases a.len(),
{
    let q = a.drop_last();
    if a.last() is Sent && n == sents(a).len() - 1 {
        let ps = a.last()->Sent_ps;
        lemma_first_frame(0, arbitrary(), ps);
        lemma_close_there(frames_of(0, arbitrary(), ps), 0);
    } else {
        lemma_close_sent(h, q, n);
    }
}

/// The packets of each space, counted.
pub proof fn lemma_spent_acts(h: Seq<Ev>, a: Seq<Act>, out: Seq<SpecOutDatagram>)
    requires
        spent_all(out),
        sents(a) == out.map_values(|l: SpecOutDatagram| l.packets),
    ensures
        exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k),
{
    let k = choose|k: PacketKind| #[trigger] log_pns(out, k).len() >= spent_count(k);
    crate::numbers::lemma_log_nums(out, k);
    crate::numbers::lemma_acts_nums(h, a, k);
    crate::numbers::lemma_count_nums(pkts(h, a), k);
    assert(count_of(pkts(h, a), k) >= spent_count(k));
}

/// The packet that act `i` opened is one the connection took; not the last, if act `j` opened a later one.
proof fn lemma_took_act(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, i: int, j: int) -> (n: int)
    requires
        took(h, a, rx),
        0 <= i <= j < a.len(),
        a[i] is Opened && a[j] is Opened,
    ensures
        0 <= n < rx.len(),
        i < j ==> n < rx.len() - 1,
        a[i]->Opened_p == rx[n].p,
    decreases a.len(),
{
    let q = a.drop_last();
    lemma_took_last(h, a, rx);
    if i == a.len() - 1 {
        rx.len() - 1
    } else if j == a.len() - 1 {
        let n = lemma_took_act(h, q, rx.drop_last(), i, i);
        assert(rx.drop_last()[n] == rx[n]);
        n
    } else if a.last() is Opened {
        let n = lemma_took_act(h, q, rx.drop_last(), i, j);
        assert(rx.drop_last()[n] == rx[n]);
        n
    } else {
        lemma_took_act(h, q, rx, i, j)
    }
}

proof fn lemma_unproved(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>)
    requires
        took(h, a, rx),
        forall|n: int| 0 <= n < rx.len() - 1 ==> !((#[trigger] rx[n]).p.kind is Handshake),
    ensures
        unproved(a),
{
    assert forall|i: int, j: int| #![trigger a[i], a[j]] 0 <= i < j < a.len() && a[j] is Opened implies !(a[i] is Opened
        && a[i]->Opened_p.kind is Handshake) by {
        if a[i] is Opened {
            let n = lemma_took_act(h, a, rx, i, j);
        }
    }
}

/// ... and where no packet it took is a Handshake packet, none that the acts opened is.
proof fn lemma_unshaken(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>)
    requires
        took(h, a, rx),
        forall|n: int| 0 <= n < rx.len() ==> !((#[trigger] rx[n]).p.kind is Handshake),
    ensures
        crate::gone_fits::unshaken(a),
{
    reveal(crate::gone_fits::unshaken);
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
        if a[i] is Opened {
            let n = lemma_took_act(h, a, rx, i, i);
        }
    }
}

/// The acts `a` have the packets and the datagrams that connection `c` logged.
#[verifier::opaque]
pub open spec fn logs_as(h: Seq<Ev>, a: Seq<Act>, c: SpecConn) -> bool {
    &&& took(h, a, c.rx_log)
    &&& sents(a) == c.v_out_log().map_values(|l: SpecOutDatagram| l.packets)
}

pub proof fn lemma_logs_as(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer)
    requires
        life_like(h, s, l, q),
    ensures
        logs_as(h, l.acts, q.h3s.conn),
{
    reveal(life_like);
    reveal(told_by);
    reveal(quictls::api_spec::qs_link::pkts_told);
    crate::credit::lemma_pkts_norm(raw(h, l.acts));
    crate::credit::lemma_pkts_norm(q.log);
    reveal(logs_as);
}

/// A close that the connection logged is one of the acts.
pub proof fn lemma_closed_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn)
    requires
        logs_as(h, a, c),
        closed_sent(c),
    ensures
        closed_by_us(h, a) is Some,
{
    reveal(logs_as);
    let n = choose|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n]);
    assert(sents(a)[n] == c.v_out_log()[n].packets);
    lemma_close_sent(h, a, n);
}

/// So is the client's close that it took.
pub proof fn lemma_peer_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn)
    requires
        logs_as(h, a, c),
        peer_end(c),
    ensures
        last_close(frames_in(h, a)) is Some,
{
    reveal(logs_as);
    let rx = c.rx_log;
    let n = choose|n: int| 0 <= n < rx.len() && pkt_closes(#[trigger] rx[n]);
    let i = choose|i: int| 0 <= i < rx[n].p.frames.len() && (#[trigger] rx[n].p.frames[i]) is ConnectionClose;
    let m = lemma_frame_came(h, a, rx, n, i);
    lemma_close_there(frames_in(h, a), m);
}

/// The act that took packet `n` of what the connection took.
pub proof fn lemma_frame_act(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, n: int) -> (k: int)
    requires
        took(h, a, rx),
        0 <= n < rx.len(),
    ensures
        0 <= k < a.len(),
        a[k] matches Act::Opened { p, .. } && p == rx[n].p,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(rx.map_values(|x: RxPkt| x.p).len() == rx.len());
        assert(raw(h, a) =~= Seq::<quictls::glue::TlsCall>::empty());
        assert(false);
        0
    } else {
        let q = a.drop_last();
        lemma_took_last(h, a, rx);
        if a.last() is Opened && n == rx.len() - 1 {
            a.len() - 1
        } else if a.last() is Opened {
            assert(rx.drop_last()[n] == rx[n]);
            lemma_frame_act(h, q, rx.drop_last(), n)
        } else {
            lemma_frame_act(h, q, rx, n)
        }
    }
}

/// A datagram that ends in a token the connection has been given, when no act is of a later datagram.
pub proof fn lemma_token_told(h: Seq<Ev>, a: Seq<Act>, n: int, x: Seq<u8>, c: SpecConn)
    requires
        logs_as(h, a, c),
        0 <= n < h.len(),
        ends_with(h[n], x),
        token_told(c.rx_log, x),
        all_within(a, n + 1),
    ensures
        token_came(h, a, n + 1),
{
    reveal(logs_as);
    let rx = c.rx_log;
    let (i, j) = choose|i: int, j: int| #[trigger] token_at(rx, i, j, x);
    let k = lemma_frame_act(h, a, rx, i);
    assert(within(a[k], n + 1));
    assert(a[k]->Opened_p.frames[j] == rx[i].p.frames[j]);
    assert(token_given_by(h, a, k, n));
}

/// It is known still of more acts, at a later point.
pub proof fn lemma_token_later(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int, at2: int)
    requires
        a.is_prefix_of(b),
        at <= at2,
    ensures
        token_came(h, a, at) ==> token_came(h, b, at2),
{
    if token_came(h, a, at) {
        let (n, k) = choose|n: int, k: int| 0 <= n < at && n < h.len() && h[n] is Recv && #[trigger] token_given_by(h, a, k, n);
        assert(b[k] == b.take(a.len() as int)[k]);
        assert(token_given_by(h, b, k, n));
    }
}

/// Nor does loss recovery's acts' being there change it.
pub proof fn lemma_token_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        strip(a) == strip(b),
    ensures
        token_came(h, a, at) ==> token_came(h, b, at),
{
    if token_came(h, a, at) {
        let (n, k) = choose|n: int, k: int| 0 <= n < at && n < h.len() && h[n] is Recv && #[trigger] token_given_by(h, a, k, n);
        let m = crate::strip::lemma_place(b, a, k);
        assert(token_given_by(h, b, m, n));
    }
}

/// So it is of a slot's life once a datagram it took up ended in such a token (`gone::tok_unit`).
#[verifier::spinoff_prover]
pub proof fn lemma_tok_came(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c) || led_of(run, units, k).0.who.contains_key(c),
    ensures
        tok_since(run, units, k, c) ==> led_of(run, units, k).0.who.contains_key(c) && token_came(
            h,
            led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts,
            run[k].hist.len() as int,
        ),
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
    assert(led_of(run, units, k).0.who.dom() == run[k].slots.dom());
    assert(run[k].slots.dom().contains(c));
    if tok_since(run, units, k, c) {
        reveal(tok_since);
        let i = choose|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] tok_unit(run[i], units[i], run[i + 1], c);
        assert(stays(run, c, i + 1, k));
        lemma_who_back(h, cfg, run, units, i + 1, k, c);
        let j = led_of(run, units, i + 1).0.who[c];
        lemma_tok_at(h, cfg, run, units, i, c);
        lemma_life_later(h, cfg, run, units, i + 1, k, j);
        let a = led_of(run, units, i + 1).0.ls[j].acts;
        let b = led_of(run, units, k).0.ls[j].acts;
        crate::over_why::lemma_hist_on(h, cfg, run, units, i + 1, k);
        lemma_token_later(h, a, b, run[i + 1].hist.len() as int, run[k].hist.len() as int);
    }
}

/// ... at the view after that datagram.
#[verifier::spinoff_prover]
proof fn lemma_tok_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i + 1].slots.contains_key(c),
        tok_unit(run[i], units[i], run[i + 1], c),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c),
        token_came(h, led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts, run[i + 1].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    let new = run[i + 1];
    let x = crate::gone::lemma_tok_end(run[i], units[i], new, c);
    let n = new.hist.len() - 1;
    lemma_tok_view(h, cfg, run, units, i + 1, c);
    let w = led_of(run, units, i + 1).0;
    assert(h[n] == new.hist[n]);
    lemma_token_told(h, w.ls[w.who[c]].acts, n, x, new.slots[c].q.h3s.conn);
}

/// What `lemma_token_told` asks of a slot at a view.
#[verifier::spinoff_prover]
proof fn lemma_tok_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        led_of(run, units, k).0.who.contains_key(c),
        logs_as(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, run[k].slots[c].q.h3s.conn),
        all_within(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, run[k].hist.len() as int),
        run[k].hist.len() <= h.len(),
        forall|n: int| 0 <= n < run[k].hist.len() ==> h[n] == #[trigger] run[k].hist[n],
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
    assert(led_of(run, units, k).0.who.dom().contains(c));
    let w = led_of(run, units, k).0;
    lemma_view_told(h, cfg, run, units, k, c);
    lemma_logs_as(h, run[k], w.ls[w.who[c]], run[k].slots[c].q);
    crate::shut_silent::lemma_acts_in(h, cfg, run, units, k, c);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert forall|n: int| 0 <= n < run[k].hist.len() implies h[n] == #[trigger] run[k].hist[n] by {
        assert(h.take(run[k].hist.len() as int)[n] == h[n]);
    }
}

/// `master::end_told` without the client's asking us to retire connection IDs, which ends a connection only where it has two paths
/// (`gone::retire_end`).
pub open spec fn end_kept(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| token_came(h, a, at)
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_path(h, a)
}

/// The reasons that a connection's logs give are the acts'.
pub proof fn lemma_logs_gone(h: Seq<Ev>, a: Seq<Act>, at: int, c: SpecConn)
    requires
        logs_as(h, a, c),
        0 <= at <= h.len(),
        closed_sent(c) || peer_end(c) || token_came(h, a, at) || retire_end(c) || spent_all(c.out_log),
    ensures
        end_told(h, a, at),
        !retire_end(c) ==> end_kept(h, a, at),
        retire_end(c) && first_scid(a) == c.hs.ids@.client_scid ==> told_retire_again(a) || end_kept(h, a, at),
        // what a close of ours, one of the client's or a token shows is no number
        closed_sent(c) || peer_end(c) || token_came(h, a, at) ==> closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || token_came(h, a, at),
        retire_end(c) && first_scid(a) == c.hs.ids@.client_scid ==> told_retire_again(a) || closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some,
        // but for a token, what ends it is in the acts whatever came in a datagram
        closed_sent(c) || peer_end(c) || retire_end(c) || spent_all(c.out_log) ==> told_logs(h, a),
        closed_sent(c) || peer_end(c) ==> closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some,
{
    reveal(logs_as);
    reveal(end_told);
    let rx = c.rx_log;
    if closed_sent(c) {
        lemma_closed_told(h, a, c);
    } else if peer_end(c) {
        lemma_peer_told(h, a, c);
    } else if retire_end(c) {
        let n = lemma_last_took(h, a, rx);
        let i = choose|i: int| 0 <= i < rx.last().p.frames.len() && quic::conn::retires(#[trigger] rx.last().p.frames[i]);
        assert(a[n]->Opened_p.frames[i] is NewConnectionId);
        assert(retires_at(a, n));
        assert(told_retire(a));
        if first_scid(a) == c.hs.ids@.client_scid {
            lemma_again_told(h, a, c);
        }
    } else if spent_all(c.out_log) {
        lemma_unfold_v_out_log(c);
        lemma_spent_acts(h, a, c.out_log);
    }
}

/// `end_told` by the acts alone, but for a PATH_CHALLENGE unanswered: an end closed it, or it had nothing to send with, or its numbers
/// are used up.
pub open spec fn told_logs(h: Seq<Ev>, a: Seq<Act>) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| told_retire(a)
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
}

/// Acts that open nothing bring no frame.
pub proof fn lemma_in_quiet(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
    ensures
        frames_in(h, a) == frames_in(h, b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < q.len() implies !live_act(#[trigger] q[i]) by {
            assert(q[i] == b[i]);
        }
        lemma_in_quiet(h, a, q);
        assert(!live_act(b[b.len() - 1]));
    }
}

/// A close of ours stays one as the acts go on.
pub proof fn lemma_closed_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        closed_by_us(h, a) is Some,
    ensures
        closed_by_us(h, b) is Some,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(q.take(a.len() as int) =~= a);
        lemma_closed_on(h, a, q);
    }
}

/// A connection that drains was closed by its client, or reset; or it sent a close; and that is known ever after.
pub proof fn lemma_drain_gone(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int, at2: int, c: SpecConn)
    requires
        logs_as(h, a, c),
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
        0 <= at <= at2 <= h.len(),
        closed_sent(c) || peer_end(c) || token_came(h, a, at),
    ensures
        end_told(h, b, at2),
        end_kept(h, b, at2),
        closed_by_us(h, b) is Some || last_close(frames_in(h, b)) is Some || token_came(h, b, at2),
        peer_end(c) ==> last_close(frames_in(h, b)) is Some,
{
    lemma_in_quiet(h, a, b);
    reveal(logs_as);
    reveal(end_told);
    let rx = c.rx_log;
    if peer_end(c) {
        let n = choose|n: int| 0 <= n < rx.len() && pkt_closes(#[trigger] rx[n]);
        let i = choose|i: int| 0 <= i < rx[n].p.frames.len() && (#[trigger] rx[n].p.frames[i]) is ConnectionClose;
        let m = lemma_frame_came(h, a, rx, n, i);
        lemma_close_there(frames_in(h, a), m);
    }
    if closed_sent(c) {
        lemma_closed_told(h, a, c);
        lemma_closed_on(h, a, b);
    } else if !peer_end(c) {
        lemma_token_later(h, a, b, at, at2);
    }
}

// =====================================================================================================================
// The unit that dropped the state
// =====================================================================================================================

/// The connection of slot `c` was Closed when the unit dropped it.
proof fn lemma_dropped_closed(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        w.who.contains_key(c),
        !moved_next(old, u, new, w).who.contains_key(c),
    ensures
        u == (Unit::Slot { c }),
        old.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Closed,
{
    reveal(moved_next);
}

/// Where life `j`, over at view `k`, lost its slot `c`: the unit `i`.
pub open spec fn gone_unit(run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int, c: ConnId) -> bool {
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    &&& 0 <= i < k
    &&& w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len()
    &&& run[i].slots.contains_key(c)
    &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed
    &&& w2.ls[j].acts == w.ls[j].acts.push(Act::Gone { at: run[i].hist.len() as int })
}

#[verifier::spinoff_prover]
proof fn lemma_gone_step(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int) -> (c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        over(w2.ls[j]),
        j < w.ls.len() ==> !over(w.ls[j]),
    ensures
        0 <= j < w.ls.len(),
        w.who.contains_key(c) && w.who[c] == j,
        old.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Closed,
        w2.ls[j].acts == w.ls[j].acts.push(Act::Gone { at: old.hist.len() as int }),
{
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_worlds(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(!led(w2, j)) by {
        if led(w2, j) {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
        }
    }
    if j >= w.ls.len() {
        lemma_moved_born(old, u, new, w);
        let c = new_slot(old, new);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(false);
    }
    lemma_dropped_acts(h, old, u, new, w, w2, j);
    assert(led(w, j));
    let c = leader(w, j);
    assert(w.who.contains_key(c) && w.who[c] == j);
    assert(!w2.who.contains_key(c)) by {
        if w2.who.contains_key(c) {
            assert(w2.who[c] == j);
        }
    }
    lemma_dropped_closed(old, u, new, w, c);
    c
}

pub proof fn lemma_gone_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int) -> (r: (int, ConnId))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        over(led_of(run, units, k).0.ls[j]),
    ensures
        gone_unit(run, units, k, j, r.0, r.1),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
        (0, arbitrary())
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_went_on(h, cfg, run, units, i);
        if j < w.ls.len() && over(w.ls[j]) {
            lemma_went_grows(h, run[i], units[i], run[k], w, w2);
            lemma_went_worlds(h, run[i], units[i], run[k], w, w2);
            assert(ticks_ok(run[i].hist, w.ls[j]));
            assert(life_grows(w.ls[j], w2.ls[j]));
            lemma_over_still(run[k], w.ls[j], w2.ls[j]);
            lemma_gone_unit(h, cfg, run, units, i, j)
        } else {
            let c = lemma_gone_step(h, run[i], units[i], run[k], w, w2, j);
            (i, c)
        }
    }
}

// =====================================================================================================================
// From one view to a later one
// =====================================================================================================================

/// The life as it was at a view.
pub proof fn lemma_life_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        j < led_of(run, units, k).0.ls.len(),
        life_grows(led_of(run, units, m).0.ls[j], led_of(run, units, k).0.ls[j]),
    decreases k - m,
{
    hide(server_ok_run);
    let l = led_of(run, units, m).0.ls[j];
    if m == k {
        assert(l.acts.take(l.acts.len() as int) =~= l.acts);
        assert forall|id: u64| #[trigger] l.out.contains_key(id) implies l.out[id].is_prefix_of(l.out[id]) by {
            assert(l.out[id].take(l.out[id].len() as int) =~= l.out[id]);
        }
    } else {
        lemma_life_later(h, cfg, run, units, m, k - 1, j);
        lemma_went_on(h, cfg, run, units, k - 1);
        lemma_went_grows(h, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0);
        lemma_grows_twice(l, led_of(run, units, k - 1).0.ls[j], led_of(run, units, k).0.ls[j]);
    }
}

proof fn lemma_submap_on<K, V>(a: IMap<K, V>, b: IMap<K, V>, c: IMap<K, V>)
    requires
        a.submap_of(b),
        b.submap_of(c),
    ensures
        a.submap_of(c),
{
    assert forall|k: K| #[trigger] a.dom().contains(k) implies #[trigger] c.dom().contains(k) && a[k] == c[k] by {
        assert(b.dom().contains(k));
    }
}

proof fn lemma_grows_twice(a: Life, b: Life, c: Life)
    requires
        life_grows(a, b),
        life_grows(b, c),
    ensures
        life_grows(a, c),
{
    assert(c.acts.take(a.acts.len() as int) =~= b.acts.take(a.acts.len() as int));
    assert(a.acts.is_prefix_of(c.acts));
    assert(a.ids.submap_of(c.ids) && a.chals.submap_of(c.chals)) by {
        lemma_submap_on(a.ids, b.ids, c.ids);
        lemma_submap_on(a.chals, b.chals, c.chals);
    }
    assert forall|id: u64| #[trigger] a.out.contains_key(id) implies c.out.contains_key(id) && a.out[id].is_prefix_of(c.out[id]) by {
        assert(b.out.contains_key(id));
        assert(c.out[id].take(a.out[id].len() as int) =~= b.out[id].take(a.out[id].len() as int));
    }
}

/// Slot `c`, there from view `m` to view `k`, is one life's.
pub proof fn lemma_who_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
    ensures
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
    decreases k - m,
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, m);
    assert(run[m].slots.contains_key(c));
    assert(led_of(run, units, m).0.who.dom().contains(c));
    if m < k {
        assert(stays(run, c, m, k - 1));
        lemma_who_back(h, cfg, run, units, m, k - 1, c);
        lemma_led_heard(h, cfg, run, units, k);
        assert(run[k].slots.contains_key(c));
        assert(led_of(run, units, k).0.who.dom().contains(c));
        lemma_went_on(h, cfg, run, units, k - 1);
        lemma_went_grows(h, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0);
    }
}

/// The run, and its lives, as `lifted::lemma_accounts_proved` has them.
#[verifier::opaque]
pub open spec fn run_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& run_ok(h, cfg, run, units)
    &&& lives_told(h, cfg, ls)
    &&& lives_are(run, units, ls)
}

/// The client is not shown to be at the address in use, or it used two.
#[verifier::opaque]
pub open spec fn held_told(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    unproved(a) || moved_about(h, l)
}

// =====================================================================================================================
// A timer that ran out
// =====================================================================================================================

/// The deadline of slot `c`, by the acts `a` of its life.
#[verifier::spinoff_prover]
proof fn lemma_deadline_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64)
    requires
        a.len() > 0,
        time_of(h, a) == now,
        now < u64::MAX,
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.v_deadline_passed(now),
        s.q.h3s.conn.lc.idle.last == last_active(h, a),
        s.started == time_of(h, a.take(1)),
        hs_at(s),
        s.q.h3s.conn.live.complete == hs_complete(h, cfg, l, a),
        s.q.h3s.conn.hs.local_tp@.max_idle_timeout == cfg.params@.max_idle_timeout,
        (match s.q.h3s.conn.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0 }) == their_tp(tls(h, cfg, l, a).1).max_idle_timeout,
    ensures
        times_up(h, cfg, l, a),
{
    let k = s.q.h3s.conn;
    lemma_unfold_v_deadline_passed(k, now);
    lemma_unfold_v_phase_spec(k);
    lemma_unfold_v_idle_term(k);
    lemma_unfold_v_hs_dl_spec(k);
}

/// What an open slot's TLS says, by the acts.
#[verifier::spinoff_prover]
proof fn lemma_slot_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, s: SpecServer, q: SpecQuicServer)
    requires
        life_like(h, s, m, q),
        s.cfg == cfg,
        slot_told(s.hist, cfg, m, q),
        m.tp == l.tp,
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, l.tp, od, at),
    ensures
        q.h3s.conn.live.complete == hs_complete(h, cfg, l, m.acts),
        q.h3s.conn.hs.local_tp@.max_idle_timeout == cfg.params@.max_idle_timeout,
        (match q.h3s.conn.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0 }) == their_tp(tls(h, cfg, l, m.acts).1).max_idle_timeout,
{
    hide(their_tp);
    hide(quictls::api_spec::qs_view::tp_told);
    assert(told_by(h, cfg.chains, m, q.log)) by {
        reveal(life_like);
    }
    crate::ran::lemma_tls_at(h, cfg, m, q);
    crate::sealed::lemma_tls_life(h, cfg, l, m, m.acts);
    assert(tls(h, cfg, l, m.acts).0 == q.tls.hs && tls(h, cfg, l, m.acts).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        reveal(crate::ran::tls_at);
    }
    lemma_sound_told(q);
    lemma_unfold_v_live(q.h3s.conn, PacketKind::OneRtt);
    lemma_ours(h, cfg, q);
    assert(quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_theirs(q);
}

/// The path in use had a challenge out, whose time passed.
proof fn lemma_path_asked(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64, p: u64)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.paths.paths.wf(),
        expired(q.h3s.conn.paths.paths.path(q.h3s.conn.paths.paths.active_spec()), now),
    ensures
        asked_path(h, a),
{
    let ps = q.h3s.conn.paths.paths;
    let x = ps.active_spec();
    ps.lemma_wf();
    let d = (ps.path(x).challenge->0).0;
    assert(quic::api_spec::echoes::asked_out(q.h3s.conn, x, d));
    assert(crate::asked_from::waits_at(h, a, d@, m[x])) by {
        reveal(amp_told);
        reveal(crate::asked_from::asks_by);
    }
    reveal(crate::asked_from::waits_at);
    let i = choose|i: int| #[trigger] asks_open(h, a, i, d@, m[x]);
    assert(asks_open(h, a, i, d@, m[x]));
    // the challenge that waits is the last that went, and so the newest that the acts sent to the address
    let y = ps.path(x);
    assert(quic::path::path_ok(y));
    reveal(quic::api_spec::path_run::path_ran);
    assert(tr(ps, x) == ps.amp_trace(x));
    crate::asked_from::lemma_last_ask(y.amp_trace);
    assert(crate::asked_from::newest_to(h, a, d@, m[x])) by {
        reveal(amp_told);
        reveal(crate::asked_from::newest_held);
        assert(ps.has(x) && ps.ever(x));
    }
    let k = choose|k: int| #[trigger] asks_at(h, a, k, d@, m[x]) && newest_ask(h, a, k, m[x]);
    assert(i <= k) by {
        if k < i {
            assert(asks_at(h, a, i, d@, m[x]));
        }
    }
    assert(asks_open(h, a, k, d@, m[x])) by {
        if answered_since(a, k, d@) {
            let n = choose|n: int| k < n < a.len() && answered_by(#[trigger] a[n], d@);
            assert(answered_since(a, i, d@));
        }
    }
}

proof fn lemma_path_ever(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64, p: u64)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        expired(q.h3s.conn.paths.paths.path(q.h3s.conn.paths.paths.active_spec()), now),
    ensures
        asked_ever(h, a),
{
    reveal(amp_told);
    let ps = q.h3s.conn.paths.paths;
    let x = ps.active_spec();
    ps.lemma_wf();
    assert(ps.has(x) && ps.ever(x));
    let y = ps.path(x);
    assert(quic::path::path_ok(y));
    reveal(quic::api_spec::path_run::path_ran);
    let i = quic::api_spec::path_run::lemma_asked(y.amp_trace);
    assert(tr(ps, x) == ps.amp_trace(x));
    assert(tr(ps, x)[i] == y.amp_trace[i]);
    assert(ev_at(h, a, q.h3s.conn.rx_log, x, tr(ps, x)[i], m));
    let d = y.amp_trace[i]->Asked_data@;
    assert(asked_to(h, a, d, m[x]));
    let f = choose|f: int| 0 <= f < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[f]).peer == m[x] && frames_out(h, a)[f].f == SpecFrame::PathChallenge(d);
    assert(frames_out(h, a)[f].f is PathChallenge);
}

proof fn lemma_out_grown(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        frames_out(h, a).is_prefix_of(frames_out(h, b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        assert(frames_out(h, a).take(frames_out(h, a).len() as int) =~= frames_out(h, a));
    } else {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_out_grown(h, a, b.drop_last());
        let (x, y, z) = (frames_out(h, a), frames_out(h, b.drop_last()), frames_out(h, b));
        assert(z.take(x.len() as int) =~= y.take(x.len() as int));
    }
}

pub(crate) proof fn lemma_asked_later(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
        asked_path(h, a),
    ensures
        asked_path(h, b),
{
    let (i, d, x) = choose|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x) && newest_ask(h, a, i, x);
    assert forall|n: int| a.len() <= n < b.len() implies !answered_by(#[trigger] b[n], d) by {
        assert(!live_act(b[n]));
    }
    crate::asked_from::lemma_open_more(h, a, b, i, d, x);
    assert(newest_ask(h, b, i, x)) by {
        assert forall|j: int, e: Seq<u8>| i < j implies !#[trigger] asks_at(h, b, j, e, x) by {
            if asks_at(h, b, j, e, x) {
                if j < a.len() {
                    assert(b.take(a.len() as int)[j] == a[j]);
                    assert(asks_at(h, a, j, e, x));
                } else {
                    assert(!live_act(b[j]));
                }
            }
        }
    }
}

pub(crate) proof fn lemma_ever_later(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        asked_ever(h, a),
    ensures
        asked_ever(h, b),
{
    lemma_out_grown(h, a, b);
    let i = choose|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is PathChallenge;
    assert(frames_out(h, b)[i] == frames_out(h, b).take(frames_out(h, a).len() as int)[i]);
}

/// The unit whose timer closed slot `c`'s connection: nothing an open connection does is in it, and its acts tell which timer it was.
#[verifier::spinoff_prover]
proof fn lemma_timer_quiet(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        u is Timer,
        w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        ({
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            quiet_since(a, b)
        }),
{
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_worlds(h, old, u, new, w, w2);
    let j = w.who[c];
    assert(life_grows(w.ls[j], w2.ls[j]));
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    assert(b.take(a.len() as int) =~= a);
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(went_on);
    }
    crate::idled::lemma_unit_unmoved(h, old, u, new, w, w2, c);
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    let xs = b.skip(a.len() as int);
    assert(a + xs =~= b);
    assert forall|v: int| a.len() <= v < b.len() implies !live_act(#[trigger] b[v]) by {
        assert(xs[v - a.len()] == b[v]);
        if b[v] is Opened {
            lemma_counts(b, v);
            lemma_counts(b.take(v), a.len() as int);
            assert(b.take(v).take(a.len() as int) =~= a);
        }
    }
    reveal(quiet_since);
}

/// Slot `c` alone leads its life.
pub proof fn lemma_shut_alone(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c),
        !(s.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        shut_at(s, w, w.who[c]),
{
}

/// The timer that closed slot `c`'s connection at unit `m`, by the acts at view `k`.
pub proof fn lemma_timed_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        k <= units.len(),
        timed_slot(run, units, m, k, c),
    ensures
        exists|n: int| #[trigger] timed_out_at(h, cfg, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, n),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    lemma_timer_view(h, cfg, run, units, ls, m, c);
    lemma_timer_after(h, cfg, run, units, m, k, c);
    lemma_timed_by(h, cfg, ls[j], led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
}

proof fn lemma_timed_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a0: Seq<Act>, a: Seq<Act>)
    requires
        a0.is_prefix_of(a),
        !works_on(a, a0.len() as int),
        times_up(h, cfg, l, a0),
    ensures
        exists|n: int| #[trigger] timed_out_at(h, cfg, l, a, n),
{
    hide(times_up);
    assert(a.take(a0.len() as int) == a0);
    assert(timed_out_at(h, cfg, l, a, a0.len() as int));
}

/// The timer unit `u` found the time over for the challenge on the path that slot `c` uses.
pub open spec fn path_out(s: SpecServer, u: Unit, c: ConnId) -> bool {
    let k = s.slots[c].q.h3s.conn;
    expired(k.paths.paths.path(k.paths.paths.active_spec()), clamped(u->Timer_now, k.now))
}

/// ... if a path in use had not answered in time.
pub proof fn lemma_asked_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        path_out(run[m], units[m], c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        asked_path(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    lemma_asked_view(h, cfg, run, units, ls, m, c);
    lemma_timer_after(h, cfg, run, units, m, k, c);
    lemma_asked_later(h, led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
}

pub proof fn lemma_ever_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        path_out(run[m], units[m], c),
    ensures
        asked_ever(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    lemma_ever_view(h, cfg, run, units, ls, m, c);
    lemma_timer_after(h, cfg, run, units, m, k, c);
    lemma_ever_later(h, led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
}

/// A life with no open connection at view `m` does nothing of one up to view `k`.
pub proof fn lemma_quiet_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        shut_at(run[m], led_of(run, units, m).0, j),
    ensures
        quiet_since(led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts),
{
    hide(server_ok_run);
    lemma_quiet_on(h, cfg, run, units, m, k, j);
    reveal(quiet_since);
}

/// `b` are the acts `a` and more, none of them an open connection's.
#[verifier::opaque]
pub open spec fn quiet_since(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.is_prefix_of(b)
    &&& forall|v: int| a.len() <= v < b.len() ==> !live_act(#[trigger] b[v])
}

pub proof fn lemma_quiet_twice(a: Seq<Act>, b: Seq<Act>, c: Seq<Act>)
    requires
        quiet_since(a, b),
        quiet_since(b, c),
    ensures
        a.is_prefix_of(c),
        !works_on(c, a.len() as int),
{
    reveal(quiet_since);
    assert(c.take(b.len() as int) == b);
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    if works_on(c, a.len() as int) {
        let i = choose|i: int| a.len() <= i < c.len() && #[trigger] live_act(c[i]);
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// From the unit whose timer closed it, the connection does nothing more.
#[verifier::spinoff_prover]
pub proof fn lemma_timer_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (a0, a) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
            a0.is_prefix_of(a) && !works_on(a, a0.len() as int)
        }),
{
    hide(server_ok_run);
    assert(stays(run, c, m, m + 1));
    lemma_who_back(h, cfg, run, units, m, m + 1, c);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let j = w.who[c];
    lemma_went_on(h, cfg, run, units, m);
    lemma_timer_quiet(h, run[m], units[m], run[m + 1], w, w1, c);
    lemma_went_worlds(h, run[m], units[m], run[m + 1], w, w1);
    lemma_shut_alone(run[m + 1], w1, c);
    lemma_quiet_since(h, cfg, run, units, m + 1, k, j);
    lemma_quiet_twice(w.ls[j].acts, w1.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
}

/// ... and at the view it ran out in.
#[verifier::spinoff_prover]
pub proof fn lemma_timer_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        timed_slot(run, units, m, m + 1, c),
    ensures
        times_up(h, cfg, ls[led_of(run, units, m).0.who[c]], led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[m], led_of(run, units, m).0);
    let j = w.who[c];
    let (l, q) = (w.ls[j], s.slots[c].q);
    let now = units[m]->Timer_now;
    assert(unit_turn(s, units[m]) && unit_ok(s, units[m], run[m + 1]));
    assert(now == s.last_now);
    assert(crate::dropped::slot_sound(q)) by {
        reveal(crate::dropped::slots_sound);
    }
    let k = q.h3s.conn;
    assert(quic::api::conn::conn_inv(k)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_over(h, cfg, run, units, m, c);
    assert(!(k.v_phase_spec() is Closed) ==> k.now <= now) by {
        reveal(state_told);
    }
    lemma_led_heard(h, cfg, run, units, m);
    assert(0 <= j < w.ls.len());
    lemma_view_told(h, cfg, run, units, m, c);
    assert(slot_told(s.hist, s.cfg, l, q)) by {
        reveal(heard_ok);
    }
    lemma_cfg_upto(h, cfg, run, units, m);
    lemma_life_later(h, cfg, run, units, m, units.len() as int, j);
    assert(j < ls.len() && ls[j].tp == l.tp) by {
        reveal(lives_are);
    }
    assert(exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, ls[j].tp, od, at)) by {
        crate::reasons::lemma_began(h, cfg, ls, j);
    }
    lemma_slot_tls(h, cfg, ls[j], l, s, q);
    lemma_idled(h, cfg, run, units, m);
    lemma_started(h, cfg, run, units, m);
    lemma_slot_from(h, cfg, run, units, m, c);
    assert(l.acts.len() > 0 && time_of(h, l.acts) == now && k.lc.idle.last == last_active(h, l.acts)) by {
        reveal(idled_at);
    }
    assert(s.slots[c].started == time_of(h, l.acts.take(1))) by {
        reveal(started_at);
    }
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
    lemma_deadline_told(h, cfg, ls[j], s.slots[c], l.acts, now);
}

#[verifier::spinoff_prover]
proof fn lemma_asked_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        times_out(run[m], units[m], run[m + 1], c),
        path_out(run[m], units[m], c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        asked_path(h, led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[m], led_of(run, units, m).0);
    let j = w.who[c];
    let (l, q) = (w.ls[j], s.slots[c].q);
    let now = units[m]->Timer_now;
    assert(unit_turn(s, units[m]) && unit_ok(s, units[m], run[m + 1]));
    assert(now == s.last_now);
    assert(crate::dropped::slot_sound(q)) by {
        reveal(crate::dropped::slots_sound);
    }
    let k = q.h3s.conn;
    assert(quic::api::conn::conn_inv(k)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_over(h, cfg, run, units, m, c);
    assert(!(k.v_phase_spec() is Closed) ==> k.now <= now) by {
        reveal(state_told);
    }
    lemma_led_heard(h, cfg, run, units, m);
    assert(0 <= j < w.ls.len());
    lemma_amps_upto(h, cfg, run, units, m);
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    lemma_path_asked(h, w.owner, j, s.hist.len() as int, l.acts, q, s.slots[c].addrs, clamped(now, k.now), k.v_pto_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_ever_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        times_out(run[m], units[m], run[m + 1], c),
        path_out(run[m], units[m], c),
    ensures
        asked_ever(h, led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[m], led_of(run, units, m).0);
    let j = w.who[c];
    let (l, q) = (w.ls[j], s.slots[c].q);
    let now = units[m]->Timer_now;
    assert(unit_turn(s, units[m]) && unit_ok(s, units[m], run[m + 1]));
    assert(now == s.last_now);
    assert(crate::dropped::slot_sound(q)) by {
        reveal(crate::dropped::slots_sound);
    }
    let k = q.h3s.conn;
    assert(quic::api::conn::conn_inv(k)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_over(h, cfg, run, units, m, c);
    assert(!(k.v_phase_spec() is Closed) ==> k.now <= now) by {
        reveal(state_told);
    }
    lemma_led_heard(h, cfg, run, units, m);
    assert(0 <= j < w.ls.len());
    lemma_amps_upto(h, cfg, run, units, m);
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    lemma_path_ever(h, w.owner, j, s.hist.len() as int, l.acts, q, s.slots[c].addrs, clamped(now, k.now), k.v_pto_spec());
}

// =====================================================================================================================
// Where a slot's addresses came from
// =====================================================================================================================

/// A datagram of life `j` came from `x`.
pub open spec fn came_from(h: Seq<Ev>, o: Map<int, int>, j: int, x: Addr) -> bool {
    exists|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv && ev_peer(h[at]) == x
}

/// Each address that a slot holds is one its life's datagrams came from.
#[verifier::opaque]
pub open spec fn addrs_came(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId, p: PathId| #![trigger w.who.contains_key(c), s.slots[c].addrs.contains_key(p)]
        w.who.contains_key(c) && s.slots[c].addrs.contains_key(p) ==> came_from(h, w.owner, w.who[c], s.slots[c].addrs[p])
}

/// What a unit does to the addresses of a slot.
pub open spec fn addrs_next(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    new.slots[c].addrs == old.slots[c].addrs || (u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c)
        && delivered(old, c, d, from, now, rnd, new) && new.slots[c].addrs.submap_of(old.slots[c].addrs.insert(new_path(old, new, c), from)))
}

/// The path that slot `c` took on.
pub open spec fn new_path(old: SpecServer, new: SpecServer, c: ConnId) -> PathId {
    choose|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) && !old.slots[c].addrs.contains_key(p)
}

#[verifier::spinoff_prover]
proof fn lemma_addrs_next(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        addrs_next(old, u, new, c),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            if new.slots[c].addrs != old.slots[c].addrs {
                assert(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new));
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
                if old.slots[c].addrs.contains_key(path) {
                    assert(old.slots[c].addrs.insert(path, from) =~= old.slots[c].addrs);
                }
                assert(new.slots[c].addrs.contains_key(path) && !old.slots[c].addrs.contains_key(path));
                let p = new_path(old, new, c);
                assert(p == path);
            }
        },
        _ => {},
    }
}

/// The datagram that slot `c` heard is its life's.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_own(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new),
    ensures
        acts_next(old, u, new, w).owner.contains_key(old.hist.len() as int),
        acts_next(old, u, new, w).owner[old.hist.len() as int] == w.who[c],
        old.hist.len() < new.hist.len(),
        new.hist[old.hist.len() as int] is Recv,
        ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
}

/// The slot a unit makes has the one address its datagram came from.
#[verifier::spinoff_prover]
pub proof fn lemma_born_own(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        !old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        ({
            let (n, v) = (old.hist.len() as int, acts_next(old, u, new, w));
            &&& u is Datagram
            &&& v.owner.contains_key(n) && v.owner[n] == w.ls.len()
            &&& v.who.contains_key(c) && v.who[c] == w.ls.len()
            &&& n < new.hist.len() && new.hist[n] is Recv
            &&& forall|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) ==> new.slots[c].addrs[p] == ev_peer(new.hist[n])
        }),
{
    let (d0, now0, r0, tp0, ev0) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(shell_route(old, d, from) is NewInitial);
    assert(accepted(old, d, from, now, rnd, new));
    assert(new.slots != old.slots);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(new_slot(old, new) == c);
}

/// `lemma_addrs_step` of one address of one slot.
#[verifier::spinoff_prover]
proof fn lemma_addrs_one(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, p: PathId)
    requires
        went_on(h, old, u, new, w, w2),
        addrs_came(h, old, w),
        w2.who.contains_key(c),
        new.slots[c].addrs.contains_key(p),
    ensures
        came_from(h, w2.owner, w2.who[c], new.slots[c].addrs[p]),
{
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_worlds(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    crate::amps::lemma_owner_on(old, u, new, w);
    let n = old.hist.len() as int;
    assert(new.slots.dom().contains(c));
    if w.who.contains_key(c) {
        assert(old.slots.dom().contains(c));
        lemma_addrs_next(old, u, new, c);
        if old.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == old.slots[c].addrs[p] {
            assert(came_from(h, w.owner, w.who[c], old.slots[c].addrs[p])) by {
                reveal(addrs_came);
            }
            let at = choose|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == w.who[c] && 0 <= at < h.len() && h[at] is Recv
                && ev_peer(h[at]) == old.slots[c].addrs[p];
            assert(w2.owner.contains_key(at));
        } else {
            lemma_heard_own(old, u, new, w, c);
            assert(h[n] == new.hist[n]);
            assert(w2.owner.contains_key(n));
        }
    } else {
        assert(!old.slots.contains_key(c)) by {
            if old.slots.contains_key(c) {
                assert(old.slots.dom().contains(c));
            }
        }
        lemma_born_own(old, u, new, w, c);
        assert(h[n] == new.hist[n]);
        assert(w2.owner.contains_key(n));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_addrs_step(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        went_on(h, old, u, new, w, w2),
        addrs_came(h, old, w),
    ensures
        addrs_came(h, new, w2),
{
    assert forall|c: ConnId, p: PathId| #![trigger w2.who.contains_key(c), new.slots[c].addrs.contains_key(p)]
        w2.who.contains_key(c) && new.slots[c].addrs.contains_key(p) implies came_from(h, w2.owner, w2.who[c], new.slots[c].addrs[p]) by {
        lemma_addrs_one(h, old, u, new, w, w2, c, p);
    }
    reveal(addrs_came);
}

pub(crate) proof fn lemma_addrs_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        addrs_came(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_addrs_upto(h, cfg, run, units, k - 1);
        lemma_went_on(h, cfg, run, units, k - 1);
        lemma_addrs_step(h, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0);
    } else {
        assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
        reveal(addrs_came);
    }
}

// =====================================================================================================================
// A close held back
// =====================================================================================================================

/// The close held back at the clock read `i`: two paths, or an address not validated before the last packet.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        holds_back(run[i], units[i], c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            (unproved(led_of(run, units, i).0.ls[j].acts) && crate::gone_fits::unshaken(led_of(run, units, i).0.ls[j].acts)) || moved_about(h, ls[j])
        }),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let v = s.slots[c].q.h3s.conn;
    assert(unit_ok(s, units[i], run[i + 1]));
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
        reveal(crate::dropped::slot_sound);
    }
    let g = v.paths.paths;
    if forall|p: PathId, q: PathId| #[trigger] g.has(p) && #[trigger] g.has(q) ==> p == q {
        assert forall|n: int| 0 <= n < v.rx_log.len() implies !((#[trigger] v.rx_log[n]).p.kind is Handshake) by {
            quic::api_spec::held::lemma_held_back(v, n);
        }
        lemma_view_told(h, cfg, run, units, i, c);
        lemma_logs_as(h, s, w.ls[j], s.slots[c].q);
        reveal(logs_as);
        lemma_unshaken(h, w.ls[j].acts, v.rx_log);
        lemma_unproved(h, w.ls[j].acts, v.rx_log);
    } else {
        let (p, q) = choose|p: PathId, q: PathId| #[trigger] g.has(p) && #[trigger] g.has(q) && p != q;
        let m = s.slots[c].addrs;
        lemma_slots_on_paths(h, cfg, run, units, i);
        assert(slot_on_paths(s.slots[c]) && addrs_apart(m)) by {
            reveal(slots_on_paths);
        }
        quic::api_spec::conn_paths::lemma_conn_paths(v);
        assert(m.dom().contains(p) && m.dom().contains(q));
        assert(m[p] != m[q]);
        lemma_addrs_upto(h, cfg, run, units, i);
        assert(came_from(h, w.owner, j, m[p]) && came_from(h, w.owner, j, m[q])) by {
            reveal(addrs_came);
        }
        crate::attributed::lemma_for_upto(h, cfg, run, units, i, ls);
        reveal(crate::attributed::all_for);
        let a = choose|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && 0 <= at < h.len() && h[at] is Recv && ev_peer(h[at]) == m[p];
        let b = choose|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && 0 <= at < h.len() && h[at] is Recv && ev_peer(h[at]) == m[q];
        assert(came_for(h, ls[j], a) && came_for(h, ls[j], b));
        assert(h[a] is Recv && h[b] is Recv);
    }
}

/// So it is still when the life did nothing that an open connection does.
proof fn lemma_unproved_later(a: Seq<Act>, b: Seq<Act>)
    requires
        quiet_since(a, b),
        unproved(a),
    ensures
        unproved(b),
{
    reveal(quiet_since);
    assert forall|i: int, j: int| #![trigger b[i], b[j]] 0 <= i < j < b.len() && b[j] is Opened implies !(b[i] is Opened
        && b[i]->Opened_p.kind is Handshake) by {
        if j >= a.len() {
            assert(!live_act(b[j]));
        }
        assert(b.take(a.len() as int) == a);
        assert(a[i] == b[i] && a[j] == b[j]);
    }
}

/// From the clock read that found the close held back, the connection does nothing that an open one does.
pub proof fn lemma_held_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < k <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        holds_back(run[i], units[i], c),
    ensures
        quiet_since(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, led_of(run, units, k).0.ls[led_of(run, units, i).0.who[c]].acts),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    lemma_led_heard(h, cfg, run, units, i);
    lemma_shut_alone(run[i], w, c);
    lemma_quiet_since(h, cfg, run, units, i, k, w.who[c]);
}

proof fn lemma_held_by(h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quiet_since(a, b),
        unproved(a) || moved_about(h, l),
    ensures
        held_told(h, l, b),
{
    if unproved(a) {
        lemma_unproved_later(a, b);
    }
    reveal(held_told);
}

pub proof fn lemma_held_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < k <= units.len(),
        stays(run, c, i, k),
        holds_back(run[i], units[i], c),
    ensures
        held_told(h, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, i, k, c);
    lemma_held_view(h, cfg, run, units, ls, i, c);
    lemma_held_after(h, cfg, run, units, i, k, c);
    let j = led_of(run, units, i).0.who[c];
    lemma_held_by(h, ls[j], led_of(run, units, i).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
}

/// A connection that is not open while the server waits has a ground for it: the server waits with none that is Closed (`at_rest`), and
/// one that closes has sent its close or is held back.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        units[i] matches Unit::Observe { e } && e is Clock && e->slept is Some,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            gone_else(h, led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int) || moved_about(h, ls[j])
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let (a, q) = (w.ls[j].acts, s.slots[c].q);
    let at = s.hist.len() as int;
    assert(unit_ok(s, units[i], run[i + 1]) && run_ok(h, cfg, run, units) && server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(!(q.h3s.conn.v_phase_spec() is Closed)) by {
        assert(crate::requests::at_rest(s));
        assert(!crate::units::work_due(q));
        reveal(crate::units::work_due);
    }
    lemma_over(h, cfg, run, units, i, c);
    assert(quictls::shut::close_logged(q.h3s.conn) && (q.h3s.conn.v_phase_spec() is Draining ==> peer_end(q.h3s.conn) || tok_since(run, units, i, c))) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    if q.h3s.conn.v_phase_spec() is Closing && q.h3s.conn.v_closes() == 0 {
        crate::gone::lemma_clock_holds(s, units[i], run[i + 1], c);
    }
    if q.h3s.conn.v_phase_spec() is Closing && q.h3s.conn.v_closes() == 0 && crate::gone::holds_back(s, units[i], c) {
        lemma_held_view(h, cfg, run, units, ls, i, c);
        reveal(gone_else);
    } else {
        lemma_view_told(h, cfg, run, units, i, c);
        lemma_logs_as(h, s, w.ls[j], q);
        lemma_tok_came(h, cfg, run, units, i, c);
        lemma_logs_gone(h, a, at, q.h3s.conn);
        reveal(gone_else);
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_gone(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        gone_known(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    assert(ls == led_of(run, units, n).0.ls) by {
        reveal(lives_are);
    }
    let l = ls[j];
    if l.acts.len() > 0 && l.acts.last() is Gone {
        let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
        let a = led_of(run, units, i).0.ls[j].acts;
        let at = run[i].hist.len() as int;
        assert(l.acts.drop_last() =~= a);
        assert(l.acts.last() == (Act::Gone { at }));
        assert(run_told(h, cfg, run, units, ls)) by {
            reveal(run_told);
        }
        lemma_gone_why(h, cfg, run, units, ls, i, c);
    }
}

/// Why a state was dropped, as the run gives it for both lives.
#[verifier::spinoff_prover]
proof fn lemma_gone_ground(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
    ensures
        ({
            let (l, m) = (ls[j], whole(run, units, ls)[j]);
            let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
            (exists|q: int| #[trigger] timed_out_at(h, cfg, l, a, q)) || gone_else(h, a, at) || moved_about(h, l) || failed_shut(h, cfg, l, a) && failed_moved(h, cfg, l, m, a)
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    assert(ls == led_of(run, units, n).0.ls) by {
        reveal(lives_are);
    }
    let l = ls[j];
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    let a = led_of(run, units, i).0.ls[j].acts;
    let at = run[i].hist.len() as int;
    assert(l.acts.drop_last() =~= a);
    assert(l.acts.last() == (Act::Gone { at }));
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    lemma_gone_how_said(h, cfg, run, units, ls, i, c);
    if exists|t: int| #[trigger] timed_slot(run, units, t, i, c) {
        let t = choose|t: int| #[trigger] timed_slot(run, units, t, i, c);
        lemma_timed_told(h, cfg, run, units, ls, t, i, c);
    } else if gone_else_said(h, cfg, l, a, at) {
        assert(gone_else(h, a, at)) by {
            reveal(gone_else);
        }
    }
}

/// The same of the whole life, `m`: its reasons are read off the run too, not off the life without loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_gone_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], whole(run, units, ls)[j]),
        life_timed(h, ls[j]),
        life_timed(h, whole(run, units, ls)[j]),
    ensures
        gone_known(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (l, m) = (ls[j], whole(run, units, ls)[j]);
    if m.acts.len() > 0 && m.acts.last() is Gone {
        lemma_rest_last(l, m);
        lemma_gone_ground(h, cfg, run, units, ls, j);
        let (a, b) = (l.acts.drop_last(), m.acts.drop_last());
        assert(b.is_prefix_of(m.acts));
        crate::blind_gone::lemma_rest_gone_for(h, cfg, l, m, a, b, l.acts.last()->Gone_at);
    }
    lemma_gone_known(h, cfg, m);
}

/// `gone_known`, from its ground.
proof fn lemma_gone_known(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() > 0 && l.acts.last() is Gone ==> gone_for(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at),
    ensures
        gone_known(h, cfg, l),
{
}

/// The timer of slot `c` ran out at unit `m`, by its idle timeout or its handshake's deadline, and the slot stayed until view `i`.
pub open spec fn timed_slot(run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId) -> bool {
    let k = run[m].slots[c].q.h3s.conn;
    let t = clamped(units[m]->Timer_now, k.now);
    &&& 0 <= m < i && stays(run, c, m, i) && times_out(run[m], units[m], run[m + 1], c)
    &&& k.v_phase_spec() is Open && k.v_deadline_passed(t) && !path_out(run[m], units[m], c)
}

/// The acts `a` show the reason of a CONNECTION_CLOSE of ours, and from there on they are none of an open connection's (`shut_from`).
pub open spec fn shut_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|n: int| #[trigger] shut_from(h, cfg, l, a, n)
}

/// `gone_else`, where a client that never proved its address counts only with a close that may have been held back.
pub open spec fn gone_else_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    end_told(h, a, at) || unproved(a) && shut_said(h, cfg, l, a)
}

/// Why slot `c` is Closed at view `i`, the timers of its connection not yet told by its acts.
pub proof fn lemma_gone_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ||| gone_else(h, led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| moved_about(h, ls[j])
            ||| failed_shut(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
                && failed_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts)
            ||| exists|m: int| #[trigger] timed_slot(run, units, m, i, c)
        }),
{
    lemma_gone_how_said(h, cfg, run, units, ls, i, c);
    reveal(gone_else);
}

/// ... and, where it never proved its address, the close held back has its reason.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_how_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ||| gone_else_said(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
                && else_said_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| moved_about(h, ls[j])
            ||| failed_shut(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
                && failed_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts)
            ||| exists|m: int| #[trigger] timed_slot(run, units, m, i, c)
        }),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let (a, q) = (w.ls[j].acts, s.slots[c].q);
    let at = s.hist.len() as int;
    lemma_over(h, cfg, run, units, i, c);
    let x = since(run, units, i, c);
    assert(over_told(s.hist, s.last_now, x, q.h3s.conn)) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    if x.held {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] holds_back(run[m], units[m], c);
        lemma_held_told(h, cfg, run, units, ls, m, i, c);
        crate::over_why::lemma_held_said(h, cfg, run, units, ls, m, i, c);
        reveal(held_told);
    } else if x.timed {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        if !timed_slot(run, units, m, i, c) {
            if run[m].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_asked_told(h, cfg, run, units, ls, m, i, c);
                reveal(end_told);
            } else {
                lemma_ever_told(h, cfg, run, units, ls, m, i, c);
                crate::moved_over::lemma_end_moves(h, cfg, run, units, ls, i, c);
                reveal(end_moves);
                reveal(failed_shut);
                reveal(failed_moved);
            }
        }
    } else {
        lemma_view_told(h, cfg, run, units, i, c);
        lemma_logs_as(h, s, w.ls[j], q);
        lemma_tok_came(h, cfg, run, units, i, c);
        lemma_logs_gone(h, a, at, q.h3s.conn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_gone_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            gone_for(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
        }),
{
    let j = led_of(run, units, i).0.who[c];
    let a = led_of(run, units, i).0.ls[j].acts;
    reveal(gone_for);
    lemma_gone_how(h, cfg, run, units, ls, i, c);
    if exists|m: int| #[trigger] timed_slot(run, units, m, i, c) {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        lemma_timed_told(h, cfg, run, units, ls, m, i, c);
    }
}

} // verus!
