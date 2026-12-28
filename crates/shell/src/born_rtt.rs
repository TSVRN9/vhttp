//! `master::rtt` of a connection that sent no ack-eliciting packet: there is nothing a sample can be of (RFC 9002 §5.1), so the estimate is the
//! initial one. So is that of a connection closed by its first datagram, which sends CONNECTION_CLOSE alone.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use crate::gone_waited::lemma_three;
use crate::home_new::theirs;
use quic::api::recovery::{rec_init, rtt_base, rtt_init};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_peer_mad_spec, lemma_unfold_v_peer_tp_known_spec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::rtt_like;
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;

verus! {

/// Nothing of `ps` elicits an acknowledgment.
pub open spec fn unasking(ps: Seq<Pkt>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !(#[trigger] ps[i]).eliciting
}

pub open spec fn initial_like(r: SpecPathRtt) -> bool {
    r.smoothed == rtt_init().smoothed && r.var == rtt_init().var
}

proof fn lemma_unasking_before(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0,
        unasking(pkts(h, a)),
    ensures
        unasking(pkts(h, a.drop_last())),
{
    let (x, y) = (pkts(h, a.drop_last()), pkts(h, a));
    assert forall|i: int| 0 <= i < x.len() implies !(#[trigger] x[i]).eliciting by {
        assert(y[i] == x[i]);
    }
}

/// The first `n` frames of a packet opened change nothing.
proof fn lemma_mute_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, to: Addr)
    requires
        unasking(pkts(h, q)),
        initial_like(rtt(h, cfg, l, q, to)),
    ensures
        initial_like(rtt_acked(h, cfg, l, q, o, n, to)),
    decreases n,
{
    reveal_with_fuel(rtt_acked, 1);
    if 0 < n <= o->Opened_p.frames.len() {
        lemma_mute_acked(h, cfg, l, q, o, n - 1, to);
        if news_eliciting(h, cfg, l, q, o, n - 1) {
            let i = choose|i: int| 0 <= i < pkts(h, q).len() && #[trigger] pkts(h, q)[i].eliciting && names_pkt(
                o->Opened_p.frames[n - 1],
                o->Opened_p.kind,
                pkts(h, q)[i],
            ) && fate(h, cfg, l, q, o, n - 1, pkts(h, q)[i]) is None;
            assert(pkts(h, q)[i].eliciting);
        }
    }
}

pub proof fn lemma_mute_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        unasking(pkts(h, a)),
    ensures
        initial_like(rtt(h, cfg, l, a, to)),
    decreases a.len(),
{
    reveal_with_fuel(rtt, 1);
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_unasking_before(h, a);
        lemma_mute_rtt(h, cfg, l, q, to);
        if let Act::Opened { p, .. } = a.last() {
            lemma_mute_acked(h, cfg, l, q, a.last(), p.frames.len() as int, to);
        }
    }
}

/// A connection that took the client's parameters, or whose client names no more than the default max_ack_delay (RFC 9000 §18.2), allows for
/// that delay, open or not.
pub proof fn lemma_mad_floor(c: SpecConn, ev: Seq<SpecTlsEvent>)
    requires
        theirs(c, ev),
        c.v_peer_tp_known_spec() || their_mad(ev) <= 25_000,
    ensures
        c.v_peer_mad_spec() >= their_mad(ev),
{
    reveal(theirs);
    lemma_unfold_v_peer_mad_spec(c);
    lemma_unfold_v_peer_tp_known_spec(c);
}

/// The probe timeout of such a connection that has the initial round trip is no less than the one `gone_ok` waits three of, for acts that sent
/// nothing ack-eliciting.
pub proof fn lemma_born_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: SpecSlot)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
        rtt_like(rec_init(0), n.q.h3s.conn.ld.now_state().v, 0),
        theirs(n.q.h3s.conn, tls(h, cfg, l, a).1),
        n.q.h3s.conn.v_peer_tp_known_spec() || their_mad(tls(h, cfg, l, a).1) <= 25_000,
        unasking(pkts(h, a)),
        current_path(h, cfg, l, a) == x,
    ensures
        3 * n.q.h3s.conn.v_pto_spec() >= three_ptos(h, cfg, l, a),
{
    let c = n.q.h3s.conn;
    lemma_mad_floor(c, tls(h, cfg, l, a).1);
    lemma_mute_rtt(h, cfg, l, a, x);
    crate::gone_kept::lemma_pto_tail(n);
    lemma_three(h, cfg, l, a, x);
}

} // verus!
