//! The reasons of `quictls::api_spec::qs_where::why_unmet`, said of the life's acts: what the datagram held in front of the packet that was left out
//! (`front`), and what the life had opened of it when that packet's turn came (`came_to`). `left.rs` has the packet's number (master clause E4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::took;
use crate::dropped::slot_fit;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::slot_told;
use crate::left::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::opens_here::*;
use crate::record::*;
use crate::outs::*;
use crate::theorem::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::RxPkt;
use quic::api_spec::opened::unprotected_at;
use quic::api_spec::refusals::*;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quic::rfc_conn::{marked_pkts, rx_time};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_drops::marked;
use quictls::api_spec::qs_held::*;
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_where::*;
use quictls::glue::TlsCall;

verus! {

/// `q` is open, `l` is its life, and its own invariants hold.
#[verifier::opaque]
pub open spec fn stands(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    slot_told(h, cfg, l, q) && slot_fit(q) && q.h3s.conn.v_phase_spec() is Open
}

/// The packet at `off` of `d` opens as `p` under keys that the life has after `a` (`opens_under`), or is in error.
pub open spec fn there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    exists|g: nat| #[trigger] opens_under(h, cfg, l, a, d, off, g, p, bad)
}

/// `p` opens in front of `off`.
pub open spec fn front(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, p: SpecPlain) -> bool {
    exists|x: nat| x < off && #[trigger] there(h, cfg, l, a, d, x, p, false)
}

/// The first `x` acts of `b`, which goes on from `a`, opened of the datagram `d` only what lies in front of `off`.
#[verifier::opaque]
pub open spec fn came_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, off: nat, x: int) -> bool {
    &&& a.len() <= x <= b.len()
    &&& forall|i: int| a.len() <= i < x ==> ((#[trigger] b[i]) matches Act::Opened { p, .. } ==> front(h, cfg, l, a, d, off, p))
}

/// Behind `off` lies a packet in error too: of the packets in error of one datagram the server judges the last alone (row gate-walk-errors). One that breaks
/// the rules of key updates (RFC 9001 §6.2, §6.4) is never behind another: `lemma_errs_front`.
pub open spec fn before_error(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat) -> bool {
    exists|x: nat, q: SpecPlain| off < x && #[trigger] there(h, cfg, l, a, d, x, q, true)
}

// ---- a key of the log is the life's ---------------------------------------------------------------------------------------

proof fn lemma_there_too(d: Seq<u8>, off: nat)
    requires
        quic::api_spec::opened::packet_at(d, off),
    ensures
        packet_at(d, off),
{
    let m = choose|m: nat| #[trigger] quic::api_spec::opened::nth_off(d, m) == off;
    lemma_nth_off(d, m);
    assert(nth_off(d, m) == off);
}

#[verifier::spinoff_prover]
proof fn lemma_log_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        slot_told(h, cfg, l, q),
        key_is(q.log, k, g, key),
    ensures
        keys_of(h, cfg, l, l.acts, k, g) == Some(key),
{
    hide(keys_of);
    hide(key_is);
    let log = q.log;
    reveal(told_by);
    assert(log.take(log.len() as int) =~= log);
    assert(log.len() > 0) by {
        reveal(acts_ok);
    }
    lemma_keys(h, cfg, l, l.acts, log, log.len() as int, k, g, key);
}

/// What the log has not discarded, the acts have not.
proof fn lemma_still_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, k: PacketKind)
    requires
        norm(raw(h, a)) == norm(y),
        !gone(cfg.chains, l.tp, y, k),
    ensures
        !discarded(h, cfg, l, a, k),
        hs_complete(h, cfg, l, a) == done_at(cfg.chains, l.tp, y),
        largest_opened(a, k) == largest_got(y, k),
{
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    lemma_largest_raw(h, a, k);
    lemma_got_same(raw(h, a), y, k);
    if k is Initial && discarded(h, cfg, l, a, k) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        let pn = a[i]->Opened_p.pn;
        assert(was_opened(a, PacketKind::Handshake, pn));
        lemma_opened_raw(h, a, PacketKind::Handshake, pn);
        lemma_got_same(raw(h, a), y, PacketKind::Handshake);
        assert(was_got(y, PacketKind::Handshake, pn));
    }
}

/// A packet that the walk found under the log's keys is there under the life's.
#[verifier::spinoff_prover]
pub proof fn lemma_lies_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool)
    requires
        stands(h, cfg, l, q),
        lies_at(q, d, off, p, bad),
    ensures
        there(h, cfg, l, l.acts, d, off, p, bad),
{
    hide(keys_of);
    hide(key_is);
    hide(gone);
    hide(unprotected);
    hide(unprotected_at);
    reveal(stands);
    reveal(lies_at);
    let k = p.kind;
    let (g, key) = choose|g: nat, key: SpecKeyPair| #[trigger] key_is(q.log, k, g, key) && lies_under(q, d, off, p, bad, key);
    lemma_log_keys(h, cfg, l, q, k, g, key);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    lemma_still_held(h, cfg, l, l.acts, q.log, k);
    lemma_unprotect_same(h, cfg, l, l.acts, d, off, k, g, largest_opened(l.acts, k), key);
    lemma_there_too(d, off);
    reveal(opens_under);
    assert(opens_under(h, cfg, l, l.acts, d, off, g, p, bad));
}

pub proof fn lemma_before_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain)
    requires
        stands(h, cfg, l, q),
        lies_before(q, d, off, p),
    ensures
        front(h, cfg, l, l.acts, d, off, p),
{
    let x = choose|x: nat| x < off && #[trigger] lies_at(q, d, x, p, false);
    lemma_lies_there(h, cfg, l, q, d, x, p, false);
}

/// A 1-RTT packet is the last of its datagram: it has no length (RFC 9000 §12.2).
#[verifier::spinoff_prover]
proof fn lemma_short_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool, y: nat)
    requires
        opens_under(h, cfg, l, a, d, off, g, p, bad),
        p.kind is OneRtt,
        quic::api_spec::opened::packet_at(d, y),
    ensures
        y <= off,
{
    hide(keys_of);
    hide(quic::protect::rfc_open);
    reveal(opens_under);
    let m = choose|m: nat| #[trigger] nth_off(d, m) == off;
    lemma_nth_off(d, m);
    assert(quic::api_spec::opened::nth_off(d, m) == off);
    assert(quic::api_spec::opened::packet_after(d, off) >= d.len());
    quic::api_spec::walk_order::lemma_none_behind(d, off, y);
}

/// Behind a packet that opens or is in error, what the walk found in error is in error by its bytes. The 1-RTT packet that opens and breaks the rules of key
/// updates is not there: 1-RTT packets are tried once the handshake is complete, and then the keys of all that can stand in front are discarded.
#[verifier::spinoff_prover]
pub proof fn lemma_errs_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, y: nat, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        stands(h, cfg, l, q),
        opens_ready(q),
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        errs_at(q, d, y),
        off < y,
    ensures
        before_error(h, cfg, l, l.acts, d, off),
{
    hide(gone);
    hide(unprotected);
    hide(unprotected_at);
    let (r, b) = choose|r: SpecPlain, b: bool| #[trigger] lies_at(q, d, y, r, b) && (b || r.kind is OneRtt);
    if b {
        lemma_lies_there(h, cfg, l, q, d, y, r, b);
    } else {
        assert(quic::api_spec::opened::packet_at(d, y) && done_at(q.tls.cfg, q.tls.tp, q.log)) by {
            reveal(lies_at);
        }
        if p.kind is OneRtt {
            lemma_short_last(h, cfg, l, l.acts, d, off, g, p, bad, y);
        } else {
            assert(!gone(q.tls.cfg, q.tls.tp, q.log, p.kind)) by {
                reveal(stands);
                reveal(told_by);
                reveal(opens_under);
                lemma_not_gone(h, cfg, l, l.acts, q.log, p.kind);
            }
            lemma_done_long_gone(q, p.kind);
        }
        assert(false);
    }
}

// ---- what the life had opened then ----------------------------------------------------------------------------------------

/// Act `i`, a packet opened, is the packet of its place.
pub proof fn lemma_act_got(h: Seq<Ev>, b: Seq<Act>, i: int, y: int)
    requires
        0 <= i < y <= b.len(),
        b[i] is Opened,
    ensures
        ({
            let (g, n) = (got_pkts(raw(h, b.take(y))), got_pkts(raw(h, b.take(i))).len());
            n < g.len() && g[n as int] == b[i]->Opened_p
        }),
    decreases y,
{
    let c = b.take(y);
    assert(c.drop_last() =~= b.take(y - 1));
    assert(raw(h, c).drop_last() =~= raw(h, c.drop_last()));
    assert(raw(h, c).last() == raw1(h, b[y - 1]));
    if i < y - 1 {
        lemma_act_got(h, b, i, y - 1);
    }
}

proof fn lemma_got_fewer(h: Seq<Ev>, b: Seq<Act>, x: int, y: int)
    requires
        0 <= x <= y <= b.len(),
    ensures
        got_pkts(raw(h, b.take(x))).len() <= got_pkts(raw(h, b.take(y))).len(),
    decreases y,
{
    if x < y {
        let c = b.take(y);
        assert(c.drop_last() =~= b.take(y - 1));
        assert(raw(h, c).drop_last() =~= raw(h, c.drop_last()));
        lemma_got_fewer(h, b, x, y - 1);
    }
}

proof fn lemma_marked_from(ps: Seq<SpecPlain>, taken: Seq<bool>, n: int) -> (j: int)
    requires
        0 <= n < marked(ps, taken).len(),
        taken.len() <= ps.len(),
    ensures
        0 <= j < taken.len(),
        taken[j],
        ps[j] == marked(ps, taken)[n],
    decreases taken.len(),
{
    let u = taken.drop_last();
    if taken.last() && n == marked(ps, u).len() {
        taken.len() - 1
    } else {
        lemma_marked_from(ps, u, n)
    }
}

/// So each packet that the life opened of the datagram up to act `x` lies in front.
proof fn lemma_came_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, off: nat, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int, x: int)
    requires
        stands(h, cfg, l, q),
        l.acts.is_prefix_of(b),
        l.acts.len() <= x <= b.len(),
        took(h, l.acts, q.h3s.conn.rx_log),
        took(h, b.take(x), rx_then(q, path, t, ps, taken, i)),
        0 <= i <= taken.len() == ps.len(),
        forall|j: int| 0 <= j < i ==> lies_before(q, d, off, #[trigger] ps[j]),
    ensures
        came_to(h, cfg, l, l.acts, b, d, off, x),
{
    reveal(came_to);
    let a = l.acts;
    let f = |x: RxPkt| x.p;
    let r0 = q.h3s.conn.rx_log.map_values(f);
    lemma_marked_plain(path, t, q.h3s.conn.out_log.len(), ps, taken.take(i));
    assert(rx_then(q, path, t, ps, taken, i).map_values(f) =~= r0 + marked(ps, taken.take(i)));
    assert(b.take(a.len() as int) =~= a);
    assert forall|e: int| a.len() <= e < x implies ((#[trigger] b[e]) matches Act::Opened { p, .. } ==> front(h, cfg, l, a, d, off, p)) by {
        if b[e] is Opened {
            lemma_act_got(h, b, e, x);
            lemma_got_fewer(h, b, a.len() as int, e);
            let n = got_pkts(raw(h, b.take(e))).len() - r0.len();
            let j = lemma_marked_from(ps, taken.take(i), n);
            assert(ps[j] == b[e]->Opened_p);
            lemma_before_front(h, cfg, l, q, d, off, ps[j]);
        }
    }
}

/// The acts done when the packet's turn came, for any of the reasons that read them.
pub proof fn lemma_turn_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain,
    ps: Seq<SpecPlain>, taken: Seq<bool>, i: int) -> (x: int)
    requires
        stands(h, cfg, l, q),
        heard_on(h, q, n, l.acts, b),
        rx_same_pkts(q) && rx_same_pkts(n),
        turn_lost(q, n, d, path, now, off, p, ps, taken, i),
    ensures
        came_to(h, cfg, l, l.acts, b, d, off, x),
        took(h, b.take(x), rx_then(q, path, rx_time(q.h3s.conn, now), ps, taken, i)),
        sent_as(b.take(x), q.h3s.conn.out_log),
{
    reveal(turn_lost);
    let t = rx_time(q.h3s.conn, now);
    let x = lemma_left_cut(h, q, n, l.acts, b, path, t, ps, taken, i);
    reveal(heard_on);
    lemma_came_to(h, cfg, l, q, b, d, off, path, t, ps, taken, i, x);
    x
}

/// The log's packets are the connection's record.
pub open spec fn rx_same_pkts(q: SpecQuicServer) -> bool {
    got_pkts(q.log) == q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p)
}

} // verus!
