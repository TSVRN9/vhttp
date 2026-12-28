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
use quictls::api_spec::qs_drops::{lemma_places_ext, marked, placed_by, places_by};
use quictls::api_spec::qs_met::walk_offs;
use quictls::api_spec::qs_taken::marked_off;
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
    // ... at the places where they lie: the log names them
    &&& off < d.len() ==> forall|i: int| a.len() <= i < x ==> ((#[trigger] b[i]) matches Act::Opened { off: o, .. } ==> o < off)
    // ... and whatever it opens after, of the handshake, lies behind
    &&& off < d.len() ==> forall|i: int| x <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { off: o, p, .. } ==> p.kind is OneRtt || off <= o)
}

/// Behind `off` lies a packet in error too, or a 1-RTT packet, which may break the rules of key updates (RFC 9001 §6.2, §6.4): of the packets in error of
/// one datagram the server judges the last alone (row gate-walk-errors).
pub open spec fn before_error(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat) -> bool {
    exists|x: nat, q: SpecPlain, bad: bool| off < x && #[trigger] there(h, cfg, l, a, d, x, q, bad) && (bad || q.kind is OneRtt)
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

pub proof fn lemma_errs_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, y: nat, off: nat)
    requires
        stands(h, cfg, l, q),
        errs_at(q, d, y),
        off < y,
    ensures
        before_error(h, cfg, l, l.acts, d, off),
{
    let (p, b) = choose|p: SpecPlain, b: bool| #[trigger] lies_at(q, d, y, p, b) && (b || p.kind is OneRtt);
    lemma_lies_there(h, cfg, l, q, d, y, p, b);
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
        ({
            let (g, n) = (got_places(raw(h, b.take(y))), got_places(raw(h, b.take(i))).len());
            n == got_pkts(raw(h, b.take(i))).len() && n < g.len() && g[n as int] == b[i]->Opened_off
        }),
    decreases y,
{
    let c = b.take(y);
    assert(c.drop_last() =~= b.take(y - 1));
    assert(raw(h, c).drop_last() =~= raw(h, c.drop_last()));
    assert(raw(h, c).last() == raw1(h, b[y - 1]));
    lemma_places_len(raw(h, b.take(i)));
    lemma_places_len(raw(h, b.take(y - 1)));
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

/// A place for each packet taken.
pub proof fn lemma_places_len(x: Seq<TlsCall>)
    ensures
        got_places(x).len() == got_pkts(x).len(),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_places_len(x.drop_last());
    }
}

proof fn lemma_places_take(x: Seq<TlsCall>, n: int)
    requires
        0 <= n <= x.len(),
    ensures
        got_places(x.take(n)).is_prefix_of(got_places(x)),
    decreases x.len(),
{
    if n == x.len() {
        assert(x.take(n) =~= x);
    } else {
        lemma_places_take(x.drop_last(), n);
        assert(x.drop_last().take(n) =~= x.take(n));
    }
}

proof fn lemma_marked_off(ps: Seq<SpecPlain>, offs: Seq<nat>, taken: Seq<bool>, i: int)
    requires
        0 <= i <= taken.len(),
    ensures
        marked_off(offs, taken).len() == marked(ps, taken).len(),
        marked_off(offs, taken.take(i)).is_prefix_of(marked_off(offs, taken)),
    decreases taken.len(),
{
    if taken.len() == 0 {
        assert(taken.take(i) =~= taken);
    } else {
        let u = taken.drop_last();
        lemma_marked_off(ps, offs, u, if i < taken.len() { i } else { u.len() as int });
        if i == taken.len() {
            assert(taken.take(i) =~= taken);
        } else {
            assert(u.take(i) =~= taken.take(i));
        }
    }
}

proof fn lemma_marked_from(ps: Seq<SpecPlain>, taken: Seq<bool>, offs: Seq<nat>, n: int) -> (j: int)
    requires
        0 <= n < marked(ps, taken).len(),
        taken.len() <= ps.len(),
    ensures
        0 <= j < taken.len(),
        taken[j],
        ps[j] == marked(ps, taken)[n],
        marked_off(offs, taken).len() == marked(ps, taken).len(),
        marked_off(offs, taken)[n] == offs[j],
        marked(ps, taken.take(j)).len() == n,
    decreases taken.len(),
{
    let u = taken.drop_last();
    lemma_marked_off(ps, offs, taken, 0);
    lemma_marked_off(ps, offs, u, 0);
    if taken.last() && n == marked(ps, u).len() {
        assert(taken.take(taken.len() - 1) =~= u);
        taken.len() - 1
    } else {
        let j = lemma_marked_from(ps, u, offs, n);
        assert(u.take(j) =~= taken.take(j));
        j
    }
}

/// So each packet that the life opened of the datagram up to act `x` lies in front.
proof fn lemma_came_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, off: nat, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int, x: int,
    offs: Seq<nat>)
    requires
        got_places(raw(h, l.acts)) == got_places(q.log),
        off < d.len() && i > 0 ==> (got_places(q.log) + marked_off(offs, taken)).is_prefix_of(got_places(raw(h, b))) && forall|j: int| 0 <= j < i ==> #[trigger] offs[j] < off,
        // those after it lie behind, by the places while the handshake's keys are there, and else none is of the handshake
        off < d.len() && (q.keys[0] is Some || q.keys[1] is Some) ==> (got_places(q.log) + marked_off(offs, taken)).is_prefix_of(got_places(raw(h, b))) && forall|j: int|
            i < j < taken.len() ==> off <= #[trigger] offs[j],
        q.keys[0] is None && q.keys[1] is None ==> forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).kind is OneRtt,
        forall|g: int| q.h3s.conn.rx_log.len() + marked(ps, taken).len() <= g < got_pkts(raw(h, b)).len() ==> (#[trigger] got_pkts(raw(h, b))[g]).kind is OneRtt,
        0 <= i < taken.len() && !taken[i],
        (q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p) + marked(ps, taken)).is_prefix_of(got_pkts(raw(h, b))),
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
    lemma_places_len(raw(h, a));
    assert forall|e: int| a.len() <= e < x && (#[trigger] b[e]) is Opened implies front(h, cfg, l, a, d, off, b[e]->Opened_p) && (off < d.len() ==> b[e]->Opened_off < off) by {
        lemma_act_got(h, b, e, x);
        lemma_got_fewer(h, b, a.len() as int, e);
        let n = got_pkts(raw(h, b.take(e))).len() - r0.len();
        let j = lemma_marked_from(ps, taken.take(i), offs, n);
        assert(ps[j] == b[e]->Opened_p);
        lemma_before_front(h, cfg, l, q, d, off, ps[j]);
        if off < d.len() {
            lemma_marked_off(ps, offs, taken, i);
            lemma_places_take(raw(h, b), x);
            assert(raw(h, b.take(x)) =~= raw(h, b).take(x));
            let k = got_places(raw(h, b.take(e))).len() as int;
            assert(k == r0.len() + n);
            assert(got_places(raw(h, b.take(x)))[k] == b[e]->Opened_off);
            assert(got_places(raw(h, b))[k] == b[e]->Opened_off);
            assert((got_places(q.log) + marked_off(offs, taken))[k] == offs[j]);
        }
    }
    assert forall|e: int| off < d.len() && x <= e < b.len() && (#[trigger] b[e]) is Opened implies b[e]->Opened_p.kind is OneRtt || off <= b[e]->Opened_off by {
        lemma_behind(h, q, b, path, t, ps, taken, i, x, offs, off, e);
    }
}

/// A packet of the handshake that was opened after packet `i` was left out lies behind it.
#[verifier::spinoff_prover]
proof fn lemma_behind(h: Seq<Ev>, q: SpecQuicServer, b: Seq<Act>, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int, x: int, offs: Seq<nat>, off: nat, e: int)
    requires
        0 <= i < taken.len() == ps.len(),
        !taken[i],
        0 <= x <= e < b.len(),
        b[e] is Opened,
        took(h, b.take(x), rx_then(q, path, t, ps, taken, i)),
        q.keys[0] is Some || q.keys[1] is Some ==> (got_places(q.log) + marked_off(offs, taken)).is_prefix_of(got_places(raw(h, b))) && forall|j: int|
            i < j < taken.len() ==> off <= #[trigger] offs[j],
        q.keys[0] is None && q.keys[1] is None ==> forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).kind is OneRtt,
        forall|g: int| q.h3s.conn.rx_log.len() + marked(ps, taken).len() <= g < got_pkts(raw(h, b)).len() ==> (#[trigger] got_pkts(raw(h, b))[g]).kind is OneRtt,
        got_places(q.log).len() == q.h3s.conn.rx_log.len(),
        (q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p) + marked(ps, taken)).is_prefix_of(got_pkts(raw(h, b))),
    ensures
        b[e]->Opened_p.kind is OneRtt || off <= b[e]->Opened_off,
{
    let f = |x: RxPkt| x.p;
    let r0 = q.h3s.conn.rx_log.map_values(f);
    lemma_marked_plain(path, t, q.h3s.conn.out_log.len(), ps, taken.take(i));
    assert(rx_then(q, path, t, ps, taken, i).map_values(f) =~= r0 + marked(ps, taken.take(i)));
    assert(b.take(b.len() as int) =~= b);
    lemma_act_got(h, b, e, b.len() as int);
    lemma_got_fewer(h, b, x, e);
    let g = got_pkts(raw(h, b.take(e))).len() as int;
    let n = g - r0.len();
    assert(n >= marked(ps, taken.take(i)).len());
    if n < marked(ps, taken).len() {
        let j = lemma_marked_from(ps, taken, offs, n);
        if j < i {
            assert(taken.take(j + 1).drop_last() =~= taken.take(j));
            assert(taken.take(i).take(j + 1) =~= taken.take(j + 1));
            lemma_marked_off(ps, offs, taken.take(i), j + 1);
            lemma_marked_off(ps, offs, taken.take(j + 1), 0);
            lemma_marked_off(ps, offs, taken.take(i), 0);
            assert(false);
        }
        assert(j != i);
        assert((r0 + marked(ps, taken))[g] == ps[j]);
        assert(got_pkts(raw(h, b))[g] == ps[j]);
        if q.keys[0] is Some || q.keys[1] is Some {
            assert((got_places(q.log) + marked_off(offs, taken))[g] == offs[j]);
            assert(got_places(raw(h, b))[g] == b[e]->Opened_off);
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
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        came_to(h, cfg, l, l.acts, b, d, off, x),
        took(h, b.take(x), rx_then(q, path, rx_time(q.h3s.conn, now), ps, taken, i)),
        sent_as(b.take(x), q.h3s.conn.out_log),
{
    reveal(turn_lost);
    let t = rx_time(q.h3s.conn, now);
    let x = lemma_left_cut(h, q, n, l.acts, b, path, t, ps, taken, i);
    reveal(heard_on);
    let offs = walk_offs(q, d, now);
    assert(got_pkts(raw(h, b)) == got_pkts(n.log));
    assert((q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p) + marked(ps, taken)).is_prefix_of(got_pkts(raw(h, b)))) by {
        assert(got_pkts(q.log) == q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p));
    }
    assert forall|g: int| q.h3s.conn.rx_log.len() + marked(ps, taken).len() <= g < got_pkts(raw(h, b)).len() implies (#[trigger] got_pkts(raw(h, b))[g]).kind is OneRtt by {
        assert(got_pkts(q.log).len() == q.h3s.conn.rx_log.len());
    }
    if off < d.len() && (q.keys[0] is Some || q.keys[1] is Some) {
        assert((got_places(q.log) + marked_off(offs, taken)).is_prefix_of(got_places(n.log))) by {
            reveal(places_by);
            let m = choose|m: Seq<TlsCall>| #[trigger] placed_by(q.log, m, n.log, marked_off(offs, taken));
            lemma_places_ext(m, n.log);
        }
    }
    lemma_came_to(h, cfg, l, q, b, d, off, path, t, ps, taken, i, x, offs);
    x
}

/// The log's packets are the connection's record.
pub open spec fn rx_same_pkts(q: SpecQuicServer) -> bool {
    got_pkts(q.log) == q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p)
}

} // verus!
