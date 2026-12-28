//! Loss recovery over a run (master clauses B6 to B8, B10): each connection's life has one RFC 9002 history (`LdRun`), valid
//! from its first step to its last (`ld_ok`), and the packets it sent are, in order, the packets in flight of the datagrams the
//! life sent: each with its length, at the time its datagram left, on a path to the address its datagram went to
//! (`life_rec`). So what `ld_ok` says of the one is said of the other. After a connection closes it sends its close alone.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecRecord;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, flying, sent_more};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;

verus! {

/// A packet in flight as it left: when, and to which address.
pub struct Flown {
    pub p: SpecOutPacket,
    pub t: u64,
    pub to: Addr,
}

/// The packets in flight of the datagram `e`, which carried `ps`.
pub open spec fn flown(e: Ev, ps: Seq<SpecOutPacket>) -> Seq<Flown> {
    flying(ps).map_values(|p: SpecOutPacket| Flown { p, t: ev_now(e), to: ev_peer(e) })
}

/// The packets in flight that the acts `a` sent, in order.
pub open spec fn flights(h: Seq<Ev>, a: Seq<Act>) -> Seq<Flown>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        match a.last() {
            Act::Sent { at, ps, .. } => flights(h, a.drop_last()) + flown(h[at], ps),
            _ => flights(h, a.drop_last()),
        }
    }
}

/// The record `x` of loss recovery is the packet `f`, sent on a path whose address is `f.to`.
pub open spec fn recorded(x: (PacketKind, SpecRecord), f: Flown, addrs: Map<PathId, Addr>) -> bool {
    exists|q: PathId| #[trigger] addrs.contains_key(q) && addrs[q] == f.to && carries(x, f.p, path_slot(q), f.t)
}

/// Loss recovery's packets `xs` are the packets in flight `fs`, one for one.
#[verifier::opaque]
pub open spec fn tied(xs: Seq<(PacketKind, SpecRecord)>, fs: Seq<Flown>, addrs: Map<PathId, Addr>) -> bool {
    &&& xs.len() == fs.len()
    &&& forall|i: int| 0 <= i < xs.len() ==> recorded(#[trigger] xs[i], fs[i], addrs)
}

/// Every datagram of the acts `a` from the `n`th on carries CONNECTION_CLOSE frames alone, unpadded.
#[verifier::opaque]
pub open spec fn closes_from(a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> (#[trigger] a[i] matches Act::Sent { ps, .. } ==> all_close(ps))
}

pub open spec fn all_close(ps: Seq<SpecOutPacket>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> #[trigger] ps[i].frames[j] is ConnectionClose
    &&& forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).padding == 0
}

/// `r` is a history that RFC 9002 allows, of the packets in flight the acts `a` sent up to the `n`th; `addrs` are the
/// addresses of the paths it names, and after the `n`th act only a close was sent.
pub open spec fn rec_told(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, n: int) -> bool {
    &&& 0 <= n <= a.len()
    &&& ld_ok(r)
    &&& tied(quic::api_spec::ld_run::sents(r.steps), flights(h, a.take(n)), addrs)
    &&& closes_from(a, n)
}

/// A life has a history of its loss recovery.
#[verifier::opaque]
pub open spec fn acts_rec(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|r: LdRun, addrs: Map<PathId, Addr>, n: int| #[trigger] rec_told(h, a, r, addrs, n)
}

/// The recovery history `r` of a connection is one RFC 9002 allows, of the packets in flight the first `n` acts sent.
#[verifier::opaque]
pub open spec fn rec_upto(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, n: int) -> bool {
    &&& 0 <= n <= a.len()
    &&& ld_ok(r)
    &&& tied(quic::api_spec::ld_run::sents(r.steps), flights(h, a.take(n)), addrs)
}

/// ... and while its connection `c` is open, `c`'s own is one, up to now.
#[verifier::opaque]
pub open spec fn conn_rec(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, addrs: Map<PathId, Addr>, t: u64) -> bool {
    c.v_phase_spec() is Open ==> rec_at(c, t) && rec_told(h, a, c.ld, addrs, a.len() as int)
}

/// Every life has its history, and every connection's is its life's.
pub open spec fn recs_told(s: SpecServer, w: World) -> bool {
    &&& forall|j: int| 0 <= j < w.ls.len() ==> acts_rec(s.hist, (#[trigger] w.ls[j]).acts)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> conn_rec(s.hist, w.ls[w.who[c]].acts, s.slots[c].q.h3s.conn, s.slots[c].addrs, s.last_now)
}

/// The acts only grew, and none of the new ones sent.
pub open spec fn unsent(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.len() <= b.len() && b.take(a.len() as int) == a
    &&& forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Sent)
}

/// Every datagram that `a` takes is in `h`.
pub open spec fn acts_in(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int, at: int| 0 <= i < a.len() && #[trigger] takes(a[i], at) ==> 0 <= at < h.len()
}

pub open spec fn addrs_grew(a: Map<PathId, Addr>, b: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] a.contains_key(q) ==> b.contains_key(q) && b[q] == a[q]
}

/// The packets in flight of acts done do not change as the history and the acts go on.
pub proof fn lemma_flights_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        h.is_prefix_of(h2),
        acts_in(h, a),
        unsent(a, b),
    ensures
        flights(h2, b) == flights(h, a),
    decreases b.len(),
{
    if b.len() > a.len() {
        let c = b.drop_last();
        assert(b.last() == b[b.len() - 1]);
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < c.len() implies !(#[trigger] c[i] is Sent) by {
            assert(c[i] == b[i]);
        }
        lemma_flights_on(h, h2, a, c);
    } else {
        assert(a =~= b);
        if a.len() > 0 {
            let c = a.drop_last();
            assert(c.take(c.len() as int) =~= c);
            assert forall|i: int, at: int| 0 <= i < c.len() && #[trigger] takes(c[i], at) implies 0 <= at < h.len() by {
                assert(takes(a[i], at));
            }
            lemma_flights_on(h, h2, c, c);
            if let Act::Sent { at, .. } = a.last() {
                assert(takes(a[a.len() - 1], at));
                assert(h[at] == h2[at]);
            }
        }
    }
}

/// `rec_told` for `r` over a longer history and more acts, none a send.
pub proof fn lemma_told_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, n: int)
    requires
        rec_told(h, a, r, addrs, n),
        h.is_prefix_of(h2),
        acts_in(h, a),
        unsent(a, b),
    ensures
        rec_told(h2, b, r, addrs, n),
{
    let (x, y) = (a.take(n), b.take(n));
    assert(x =~= y) by {
        assert forall|i: int| 0 <= i < n implies a[i] == b[i] by {
            assert(b.take(a.len() as int)[i] == b[i]);
        }
    }
    assert(x.take(x.len() as int) =~= x);
    assert forall|i: int, at: int| 0 <= i < x.len() && #[trigger] takes(x[i], at) implies 0 <= at < h.len() by {
        assert(takes(a[i], at));
    }
    lemma_flights_on(h, h2, x, x);
    assert(closes_from(b, n)) by {
        reveal(closes_from);
        assert forall|i: int| n <= i < b.len() implies (#[trigger] b[i] matches Act::Sent { ps, .. } ==> all_close(ps)) by {
            if i < a.len() {
                assert(b.take(a.len() as int)[i] == b[i]);
                assert(a[i] == b[i]);
            }
        }
    }
}

/// ... and all of `b` in place of the first `n`.
proof fn lemma_told_all(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>)
    requires
        rec_told(h, a, r, addrs, a.len() as int),
        h.is_prefix_of(h2),
        acts_in(h, a),
        unsent(a, b),
    ensures
        rec_told(h2, b, r, addrs, b.len() as int),
{
    assert(a.take(a.len() as int) =~= a);
    assert(b.take(b.len() as int) =~= b);
    lemma_flights_on(h, h2, a, b);
    reveal(closes_from);
}

pub proof fn lemma_acts_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        acts_rec(h, a),
        h.is_prefix_of(h2),
        acts_in(h, a),
        unsent(a, b),
    ensures
        acts_rec(h2, b),
{
    reveal(acts_rec);
    let (r, addrs, n) = choose|r: LdRun, addrs: Map<PathId, Addr>, n: int| #[trigger] rec_told(h, a, r, addrs, n);
    lemma_told_on(h, h2, a, b, r, addrs, n);
}

/// The same tie, of the same packets, with more paths known.
pub proof fn lemma_tied_addrs(xs: Seq<(PacketKind, SpecRecord)>, fs: Seq<Flown>, a: Map<PathId, Addr>, b: Map<PathId, Addr>)
    requires
        tied(xs, fs, a),
        addrs_grew(a, b),
    ensures
        tied(xs, fs, b),
{
    reveal(tied);
    assert forall|i: int| 0 <= i < xs.len() implies recorded(#[trigger] xs[i], fs[i], b) by {
        assert(recorded(xs[i], fs[i], a));
        let q = choose|q: PathId| #[trigger] a.contains_key(q) && a[q] == fs[i].to && carries(xs[i], fs[i].p, path_slot(q), fs[i].t);
        assert(b.contains_key(q));
    }
}

/// A connection's call that is no `transmit`.
pub proof fn lemma_conn_rec_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>, t: u64, u: u64)
    requires
        conn_rec(h, a, p.h3s.conn, m, t),
        h.is_prefix_of(h2),
        acts_in(h, a),
        unsent(a, b),
        p == q || rec_on(p, q, t),
        addrs_grew(m, m2),
        t <= u,
    ensures
        conn_rec(h2, b, q.h3s.conn, m2, u),
{
    reveal(conn_rec);
    let (c, d) = (p.h3s.conn, q.h3s.conn);
    if d.v_phase_spec() is Open {
        lemma_told_all(h, h2, a, b, c.ld, m);
        if p != q {
            lemma_at_on(c, d, t);
        }
        lemma_at_later(d, t, u);
        lemma_tied_addrs(quic::api_spec::ld_run::sents(d.ld.steps), flights(h2, b.take(b.len() as int)), m, m2);
    }
}

/// `recorded` for the packets of one datagram more.
proof fn lemma_tied_more(xs: Seq<(PacketKind, SpecRecord)>, ys: Seq<(PacketKind, SpecRecord)>, fs: Seq<Flown>, e: Ev, ps: Seq<SpecOutPacket>, q: PathId,
    addrs: Map<PathId, Addr>)
    requires
        tied(xs, fs, addrs),
        sent_more(xs, ys, ps, path_slot(q), ev_now(e)),
        addrs.contains_key(q),
        addrs[q] == ev_peer(e),
    ensures
        tied(ys, fs + flown(e, ps), addrs),
{
    reveal(tied);
    reveal(sent_more);
    let gs = fs + flown(e, ps);
    assert forall|i: int| 0 <= i < ys.len() implies recorded(#[trigger] ys[i], gs[i], addrs) by {
        if i < xs.len() {
            assert(ys.take(xs.len() as int)[i] == ys[i]);
            assert(recorded(xs[i], fs[i], addrs));
        } else {
            let k = i - xs.len();
            assert(carries(ys[xs.len() + k], flying(ps)[k], path_slot(q), ev_now(e)));
            assert(addrs.contains_key(q));
        }
    }
}

/// `rec_told` with a close more, which is in no history.
pub proof fn lemma_told_close(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, n: int, at: int, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>)
    requires
        rec_told(h, a, r, m, n),
        all_close(ps),
    ensures
        rec_told(h, a.push(Act::Sent { at, ps, gens }), r, m, n),
{
    let b = a.push(Act::Sent { at, ps, gens });
    assert(b.take(n) =~= a.take(n));
    reveal(closes_from);
    assert forall|i: int| n <= i < b.len() implies (#[trigger] b[i] matches Act::Sent { ps, .. } ==> all_close(ps)) by {
        if i < a.len() {
            assert(a[i] == b[i]);
        }
    }
}

/// `rec_told` with a datagram more, sent on `path`, whose packets in flight the history went on by.
pub proof fn lemma_told_sent_one(h: Seq<Ev>, a: Seq<Act>, r: LdRun, r2: LdRun, addrs: Map<PathId, Addr>, t: u64, at: int, path: PathId, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>)
    requires
        rec_told(h, a, r, addrs, a.len() as int),
        ld_ok(r2),
        sent_more(quic::api_spec::ld_run::sents(r.steps), quic::api_spec::ld_run::sents(r2.steps), ps, path_slot(path), t),
        addrs.contains_key(path),
        ev_peer(h[at]) == addrs[path],
        ev_now(h[at]) == t,
    ensures
        ({
            let b = a.push(Act::Sent { at, ps, gens });
            rec_told(h, b, r2, addrs, b.len() as int)
        }),
{
    let b = a.push(Act::Sent { at, ps, gens });
    assert(b.drop_last() =~= a);
    assert(a.take(a.len() as int) =~= a);
    assert(b.take(b.len() as int) =~= b);
    lemma_tied_more(quic::api_spec::ld_run::sents(r.steps), quic::api_spec::ld_run::sents(r2.steps), flights(h, a), h[at], ps, path, addrs);
    assert(closes_from(b, b.len() as int)) by {
        reveal(closes_from);
    }
}

/// One `transmit` that gave the datagram `h[at]`.
proof fn lemma_rec_one(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, addrs: Map<PathId, Addr>, t: u64, at: int, path: PathId, out: Seq<u8>,
    gens: Seq<nat>)
    requires
        conn_rec(h, a, p.h3s.conn, addrs, t),
        acts_rec(h, a),
        transmit_step(p, t, q, Some(path), out),
        addrs.contains_key(path),
        ev_peer(h[at]) == addrs[path],
        ev_now(h[at]) == t,
    ensures
        conn_rec(h, a.push(Act::Sent { at, ps: last_dgram(q).packets, gens }), q.h3s.conn, addrs, t),
        acts_rec(h, a.push(Act::Sent { at, ps: last_dgram(q).packets, gens })),
{
    reveal(conn_rec);
    reveal(acts_rec);
    let ps = last_dgram(q).packets;
    lemma_rec_transmit(p, t, q, Some(path), out);
    if quic::conn::only_close(last_dgram(q)) && !(q.h3s.conn.v_phase_spec() is Open) {
        let (r, m, n) = choose|r: LdRun, m: Map<PathId, Addr>, n: int| #[trigger] rec_told(h, a, r, m, n);
        lemma_told_close(h, a, r, m, n, at, ps, gens);
    } else {
        lemma_told_sent_one(h, a, p.h3s.conn.ld, q.h3s.conn.ld, addrs, t, at, path, ps, gens);
    }
}

/// The `transmit` that gave nothing.
proof fn lemma_rec_none(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, addrs: Map<PathId, Addr>, t: u64, out: Seq<u8>)
    requires
        conn_rec(h, a, p.h3s.conn, addrs, t),
        transmit_step(p, t, q, None, out),
    ensures
        conn_rec(h, a, q.h3s.conn, addrs, t),
{
    reveal(conn_rec);
    lemma_rec_transmit(p, t, q, None, out);
}

/// The transmits of a unit, `n` of them done.
#[verifier::spinoff_prover]
pub proof fn lemma_rec_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>,
    gs: Seq<Seq<nat>>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.is_prefix_of(new.hist),
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        acts_rec(new.hist, a),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        ({
            let b = a + sent_acts(old.hist.len() as int, old.slots[c].q, chain[i], i, gs);
            conn_rec(new.hist, b, chain[i].h3s.conn, old.slots[c].addrs, now) && acts_rec(new.hist, b)
        }),
        chain[i].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + i,
    decreases i,
{
    let (n, q0) = (old.hist.len() as int, old.slots[c].q);
    if i == 0 {
        assert(a + sent_acts(n, q0, chain[0], 0, gs) =~= a);
    } else {
        let k = i - 1;
        lemma_rec_chain(old, c, now, new, chain, paths, a, gs, k);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, k));
        let e = new.hist[n + k];
        let (p, q) = (chain[k], chain[i]);
        lemma_sent_transmit(p, now, q, Some(paths[k]), ev_data(e));
        let b = a + sent_acts(n, q0, p, k, gs);
        lemma_rec_one(new.hist, b, p, q, old.slots[c].addrs, now, n + k, paths[k], ev_data(e), gs[k]);
        assert(b.push(Act::Sent { at: n + k, ps: last_dgram(q).packets, gens: gs[k] }) =~= a + sent_acts(n, q0, q, i, gs));
    }
}

/// A transmit unit, on the life it sends for.
proof fn lemma_rec_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        acts_rec(new.hist, a),
    ensures
        ({
            let b = a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs);
            conn_rec(new.hist, b, new.slots[c].q.h3s.conn, new.slots[c].addrs, now) && acts_rec(new.hist, b)
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_rec_chain(old, c, now, new, chain, paths, a, gs, k);
    let (q0, p, q) = (old.slots[c].q, chain[k], chain[k + 1]);
    assert(q == new.slots[c].q);
    if q != p {
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        lemma_rec_none(new.hist, a + sent_acts(old.hist.len() as int, q0, p, k, gs), p, q, old.slots[c].addrs, now, Seq::empty());
        assert(sent_acts(old.hist.len() as int, q0, p, k, gs) =~= sent_acts(old.hist.len() as int, q0, q, k, gs)) by {
            assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
        }
    }
}

/// The shell's own call.
pub proof fn lemma_call_rec(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        shell_moved(a, b),
    ensures
        rec_on(a, b, t),
{
    let resp = arbitrary::<SpecResponse>();
    let (ok, okb) = (Ok::<(), SendError>(()), Ok::<usize, SendError>(0));
    let e = Seq::<u8>::empty();
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_recs_shell(a, b, out, 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else if qs_retire_step(a, b) || quictls::api::qs_count_step(a, b) {
        lemma_recs_shell(a, b, Seq::empty(), 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_recs_shell(a, b, Seq::empty(), id, resp, e, fin, ev, r, okb, 0);
    }
}

/// Slot `c` before and after a unit that does not send for it.
pub open spec fn slot_on(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& old.slots[c].q == new.slots[c].q || rec_on(old.slots[c].q, new.slots[c].q, old.last_now)
    &&& addrs_grew(old.slots[c].addrs, new.slots[c].addrs)
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_dgram_on(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        now == old.last_now,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.rs is Some,
    ensures
        slot_on(old, new, c),
{
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_rec_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_recs_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// One unit, on a slot it does not send for.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.rs is Some,
        !(u matches Unit::Transmit { slot, .. } && slot == c),
    ensures
        slot_on(old, new, c),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_on(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_recs_timeout(a, now, rnd.conn, b, ev);
                assert(new.slots[c].addrs == old.slots[c].addrs);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_recs_pump(a, now, rnd, b, ev, prog);
                assert(new.slots[c].addrs == old.slots[c].addrs);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_rec(a, b, old.last_now);
        },
        Unit::Part { c: e, end, now } => if e == c {
            let ev = if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
                choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev)
            } else {
                Seq::empty()
            };
            lemma_recs_shell(a, b, Seq::empty(), 0, arbitrary(), Seq::empty(), true, ev, Ok(()), Ok(0), now);
        },
        _ => {},
    }
}

/// `lemma_slot_on` of a connection open before the unit, whether or not it is open after it.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_quiet(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        !(u matches Unit::Transmit { slot, .. } && slot == c),
    ensures
        old.slots[c].q == new.slots[c].q || recs_on(old.slots[c].q, new.slots[c].q),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
{
    lemma_slot_on(old, u, new, c);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => match shell_route(old, d, from) {
            SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
                lemma_recs_receive(a, d, path, now, rnd, b, ev);
            },
            SpecRoute::Reset(e) if e == c => {
                let tail = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
                lemma_recs_reset(a, tail, now, b, ev);
            },
            SpecRoute::NewInitial => {
                assert(initial_ok(old, d, from, now, rnd, new));
                assert(new.slots[c] == old.slots[c]);
            },
            _ => {
                assert(new.slots[c] == old.slots[c]);
            },
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_recs_timeout(a, now, rnd.conn, b, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_recs_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        Unit::Slot { c: e } => if e == c {
            let resp = arbitrary::<SpecResponse>();
            let (ok, okb) = (Ok::<(), SendError>(()), Ok::<usize, SendError>(0));
            let z = Seq::<u8>::empty();
            if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
                let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
                lemma_recs_shell(a, b, out, 0, resp, z, true, Seq::empty(), ok, okb, 0);
            } else if qs_retire_step(a, b) {
                lemma_recs_shell(a, b, Seq::empty(), 0, resp, z, true, Seq::empty(), ok, okb, 0);
            } else {
                let (id, resp, fin, ev, r) = choose|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
                    #[trigger] respond_step(a, id, resp, fin, b, ev, r);
                lemma_recs_shell(a, b, Seq::empty(), id, resp, z, fin, ev, r, okb, 0);
            }
        },
        Unit::Part { c: e, end, now } => if e == c {
            let ev = if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
                choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev)
            } else {
                Seq::empty()
            };
            lemma_recs_shell(a, b, Seq::empty(), 0, arbitrary(), Seq::empty(), true, ev, Ok(()), Ok(0), now);
        },
        _ => {},
    }
}

/// A slot made in this unit.
#[verifier::spinoff_prover]
proof fn lemma_rec_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, a: Seq<Act>)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        unsent(Seq::empty(), a),
    ensures
        conn_rec(new.hist, a, new.slots[c].q.h3s.conn, new.slots[c].addrs, new.last_now),
        acts_rec(new.hist, a),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let q = new.slots[c].q;
    let c0 = lemma_recs_accept(d, 0, now, r, tp, q, ev);
    lemma_at_accept(c0, 0, now);
    let e = Seq::<Act>::empty();
    let m = new.slots[c].addrs;
    assert(e.take(0) =~= e);
    assert(tied(quic::api_spec::ld_run::sents(c0.ld.steps), flights(new.hist, e), m)) by {
        reveal(tied);
    }
    assert(closes_from(e, 0)) by {
        reveal(closes_from);
    }
    assert(rec_told(new.hist, e, c0.ld, m, 0));
    lemma_told_on(new.hist, new.hist, e, a, c0.ld, m, 0);
    reveal(acts_rec);
    reveal(conn_rec);
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_told_all(new.hist, new.hist, e, a, c0.ld, m);
        lemma_at_on(c0, q.h3s.conn, now);
        lemma_at_later(q.h3s.conn, now, new.last_now);
    }
}

/// The recovery history of a connection still open goes on from the one it had, step by step.
#[verifier::spinoff_prover]
pub proof fn lemma_ld_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, a: Seq<Act>)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        conn_rec(old.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(p.h3s.conn.v_phase_spec() is Open ==> p.h3s.conn.rs is Some && rec_at(p.h3s.conn, old.last_now)) by {
        reveal(conn_rec);
    }
    if u matches Unit::Transmit { slot, .. } && slot == c {
        let now = u->Transmit_now;
        assert(sent_ok(old, c, now, new));
        let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
        let k = new.hist.len() - old.hist.len();
        lemma_chain_grew(old, c, now, new, chain, paths, k);
        if chain[k + 1] != chain[k] {
            lemma_rec_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
            quic::api_spec::ld_run::lemma_grew_trans(p.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        }
    } else {
        lemma_slot_on(old, u, new, c);
        if p == q {
            quic::api_spec::ld_run::lemma_by_refl(p.h3s.conn.ld, arbitrary());
            reveal(quic::api_spec::ld_run::ld_by);
        } else {
            lemma_on_grew(p.h3s.conn, q.h3s.conn);
        }
    }
}

pub proof fn lemma_chain_grew(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_phase_spec() is Open ==> {
            &&& old.slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& rec_at(chain[i].h3s.conn, now)
            &&& chain[i].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld)
        },
    decreases i,
{
    let a = old.slots[c].q.h3s.conn;
    if i == 0 {
        quic::api_spec::ld_run::lemma_by_refl(a.ld, arbitrary());
        reveal(quic::api_spec::ld_run::ld_by);
    } else {
        let k = i - 1;
        lemma_chain_grew(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        lemma_rec_transmit(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        if chain[i].h3s.conn.v_phase_spec() is Open {
            quic::api_spec::ld_run::lemma_grew_trans(a.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
        }
    }
}

/// What each life gained in a unit that did not send for it: no `Sent` act.
pub proof fn lemma_unsent(old: SpecServer, new: SpecServer, w: World, w2: World, j: int)
    requires
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        0 <= j < w2.ls.len(),
    ensures
        unsent(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts),
{
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], w2.ls[j]));
    } else {
        assert(w2.ls[j].acts.take(0) =~= Seq::<Act>::empty());
    }
    assert forall|i: int| a.len() <= i < w2.ls[j].acts.len() implies !(#[trigger] w2.ls[j].acts[i] is Sent) by {
        if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
            let (c, m) = choose|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps);
            assert(old.slots.contains_key(c));
        }
    }
}

pub proof fn lemma_owned_in(s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
    ensures
        acts_in(s.hist, w.ls[j].acts),
{
    assert(owns(s.hist, w.owner, w.ls[j], j));
}

/// ... for slot `c`'s life.
#[verifier::spinoff_prover]
proof fn lemma_quiet_one(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.last_now <= new.last_now,
        sends_told(old, w),
        sends_told(new, w2),
        recs_told(old, w),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        !(u is Transmit),
        w2.who.contains_key(c),
    ensures
        conn_rec(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn, new.slots[c].addrs, new.last_now),
        acts_rec(new.hist, w2.ls[w2.who[c]].acts),
{
    let j = w2.who[c];
    assert(new.slots.dom().contains(c));
    assert(new.slots.contains_key(c));
    lemma_unsent(old, new, w, w2, j);
    if w.who.contains_key(c) {
        assert(old.slots.dom().contains(c));
        lemma_owned_in(old, w, j);
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.rs is Some) by {
            reveal(conn_rec);
        }
        lemma_slot_on(old, u, new, c);
        lemma_conn_rec_on(old.hist, new.hist, w.ls[j].acts, w2.ls[j].acts, old.slots[c].q, new.slots[c].q, old.slots[c].addrs, new.slots[c].addrs, old.last_now, new.last_now);
        lemma_acts_on(old.hist, new.hist, w.ls[j].acts, w2.ls[j].acts);
    } else {
        assert(!old.slots.dom().contains(c));
        lemma_rec_born(old, u, new, c, w2.ls[j].acts);
    }
}

/// One unit that sends for no connection.
#[verifier::spinoff_prover]
proof fn lemma_quiet_recs(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.last_now <= new.last_now,
        sends_told(old, w),
        sends_told(new, w2),
        recs_told(old, w),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        !(u is Transmit),
    ensures
        recs_told(new, w2),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies conn_rec(
        new.hist,
        w2.ls[w2.who[c]].acts,
        new.slots[c].q.h3s.conn,
        new.slots[c].addrs,
        new.last_now,
    ) && acts_rec(new.hist, w2.ls[w2.who[c]].acts) by {
        lemma_quiet_one(old, u, new, w, w2, c);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies acts_rec(new.hist, (#[trigger] w2.ls[j]).acts) by {
        if j < w.ls.len() {
            lemma_unsent(old, new, w, w2, j);
            lemma_owned_in(old, w, j);
            lemma_acts_on(old.hist, new.hist, w.ls[j].acts, w2.ls[j].acts);
        } else {
            assert(w2.ls[j].out == Map::<u64, Seq<u8>>::empty() && led(w2, j));
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            assert(w2.who.contains_key(c));
        }
    }
}

/// A transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_sent_recs(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, w2: World)
    requires
        sent_ok(old, slot, now, new),
        now == old.last_now,
        old.hist.is_prefix_of(new.hist),
        sends_told(old, w),
        recs_told(old, w),
        acts_sent(old, slot, now, new, w, w2),
    ensures
        recs_told(new, w2),
{
    reveal(acts_sent);
    let k = w.who[slot];
    assert forall|j: int| 0 <= j < w.ls.len() implies acts_rec(new.hist, (#[trigger] w.ls[j]).acts) && unsent(w.ls[j].acts, w.ls[j].acts)
        && acts_in(old.hist, w.ls[j].acts) by {
        assert(w.ls[j].acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
        lemma_owned_in(old, w, j);
        lemma_acts_on(old.hist, new.hist, w.ls[j].acts, w.ls[j].acts);
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies conn_rec(
        new.hist,
        w.ls[w.who[c]].acts,
        old.slots[c].q.h3s.conn,
        old.slots[c].addrs,
        now,
    ) by {
        let a = w.ls[w.who[c]].acts;
        lemma_conn_rec_on(old.hist, new.hist, a, a, old.slots[c].q, old.slots[c].q, old.slots[c].addrs, old.slots[c].addrs, now, now);
    }
    assert(w.who.contains_key(slot));
    lemma_rec_sent(old, slot, now, new, w.ls[k].acts, crate::sealed::unit_gens(old, slot, now, new));
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies conn_rec(
        new.hist,
        w2.ls[w2.who[c]].acts,
        new.slots[c].q.h3s.conn,
        new.slots[c].addrs,
        new.last_now,
    ) by {
        assert(w.who.contains_key(c));
        if c != slot {
            assert(old.slots.dom().contains(c));
            assert(old.slots.contains_key(c));
            assert(w.who[c] != k);
        }
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies acts_rec(new.hist, (#[trigger] w2.ls[j]).acts) by {
        assert(acts_rec(new.hist, w.ls[j].acts));
    }
}

/// One unit.
pub proof fn lemma_unit_recs(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        sends_told(old, w),
        sends_told(new, w2),
        recs_told(old, w),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> acts_sent(old, slot, now, new, w, w2),
    ensures
        recs_told(new, w2),
{
    if let Unit::Transmit { slot, now } = u {
        lemma_sent_recs(old, slot, now, new, w, w2);
    } else {
        lemma_now_on(old, u, new);
        lemma_quiet_recs(old, u, new, w, w2);
    }
}

/// The server's clock never goes back.
proof fn lemma_now_on(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        old.last_now <= new.last_now,
{
}

/// `rec_upto` over a longer history and more acts.
pub proof fn lemma_upto_on(s: SpecServer, w: World, j: int, h2: Seq<Ev>, l2: Life, r: LdRun, addrs: Map<PathId, Addr>, n: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        rec_upto(s.hist, w.ls[j].acts, r, addrs, n),
        s.hist.is_prefix_of(h2),
        life_grows(w.ls[j], l2),
    ensures
        rec_upto(h2, l2.acts, r, addrs, n),
{
    reveal(rec_upto);
    let a = w.ls[j].acts;
    lemma_owned_in(s, w, j);
    let x = a.take(n);
    assert(l2.acts.take(n) =~= x) by {
        assert forall|i: int| 0 <= i < n implies a[i] == l2.acts[i] by {
            assert(l2.acts.take(a.len() as int)[i] == l2.acts[i]);
        }
    }
    assert(x.take(x.len() as int) =~= x);
    assert forall|i: int, at: int| 0 <= i < x.len() && #[trigger] takes(x[i], at) implies 0 <= at < s.hist.len() by {
        assert(takes(a[i], at));
    }
    lemma_flights_on(s.hist, h2, x, x);
}

/// The life of the open connection in slot `c` has all of its recovery history.
pub proof fn lemma_upto_now(s: SpecServer, w: World, c: ConnId)
    requires
        recs_told(s, w),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let a = w.ls[w.who[c]].acts;
            rec_upto(s.hist, a, s.slots[c].q.h3s.conn.ld, s.slots[c].addrs, a.len() as int)
        }),
{
    reveal(conn_rec);
    reveal(rec_upto);
}

/// The same lives with what they wrote filled in (`wrote.rs`).
pub proof fn lemma_recs_filled(s: SpecServer, w: World, f: World)
    requires
        recs_told(s, w),
        f.who == w.who,
        f.ls.len() == w.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w.ls[j].acts,
        world_ok(s, w),
    ensures
        recs_told(s, f),
{
    assert forall|j: int| 0 <= j < f.ls.len() implies acts_rec(s.hist, (#[trigger] f.ls[j]).acts) by {
        assert(acts_rec(s.hist, w.ls[j].acts));
    }
    assert forall|c: ConnId| #[trigger] f.who.contains_key(c) implies conn_rec(s.hist, f.ls[f.who[c]].acts, s.slots[c].q.h3s.conn, s.slots[c].addrs, s.last_now) by {
        assert(w.who.contains_key(c));
        assert(f.ls[f.who[c]].acts == w.ls[w.who[c]].acts);
    }
}

} // verus!
