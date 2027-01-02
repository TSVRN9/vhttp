//! A connection that is no longer open keeps the end of its period: while it counts no CONNECTION_CLOSE as sent its deadline is at most
//! three probe timeouts after a time `t1`, if every view from which a first close can still go out is no later than `t1`; a close that
//! restarts the period (`lifecycle::restart_at`) is first sent by then (RFC 9000 §10.2). `uses_wake` takes for `t1` the time of the first
//! act by which the lives say we closed.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_late::{lemma_unit_at, lemma_unit_chain};
use crate::gone_told::*;
use crate::gone::lemma_over;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::lives::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{restart_at, spec_sat3, spec_sat_add, Phase};
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::qsg::sends::lemma_sent_transmit;
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_sent_close_framed, lemma_sent_has_close, lemma_sent_restarts,
    lemma_shut, still_call};

verus! {

// =====================================================================================================================
// A close frame in a log
// =====================================================================================================================

/// One of the packets has a CONNECTION_CLOSE.
pub open spec fn shut_frame(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] is ConnectionClose
}

/// No datagram that connection `q` has sent has one.
#[verifier::opaque]
pub open spec fn quiet(q: SpecQuicServer) -> bool {
    forall|n: int| 0 <= n < sent_log(q).len() ==> !shut_frame(#[trigger] sent_log(q)[n])
}

/// A connection that is not Closed and counts no close as sent has sent none.
#[verifier::opaque]
pub open spec fn unsent(q: SpecQuicServer) -> bool {
    !(q.h3s.conn.v_phase_spec() is Closed) && q.h3s.conn.v_closes() == 0 ==> quiet(q)
}

/// A frame of packet `i` is one of the datagram's.
proof fn lemma_frame_in(ps: Seq<SpecOutPacket>, i: int, j: int) -> (m: int)
    requires
        0 <= i < ps.len(),
        0 <= j < ps[i].frames.len(),
    ensures
        0 <= m < frames_of(0, arbitrary(), ps).len(),
        frames_of(0, arbitrary(), ps)[m].f == ps[i].frames[j],
    decreases ps.len(),
{
    let b = ps.drop_last();
    let z = ps.last();
    let tail = frs(z.kind, z.pn, 0, arbitrary(), z.frames);
    assert(tail.len() == z.frames.len());
    if i < ps.len() - 1 {
        assert(b[i] == ps[i]);
        let m = lemma_frame_in(b, i, j);
        assert((frames_of(0, arbitrary(), b) + tail)[m] == frames_of(0, arbitrary(), b)[m]);
        m
    } else {
        let m = frames_of(0, arbitrary(), b).len() + j;
        assert((frames_of(0, arbitrary(), b) + tail)[m] == tail[j]);
        m
    }
}

/// And the other way.
proof fn lemma_frame_of(ps: Seq<SpecOutPacket>, m: int)
    requires
        0 <= m < frames_of(0, arbitrary(), ps).len(),
        frames_of(0, arbitrary(), ps)[m].f is ConnectionClose,
    ensures
        shut_frame(ps),
    decreases ps.len(),
{
    let b = ps.drop_last();
    let z = ps.last();
    let tail = frs(z.kind, z.pn, 0, arbitrary(), z.frames);
    let head = frames_of(0, arbitrary(), b);
    assert(tail.len() == z.frames.len());
    if m < head.len() {
        assert((head + tail)[m] == head[m]);
        lemma_frame_of(b, m);
        let (i, j) = choose|i: int, j: int| 0 <= i < b.len() && 0 <= j < b[i].frames.len() && #[trigger] b[i].frames[j] is ConnectionClose;
        assert(ps[i].frames[j] is ConnectionClose);
    } else {
        let j = m - head.len();
        assert((head + tail)[m] == tail[j]);
        assert(ps[ps.len() - 1].frames[j] is ConnectionClose);
    }
}

proof fn lemma_close_among(fs: Seq<Fr>) -> (m: int)
    requires
        last_close(fs) is Some,
    ensures
        0 <= m < fs.len() && fs[m].f is ConnectionClose,
    decreases fs.len(),
{
    if fs.last().f is ConnectionClose {
        fs.len() - 1
    } else {
        let m = lemma_close_among(fs.drop_last());
        assert(fs.drop_last()[m] == fs[m]);
        m
    }
}

proof fn lemma_among_close(fs: Seq<Fr>, m: int)
    requires
        0 <= m < fs.len(),
        fs[m].f is ConnectionClose,
    ensures
        last_close(fs) is Some,
    decreases fs.len(),
{
    if m < fs.len() - 1 {
        assert(fs.drop_last()[m] == fs[m]);
        lemma_among_close(fs.drop_last(), m);
    }
}

/// By the acts we closed just when a datagram they sent has a close.
pub(crate) proof fn lemma_closed_sends(h: Seq<Ev>, a: Seq<Act>)
    ensures
        closed_by_us(h, a) is None <==> forall|n: int| 0 <= n < sents(a).len() ==> !shut_frame(#[trigger] sents(a)[n]),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_closed_sends(h, b);
        if let Act::Sent { ps, .. } = a.last() {
            assert(sents(a) == sents(b).push(ps));
            let fs = frames_of(0, arbitrary(), ps);
            if last_close(fs) is Some {
                let m = lemma_close_among(fs);
                lemma_frame_of(ps, m);
                assert(sents(a)[sents(b).len() as int] == ps);
            }
            if shut_frame(ps) {
                let (i, j) = choose|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] is ConnectionClose;
                let m = lemma_frame_in(ps, i, j);
                lemma_among_close(fs, m);
            }
            assert forall|n: int| 0 <= n < sents(b).len() implies sents(a)[n] == #[trigger] sents(b)[n] by {}
            if closed_by_us(h, a) is None {
                assert forall|n: int| 0 <= n < sents(a).len() implies !shut_frame(#[trigger] sents(a)[n]) by {
                    if n < sents(b).len() {
                        assert(sents(a)[n] == sents(b)[n]);
                    }
                }
            } else if closed_by_us(h, b) is Some {
                let n = choose|n: int| 0 <= n < sents(b).len() && shut_frame(#[trigger] sents(b)[n]);
                assert(sents(a)[n] == sents(b)[n]);
            } else {
                assert(sents(a)[sents(b).len() as int] == ps);
            }
        } else {
            assert(sents(a) == sents(b));
        }
    }
}

/// What the acts say of our close stays said.
pub(crate) proof fn lemma_closed_stays(h: Seq<Ev>, a: Seq<Act>, i: int, k: int)
    requires
        0 <= i <= k <= a.len(),
        closed_by_us(h, a.take(i)) is Some,
    ensures
        closed_by_us(h, a.take(k)) is Some,
    decreases k - i,
{
    if i < k {
        lemma_closed_stays(h, a, i, k - 1);
        assert(a.take(k).drop_last() =~= a.take(k - 1));
    }
}

/// The first acts by which we had closed.
pub(crate) proof fn lemma_first_closed(h: Seq<Ev>, a: Seq<Act>, k: int) -> (e: int)
    requires
        0 <= k <= a.len(),
        closed_by_us(h, a.take(k)) is Some,
    ensures
        0 < e <= k,
        closed_by_us(h, a.take(e)) is Some,
        forall|i: int| 0 <= i < e ==> closed_by_us(h, #[trigger] a.take(i)) is None,
    decreases k,
{
    if exists|i: int| 0 <= i < k && closed_by_us(h, #[trigger] a.take(i)) is Some {
        let i = choose|i: int| 0 <= i < k && closed_by_us(h, #[trigger] a.take(i)) is Some;
        lemma_first_closed(h, a, i)
    } else {
        if k == 0 {
            assert(a.take(0) =~= Seq::<Act>::empty());
        }
        k
    }
}

// =====================================================================================================================
// One call
// =====================================================================================================================

/// The call sent nothing, or was a `transmit`.
#[verifier::opaque]
pub open spec fn sends_by(p: SpecQuicServer, q: SpecQuicServer, now: u64) -> bool {
    sent_log(q) == sent_log(p) || exists|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b)
}

/// One call at `now`, or none: the connection as it was.
#[verifier::opaque]
pub open spec fn called(p: SpecQuicServer, q: SpecQuicServer, now: u64) -> bool {
    q.h3s.conn == p.h3s.conn || call_at(p, q, now)
}

/// The closes the connection counts are in its log, and a count of none says that none is.
#[verifier::opaque]
pub open spec fn noted(q: SpecQuicServer) -> bool {
    close_logged(q.h3s.conn) && unsent(q)
}

proof fn lemma_sends_same(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        sent_log(q) == sent_log(p),
    ensures
        sends_by(p, q, now),
{
    reveal(sends_by);
}

/// A call keeps the log's count of closes.
#[verifier::spinoff_prover]
proof fn lemma_call_unsent(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        called(p, q, now),
        sends_by(p, q, now),
        noted(p),
        !(p.h3s.conn.v_phase_spec() is Closed) ==> p.h3s.conn.now <= now,
    ensures
        noted(q),
        !(q.h3s.conn.v_phase_spec() is Closed) ==> q.h3s.conn.now <= now,
{
    reveal(quiet);
    reveal(unsent);
    reveal(sends_by);
    reveal(noted);
    reveal(called);
    let (a, b) = (p.h3s.conn, q.h3s.conn);
    if a == b {
        assert(sent_log(q) == sent_log(p));
        return;
    }
    lemma_shut(p, q, now);
    reveal(conn_shut);
    if !(b.v_phase_spec() is Closed) && b.v_closes() == 0 {
        assert(!(a.v_phase_spec() is Closed));
        assert(a.v_closes() == 0);
        assert(quiet(p));
        if sent_log(q) != sent_log(p) {
            let (to, o) = choose|to: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(p, now, q, to, o);
            lemma_send_quiet(p, q, now, to, o);
        }
    }
}

/// A `transmit` after which no close is counted sent none.
#[verifier::spinoff_prover]
proof fn lemma_send_quiet(p: SpecQuicServer, q: SpecQuicServer, now: u64, to: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(p, now, q, to, o),
        close_logged(p.h3s.conn),
        quiet(p),
        q.h3s.conn.v_closes() == 0,
    ensures
        quiet(q),
{
    reveal(quiet);
    lemma_sent_transmit(p, now, q, to, o);
    if to is Some {
        let log = q.h3s.conn.v_out_log();
        let d = log.last();
        assert(sent_log(q) =~= sent_log(p).push(d.packets));
        if shut_frame(d.packets) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j] is ConnectionClose;
            lemma_sent_has_close(p, now, q, to, o, i, j);
            lemma_sent_close_framed(p, now, q, to, o);
            assert(closes_it(log[log.len() - 1]));
            assert forall|n: int| 0 <= n < p.h3s.conn.v_out_log().len() implies !closes_it(#[trigger] p.h3s.conn.v_out_log()[n]) by {
                let x = p.h3s.conn.v_out_log()[n];
                assert(sent_log(p)[n] == x.packets);
                if closes_it(x) {
                    assert(x.packets[0].frames[0] is ConnectionClose);
                    assert(shut_frame(x.packets));
                }
            }
            lemma_sent_restarts(p, now, q, to, o);
        }
        assert forall|n: int| 0 <= n < sent_log(q).len() implies !shut_frame(#[trigger] sent_log(q)[n]) by {
            if n < sent_log(p).len() {
                assert(sent_log(q)[n] == sent_log(p)[n]);
            }
        }
    } else {
        assert(sent_log(q) =~= sent_log(p));
    }
}

/// Not open, with the PTO `pto`, and the period's end, while there is one, three of them after `t1` at most.
#[verifier::opaque]
pub open spec fn held(q: SpecQuicServer, pto: u64, t1: u64) -> bool {
    let c = q.h3s.conn;
    &&& !(c.v_phase_spec() is Open)
    &&& close_logged(c)
    &&& unsent(q)
    &&& !(c.v_phase_spec() is Closed) ==> c.v_pto_spec() == pto && (c.lc.lc.deadline_spec() matches Some(d) && d <= spec_sat_add(t1, spec_sat3(pto)))
}

/// A first close can no longer restart the period later than `t1`.
pub open spec fn in_time(q: SpecQuicServer, now: u64, t1: u64) -> bool {
    now <= t1 || q.h3s.conn.v_closes() > 0 || q.h3s.conn.v_phase_spec() is Closed
}

#[verifier::spinoff_prover]
proof fn lemma_call_held(p: SpecQuicServer, q: SpecQuicServer, now: u64, pto: u64, t1: u64)
    requires
        called(p, q, now),
        sends_by(p, q, now),
        held(p, pto, t1),
        in_time(p, now, t1),
        !(p.h3s.conn.v_phase_spec() is Closed) ==> p.h3s.conn.now <= now,
    ensures
        held(q, pto, t1),
        in_time(q, now, t1),
        !(q.h3s.conn.v_phase_spec() is Closed) ==> q.h3s.conn.now <= now,
{
    reveal(held);
    reveal(unsent);
    let (a, b) = (p.h3s.conn, q.h3s.conn);
    assert(noted(p)) by {
        reveal(noted);
    }
    lemma_call_unsent(p, q, now);
    assert(close_logged(b) && unsent(q)) by {
        reveal(noted);
    }
    reveal(called);
    if a == b {
        assert(sent_log(q) == sent_log(p));
        return;
    }
    lemma_shut(p, q, now);
    reveal(conn_shut);
    if !(b.v_phase_spec() is Closed) {
        assert(!(a.v_phase_spec() is Closed));
        assert(b.v_phase_spec() is Closing || b.v_phase_spec() is Draining);
        let (d0, d2) = (a.lc.lc.deadline_spec(), b.lc.lc.deadline_spec());
        if d2 != d0 {
            assert(a.v_closes() == 0 && b.v_closes() > 0);
            let (s, r) = choose|s: u64, r: u64|
                a.now <= s <= b.now && b.v_pto_spec() <= r <= a.v_pto_spec() && d2 == Some(#[trigger] restart_at(d0, s, r));
            assert(r == pto && s <= t1);
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// A unit that is no `transmit` of slot `c` calls its connection once at most, at the time last read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_call(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        !(u is Transmit && u->slot == c),
    ensures
        called(old.slots[c].q, new.slots[c].q, old.last_now),
{
    reveal(called);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_call(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                assert(call_at(p, q, now));
            }
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            assert(crate::told_token::told_step(old, e, d, from, now, new));
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            assert(call_at(p, q, now));
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                assert(call_at(p, q, now));
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        Unit::Slot { c: e } => {
            if e == c {
                assert(shell_moved(p, q) ==> quictls::api::qs_end_step(p, q, old.last_now) || still_call(p, q));
                assert(call_at(p, q, old.last_now));
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                assert(quictls::api::qs_end_step(p, q, now) || still_call(p, q));
                assert(call_at(p, q, now));
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_call(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        called(old.slots[c].q, new.slots[c].q, now),
{
    reveal(called);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                assert(call_at(p, q, now));
            }
        },
        SpecRoute::Reset(e) => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                assert(call_at(p, q, now));
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// The states a `transmit` unit goes through.
#[verifier::opaque]
pub open spec fn send_chain(chain: Seq<SpecQuicServer>, now: u64) -> bool {
    forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
        transmit_step(chain[t], now, chain[t + 1], to, b)
}

proof fn lemma_chain_unsent(chain: Seq<SpecQuicServer>, now: u64, t: int)
    requires
        0 <= t < chain.len(),
        send_chain(chain, now),
        noted(chain[0]),
        !(chain[0].h3s.conn.v_phase_spec() is Closed) ==> chain[0].h3s.conn.now <= now,
    ensures
        noted(chain[t]),
        !(chain[t].h3s.conn.v_phase_spec() is Closed) ==> chain[t].h3s.conn.now <= now,
    decreases t,
{
    reveal(sends_by);
    reveal(send_chain);
    if t > 0 {
        lemma_chain_unsent(chain, now, t - 1);
        let (p, q) = (chain[t - 1], chain[t]);
        assert(chain[t - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            assert(called(p, q, now)) by {
                reveal(called);
                assert(call_at(p, q, now));
            }
            lemma_call_unsent(p, q, now);
        }
    }
}

proof fn lemma_chain_held(chain: Seq<SpecQuicServer>, now: u64, pto: u64, t1: u64, t: int)
    requires
        0 <= t < chain.len(),
        send_chain(chain, now),
        held(chain[0], pto, t1),
        in_time(chain[0], now, t1),
        !(chain[0].h3s.conn.v_phase_spec() is Closed) ==> chain[0].h3s.conn.now <= now,
    ensures
        held(chain[t], pto, t1),
        in_time(chain[t], now, t1),
        !(chain[t].h3s.conn.v_phase_spec() is Closed) ==> chain[t].h3s.conn.now <= now,
    decreases t,
{
    reveal(sends_by);
    reveal(send_chain);
    if t > 0 {
        lemma_chain_held(chain, now, pto, t1, t - 1);
        let (p, q) = (chain[t - 1], chain[t]);
        assert(chain[t - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            assert(called(p, q, now)) by {
                reveal(called);
                assert(call_at(p, q, now));
            }
            lemma_call_held(p, q, now, pto, t1);
        }
    }
}

/// The state the chain ends in.
#[verifier::spinoff_prover]
proof fn lemma_chain_end_unsent(chain: Seq<SpecQuicServer>, now: u64)
    requires
        chain.len() > 0,
        send_chain(chain, now),
        noted(chain[0]),
        !(chain[0].h3s.conn.v_phase_spec() is Closed) ==> chain[0].h3s.conn.now <= now,
    ensures
        noted(chain.last()),
{
    lemma_chain_unsent(chain, now, chain.len() - 1);
}

#[verifier::spinoff_prover]
proof fn lemma_chain_end_held(chain: Seq<SpecQuicServer>, now: u64, pto: u64, t1: u64)
    requires
        chain.len() > 0,
        send_chain(chain, now),
        held(chain[0], pto, t1),
        in_time(chain[0], now, t1),
        !(chain[0].h3s.conn.v_phase_spec() is Closed) ==> chain[0].h3s.conn.now <= now,
    ensures
        held(chain.last(), pto, t1),
{
    lemma_chain_held(chain, now, pto, t1, chain.len() - 1);
}

/// A `transmit` unit's chain ends where the slot does.
pub open spec fn ends_at(chain: Seq<SpecQuicServer>, p: SpecQuicServer, q: SpecQuicServer, now: u64) -> bool {
    &&& chain.len() > 0 && chain[0] == p && chain.last() == q
    &&& send_chain(chain, now)
}

/// The chain of a `transmit` unit of slot `c`, from the slot before to the slot after.
pub(crate) proof fn lemma_unit_sends(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (chain: Seq<SpecQuicServer>)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Transmit && u->slot == c,
    ensures
        ends_at(chain, old.slots[c].q, new.slots[c].q, old.last_now),
{
    reveal(send_chain);
    let now = u->Transmit_now;
    assert(now == old.last_now);
    assert(sent_ok(old, c, now, new));
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_unit_chain(old, c, now, new, chain, paths);
    chain
}


/// A `transmit` of slot `c` keeps the log's count of closes.
#[verifier::spinoff_prover]
proof fn lemma_send_unit_unsent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Transmit && u->slot == c,
        noted(old.slots[c].q),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> old.slots[c].q.h3s.conn.now <= old.last_now,
    ensures
        noted(new.slots[c].q),
{
    let chain = lemma_unit_sends(old, u, new, c);
    lemma_chain_end_unsent(chain, old.last_now);
}

/// Any other unit sends nothing for slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_other_unit_unsent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Transmit && u->slot == c),
        sent_log(new.slots[c].q) == sent_log(old.slots[c].q),
        noted(old.slots[c].q),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> old.slots[c].q.h3s.conn.now <= old.last_now,
    ensures
        noted(new.slots[c].q),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_unit_call(old, u, new, c);
    lemma_sends_same(p, q, old.last_now);
    lemma_call_unsent(p, q, old.last_now);
}

/// A `transmit` of slot `c` keeps the period's end.
#[verifier::spinoff_prover]
proof fn lemma_send_unit_held(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, pto: u64, t1: u64)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Transmit && u->slot == c,
        held(old.slots[c].q, pto, t1),
        in_time(old.slots[c].q, old.last_now, t1),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> old.slots[c].q.h3s.conn.now <= old.last_now,
    ensures
        held(new.slots[c].q, pto, t1),
{
    let chain = lemma_unit_sends(old, u, new, c);
    lemma_chain_end_held(chain, old.last_now, pto, t1);
}

/// Any other unit sends nothing for slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_other_unit_held(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, pto: u64, t1: u64)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Transmit && u->slot == c),
        sent_log(new.slots[c].q) == sent_log(old.slots[c].q),
        held(old.slots[c].q, pto, t1),
        in_time(old.slots[c].q, old.last_now, t1),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> old.slots[c].q.h3s.conn.now <= old.last_now,
    ensures
        held(new.slots[c].q, pto, t1),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_unit_call(old, u, new, c);
    lemma_sends_same(p, q, old.last_now);
    lemma_call_held(p, q, old.last_now, pto, t1);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// No view's connection is ahead of the clock.
pub(crate) proof fn lemma_view_clock(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> run[k].slots[c].q.h3s.conn.now <= run[k].last_now,
{
    lemma_over(h, cfg, run, units, k, c);
    reveal(state_told);
}

/// One unit of the run, over the connection of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_run_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, pto: u64, t1: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        held(run[k].slots[c].q, pto, t1),
        in_time(run[k].slots[c].q, run[k].last_now, t1),
    ensures
        held(run[k + 1].slots[c].q, pto, t1),
{
    hide(server_ok_run);
    assert(crate::gone_late::explained(h, cfg, run, units)) by {
        reveal(crate::gone_late::explained);
    }
    lemma_unit_at(h, cfg, run, units, k);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_view_clock(h, cfg, run, units, k, c);
    if units[k] is Transmit && units[k]->slot == c {
        lemma_send_unit_held(run[k], units[k], run[k + 1], c, pto, t1);
    } else {
        crate::gone_late::lemma_quiet_sent(h, cfg, run, units, k, c);
        lemma_other_unit_held(run[k], units[k], run[k + 1], c, pto, t1);
    }
}

/// The same of the log's count of closes, at a view whose connection may yet be open.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_noted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        noted(run[k].slots[c].q),
    ensures
        noted(run[k + 1].slots[c].q),
{
    assert(crate::gone_late::explained(h, cfg, run, units)) by {
        reveal(crate::gone_late::explained);
    }
    lemma_unit_at(h, cfg, run, units, k);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_view_clock(h, cfg, run, units, k, c);
    if units[k] is Transmit && units[k]->slot == c {
        lemma_send_unit_unsent(run[k], units[k], run[k + 1], c);
    } else {
        crate::gone_late::lemma_quiet_sent(h, cfg, run, units, k, c);
        lemma_other_unit_unsent(run[k], units[k], run[k + 1], c);
    }
}

/// A view that has sent no close is no later than `t1`: so it is in time.
proof fn lemma_view_in_time(q: SpecQuicServer, now: u64, pto: u64, t1: u64)
    requires
        held(q, pto, t1),
        quiet(q) ==> now <= t1,
    ensures
        in_time(q, now, t1),
{
    reveal(held);
    reveal(unsent);
}

/// From view `m` to view `i`: every view that has sent no close is no later than `t1`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, pto: u64, t1: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        run[m].slots.contains_key(c),
        held(run[m].slots[c].q, pto, t1),
        forall|k: int| m <= k < i && quiet((#[trigger] run[k]).slots[c].q) ==> run[k].last_now <= t1,
    ensures
        held(run[i].slots[c].q, pto, t1),
    decreases i,
{
    if m < i {
        let k = i - 1;
        assert(k + 1 == i);
        assert(stays(run, c, m, k)) by {
            assert forall|v: int| m <= v <= k implies (#[trigger] run[v]).slots.contains_key(c) by {}
        }
        lemma_run_held(h, cfg, run, units, m, k, c, pto, t1);
        assert(run[k].slots.contains_key(c) && run[i].slots.contains_key(c));
        lemma_view_in_time(run[k].slots[c].q, run[k].last_now, pto, t1);
        lemma_run_step(h, cfg, run, units, k, c, pto, t1);
    }
}

} // verus!
