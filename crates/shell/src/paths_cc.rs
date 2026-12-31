//! The window of each path of the server's table when recovery's controller takes a packet (RFC 9002 §7, row mm-rec-paths): the step
//! `LdAct::Pump` of a client with several addresses, one path at a time. `home_cc::lemma_window_take` is the same of a client that stayed.
//! The statement's controller (`master::cc`) counts no epochs: a record of an earlier one is a packet `too_old` there, and both sides pass it by.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::paths_home::same_cwnd;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::*;
use quic::api_spec::conn_api::{SpecPathCc, SpecRecBatch, SpecRecord, SpecRecovery};
use quic::api_spec::ld_cwnd::window_reset;
use quic::datagram::PathId;

verus! {

/// Only path `q` of the batch's records and of `q` itself is to the address `q` is to.
pub open spec fn apart_from(b: SpecRecBatch, addrs: Map<PathId, Addr>, q: PathId) -> bool {
    forall|i: int| 0 <= i < b.records.len() ==> (slot_addr(addrs, (#[trigger] b.records[i]).path) == slot_addr(addrs, q)) == (b.records[i].path == q)
}

/// One of the first `n` records is of path `q`.
pub open spec fn batch_of(b: SpecRecBatch, n: int, q: PathId) -> bool {
    exists|i: int| 0 <= i < n && (#[trigger] b.records[i]).path == q
}

/// ... which one more record is, or none of them more.
proof fn lemma_batch_step(b: SpecRecBatch, n: int, q: PathId)
    requires
        0 < n <= b.records.len(),
    ensures
        batch_of(b, n, q) == (batch_of(b, n - 1, q) || b.records[n - 1].path == q),
{
    if batch_of(b, n, q) && b.records[n - 1].path != q {
        let i = choose|i: int| 0 <= i < n && (#[trigger] b.records[i]).path == q;
        assert(i < n - 1);
    }
    if batch_of(b, n - 1, q) {
        let i = choose|i: int| 0 <= i < n - 1 && (#[trigger] b.records[i]).path == q;
        assert(b.records[i].path == q);
    }
}

/// The judgements of a lost batch, as far as the address of path `q` goes: its window is reset once if a record is of `q` and it showed
/// persistent congestion there, and nothing else moves it.
#[verifier::spinoff_prover]
proof fn lemma_persists_cc(h: Seq<Ev>, a: Seq<Act>, v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, q: PathId, n: int)
    requires
        0 <= n <= b.records.len(),
        apart_from(b, addrs, q),
    ensures
        ({
            let x = slot_addr(addrs, q);
            let c = cc(h, a, x);
            cc(h, a + persist_acts(v, b, mad, addrs, n), x) == if batch_of(b, n, q) && persists_on(v, b, mad, q) {
                window_reset(c)
            } else {
                c
            }
        }),
    decreases n,
{
    let x = slot_addr(addrs, q);
    if n <= 0 {
        assert(a + persist_acts(v, b, mad, addrs, n) =~= a);
    } else {
        lemma_persists_cc(h, a, v, b, mad, addrs, q, n - 1);
        let xs = persist_acts(v, b, mad, addrs, n - 1);
        let p = b.records[n - 1].path;
        let first = forall|i: int| 0 <= i < n - 1 ==> (#[trigger] b.records[i]).path != p;
        assert(first == !batch_of(b, n - 1, p));
        lemma_batch_step(b, n, q);
        if persists_on(v, b, mad, p) && first {
            let y = Act::Persist { to: slot_addr(addrs, p) };
            assert(a + persist_acts(v, b, mad, addrs, n) =~= (a + xs).push(y));
            assert((a + xs).push(y).drop_last() =~= a + xs);
            assert((slot_addr(addrs, p) == x) == (p == q));
        } else {
            assert(persist_acts(v, b, mad, addrs, n) == xs);
        }
    }
}

/// What is found has the space and number asked for.
proof fn lemma_found_named(xs: Seq<Pkt>, k: quic::payload::PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> y.k == k && y.pn == pn,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_found_named(xs.drop_last(), k, pn);
    }
}

/// The act of the record taken: the window to the address of `q` moves as recovery's controller of `q` does, whether the record is of
/// `q` or of another path, of this epoch or of an earlier one.
#[verifier::spinoff_prover]
proof fn lemma_counted_cc(h: Seq<Ev>, a: Seq<Act>, x: Addr, c: SpecPathCc, y: Pkt, r: SpecRecord, mine: bool, lost: bool, grow: bool, now: u64)
    requires
        same_cwnd(cc(h, a, x), c),
        find_pkt(pkts(h, a), y.k, y.pn) == Some(y),
        (y.to == x) == mine,
        y.counts,
        mine ==> y.size as u64 == r.size && y.time == r.time && y.probe == r.path_datagram && (r.epoch == c.epoch) == !too_old(h, a, y),
        is_acked(a, y.k, y.pn) == !lost,
        mine && !lost ==> grow == !c.app_limited,
        lost ==> last_flight(pkts(h, a)) == now,
    ensures
        same_cwnd(cc(h, a.push(Act::Counted { k: y.k, pn: y.pn, grow }), x), if mine {
            if lost { cc_on_lost(c, r, now) } else { cc_on_acked(c, r) }
        } else {
            c
        }),
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(is_acked);
    hide(last_flight);
    hide(confirms);
    let m = a.push(Act::Counted { k: y.k, pn: y.pn, grow });
    assert(m.drop_last() =~= a);
    assert(m.last() == (Act::Counted { k: y.k, pn: y.pn, grow }));
    let d = cc(h, a, x);
    lemma_cc_epoch(h, a, x);
    let old = too_old(h, a, y);
    if y.to == x && !old {
        if lost {
            assert(cc(h, m, x) == cc_on_lost(d, record_of(y), now));
            lemma_lost_same(d, c, record_of(y), r, now);
        } else {
            let e = SpecPathCc { app_limited: !grow, ..d };
            assert(cc(h, m, x) == cc_on_acked(e, record_of(y)));
            lemma_acked_same(e, c, record_of(y), r);
        }
    } else {
        assert(cc(h, m, x) == d);
        if mine {
            lemma_stale(c, r, now);
        }
    }
}

/// The acts' controller counts no epochs.
pub proof fn lemma_cc_epoch(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        cc(h, a, to).epoch == 0,
    decreases a.len(),
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(is_acked);
    hide(last_flight);
    hide(confirms);
    if a.len() > 0 {
        lemma_cc_epoch(h, a.drop_last(), to);
    }
}

/// A loss is taken alike by two controllers of one window, of a record of each one's epoch.
proof fn lemma_lost_same(d: SpecPathCc, c: SpecPathCc, q: SpecRecord, r: SpecRecord, now: u64)
    requires
        same_cwnd(d, c),
        q.epoch == d.epoch,
        r.epoch == c.epoch,
        q.time == r.time,
        q.path_datagram == r.path_datagram,
    ensures
        same_cwnd(cc_on_lost(d, q, now), cc_on_lost(c, r, now)),
{
}

/// ... and an acknowledgment, if they are alike limited by the application.
proof fn lemma_acked_same(d: SpecPathCc, c: SpecPathCc, q: SpecRecord, r: SpecRecord)
    requires
        same_cwnd(d, c),
        d.app_limited == c.app_limited,
        q.epoch == d.epoch,
        r.epoch == c.epoch,
        q.time == r.time,
        q.size == r.size,
    ensures
        same_cwnd(cc_on_acked(d, q), cc_on_acked(c, r)),
{
}

/// A record of an earlier epoch moves no window.
proof fn lemma_stale(c: SpecPathCc, r: SpecRecord, now: u64)
    requires
        r.epoch != c.epoch,
    ensures
        same_cwnd(c, cc_on_lost(c, r, now)),
        same_cwnd(c, cc_on_acked(c, r)),
{
}

/// The controller takes the backlog's next record, a packet `y` of the acts: the window to the address of any path `q` is afterwards what
/// recovery's `lemma_cwnd_step_on` says of its controller.
pub proof fn lemma_pump_window_on(h: Seq<Ev>, a: Seq<Act>, v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>, q: PathId, y: Pkt, now: u64)
    requires
        v.teardown == 0,
        v.backlog.len() > 0,
        v.backlog[0].gen == v.space_gen[v.backlog[0].space as int],
        0 <= v.backlog[0].next < v.backlog[0].records.len(),
        v.cc.contains_key(q),
        v.cc.contains_key(v.backlog[0].records[v.backlog[0].next as int].path),
        apart_from(v.backlog[0], addrs, q),
        same_cwnd(cc(h, a, slot_addr(addrs, q)), v.cc[q]),
        find_pkt(pkts(h, a), space_kind(v.backlog[0].space as nat), v.backlog[0].records[v.backlog[0].next as int].pn) == Some(y),
        y.to == slot_addr(addrs, v.backlog[0].records[v.backlog[0].next as int].path),
        y.counts,
        ({
            let r = v.backlog[0].records[v.backlog[0].next as int];
            &&& y.size as u64 == r.size && y.time == r.time && y.probe == r.path_datagram
            &&& (r.epoch == v.cc[r.path].epoch) == !too_old(h, a, y)
        }),
        is_acked(a, y.k, y.pn) == !v.backlog[0].lost,
        v.backlog[0].lost ==> last_flight(pkts(h, a)) == now,
    ensures
        ({
            let b = v.backlog[0];
            let r = b.records[b.next as int];
            let c = v.cc[q];
            let e = if r.path == q {
                if b.lost { cc_on_lost(c, r, now) } else { cc_on_acked(c, r) }
            } else {
                c
            };
            let declared = b.lost && b.next + 1 >= b.records.len() && batch_of(b, b.records.len() as int, q) && persists_on(w, b, mad, q);
            same_cwnd(cc(h, a + pump_acts(v, w, mad, addrs), slot_addr(addrs, q)), if declared { window_reset(e) } else { e })
        }),
{
    hide(cc);
    hide(cc_on_lost);
    hide(cc_on_acked);
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(is_acked);
    hide(last_flight);
    hide(persists_on);
    hide(persist_acts);
    let b = v.backlog[0];
    let r = b.records[b.next as int];
    let x = slot_addr(addrs, q);
    assert(find_pkt(pkts(h, a), y.k, y.pn) == Some(y) && y.k == space_kind(b.space as nat) && y.pn == r.pn) by {
        lemma_found_named(pkts(h, a), space_kind(b.space as nat), r.pn);
    }
    let grow = !b.lost && !v.cc[r.path].app_limited;
    let d = Act::Counted { k: y.k, pn: y.pn, grow };
    let m = a.push(d);
    assert((slot_addr(addrs, b.records[b.next as int].path) == x) == (b.records[b.next as int].path == q));
    lemma_counted_cc(h, a, x, v.cc[q], y, r, r.path == q, b.lost, grow, now);
    let ps = if b.lost && b.next + 1 >= b.records.len() {
        persist_acts(w, b, mad, addrs, b.records.len() as int)
    } else {
        Seq::empty()
    };
    assert(a + pump_acts(v, w, mad, addrs) =~= m + ps);
    if b.lost && b.next + 1 >= b.records.len() {
        lemma_persists_cc(h, m, w, b, mad, addrs, q, b.records.len() as int);
    } else {
        assert(m + ps =~= m);
    }
}

} // verus!
