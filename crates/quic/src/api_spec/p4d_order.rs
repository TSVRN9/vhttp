//! RFC 9001 §5.5, §6.1, §6.4: the order of keys over packet numbers, kept by every step of the key phase (`kp_rx_step`,
//! `kp_tx_step`, `rotated` at `may_initiate`, `kp_timeout_step`). `kp_history`, in `kp_inv`, is the statement; the lemmas here
//! are its steps, and `KeyPhaseApi`'s fns call them.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, SpecKeys};
use crate::conn::{log_pns, packets_pns, pns_ok};
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

/// `kp_history` of a key phase's state.
pub open spec fn hist_ok(v: SpecKeyPhase) -> bool {
    kp_history(v.phase, v.gen, v.prev_rx is Some, v.first_rx, v.rx, v.tx)
}

/// `sel` is what `key_sel` gives a packet numbered `pn`, for its Key Phase bit.
pub open spec fn sel_of(k: SpecKeyPhase, sel: KeySel, pn: u64) -> bool {
    exists|bit: bool| sel == #[trigger] key_sel(k, bit, pn)
}

/// At the 1-RTT keys' install.
pub proof fn lemma_hist_init(cur: SpecKeyPair, next: SpecKeyPair)
    ensures
        hist_ok(kp_init(cur, next)),
{
    reveal(kp_history);
}

/// A packet opened with the keys `key_sel` names for its number.
#[verifier::spinoff_prover]
pub proof fn lemma_hist_rx(
    v: SpecKeyPhase,
    r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        hist_ok(v),
        r matches Some((pn, _, sel)) ==> sel_of(v, sel, pn),
    ensures
        hist_ok(kp_rx_next(v, r, nn, now, pto)),
{
    reveal(kp_history);
    let n = kp_rx_next(v, r, nn, now, pto);
    if let Some((pn, _, sel)) = r {
        if n.rx != v.rx {
            let l = v.rx.len() as int;
            assert(n.rx[l] == n.rx.last() && n.rx.last().0 == pn);
            assert forall|i: int| 0 <= i < l implies n.rx[i] == v.rx[i] by {}
            assert forall|i: nat| i <= n.gen && !#[trigger] rx_held(n.gen, n.prev_rx is Some, i) implies rx_after(n.rx, i) by {
                if !rx_held(v.gen, v.prev_rx is Some, i) && i <= v.gen {
                    let j = choose|j: int| 0 <= j < v.rx.len() && (#[trigger] v.rx[j]).1 > i;
                    assert(n.rx[j].1 > i);
                } else {
                    assert(n.rx[l].1 > i);
                }
            }
            if n.first_rx is Some && sel is Prev {
                let j = choose|j: int| 0 <= j < v.rx.len() && (#[trigger] v.rx[j]).1 == v.gen;
                assert(n.rx[j].1 == n.gen);
            }
        }
    }
}

/// A packet protected with the current keys.
pub proof fn lemma_hist_tx(v: SpecKeyPhase, p: SpecOutPacket)
    requires
        hist_ok(v),
    ensures
        hist_ok(kp_tx_next(v, p)),
{
    reveal(kp_history);
}

/// Our own update, where `may_initiate` allows it: the previous receive keys, replaced by the current ones, are gone already, or
/// a packet under the current keys was opened.
pub proof fn lemma_hist_rotate(v: SpecKeyPhase, nn: SpecKeyPair, now: u64, pto: u64)
    requires
        hist_ok(v),
        v.prev_rx is None || v.first_rx is Some,
    ensures
        hist_ok(rotated(v, nn, now, pto)),
{
    reveal(kp_history);
    let n = rotated(v, nn, now, pto);
    assert forall|i: nat| i <= n.gen && !#[trigger] rx_held(n.gen, true, i) implies rx_after(n.rx, i) by {
        if rx_held(v.gen, v.prev_rx is Some, i) {
            let j = choose|j: int| 0 <= j < v.rx.len() && (#[trigger] v.rx[j]).1 == v.gen;
            assert(n.rx[j].1 > i);
        }
    }
}

/// The previous receive keys dropped once a packet under the current keys was opened (`kp_prev_due`).
pub proof fn lemma_hist_drop(v: SpecKeyPhase)
    requires
        hist_ok(v),
        v.first_rx is Some,
    ensures
        hist_ok(SpecKeyPhase { prev_rx: None, ..v }),
{
    reveal(kp_history);
    let j = choose|j: int| 0 <= j < v.rx.len() && (#[trigger] v.rx[j]).1 == v.gen;
    assert forall|i: nat| i <= v.gen && !#[trigger] rx_held(v.gen, false, i) implies rx_after(v.rx, i) by {
        if rx_held(v.gen, v.prev_rx is Some, i) {
            assert(v.rx[j].1 > i);
        }
    }
}

/// The packets protected so far are of the log (`log`: every datagram ever sent), their numbers rising.
#[verifier::opaque]
pub open spec fn kp_logged(log: Seq<SpecOutDatagram>, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> {
        &&& forall|i: int, j: int| 0 <= i < j < k.tx.len() ==> (#[trigger] k.tx[i]).0 < (#[trigger] k.tx[j]).0
        &&& forall|i: int| 0 <= i < k.tx.len() ==> log_pns(log, PacketKind::OneRtt).contains((#[trigger] k.tx[i]).0)
    }
}

/// `kp_logged` before a packet is protected, and once none is held.
pub proof fn lemma_logged_none(log: Seq<SpecOutDatagram>, kp: Option<SpecKeyPhase>)
    requires
        kp matches Some(k) ==> k.tx.len() == 0,
    ensures
        kp_logged(log, kp),
{
    reveal(kp_logged);
}

/// `kp_logged` reads the packets protected alone.
pub proof fn lemma_logged_same(log: Seq<SpecOutDatagram>, a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>)
    requires
        kp_logged(log, a),
        b matches Some(k) ==> a matches Some(j) && k.tx == j.tx,
    ensures
        kp_logged(log, b),
{
    reveal(kp_logged);
}

/// `t` rises, each entry one of `z`'s or numbered in `a`.
#[verifier::opaque]
spec fn rises(t: Seq<(u64, nat)>, z: Seq<(u64, nat)>, a: Seq<u64>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < t.len() ==> (#[trigger] t[i]).0 < (#[trigger] t[j]).0
    &&& forall|i: int| 0 <= i < t.len() ==> i < z.len() && t[i] == z[i] || a.contains((#[trigger] t[i]).0)
}

/// One number more, above `z`'s and `a`'s: taken into `t` or not.
proof fn lemma_rises_push(t: Seq<(u64, nat)>, z: Seq<(u64, nat)>, a: Seq<u64>, p: (u64, nat))
    requires
        rises(t, z, a),
        forall|i: int| 0 <= i < z.len() ==> (#[trigger] z[i]).0 < p.0,
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] < p.0,
    ensures
        rises(t.push(p), z, a.push(p.0)),
        rises(t, z, a.push(p.0)),
{
    reveal(rises);
    let b = a.push(p.0);
    assert(b[a.len() as int] == p.0);
    assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).0 < p.0 && (i < z.len() && t[i] == z[i] || b.contains(t[i].0)) by {
        if a.contains(t[i].0) {
            let x = choose|x: int| 0 <= x < a.len() && a[x] == t[i].0;
            assert(b[x] == a[x]);
        }
    }
}

/// The packets `ps` protected after `k`'s, whose numbers are below `n0`.
proof fn lemma_keyed_rises(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, n0: u64, n1: u64)
    requires
        rises(k.tx, k.tx, Seq::empty()),
        forall|i: int| 0 <= i < k.tx.len() ==> (#[trigger] k.tx[i]).0 < n0,
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> n0 <= ps[i].pn,
        pns_ok(packets_pns(ps, PacketKind::OneRtt), n1),
    ensures
        rises(protect_keyed_kp(ps, keys, k).1.tx, k.tx, packets_pns(ps, PacketKind::OneRtt)),
    decreases ps.len(),
{
    hide(rfc_protect_kp);
    hide(crate::protect::rfc_protect);
    if ps.len() > 0 {
        let (d, p) = (ps.drop_last(), ps.last());
        let (a, b) = (packets_pns(d, PacketKind::OneRtt), packets_pns(ps, PacketKind::OneRtt));
        assert(forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]);
        assert(forall|i: int| 0 <= i < d.len() ==> d[i] == ps[i]);
        lemma_keyed_rises(d, keys, k, n0, n1);
        if p.kind is OneRtt {
            let r = protect_keyed_kp(d, keys, k).1;
            assert(b == a.push(p.pn));
            assert(b[a.len() as int] == p.pn);
            assert(ps[ps.len() - 1] == p);
            lemma_rises_push(r.tx, k.tx, a, (p.pn, r.gen));
        }
    }
}

/// `a + b` rises: so does `b`, from its first number on, which `a` is below.
#[verifier::spinoff_prover]
proof fn lemma_rise_split(a: Seq<u64>, b: Seq<u64>, n1: u64) -> (n0: u64)
    requires
        pns_ok(a + b, n1),
    ensures
        pns_ok(a, n0),
        pns_ok(b, n1),
        forall|i: int| 0 <= i < b.len() ==> n0 <= #[trigger] b[i],
{
    let c = a + b;
    let n0 = if b.len() == 0 { n1 } else { b[0] };
    assert forall|i: int, j: int| 0 <= i < j < a.len() implies #[trigger] a[i] < #[trigger] a[j] by {
        assert(c[i] == a[i] && c[j] == a[j]);
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] < n0 by {
        assert(c[i] == a[i]);
        if b.len() > 0 {
            assert(c[a.len() as int] == b[0]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < b.len() implies #[trigger] b[i] < #[trigger] b[j] by {
        assert(c[a.len() + i] == b[i] && c[a.len() + j] == b[j]);
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] < n1 && n0 <= b[i] by {
        assert(c[a.len() + i] == b[i]);
        assert(c[a.len() as int] == b[0]);
    }
    n0
}

/// `kp_logged`'s two facts from `rises`: `t`'s numbers are `z`'s, which are in `a`, or in `b`.
#[verifier::spinoff_prover]
proof fn lemma_rises_logged(t: Seq<(u64, nat)>, z: Seq<(u64, nat)>, a: Seq<u64>, b: Seq<u64>)
    requires
        rises(t, z, b),
        forall|i: int| 0 <= i < z.len() ==> a.contains((#[trigger] z[i]).0),
    ensures
        forall|i: int, j: int| 0 <= i < j < t.len() ==> (#[trigger] t[i]).0 < (#[trigger] t[j]).0,
        forall|i: int| 0 <= i < t.len() ==> (a + b).contains((#[trigger] t[i]).0),
{
    reveal(rises);
    let c = a + b;
    assert forall|i: int| 0 <= i < t.len() implies c.contains((#[trigger] t[i]).0) by {
        if b.contains(t[i].0) {
            let x = choose|x: int| 0 <= x < b.len() && b[x] == t[i].0;
            assert(c[a.len() + x] == b[x]);
        } else {
            assert(a.contains(z[i].0));
            let x = choose|x: int| 0 <= x < a.len() && a[x] == z[i].0;
            assert(c[x] == a[x]);
        }
    }
}

/// The datagram `d` protected and logged, the log's numbers still rising (`conn_inv`).
#[verifier::spinoff_prover]
pub proof fn lemma_logged_push(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>, n1: u64)
    requires
        kp_logged(log, kp),
        pns_ok(log_pns(log.push(d), PacketKind::OneRtt), n1),
    ensures
        kp_logged(log.push(d), rfc_protect_datagram_kp(d, keys, kp).1),
{
    hide(protect_keyed_kp);
    hide(pns_ok);
    reveal(kp_logged);
    if let Some(k) = kp {
        let (a, b) = (log_pns(log, PacketKind::OneRtt), packets_pns(d.packets, PacketKind::OneRtt));
        assert(log_pns(log.push(d), PacketKind::OneRtt) == a + b) by {
            assert(log.push(d).drop_last() =~= log);
        }
        let n0 = lemma_rise_split(a, b, n1);
        assert forall|i: int| 0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind is OneRtt implies n0 <= d.packets[i].pn by {
            crate::conn::lemma_packets_pns_has(d.packets, i);
            let x = choose|x: int| 0 <= x < b.len() && b[x] == d.packets[i].pn;
            assert(n0 <= b[x]);
        }
        assert forall|i: int| 0 <= i < k.tx.len() implies (#[trigger] k.tx[i]).0 < n0 by {
            reveal(pns_ok);
            assert(a.contains(k.tx[i].0));
        }
        assert(rises(k.tx, k.tx, Seq::empty()) && rises(k.tx, k.tx, b)) by {
            reveal(rises);
        }
        // A datagram held back whole seals nothing.
        lemma_rises_logged(k.tx, k.tx, a, b);
        lemma_keyed_rises(d.packets, keys, k, n0, n1);
        lemma_rises_logged(protect_keyed_kp(d.packets, keys, k).1.tx, k.tx, a, b);
    }
}

/// Non-vacuity: our own update (initiated once a packet of phase 0 was acknowledged), then a packet of the new phase numbered 5
/// opened. The history holds, the previous keys are still held, and no selection tries packet 9 with them; packet 4 may be. A
/// history in which packet 9 was opened with them is refused.
pub proof fn lemma_kp_order_rejects(cur: SpecKeyPair, next: SpecKeyPair, nn: SpecKeyPair, p: SpecOutPacket)
    requires
        p.pn == 3,
    ensures
        ({
            let h1 = kp_tx_next(kp_init(cur, next), p);
            let h2 = rotated(h1, nn, 0, 1);
            let h3 = kp_rx_next(h2, Some((5, Ok(Seq::empty()), KeySel::Cur)), nn, 0, 1);
            &&& may_initiate(h1, true, Some(3), 0)
            &&& hist_ok(h3)
            &&& h3.prev_rx is Some
            &&& !sel_of(h3, KeySel::Prev, 9)
            &&& sel_of(h3, KeySel::Prev, 4)
            &&& !hist_ok(SpecKeyPhase { rx: h3.rx.push((9, 0)), ..h3 })
        }),
{
    let h0 = kp_init(cur, next);
    lemma_hist_init(cur, next);
    lemma_hist_tx(h0, p);
    let h1 = kp_tx_next(h0, p);
    lemma_hist_rotate(h1, nn, 0, 1);
    let h2 = rotated(h1, nn, 0, 1);
    let r = Some((5u64, Ok::<Seq<SpecFrame>, u64>(Seq::empty()), KeySel::Cur));
    assert(key_sel(h2, h2.phase, 5) is Cur);
    lemma_hist_rx(h2, r, nn, 0, 1);
    let h3 = kp_rx_next(h2, r, nn, 0, 1);
    assert(key_sel(h3, !h3.phase, 4) is Prev);
    let bad = h3.rx.push((9, 0));
    assert(bad[0] == (5u64, 1nat) && bad[1] == (9u64, 0nat));
    reveal(kp_history);
}

} // verus!
