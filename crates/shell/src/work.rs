//! The cost clause of the master theorem: the work of a whole run, bounded by the bytes and datagrams of its history
//! alone. `x_run(h)` names no server state: a term per byte received or sent, one per datagram sent and one per turn (a
//! turn reads the clock once, `turn_events_ok`). The logarithm of the server's size is inside the constants, at the size
//! the memory bound caps (`n_max`).
//!
//! `Server::turn` proves `work_ok(hist, spent)` with `spent` the units its Budget lost since boot. What a unit is, and that
//! a loop cannot run without one, is `byteq::budget`'s and ctmir's `cost_rel`, not this file's. `boot` is not counted.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The datagrams `h` sent.
pub open spec fn n_sent(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        n_sent(h.drop_last()) + if h.last() is Sent { 1nat } else { 0 }
    }
}

/// The turns of `h`: its clock reads.
pub open spec fn n_turns(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        n_turns(h.drop_last()) + if h.last() is Clock { 1nat } else { 0 }
    }
}

/// The work per datagram sent.
pub open spec fn x_send() -> nat {
    c_turn_unit() + c_turn_level() * (log2(n_max()) + 1)
}

/// The work per turn, bytes and sends aside.
pub open spec fn x_idle() -> nat {
    3 * x_send() + c_turn_byte()
}

/// The most work a run with history `h` does.
pub open spec fn x_run(h: Seq<Ev>) -> nat {
    c_turn_byte() * (recv_bytes(h) + sent_bytes(h)) + x_send() * n_sent(h) + x_idle() * n_turns(h)
}

/// The cost clause: `spent` units of work explain history `h`.
pub open spec fn work_ok(h: Seq<Ev>, spent: nat) -> bool {
    spent <= x_run(h)
}

/// The constants' values, so `x_run` reads as a formula in the history alone.
pub proof fn lemma_work_values()
    ensures
        c_turn_byte() == 0x800_0000,
        x_send() == 0x8000_0000_0000 + 0x1_0000 * 25,
        x_idle() == 3 * (0x8000_0000_0000 + 0x1_0000 * 25) + 0x800_0000,
{
    lemma_turn_values();
    lemma_theorem_mem_values();
    assert(log2(0x100_0000) == 24) by (compute);
}

proof fn lemma_counts_split(h: Seq<Ev>, k: int)
    requires
        0 <= k <= h.len(),
    ensures
        recv_bytes(h) == recv_bytes(h.take(k)) + recv_bytes(h.skip(k)),
        sent_bytes(h) == sent_bytes(h.take(k)) + sent_bytes(h.skip(k)),
        n_sent(h) == n_sent(h.take(k)) + n_sent(h.skip(k)),
        n_turns(h) == n_turns(h.take(k)) + n_turns(h.skip(k)),
    decreases h.len(),
{
    if k == h.len() {
        assert(h.take(k) =~= h);
        assert(h.skip(k) =~= Seq::<Ev>::empty());
    } else {
        let p = h.drop_last();
        lemma_counts_split(p, k);
        assert(p.take(k) =~= h.take(k));
        assert(h.skip(k).drop_last() =~= p.skip(k));
        assert(h.skip(k).last() == h.last());
    }
}

/// `x_run` adds up over a history's parts.
pub proof fn lemma_x_run_split(h: Seq<Ev>, k: int)
    requires
        0 <= k <= h.len(),
    ensures
        x_run(h) == x_run(h.take(k)) + x_run(h.subrange(k, h.len() as int)),
{
    lemma_counts_split(h, k);
    let (a, b) = (h.take(k), h.skip(k));
    assert(h.subrange(k, h.len() as int) =~= b);
    let (x, y, z) = (c_turn_byte(), x_send(), x_idle());
    assert(x * ((recv_bytes(a) + recv_bytes(b)) + (sent_bytes(a) + sent_bytes(b))) == x * (recv_bytes(a) + sent_bytes(
        a,
    )) + x * (recv_bytes(b) + sent_bytes(b))) by (nonlinear_arith);
    assert(y * (n_sent(a) + n_sent(b)) == y * n_sent(a) + y * n_sent(b)) by (nonlinear_arith);
    assert(z * (n_turns(a) + n_turns(b)) == z * n_turns(a) + z * n_turns(b)) by (nonlinear_arith);
}

proof fn lemma_all_sent_count(h: Seq<Ev>)
    requires
        forall|i: int| 0 <= i < h.len() ==> #[trigger] h[i] is Sent,
    ensures
        n_sent(h) == h.len(),
    decreases h.len(),
{
    if h.len() > 0 {
        assert(h.last() is Sent);
        assert forall|i: int| 0 <= i < h.drop_last().len() implies #[trigger] h.drop_last()[i] is Sent by {
            assert(h[i] is Sent);
        }
        lemma_all_sent_count(h.drop_last());
    }
}

/// A stretch from `a` whose events from `m` on are all sends counts at least those.
pub proof fn lemma_sent_tail(h: Seq<Ev>, a: int, m: int)
    requires
        0 <= a <= m <= h.len(),
        crate::compose::all_sent(h, m, h.len() as int),
    ensures
        n_sent(h.subrange(a, h.len() as int)) >= h.len() - m,
{
    let t = h.subrange(a, h.len() as int);
    lemma_counts_split(t, m - a);
    assert forall|i: int| 0 <= i < t.skip(m - a).len() implies #[trigger] t.skip(m - a)[i] is Sent by {
        assert(h[m + i] is Sent);
    }
    lemma_all_sent_count(t.skip(m - a));
}

/// A turn's bound at any size the server reaches is its events' share of `x_run`.
pub proof fn lemma_x_turn_run(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, n: nat)
    requires
        turn_events_ok(h0, h1, last_now),
        n <= n_max(),
    ensures
        x_turn(turn_in(h0, h1), turn_out(h0, h1), turn_sent(h0, h1), n) <= x_run(
            h1.subrange(h0.len() as int, h1.len() as int),
        ),
{
    let t = h1.subrange(h0.len() as int, h1.len() as int);
    let (i, o, k) = (recv_bytes(t), sent_bytes(t), n_sent(t));
    lemma_counts_split(t, 1);
    let c = t.take(1);
    assert(c.last() == h1[h0.len() as int]);
    assert(c.drop_last() =~= Seq::<Ev>::empty());
    assert(n_turns(c) == n_turns(c.drop_last()) + 1);
    assert(n_turns(t) >= 1);
    lemma_log2_mono(n, n_max());
    let (x, l) = (c_turn_byte(), c_turn_level());
    let u = c_turn_unit() + l * (log2(n) + 1);
    let v = x_send();
    assert(u <= v) by {
        assert(l * (log2(n) + 1) <= l * (log2(n_max()) + 1)) by (nonlinear_arith)
            requires
                log2(n) <= log2(n_max()),
        ;
    }
    assert((k + 3) * u <= v * k + 3 * v) by (nonlinear_arith)
        requires
            u <= v,
    ;
    assert(x * (i + o + 1) == x * (i + o) + x) by (nonlinear_arith);
    assert(x_idle() * n_turns(t) >= x_idle()) by (nonlinear_arith)
        requires
            n_turns(t) >= 1,
    ;
}

} // verus!
