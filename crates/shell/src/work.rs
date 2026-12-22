//! The cost clause of the master theorem: the work of a whole run, bounded by the bytes and datagrams of its history
//! alone. `x_run(h)` names no server state: a term per byte received, one per datagram sent (at most `MAX_DATAGRAM`
//! bytes, so its bytes are in it) and one per turn (a
//! turn reads the clock once, `turn_events_ok`). The logarithm of the server's size is inside the constants, at the size
//! the memory bound caps (`n_max`).
//!
//! A stopping server also takes one step per connection to tell it and one to end it (`Server::part`), which read no clock:
//! `parts` counts them, and `shell::run` takes at most two for each of the `MAX_CONNS` slots.
//!
//! `Server::turn` and `Server::part` prove `work_ok(hist, parts, spent)` with `spent` the units their Budgets lost since boot. What a unit is, and that
//! a loop cannot run without one, is `byteq::budget`'s and ctmir's `cost_rel`, not this file's. `boot` is not counted.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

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

/// The work per turn, bytes and sends aside.
pub open spec fn x_idle() -> nat {
    c_turn_byte() + c_turn_unit() + c_turn_level() * (log2(n_max()) + 1)
}

/// The most work a run with history `h` does.
pub open spec fn x_run(h: Seq<Ev>) -> nat {
    c_turn_byte() * recv_bytes(h) + c_turn_dgram() * sent_dgrams(h) + x_idle() * n_turns(h)
}

/// The cost clause: `spent` units of work are at most what history `h` and `parts` steps of the stop allow.
pub open spec fn work_ok(h: Seq<Ev>, parts: nat, spent: nat) -> bool {
    spent <= x_run(h) + x_idle() * parts
}

/// The constants' values, so `x_run` reads as a formula in the history alone.
pub proof fn lemma_work_values()
    ensures
        c_turn_byte() == 0x23_0000,
        c_turn_dgram() == 0x100_0000,
        x_idle() == 0x23_0000 + 0xA600_0000 + 0x1_0000 * 25,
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
        sent_dgrams(h) == sent_dgrams(h.take(k)) + sent_dgrams(h.skip(k)),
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
    let (x, y, z) = (c_turn_byte(), c_turn_dgram(), x_idle());
    assert(x * (recv_bytes(a) + recv_bytes(b)) == x * recv_bytes(a) + x * recv_bytes(b)) by (nonlinear_arith);
    assert(y * (sent_dgrams(a) + sent_dgrams(b)) == y * sent_dgrams(a) + y * sent_dgrams(b)) by (nonlinear_arith);
    assert(z * (n_turns(a) + n_turns(b)) == z * n_turns(a) + z * n_turns(b)) by (nonlinear_arith);
}

/// The operator's request to stop is no work.
pub proof fn lemma_x_run_stop(h: Seq<Ev>)
    ensures
        x_run(h.push(Ev::Stop)) == x_run(h),
{
    assert(h.push(Ev::Stop).drop_last() =~= h);
}

/// One more step of the stop, from history `h0` to `h1`: its unit and its sends' bound is its sends' share of `x_run` and
/// one `x_idle`.
pub proof fn lemma_part_spent(h0: Seq<Ev>, h1: Seq<Ev>, n: nat, parts: nat, spent: nat, used: nat)
    requires
        h1.len() >= h0.len(),
        h1.take(h0.len() as int) == h0,
        n <= n_max(),
        used <= x_turn(0, turn_sent(h0, h1), n),
        work_ok(h0, parts, spent),
    ensures
        work_ok(h1, parts + 1, spent + used),
{
    lemma_x_run_split(h1, h0.len() as int);
    let t = h1.subrange(h0.len() as int, h1.len() as int);
    lemma_log2_mono(n, n_max());
    let (x, l, z) = (c_turn_byte(), c_turn_level(), x_idle());
    assert(l * (log2(n) + 1) <= l * (log2(n_max()) + 1)) by (nonlinear_arith)
        requires
            log2(n) <= log2(n_max()),
    ;
    assert(x * (0 + 1) == x) by (nonlinear_arith);
    assert(x * recv_bytes(t) >= 0 && z * n_turns(t) >= 0) by (nonlinear_arith);
    assert(z * (parts + 1) == z * parts + z) by (nonlinear_arith);
}

/// A turn's bound at any size the server reaches is its events' share of `x_run`.
pub proof fn lemma_x_turn_run(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, n: nat)
    requires
        turn_events_ok(h0, h1, last_now),
        n <= n_max(),
    ensures
        x_turn(turn_in(h0, h1), turn_sent(h0, h1), n) <= x_run(
            h1.subrange(h0.len() as int, h1.len() as int),
        ),
{
    let t = h1.subrange(h0.len() as int, h1.len() as int);
    lemma_counts_split(t, 1);
    let c = t.take(1);
    assert(c.last() == h1[h0.len() as int]);
    assert(c.drop_last() =~= Seq::<Ev>::empty());
    assert(n_turns(c) == n_turns(c.drop_last()) + 1);
    assert(n_turns(t) >= 1);
    lemma_log2_mono(n, n_max());
    let (x, l) = (c_turn_byte(), c_turn_level());
    assert(l * (log2(n) + 1) <= l * (log2(n_max()) + 1)) by (nonlinear_arith)
        requires
            log2(n) <= log2(n_max()),
    ;
    assert(x * (recv_bytes(t) + 1) == x * recv_bytes(t) + x) by (nonlinear_arith);
    assert(x_idle() * n_turns(t) >= x_idle()) by (nonlinear_arith)
        requires
            n_turns(t) >= 1,
    ;
}

} // verus!
