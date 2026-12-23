//! Flat-tick fixtures (docs/rca/2026-12-22-flat-ticks.md): the `flat_*` fns' ticks cover their steps in the contract, and
//! `ctmir::cost_ctl` must refuse them, since no tick pays the steps where they are made; the `paid_*` fns it must accept
//! (tools/ct-fixtures/rel/cost-rows-flat.txt, tools/ct-fixtures/expected-flat.txt).
#![allow(unused_variables, dead_code)]
use byteq::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

/// `n` steps off the budget.
#[inline(never)]
pub fn spin(n: u64) {
    let mut i: u64 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i = i + 1;
    }
}

/// A call of `spin`: loops through its callee.
#[inline(never)]
pub fn spin_deep(n: u64) {
    spin(n);
}

/// 8 steps, a `const` row's.
#[inline(never)]
pub fn spin8() {
    let mut i: u64 = 0;
    while i < 8
        invariant i <= 8,
        decreases 8 - i,
    {
        i = i + 1;
    }
}

/// One tick, or none: a call of it pays nothing.
#[inline(never)]
pub fn maybe_tick(Tracked(b): Tracked<&mut Budget>, c: bool)
    requires old(b).n() >= 1,
    ensures old(b).n() - final(b).n() <= 1,
{
    if c {
        tick(Tracked(b), 1);
    }
}

/// Refused: the loop's steps ticked in one sum before it.
#[inline(never)]
pub fn flat_loop(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
    ensures old(b).n() - final(b).n() <= n,
{
    tick(Tracked(b), n);
    let mut i: u64 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i = i + 1;
    }
}

/// Refused: a loop called without the Budget, ticked in one sum.
#[inline(never)]
pub fn flat_call(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
    ensures old(b).n() - final(b).n() <= n,
{
    tick(Tracked(b), n);
    spin(n);
}

/// Refused: the same, the loop two calls down.
#[inline(never)]
pub fn flat_deep(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
    ensures old(b).n() - final(b).n() <= n,
{
    tick(Tracked(b), n);
    spin_deep(n);
}

/// Refused: a round that may not tick.
#[inline(never)]
pub fn flat_maybe(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, old(b).n() >= n, old(b).n() - b.n() <= i,
        decreases n - i,
    {
        if i % 2 == 0 {
            tick(Tracked(b), 1);
        }
        i = i + 1;
    }
}

/// Refused: a round's only tick is in a callee that may return without one.
#[inline(never)]
pub fn flat_callee(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, old(b).n() >= n, old(b).n() - b.n() <= i,
        decreases n - i,
    {
        maybe_tick(Tracked(b), i % 2 == 0);
        i = i + 1;
    }
}

/// Refused: a recursion no tick pays.
#[inline(never)]
pub fn flat_rec(Tracked(b): Tracked<&mut Budget>, d: u64)
    ensures final(b).n() == old(b).n(),
    decreases d,
{
    if d > 0 {
        flat_rec(Tracked(b), d - 1);
    }
}

/// Refused: a recursion that may return without a tick (`paid_rec` ticks first).
#[inline(never)]
pub fn flat_rec_two(Tracked(b): Tracked<&mut Budget>, d: u64)
    requires old(b).n() >= d,
    ensures old(b).n() - final(b).n() <= d,
    decreases d,
{
    if d > 0 {
        flat_rec_two(Tracked(b), d - 1);
        maybe_tick(Tracked(b), d % 2 == 0);
    }
}

/// Accepted: a tick a round.
#[inline(never)]
pub fn paid_loop(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, old(b).n() >= n, old(b).n() - b.n() == i,
        decreases n - i,
    {
        tick(Tracked(b), 1);
        i = i + 1;
    }
}

/// Accepted: ticks on each return.
#[inline(never)]
pub fn one_tick(Tracked(b): Tracked<&mut Budget>)
    requires old(b).n() >= 1,
    ensures old(b).n() - final(b).n() == 1,
{
    tick(Tracked(b), 1);
}

/// Accepted: each round ticks in a callee.
#[inline(never)]
pub fn paid_callee(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, old(b).n() >= n, old(b).n() - b.n() == i,
        decreases n - i,
    {
        one_tick(Tracked(b));
        i = i + 1;
    }
}

/// Accepted: the loop has the Budget.
#[inline(never)]
pub fn paid_call(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
{
    paid_loop(Tracked(b), n);
}

/// Accepted: a callee of a fixed number of steps (a `const` row), ticked beside the call.
#[inline(never)]
pub fn paid_counted(Tracked(b): Tracked<&mut Budget>)
    requires old(b).n() >= 8,
{
    tick(Tracked(b), 8);
    spin8();
}

/// Accepted: a tick a level.
#[inline(never)]
pub fn paid_rec(Tracked(b): Tracked<&mut Budget>, d: u64)
    requires old(b).n() >= d + 1,
    ensures old(b).n() - final(b).n() == d + 1,
    decreases d,
{
    tick(Tracked(b), 1);
    if d > 0 {
        paid_rec(Tracked(b), d - 1);
    }
}

/// Refused: the free of `v`'s buffers, one each.
#[inline(never)]
pub fn flat_drop(Tracked(b): Tracked<&mut Budget>, v: Vec<Vec<u8>>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
}

/// Frees `v`'s buffers.
#[inline(never)]
pub fn toss(v: Vec<Vec<u8>>) {
}

/// Refused, at `toss`: the same free in a callee without a loop of its own.
#[inline(never)]
pub fn flat_drop_deep(Tracked(b): Tracked<&mut Budget>, v: Vec<Vec<u8>>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
    toss(v);
}

/// Refused: the free of an old value written over.
#[inline(never)]
pub fn flat_overwrite(Tracked(b): Tracked<&mut Budget>, s: &mut Option<Vec<Vec<u8>>>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
    *s = None;
}

/// Accepted: one buffer.
#[inline(never)]
pub fn paid_drop(Tracked(b): Tracked<&mut Budget>, v: Vec<u8>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
}

/// Accepted: what is written over is empty (`byteq::drops`).
#[inline(never)]
pub fn paid_refill(Tracked(b): Tracked<&mut Budget>, s: &mut Option<Vec<Vec<u8>>>)
    requires old(b).n() >= 1, *old(s) is None,
{
    tick(Tracked(b), 1);
    byteq::drops::refill(s, Some(Vec::new()));
}

/// Refused: a list whose own drop frees none of its elements (docs/rca/2026-12-22-owned-slots-leak.md).
#[inline(never)]
pub fn flat_owners(Tracked(b): Tracked<&mut Budget>, l: byteq::list::List<Vec<u8>>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
}

/// Refused: the same of a `CapVec` (its `Owner` mark).
#[inline(never)]
pub fn flat_slots(Tracked(b): Tracked<&mut Budget>, l: byteq::capvec::CapVec<byteq::capvec::CapVec<u8>>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
}

/// Accepted: an emptied list (`byteq::drops`).
#[inline(never)]
pub fn paid_emptied(Tracked(b): Tracked<&mut Budget>, v: Vec<Vec<u8>>)
    requires old(b).n() >= v@.len(),
{
    let mut v = v;
    while v.len() > 0
        invariant b.n() >= v@.len(),
        decreases v@.len(),
    {
        tick(Tracked(b), 1);
        let _x = v.pop();
    }
    byteq::drops::emptied(v);
}

/// Not refused yet: a library fn's fill, which nothing ticks (the `open` rows, carryover cat-C15-semantic-cost).
#[inline(never)]
pub fn flat_fill(Tracked(b): Tracked<&mut Budget>, n: usize) -> (r: Vec<u8>)
    requires old(b).n() >= 1,
{
    tick(Tracked(b), 1);
    vec![0u8; n]
}

/// Accepted: the same, ticked beside the call (a `bulk` row).
#[inline(never)]
pub fn paid_fill(Tracked(b): Tracked<&mut Budget>, n: usize) -> (r: Vec<u8>)
    requires old(b).n() >= n + 1,
{
    tick(Tracked(b), n as u64);
    vec![0u8; n]
}

} // verus!
