//! Relative-cost fixtures (Task 16, FD-6; spike S1's table): one `cost-root` per `rel_*` fn in
//! tools/ct-fixtures/rel/manifest.txt, verdicts in tools/ct-fixtures/expected-cost-rel.txt.
#![allow(unused_variables, dead_code)]
use byteq::budget::{mint, tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;

verus! {

/// 1: a loop paid by a tick per iteration.
#[inline(never)]
pub fn rel_loop_tick(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires old(b).n() >= n,
    ensures old(b).n() - final(b).n() <= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, b.n() + i == old(b).n(),
        decreases n - i,
    {
        tick(Tracked(b), 1);
        i = i + 1;
    }
}

/// 1': the same loop paid by `tick(b, 8)` per iteration: a constant amount above 1 (`k1 · 8`), so a smaller `k1`.
#[inline(never)]
pub fn rel_loop_tick8(Tracked(b): Tracked<&mut Budget>, n: u64)
    requires n <= u64::MAX / 8, old(b).n() >= 8 * n,
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, b.n() + 8 * i == old(b).n(),
        decreases n - i,
    {
        tick(Tracked(b), 8);
        i = i + 1;
    }
}

/// 2: the same loop, no tick (a u64 counter).
#[inline(never)]
pub fn rel_loop_no_tick(n: u64) -> (r: u64) {
    let mut i: u64 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

/// 2b: no tick, a usize counter (counted by the absolute inference: its bound is linear in `n`).
#[inline(never)]
pub fn rel_loop_counted(n: usize) -> (r: usize) {
    let mut i: usize = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i += 1;
    }
    i
}

/// 3r: path recursion on a depth, a tick per level.
#[inline(never)]
pub fn rel_rec_path(Tracked(b): Tracked<&mut Budget>, d: u64)
    requires old(b).n() >= d + 1,
    ensures old(b).n() - final(b).n() == d + 1,
    decreases d,
{
    tick(Tracked(b), 1);
    if d > 0 {
        rel_rec_path(Tracked(b), d - 1);
    }
}

pub open spec fn nodes(d: nat) -> nat
    decreases d,
{
    if d == 0 { 1 } else { 1 + 2 * nodes((d - 1) as nat) }
}

/// 4r: two-child recursion on a depth, a tick per node.
#[inline(never)]
pub fn rel_rec_two(Tracked(b): Tracked<&mut Budget>, d: u64)
    requires old(b).n() >= nodes(d as nat),
    ensures old(b).n() - final(b).n() == nodes(d as nat),
    decreases d,
{
    tick(Tracked(b), 1);
    if d > 0 {
        rel_rec_two(Tracked(b), d - 1);
        rel_rec_two(Tracked(b), d - 1);
    }
}

/// 4u: 4r without its tick.
#[inline(never)]
pub fn rel_rec_two_unpaid(d: u64)
    decreases d,
{
    if d > 0 {
        rel_rec_two_unpaid(d - 1);
        rel_rec_two_unpaid(d - 1);
    }
}

pub struct Node { pub key: u64, pub left: Option<Box<Node>>, pub right: Option<Box<Node>> }

pub open spec fn path_len(t: Node) -> nat
    decreases t,
{
    match t.left { Some(l) => 1 + path_len(*l), None => 1 }
}

pub open spec fn size(t: Node) -> nat
    decreases t,
{
    1 + match t.left { Some(l) => size(*l), None => 0 } + match t.right { Some(r) => size(*r), None => 0 }
}

/// 3: path recursion over `Box` children, a tick per level.
#[inline(never)]
pub fn rel_box_path(Tracked(b): Tracked<&mut Budget>, t: &Node) -> (r: u64)
    requires old(b).n() >= path_len(*t),
    ensures old(b).n() - final(b).n() == path_len(*t),
    decreases *t,
{
    tick(Tracked(b), 1);
    match &t.left {
        Some(l) => rel_box_path(Tracked(b), &**l),
        None => t.key,
    }
}

/// 4: two-child recursion over `Box` children, a tick per node.
#[inline(never)]
pub fn rel_box_two(Tracked(b): Tracked<&mut Budget>, t: &Node) -> (r: u64)
    requires old(b).n() >= size(*t),
    ensures old(b).n() - final(b).n() == size(*t),
    decreases *t,
{
    tick(Tracked(b), 1);
    let mut s = t.key;
    if let Some(l) = &t.left {
        s = s & rel_box_two(Tracked(b), &**l);
    }
    if let Some(r) = &t.right {
        s = s | rel_box_two(Tracked(b), &**r);
    }
    s
}

/// 5: an implicit drop of `Option<Box<Node>>`.
#[inline(never)]
pub fn rel_box_drop(t: Option<Box<Node>>) {
}

/// 9: `Box::new`, a read and a write through it, its drop.
#[inline(never)]
pub fn rel_box_new(x: u64) -> (r: u64) {
    let mut bx = Box::new(x);
    *bx = *bx & 7;
    *bx
}

/// 6: the in-tree verified copy: `CapVec::push_slice_b`, one tick per byte (what `copy_from_slice` is replaced by).
#[inline(never)]
pub fn rel_copy(Tracked(b): Tracked<&mut Budget>, dst: &mut CapVec<u8>, src: &[u8])
    requires 1 <= src@.len() <= old(b).n(), old(dst).wf(), old(dst)@.len() + src@.len() <= old(dst).cap(),
{
    let _ = dst.push_slice_b(src, Tracked(b));
}

/// 6': a tick of the slice's length, then the modelled linear `extend_from_slice`.
#[inline(never)]
pub fn rel_extend(Tracked(b): Tracked<&mut Budget>, dst: &mut Vec<u8>, src: &[u8])
    requires 1 <= src@.len() <= old(b).n(), src@.len() <= u64::MAX,
{
    tick(Tracked(b), src.len() as u64);
    dst.extend_from_slice(src);
}

/// 6'': the budgeted allocation: its fill is ticked in the fn that does it.
#[inline(never)]
pub fn rel_alloc(Tracked(b): Tracked<&mut Budget>, n: usize) -> (r: CapVec<u8>)
    requires old(b).n() >= n + 1,
{
    CapVec::with_slots_b(n, Tracked(b))
}

/// The same amount ticked beside the budget-less `CapVec::new`, a callee whose fill no tick of its own pays.
#[inline(never)]
pub fn rel_alloc_beside(Tracked(b): Tracked<&mut Budget>, n: usize) -> (r: CapVec<u8>)
    requires old(b).n() >= n + 1, n < u64::MAX,
{
    tick(Tracked(b), n as u64 + 1);
    CapVec::new(n)
}

/// 7's callee: ticks once.
#[inline(never)]
pub fn rel_tick_once(Tracked(b): Tracked<&mut Budget>)
    requires old(b).n() >= 1,
    ensures old(b).n() - final(b).n() == 1,
{
    tick(Tracked(b), 1);
}

/// 7: calls passing erased `Tracked` arguments to a ticking callee.
#[inline(never)]
pub fn rel_tracked_args(Tracked(b): Tracked<&mut Budget>)
    requires old(b).n() >= 3,
{
    rel_tick_once(Tracked(b));
    rel_tick_once(Tracked(b));
    tick(Tracked(b), 1);
}

/// 7': the Budget one level further in than `Tracked<&mut Budget>`: behind a reference, in a tuple, in a field. Each must
/// be a root (`ctmir::budget_cover::budget_ty`); scripts/ct-check.sh drops each root in turn.
pub struct Holder<'a> { pub n: u64, pub b: Tracked<&'a mut Budget> }

#[inline(never)]
pub fn rel_held_ref(b: &mut Tracked<&mut Budget>) -> u64 { 1 }

#[inline(never)]
pub fn rel_held_tuple(b: (u64, Tracked<&mut Budget>)) -> u64 { b.0 }

#[inline(never)]
pub fn rel_held_field(h: &Holder<'_>) -> u64 { h.n }

/// 8: a root that is not the shell's turn mints.
#[inline(never)]
pub fn rel_mint_root() {
    let Tracked(mut bud) = mint(Ghost(5));
    tick(Tracked(&mut bud), 1);
}

/// Mints twice on one path.
#[inline(never)]
pub fn rel_mint_twice() {
    let Tracked(mut b1) = mint(Ghost(1));
    let Tracked(mut b2) = mint(Ghost(1));
    tick(Tracked(&mut b1), 1);
    tick(Tracked(&mut b2), 1);
}

/// Mints from a callee of the root.
#[inline(never)]
pub fn rel_mint_helper() {
    let Tracked(mut bud) = mint(Ghost(1));
    tick(Tracked(&mut bud), 1);
}

#[inline(never)]
pub fn rel_mint_in_callee() {
    rel_mint_helper();
}

/// Mints inside a loop.
#[inline(never)]
pub fn rel_mint_loop(n: u64) {
    let mut i: u64 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        let Tracked(mut bud) = mint(Ghost(1));
        tick(Tracked(&mut bud), 1);
        i = i + 1;
    }
}

pub enum Lev { A, B, C }

/// 9: constants holding tuples: `(u64, u8)` (not charged) and `Some((Lev::B, 7))` (two temps: `Lev`'s, whose literal
/// holds the tuple too, and `Some`'s).
#[inline(never)]
pub fn rel_tuple_const(b: bool) -> (u64, u8) {
    if b { (3, 4) } else { (5, 6) }
}

#[inline(never)]
pub fn rel_tuple_in_adt(b: bool) -> Option<(Lev, u8)> {
    if b { Some((Lev::B, 7)) } else { None }
}

/// 9': an uncharged tuple holding an enum: one literal, no temp.
#[inline(never)]
pub fn rel_tuple_of_adt(b: bool) -> (Lev, u8) {
    if b { (Lev::B, 7) } else { (Lev::C, 8) }
}

/// 9'': `Some((Lev::B, Lev::C))`: the tuple's two nodes have no temps to go to. Refused.
#[inline(never)]
pub fn rel_tuple_two_adts(b: bool) -> Option<(Lev, Lev)> {
    if b { Some((Lev::B, Lev::C)) } else { None }
}

pub struct Cnt { pub n: u32, pub g: Ghost<nat> }

/// 10: a constant struct with a `Ghost` field, which is the struct the semantics decodes.
#[inline(never)]
pub fn rel_ghost_const() -> Cnt {
    Cnt { n: 0, g: Ghost(0) }
}

#[inline(never)]
pub fn rel_ref_eq(a: &Option<u64>, b: &Option<u64>) -> bool {
    match (a, b) { (Some(x), Some(y)) => *x == *y, _ => false }
}

/// 10': `&Some(5)`, a promoted: the semantics decodes no reference to a struct or enum with a size. Refused.
#[inline(never)]
pub fn rel_ref_const(a: &Option<u64>) -> bool {
    rel_ref_eq(a, &Some(5))
}

/// CT mode (manifest-ct.txt): a tick of a secret amount is refused `SecretTick`.
#[inline(never)]
pub fn rel_secret_tick(k: u64)
    requires k >= 1,
{
    let Tracked(mut bud) = mint(Ghost(k as nat));
    tick(Tracked(&mut bud), k);
}

} // verus!
