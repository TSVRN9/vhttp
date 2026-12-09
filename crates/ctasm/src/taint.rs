//! The abstract domain (docs/design/ct-asm.md §6.1, CTASM-R5, R6): byte-lane taint for registers, three-valued
//! flags, kinds (number, pointer into a region, code address, return address) and pentagon ranges, per-region
//! interval taint maps for memory. Exec types: `infer` builds them and `judge::check_cert` reads them.
use vstd::prelude::*;

verus! {

/// A region an address may point into: root view `k`, the stack (offsets from the root's entry `rsp`), or the
/// image (offsets from the load base).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Region { View(u64), Stack, Image }

/// An entry symbol a range may be bounded by: the public length of view `k`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Sym { ViewLen(u64) }

/// `[lo, hi]` (signed, two's complement over 64 bits), plus optionally `x < sym + c`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Range { pub lo: i128, pub hi: i128, pub lt: Option<(Sym, i64)> }

/// What a value is: a number, an offset into a region, a code address (image offset), or the return address of
/// call depth `d` (0 is the root's caller).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Kind { Num, Ptr(Region), Code(u64), RetAddr(u64) }

/// A 64-bit register's abstraction: lane `k` (byte `k`, little-endian) secret iff `sec & (1 << k) != 0`; the
/// range is over the value (a number) or the offset (a pointer).
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct AbsVal { pub sec: u8, pub kind: Kind, pub range: Range }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum FlagT { Pub, Sec, Undef }

/// Memory taint of a region: disjoint offset intervals `[lo, hi)` with their taint; an offset in no interval is
/// secret.
pub struct RegionTaint { pub region: Region, pub ivs: Vec<(i128, i128, bool)> }

/// The abstract state at one pc: 16 GPRs, 6 flags (cf pf af zf sf of), 16 XMM registers' lane masks (bit `k` is
/// byte `k`), the region maps, and the call depth and `rsp` offset from the root's entry.
pub struct AbsState {
    pub gpr: Vec<AbsVal>,
    pub flags: Vec<FlagT>,
    pub xmm: Vec<u16>,
    pub mem: Vec<RegionTaint>,
    pub depth: u64,
}

/// A certificate: the abstract state at each reachable pc (image offsets), sorted by pc, plus the stack depth the
/// root needs (the `d` of its report line).
pub struct Cert { pub at: Vec<(u64, AbsState)>, pub depth: u64 }

} // verus!
