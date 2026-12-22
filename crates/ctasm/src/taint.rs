//! The abstract domain (docs/design/ct-asm.md §6.1, CTASM-R5, R6): byte-lane taint for registers, three-valued
//! flags, kinds (number, pointer into a region, code address, return address) and pentagon ranges, per-region
//! interval taint maps for memory. Exec types: `infer` builds them and `judge::check_cert` reads them; their views
//! (`AbsSt`, `RegT`) are what the judgement's specs (`taint_ops`, `judge_post`) read and build.
use crate::isa::{Gpr, Opnd, Width};
use crate::rel::{NumRel, NumRelS};
use vstd::prelude::*;

verus! {

/// A region an address may point into: root view `k`, the stack (offsets from the root's entry `rsp`), or the
/// image (offsets from the load base); or `Len(k)`, no memory: a value `len_k + o` (mod 2^64) is the "pointer" at
/// offset `o` of it, so a length and every constant moved off it keep their relation to it (DOM-LEN).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Region { View(u64), Stack, Image, Len(u64) }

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

/// Memory taint of a region: offset intervals `[lo, hi)` with their taint (`true` secret). An interval marked
/// public claims its bytes (those inside the region) agree between the two runs; a secret one claims nothing, and an
/// offset no public interval covers is secret. Intervals may overlap and need not be sorted.
pub struct RegionTaint { pub region: Region, pub ivs: Vec<(i128, i128, bool)> }

/// What set the flags, while neither they nor the registers named (nor, for `Slot` and `SlotImm`, memory) have changed since:
/// `cmp a, b` (`b` a register or an immediate) or `test a, a` at width `w`; `Res`: an ALU, INC, DEC or NEG result
/// now in `a` (ZF is `a == 0` at width `w`); `Slot`: a 64-bit `cmp a, [o]` (`swap`: `cmp [o], a`) against the
/// 8-byte stack slot at offset `o` (§15.2 N1); `Car`: a 64-bit `add a, b` (`sub`: `sub a, b`), `b` a register or an
/// immediate, the result now in `a`: ZF as `Res`, CF the carry (C1, SDM ADD, SUB: `a < b` after `add`, `a + b >= 2^64`
/// after `sub`, on the current values); `SlotImm`: a 64-bit `cmp [o], k` of the 8-byte stack slot at offset `o`
/// with an immediate, which refines a view's length the slot holds. A `jcc`, `cmovcc` or `setcc` on those flags refines the named ranges.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum CmpFact { Cmp { w: Width, a: Gpr, b: Opnd }, Test { w: Width, a: Gpr }, Res { w: Width, a: Gpr }, Slot { a: Gpr, o: i128, swap: bool },
    Car { a: Gpr, b: Opnd, sub: bool }, SlotImm { o: i128, k: i64 } }

/// The abstract state at one pc: 16 GPRs, 6 flags (cf pf af zf sf of), 16 XMM registers' lane masks (bit `k` is
/// byte `k`), the region maps, the stack slots (an 8-byte value at a stack offset, with its kind and range: spilled
/// pointers and return addresses), the flags' origin, the call depth (bookkeeping for `infer`, unread by the
/// judgement), a range `[lo, hi]` for each view's length (`lens[k]`; DOM-LEN), and the linear facts and congruences
/// (`rel`; NUM, `rel.rs`). The `rsp` offset from the root's
/// entry is `gpr[4]`'s range.
pub struct AbsState {
    pub gpr: Vec<AbsVal>,
    pub flags: Vec<FlagT>,
    pub xmm: Vec<u16>,
    pub mem: Vec<RegionTaint>,
    pub stk: Vec<(i128, AbsVal)>,
    pub cmp: Option<CmpFact>,
    pub depth: u64,
    pub lens: Vec<(i128, i128)>,
    pub rel: NumRel,
}

/// `RegionTaint`'s view.
pub struct RegT { pub region: Region, pub ivs: Seq<(i128, i128, bool)> }

/// `AbsState`'s view: the state the judgement's specs read and build.
pub struct AbsSt {
    pub gpr: Seq<AbsVal>,
    pub flags: Seq<FlagT>,
    pub xmm: Seq<u16>,
    pub mem: Seq<RegT>,
    pub stk: Seq<(i128, AbsVal)>,
    pub cmp: Option<CmpFact>,
    pub depth: u64,
    pub lens: Seq<(i128, i128)>,
    pub rel: NumRelS,
}

impl View for RegionTaint {
    type V = RegT;

    open spec fn view(&self) -> RegT { RegT { region: self.region, ivs: self.ivs@ } }
}

impl View for AbsState {
    type V = AbsSt;

    open spec fn view(&self) -> AbsSt {
        AbsSt { gpr: self.gpr@, flags: self.flags@, xmm: self.xmm@, mem: self.mem@.map_values(|t: RegionTaint| t@),
            stk: self.stk@, cmp: self.cmp, depth: self.depth, lens: self.lens@, rel: self.rel@ }
    }
}

/// A certificate: the abstract state at each reachable pc (image offsets), sorted by pc, plus the stack depth the
/// root needs (the `d` of its report line), and the gdom part (§16.2; none when `g` is empty).
pub struct Cert { pub at: Vec<(u64, AbsState)>, pub depth: u64, pub g: Vec<crate::gdom::GEnt>, pub g0: Option<crate::gdom::EdgeWit> }

} // verus!
