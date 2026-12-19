//! The abstract domain's operations (docs/design/ct-asm.md §6.1-6.2, CTASM-R5, R6): byte-lane masks, ranges, memory
//! claims, the order `le` a certificate is checked against, and `join` for `infer`.
//!
//! What a value means (the concretization `judge::theorem_cert_ct` proves against; two runs at one load base `b`,
//! entry `rsp0`, return address `ret`, view bases `p_k` and lengths `n_k`, all equal between the runs):
//! - lane `k` public: byte `k` of the value agrees between the runs;
//! - `Num` with `[lo, hi]` and `lt = (ViewLen(k), c)`: in each run, `lo <= v <= hi` (the unsigned value) and
//!   `v < n_k + c`;
//! - `Ptr(r)`: in each run, some `off` in `[lo, hi]` (with `off < n_k + c` under `lt`) has `v == (base_r + off) mod
//!   2^64`, `base_r` being `p_k`, `rsp0` or `b`;
//! - `Code(a)`: `v == (b + a) mod 2^64`; `RetAddr(0)`: `v == ret` (no other depth is ever produced);
//! - flag `Pub`: defined and equal; `Sec`: defined in each run; `Undef`: nothing;
//! - a public interval of region `r`: its bytes inside `r` (a view's `[0, n_k)`, the stack's `[-d, 8 + 8 *
//!   stack_args)`) agree; the image is never written and agrees everywhere (`seed::pub_eq`);
//! - a stack slot `(o, v)`: the 8 bytes at `rsp0 + o` hold a value `v` describes;
//! - a `CmpFact`: the flags are those of that `cmp` or `test` on the named registers' current values.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::{rel_le, rel_le_cert, rel_meet};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn two64() -> int { 0x1_0000_0000_0000_0000 }

pub open spec fn i128_min() -> int { -0x8000_0000_0000_0000_0000_0000_0000_0000 }

pub open spec fn i128_max() -> int { 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff }

// ---- lane masks ----

/// Lane `k` (0..8) of a GPR mask, or (0..16) of an XMM mask, is secret.
pub open spec fn bit8(m: u8, k: int) -> bool { (m >> (k as u8)) & 1u8 == 1u8 }

pub open spec fn bit16(m: u16, k: int) -> bool { (m >> (k as u16)) & 1u16 == 1u16 }

pub open spec fn on8(b: bool, k: u8) -> u8 { if b { 1u8 << k } else { 0u8 } }

pub open spec fn on16(b: bool, k: u16) -> u16 { if b { 1u16 << k } else { 0u16 } }

/// The 8-lane mask whose lane `k` is `f(k)`.
pub open spec fn mk8(f: spec_fn(int) -> bool) -> u8 {
    on8(f(0), 0) | on8(f(1), 1) | on8(f(2), 2) | on8(f(3), 3) | on8(f(4), 4) | on8(f(5), 5) | on8(f(6), 6) | on8(f(7), 7)
}

/// The 16-lane mask whose lane `k` is `f(k)`.
pub open spec fn mk16(f: spec_fn(int) -> bool) -> u16 {
    on16(f(0), 0) | on16(f(1), 1) | on16(f(2), 2) | on16(f(3), 3) | on16(f(4), 4) | on16(f(5), 5) | on16(f(6), 6)
        | on16(f(7), 7) | on16(f(8), 8) | on16(f(9), 9) | on16(f(10), 10) | on16(f(11), 11) | on16(f(12), 12)
        | on16(f(13), 13) | on16(f(14), 14) | on16(f(15), 15)
}

/// The lanes of a `w`-wide value.
pub open spec fn wmask(w: Width) -> u8 {
    match w { Width::W1 => 0x01u8, Width::W2 => 0x03u8, Width::W4 => 0x0fu8, _ => 0xffu8 }
}

/// The low `n` lanes (`n <= 8`).
pub open spec fn low8(n: nat) -> u8 { mk8(|k: int| k < n) }

pub open spec fn low16(n: nat) -> u16 { mk16(|k: int| k < n) }

/// Lane `k` set if some lane at or below it is (a carry or a left shift moves data up).
pub open spec fn pfx8(m: u8) -> u8 {
    m | (m << 1u8) | (m << 2u8) | (m << 3u8) | (m << 4u8) | (m << 5u8) | (m << 6u8) | (m << 7u8)
}

/// Lane `k` set if some lane at or above it is (a right shift moves data down).
pub open spec fn sfx8(m: u8) -> u8 {
    m | (m >> 1u8) | (m >> 2u8) | (m >> 3u8) | (m >> 4u8) | (m >> 5u8) | (m >> 6u8) | (m >> 7u8)
}

// ---- ranges ----

/// `[lo, hi]` with `lt`, or the whole i128 span (with no bound) if either end leaves it: a pointer's offset is only
/// meaningful modulo 2^64, so the whole span claims nothing.
pub open spec fn rng(lo: int, hi: int, lt: Option<(Sym, i64)>) -> Range {
    if i128_min() <= lo && hi <= i128_max() {
        Range { lo: lo as i128, hi: hi as i128, lt }
    } else {
        Range { lo: i128_min() as i128, hi: i128_max() as i128, lt: None }
    }
}

/// The bound `x < sym + c` moved by `d`, if it still fits.
pub open spec fn lt_add(lt: Option<(Sym, i64)>, d: int) -> Option<(Sym, i64)> {
    match lt {
        Some((s, c)) => if i64::MIN <= c + d <= i64::MAX { Some((s, (c + d) as i64)) } else { None },
        None => None,
    }
}

/// Every `w`-wide value.
pub open spec fn full_w(w: Width) -> Range { Range { lo: 0, hi: (wmod(w) - 1) as i128, lt: None } }

/// `[lo, hi]` if it holds only `w`-wide values (so no operation producing it wrapped), else every one.
pub open spec fn num_w(w: Width, lo: int, hi: int, lt: Option<(Sym, i64)>) -> Range {
    if 0 <= lo && hi < wmod(w) { Range { lo: lo as i128, hi: hi as i128, lt } } else { full_w(w) }
}

pub open spec fn exact(r: Range) -> bool { r.lo == r.hi }

/// A 64-bit number's signed window (§15.2 N2): `[lo, hi]` kept as it is inside `(-2^64, 2^64)`; one that leaves it
/// moves by 2^64 back inside (its bound dropped: the representative changed), and every value if it cannot. Opaque:
/// `sound_val::lemma_win8` is what reads it.
#[verifier::opaque]
pub open spec fn win8(lo: int, hi: int, lt: Option<(Sym, i64)>) -> Range {
    let (l, h, t) = if hi >= two64() { (lo - two64(), hi - two64(), None) } else if lo <= -two64() { (lo + two64(), hi + two64(), None) }
        else { (lo, hi, lt) };
    if -two64() < l && h < two64() && h - l < two64() { Range { lo: l as i128, hi: h as i128, lt: t } } else { full_w(Width::W8) }
}

/// `win8` for an unsigned number moved by a constant (`u`): a window that then crosses zero is the full unsigned
/// window instead, so the result reads as the machine value. Its carry is undecided there, and C1 `Car`
/// (`gdom_prem::p_car`, which needs an unsigned window) decides it (docs/rca/2026-12-18-ctasm-car-imm-vacuous.md).
pub open spec fn win8u(u: bool, lo: int, hi: int, lt: Option<(Sym, i64)>) -> Range {
    let r = win8(lo, hi, lt);
    if u && r.lo < 0 && 0 <= r.hi { full_w(Width::W8) } else { r }
}

/// A number range as a signed delta of width `w`: when every value is at or above half the modulus, the value
/// minus the modulus (`add rsp, -8` reads `2^64 - 8`, which moves a pointer by `-8`).
pub open spec fn sdelta(w: Width, r: Range) -> (int, int) {
    if r.lo >= wmod(w) / 2 && r.hi < wmod(w) { (r.lo - wmod(w), r.hi - wmod(w)) } else { (r.lo as int, r.hi as int) }
}

pub open spec fn num(sec: u8, r: Range) -> AbsVal { AbsVal { sec, kind: Kind::Num, range: r } }

/// A public `w`-wide constant (`v < wmod(w)`).
pub open spec fn cst(w: Width, v: int) -> AbsVal { num(0, num_w(w, v, v, None)) }

/// The 64-bit value with every lane secret and no range.
pub open spec fn top8() -> AbsVal { num(0xff, full_w(Width::W8)) }

/// A public pointer at exact offset `o` into `r`.
pub open spec fn ptr_at(r: Region, o: int) -> AbsVal { AbsVal { sec: 0, kind: Kind::Ptr(r), range: rng(o, o, None) } }

/// Is `v` a number whose `w`-wide reading is itself (so a `w`-wide compare is on `v`)?
pub open spec fn fits(w: Width, v: AbsVal) -> bool { v.kind is Num && 0 <= v.range.lo && w != Width::W16 && (w == Width::W8 || v.range.hi < wmod(w)) }

/// The `w`-wide reading of a 64-bit value (`v mod 2^(8w)`): a narrower reading of a pointer is a number.
pub open spec fn trunc(w: Width, v: AbsVal) -> AbsVal {
    if w == Width::W8 {
        v
    } else {
        num(v.sec & wmask(w), if v.kind is Num && 0 <= v.range.lo && v.range.hi < wmod(w) { v.range } else { full_w(w) })
    }
}

// ---- memory claims ----

/// Offset `o` of region `r` is covered by a public interval.
pub open spec fn pub_at(a: AbsSt, r: Region, o: int) -> bool {
    exists|i: int, j: int| #![trigger a.mem[i].ivs[j]]
        0 <= i < a.mem.len() && a.mem[i].region == r && 0 <= j < a.mem[i].ivs.len() && !a.mem[i].ivs[j].2
            && a.mem[i].ivs[j].0 <= o < a.mem[i].ivs[j].1
}

/// Every offset of `[l, h]` in `r` is public (the image always is).
pub open spec fn all_pub(a: AbsSt, r: Region, l: int, h: int) -> bool {
    r is Image || forall|o: int| l <= o <= h ==> #[trigger] pub_at(a, r, o)
}

/// `ivs` with `[l, h)` cut out of every interval (each gives a piece below and a piece above, maybe empty).
pub open spec fn cut_ivs(ivs: Seq<(i128, i128, bool)>, l: i128, h: i128) -> Seq<(i128, i128, bool)> {
    Seq::new(2 * ivs.len(), |k: int| {
        let (lo, hi, s) = ivs[k / 2];
        if k % 2 == 0 { (lo, if hi < l { hi } else { l }, s) } else { (if lo > h { lo } else { h }, hi, s) }
    })
}

/// The claims of region `r` with `[l, h)` cut out.
pub open spec fn cut_region(mem: Seq<RegT>, r: Region, l: i128, h: i128) -> Seq<RegT> {
    mem.map_values(|t: RegT| if t.region == r { RegT { region: r, ivs: cut_ivs(t.ivs, l, h) } } else { t })
}

/// The value of the last slot at stack offset `o`.
pub open spec fn slot_at(stk: Seq<(i128, AbsVal)>, o: int) -> Option<AbsVal>
    decreases stk.len(),
{
    if stk.len() == 0 {
        None
    } else if stk.last().0 == o {
        Some(stk.last().1)
    } else {
        slot_at(stk.drop_last(), o)
    }
}

// ---- the order ----

pub open spec fn wf(a: AbsSt) -> bool { a.gpr.len() == 16 && a.flags.len() == 6 && a.xmm.len() == 16 }

/// `a`'s secret lanes are among `b`'s.
pub open spec fn le_sec8(a: u8, b: u8) -> bool { a & !b == 0u8 }

pub open spec fn le_sec16(a: u16, b: u16) -> bool { a & !b == 0u16 }

pub open spec fn le_range(a: Range, b: Range) -> bool {
    &&& b.lo <= a.lo && a.hi <= b.hi
    &&& match b.lt { None => true, Some((s, c)) => a.lt matches Some((s2, c2)) && s2 == s && c2 <= c }
}

/// `v` is `a`'s value with every claim of `b` implied: no more public lanes, the same kind with a wider range (a
/// range bounds numbers and pointers only), or any value widened to a number with no range.
pub open spec fn le_val(a: AbsVal, b: AbsVal) -> bool {
    &&& le_sec8(a.sec, b.sec)
    &&& (a.kind == b.kind && ((a.kind is Num || a.kind is Ptr) ==> le_range(a.range, b.range)))
        || (b.kind is Num && b.range.lo <= 0 && b.range.hi >= two64() - 1 && b.range.lt is None)
}

/// `Pub <= Sec <= Undef`.
pub open spec fn le_flag(a: FlagT, b: FlagT) -> bool { a == b || b is Undef || (a is Pub && b is Sec) }

/// Some slot of `a` at `o` is below `v`.
pub open spec fn stk_slot_ok(a: AbsSt, o: i128, v: AbsVal) -> bool {
    exists|i: int| #![trigger a.stk[i]] 0 <= i < a.stk.len() && a.stk[i].0 == o && le_val(a.stk[i].1, v)
}

/// Each slot of `b` is covered by a slot of `a` at its offset (the call is the trigger, so a proof of it has a
/// ground term to start from).
pub open spec fn stk_below(a: AbsSt, b: AbsSt) -> bool {
    forall|j: int| 0 <= j < b.stk.len() ==> #[trigger] stk_slot_ok(a, b.stk[j].0, b.stk[j].1)
}

/// Each length range of `b` contains `a`'s (one range per view in both).
pub open spec fn le_lens(a: Seq<(i128, i128)>, b: Seq<(i128, i128)>) -> bool {
    a.len() == b.len() && forall|k: int| 0 <= k < a.len() ==> b[k].0 <= (#[trigger] a[k]).0 && a[k].1 <= b[k].1
}

/// The order of §6.2 item 4 but `rel`: each register, flag, lane, memory claim, stack slot and length range of `b`
/// holds wherever `a`'s do.
pub open spec fn le_base(a: AbsSt, b: AbsSt) -> bool {
    &&& wf(a) && wf(b) && le_lens(a.lens, b.lens)
    &&& forall|k: int| 0 <= k < 16 ==> le_val(#[trigger] a.gpr[k], b.gpr[k])
    &&& forall|k: int| 0 <= k < 6 ==> le_flag(#[trigger] a.flags[k], b.flags[k])
    &&& forall|k: int| 0 <= k < 16 ==> le_sec16(#[trigger] a.xmm[k], b.xmm[k])
    &&& forall|r: Region, o: int| #[trigger] pub_at(b, r, o) ==> pub_at(a, r, o)
    &&& stk_below(a, b)
    &&& b.cmp is None || b.cmp == a.cmp
}

/// The order (infer's): `le_base` and each fact and congruence of `b` one of `a`'s (`rel_ops::rel_le`).
pub open spec fn le(a: AbsSt, b: AbsSt) -> bool { le_base(a, b) && rel_le(a, b) }

/// The certificate's order (`judge::covered`) on `a` with the facts `r` in place of `a.rel` (a successor's,
/// `rel::rel_post`): `le_base` and each fact of `b` one combination of two of `r`'s (`rel_ops::rel_le_cert`, §15.3).
pub open spec fn le_cert(a: AbsSt, r: crate::rel::NumRelS, b: AbsSt) -> bool { le_base(a, b) && rel_le_cert(a, r, b) }

// ---- join (infer's merge; the judgement never reads it) ----

pub open spec fn join_range(a: Range, b: Range) -> Range {
    Range {
        lo: if a.lo < b.lo { a.lo } else { b.lo },
        hi: if a.hi > b.hi { a.hi } else { b.hi },
        lt: match (a.lt, b.lt) {
            (Some((s, c)), Some((s2, c2))) => if s == s2 { Some((s, if c > c2 { c } else { c2 })) } else { None },
            _ => None,
        },
    }
}

pub open spec fn join_val(a: AbsVal, b: AbsVal) -> AbsVal {
    if a.kind == b.kind {
        AbsVal { sec: a.sec | b.sec, kind: a.kind, range: join_range(a.range, b.range) }
    } else {
        num(a.sec | b.sec, full_w(Width::W8))
    }
}

pub open spec fn join_flag(a: FlagT, b: FlagT) -> FlagT {
    if a is Undef || b is Undef { FlagT::Undef } else if a is Sec || b is Sec { FlagT::Sec } else { FlagT::Pub }
}

/// The least upper bound up to memory: each register, flag and lane joined; the public intervals both states hold
/// (pairwise intersections); the slots at offsets both hold.
pub open spec fn join(a: AbsSt, b: AbsSt) -> AbsSt {
    let gpr = Seq::new(16, |k: int| join_val(a.gpr[k], b.gpr[k]));
    let stk = a.stk.filter(|x: (i128, AbsVal)| slot_at(b.stk, x.0 as int) is Some).map_values(|x: (i128, AbsVal)|
        (x.0, join_val(x.1, slot_at(b.stk, x.0 as int)->Some_0)));
    AbsSt {
        gpr,
        flags: Seq::new(6, |k: int| join_flag(a.flags[k], b.flags[k])),
        xmm: Seq::new(16, |k: int| a.xmm[k] | b.xmm[k]),
        mem: a.mem.map_values(|t: RegT| RegT { region: t.region, ivs: t.ivs.map_values(|x: (i128, i128, bool)|
            (x.0, x.1, x.2 || !all_pub(b, t.region, x.0 as int, x.1 - 1))) }),
        stk,
        cmp: if a.cmp == b.cmp { a.cmp } else { None },
        depth: a.depth,
        lens: join_lens(a.lens, b.lens, false),
        rel: rel_meet(a, b, gpr, stk),
    }
}

/// The length ranges' hulls, view by view; widened, an end that moved jumps to `0` or `2^64` (a length is in
/// `[0, 2^64)`), so a chain of states is finite. Unequal counts keep `a`'s (no `le` holds then).
pub open spec fn join_lens(a: Seq<(i128, i128)>, b: Seq<(i128, i128)>, wide: bool) -> Seq<(i128, i128)> {
    if a.len() != b.len() {
        a
    } else {
        Seq::new(a.len(), |k: int| (
            if b[k].0 < a[k].0 { if wide && 0 < b[k].0 { 0i128 } else { b[k].0 } } else { a[k].0 },
            if b[k].1 > a[k].1 { if wide && two64() - 1 > b[k].1 { (two64() - 1) as i128 } else { b[k].1 } } else { a[k].1 },
        ))
    }
}


// ---- widen (infer's loop head: a bound that moved jumps to the extreme, so a chain of states is finite) ----

/// `a` joined with `b`, except a bound of `b` outside `a`'s jumps to the extreme of the kind (a number's unsigned
/// span, a pointer's i128 span), and the `lt` bound stays only if `b` implies it.
pub open spec fn widen_range(k: Kind, a: Range, b: Range) -> Range {
    let mn: i128 = if k is Num { 0 } else { i128_min() as i128 };
    let mx: i128 = if k is Num { (two64() - 1) as i128 } else { i128_max() as i128 };
    Range {
        lo: if b.lo < a.lo { if mn < b.lo { mn } else { b.lo } } else { a.lo },
        hi: if b.hi > a.hi { if mx > b.hi { mx } else { b.hi } } else { a.hi },
        lt: match (a.lt, b.lt) {
            (Some((s, c)), Some((s2, c2))) => if s == s2 && c2 <= c { a.lt } else { None },
            _ => None,
        },
    }
}

pub open spec fn widen_val(a: AbsVal, b: AbsVal) -> AbsVal {
    if a.kind == b.kind {
        AbsVal { sec: a.sec | b.sec, kind: a.kind, range: widen_range(a.kind, a.range, b.range) }
    } else {
        num(a.sec | b.sec, full_w(Width::W8))
    }
}

/// `join` with the registers' and slots' ranges widened.
pub open spec fn widen(a: AbsSt, b: AbsSt) -> AbsSt {
    let gpr = Seq::new(16, |k: int| widen_val(a.gpr[k], b.gpr[k]));
    let stk = a.stk.filter(|x: (i128, AbsVal)| slot_at(b.stk, x.0 as int) is Some).map_values(|x: (i128, AbsVal)|
        (x.0, widen_val(x.1, slot_at(b.stk, x.0 as int)->Some_0)));
    AbsSt { gpr, stk, lens: join_lens(a.lens, b.lens, true), rel: rel_meet(a, b, gpr, stk), ..join(a, b) }
}

/// `join_val` or `widen_val`.
pub open spec fn jv(wide: bool, a: AbsVal, b: AbsVal) -> AbsVal { if wide { widen_val(a, b) } else { join_val(a, b) } }

// ---- exec: the order, join and widen over `AbsState` ----


// exec equality by match (derived `==` has no spec link in Verus)
pub fn eq_sym(a: Sym, b: Sym) -> (r: bool) ensures r == (a == b) { match (a, b) { (Sym::ViewLen(x), Sym::ViewLen(y)) => x == y } }

pub fn eq_region(a: Region, b: Region) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Region::View(x), Region::View(y)) => x == y,
        (Region::Stack, Region::Stack) => true,
        (Region::Image, Region::Image) => true,
        (Region::Len(x), Region::Len(y)) => x == y,
        _ => false,
    }
}

pub fn eq_kind(a: Kind, b: Kind) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Kind::Num, Kind::Num) => true,
        (Kind::Ptr(x), Kind::Ptr(y)) => eq_region(x, y),
        (Kind::Code(x), Kind::Code(y)) => x == y,
        (Kind::RetAddr(x), Kind::RetAddr(y)) => x == y,
        _ => false,
    }
}

pub fn eq_flag(a: FlagT, b: FlagT) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) { (FlagT::Pub, FlagT::Pub) => true, (FlagT::Sec, FlagT::Sec) => true, (FlagT::Undef, FlagT::Undef) => true, _ => false }
}

pub fn gi(g: Gpr) -> (r: u8)
    ensures r == gpr_index(g),
{
    match g {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
        Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
        Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

pub fn eq_gpr(a: Gpr, b: Gpr) -> (r: bool) ensures r == (a == b) { gi(a) == gi(b) }

pub fn eq_opt_gpr(a: Option<Gpr>, b: Option<Gpr>) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) { (None, None) => true, (Some(x), Some(y)) => eq_gpr(x, y), _ => false }
}

pub fn eq_width(a: Width, b: Width) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Width::W1, Width::W1) => true, (Width::W2, Width::W2) => true, (Width::W4, Width::W4) => true,
        (Width::W8, Width::W8) => true, (Width::W16, Width::W16) => true,
        _ => false,
    }
}

pub fn eq_opnd(a: Opnd, b: Opnd) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Opnd::Reg(x), Opnd::Reg(y)) => eq_gpr(x, y),
        (Opnd::Mem(x), Opnd::Mem(y)) => eq_opt_gpr(x.base, y.base) && eq_opt_gpr(x.index, y.index) && x.scale == y.scale
            && x.disp == y.disp && x.rip == y.rip,
        (Opnd::Imm(x), Opnd::Imm(y)) => x == y,
        (Opnd::Xmm(x), Opnd::Xmm(y)) => x == y,
        (Opnd::RegH(x), Opnd::RegH(y)) => eq_gpr(x, y),
        _ => false,
    }
}

pub fn eq_cmp(a: Option<CmpFact>, b: Option<CmpFact>) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (None, None) => true,
        (Some(CmpFact::Cmp { w: w1, a: a1, b: b1 }), Some(CmpFact::Cmp { w: w2, a: a2, b: b2 })) =>
            eq_width(w1, w2) && eq_gpr(a1, a2) && eq_opnd(b1, b2),
        (Some(CmpFact::Test { w: w1, a: a1 }), Some(CmpFact::Test { w: w2, a: a2 })) => eq_width(w1, w2) && eq_gpr(a1, a2),
        (Some(CmpFact::Res { w: w1, a: a1 }), Some(CmpFact::Res { w: w2, a: a2 })) => eq_width(w1, w2) && eq_gpr(a1, a2),
        (Some(CmpFact::Slot { a: a1, o: o1, swap: x1 }), Some(CmpFact::Slot { a: a2, o: o2, swap: x2 })) =>
            eq_gpr(a1, a2) && o1 == o2 && x1 == x2,
        (Some(CmpFact::Car { a: a1, b: b1, sub: x1 }), Some(CmpFact::Car { a: a2, b: b2, sub: x2 })) =>
            eq_gpr(a1, a2) && eq_opnd(b1, b2) && x1 == x2,
        (Some(CmpFact::TestK { w: w1, a: a1, k: k1 }), Some(CmpFact::TestK { w: w2, a: a2, k: k2 })) =>
            eq_width(w1, w2) && eq_gpr(a1, a2) && k1 == k2,
        _ => false,
    }
}


pub broadcast proof fn lemma_view_mem(a: &AbsState, i: int)
    requires 0 <= i < a.mem@.len(),
    ensures #[trigger] a@.mem[i] == a.mem@[i]@,
{}

pub broadcast proof fn lemma_view_mem_len(a: &AbsState)
    ensures #[trigger] a@.mem.len() == a.mem@.len(),
{}

pub fn clone_vec<T: Copy>(v: &Vec<T>) -> (r: Vec<T>)
    ensures r@ == v@,
{
    let mut r: Vec<T> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant i <= v.len(), r@ == v@.take(i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
        proof { assert(v@.take(i as int) =~= v@.take(i as int - 1).push(v@[i as int - 1])); }
    }
    proof { assert(v@.take(i as int) =~= v@); }
    r
}

pub fn clone_state(a: &crate::taint::AbsState) -> (r: crate::taint::AbsState)
    ensures r@ == a@,
{
    let mut mem: Vec<RegionTaint> = Vec::new();
    let mut i = 0;
    while i < a.mem.len()
        invariant i <= a.mem.len(), mem@.len() == i, forall|k: int| 0 <= k < i ==> (#[trigger] mem@[k])@ == a.mem@[k]@,
        decreases a.mem.len() - i,
    {
        let ivs = clone_vec(&a.mem[i].ivs);
        mem.push(RegionTaint { region: a.mem[i].region, ivs });
        i += 1;
    }
    let r = AbsState { gpr: clone_vec(&a.gpr), flags: clone_vec(&a.flags), xmm: clone_vec(&a.xmm), mem, stk: clone_vec(&a.stk),
        cmp: a.cmp, depth: a.depth, lens: clone_vec(&a.lens),
        rel: crate::rel::NumRel { facts: clone_vec(&a.rel.facts), cong: clone_vec(&a.rel.cong) } };
    proof { assert(r@.mem =~= a@.mem); }
    r
}

pub fn le_range_x(a: Range, b: Range) -> (r: bool)
    ensures r == le_range(a, b),
{
    if !(b.lo <= a.lo && a.hi <= b.hi) {
        return false;
    }
    match b.lt {
        None => true,
        Some((s, c)) => match a.lt { Some((s2, c2)) => eq_sym(s2, s) && c2 <= c, None => false },
    }
}

pub fn le_val_x(a: AbsVal, b: AbsVal) -> (r: bool)
    ensures r == le_val(a, b),
{
    if a.sec & !b.sec != 0 {
        return false;
    }
    let same = eq_kind(a.kind, b.kind);
    let rng_ok = match a.kind { Kind::Num | Kind::Ptr(_) => le_range_x(a.range, b.range), _ => true };
    if same && rng_ok {
        return true;
    }
    match b.kind { Kind::Num => b.range.lo <= 0 && b.range.hi >= 0xffff_ffff_ffff_ffffi128 && b.range.lt.is_none(), _ => false }
}

pub fn le_flag_x(a: FlagT, b: FlagT) -> (r: bool)
    ensures r == le_flag(a, b),
{
    eq_flag(a, b) || matches!(b, FlagT::Undef) || (matches!(a, FlagT::Pub) && matches!(b, FlagT::Sec))
}

/// The public interval of `a` for region `r` that holds `o`, as its end.
pub fn find_pub(a: &AbsState, r: Region, o: i128) -> (res: Option<i128>)
    ensures
        match res {
            Some(h) => h > o && exists|i: int, j: int| #![trigger a@.mem[i].ivs[j]]
                0 <= i < a@.mem.len() && a@.mem[i].region == r && 0 <= j < a@.mem[i].ivs.len() && !a@.mem[i].ivs[j].2
                    && a@.mem[i].ivs[j].0 <= o < a@.mem[i].ivs[j].1 && a@.mem[i].ivs[j].1 == h,
            None => !pub_at(a@, r, o as int),
        },
{
    proof { broadcast use lemma_view_mem, lemma_view_mem_len; }
    let mut i = 0;
    while i < a.mem.len()
        invariant
            i <= a.mem.len(),
            forall|i2: int, j: int| #![trigger a@.mem[i2].ivs[j]]
                0 <= i2 < i && i2 < a@.mem.len() && a@.mem[i2].region == r && 0 <= j < a@.mem[i2].ivs.len()
                    ==> !(!a@.mem[i2].ivs[j].2 && a@.mem[i2].ivs[j].0 <= o < a@.mem[i2].ivs[j].1),
        decreases a.mem.len() - i,
    {
        proof { assert(a@.mem[i as int] == a.mem@[i as int]@); }
        if eq_region(a.mem[i].region, r) {
            let mut j = 0;
            while j < a.mem[i].ivs.len()
                invariant
                    i < a.mem.len(), j <= a.mem[i as int].ivs.len(), a.mem@[i as int].region == r,
                    a@.mem[i as int] == a.mem@[i as int]@, a@.mem.len() == a.mem@.len(),
                    forall|i2: int, j2: int| #![trigger a@.mem[i2].ivs[j2]]
                        0 <= i2 < i && i2 < a@.mem.len() && a@.mem[i2].region == r && 0 <= j2 < a@.mem[i2].ivs.len()
                            ==> !(!a@.mem[i2].ivs[j2].2 && a@.mem[i2].ivs[j2].0 <= o < a@.mem[i2].ivs[j2].1),
                    forall|j2: int| #![trigger a@.mem[i as int].ivs[j2]]
                        0 <= j2 < j ==> !(!a@.mem[i as int].ivs[j2].2 && a@.mem[i as int].ivs[j2].0 <= o < a@.mem[i as int].ivs[j2].1),
                decreases a.mem[i as int].ivs.len() - j,
            {
                let (lo, hi, sec) = a.mem[i].ivs[j];
                proof { assert(a@.mem[i as int].ivs[j as int] == a.mem@[i as int].ivs@[j as int]); }
                if !sec && lo <= o && o < hi {
                    proof {
                        let (ii, jj) = (i as int, j as int);
                        assert(0 <= ii < a@.mem.len());
                        assert(a@.mem[ii].region == r);
                        assert(0 <= jj < a@.mem[ii].ivs.len());
                        assert(!a@.mem[ii].ivs[jj].2);
                        assert(a@.mem[ii].ivs[jj].0 <= o < a@.mem[ii].ivs[jj].1);
                        assert(a@.mem[ii].ivs[jj].1 == hi);
                    }
                    return Some(hi);
                }
                j += 1;
            }
        }
        i += 1;
    }
    None
}

/// Every offset of `[l, h)` in `r` is public in `a`.
pub fn covers_x(a: &AbsState, r: Region, l: i128, h: i128) -> (res: bool)
    ensures res == forall|o: int| l <= o < h ==> #[trigger] pub_at(a@, r, o),
{
    proof { broadcast use lemma_view_mem, lemma_view_mem_len; }
    let mut cur = l;
    while cur < h
        invariant l <= cur, forall|o: int| l <= o < cur ==> #[trigger] pub_at(a@, r, o),
        decreases if cur < h { h as int - cur as int } else { 0int },
    {
        match find_pub(a, r, cur) {
            None => return false,
            Some(nh) => {
                assert(nh > cur);
                proof {
                    let (i, j) = choose|i: int, j: int| #![trigger a@.mem[i].ivs[j]]
                        0 <= i < a@.mem.len() && a@.mem[i].region == r && 0 <= j < a@.mem[i].ivs.len() && !a@.mem[i].ivs[j].2
                            && a@.mem[i].ivs[j].0 <= cur < a@.mem[i].ivs[j].1 && a@.mem[i].ivs[j].1 == nh;
                    assert forall|o: int| l <= o < nh implies #[trigger] pub_at(a@, r, o) by {
                        if o >= cur { assert(a@.mem[i].ivs[j].0 <= o < a@.mem[i].ivs[j].1); }
                    }
                }
                cur = nh;
            }
        }
    }
    true
}

pub fn pub_le_x(a: &AbsState, b: &AbsState) -> (r: bool)
    ensures r == forall|rg: Region, o: int| #[trigger] pub_at(b@, rg, o) ==> pub_at(a@, rg, o),
{
    proof { broadcast use lemma_view_mem, lemma_view_mem_len; }
    let mut i = 0;
    while i < b.mem.len()
        invariant
            i <= b.mem.len(),
            forall|i2: int, j: int| #![trigger b@.mem[i2].ivs[j]]
                0 <= i2 < i && i2 < b@.mem.len() && 0 <= j < b@.mem[i2].ivs.len() && !b@.mem[i2].ivs[j].2
                    ==> forall|o: int| b@.mem[i2].ivs[j].0 <= o < b@.mem[i2].ivs[j].1 ==> #[trigger] pub_at(a@, b@.mem[i2].region, o),
        decreases b.mem.len() - i,
    {
        let mut j = 0;
        while j < b.mem[i].ivs.len()
            invariant
                i < b.mem.len(), j <= b.mem[i as int].ivs.len(),
                forall|i2: int, j2: int| #![trigger b@.mem[i2].ivs[j2]]
                    0 <= i2 < i && i2 < b@.mem.len() && 0 <= j2 < b@.mem[i2].ivs.len() && !b@.mem[i2].ivs[j2].2
                        ==> forall|o: int| b@.mem[i2].ivs[j2].0 <= o < b@.mem[i2].ivs[j2].1 ==> #[trigger] pub_at(a@, b@.mem[i2].region, o),
                forall|j2: int| #![trigger b@.mem[i as int].ivs[j2]]
                    0 <= j2 < j && !b@.mem[i as int].ivs[j2].2
                        ==> forall|o: int| b@.mem[i as int].ivs[j2].0 <= o < b@.mem[i as int].ivs[j2].1 ==> #[trigger] pub_at(a@, b@.mem[i as int].region, o),
            decreases b.mem[i as int].ivs.len() - j,
        {
            let (lo, hi, sec) = b.mem[i].ivs[j];
            if !sec && !covers_x(a, b.mem[i].region, lo, hi) {
                proof {
                    assert(b@.mem[i as int].ivs[j as int] == (lo, hi, sec));
                    let o = choose|o: int| lo <= o < hi && !pub_at(a@, b@.mem[i as int].region, o);
                    assert(pub_at(b@, b@.mem[i as int].region, o));
                }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

pub fn stk_le_x(a: &AbsState, b: &AbsState) -> (r: bool)
    ensures r == stk_below(a@, b@),
{
    let mut j = 0;
    while j < b.stk.len()
        invariant
            j <= b.stk.len(),
            forall|j2: int| 0 <= j2 < j ==> #[trigger] stk_slot_ok(a@, b@.stk[j2].0, b@.stk[j2].1),
        decreases b.stk.len() - j,
    {
        let mut found = false;
        let mut i = 0;
        let (bo, bv) = b.stk[j];
        while i < a.stk.len()
            invariant
                i <= a.stk.len(), j < b.stk.len(), (bo, bv) == b@.stk[j as int],
                found ==> stk_slot_ok(a@, bo, bv),
                !found ==> forall|i2: int| 0 <= i2 < i ==> !(#[trigger] a@.stk[i2].0 == bo && le_val(a@.stk[i2].1, bv)),
            decreases a.stk.len() - i,
        {
            if !found && a.stk[i].0 == bo && le_val_x(a.stk[i].1, bv) {
                found = true;
                proof { assert(a@.stk[i as int].0 == bo && le_val(a@.stk[i as int].1, bv)); }
            }
            i += 1;
        }
        if !found {
            proof { assert(!stk_slot_ok(a@, bo, bv)); assert(b@.stk[j as int].0 == bo); }
            return false;
        }
        j += 1;
    }
    true
}

/// `le_lens(a, b)`.
pub fn le_lens_x(a: &Vec<(i128, i128)>, b: &Vec<(i128, i128)>) -> (r: bool)
    ensures r == le_lens(a@, b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant k <= a.len(), a.len() == b.len(),
            forall|k2: int| 0 <= k2 < k ==> b@[k2].0 <= (#[trigger] a@[k2]).0 && a@[k2].1 <= b@[k2].1,
        decreases a.len() - k,
    {
        if !(b[k].0 <= a[k].0 && a[k].1 <= b[k].1) { return false; }
        k += 1;
    }
    true
}

/// The joined (or widened) length ranges hold wherever either side's do.
pub proof fn lemma_join_lens(a: Seq<(i128, i128)>, b: Seq<(i128, i128)>, wide: bool)
    requires a.len() == b.len(),
    ensures le_lens(a, join_lens(a, b, wide)), le_lens(b, join_lens(a, b, wide)),
{
}

/// `join_lens(a, b, wide)`.
pub fn join_lens_x(a: &Vec<(i128, i128)>, b: &Vec<(i128, i128)>, wide: bool) -> (r: Vec<(i128, i128)>)
    ensures r@ == join_lens(a@, b@, wide), a@.len() == b@.len() ==> le_lens(a@, r@) && le_lens(b@, r@),
{
    if a.len() != b.len() {
        return clone_vec(a);
    }
    let mut r: Vec<(i128, i128)> = Vec::new();
    let mut k = 0;
    while k < a.len()
        invariant k <= a.len(), a.len() == b.len(), r@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] r@[k2] == (
                if b@[k2].0 < a@[k2].0 { if wide && 0 < b@[k2].0 { 0i128 } else { b@[k2].0 } } else { a@[k2].0 },
                if b@[k2].1 > a@[k2].1 { if wide && 0xffff_ffff_ffff_ffffi128 > b@[k2].1 { 0xffff_ffff_ffff_ffffi128 } else { b@[k2].1 } } else { a@[k2].1 }),
        decreases a.len() - k,
    {
        let lo = if b[k].0 < a[k].0 { if wide && 0 < b[k].0 { 0 } else { b[k].0 } } else { a[k].0 };
        let hi = if b[k].1 > a[k].1 { if wide && 0xffff_ffff_ffff_ffffi128 > b[k].1 { 0xffff_ffff_ffff_ffffi128 } else { b[k].1 } } else { a[k].1 };
        r.push((lo, hi));
        k += 1;
    }
    proof { assert(r@ =~= join_lens(a@, b@, wide)); lemma_join_lens(a@, b@, wide); }
    r
}

/// `le(a, b)`.
pub fn le_x(a: &AbsState, b: &AbsState) -> (r: bool)
    ensures r == le(a@, b@),
{
    le_base_x(a, b) && crate::rel_x::rel_le_x(a, b)
}

/// `le_base(a, b)`.
pub fn le_base_x(a: &AbsState, b: &AbsState) -> (r: bool)
    ensures r == le_base(a@, b@),
{
    if a.gpr.len() != 16 || a.flags.len() != 6 || a.xmm.len() != 16 || b.gpr.len() != 16 || b.flags.len() != 6 || b.xmm.len() != 16 {
        return false;
    }
    let mut k = 0;
    while k < 16
        invariant k <= 16, a.gpr.len() == 16, b.gpr.len() == 16, forall|k2: int| 0 <= k2 < k ==> le_val(#[trigger] a.gpr@[k2], b.gpr@[k2]),
        decreases 16 - k,
    {
        if !le_val_x(a.gpr[k], b.gpr[k]) { return false; }
        k += 1;
    }
    let mut k = 0;
    while k < 6
        invariant k <= 6, a.flags.len() == 6, b.flags.len() == 6, forall|k2: int| 0 <= k2 < k ==> le_flag(#[trigger] a.flags@[k2], b.flags@[k2]),
        decreases 6 - k,
    {
        if !le_flag_x(a.flags[k], b.flags[k]) { return false; }
        k += 1;
    }
    let mut k = 0;
    while k < 16
        invariant k <= 16, a.xmm.len() == 16, b.xmm.len() == 16, forall|k2: int| 0 <= k2 < k ==> le_sec16(#[trigger] a.xmm@[k2], b.xmm@[k2]),
        decreases 16 - k,
    {
        if a.xmm[k] & !b.xmm[k] != 0 { return false; }
        k += 1;
    }
    if !pub_le_x(a, b) || !stk_le_x(a, b) || !le_lens_x(&a.lens, &b.lens) {
        return false;
    }

    match b.cmp { None => true, Some(_) => eq_cmp(b.cmp, a.cmp) }
}

pub fn join_range_x(a: Range, b: Range) -> (r: Range)
    ensures r == join_range(a, b),
{
    let lt = match (a.lt, b.lt) {
        (Some((s, c)), Some((s2, c2))) => if eq_sym(s, s2) { Some((s, if c > c2 { c } else { c2 })) } else { None },
        _ => None,
    };
    Range { lo: if a.lo < b.lo { a.lo } else { b.lo }, hi: if a.hi > b.hi { a.hi } else { b.hi }, lt }
}

pub fn widen_range_x(k: Kind, a: Range, b: Range) -> (r: Range)
    ensures r == widen_range(k, a, b),
{
    let mn: i128 = match k { Kind::Num => 0, _ => -0x8000_0000_0000_0000_0000_0000_0000_0000i128 };
    let mx: i128 = match k { Kind::Num => 0xffff_ffff_ffff_ffffi128, _ => 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffi128 };
    let lt = match (a.lt, b.lt) {
        (Some((s, c)), Some((s2, c2))) => if eq_sym(s, s2) && c2 <= c { a.lt } else { None },
        _ => None,
    };
    Range { lo: if b.lo < a.lo { if mn < b.lo { mn } else { b.lo } } else { a.lo },
        hi: if b.hi > a.hi { if mx > b.hi { mx } else { b.hi } } else { a.hi }, lt }
}

pub fn jv_x(wide: bool, a: AbsVal, b: AbsVal) -> (r: AbsVal)
    ensures r == jv(wide, a, b),
{
    if eq_kind(a.kind, b.kind) {
        let range = if wide { widen_range_x(a.kind, a.range, b.range) } else { join_range_x(a.range, b.range) };
        AbsVal { sec: a.sec | b.sec, kind: a.kind, range }
    } else {
        AbsVal { sec: a.sec | b.sec, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffffi128, lt: None } }
    }
}

pub fn join_flag_x(a: FlagT, b: FlagT) -> (r: FlagT)
    ensures r == join_flag(a, b),
{
    if matches!(a, FlagT::Undef) || matches!(b, FlagT::Undef) { FlagT::Undef } else if matches!(a, FlagT::Sec) || matches!(b, FlagT::Sec) { FlagT::Sec } else { FlagT::Pub }
}

/// `slot_at`.
pub fn slot_at_x(stk: &Vec<(i128, AbsVal)>, o: i128) -> (r: Option<AbsVal>)
    ensures r == slot_at(stk@, o as int),
{
    let mut i = stk.len();
    proof { assert(stk@.take(i as int) =~= stk@); }
    while i > 0
        invariant i <= stk.len(), slot_at(stk@, o as int) == slot_at(stk@.take(i as int), o as int),
        decreases i,
    {
        if stk[i - 1].0 == o {
            proof { assert(stk@.take(i as int).drop_last() =~= stk@.take(i as int - 1)); }
            return Some(stk[i - 1].1);
        }
        proof { assert(stk@.take(i as int).drop_last() =~= stk@.take(i as int - 1)); }
        i -= 1;
    }
    None
}

/// `join(a, b)`, or `widen(a, b)` if `wide`.
pub fn join_x(a: &AbsState, b: &AbsState, wide: bool) -> (r: AbsState)
    requires wf(a@), wf(b@),
    ensures r@ == if wide { widen(a@, b@) } else { join(a@, b@) }, rel_le(a@, r@), rel_le(b@, r@),
{
    proof { broadcast use lemma_view_mem, lemma_view_mem_len; }
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut flags: Vec<FlagT> = Vec::new();
    let mut xmm: Vec<u16> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, a.gpr.len() == 16, b.gpr.len() == 16, gpr@.len() == k, forall|k2: int| 0 <= k2 < k ==> gpr@[k2] == jv(wide, a.gpr@[k2], b.gpr@[k2]),
        decreases 16 - k,
    {
        gpr.push(jv_x(wide, a.gpr[k], b.gpr[k]));
        k += 1;
    }
    let mut k = 0;
    while k < 6
        invariant k <= 6, a.flags.len() == 6, b.flags.len() == 6, flags@.len() == k, forall|k2: int| 0 <= k2 < k ==> flags@[k2] == join_flag(a.flags@[k2], b.flags@[k2]),
        decreases 6 - k,
    {
        flags.push(join_flag_x(a.flags[k], b.flags[k]));
        k += 1;
    }
    let mut k = 0;
    while k < 16
        invariant k <= 16, a.xmm.len() == 16, b.xmm.len() == 16, xmm@.len() == k, forall|k2: int| 0 <= k2 < k ==> xmm@[k2] == a.xmm@[k2] | b.xmm@[k2],
        decreases 16 - k,
    {
        xmm.push(a.xmm[k] | b.xmm[k]);
        k += 1;
    }
    let mut mem: Vec<RegionTaint> = Vec::new();
    let mut i = 0;
    while i < a.mem.len()
        invariant
            i <= a.mem.len(), mem@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] mem@[i2])@ == (RegT { region: a@.mem[i2].region,
                ivs: a@.mem[i2].ivs.map_values(|x: (i128, i128, bool)| (x.0, x.1, x.2 || !all_pub(b@, a@.mem[i2].region, x.0 as int, x.1 - 1))) }),
        decreases a.mem.len() - i,
    {
        let rg = a.mem[i].region;
        let mut ivs: Vec<(i128, i128, bool)> = Vec::new();
        let mut j = 0;
        while j < a.mem[i].ivs.len()
            invariant
                i < a.mem.len(), j <= a.mem[i as int].ivs.len(), rg == a.mem[i as int].region, ivs@.len() == j,
                forall|j2: int| 0 <= j2 < j ==> ivs@[j2] == ((#[trigger] a.mem@[i as int].ivs@[j2]).0, a.mem@[i as int].ivs@[j2].1,
                    a.mem@[i as int].ivs@[j2].2 || !all_pub(b@, rg, a.mem@[i as int].ivs@[j2].0 as int, a.mem@[i as int].ivs@[j2].1 - 1)),
            decreases a.mem[i as int].ivs.len() - j,
        {
            let (lo, hi, sec) = a.mem[i].ivs[j];
            let pubb = match rg { Region::Image => true, _ => covers_x(b, rg, lo, hi) };
            ivs.push((lo, hi, sec || !pubb));
            j += 1;
        }
        proof {
            assert(a@.mem[i as int] == a.mem@[i as int]@);
            assert(ivs@ =~= a@.mem[i as int].ivs.map_values(|x: (i128, i128, bool)| (x.0, x.1, x.2 || !all_pub(b@, a@.mem[i as int].region, x.0 as int, x.1 - 1))));
        }
        mem.push(RegionTaint { region: rg, ivs });
        i += 1;
    }
    let mut stk: Vec<(i128, AbsVal)> = Vec::new();
    let mut i = 0;
    while i < a.stk.len()
        invariant
            i <= a.stk.len(),
            stk@ == a@.stk.take(i as int).filter(|x: (i128, AbsVal)| slot_at(b@.stk, x.0 as int) is Some).map_values(
                |x: (i128, AbsVal)| (x.0, jv(wide, x.1, slot_at(b@.stk, x.0 as int)->Some_0))),
        decreases a.stk.len() - i,
    {
        let (o, v) = a.stk[i];
        if let Some(w) = slot_at_x(&b.stk, o) {
            let nv = jv_x(wide, v, w);
            stk.push((o, nv));
        }
        proof {
            reveal(Seq::filter);
            assert(a@.stk.take(i as int + 1).drop_last() =~= a@.stk.take(i as int));
            assert(a@.stk.take(i as int + 1).last() == a@.stk[i as int]);
        }
        i += 1;
    }
    let cmp = if eq_cmp(a.cmp, b.cmp) { a.cmp } else { None };
    let lens = join_lens_x(&a.lens, &b.lens, wide);
    let rel = crate::rel_x::rel_meet_x(a, b, &gpr, &stk);
    let r = AbsState { gpr, flags, xmm, mem, stk, cmp, depth: a.depth, lens, rel };
    proof {
        assert(a@.stk.take(a.stk@.len() as int) =~= a@.stk);
        assert(r@.mem =~= a@.mem.map_values(|t: RegT| RegT { region: t.region, ivs: t.ivs.map_values(|x: (i128, i128, bool)|
            (x.0, x.1, x.2 || !all_pub(b@, t.region, x.0 as int, x.1 - 1))) }));
        let jj = join(a@, b@);
        if wide {
            assert(r@.gpr =~= widen(a@, b@).gpr);
            assert(r@.stk =~= widen(a@, b@).stk);
        } else {
            assert(r@.gpr =~= jj.gpr);
            assert(r@.stk =~= jj.stk);
        }
        assert(r@.flags =~= jj.flags);
        assert(r@.xmm =~= jj.xmm);
        crate::sound_rel::lemma_rel_join(a@, b@, r@);
    }
    r
}

pub fn join_state(a: &AbsState, b: &AbsState) -> (r: AbsState)
    requires wf(a@), wf(b@),
    ensures r@ == join(a@, b@),
{
    join_x(a, b, false)
}

pub fn widen_x(a: &AbsState, b: &AbsState) -> (r: AbsState)
    requires wf(a@), wf(b@),
    ensures r@ == widen(a@, b@),
{
    join_x(a, b, true)
}

} // verus!
