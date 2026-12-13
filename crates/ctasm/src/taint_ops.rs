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
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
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
pub open spec fn fits(w: Width, v: AbsVal) -> bool { v.kind is Num && (w == Width::W8 || v.range.hi < wmod(w)) }

/// The `w`-wide reading of a 64-bit value (`v mod 2^(8w)`): a narrower reading of a pointer is a number.
pub open spec fn trunc(w: Width, v: AbsVal) -> AbsVal {
    if w == Width::W8 {
        v
    } else {
        num(v.sec & wmask(w), if v.kind is Num && v.range.hi < wmod(w) { v.range } else { full_w(w) })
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

/// The order of §6.2 item 4: each register, flag, lane, memory claim and stack slot of `b` holds wherever `a`'s do.
pub open spec fn le(a: AbsSt, b: AbsSt) -> bool {
    &&& wf(a) && wf(b)
    &&& forall|k: int| 0 <= k < 16 ==> le_val(#[trigger] a.gpr[k], b.gpr[k])
    &&& forall|k: int| 0 <= k < 6 ==> le_flag(#[trigger] a.flags[k], b.flags[k])
    &&& forall|k: int| 0 <= k < 16 ==> le_sec16(#[trigger] a.xmm[k], b.xmm[k])
    &&& forall|r: Region, o: int| #[trigger] pub_at(b, r, o) ==> pub_at(a, r, o)
    &&& forall|j: int| 0 <= j < b.stk.len() ==> exists|i: int| #![trigger a.stk[i]]
        0 <= i < a.stk.len() && a.stk[i].0 == (#[trigger] b.stk[j]).0 && le_val(a.stk[i].1, b.stk[j].1)
    &&& b.cmp is None || b.cmp == a.cmp
}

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
    AbsSt {
        gpr: Seq::new(16, |k: int| join_val(a.gpr[k], b.gpr[k])),
        flags: Seq::new(6, |k: int| join_flag(a.flags[k], b.flags[k])),
        xmm: Seq::new(16, |k: int| a.xmm[k] | b.xmm[k]),
        mem: a.mem.map_values(|t: RegT| RegT { region: t.region, ivs: t.ivs.map_values(|x: (i128, i128, bool)|
            (x.0, x.1, x.2 || !all_pub(b, t.region, x.0 as int, x.1 - 1))) }),
        stk: a.stk.filter(|x: (i128, AbsVal)| slot_at(b.stk, x.0 as int) is Some).map_values(|x: (i128, AbsVal)|
            (x.0, join_val(x.1, slot_at(b.stk, x.0 as int)->Some_0))),
        cmp: if a.cmp == b.cmp { a.cmp } else { None },
        depth: a.depth,
    }
}

} // verus!
