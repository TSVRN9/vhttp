//! Abstract values the operand layer builds describe the concrete ones (`sound::val_ok`, `sound::lanes_eq`): sums,
//! scaled indices, the effective address `abs_ea` (`sound::ea1`, `sound::ea2`), narrow readings and narrow writes.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{abs_ea, add_range, add_val, ea_base, ea_b0, ea_i0, ea_idx, gpr, is_len, is_mptr, merge, nvw, scale_val};
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, merge_gpr, wmod, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sound::{addr, base, lanes_eq, lens_ok, lt_ok, ptr_off, val_ok, Frame};
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::*;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_add_mod_noop_right, lemma_mod_add_multiples_vanish, lemma_mod_twice};
use vstd::prelude::*;

verus! {

// ---- wrapping ----

pub proof fn lemma_wrap_add(z: int, k: int)
    ensures wrap(wrap(z) + k) == wrap(z + k),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_add_mod_noop(z, k, m);
    lemma_add_mod_noop(z % m, k, m);
    lemma_mod_twice(z, m);
}

pub proof fn lemma_wrap_m(z: int)
    ensures wrap(z + 0x1_0000_0000_0000_0000int) == wrap(z),
{
    lemma_mod_add_multiples_vanish(z, 0x1_0000_0000_0000_0000int);
}

pub proof fn lemma_wrap_mod(z: int, k: int)
    ensures wrap(z + k % 0x1_0000_0000_0000_0000int) == wrap(z + k),
{
    lemma_add_mod_noop_right(z, k, 0x1_0000_0000_0000_0000int);
}

pub proof fn lemma_cwrap(z: int)
    ensures cwrap(z) == wrap(z),
{
}

pub proof fn lemma_ff(m: u8)
    ensures m & 0xffu8 == m, m | 0u8 == m,
{
    assert(m & 0xffu8 == m && m | 0u8 == m) by (bit_vector);
}

// ---- sums ----

/// The bound moves with the value.
pub proof fn lemma_lt_add(f: Frame, lt: Option<(Sym, i64)>, o: int, d: int)
    requires lt_ok(f, lt, o),
    ensures lt_ok(f, lt_add(lt, d), o + d),
{
}

/// The delta `add_range` reads from a number `y` its range describes: `y` itself, or `y - 2^64` when the range is
/// in the upper half and carries no bound.
pub proof fn lemma_delta(q: Range, y: u64) -> (d: int)
    requires q.lo <= y <= q.hi,
    ensures ({
        let (dl, dh) = if q.lt is None { sdelta(Width::W8, q) } else { (q.lo as int, q.hi as int) };
        dl <= d <= dh
    }),
        d == y || d == y - 0x1_0000_0000_0000_0000int,
        q.lt is Some ==> d == y,
{
    if q.lt is None && q.lo >= 0x8000_0000_0000_0000int && q.hi < 0x1_0000_0000_0000_0000int {
        y - 0x1_0000_0000_0000_0000int
    } else {
        y as int
    }
}

/// A pointer plus a number.
#[verifier::spinoff_prover]
pub proof fn lemma_add_ptr(f: Frame, r: Region, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires p.kind == Kind::Ptr(r), val_ok(f, p, x), q.kind is Num, val_ok(f, q, y),
    ensures val_ok(f, AbsVal { sec, kind: Kind::Ptr(r), range: add_range(Width::W8, p.range, q.range, true) }, wrap(x + y)),
{
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
    let d = lemma_delta(q.range, y);
    let o2 = o + d;
    let z = wrap(x + y);
    lemma_wrap_add(base(f, r) + o, y as int);
    lemma_wrap_m(base(f, r) + o2);
    assert(z == addr(f, r, o2));
    let (dl, dh) = if q.range.lt is None { sdelta(Width::W8, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    let lo = p.range.lo + dl;
    let hi = p.range.hi + dh;
    if i128_min() <= lo && hi <= i128_max() {
        assert(ptr_off(f, r, o2, z));
        if dl == dh {
            lemma_lt_add(f, p.range.lt, o, dl);
        } else if exact(p.range) && q.range.lt is Some {
            lemma_lt_add(f, q.range.lt, y as int, p.range.lo as int);
        }
    } else {
        let o3 = z as int - base(f, r);
        lemma_wrap_id(z as int);
        assert(ptr_off(f, r, o3, z));
    }
}

/// A number plus a number.
#[verifier::spinoff_prover]
pub proof fn lemma_add_num(f: Frame, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires p.kind is Num, val_ok(f, p, x), q.kind is Num, val_ok(f, q, y),
    ensures val_ok(f, num(sec, add_range(Width::W8, p.range, q.range, false)), wrap(x + y)),
{
    let d = lemma_delta(q.range, y);
    let z = x + d;
    lemma_wrap_m(z);
    let (dl, dh) = if q.range.lt is None { sdelta(Width::W8, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    if 0 <= p.range.lo + dl && p.range.hi + dh < 0x1_0000_0000_0000_0000int {
        lemma_wrap_id(z);
        if dl == dh {
            lemma_lt_add(f, p.range.lt, x as int, dl);
        } else if exact(p.range) && q.range.lt is Some {
            lemma_lt_add(f, q.range.lt, y as int, p.range.lo as int);
        }
    }
}

/// `add_val` at 64 bits describes the wrapped sum.
pub proof fn lemma_add_val(f: Frame, p: AbsVal, q: AbsVal, x: u64, y: u64)
    requires val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, add_val(Width::W8, p, q), wrap(x + y)),
{
    let sec = pfx8(p.sec | q.sec) & wmask(Width::W8);
    match (p.kind, q.kind) {
        (Kind::Ptr(r), Kind::Num) => lemma_add_ptr(f, r, p, q, x, y, sec),
        (Kind::Num, Kind::Ptr(r)) => lemma_add_ptr(f, r, q, p, y, x, sec),
        (Kind::Num, Kind::Num) => lemma_add_num(f, p, q, x, y, sec),
        _ => {},
    }
}

/// `scale_val` describes the wrapped product.
pub proof fn lemma_scale_val(f: Frame, v: AbsVal, x: u64, s: u8)
    requires val_ok(f, v, x),
    ensures val_ok(f, scale_val(v, s), wrap(x * s)),
{
    if s == 1 {
        lemma_wrap_id(x * s);
    } else if v.kind is Num && 0 <= v.range.lo && v.range.hi * s < 0x1_0000_0000_0000_0000int {
        let (lo, hi, xi, si) = (v.range.lo as int, v.range.hi as int, x as int, s as int);
        assert(lo * si <= xi * si <= hi * si) by (nonlinear_arith) requires lo <= xi <= hi, 0 <= si;
        lemma_wrap_id(x * s);
    }
}

// ---- the effective address ----

/// `ea`'s three terms as 64-bit values.
pub open spec fn ea_b(s: MState, m: Mem) -> u64 { match m.base { Some(r) => s.gpr[gpr_index(r) as int], None => 0 } }

pub open spec fn ea_x(s: MState, m: Mem) -> u64 {
    match m.index { Some(r) => wrap(s.gpr[gpr_index(r) as int] * m.scale), None => 0 }
}

pub open spec fn ea_d(m: Mem) -> u64 { (m.disp as int % two64()) as u64 }

pub open spec fn ea_bv(a: AbsSt, m: Mem) -> AbsVal { ea_base(a.gpr, a.lens, m) }

pub open spec fn ea_xv(a: AbsSt, m: Mem) -> AbsVal { ea_idx(a.gpr, a.lens, m) }

/// A value read as a number under length ranges that hold (`nvw`) describes what the value does (DOM-LEN).
pub proof fn lemma_nvw(f: Frame, l: Seq<(i128, i128)>, v: AbsVal, x: u64, w: Width)
    requires val_ok(f, v, x), lens_ok(f, l),
    ensures val_ok(f, nvw(l, v, w), x), nvw(l, v, w).sec == v.sec,
{
    if let Kind::Ptr(Region::Len(k)) = v.kind {
        if k < l.len() && 0 <= l[k as int].0 + v.range.lo && l[k as int].0 + v.range.lo <= l[k as int].1 + v.range.hi
            && l[k as int].1 + v.range.hi < two64() && i64::MIN <= v.range.hi < i64::MAX {
            reveal(lens_ok);
            let o = choose|o: int| #[trigger] ptr_off(f, Region::Len(k), o, x) && v.range.lo <= o <= v.range.hi
                && lt_ok(f, v.range.lt, o);
            let ln = f.views[k as int].1 as int;
            assert(l[k as int].0 <= ln <= l[k as int].1);
            assert(0 <= ln + o < two64());
            lemma_wrap_id(ln + o);
            assert(x as int == ln + o);
        }
    }
}

/// A non-RIP address is the sum of its terms, wrapped.
pub proof fn lemma_ea_split(s: MState, m: Mem, next: u64)
    requires !m.rip,
    ensures
        ea(s, m, next) == wrap(wrap(ea_b(s, m) + ea_x(s, m)) + ea_d(m)),
{
    let bi: int = match m.base { Some(r) => s.gpr[gpr_index(r) as int] as int, None => 0 };
    let xi: int = match m.index { Some(r) => s.gpr[gpr_index(r) as int] as int * m.scale as int, None => 0 };
    lemma_wrap_add(xi, bi);
    lemma_wrap_id(0);
    lemma_wrap_add(bi + xi, m.disp as int % two64());
    lemma_wrap_mod(bi + xi, m.disp as int);
    lemma_cwrap(bi + xi + m.disp as int);
}

/// `ea1`: the address `abs_ea` abstracts describes the concrete one.
#[verifier::spinoff_prover]
pub proof fn lemma_ea_val(f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64)
    requires a.gpr.len() == 16, s.gpr.len() == 16, forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        lens_ok(f, a.lens),
    ensures val_ok(f, abs_ea(a, m, nx), ea(s, m, wrap(f.b + nx))),
{
    let x = ea(s, m, wrap(f.b + nx));
    reveal(ea_base);
    reveal(ea_idx);
    if m.rip {
        let o = nx + m.disp;
        lemma_wrap_add(f.b + nx, m.disp as int);
        lemma_cwrap(wrap(f.b + nx) + m.disp);
        assert(ptr_off(f, Region::Image, o, x));
    } else {
        lemma_ea_split(s, m, wrap(f.b + nx));
        match m.base { Some(r) => { lemma_gpr_of(r); lemma_nvw(f, a.lens, gpr(a, r), s.gpr[gpr_index(r) as int], Width::W8); }, None => {} }
        match m.index {
            Some(r) => {
                lemma_gpr_of(r);
                let g = s.gpr[gpr_index(r) as int];
                lemma_nvw(f, a.lens, gpr(a, r), g, Width::W8);
                let iv = if is_len(gpr(a, r)) && is_mptr(ea_b0(a.gpr, m)) { nvw(a.lens, gpr(a, r), Width::W8) } else { gpr(a, r) };
                lemma_scale_val(f, iv, g, m.scale);
            },
            None => {},
        }
        lemma_wrap_id(0);
        lemma_add_val(f, ea_bv(a, m), ea_xv(a, m), ea_b(s, m), ea_x(s, m));
        lemma_add_val(f, add_val(Width::W8, ea_bv(a, m), ea_xv(a, m)), cst(Width::W8, m.disp as int % two64()),
            wrap(ea_b(s, m) + ea_x(s, m)), ea_d(m));
    }
}

/// `ea2`'s base: its public lanes agree.
pub proof fn lemma_ea_base_lanes(a: AbsSt, s1: MState, s2: MState, m: Mem)
    requires a.gpr.len() == 16, s1.gpr.len() == 16, s2.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] a.gpr[k]).sec, s1.gpr[k], s2.gpr[k]),
    ensures lanes_eq(ea_bv(a, m).sec, ea_b(s1, m), ea_b(s2, m)),
{
    reveal(ea_base);
    match m.base { Some(r) => lemma_gpr_of(r), None => {} }
}

/// `ea2`'s scaled index: its public lanes agree.
#[verifier::spinoff_prover]
pub proof fn lemma_ea_idx_lanes(a: AbsSt, s1: MState, s2: MState, m: Mem)
    requires a.gpr.len() == 16, s1.gpr.len() == 16, s2.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] a.gpr[k]).sec, s1.gpr[k], s2.gpr[k]),
    ensures lanes_eq(ea_xv(a, m).sec, ea_x(s1, m), ea_x(s2, m)),
{
    reveal(ea_idx);
    match m.index {
        Some(r) => {
            lemma_gpr_of(r);
            let (g1, g2) = (s1.gpr[gpr_index(r) as int], s2.gpr[gpr_index(r) as int]);
            if m.scale == 1 {
                lemma_wrap_id(g1 * m.scale);
                lemma_wrap_id(g2 * m.scale);
            } else {
                lemma_mul_lanes(gpr(a, r).sec, g1, g2, m.scale as int);
            }
        },
        None => {},
    }
}

/// `ea2`: the public lanes of two runs' addresses agree.
#[verifier::spinoff_prover]
pub proof fn lemma_ea_lanes(a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, next: u64)
    requires a.gpr.len() == 16, s1.gpr.len() == 16, s2.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] a.gpr[k]).sec, s1.gpr[k], s2.gpr[k]),
    ensures lanes_eq(abs_ea(a, m, nx).sec, ea(s1, m, next), ea(s2, m, next)),
{
    if !m.rip {
        lemma_ea_split(s1, m, next);
        lemma_ea_split(s2, m, next);
        let (bv, xv) = (ea_bv(a, m), ea_xv(a, m));
        lemma_ea_base_lanes(a, s1, s2, m);
        lemma_ea_idx_lanes(a, s1, s2, m);
        lemma_add_lanes(bv.sec, xv.sec, ea_b(s1, m), ea_b(s2, m), ea_x(s1, m), ea_x(s2, m));
        let s0 = pfx8(bv.sec | xv.sec);
        lemma_ff(s0);
        let (w1, w2) = (wrap(ea_b(s1, m) + ea_x(s1, m)), wrap(ea_b(s2, m) + ea_x(s2, m)));
        lemma_add_lanes(s0, 0u8, w1, w2, ea_d(m), ea_d(m));
        lemma_ff(pfx8(s0));
    }
}

// ---- narrow readings and writes ----

/// `trunc` describes the `w`-wide reading.
pub proof fn lemma_trunc_val(f: Frame, v: AbsVal, x: u64, w: Width)
    requires w != Width::W16, val_ok(f, v, x),
    ensures val_ok(f, trunc(w, v), (x as nat % wmod(w)) as u64),
{
    lemma_wmod_pow(w);
    if w == Width::W8 || (v.kind is Num && v.range.hi < wmod(w)) {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
    }
}

/// `merge` describes the register after a `w`-wide write.
pub proof fn lemma_merge_val_ok(f: Frame, old: AbsVal, v: AbsVal, ox: u64, x: u64, w: Width)
    requires w != Width::W16, val_ok(f, old, ox), val_ok(f, v, x),
    ensures val_ok(f, merge(w, old, v), merge_gpr(ox, w, x)),
{
    lemma_wmod_pow(w);
    if w == Width::W4 {
        lemma_trunc_val(f, v, x, w);
    } else if w != Width::W8 {
        lemma_merge_val(ox, w, x);
        if old.kind is Num && 0 <= old.range.lo && old.range.hi < wmod(w) {
            vstd::arithmetic::div_mod::lemma_small_mod(ox as nat, wmod(w));
            lemma_trunc_val(f, v, x, w);
        }
    }
}

pub proof fn lemma_bit8_merge(mo: u8, mv: u8, w: Width, j: int)
    requires w == Width::W1 || w == Width::W2, 0 <= j < 8,
    ensures bit8((mo & !wmask(w)) | (mv & wmask(w)), j) == if j < width_bytes(w) { bit8(mv, j) } else { bit8(mo, j) },
{
    let k = j as u8;
    assert(k < 8 ==> ((((mo & !0x01u8) | (mv & 0x01u8)) >> k) & 1u8 == 1u8) == if k < 1 { (mv >> k) & 1u8 == 1u8 } else { (mo >> k) & 1u8 == 1u8 }) by (bit_vector);
    assert(k < 8 ==> ((((mo & !0x03u8) | (mv & 0x03u8)) >> k) & 1u8 == 1u8) == if k < 2 { (mv >> k) & 1u8 == 1u8 } else { (mo >> k) & 1u8 == 1u8 }) by (bit_vector);
}

/// `merge`'s lanes: the written value's below the width, the old value's above.
#[verifier::spinoff_prover]
pub proof fn lemma_merge_lanes(old: AbsVal, v: AbsVal, o1: u64, o2: u64, x1: u64, x2: u64, w: Width)
    requires w != Width::W16, lanes_eq(old.sec, o1, o2), lanes_eq(v.sec, x1, x2),
    ensures lanes_eq(merge(w, old, v).sec, merge_gpr(o1, w, x1), merge_gpr(o2, w, x2)),
{
    if w == Width::W4 {
        lemma_trunc_lanes(v.sec, x1, x2, w);
    } else if w != Width::W8 {
        let m = merge(w, old, v).sec;
        assert forall|j: int| #![trigger byte_of(merge_gpr(o1, w, x1) as int, j)] 0 <= j < 8 && !bit8(m, j)
            implies byte_of(merge_gpr(o1, w, x1) as int, j) == byte_of(merge_gpr(o2, w, x2) as int, j) by {
            lemma_bit8_merge(old.sec, v.sec, w, j);
            lemma_merge_bytes(o1, w, x1, j);
            lemma_merge_bytes(o2, w, x2, j);
            if j < width_bytes(w) {
                assert(byte_of(x1 as int, j) == byte_of(x2 as int, j));
            } else {
                assert(byte_of(o1 as int, j) == byte_of(o2 as int, j));
            }
        }
    }
}

} // verus!
