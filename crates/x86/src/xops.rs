//! The exec twins of `state`'s operand, flag and condition functions on `XState` (docs/x86/design.md §4), which every
//! group's `exec_*_x` calls as `Ops::…`. Each equals its spec. Values are computed in `u128`,
//! where a 64-bit width's modulus fits.
use crate::isa::*;
use crate::state::Flags;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, lemma_pow2_adds, pow2};
use vstd::prelude::*;

verus! {

/// `s` with its flags replaced.
pub open spec fn with_flags(s: MState, f: Flags) -> MState { MState { flags: f, ..s } }

pub struct Ops;

pub trait XOps {
    fn width_bytes_x(w: Width) -> (r: usize)
        ensures r == width_bytes(w),
    ;

    fn gpr_index_x(g: Gpr) -> (r: usize)
        ensures r == gpr_index(g), r < 16,
    ;

    fn ea_x(s: &XState, m: Mem, next: u64) -> (r: u64)
        ensures r == ea(s@, m, next),
    ;

    /// Up to 16 bytes, so for the XMM forms too.
    fn read_mem_x(s: &XState, a: u64, n: usize) -> (r: Option<u128>)
        requires s.wf(), n <= 16,
        ensures match read_mem(s@, a, n as nat) { Some(v) => r is Some && r->Some_0 == v, None => r is None },
    ;

    fn write_mem_x(s: &mut XState, a: u64, n: usize, v: u128) -> (r: bool)
        requires old(s).wf(), n <= 16,
        ensures
            final(s).wf(),
            match write_mem(old(s)@, a, n as nat, v as nat) { Some(s2) => r && final(s)@ == s2, None => !r && final(s)@ == old(s)@ },
    ;

    fn read_opnd_x(s: &XState, o: Opnd, w: Width, next: u64) -> (r: Option<u64>)
        requires s.wf(),
        ensures match read_opnd(s@, o, w, next) { Some((v, _)) => r == Some(v), None => r is None },
    ;

    fn write_opnd_x(s: &mut XState, o: Opnd, w: Width, v: u64, next: u64) -> (r: bool)
        requires old(s).wf(),
        ensures
            final(s).wf(),
            match write_opnd(old(s)@, o, w, v, next) { Some((s2, _)) => r && final(s)@ == s2, None => !r && final(s)@ == old(s)@ },
    ;

    fn flags_res_x(w: Width, r: u64, cf: Option<bool>, of: Option<bool>, af: Option<bool>) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_res(w, r as nat, cf, of, af),
    ;

    fn flags_add_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_add(w, a, b, c),
    ;

    fn flags_sub_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_sub(w, a, b, c),
    ;

    fn flags_logic_x(w: Width, r: u64) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_logic(w, r),
    ;

    fn cond_x(c: Cond, f: Flags) -> (r: Option<bool>)
        ensures r == cond(c, f),
    ;
}

impl XOps for Ops {
    fn width_bytes_x(w: Width) -> (r: usize) {
        match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 }
    }

    fn gpr_index_x(g: Gpr) -> (r: usize) {
        match g {
            Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6, Gpr::Rdi => 7,
            Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13, Gpr::R14 => 14,
            Gpr::R15 => 15,
        }
    }

    fn ea_x(s: &XState, m: Mem, next: u64) -> (r: u64) {
        if m.rip {
            add_wrap(next as u128, m.disp)
        } else {
            let b = match m.base { Some(r) => s.gpr[Self::gpr_index_x(r)], None => 0 };
            let x = match m.index { Some(r) => s.gpr[Self::gpr_index_x(r)], None => 0 };
            assert(x as int * m.scale as int <= 0xffff_ffff_ffff_ffff * 0xff && x as int * m.scale as int >= 0) by (nonlinear_arith)
                requires 0 <= x as int <= 0xffff_ffff_ffff_ffff, 0 <= m.scale as int <= 0xff;
            assert(0 as int * m.scale as int == 0);
            add_wrap(b as u128 + x as u128 * m.scale as u128, m.disp)
        }
    }

    fn read_mem_x(s: &XState, a: u64, n: usize) -> (r: Option<u128>) {
        proof { lemma_window(s.base as int, s.base + s.mem@.len(), a, n as nat); }
        broadcast use vstd::set_lib::range_set_properties;
        assert(s@.mem.dom() == Set::range(s.base, (s.base + s.mem@.len()) as u64));
        if n == 0 {
            return Some(0);
        }
        if a < s.base || n > s.mem.len() || a - s.base > (s.mem.len() - n) as u64 {
            assert(!in_window(s.base as int, s.base + s.mem@.len(), a, n as nat));
            return None;
        }
        let len = s.mem.len();
        let off = (a - s.base) as usize;
        let mut i = n;
        let mut v: u128 = 0;
        proof { lemma2_to64(); }
        while i > 0
            invariant
                s.wf(), i <= n <= 16, off + n <= len, len == s.mem@.len(), a == s.base + off,
                v == le_bytes(s@.mem, (a + i) as u64, (n - i) as nat),
                v < pow2((8 * (n - i)) as nat),
            decreases i,
        {
            i = i - 1;
            let b = s.mem[off + i];
            proof {
                broadcast use vstd::set_lib::range_set_properties;
                let k = (n - i) as nat;
                let at = (a + i) as u64;
                assert(s@.mem.dom().contains(at));
                assert(s@.mem[at] == b);
                assert(wrap(at + 1) == (a + i + 1) as u64);
                lemma_pow2_adds(8, (8 * (k - 1)) as nat);
                lemma2_to64();
                lemma_pow2_mono((8 * k) as nat, 128);
                assert(pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000) by { lemma_pow2_adds(64, 64); lemma2_to64_rest(); }
            }
            v = b as u128 + 0x100 * v;
        }
        proof { assert((a + 0) as u64 == a); }
        Some(v)
    }

    fn write_mem_x(s: &mut XState, a: u64, n: usize, v: u128) -> (r: bool) {
        proof { lemma_window(s.base + s.wlo, s.base + s.whi, a, n as nat); }
        broadcast use vstd::set_lib::range_set_properties;
        assert(s@.wr == Set::range((s.base + s.wlo) as u64, (s.base + s.whi) as u64));
        if n == 0 {
            return true;
        }
        let lo = s.base + s.wlo as u64;
        if a < lo || n > s.whi - s.wlo || a - lo > (s.whi - s.wlo - n) as u64 {
            assert(!in_window(s.base + s.wlo, s.base + s.whi, a, n as nat));
            return false;
        }
        let len = s.mem.len();
        let off = (a - s.base) as usize;
        let ghost s0 = *s;
        let mut i: usize = 0;
        let mut u = v;
        while i < n
            invariant
                s.wf(), i <= n, off + n <= len, len == s.mem@.len(), a == s.base + off,
                *s == (XState { mem: s.mem, ..s0 }), s.mem@.len() == s0.mem@.len(),
                put_bytes(s0@.mem, a, n as nat, v as nat) == put_bytes(s@.mem, (a + i) as u64, (n - i) as nat, u as nat),
            decreases n - i,
        {
            let ghost m0 = s@.mem;
            let ghost at = (a + i) as u64;
            s.mem.set(off + i, (u % 0x100) as u8);
            proof {
                broadcast use vstd::set_lib::range_set_properties;
                assert(m0.dom().contains(at));
                assert(s@.mem =~= m0.insert(at, (u % 0x100) as u8));
                assert(wrap(at + 1) == (a + i + 1) as u64);
            }
            u = u / 0x100;
            i = i + 1;
        }
        true
    }

    fn read_opnd_x(s: &XState, o: Opnd, w: Width, next: u64) -> (r: Option<u64>) {
        if matches!(w, Width::W16) {
            return None;
        }
        match o {
            Opnd::Reg(r) => Some(trunc_x(w, s.gpr[Self::gpr_index_x(r)])),
            Opnd::Imm(i) => Some(trunc_x(w, add_wrap_imm(i, w))),
            Opnd::Xmm(x) => if x >= 16 { None } else { Some((s.xmm[x as usize] % wmod_x(w)) as u64) },
            Opnd::MemFs(_) => None,
            Opnd::RegH(r) => if matches!(w, Width::W1) { Some(s.gpr[Self::gpr_index_x(r)] / 0x100 % 0x100) } else { None },
            Opnd::Mem(m) => {
                let a = Self::ea_x(s, m, next);
                match Self::read_mem_x(s, a, Self::width_bytes_x(w)) {
                    Some(v) => {
                        proof { lemma_le_bound(s@.mem, a, width_bytes(w)); lemma_wmod_pow2(w); }
                        Some(v as u64)
                    },
                    None => None,
                }
            },
        }
    }

    fn write_opnd_x(s: &mut XState, o: Opnd, w: Width, v: u64, next: u64) -> (r: bool) {
        if matches!(w, Width::W16) {
            return false;
        }
        match o {
            Opnd::Reg(r) => {
                let i = Self::gpr_index_x(r);
                let ghost s0 = s@;
                let g = merge_gpr_x(s.gpr[i], w, v);
                s.gpr.set(i, g);
                assert(s@.gpr =~= s0.gpr.update(i as int, g));
                true
            },
            Opnd::RegH(r) => if matches!(w, Width::W1) {
                let i = Self::gpr_index_x(r);
                let ghost s0 = s@;
                let g = merge_gprh_x(s.gpr[i], v);
                s.gpr.set(i, g);
                assert(s@.gpr =~= s0.gpr.update(i as int, g));
                true
            } else { false },
            Opnd::Mem(m) => {
                let a = Self::ea_x(s, m, next);
                Self::write_mem_x(s, a, Self::width_bytes_x(w), v as u128)
            },
            _ => false,
        }
    }

    fn flags_res_x(w: Width, r: u64, cf: Option<bool>, of: Option<bool>, af: Option<bool>) -> (f: Flags) {
        let m = wmod_x(w);
        let x = r as u128 % m;
        Flags { cf, pf: Some(pf_x(r)), af, zf: Some(x == 0), sf: Some(x >= m / 2), of }
    }

    fn flags_add_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags) {
        let m = wmod_x(w);
        let x = a as u128 % m;
        let y = b as u128 % m;
        let ci: u128 = if c { 1 } else { 0 };
        proof { lemma_mod_twice(a as nat, m as nat); lemma_mod_twice(b as nat, m as nat); }
        let t = sx_x(w, x as u64) + sx_x(w, y as u64) + ci as i128;
        let h = (m / 2) as i128;
        let r = (x + y + ci) % m;
        Self::flags_res_x(w, r as u64, Some(x + y + ci >= m), Some(t < -h || t >= h), Some(x % 16 + y % 16 + ci >= 16))
    }

    fn flags_sub_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags) {
        let m = wmod_x(w);
        let x = a as u128 % m;
        let y = b as u128 % m;
        let ci: u128 = if c { 1 } else { 0 };
        proof { lemma_mod_twice(a as nat, m as nat); lemma_mod_twice(b as nat, m as nat); }
        let t = sx_x(w, x as u64) - sx_x(w, y as u64) - ci as i128;
        let h = (m / 2) as i128;
        let r = sub_mod_x(w, x, y, ci);
        Self::flags_res_x(w, r as u64, Some(x < y + ci), Some(t < -h || t >= h), Some(x % 16 < y % 16 + ci))
    }

    fn flags_logic_x(w: Width, r: u64) -> (f: Flags) {
        Self::flags_res_x(w, r, Some(false), Some(false), None)
    }

    fn cond_x(c: Cond, f: Flags) -> (r: Option<bool>) {
        match c {
            Cond::O => f.of,
            Cond::No => match f.of { Some(o) => Some(!o), None => None },
            Cond::B => f.cf,
            Cond::Ae => match f.cf { Some(x) => Some(!x), None => None },
            Cond::E => f.zf,
            Cond::Ne => match f.zf { Some(z) => Some(!z), None => None },
            Cond::Be => match (f.cf, f.zf) { (Some(x), Some(z)) => Some(x || z), _ => None },
            Cond::A => match (f.cf, f.zf) { (Some(x), Some(z)) => Some(!x && !z), _ => None },
            Cond::S => f.sf,
            Cond::Ns => match f.sf { Some(v) => Some(!v), None => None },
            Cond::P => f.pf,
            Cond::Np => match f.pf { Some(p) => Some(!p), None => None },
            Cond::L => match (f.sf, f.of) { (Some(v), Some(o)) => Some(v != o), _ => None },
            Cond::Ge => match (f.sf, f.of) { (Some(v), Some(o)) => Some(v == o), _ => None },
            Cond::Le => match (f.zf, f.sf, f.of) { (Some(z), Some(v), Some(o)) => Some(z || v != o), _ => None },
            Cond::G => match (f.zf, f.sf, f.of) { (Some(z), Some(v), Some(o)) => Some(!z && v == o), _ => None },
        }
    }
}

// ---- the pieces, for the groups too ----

/// `wmod` below 16 bytes, where it fits.
pub fn wmod_x(w: Width) -> (r: u128)
    requires !(w is W16),
    ensures r == wmod(w), r >= 0x100, r % 2 == 0, r <= 0x1_0000_0000_0000_0000,
{
    match w { Width::W1 => 0x100, Width::W2 => 0x1_0000, Width::W4 => 0x1_0000_0000, _ => 0x1_0000_0000_0000_0000 }
}

/// The low `w` bytes of `v`.
pub fn trunc_x(w: Width, v: u64) -> (r: u64)
    requires !(w is W16),
    ensures r == v as nat % wmod(w), r < wmod(w),
{
    (v as u128 % wmod_x(w)) as u64
}

pub fn sx_x(w: Width, x: u64) -> (r: i128)
    requires !(w is W16),
    ensures r == sx(w, x as nat), -0x8000_0000_0000_0000 <= r < 0x8000_0000_0000_0000,
{
    let m = wmod_x(w);
    let y = x as u128 % m;
    if y >= m / 2 { y as i128 - m as i128 } else { y as i128 }
}

pub fn msb_x(w: Width, x: u64) -> (r: bool)
    requires !(w is W16),
    ensures r == msb(w, x as nat),
{
    let m = wmod_x(w);
    x as u128 % m >= m / 2
}

/// `x - y - c` modulo the width.
pub fn sub_mod_x(w: Width, x: u128, y: u128, c: u128) -> (r: u128)
    requires !(w is W16), x < wmod(w), y < wmod(w), c <= 1,
    ensures r == (x as int - y as int - c as int) % (wmod(w) as int), r < wmod(w),
{
    let m = wmod_x(w);
    let d = x + m - y;
    proof {
        let e = x as int - y as int - c as int;
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(e, m as int);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(e + m, m as int);
        assert(m + e == e + m && m + (e + m) == e + 2 * m);
    }
    (d + m - c) % m
}

pub fn merge_gpr_x(old: u64, w: Width, v: u64) -> (r: u64)
    ensures r == merge_gpr(old, w, v),
{
    match w {
        Width::W1 => old - old % 0x100 + v % 0x100,
        Width::W2 => old - old % 0x1_0000 + v % 0x1_0000,
        Width::W4 => v % 0x1_0000_0000,
        _ => v,
    }
}

pub fn merge_gprh_x(old: u64, v: u64) -> (r: u64)
    ensures r == merge_gprh(old, v),
{
    old - old % 0x1_0000 + (v % 0x100) * 0x100 + old % 0x100
}

pub fn pf_x(r: u64) -> (p: bool)
    ensures p == pf_of(r as nat),
{
    let mut x = r % 0x100;
    let mut k: usize = 8;
    let mut n: u64 = 0;
    while k > 0
        invariant k <= 8, n + k <= 8, ones(r as nat % 0x100, 8) == n + ones(x as nat, k as nat),
        decreases k,
    {
        n = n + x % 2;
        x = x / 2;
        k = k - 1;
    }
    n % 2 == 0
}

/// `x + d` modulo 2^64.
pub fn add_wrap(x: u128, d: i64) -> (r: u64)
    requires x < 0x100_0000_0000_0000_0000_0000,
    ensures r == wrap(x as int + d as int),
{
    proof {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x as int + d as int, 0x1_0000_0000_0000_0000);
    }
    ((x + (d as i128 + 0x1_0000_0000_0000_0000) as u128) % 0x1_0000_0000_0000_0000) as u64
}

/// The two's complement of `i`, whose low `w` bytes are `i` modulo the width.
pub fn add_wrap_imm(i: i64, w: Width) -> (r: u64)
    requires !(w is W16),
    ensures r as int % (wmod(w) as int) == i as int % (wmod(w) as int),
{
    let r = add_wrap(0, i);
    proof {
        let m = wmod(w) as int;
        let b = 0x1_0000_0000_0000_0000int;
        assert(r == i || r == i + b);
        let q: int = match w { Width::W1 => 0x100_0000_0000_0000, Width::W2 => 0x1_0000_0000_0000, Width::W4 => 0x1_0000_0000, _ => 1 };
        assert(b == m * q);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q, i as int, m);
    }
    r
}

// ---- proof ----

/// The `n` bytes at `a` lie in `[lo, hi)`.
pub open spec fn in_window(lo: int, hi: int, a: u64, n: nat) -> bool { n == 0 || lo <= a && a + n <= hi }

/// Below 2^64 - 1 a run of wrapped addresses lies in a window iff it does not wrap and its ends do.
pub proof fn lemma_window(lo: int, hi: int, a: u64, n: nat)
    requires 0 <= lo <= hi <= u64::MAX,
    ensures in_window(lo, hi, a, n) <==> forall|k: int| 0 <= k < n ==> lo <= #[trigger] wrap(a + k) < hi,
{
    if in_window(lo, hi, a, n) {
    } else {
        let k = if lo <= a < hi { hi - a } else { 0 };
        assert(0 <= k < n);
        assert(wrap(a + k) == a + k);
    }
}

pub proof fn lemma_le_bound(m: Map<u64, u8>, a: u64, n: nat)
    ensures le_bytes(m, a, n) < pow2(8 * n),
    decreases n,
{
    lemma2_to64();
    if n > 0 {
        lemma_le_bound(m, wrap(a + 1), (n - 1) as nat);
        lemma_pow2_adds(8, (8 * (n - 1)) as nat);
    }
}

pub proof fn lemma_wmod_pow2(w: Width)
    ensures wmod(w) == pow2(8 * width_bytes(w)), wmod(w) == pow2(wbits(w)),
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 64);
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
{
    if a < b { vstd::arithmetic::power2::lemma_pow2_strictly_increases(a, b); }
}

proof fn lemma_mod_twice(a: nat, m: nat)
    requires m > 0,
    ensures (a % m) % m == a % m,
{
    vstd::arithmetic::div_mod::lemma_mod_twice(a as int, m as int);
}

} // verus!
