//! **What a program does once it panics** (docs/x86/calls.md §2.1): from an entry of the panic code the machine writes to stderr and
//! exits with 101, and makes no other exchange (`whole::dying`), whatever its registers and its memory hold. It may fault instead, for want
//! of stack or of a readable message; a fault makes no exchange, so nothing is asked of either.
//!
//! The checker runs the image's own instructions on values it knows, knows relative to `rsp` at the entry, or does not know (`Av`), and
//! follows both sides of a branch it cannot decide. A loop is run round by round. It refuses a store to an address it does not know, since
//! that could be the slot of a return address. An entry that has passed ends the runs of the ones after it (`check_dies`).
use crate::decode::decode;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
#[cfg(verus_keep_ghost)]
use crate::ef_die_fx::*;
use crate::ef_die_fx::stores_x;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{dies, lemma_io_cat, Side};
#[cfg(verus_keep_ghost)]
use crate::eff::io_of;
use crate::elf::*;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::target_of;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::at15;
use crate::mem_img::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{lemma_fetch, lemma_le_max, lemma_le_same, Fix};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::stk::{did, lemma_kept, lemma_kept_sys};
use crate::stk_fx::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use crate::tv_fun::code_at;
use crate::tv_mem::RLen;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{rom_at, rom_rg};
use crate::tv_rom::{rom_x, segs_apart};
#[cfg(verus_keep_ghost)]
use crate::whole::dying;
use crate::tv_step_opnd::i2u;
use vstd::prelude::*;

verus! {

broadcast use vstd::array::group_array_axioms;

// ---- what is known of a state ----

/// A word: not known; a number; a number above `rsp` at the entry, modulo 2^64.
#[derive(Clone, Copy)]
pub enum Av { Top, Num(u64), Sp(u64) }

/// The next instruction, the registers, the 8-byte slots known, by their distance from `rsp` at the entry, and two flags.
pub struct Ab { pub at: u64, pub r: [Av; 16], pub m: Vec<(u64, Av)>, pub cf: Option<bool>, pub zf: Option<bool> }

pub open spec fn av_ok(v: Av, x: u64, r0: u64) -> bool {
    match v { Av::Top => true, Av::Num(n) => x == n, Av::Sp(d) => x == wrap(r0 + d) }
}

pub open spec fn slot_ok(q: (u64, Av), m: Map<u64, u8>, r0: u64) -> bool {
    let p = wrap(r0 + q.0);
    av_ok(q.1, le_bytes(m, p, 8) as u64, r0) && forall|k: int| 0 <= k < 8 ==> m.dom().contains(#[trigger] wrap(p + k))
}

pub open spec fn regs_ok(r: Seq<Av>, g: Seq<u64>, r0: u64) -> bool { forall|i: int| 0 <= i < 16 ==> av_ok(#[trigger] r[i], g[i], r0) }

pub open spec fn slots_ok(q: Seq<(u64, Av)>, m: Map<u64, u8>, r0: u64) -> bool { forall|j: int| 0 <= j < q.len() ==> slot_ok(#[trigger] q[j], m, r0) }

pub open spec fn flag_ok(b: Option<bool>, f: Option<bool>) -> bool { b is Some ==> f == b }

/// `s` is a state `a` describes, its `rip` aside.
pub open spec fn ab_in(img: Image, a: Ab, s: MState, r0: u64) -> bool {
    &&& state_ok(s) && loaded(img, 0, s)
    &&& regs_ok(a.r@, s.gpr, r0) && slots_ok(a.m@, s.mem, r0) && flag_ok(a.cf, s.flags.cf) && flag_ok(a.zf, s.flags.zf)
}

pub open spec fn ab_at(img: Image, a: Ab, s: MState, r0: u64) -> bool { ab_in(img, a, s, r0) && s.rip == a.at }

/// Every run from a state `a` describes is a program's dying.
#[verifier::opaque]
pub open spec fn good(img: Image, a: Ab) -> bool {
    forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, r0: u64, k: nat, n: nat|
        #![trigger ab_at(img, a, s, r0), run(c, e, s, ret, rsp0, k, n)]
        env_ok(e) && c.code == code_of(img, 0) && ab_at(img, a, s, r0) ==> dying(io_of(run(c, e, s, ret, rsp0, k, n).calls))
}

/// `b` describes what the instruction `i`, which ends at `next`, makes of every state `a` describes.
#[verifier::opaque]
pub open spec fn one_ok(img: Image, a: Ab, i: Instr, next: u64, b: Ab) -> bool {
    forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(img, a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) ==> ab_at(img, b, t, r0)
}

/// So does one of `bs`.
#[verifier::opaque]
pub open spec fn some_ok(img: Image, a: Ab, i: Instr, next: u64, bs: Seq<Ab>) -> bool {
    forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(img, a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t)
        ==> exists|j: int| 0 <= j < bs.len() && ab_at(img, #[trigger] bs[j], t, r0)
}

// ---- arithmetic modulo 2^64 ----

proof fn lemma_wrap_add(a: int, b: int)
    ensures wrap(wrap(a) + b) == wrap(a + b), wrap(b + wrap(a)) == wrap(a + b),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a % m, b, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(a, m);
}

proof fn lemma_wrap_small(a: u64)
    ensures wrap(a as int) == a,
{
}

fn add64(a: u64, b: u64) -> (r: u64)
    ensures r == wrap(a + b),
{
    proof { vstd::arithmetic::div_mod::lemma_small_mod((a + b) as nat % 0x1_0000_0000_0000_0000, 0x1_0000_0000_0000_0000); }
    a.wrapping_add(b)
}

fn sub64(a: u64, b: u64) -> (r: u64)
    ensures r == wrap(a - b),
{
    a.wrapping_sub(b)
}

fn plus(a: Av, b: Av) -> (r: Av)
    ensures forall|x: u64, y: u64, r0: u64| #[trigger] av_ok(a, x, r0) && #[trigger] av_ok(b, y, r0) ==> av_ok(r, wrap(x + y), r0),
{
    proof {
        assert forall|d: u64, n: u64, r0: u64| #[trigger] wrap(wrap(r0 + d) + n) == wrap(r0 + wrap(d + n)) by { lemma_wrap_add(r0 + d, n as int); lemma_wrap_add(d + n, r0 as int); }
        assert forall|d: u64, n: u64, r0: u64| #[trigger] wrap(n + wrap(r0 + d)) == wrap(r0 + wrap(d + n)) by { lemma_wrap_add(r0 + d, n as int); lemma_wrap_add(d + n, r0 as int); }
    }
    match (a, b) {
        (Av::Num(x), Av::Num(y)) => Av::Num(add64(x, y)),
        (Av::Sp(d), Av::Num(n)) => Av::Sp(add64(d, n)),
        (Av::Num(n), Av::Sp(d)) => Av::Sp(add64(d, n)),
        _ => Av::Top,
    }
}

/// `x + n` for a constant `n` of an instruction.
fn plus_i(a: Av, n: i64) -> (r: Av)
    ensures forall|x: u64, r0: u64| #[trigger] av_ok(a, x, r0) ==> av_ok(r, wrap(x + n), r0),
{
    let c = i2u(n);
    let r = plus(a, Av::Num(c));
    proof {
        assert forall|x: u64, r0: u64| #[trigger] av_ok(a, x, r0) implies av_ok(r, wrap(x + n), r0) by {
            assert(av_ok(Av::Num(c), c, r0));
            lemma_wrap_add(n as int, x as int);
        }
    }
    r
}

/// `x - n`.
fn minus_i(a: Av, n: i64) -> (r: Av)
    ensures forall|x: u64, r0: u64| #[trigger] av_ok(a, x, r0) ==> av_ok(r, wrap(x - n), r0),
{
    let c = sub64(0, i2u(n));
    let r = plus(a, Av::Num(c));
    proof {
        assert forall|x: u64, r0: u64| #[trigger] av_ok(a, x, r0) implies av_ok(r, wrap(x - n), r0) by {
            assert(av_ok(Av::Num(c), c, r0));
            let m = 0x1_0000_0000_0000_0000int;
            vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(0, n as int, m);
            assert(c == wrap(-(n as int)));
            lemma_wrap_add(-(n as int), x as int);
        }
    }
    r
}

fn times(a: Av, k: u8) -> (r: Av)
    ensures forall|x: u64, r0: u64| #[trigger] av_ok(a, x, r0) ==> av_ok(r, wrap(x * k), r0),
{
    match a {
        Av::Num(n) => Av::Num((n as u128 * k as u128 % 0x1_0000_0000_0000_0000) as u64),
        Av::Sp(_) => if k == 1 { a } else { Av::Top },
        Av::Top => Av::Top,
    }
}

// ---- operands ----

fn ea_v(a: &Ab, m: &Mem, next: u64) -> (r: Av)
    ensures forall|s: MState, r0: u64| #[trigger] regs_ok(a.r@, s.gpr, r0) ==> av_ok(r, #[trigger] ea(s, *m, next), r0),
{
    if m.rip {
        let n = add64(next, i2u(m.disp));
        proof { lemma_wrap_add(m.disp as int, next as int); }
        return Av::Num(n);
    }
    let b = match m.base { Some(g) => a.r[idx_x(g)], None => Av::Num(0) };
    let x0 = match m.index { Some(g) => a.r[idx_x(g)], None => Av::Num(0) };
    let x = times(x0, m.scale);
    let y = plus(b, x);
    let r = plus_i(y, m.disp);
    proof {
        assert forall|s: MState, r0: u64| #[trigger] regs_ok(a.r@, s.gpr, r0) implies av_ok(r, #[trigger] ea(s, *m, next), r0) by {
            let vb: u64 = match m.base { Some(g) => s.gpr[gpr_index(g) as int], None => 0 };
            let vx: u64 = match m.index { Some(g) => s.gpr[gpr_index(g) as int], None => 0 };
            assert(av_ok(b, vb, r0));
            assert(av_ok(x0, vx, r0));
            assert(av_ok(x, wrap(vx * m.scale), r0));
            assert(av_ok(y, wrap(vb + wrap(vx * m.scale)), r0));
            lemma_wrap_add(vx * m.scale, vb as int);
            lemma_wrap_add(vb + vx * m.scale, m.disp as int);
            assert(0 * m.scale == 0);
        }
    }
    r
}

/// The word at `p`: of a slot, or a constant of the image.
fn load(img: &Image, a: &Ab, p: Av) -> (r: Av)
    requires segs_apart(*img),
    ensures forall|s: MState, r0: u64, x: u64| #[trigger] ab_in(*img, *a, s, r0) && #[trigger] av_ok(p, x, r0) ==> av_ok(r, le_bytes(s.mem, x, 8) as u64, r0),
{
    match p {
        Av::Sp(d) => {
            let mut j: usize = 0;
            while j < a.m.len()
                decreases a.m@.len() - j,
            {
                let q = a.m[j];
                if q.0 == d {
                    proof { assert forall|s: MState, r0: u64, x: u64| #[trigger] ab_in(*img, *a, s, r0) && #[trigger] av_ok(p, x, r0) implies av_ok(q.1, le_bytes(s.mem, x, 8) as u64, r0) by { assert(slot_ok(a.m@[j as int], s.mem, r0)); } }
                    return q.1;
                }
                j += 1;
            }
            Av::Top
        },
        Av::Num(n) => match rom_x(img, n, 8) {
            Some(g) => match g.len {
                RLen::Rom { v, .. } => {
                    proof { assert forall|s: MState, r0: u64, x: u64| #[trigger] ab_in(*img, *a, s, r0) && #[trigger] av_ok(p, x, r0) implies av_ok(Av::Num(v), le_bytes(s.mem, x, 8) as u64, r0) by {
                        let (w, rel) = choose|w: u64, rel: bool| g == #[trigger] rom_rg(*img, n, 8, w, rel) && rom_at(*img, n, 8, w, rel);
                        assert(w == v);
                        lemma_rom8(*img, n, v, rel, s);
                    } }
                    Av::Num(v)
                },
                _ => Av::Top,
            },
            None => Av::Top,
        },
        Av::Top => Av::Top,
    }
}

proof fn lemma_rom8(img: Image, at: u64, v: u64, rel: bool, s: MState)
    requires rom_at(img, at, 8, v, rel), loaded(img, 0, s),
    ensures le_bytes(s.mem, at, 8) == v,
{
    hide(loaded);
    let lay = crate::abi::Layout { base: 0, fs: 0, ret: 0, rsp: 0, stk: 0, ptrs: seq![] };
    crate::tv_rom::lemma_rom(img, at, 8, v, rel, lay, s);
    assert(wrap(0 + v) == v);
    assert(wrap(0 + at) == at);
}

proof fn lemma_read8(s: MState, m: Mem, next: u64)
    ensures read_opnd(s, Opnd::Mem(m), Width::W8, next) matches Some((v, _)) ==> v == le_bytes(s.mem, ea(s, m, next), 8) as u64,
{
    hide(le_bytes);
    hide(ea);
}

/// A 64-bit operand.
fn val8(img: &Image, a: &Ab, o: &Opnd, next: u64) -> (r: Av)
    requires segs_apart(*img),
    ensures forall|s: MState, r0: u64| #[trigger] ab_in(*img, *a, s, r0) ==> (#[trigger] read_opnd(s, *o, Width::W8, next) matches Some((v, _)) ==> av_ok(r, v, r0)),
{
    match o {
        Opnd::Reg(g) => {
            let r = a.r[idx_x(*g)];
            proof { assert forall|s: MState, r0: u64| #[trigger] ab_in(*img, *a, s, r0) implies (#[trigger] read_opnd(s, *o, Width::W8, next) matches Some((v, _)) ==> av_ok(r, v, r0)) by { lemma_wrap_small(s.gpr[gpr_index(*g) as int]); } }
            r
        },
        Opnd::Imm(n) => Av::Num(i2u(*n)),
        Opnd::Mem(m) => {
            let p = ea_v(a, m, next);
            let r = load(img, a, p);
            proof { assert forall|s: MState, r0: u64| #[trigger] ab_in(*img, *a, s, r0) implies (#[trigger] read_opnd(s, *o, Width::W8, next) matches Some((v, _)) ==> av_ok(r, v, r0)) by { assert(regs_ok(a.r@, s.gpr, r0)); assert(av_ok(p, ea(s, *m, next), r0)); lemma_read8(s, *m, next); } }
            r
        },
        _ => Av::Top,
    }
}

/// A 32-bit operand, as MOV leaves it in a register.
fn val4(a: &Ab, o: &Opnd, Ghost(img): Ghost<Image>, Ghost(next): Ghost<u64>) -> (r: Av)
    ensures forall|s: MState, r0: u64| #[trigger] ab_in(img, *a, s, r0) ==> (#[trigger] read_opnd(s, *o, Width::W4, next) matches Some((v, _)) ==> av_ok(r, (v as nat % 0x1_0000_0000) as u64, r0)),
{
    match o {
        Opnd::Reg(g) => match a.r[idx_x(*g)] {
            Av::Num(n) => {
                proof { assert(a.r@[gpr_index(*g) as int] == Av::Num(n)); }
                Av::Num(n % 0x1_0000_0000)
            },
            _ => Av::Top,
        },
        Opnd::Imm(n) => {
            let u = i2u(*n);
            proof { vstd::arithmetic::div_mod::lemma_mod_mod(*n as int, 0x1_0000_0000, 0x1_0000_0000); }
            Av::Num(u % 0x1_0000_0000)
        },
        _ => Av::Top,
    }
}

// ---- a store ----

/// The 8 bytes `e` above the entry's `rsp` and the `w` bytes `d` above it do not meet.
pub open spec fn apart8(e: u64, d: u64, w: u64) -> bool { wrap(e - d) >= w && wrap(d - e) >= 8 }

fn kill(m: &Vec<(u64, Av)>, d: u64, w: u64) -> (r: Vec<(u64, Av)>)
    ensures forall|j: int| 0 <= j < r@.len() ==> m@.contains(#[trigger] r@[j]) && apart8(r@[j].0, d, w),
{
    let mut r: Vec<(u64, Av)> = Vec::new();
    let mut j: usize = 0;
    while j < m.len()
        invariant j <= m@.len(), forall|h: int| 0 <= h < r@.len() ==> m@.contains(#[trigger] r@[h]) && apart8(r@[h].0, d, w),
        decreases m@.len() - j,
    {
        let q = m[j];
        if sub64(q.0, d) >= w && sub64(d, q.0) >= 8 { assert(m@[j as int] == q); r.push(q); }
        j += 1;
    }
    r
}

/// Bytes the store does not name stay, and what was mapped is.
proof fn lemma_put_else(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    ensures (forall|k: int| 0 <= k < n ==> #[trigger] wrap(a + k) != x) ==> put_bytes(m, a, n, v)[x] == m[x], m.dom().contains(x) ==> put_bytes(m, a, n, v).dom().contains(x),
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        lemma_put_else(m1, wrap(a + 1), (n - 1) as nat, v / 0x100, x);
        assert(put_bytes(m, a, n, v) == put_bytes(m1, wrap(a + 1), (n - 1) as nat, v / 0x100));
        if forall|k: int| 0 <= k < n ==> #[trigger] wrap(a + k) != x {
            assert(wrap(a + 0) == a);
            assert forall|k: int| 0 <= k < n - 1 implies #[trigger] wrap(wrap(a + 1) + k) != x by { lemma_wrap_add(a + 1, k); assert(wrap(a + (k + 1)) != x); }
        }
    }
}

proof fn lemma_wrap_ne(a: u64, k: int)
    requires 0 < k < 0x1_0000_0000_0000_0000,
    ensures wrap(a + k) != a,
{
}

/// The word stored reads back.
proof fn lemma_put_word(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires n <= 8,
    ensures le_bytes(put_bytes(m, a, n, v), a, n) == v % p256(n), forall|k: int| 0 <= k < n ==> put_bytes(m, a, n, v).dom().contains(#[trigger] wrap(a + k)),
    decreases n,
{
    lemma_p256(n);
    if n > 0 {
        let (m1, b, u) = (m.insert(a, (v % 0x100) as u8), wrap(a + 1), v / 0x100);
        let q = put_bytes(m1, b, (n - 1) as nat, u);
        assert(put_bytes(m, a, n, v) == q);
        lemma_put_word(m1, b, (n - 1) as nat, u);
        lemma_put_else(m1, b, (n - 1) as nat, u, a);
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] wrap(b + k) != a by { lemma_wrap_add(a + 1, k); lemma_wrap_ne(a, k + 1); }
        assert(q[a] == m1[a]);
        assert(m1.dom().contains(a));
        let p = p256((n - 1) as nat);
        lemma_p256((n - 1) as nat);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(v as int, 0x100, p as int);
        assert forall|k: int| 0 <= k < n implies q.dom().contains(#[trigger] wrap(a + k)) by {
            if k > 0 { lemma_wrap_add(a + 1, k - 1); assert(wrap(b + (k - 1)) == wrap(a + k)); } else { assert(wrap(a + 0) == a); }
        }
    }
}

pub open spec fn p256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 0x100 * p256((n - 1) as nat) }
}

proof fn lemma_p256(n: nat)
    ensures p256(n) > 0, n == 8 ==> p256(n) == 0x1_0000_0000_0000_0000,
    decreases n,
{
    reveal_with_fuel(p256, 9);
    if n > 0 { lemma_p256((n - 1) as nat); }
}

proof fn lemma_apart(r0: u64, e: u64, d: u64, w: u64, k: int, j: int)
    requires apart8(e, d, w), 0 <= k < 8, 0 <= j < w,
    ensures wrap(wrap(r0 + e) + k) != wrap(wrap(r0 + d) + j),
{
    lemma_wrap_add(r0 + e, k);
    lemma_wrap_add(r0 + d, j);
    let m = 0x1_0000_0000_0000_0000int;
    let (x, y) = (r0 + e + k, r0 + d + j);
    if wrap(x) == wrap(y) {
        vstd::arithmetic::div_mod::lemma_mod_equivalence(x, y, m);
        let q = (x - y) / m;
        assert(x - y == m * q) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x - y, m); }
        if j >= k {
            assert(e - d == m * q + (j - k));
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(e - d, m, q, j - k);
        } else {
            assert(d - e == m * (-q) + (k - j)) by (nonlinear_arith) requires e - d == m * q + (j - k);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(d - e, m, -q, k - j);
        }
    }
}

/// A slot off the store.
proof fn lemma_slot_off(q: (u64, Av), m: Map<u64, u8>, r0: u64, d: u64, w: u64, n: nat, v: nat)
    requires slot_ok(q, m, r0), apart8(q.0, d, w), n <= w,
    ensures slot_ok(q, put_bytes(m, wrap(r0 + d), n, v), r0),
{
    let (p, a) = (wrap(r0 + q.0), wrap(r0 + d));
    let m2 = put_bytes(m, a, n, v);
    assert forall|k: int| 0 <= k < 8 implies m2.dom().contains(#[trigger] wrap(p + k)) && m2[wrap(p + k)] == m[wrap(p + k)] by {
        assert forall|j: int| 0 <= j < n implies #[trigger] wrap(a + j) != wrap(p + k) by { lemma_apart(r0, q.0, d, w, k, j); }
        lemma_put_else(m, a, n, v, wrap(p + k));
    }
    lemma_le_same(m, m2, p, 8);
}

/// The slots after a store of at most `w` bytes `d` above the entry's `rsp`; `nv`, if given, is the 8-byte word stored.
fn store(a: &Ab, d: u64, w: u64, nv: Option<Av>) -> (r: Vec<(u64, Av)>)
    ensures forall|m: Map<u64, u8>, r0: u64, n: nat, v: nat| #![trigger put_bytes(m, wrap(r0 + d), n, v)]
        slots_ok(a.m@, m, r0) && n <= w && (nv matches Some(y) ==> n == 8 && v <= u64::MAX && av_ok(y, v as u64, r0)) ==> slots_ok(r@, put_bytes(m, wrap(r0 + d), n, v), r0),
{
    let mut r = kill(&a.m, d, w);
    let ghost r1 = r@;
    if let Some(y) = nv { r.push((d, y)); }
    proof {
        assert forall|m: Map<u64, u8>, r0: u64, n: nat, v: nat| #![trigger put_bytes(m, wrap(r0 + d), n, v)]
            slots_ok(a.m@, m, r0) && n <= w && (nv matches Some(y) ==> n == 8 && v <= u64::MAX && av_ok(y, v as u64, r0)) implies slots_ok(r@, put_bytes(m, wrap(r0 + d), n, v), r0) by {
            assert forall|j: int| 0 <= j < r@.len() implies slot_ok(#[trigger] r@[j], put_bytes(m, wrap(r0 + d), n, v), r0) by {
                if j < r1.len() {
                    assert(r@[j] == r1[j]);
                    let h = choose|h: int| 0 <= h < a.m@.len() && a.m@[h] == r1[j];
                    assert(slot_ok(a.m@[h], m, r0));
                    lemma_slot_off(r@[j], m, r0, d, w, n, v);
                } else {
                    lemma_put_word(m, wrap(r0 + d), 8, v);
                    lemma_p256(8);
                    vstd::arithmetic::div_mod::lemma_small_mod(v, p256(8));
                }
            }
        }
    }
    r
}

} // verus!
