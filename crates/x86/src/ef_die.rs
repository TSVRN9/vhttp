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
use crate::ef_sim::{dies, lemma_io_cat, lemma_run_more, Side};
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
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::rt_more::leads;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::stk::{did, lemma_kept, lemma_kept_sys};
use crate::stk_fx::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
#[cfg(not(verus_keep_ghost))]
use crate::sys::{SYS_EXIT_GROUP, SYS_WRITE};
use crate::tv_fun::code_at;
use crate::tv_mem::RLen;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{rom_at, rom_rg, segs_apart};
use crate::tv_rom::rom_x;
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

pub fn add64(a: u64, b: u64) -> (r: u64)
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
        Av::Num(n) => {
            assert(n as int * k as int <= 0xffff_ffff_ffff_ffff * 0xff) by (nonlinear_arith) requires n <= 0xffff_ffff_ffff_ffff, k <= 0xff;
            Av::Num((n as u128 * k as u128 % 0x1_0000_0000_0000_0000) as u64)
        },
        Av::Sp(_) => if k == 1 { a } else { Av::Top },
        Av::Top => Av::Top,
    }
}

// ---- operands ----

fn ea_v(a: &Ab, m: &Mem, next: u64) -> (r: Av)
    ensures forall|s: MState, r0: u64| #[trigger] regs_ok(a.r@, s.gpr, r0) ==> av_ok(r, #[trigger] ea(s, *m, next), r0),
{
    hide(ea);
    hide(wrap);
    hide(regs_ok);
    if m.rip {
        let n = add64(next, i2u(m.disp));
        proof { lemma_wrap_add(m.disp as int, next as int); reveal(ea); }
        return Av::Num(n);
    }
    let b = match m.base { Some(g) => a.r[idx_x(g)], None => Av::Num(0) };
    let x0 = match m.index { Some(g) => a.r[idx_x(g)], None => Av::Num(0) };
    let x = times(x0, m.scale);
    let y = plus(b, x);
    let r = plus_i(y, m.disp);
    proof {
        assert forall|s: MState, r0: u64| #[trigger] regs_ok(a.r@, s.gpr, r0) implies av_ok(r, #[trigger] ea(s, *m, next), r0) by {
            let vb = at_opt(m.base, s);
            let vx = at_opt(m.index, s);
            lemma_opt(m.base, b, a.r@, s, r0);
            lemma_opt(m.index, x0, a.r@, s, r0);
            assert(av_ok(x, wrap(vx * m.scale), r0));
            assert(av_ok(y, wrap(vb + wrap(vx * m.scale)), r0));
            lemma_ea(s, *m, next);
        }
    }
    r
}

pub open spec fn at_opt(o: Option<Gpr>, s: MState) -> u64 { match o { Some(g) => s.gpr[gpr_index(g) as int], None => 0 } }

proof fn lemma_opt(o: Option<Gpr>, v: Av, r: Seq<Av>, s: MState, r0: u64)
    requires regs_ok(r, s.gpr, r0), v == match o { Some(g) => r[gpr_index(g) as int], None => Av::Num(0) },
    ensures av_ok(v, at_opt(o, s), r0),
{
}

proof fn lemma_ea(s: MState, m: Mem, next: u64)
    requires !m.rip,
    ensures ea(s, m, next) == wrap(wrap(at_opt(m.base, s) + wrap(at_opt(m.index, s) * m.scale)) + m.disp),
{
    let (b, x) = (at_opt(m.base, s) as int, at_opt(m.index, s) * m.scale);
    assert(m.index is None ==> x == 0) by (nonlinear_arith) requires x == at_opt(m.index, s) * m.scale, m.index is None ==> at_opt(m.index, s) == 0;
    lemma_wrap_add(x, b);
    lemma_wrap_add(b + x, m.disp as int);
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
                invariant p == Av::Sp(d),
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
    let lay = crate::abi::Layout { base: 0, fs: 0, ret: 0, rsp: 0, stk: 0, ptrs: seq![], args: seq![] };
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

// ---- one instruction ----

/// The new state is described: the image stays, and the parts are.
proof fn lemma_into(img: Image, a: Ab, b: Ab, s: MState, t: MState, r0: u64)
    requires ab_in(img, a, s, r0), quiet(s, t), state_ok(t), regs_ok(b.r@, t.gpr, r0), slots_ok(b.m@, t.mem, r0), flag_ok(b.cf, t.flags.cf), flag_ok(b.zf, t.flags.zf), t.rip == b.at,
    ensures ab_at(img, b, t, r0),
{
    hide(loaded);
    lemma_kept(img, s, t);
}

proof fn lemma_set(r: Seq<Av>, g: Seq<u64>, r0: u64, k: int, v: Av, x: u64)
    requires regs_ok(r, g, r0), av_ok(v, x, r0), 0 <= k < 16, r.len() == 16, g.len() == 16,
    ensures regs_ok(r.update(k, v), g.update(k, x), r0),
{
    assert forall|i: int| 0 <= i < 16 implies av_ok(#[trigger] r.update(k, v)[i], g.update(k, x)[i], r0) by { if i != k { assert(av_ok(r[i], g[i], r0)); } }
}

/// `rsp` moved, all else as it was.
proof fn lemma_set_rsp(r: Seq<Av>, g: Seq<u64>, h: Seq<u64>, r0: u64, v: Av)
    requires regs_ok(r, g, r0), r.len() == 16, av_ok(v, h[4], r0), forall|i: int| 0 <= i < 16 && i != 4 ==> #[trigger] h[i] == g[i],
    ensures regs_ok(r.update(4, v), h, r0),
{
    assert forall|i: int| 0 <= i < 16 implies av_ok(#[trigger] r.update(4, v)[i], h[i], r0) by { if i != 4 { assert(av_ok(r[i], g[i], r0)); } }
}

fn copy_m(m: &Vec<(u64, Av)>) -> (r: Vec<(u64, Av)>)
    ensures r@ == m@,
{
    let mut r: Vec<(u64, Av)> = Vec::new();
    let mut j: usize = 0;
    while j < m.len()
        invariant j <= m@.len(), r@ == m@.take(j as int),
        decreases m@.len() - j,
    {
        r.push(m[j]);
        j += 1;
        assert(r@ =~= m@.take(j as int));
    }
    assert(r@ =~= m@);
    r
}

/// `a` with register `g` and the flags changed, at `at`.
fn with(a: &Ab, at: u64, g: usize, v: Av, cf: Option<bool>, zf: Option<bool>) -> (b: Ab)
    requires g < 16,
    ensures b.at == at, b.r@ == a.r@.update(g as int, v), b.m@ == a.m@, b.cf == cf, b.zf == zf,
{
    let mut r = a.r;
    r[g] = v;
    assert(r@ =~= a.r@.update(g as int, v));
    Ab { at, r, m: copy_m(&a.m), cf, zf }
}

/// MOV into a whole register, or into its low half, which clears the rest.
fn do_mov(img: &Image, a: &Ab, wide: bool, g: Gpr, src: Opnd, next: u64) -> (b: Ab)
    requires segs_apart(*img), !(src is MemFs),
    ensures one_ok(*img, *a, Instr::Mov { w: if wide { Width::W8 } else { Width::W4 }, dst: Opnd::Reg(g), src }, next, b),
{
    hide(ab_in);
    hide(did);
    hide(read_opnd);
    let v = if wide { val8(img, a, &src, next) } else { val4(a, &src, Ghost(*img), Ghost(next)) };
    let b = with(a, next, idx_x(g), v, a.cf, a.zf);
    let ghost w = if wide { Width::W8 } else { Width::W4 };
    let ghost i = Instr::Mov { w, dst: Opnd::Reg(g), src };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_do_mov(*img, *a, b, fs, w, g, src, s, t, r0, v);
        }
    }
    b
}

proof fn lemma_do_mov(img: Image, a: Ab, b: Ab, fs: u64, w: Width, g: Gpr, src: Opnd, s: MState, t: MState, r0: u64, v: Av)
    requires ab_in(img, a, s, r0), s.rip == b.at, did(fs, Instr::Mov { w, dst: Opnd::Reg(g), src }, s, t), !(src is MemFs), w is W8 || w is W4,
        read_opnd(s, src, w, s.rip) matches Some((x, _)) ==> av_ok(v, if w is W8 { x } else { (x as nat % 0x1_0000_0000) as u64 }, r0),
        b.r@ == a.r@.update(gpr_index(g) as int, v), b.m@ == a.m@, b.cf == a.cf, b.zf == a.zf,
    ensures ab_at(img, b, t, r0),
{
    hide(exec_instr);
    hide(read_opnd);
    hide(loaded);
    hide(av_ok);
    hide(slots_ok);
    let i = Instr::Mov { w, dst: Opnd::Reg(g), src };
    lemma_plain(fs, i, s);
    lemma_mov_gpr(fs, w, g, src, s);
    let x = read_opnd(s, src, w, s.rip)->Some_0.0;
    let k = gpr_index(g) as int;
    lemma_set(a.r@, s.gpr, r0, k, v, merge_gpr(s.gpr[k], w, x));
    lemma_into(img, a, b, s, t, r0);
}

fn do_lea(img: &Image, a: &Ab, g: Gpr, m: Mem, next: u64) -> (b: Ab)
    ensures one_ok(*img, *a, Instr::Lea { w: Width::W8, dst: g, m }, next, b),
{
    hide(did);
    hide(ea);
    hide(loaded);
    let v = ea_v(a, &m, next);
    let b = with(a, next, idx_x(g), v, a.cf, a.zf);
    let ghost i = Instr::Lea { w: Width::W8, dst: g, m };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            assert(av_ok(v, ea(s, m, next), r0));
            lemma_did_plain(fs, i, s, t);
            lemma_did_lea(fs, g, m, s, t);
            lemma_set(a.r@, s.gpr, r0, gpr_index(g) as int, v, ea(s, m, next));
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    b
}

proof fn lemma_did_plain(fs: u64, i: Instr, s: MState, t: MState)
    requires state_ok(s), plain(i), did(fs, i, s, t),
    ensures keeps(i, s, t), !stores(i) ==> t.mem == s.mem,
{
    hide(exec_instr);
    lemma_plain(fs, i, s);
    if !stores(i) { lemma_still(fs, i, s); }
}

proof fn lemma_did_lea(fs: u64, g: Gpr, m: Mem, s: MState, t: MState)
    requires did(fs, Instr::Lea { w: Width::W8, dst: g, m }, s, t),
    ensures t.flags == s.flags, t.gpr == s.gpr.update(gpr_index(g) as int, ea(s, m, s.rip)),
{
    hide(exec_instr);
    hide(ea);
    lemma_lea_gpr(fs, g, m, s);
}

/// The word 8 below `rsp` is written with `v`, and `rsp` is there.
fn pushed(a: &Ab, at: u64, v: Av) -> (b: Option<Ab>)
    ensures b matches Some(b) ==> b.at == at && b.cf == a.cf && b.zf == a.zf && forall|s: MState, t: MState, r0: u64, x: u64|
        #![trigger regs_ok(a.r@, s.gpr, r0), put(s, t, wrap(s.gpr[4] - 8), 8, x as nat)]
        regs_ok(a.r@, s.gpr, r0) && slots_ok(a.m@, s.mem, r0) && av_ok(v, x, r0) && put(s, t, wrap(s.gpr[4] - 8), 8, x as nat) && t.gpr[4] == wrap(s.gpr[4] - 8)
            && (forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r]) ==> regs_ok(b.r@, t.gpr, r0) && slots_ok(b.m@, t.mem, r0),
{
    let p = plus_i(a.r[4], -8);
    let d = match p { Av::Sp(d) => d, _ => return None };
    let m = store(a, d, 8, Some(v));
    let mut r = a.r;
    r[4] = p;
    assert(r@ =~= a.r@.update(4, p));
    let b = Ab { at, r, m, cf: a.cf, zf: a.zf };
    proof {
        assert forall|s: MState, t: MState, r0: u64, x: u64| #![trigger regs_ok(a.r@, s.gpr, r0), put(s, t, wrap(s.gpr[4] - 8), 8, x as nat)]
            regs_ok(a.r@, s.gpr, r0) && slots_ok(a.m@, s.mem, r0) && av_ok(v, x, r0) && put(s, t, wrap(s.gpr[4] - 8), 8, x as nat) && t.gpr[4] == wrap(s.gpr[4] - 8)
                && (forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r]) implies regs_ok(b.r@, t.gpr, r0) && slots_ok(b.m@, t.mem, r0) by {
            assert(av_ok(a.r@[4], s.gpr[4], r0));
            assert(av_ok(p, wrap(s.gpr[4] - 8), r0));
            assert(wrap(s.gpr[4] - 8) == wrap(r0 + d));
            lemma_set_rsp(a.r@, s.gpr, t.gpr, r0, p);
        }
    }
    Some(b)
}

fn do_push(img: &Image, a: &Ab, src: Opnd, next: u64) -> (b: Option<Ab>)
    requires segs_apart(*img),
    ensures b matches Some(b) ==> one_ok(*img, *a, Instr::Push { src }, next, b),
{
    hide(did);
    hide(loaded);
    hide(read_opnd);
    hide(regs_ok);
    hide(slots_ok);
    hide(put);
    hide(wrap);
    let v = val8(img, a, &src, next);
    let b = match pushed(a, next, v) { Some(b) => b, None => return None };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, Instr::Push { src }, s, t) implies ab_at(*img, b, t, r0) by {
            let x = lemma_did_push(fs, src, s, t);
            assert(av_ok(v, x, r0));
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    Some(b)
}

proof fn lemma_did_push(fs: u64, src: Opnd, s: MState, t: MState) -> (x: u64)
    requires state_ok(s), did(fs, Instr::Push { src }, s, t),
    ensures quiet(s, t), state_ok(t), t.rip == s.rip, t.gpr[4] == wrap(s.gpr[4] - 8), forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r],
        t.flags == s.flags, read_opnd(s, src, Width::W8, s.rip) matches Some((v, _)) && v == x, put(s, t, wrap(s.gpr[4] - 8), 8, x as nat),
{
    hide(exec_instr);
    hide(read_opnd);
    lemma_push(fs, src, s);
    lemma_push_val(fs, src, s);
    read_opnd(s, src, Width::W8, s.rip)->Some_0.0
}

/// The address a call or jump goes to, if it is known.
fn target(img: &Image, a: &Ab, t: &Target, next: u64) -> (r: Option<u64>)
    requires segs_apart(*img),
    ensures r matches Some(n) ==> forall|s: MState, r0: u64| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next ==> (#[trigger] target_of(*t, s) matches Some((x, _)) ==> x == n),
{
    match t {
        Target::Direct(n) => Some(*n),
        Target::Ind(o) => match val8(img, a, o, next) { Av::Num(n) => Some(n), _ => None },
    }
}

fn do_call(img: &Image, a: &Ab, t0: Target, next: u64) -> (b: Option<Ab>)
    requires segs_apart(*img),
    ensures b matches Some(b) ==> one_ok(*img, *a, Instr::Call { t: t0 }, next, b),
{
    hide(did);
    hide(loaded);
    hide(target_of);
    hide(regs_ok);
    hide(slots_ok);
    hide(put);
    hide(wrap);
    let to = match target(img, a, &t0, next) { Some(n) => n, None => return None };
    let b = match pushed(a, to, Av::Num(next)) { Some(b) => b, None => return None };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, Instr::Call { t: t0 }, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_call(fs, t0, s, t);
            assert(av_ok(Av::Num(next), s.rip, r0));
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    Some(b)
}

proof fn lemma_did_call(fs: u64, t0: Target, s: MState, t: MState)
    requires state_ok(s), did(fs, Instr::Call { t: t0 }, s, t),
    ensures quiet(s, t), state_ok(t), target_of(t0, s) matches Some((x, _)) && t.rip == x, t.gpr[4] == wrap(s.gpr[4] - 8),
        forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r], t.flags == s.flags, put(s, t, wrap(s.gpr[4] - 8), 8, s.rip as nat),
{
    hide(exec_instr);
    hide(target_of);
    lemma_call(fs, t0, s);
    lemma_call_val(fs, t0, s);
}

/// What JMP, Jcc and RET do.
proof fn lemma_did_jump(fs: u64, i: Instr, s: MState, t: MState)
    requires state_ok(s), did(fs, i, s, t), i is Jmp || i is Jcc || i is Ret,
    ensures quiet(s, t), state_ok(t), t.gpr[4] == wrap(s.gpr[4] + if i is Ret { 8int } else { 0 }), t.flags == s.flags, t.mem == s.mem,
        forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r],
        i matches Instr::Jmp { t: t0 } ==> (target_of(t0, s) matches Some((x, _)) && t.rip == x),
        i is Ret ==> t.rip == le_bytes(s.mem, s.gpr[4], 8) as u64,
        i matches Instr::Jcc { c, t: x } ==> (cond(c, s.flags) matches Some(z) && t.rip == if z { x } else { s.rip }),
{
    hide(exec_instr);
    hide(target_of);
    hide(le_bytes);
    hide(cond);
    lemma_jumps(fs, i, s);
    lemma_jump_val(fs, i, s);
}

/// `a` at `at`, reached by a jump that `f` allows.
proof fn lemma_moved(img: Image, a: Ab, b: Ab, s: MState, t: MState, r0: u64)
    requires ab_in(img, a, s, r0), quiet(s, t), state_ok(t), t.gpr[4] == wrap(s.gpr[4] + 0), t.flags == s.flags, t.mem == s.mem,
        forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r], b.r@ == a.r@, b.m@ == a.m@, b.cf == a.cf, b.zf == a.zf, t.rip == b.at,
    ensures ab_at(img, b, t, r0),
{
    hide(loaded);
    lemma_wrap_small(s.gpr[4]);
    assert(t.gpr =~= s.gpr);
    lemma_into(img, a, b, s, t, r0);
}

fn put_to(a: &Ab, at: u64) -> (b: Ab)
    ensures b.at == at, b.r@ == a.r@, b.m@ == a.m@, b.cf == a.cf, b.zf == a.zf,
{
    Ab { at, r: a.r, m: copy_m(&a.m), cf: a.cf, zf: a.zf }
}

fn do_jmp(img: &Image, a: &Ab, t0: Target, next: u64) -> (b: Option<Ab>)
    requires segs_apart(*img),
    ensures b matches Some(b) ==> one_ok(*img, *a, Instr::Jmp { t: t0 }, next, b),
{
    hide(did);
    hide(loaded);
    hide(target_of);
    hide(regs_ok);
    hide(slots_ok);
    hide(wrap);
    let to = match target(img, a, &t0, next) { Some(n) => n, None => return None };
    let b = put_to(a, to);
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, Instr::Jmp { t: t0 }, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_jump(fs, Instr::Jmp { t: t0 }, s, t);
            lemma_moved(*img, *a, b, s, t, r0);
        }
    }
    Some(b)
}

fn do_ret(img: &Image, a: &Ab, next: u64) -> (b: Option<Ab>)
    requires segs_apart(*img),
    ensures b matches Some(b) ==> one_ok(*img, *a, Instr::Ret, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(le_bytes);
    let p = a.r[4];
    let to = match load(img, a, p) { Av::Num(n) => n, _ => return None };
    let v = plus_i(p, 8);
    let b = with(a, to, 4, v, a.cf, a.zf);
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, Instr::Ret, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_jump(fs, Instr::Ret, s, t);
            assert(av_ok(p, s.gpr[4], r0));
            assert(av_ok(Av::Num(to), le_bytes(s.mem, s.gpr[4], 8) as u64, r0));
            lemma_set_rsp(a.r@, s.gpr, t.gpr, r0, v);
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    Some(b)
}

fn do_pop(img: &Image, a: &Ab, g: Gpr, next: u64) -> (b: Ab)
    requires segs_apart(*img), g != Gpr::Rsp,
    ensures one_ok(*img, *a, Instr::Pop { dst: Opnd::Reg(g) }, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(le_bytes);
    let p = a.r[4];
    let x = load(img, a, p);
    let v = plus_i(p, 8);
    let mut b = with(a, next, 4, v, a.cf, a.zf);
    let k = idx_x(g);
    let mut r = b.r;
    r[k] = x;
    b.r = r;
    assert(b.r@ =~= a.r@.update(4, v).update(k as int, x));
    proof {
        reveal(one_ok);
        let i = Instr::Pop { dst: Opnd::Reg(g) };
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_pop(fs, g, s, t);
            assert(av_ok(p, s.gpr[4], r0));
            let u = t.gpr.update(k as int, s.gpr[k as int]);
            lemma_set_rsp(a.r@, s.gpr, u, r0, v);
            lemma_set(a.r@.update(4, v), u, r0, k as int, x, t.gpr[k as int]);
            assert(u.update(k as int, t.gpr[k as int]) =~= t.gpr);
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    b
}

proof fn lemma_did_pop(fs: u64, g: Gpr, s: MState, t: MState)
    requires state_ok(s), did(fs, Instr::Pop { dst: Opnd::Reg(g) }, s, t), g != Gpr::Rsp,
    ensures quiet(s, t), state_ok(t), t.rip == s.rip, t.gpr[4] == wrap(s.gpr[4] + 8), forall|r: int| 0 <= r < 16 && r != 4 && r != gpr_index(g) ==> #[trigger] t.gpr[r] == s.gpr[r],
        t.flags == s.flags, t.mem == s.mem, t.gpr[gpr_index(g) as int] == le_bytes(s.mem, s.gpr[4], 8) as u64, gpr_index(g) != 4,
{
    hide(exec_instr);
    hide(le_bytes);
    lemma_pop(fs, g, s);
    lemma_pop_val(fs, g, s);
}

/// ADD, SUB or CMP of a whole register and a constant.
fn do_alu(img: &Image, a: &Ab, op: Alu, g: Gpr, n: i64, next: u64) -> (b: Ab)
    requires op is Add || op is Sub || op is Cmp,
    ensures one_ok(*img, *a, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    let k = idx_x(g);
    let x = a.r[k];
    let c = i2u(n);
    let v = match op { Alu::Add => plus_i(x, n), Alu::Sub => minus_i(x, n), _ => x };
    let (cf, zf) = match (op, x) { (Alu::Sub | Alu::Cmp, Av::Num(y)) => (Some(y < c), Some(y == c)), _ => (None, None) };
    let b = with(a, next, k, v, cf, zf);
    let ghost i = Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_plain(fs, i, s, t);
            lemma_did_alu(fs, op, g, n, s, t);
            let y = s.gpr[k as int];
            assert(av_ok(x, y, r0));
            assert(s.gpr.update(k as int, y) =~= s.gpr);
            lemma_set(a.r@, s.gpr, r0, k as int, v, t.gpr[k as int]);
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    b
}

proof fn lemma_did_alu(fs: u64, op: Alu, g: Gpr, n: i64, s: MState, t: MState)
    requires op is Add || op is Sub || op is Cmp, did(fs, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, s, t),
    ensures ({
        let a = s.gpr[gpr_index(g) as int];
        &&& t.gpr == if op is Cmp { s.gpr } else { s.gpr.update(gpr_index(g) as int, wrap(if op is Sub { a - n } else { a + n })) }
        &&& !(op is Add) ==> t.flags.cf == Some(a < wrap(n as int)) && t.flags.zf == Some(a == wrap(n as int))
    }),
{
    hide(exec_instr);
    lemma_alu_val(fs, op, g, n, s);
}

fn do_inc(img: &Image, a: &Ab, g: Gpr, next: u64) -> (b: Ab)
    ensures one_ok(*img, *a, Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(g) }, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    let k = idx_x(g);
    let v = plus_i(a.r[k], 1);
    let zf = match v { Av::Num(n) => Some(n == 0), _ => None };
    let b = with(a, next, k, v, a.cf, zf);
    let ghost i = Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(g) };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_plain(fs, i, s, t);
            lemma_did_inc(fs, g, s, t);
            assert(av_ok(a.r@[k as int], s.gpr[k as int], r0));
            lemma_set(a.r@, s.gpr, r0, k as int, v, t.gpr[k as int]);
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    b
}

proof fn lemma_did_inc(fs: u64, g: Gpr, s: MState, t: MState)
    requires did(fs, Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(g) }, s, t),
    ensures ({
        let r = wrap(s.gpr[gpr_index(g) as int] + 1);
        t.gpr == s.gpr.update(gpr_index(g) as int, r) && t.flags.cf == s.flags.cf && t.flags.zf == Some(r == 0)
    }),
{
    hide(exec_instr);
    lemma_inc_val(fs, g, s);
}

/// The memory operand of a store the checker follows, its width at most, and the word stored if it is a whole one.
pub open spec fn mem_dst(i: Instr) -> Option<Mem> {
    match i { Instr::Mov { dst: Opnd::Mem(m), .. } | Instr::Sse { dst: Opnd::Mem(m), .. } => Some(m), _ => None }
}

fn do_store(img: &Image, a: &Ab, i: Instr, m: Mem, next: u64) -> (b: Option<Ab>)
    requires segs_apart(*img), mem_dst(i) == Some(m),
    ensures b matches Some(b) ==> one_ok(*img, *a, i, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(ea);
    hide(read_opnd);
    let d = match ea_v(a, &m, next) { Av::Sp(d) => d, _ => return None };
    let (nv, mov) = match i {
        Instr::Mov { w: Width::W8, src, .. } => match src { Opnd::MemFs(_) => return None, _ => (Some(val8(img, a, &src, next)), true) },
        Instr::Mov { .. } => (None, true),
        _ => (None, false),
    };
    let w = if nv.is_some() { 8 } else { 16 };
    let m2 = store(a, d, w, nv);
    let b = Ab { at: next, r: a.r, m: m2, cf: if mov { a.cf } else { None }, zf: if mov { a.zf } else { None } };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_did_plain(fs, i, s, t);
            assert(regs_ok(a.r@, s.gpr, r0));
            assert(av_ok(Av::Sp(d), ea(s, m, next), r0));
            let (n, v) = lemma_did_store(fs, i, m, s, t);
            assert(slots_ok(b.m@, t.mem, r0));
            assert forall|r: int| 0 <= r < 16 implies #[trigger] t.gpr[r] == s.gpr[r] by { assert(!writes(i, r)); }
            assert(t.gpr =~= s.gpr);
            lemma_into(*img, *a, b, s, t, r0);
        }
    }
    Some(b)
}

proof fn lemma_did_store(fs: u64, i: Instr, m: Mem, s: MState, t: MState) -> (r: (nat, nat))
    requires did(fs, i, s, t), mem_dst(i) == Some(m),
    ensures t.mem == put_bytes(s.mem, ea(s, m, s.rip), r.0, r.1), r.0 <= 16, i is Mov ==> t.flags == s.flags,
        i matches Instr::Mov { w: Width::W8, src, .. } ==> !(src is MemFs) ==> r.0 == 8 && r.1 <= u64::MAX && (read_opnd(s, src, Width::W8, s.rip) matches Some((v, _)) && r.1 == v),
{
    hide(exec_instr);
    hide(ea);
    hide(put_bytes);
    hide(read_opnd);
    match i {
        Instr::Mov { w, src, .. } => {
            lemma_mov_mem(fs, w, m, src, s);
            (width_bytes(w), crate::grp_mov::mov_src(fs, s, src, w)->Some_0.0 as nat)
        },
        _ => {
            lemma_sse_mem(fs, i, s);
            choose|n: nat, v: nat| n <= 16 && #[trigger] put(s, t, ea(s, m, s.rip), n, v)
        },
    }
}

/// Any other instruction that goes on and does not store: what it writes is not known.
/// The registers of `a`, those that `i` writes with nothing known.
fn tops(a: &Ab, i: &Instr) -> (r: [Av; 16])
    ensures forall|h: int| 0 <= h < 16 ==> #[trigger] r@[h] == if writes(*i, h) { Av::Top } else { a.r@[h] },
{
    hide(writes);
    let mut r = a.r;
    let mut j: usize = 0;
    while j < 16
        invariant j <= 16, forall|h: int| 0 <= h < 16 ==> #[trigger] r@[h] == if h < j && writes(*i, h) { Av::Top } else { a.r@[h] },
        decreases 16 - j,
    {
        if writes_x(i, j) { r[j] = Av::Top; }
        j += 1;
    }
    r
}

fn do_plain(img: &Image, a: &Ab, i: &Instr, next: u64) -> (b: Ab)
    requires plain(*i), !stores(*i),
    ensures one_ok(*img, *a, *i, next, b),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(writes);
    hide(plain);
    hide(stores);
    let r = tops(a, i);
    let b = Ab { at: next, r, m: copy_m(&a.m), cf: None, zf: None };
    proof {
        reveal(one_ok);
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, *i, s, t) implies ab_at(*img, b, t, r0) by {
            lemma_do_plain(*img, *a, b, fs, *i, s, t, r0);
        }
    }
    b
}

proof fn lemma_do_plain(img: Image, a: Ab, b: Ab, fs: u64, i: Instr, s: MState, t: MState, r0: u64)
    requires ab_in(img, a, s, r0), s.rip == b.at, did(fs, i, s, t), plain(i), !stores(i), forall|h: int| 0 <= h < 16 ==> #[trigger] b.r@[h] == if writes(i, h) { Av::Top } else { a.r@[h] },
        b.m@ == a.m@, b.cf is None, b.zf is None,
    ensures ab_at(img, b, t, r0),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(writes);
    hide(plain);
    hide(stores);
    lemma_did_plain(fs, i, s, t);
    assert forall|h: int| 0 <= h < 16 implies av_ok(#[trigger] b.r@[h], t.gpr[h], r0) by { if !writes(i, h) { assert(t.gpr[h] == s.gpr[h]); assert(av_ok(a.r@[h], s.gpr[h], r0)); } }
    lemma_into(img, a, b, s, t, r0);
}

/// A condition the known flags decide.
fn decide(a: &Ab, c: Cond) -> (r: Option<bool>)
    ensures r matches Some(b) ==> forall|f: Flags| flag_ok(a.cf, f.cf) && flag_ok(a.zf, f.zf) ==> #[trigger] cond(c, f) == Some(b),
{
    match c {
        Cond::B => a.cf,
        Cond::Ae => match a.cf { Some(x) => Some(!x), None => None },
        Cond::E => a.zf,
        Cond::Ne => match a.zf { Some(x) => Some(!x), None => None },
        _ => None,
    }
}

fn do_jcc(img: &Image, a: &Ab, c: Cond, x: u64, next: u64) -> (r: Vec<Ab>)
    ensures some_ok(*img, *a, Instr::Jcc { c, t: x }, next, r@),
{
    hide(did);
    hide(loaded);
    hide(slots_ok);
    hide(regs_ok);
    hide(cond);
    hide(wrap);
    let z = decide(a, c);
    let mut v: Vec<Ab> = Vec::new();
    if z != Some(false) { v.push(put_to(a, x)); }
    if z != Some(true) { v.push(put_to(a, next)); }
    proof {
        reveal(some_ok);
        let i = Instr::Jcc { c, t: x };
        assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(*img, *a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies
            exists|j: int| 0 <= j < v@.len() && ab_at(*img, #[trigger] v@[j], t, r0) by {
            lemma_did_jump(fs, i, s, t);
            let j = if t.rip == x && z != Some(false) { 0 } else { v@.len() - 1 };
            assert(v@[j].at == t.rip);
            lemma_moved(*img, *a, v@[j], s, t, r0);
        }
    }
    v
}

proof fn lemma_one_some(img: Image, a: Ab, i: Instr, next: u64, b: Ab)
    requires one_ok(img, a, i, next, b),
    ensures some_ok(img, a, i, next, seq![b]),
{
    hide(did);
    hide(ab_in);
    reveal(one_ok);
    reveal(some_ok);
    assert forall|fs: u64, s: MState, r0: u64, t: MState| #[trigger] ab_in(img, a, s, r0) && s.rip == next && #[trigger] did(fs, i, s, t) implies
        exists|j: int| 0 <= j < seq![b].len() && ab_at(img, #[trigger] seq![b][j], t, r0) by { assert(ab_at(img, seq![b][0], t, r0)); }
}

/// The states after `i`, no system call; `None` if the checker does not follow it.
fn after(img: &Image, a: &Ab, i: Instr, next: u64) -> (r: Option<Vec<Ab>>)
    requires segs_apart(*img),
    ensures r matches Some(v) ==> some_ok(*img, *a, i, next, v@),
{
    hide(segs_apart);
    hide(plain);
    hide(stores);
    let b = match i {
        Instr::Jcc { c, t } => return Some(do_jcc(img, a, c, t, next)),
        Instr::Ud2 => {
            let v: Vec<Ab> = Vec::new();
            proof { lemma_ud2(*img, *a, next, v@); }
            return Some(v);
        },
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src } => if matches!(src, Opnd::MemFs(_)) { return None } else { do_mov(img, a, true, g, src, next) },
        Instr::Mov { w: Width::W4, dst: Opnd::Reg(g), src } => if matches!(src, Opnd::MemFs(_)) { return None } else { do_mov(img, a, false, g, src, next) },
        Instr::Mov { dst: Opnd::Mem(m), .. } | Instr::Sse { dst: Opnd::Mem(m), .. } => match do_store(img, a, i, m, next) { Some(b) => b, None => return None },
        Instr::Lea { w: Width::W8, dst, m } => do_lea(img, a, dst, m, next),
        Instr::Push { src } => match do_push(img, a, src, next) { Some(b) => b, None => return None },
        Instr::Pop { dst: Opnd::Reg(g) } => if matches!(g, Gpr::Rsp) { return None } else { do_pop(img, a, g, next) },
        Instr::Call { t } => match do_call(img, a, t, next) { Some(b) => b, None => return None },
        Instr::Jmp { t } => match do_jmp(img, a, t, next) { Some(b) => b, None => return None },
        Instr::Ret => match do_ret(img, a, next) { Some(b) => b, None => return None },
        Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) } if matches!(op, Alu::Add | Alu::Sub | Alu::Cmp) => do_alu(img, a, op, g, n, next),
        Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(g) } => do_inc(img, a, g, next),
        _ => if plain_x(&i) && !stores_x(&i) { do_plain(img, a, &i, next) } else { return None },
    };
    let mut v: Vec<Ab> = Vec::new();
    let ghost b0 = b;
    v.push(b);
    proof { lemma_one_some(*img, *a, i, next, b0); assert(v@ =~= seq![b0]); }
    Some(v)
}

proof fn lemma_ud2(img: Image, a: Ab, next: u64, v: Seq<Ab>)
    ensures some_ok(img, a, Instr::Ud2, next, v),
{
    reveal(some_ok);
}

// ---- the run ----

/// The image's instruction at `at` is `i`, `l` bytes long.
#[verifier::opaque]
pub open spec fn code_is(img: Image, at: u64, i: Instr, l: nat) -> bool {
    exists|bs: Seq<u8>| bs.len() == 15 && #[trigger] holds(img, at, bs) && dec(bs, at) == Some((i, l))
}

pub fn fetch(img: &Image, at: u64) -> (r: Option<(Instr, u64)>)
    ensures r matches Some((i, next)) ==> exists|l: nat| #[trigger] code_is(*img, at, i, l) && l <= 15 && next == wrap(at + l),
{
    hide(holds);
    hide(dec);
    let bs = match code_at(img, at, 15) { Some(v) => v, None => return None };
    if bs.len() != 15 || !holds_x(img, at, bs.as_slice()) { return None; }
    let (i, l) = match decode(bs.as_slice(), at) { Some(x) => x, None => return None };
    if l > 15 { return None; }
    proof { reveal(code_is); assert(code_is(*img, at, i, l as nat)); }
    Some((i, add64(at, l as u64)))
}

/// It is what a run decodes there.
pub proof fn lemma_code_is(img: Image, c: Ctx, s: MState, i: Instr, l: nat)
    requires code_is(img, s.rip, i, l), loaded(img, 0, s), c.code == code_of(img, 0),
    ensures dec(window(c, s), s.rip) == Some((i, l)),
{
    hide(dec);
    hide(holds);
    hide(loaded);
    reveal(code_is);
    let bs = choose|bs: Seq<u8>| bs.len() == 15 && #[trigger] holds(img, s.rip, bs) && dec(bs, s.rip) == Some((i, l));
    let z = Fix { ctx: c, e: arbitrary(), ret: 0, rsp0: 0, sp: 0, at: s.rip, bs };
    assert(wrap(0 + s.rip) == s.rip);
    lemma_holds(img, s.rip, z, 0, s);
    lemma_fetch(z, s, 0);
    assert(at15(bs, 0) =~= bs);
}

proof fn lemma_rip_in(img: Image, a: Ab, s: MState, r0: u64, next: u64)
    requires ab_at(img, a, s, r0),
    ensures ab_in(img, a, at_rip(s, next), r0),
{
    let s1 = at_rip(s, next);
    lemma_kept(img, s, s1);
}

/// An instruction that is no system call: `a` is good if all that can follow is.
#[verifier::spinoff_prover]
proof fn lemma_step(img: Image, a: Ab, i: Instr, l: nat, bs: Seq<Ab>)
    requires code_is(img, a.at, i, l), !(i is Syscall), some_ok(img, a, i, wrap(a.at + l), bs), forall|j: int| 0 <= j < bs.len() ==> good(img, #[trigger] bs[j]),
    ensures good(img, a),
{
    hide(exec_instr);
    hide(dec);
    hide(ab_in);
    hide(io_of);
    reveal(good);
    let next = wrap(a.at + l);
    assert forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, r0: u64, k: nat, n: nat| #![trigger ab_at(img, a, s, r0), run(c, e, s, ret, rsp0, k, n)]
        env_ok(e) && c.code == code_of(img, 0) && ab_at(img, a, s, r0) implies dying(io_of(run(c, e, s, ret, rsp0, k, n).calls)) by {
        lemma_no_io();
        if !(s.rip == ret && s.gpr[4] == wrap(rsp0 + 8)) && n > 0 {
            assert(loaded(img, 0, s)) by { reveal(ab_in); }
            lemma_code_is(img, c, s, i, l);
            let s1 = at_rip(s, next);
            lemma_rip_in(img, a, s, r0, next);
            if let Some((t, _)) = exec_instr(c.fs, i, s1) {
                reveal(some_ok);
                assert(did(c.fs, i, s1, t));
                let j = choose|j: int| 0 <= j < bs.len() && ab_at(img, #[trigger] bs[j], t, r0);
                assert(good(img, bs[j]));
                let r = run(c, e, t, ret, rsp0, k, (n - 1) as nat);
                assert(dying(io_of(r.calls)));
            }
        }
    }
}

proof fn lemma_no_io()
    ensures dying(io_of(seq![])),
{
}

/// What write(2, ..) and exit_group(101) exchange.
proof fn lemma_one_io(s: MState, t: MState, rest: Seq<(MState, MState)>)
    requires dying(io_of(rest)),
    ensures s.gpr[0] == SYS_WRITE && int_of(s.gpr[7]) == 2 ==> dying(io_of(seq![(s, t)] + rest)),
        s.gpr[0] == SYS_EXIT_GROUP && int_of(s.gpr[7]) == 101 && rest.len() == 0 ==> dying(io_of(seq![(s, t)] + rest)),
{
    let one = seq![(s, t)];
    lemma_io_cat(one, rest);
    assert(one.drop_last() =~= seq![]);
    assert(one.last() == (s, t));
    if s.gpr[0] == SYS_WRITE || s.gpr[0] == SYS_EXIT_GROUP {
        let x = io_abs(s, t)->Some_0;
        assert(io_of(one) == io_of(one.drop_last()).push(x));
        assert(io_of(one) =~= seq![x]);
        let io = io_of(one + rest);
        assert(io =~= seq![x] + io_of(rest));
        assert(x.0.nr == s.gpr[0] && x.0.args.len() > 0 && x.0.args[0] == int_of(s.gpr[7]));
        assert forall|j: int| 1 <= j < io.len() implies io[j] == #[trigger] io_of(rest)[j - 1] by {}
        if rest.len() == 0 { assert(io_of(rest) =~= seq![]); }
        if s.gpr[0] == SYS_WRITE && int_of(s.gpr[7]) == 2 || s.gpr[0] == SYS_EXIT_GROUP && rest.len() == 0 && int_of(s.gpr[7]) == 101 {
            assert forall|j: int| 0 <= j < io.len() implies {
                let c = (#[trigger] io[j]).0;
                c.args.len() > 0 && (c.nr == SYS_WRITE && c.args[0] == 2 || c.nr == SYS_EXIT_GROUP && c.args[0] == 101 && j == io.len() - 1)
            } by { if j > 0 { assert(io[j] == io_of(rest)[j - 1]); } }
        }
    }
}

/// After write(2): `rax`, `rcx`, `r11` and the flags are not known; memory is as it was.
fn do_write(img: &Image, a: &Ab, next: u64) -> (b: Ab)
    ensures forall|s: MState, r0: u64, t: MState| #![trigger ab_in(*img, *a, s, r0), sys_post(s, t)]
        ab_in(*img, *a, s, r0) && s.rip == next && s.gpr[0] == SYS_WRITE && sys_pre(s) && state_ok(t) && sys_ret(s, t) && sys_post(s, t) ==> ab_at(*img, b, t, r0),
{
    let mut r = a.r;
    r[0] = Av::Top;
    r[1] = Av::Top;
    r[11] = Av::Top;
    let b = Ab { at: next, r, m: copy_m(&a.m), cf: None, zf: None };
    proof {
        assert forall|s: MState, r0: u64, t: MState| #![trigger ab_in(*img, *a, s, r0), sys_post(s, t)]
            ab_in(*img, *a, s, r0) && s.rip == next && s.gpr[0] == SYS_WRITE && sys_pre(s) && state_ok(t) && sys_ret(s, t) && sys_post(s, t) implies ab_at(*img, b, t, r0) by {
            lemma_do_write(*img, *a, b, s, t, r0);
        }
    }
    b
}

proof fn lemma_do_write(img: Image, a: Ab, b: Ab, s: MState, t: MState, r0: u64)
    requires ab_in(img, a, s, r0), s.rip == b.at, s.gpr[0] == SYS_WRITE, sys_pre(s), state_ok(t), sys_ret(s, t), sys_post(s, t),
        forall|h: int| 0 <= h < 16 ==> #[trigger] b.r@[h] == if h == 0 || h == 1 || h == 11 { Av::Top } else { a.r@[h] }, b.m@ == a.m@, b.cf is None, b.zf is None,
    ensures ab_at(img, b, t, r0),
{
    hide(loaded);
    hide(sys_pre);
    lemma_kept_sys(img, s, t);
    assert(outputs(s).len() == 0);
    assert(mem_frame(s, t));
    assert forall|h: int| 0 <= h < 16 implies av_ok(#[trigger] b.r@[h], t.gpr[h], r0) by { if !(h == 0 || h == 1 || h == 11) { assert(t.gpr[h] == s.gpr[h]); assert(av_ok(a.r@[h], s.gpr[h], r0)); } }
    assert forall|j: int| 0 <= j < b.m@.len() implies slot_ok(#[trigger] b.m@[j], t.mem, r0) by {
        let q = a.m@[j];
        assert(slot_ok(q, s.mem, r0));
        let p = wrap(r0 + q.0);
        assert forall|k: int| 0 <= k < 8 implies t.mem.dom().contains(#[trigger] wrap(p + k)) && s.mem[wrap(p + k)] == t.mem[wrap(p + k)] by {}
        lemma_le_same(s.mem, t.mem, p, 8);
    }
}

/// A write to stderr goes on.
#[verifier::spinoff_prover]
proof fn lemma_write(img: Image, a: Ab, l: nat, b: Ab)
    requires code_is(img, a.at, Instr::Syscall, l), a.r@[0] == Av::Num(SYS_WRITE), a.r@[7] matches Av::Num(n) && int_of(n) == 2, good(img, b),
        forall|s: MState, r0: u64, t: MState| #![trigger ab_in(img, a, s, r0), sys_post(s, t)]
            ab_in(img, a, s, r0) && s.rip == wrap(a.at + l) && s.gpr[0] == SYS_WRITE && sys_pre(s) && state_ok(t) && sys_ret(s, t) && sys_post(s, t) ==> ab_at(img, b, t, r0),
    ensures good(img, a),
{
    hide(exec_instr);
    hide(dec);
    hide(ab_in);
    hide(io_of);
    hide(sys_pre);
    hide(sys_post);
    hide(sys_ret);
    reveal(good);
    let next = wrap(a.at + l);
    assert forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, r0: u64, k: nat, n: nat| #![trigger ab_at(img, a, s, r0), run(c, e, s, ret, rsp0, k, n)]
        env_ok(e) && c.code == code_of(img, 0) && ab_at(img, a, s, r0) implies dying(io_of(run(c, e, s, ret, rsp0, k, n).calls)) by {
        lemma_no_io();
        if !(s.rip == ret && s.gpr[4] == wrap(rsp0 + 8)) && n > 0 {
            lemma_regs07(img, a, s, r0);
            lemma_code_is(img, c, s, Instr::Syscall, l);
            let s1 = at_rip(s, next);
            lemma_rip_in(img, a, s, r0, next);
            if sys_pre(s1) {
                let t = (e.ans)(k, s1);
                assert(sys_post(s1, t));
                assert(ab_at(img, b, t, r0));
                let r = run(c, e, t, ret, rsp0, k + 1, (n - 1) as nat);
                lemma_one_io(s1, t, r.calls);
            }
        }
    }
}

proof fn lemma_regs07(img: Image, a: Ab, s: MState, r0: u64)
    requires ab_in(img, a, s, r0),
    ensures loaded(img, 0, s), a.r@[0] matches Av::Num(n) ==> s.gpr[0] == n, a.r@[7] matches Av::Num(n) ==> s.gpr[7] == n,
{
    assert(av_ok(a.r@[0], s.gpr[0], r0));
    assert(av_ok(a.r@[7], s.gpr[7], r0));
}

/// The exit with 101 is the last exchange, when what stands after it faults.
#[verifier::spinoff_prover]
proof fn lemma_exit(img: Image, a: Ab, l: nat, l2: nat)
    requires code_is(img, a.at, Instr::Syscall, l), a.r@[0] == Av::Num(SYS_EXIT_GROUP), a.r@[7] matches Av::Num(n) && int_of(n) == 101,
        code_is(img, wrap(a.at + l), Instr::Ud2, l2),
    ensures good(img, a),
{
    hide(dec);
    hide(ab_in);
    hide(io_of);
    hide(sys_pre);
    hide(sys_post);
    hide(sys_ret);
    hide(loaded);
    reveal(good);
    let next = wrap(a.at + l);
    assert forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, r0: u64, k: nat, n: nat| #![trigger ab_at(img, a, s, r0), run(c, e, s, ret, rsp0, k, n)]
        env_ok(e) && c.code == code_of(img, 0) && ab_at(img, a, s, r0) implies dying(io_of(run(c, e, s, ret, rsp0, k, n).calls)) by {
        lemma_no_io();
        if !(s.rip == ret && s.gpr[4] == wrap(rsp0 + 8)) && n > 0 {
            lemma_regs07(img, a, s, r0);
            lemma_code_is(img, c, s, Instr::Syscall, l);
            let s1 = at_rip(s, next);
            lemma_kept(img, s, s1);
            if sys_pre(s1) {
                let t = (e.ans)(k, s1);
                assert(sys_ret(s1, t) && sys_post(s1, t));
                lemma_kept_sys(img, s1, t);
                assert(t.rip == next) by { reveal(sys_ret); }
                lemma_code_is(img, c, t, Instr::Ud2, l2);
                let r = run(c, e, t, ret, rsp0, k + 1, (n - 1) as nat);
                assert(step(c, t) is None);
                assert(r.calls.len() == 0);
                lemma_one_io(s1, t, r.calls);
            }
        }
    }
}

/// From `at`, with the image loaded, all a run does is die.
pub open spec fn dies_at(img: Image, at: u64) -> bool {
    forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, k: nat, n: nat|
        env_ok(e) && c.code == code_of(img, 0) && state_ok(s) && loaded(img, 0, s) && s.rip == at ==> dying(io_of((#[trigger] run(c, e, s, ret, rsp0, k, n)).calls))
}

proof fn lemma_known(img: Image, a: Ab)
    requires dies_at(img, a.at),
    ensures good(img, a),
{
    hide(run);
    hide(io_of);
    hide(loaded);
    hide(dying);
    hide(ab_in);
    reveal(good);
    assert forall|s: MState, r0: u64| #[trigger] ab_in(img, a, s, r0) implies state_ok(s) && loaded(img, 0, s) by { reveal(ab_in); }
}

/// Every state of `v` good makes `a` good.
pub open spec fn enough(img: Image, a: Ab, v: Seq<Ab>) -> bool { (forall|j: int| 0 <= j < v.len() ==> good(img, #[trigger] v[j])) ==> good(img, a) }

/// The system call at `a.at`: a write to stderr, or the exit with 101 and UD2 after it.
fn do_sys(img: &Image, a: &Ab, next: u64) -> (r: Option<Vec<Ab>>)
    requires exists|l: nat| #[trigger] code_is(*img, a.at, Instr::Syscall, l) && next == wrap(a.at + l),
    ensures r matches Some(v) ==> enough(*img, *a, v@),
{
    hide(sys_pre);
    hide(sys_post);
    hide(sys_ret);
    hide(ab_in);
    let ghost l = choose|l: nat| #[trigger] code_is(*img, a.at, Instr::Syscall, l) && next == wrap(a.at + l);
    let (n, f) = match (a.r[0], a.r[7]) { (Av::Num(n), Av::Num(f)) => (n, f % 0x1_0000_0000), _ => return None };
    let mut v: Vec<Ab> = Vec::new();
    if n == SYS_WRITE && f == 2 {
        let b = do_write(img, a, next);
        let ghost b0 = b;
        v.push(b);
        proof { if forall|j: int| 0 <= j < v@.len() ==> good(*img, #[trigger] v@[j]) { assert(v@[0] == b0); lemma_write(*img, *a, l, b0); } }
        return Some(v);
    }
    if n != SYS_EXIT_GROUP || f != 101 { return None; }
    match fetch(img, next) {
        Some((Instr::Ud2, _)) => {
            proof { let l2 = choose|l2: nat| #[trigger] code_is(*img, next, Instr::Ud2, l2); lemma_exit(*img, *a, l, l2); }
            Some(v)
        },
        _ => None,
    }
}

/// The states after `a`.
fn next_of(img: &Image, a: &Ab) -> (r: Option<Vec<Ab>>)
    requires segs_apart(*img),
    ensures r matches Some(v) ==> enough(*img, *a, v@),
{
    hide(segs_apart);
    let (i, next) = match fetch(img, a.at) { Some(x) => x, None => return None };
    if matches!(i, Instr::Syscall) { return do_sys(img, a, next); }
    let ghost l = choose|l: nat| #[trigger] code_is(*img, a.at, i, l) && next == wrap(a.at + l);
    let v = match after(img, a, i, next) { Some(v) => v, None => return None };
    proof { if forall|j: int| 0 <= j < v@.len() ==> good(*img, #[trigger] v@[j]) { lemma_step(*img, *a, i, l, v@); } }
    Some(v)
}

fn is_in(v: &Vec<u64>, n: usize, x: u64) -> (r: bool)
    requires n <= v@.len(),
    ensures r ==> exists|j: int| 0 <= j < n && v@[j] == x,
{
    let mut j: usize = 0;
    while j < n
        invariant n <= v@.len(),
        decreases n - j,
    {
        if v[j] == x { return true; }
        j += 1;
    }
    false
}

/// Whether a run from `at` dies, in at most `fuel` of the checker's steps; the first `n` of `es` are known to.
fn check_one(img: &Image, es: &Vec<u64>, n: usize, at: u64, fuel: u64) -> (r: bool)
    requires segs_apart(*img), n <= es@.len(), forall|j: int| 0 <= j < n ==> dies_at(*img, #[trigger] es@[j]),
    ensures r ==> dies_at(*img, at),
{
    hide(segs_apart);
    hide(dies_at);
    let mut r = [Av::Top; 16];
    r[4] = Av::Sp(0);
    let a0 = Ab { at, r, m: Vec::new(), cf: None, zf: None };
    let mut todo: Vec<Ab> = Vec::new();
    let ghost g0 = a0;
    todo.push(a0);
    proof { assert(todo@[0] == g0); }
    let mut left = fuel;
    while todo.len() > 0
        invariant segs_apart(*img), n <= es@.len(), forall|j: int| 0 <= j < n ==> dies_at(*img, #[trigger] es@[j]),
            (forall|j: int| 0 <= j < todo@.len() ==> good(*img, #[trigger] todo@[j])) ==> good(*img, g0),
        decreases left,
    {
        if left == 0 { return false; }
        left -= 1;
        let ghost was = todo@;
        let a = match todo.pop() { Some(a) => a, None => return false };
        let ghost cut = todo@;
        if is_in(es, n, a.at) {
            proof {
                lemma_known(*img, a);
                if forall|j: int| 0 <= j < cut.len() ==> good(*img, #[trigger] cut[j]) { lemma_back(*img, was, cut, a); }
            }
            continue;
        }
        let mut v = match next_of(img, &a) { Some(v) => v, None => return false };
        let ghost v0 = v@;
        todo.append(&mut v);
        proof {
            let all = todo@;
            assert(all =~= cut + v0);
            if forall|j: int| 0 <= j < all.len() ==> good(*img, #[trigger] all[j]) {
                assert forall|j: int| 0 <= j < v0.len() implies good(*img, #[trigger] v0[j]) by { assert(all[cut.len() + j] == v0[j]); }
                assert forall|j: int| 0 <= j < cut.len() implies good(*img, #[trigger] cut[j]) by { assert(all[j] == cut[j]); }
                lemma_back(*img, was, cut, a);
            }
        }
    }
    proof { lemma_fresh(*img, g0); }
    true
}

proof fn lemma_back(img: Image, was: Seq<Ab>, cut: Seq<Ab>, a: Ab)
    requires was.len() > 0, a == was.last(), cut == was.drop_last(), good(img, a), forall|j: int| 0 <= j < cut.len() ==> good(img, #[trigger] cut[j]),
    ensures forall|j: int| 0 <= j < was.len() ==> good(img, #[trigger] was[j]),
{
    assert forall|j: int| 0 <= j < was.len() implies good(img, #[trigger] was[j]) by { if j < cut.len() { assert(was[j] == cut[j]); } }
}

/// Nothing known but the address: any state there.
proof fn lemma_fresh(img: Image, a: Ab)
    requires good(img, a), a.m@.len() == 0, a.cf is None, a.zf is None, forall|i: int| 0 <= i < 16 ==> #[trigger] a.r@[i] == if i == 4 { Av::Sp(0) } else { Av::Top },
    ensures dies_at(img, a.at),
{
    hide(run);
    hide(io_of);
    hide(loaded);
    hide(dying);
    reveal(good);
    assert forall|c: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, k: nat, n: nat|
        env_ok(e) && c.code == code_of(img, 0) && state_ok(s) && loaded(img, 0, s) && s.rip == a.at implies dying(io_of((#[trigger] run(c, e, s, ret, rsp0, k, n)).calls)) by {
        let r0 = s.gpr[4];
        assert(wrap(r0 + 0) == r0);
        assert(ab_at(img, a, s, r0));
    }
}

/// **What a piece that ends in a panic shows** (`ef_sim::ending`): `b` steps without a system call to such an entry.
pub proof fn theorem_dies(img: Image, w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat)
    requires dies_at(img, s1.rip), leads(w.z, s, k, s1, tr, seq![], b), env_ok(w.z.e), w.z.ctx.code == code_of(img, 0), state_ok(s1), loaded(img, 0, s1),
    ensures dies(w, s, k),
{
    hide(run);
    hide(loaded);
    reveal(leads);
    assert forall|n: nat| dying(io_of((#[trigger] run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n)).calls)) by {
        let m = n + b;
        let none = Seq::<(MState, MState)>::empty();
        let r = run(w.z.ctx, w.z.e, s1, w.z.ret, w.z.rsp0, k + none.len(), n);
        let long = run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, m);
        assert(long.calls =~= r.calls);
        lemma_run_more(w, s, k, n, m);
        let (x, y) = (io_of(run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n).calls), io_of(long.calls));
        assert(dying(y));
        assert forall|j: int| 0 <= j < x.len() implies #[trigger] x[j] == y[j] by { assert(y.take(x.len() as int)[j] == y[j]); }
        assert(x.len() <= y.len());
    }
}

/// `at` is an entry of the panic code: a piece whose machine side leads there by steps without a system call ends as `ef_sim::ending` asks.
pub open spec fn panics(img: Image, at: u64) -> bool {
    forall|w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat| #[trigger] leads(w.z, s, k, s1, tr, seq![], b) && env_ok(w.z.e) && w.z.ctx.code == code_of(img, 0)
        && state_ok(s1) && loaded(img, 0, s1) && s1.rip == at ==> dies(w, s, k)
}

proof fn lemma_panics(img: Image, at: u64)
    requires dies_at(img, at),
    ensures panics(img, at),
{
    hide(dies_at);
    hide(dies);
    hide(loaded);
    assert forall|w: Side, s: MState, k: nat, s1: MState, tr: Seq<Leak>, b: nat| #[trigger] leads(w.z, s, k, s1, tr, seq![], b) && env_ok(w.z.e) && w.z.ctx.code == code_of(img, 0)
        && state_ok(s1) && loaded(img, 0, s1) && s1.rip == at implies dies(w, s, k) by { theorem_dies(img, w, s, k, s1, tr, b); }
}

/// **The check**: every run from one of `es`, whatever the state, is a program's dying. Each has `fuel` steps of the checker.
pub fn check_dies(img: &Image, es: &Vec<u64>, fuel: u64) -> (r: bool)
    ensures r ==> forall|j: int| 0 <= j < es@.len() ==> panics(*img, #[trigger] es@[j]),
{
    hide(dies_at);
    hide(panics);
    if !img_ok_x(img) { return false; }
    proof { reveal(img_ok); assert(segs_apart(*img)); }
    let mut n: usize = 0;
    while n < es.len()
        invariant segs_apart(*img), n <= es@.len(), forall|j: int| 0 <= j < n ==> dies_at(*img, #[trigger] es@[j]),
        decreases es@.len() - n,
    {
        if !check_one(img, es, n, es[n], fuel) { return false; }
        n += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < es@.len() implies panics(*img, #[trigger] es@[j]) by { lemma_panics(*img, es@[j]); }
    }
    true
}

} // verus!
