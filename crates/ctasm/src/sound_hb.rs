//! The high-byte registers `ah`..`bh` (CT-ASM DEC-HI8, `Opnd::RegH`): a read moves lane 1 of the register to lane 0
//! of a byte, a write puts the value's lane 0 in lane 1 and keeps the other seven; both are sound (`sound::rd1`, `rd2`,
//! `wr1`, `wr2`), so `sound_rd` and `sound_wr` cover them as they cover the low byte.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, hi_byte, merge_h, set_gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{merge_gprh, read_opnd, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_byte_cons, lemma_byte_zero, lemma_read64_frame};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_div_denominator, lemma_fundamental_div_mod};
use vstd::prelude::*;

verus! {

/// `merge_gprh`'s bytes: lane 1 is `x`'s byte 0, every other lane `old`'s. The high byte's reading holds `old`'s byte
/// 1 in lane 0 and zero above.
pub proof fn lemma_hb_bytes(old: u64, x: u64, j: int)
    requires 0 <= j < 8,
    ensures
        byte_of(merge_gprh(old, x) as int, j) == if j == 1 { byte_of(x as int, 0) } else { byte_of(old as int, j) },
        byte_of((old as nat / 0x100 % 0x100) as u64 as int, j) == if j == 0 { byte_of(old as int, 1) } else { 0u8 },
{
    let o = old as int;
    let b0 = o % 256;
    let h = o / 256;
    let b1 = h % 256;
    let q = h / 256;
    let c = x as int % 256;
    lemma_fundamental_div_mod(o, 256);
    lemma_fundamental_div_mod(h, 256);
    lemma_div_denominator(o, 256, 256);
    assert(o == b0 + 256 * (b1 + 256 * q));
    assert(o % 0x1_0000 == b0 + 256 * b1) by {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q, b0 + 256 * b1, 0x1_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((b0 + 256 * b1) as nat, 0x1_0000);
    }
    assert(byte_of(x as int, 0) == c as u8) by { lemma_byte_cons(c, x as int / 256, 0); lemma_fundamental_div_mod(x as int, 256); }
    let v = merge_gprh(old, x) as int;
    assert(o - o % 0x1_0000 + c * 256 + b0 < 0x1_0000_0000_0000_0000int) by (nonlinear_arith)
        requires o < 0x1_0000_0000_0000_0000int, o == b0 + 256 * (b1 + 256 * q), 0 <= b0 < 256, 0 <= b1 < 256, 0 <= c < 256,
            o % 0x1_0000 == b0 + 256 * b1, 0 <= q;
    assert(v == b0 + 256 * (c + 256 * q));
    lemma_byte_cons(b0, c + 256 * q, j);
    lemma_byte_cons(b0, b1 + 256 * q, j);
    if j >= 1 {
        lemma_byte_cons(c, q, j - 1);
        lemma_byte_cons(b1, q, j - 1);
    }
    lemma_byte_cons(b1, q, 0);
    lemma_byte_cons(b1, 0, j);
    if j >= 1 {
        lemma_byte_zero(j - 1);
    }
    assert((old as nat / 0x100 % 0x100) as u64 as int == b1 + 256 * 0);
}

/// `hi_byte`'s and `merge_h`'s lanes.
pub proof fn lemma_hb_bits(m: u8, mv: u8, j: int)
    requires 0 <= j < 8,
    ensures
        bit8((m >> 1u8) & 1u8, j) == (j == 0 && bit8(m, 1)),
        bit8((m & !2u8) | ((mv & 1u8) << 1u8), j) == if j == 1 { bit8(mv, 0) } else { bit8(m, j) },
{
    let k = j as u8;
    assert(k < 8 ==> ((((m >> 1u8) & 1u8) >> k) & 1u8 == 1u8) == (k == 0 && (m >> 1u8) & 1u8 == 1u8)) by (bit_vector);
    assert(k < 8 ==> ((((m & !2u8) | ((mv & 1u8) << 1u8)) >> k) & 1u8 == 1u8)
        == if k == 1 { (mv >> 0u8) & 1u8 == 1u8 } else { (m >> k) & 1u8 == 1u8 }) by (bit_vector);
}

/// `rd1` for a high-byte register: the reading is a byte.
pub proof fn lemma_rd1_h(f: Frame, a: AbsSt, s: MState, r: Gpr, nx: u64)
    requires s.gpr.len() == 16,
    ensures read_opnd(s, Opnd::RegH(r), Width::W1, nx) matches Some((x, _)) && val_ok(f, hi_byte(gpr(a, r)), x),
{
    lemma_gpr_of(r);
}

/// `rd2` for a high-byte register: lane 1's agreement is the byte's.
pub proof fn lemma_rd2_h(a: AbsSt, s1: MState, s2: MState, r: Gpr, nx: u64)
    requires
        s1.gpr.len() == 16, s2.gpr.len() == 16,
        lanes_eq(gpr(a, r).sec, s1.gpr[gpr_index(r) as int], s2.gpr[gpr_index(r) as int]),
    ensures
        match (read_opnd(s1, Opnd::RegH(r), Width::W1, nx), read_opnd(s2, Opnd::RegH(r), Width::W1, nx)) {
            (Some((x1, l1)), Some((x2, l2))) => l1 == l2 && lanes_eq(hi_byte(gpr(a, r)).sec, x1, x2),
            _ => false,
        },
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let (g1, g2) = (s1.gpr[i], s2.gpr[i]);
    let (x1, x2) = ((g1 as nat / 0x100 % 0x100) as u64, (g2 as nat / 0x100 % 0x100) as u64);
    let m = gpr(a, r).sec;
    assert forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 8 && !bit8((m >> 1u8) & 1u8, j)
        implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        lemma_hb_bits(m, 0, j);
        lemma_hb_bytes(g1, 0, j);
        lemma_hb_bytes(g2, 0, j);
        if j == 0 {
            assert(byte_of(g1 as int, 1) == byte_of(g2 as int, 1));
        }
    }
}

/// `wr1` for a high-byte register write.
#[verifier::spinoff_prover]
pub proof fn lemma_wr1_regh(e: Env, f: Frame, a: AbsSt, s: MState, r: Gpr, v: AbsVal, x: u64, nx: u64)
    requires desc(e, f, a, s), a.cmp is None,
    ensures ({
        let a2 = set_gpr(a, r, merge_h(gpr(a, r), v));
        write_opnd(s, Opnd::RegH(r), Width::W1, x, wrap(f.b + nx)) matches Some((t, _)) && desc(e, f, a2, t)
    }),
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let a2 = set_gpr(a, r, merge_h(gpr(a, r), v));
    let t = write_opnd(s, Opnd::RegH(r), Width::W1, x, wrap(f.b + nx))->Some_0.0;
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] a2.gpr[k], t.gpr[k]) by {
        if k != i {
            assert(val_ok(f, a.gpr[k], s.gpr[k]));
        }
    }
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[k], t) by {
        assert(slot_ok(e, f, a.stk[k], s));
        assert(t.mem == s.mem);
        lemma_read64_frame(s, t, addr(f, Region::Stack, a.stk[k].0 as int));
    }
    assert(desc(e, f, a2, t));
}

/// `wr2` for two runs' high-byte register writes.
#[verifier::spinoff_prover]
pub proof fn lemma_wr2_regh(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, r: Gpr, v: AbsVal, x1: u64, x2: u64, nx: u64)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), lanes_eq(v.sec, x1, x2),
    ensures ({
        let next = wrap(f.b + nx);
        let a2 = set_gpr(a, r, merge_h(gpr(a, r), v));
        match (write_opnd(s1, Opnd::RegH(r), Width::W1, x1, next), write_opnd(s2, Opnd::RegH(r), Width::W1, x2, next)) {
            (Some((t1, l1)), Some((t2, l2))) => l1 == l2 && agree(e, f, a2, t1, t2),
            _ => false,
        }
    }),
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let next = wrap(f.b + nx);
    let a2 = set_gpr(a, r, merge_h(gpr(a, r), v));
    let t1 = write_opnd(s1, Opnd::RegH(r), Width::W1, x1, next)->Some_0.0;
    let t2 = write_opnd(s2, Opnd::RegH(r), Width::W1, x2, next)->Some_0.0;
    let (o1, o2) = (s1.gpr[i], s2.gpr[i]);
    let m = a2.gpr[i].sec;
    assert(lanes_eq(a.gpr[i].sec, o1, o2));
    assert forall|j: int| #![trigger byte_of(merge_gprh(o1, x1) as int, j)] 0 <= j < 8 && !bit8(m, j)
        implies byte_of(merge_gprh(o1, x1) as int, j) == byte_of(merge_gprh(o2, x2) as int, j) by {
        lemma_hb_bits(gpr(a, r).sec, v.sec, j);
        lemma_hb_bytes(o1, x1, j);
        lemma_hb_bytes(o2, x2, j);
        if j == 1 {
            assert(byte_of(x1 as int, 0) == byte_of(x2 as int, 0));
        } else {
            assert(byte_of(o1 as int, j) == byte_of(o2 as int, j));
        }
    }
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a2.gpr[k]).sec, t1.gpr[k], t2.gpr[k]) by {
        if k != i {
            assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]));
        }
    }
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_eq(e, f, #[trigger] a2.stk[k], t1, t2) by {
        assert(slot_eq(e, f, a.stk[k], s1, s2));
        let a0 = addr(f, Region::Stack, a.stk[k].0 as int);
        lemma_read64_frame(s1, t1, a0);
        lemma_read64_frame(s2, t2, a0);
    }
    assert forall|r2: Region, q: int| #[trigger] pub_at(a2, r2, q) implies pub_at(a, r2, q) by {
        assert(a2.mem == a.mem);
    }
    assert(agree(e, f, a2, t1, t2));
}

} // verus!
