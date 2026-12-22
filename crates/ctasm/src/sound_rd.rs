//! Operand reads are sound (`sound::rd1`, `sound::rd2`): a read `rd` allows does not fault, reads a value its result
//! describes, and two related runs leak the same and read equal public lanes. A load reads an exact stack slot's
//! value, an image RELATIVE slot's `b + addend`, or bytes whose lanes are the region claims'.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, covers, mem_byte, two64, Image};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, gpr, load, mem_sec, rd, rel_alone, rel_slot, Env};
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, le_bytes, mapped, read_opnd, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::*;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_bit8_mk8, lemma_wrap_id};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_ff, lemma_trunc_val};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
use vstd::prelude::*;

verus! {

/// `slot_at` returns one of the slots.
pub proof fn lemma_slot_at(stk: Seq<(i128, AbsVal)>, o: int) -> (k: int)
    requires slot_at(stk, o) is Some,
    ensures 0 <= k < stk.len(), stk[k].0 == o, stk[k].1 == slot_at(stk, o)->Some_0,
    decreases stk.len(),
{
    if stk.last().0 == o {
        stk.len() - 1
    } else {
        let k = lemma_slot_at(stk.drop_last(), o);
        k
    }
}

/// The loader leaves `b + addend` in a RELATIVE slot no other relocation overlaps.
pub proof fn lemma_mem_byte_rel(img: Image, b: u64, k: int, a: int, n: nat)
    requires 0 <= k < img.rels@.len(), rel_alone(img, k), k < n <= img.rels@.len(),
        b + img.rels@[k].off <= a < b + img.rels@[k].off + 8,
    ensures mem_byte(img, b, a, n) == Some(byte_of((b as int + img.rels@[k].addend as int) % two64(), a - (b + img.rels@[k].off))),
    decreases n,
{
    if n - 1 != k {
        assert(img.rels@[(n - 1) as int].off as int + 8 <= img.rels@[k].off as int
            || img.rels@[k].off as int + 8 <= img.rels@[(n - 1) as int].off as int);
        lemma_mem_byte_rel(img, b, k, a, (n - 1) as nat);
    }
}

/// An image RELATIVE slot reads `b + addend`.
#[verifier::spinoff_prover]
pub proof fn lemma_load_rel(e: Env, f: Frame, s: MState, lo: int, x: u64)
    requires frame_ok(e, f, s), rel_slot(e.img, lo) is Some, span_at(e, f, Region::Image, lo, x, 8),
    ensures le_bytes(s.mem, x, 8) as u64 == wrap(f.b + rel_slot(e.img, lo)->Some_0),
{
    let img = e.img;
    let k = choose|k: int| 0 <= k < img.rels@.len() && #[trigger] img.rels@[k].off == lo && rel_alone(img, k);
    let v = wrap(f.b + img.rels@[k].addend);
    let l = le_bytes(s.mem, x, 8);
    lemma_pow256_8();
    lemma_le_bytes(s.mem, x, 8, 0);
    assert forall|j: int| #![trigger byte_of(v as int, j)] 0 <= j < 8 implies byte_of(v as int, j) == byte_of(l as u64 as int, j) by {
        assert(in_reg(e, f, Region::Image, lo + j));
        assert(covers(img, f.b, (x + j) as u64 as int));
        lemma_mem_byte_rel(img, f.b, k, x + j, img.rels@.len());
        lemma_le_bytes(s.mem, x, 8, j);
    }
    lemma_bytes_eq(v, l as u64);
}

/// A load describes the bytes it reads.
#[verifier::spinoff_prover]
pub proof fn lemma_load1(e: Env, f: Frame, a: AbsSt, s: MState, r: Region, rg: Range, w: Width, o: int, x: u64)
    requires desc(e, f, a, s), w != Width::W16, span_at(e, f, r, o, x, width_bytes(w)), rg.lo <= o <= rg.hi,
    ensures val_ok(f, load(e, a, r, rg, w), le_bytes(s.mem, x, width_bytes(w)) as u64),
{
    let n = width_bytes(w);
    lemma_wmod_pow(w);
    lemma_le_bytes(s.mem, x, n, 0);
    if w == Width::W8 && exact(rg) && r is Stack && slot_at(a.stk, rg.lo as int) is Some {
        let k = lemma_slot_at(a.stk, rg.lo as int);
        assert(slot_ok(e, f, a.stk[k], s));
        assert(in_reg(e, f, r, o + 0) && in_reg(e, f, r, o + 7));
        lemma_span_mapped(e, f, s, r, o, x, n);
        lemma_read64_le(s, x);
    } else if w == Width::W8 && exact(rg) && r is Image && rel_slot(e.img, rg.lo as int) is Some {
        lemma_load_rel(e, f, s, rg.lo as int, x);
        let ad = rel_slot(e.img, rg.lo as int)->Some_0 as int;
        assert(ptr_off(f, Region::Image, ad, wrap(f.b + ad)));
    }
}

/// Two runs' loads agree on the public lanes.
#[verifier::spinoff_prover]
pub proof fn lemma_load2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, r: Region, rg: Range, w: Width, o: int,
    x: u64)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), w != Width::W16,
        span_at(e, f, r, o, x, width_bytes(w)), rg.lo <= o <= rg.hi,
    ensures lanes_eq(load(e, a, r, rg, w).sec, le_bytes(s1.mem, x, width_bytes(w)) as u64,
        le_bytes(s2.mem, x, width_bytes(w)) as u64),
{
    let n = width_bytes(w);
    lemma_wmod_pow(w);
    lemma_pow256_8();
    let (l1, l2) = (le_bytes(s1.mem, x, n), le_bytes(s2.mem, x, n));
    lemma_le_bytes(s1.mem, x, n, 0);
    lemma_le_bytes(s2.mem, x, n, 0);
    if w == Width::W8 && exact(rg) && r is Stack && slot_at(a.stk, rg.lo as int) is Some {
        let k = lemma_slot_at(a.stk, rg.lo as int);
        assert(slot_eq(e, f, a.stk[k], s1, s2));
        assert(in_reg(e, f, r, o + 0) && in_reg(e, f, r, o + 7));
        lemma_span_mapped(e, f, s1, r, o, x, n);
        lemma_span_mapped(e, f, s2, r, o, x, n);
        lemma_read64_le(s1, x);
        lemma_read64_le(s2, x);
    } else if w == Width::W8 && exact(rg) && r is Image && rel_slot(e.img, rg.lo as int) is Some {
        lemma_load_rel(e, f, s1, rg.lo as int, x);
        lemma_load_rel(e, f, s2, rg.lo as int, x);
    } else {
        let sec = mk8(|j: int| j < width_bytes(w) && mem_sec(a, r, rg, j));
        assert forall|j: int| #![trigger byte_of(l1 as u64 as int, j)] 0 <= j < 8 && !bit8(sec, j)
            implies byte_of(l1 as u64 as int, j) == byte_of(l2 as u64 as int, j) by {
            lemma_bit8_mk8(|j: int| j < width_bytes(w) && mem_sec(a, r, rg, j), j);
            lemma_le_bytes(s1.mem, x, n, j);
            lemma_le_bytes(s2.mem, x, n, j);
            if j < n {
                assert(in_reg(e, f, r, o + j));
                if r !is Image {
                    assert(pub_at(a, r, o + j));
                }
            }
        }
    }
}

/// `rd1`.
#[verifier::spinoff_prover]
pub proof fn lemma_rd1(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64)
    ensures rd1(e, f, a, s, o, w, nx),
{
    if rd(e, a, o, w, nx) is Some && desc(e, f, a, s) && (o is Mem ==> rel_ok(e, f, a, s)) {
        lemma_wmod_pow(w);
        match o {
            Opnd::Reg(r) => {
                lemma_gpr_of(r);
                lemma_trunc_val(f, gpr(a, r), s.gpr[gpr_index(r) as int], w);
            },
            Opnd::Mem(m) => {
                let n = width_bytes(w);
                let (r, rg) = acc(e, a, m, nx, n, false)->Some_0;
                let x = ea(s, m, wrap(f.b + nx));
                let q = lemma_acc_off(e, f, a, s, m, nx, n, false);
                lemma_span_mapped(e, f, s, r, q, x, n);
                lemma_load1(e, f, a, s, r, rg, w, q, x);
            },
            Opnd::RegH(r) => crate::sound_hb::lemma_rd1_h(f, a, s, r, wrap(f.b + nx)),
            _ => {},
        }
    }
}

/// `rd2`.
#[verifier::spinoff_prover]
pub proof fn lemma_rd2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64)
    ensures rd2(e, f, a, s1, s2, o, w, nx),
{
    if rd(e, a, o, w, nx) is Some && desc(e, f, a, s1) && desc(e, f, a, s2) && (o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2))
        && agree(e, f, a, s1, s2) {
        lemma_wmod_pow(w);
        lemma_rd1(e, f, a, s1, o, w, nx);
        lemma_rd1(e, f, a, s2, o, w, nx);
        match o {
            Opnd::Reg(r) => {
                lemma_gpr_of(r);
                let i = gpr_index(r) as int;
                assert(lanes_eq(a.gpr[i].sec, s1.gpr[i], s2.gpr[i]));
                lemma_trunc_lanes(gpr(a, r).sec, s1.gpr[i], s2.gpr[i], w);
                lemma_ff(gpr(a, r).sec);
            },
            Opnd::Xmm(k) => {
                assert(lanes16_eq(a.xmm[k as int], s1.xmm[k as int], s2.xmm[k as int]));
                lemma_xmm_lanes(a.xmm[k as int], s1.xmm[k as int], s2.xmm[k as int], w);
            },
            Opnd::Mem(m) => {
                let n = width_bytes(w);
                let (r, rg) = acc(e, a, m, nx, n, false)->Some_0;
                lemma_acc2(e, f, a, s1, s2, m, nx, n, false);
                let x = ea(s1, m, wrap(f.b + nx));
                let q = lemma_acc_off(e, f, a, s1, m, nx, n, false);
                lemma_load2(e, f, a, s1, s2, r, rg, w, q, x);
            },
            Opnd::RegH(r) => {
                lemma_gpr_of(r);
                let i = gpr_index(r) as int;
                assert(lanes_eq(a.gpr[i].sec, s1.gpr[i], s2.gpr[i]));
                crate::sound_hb::lemma_rd2_h(a, s1, s2, r, wrap(f.b + nx));
            },
            _ => {},
        }
    }
}

} // verus!
