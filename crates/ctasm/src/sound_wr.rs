//! Operand writes are sound (`sound::wr1`, `sound::wr2`): a write `wr` allows does not fault and leaves a state its
//! result describes, and two related runs writing values with equal public lanes leak the same and stay related.
//! A store touches only its own region's bytes (`sound_acc::lemma_alias`); `store` drops the claims and slots it
//! may overwrite and claims exactly what an exact store wrote.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, covers, loaded};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, gpr, merge, set_gpr, store, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, mapped, merge_gpr, put_bytes, write_opnd, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::*;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_merge_lanes, lemma_merge_val_ok, lemma_wrap_add};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
use vstd::prelude::*;

verus! {

// ---- the abstract store ----

/// `store` keeps the registers, flags and the flags' origin.
pub proof fn lemma_store_keeps(a: AbsSt, r: Region, rg: Range, n: nat, sec: spec_fn(int) -> bool, v: AbsVal, slot: bool)
    ensures ({
        let a2 = store(a, r, rg, n, sec, v, slot);
        a2.gpr == a.gpr && a2.flags == a.flags && a2.xmm == a.xmm && a2.cmp == a.cmp && a2.lens == a.lens
    }),
{
    reveal(store);
}

/// A slot after a store: the exact 8-byte stack store's new one, or an old one the store does not overlap.
pub proof fn lemma_store_slot(a: AbsSt, r: Region, rg: Range, n: nat, sec: spec_fn(int) -> bool, v: AbsVal, slot: bool,
    k: int) -> (k0: int)
    requires rg.hi + n <= i128_max(), 0 <= k < store(a, r, rg, n, sec, v, slot).stk.len(),
    ensures ({
        let s2 = store(a, r, rg, n, sec, v, slot).stk[k];
        ||| k0 < 0 && s2 == (rg.lo, v) && r is Stack && exact(rg) && slot
        ||| 0 <= k0 < a.stk.len() && a.stk[k0] == s2 && (r is Stack ==> !(a.stk[k0].0 < rg.hi + n && rg.lo < a.stk[k0].0 + 8))
    }),
{
    broadcast use vstd::seq_lib::group_filter_ensures;
    reveal(store);
    let a2 = store(a, r, rg, n, sec, v, slot);
    let h = (rg.hi + n) as i128;
    let stk1 = if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && rg.lo < s.0 + 8)) } else { a.stk };
    if k == stk1.len() {
        -1
    } else {
        assert(a2.stk[k] == stk1[k]);
        if r is Stack {
            assert(stk1.contains(stk1[k]));
            a.stk.lemma_filter_contains_rev(|s: (i128, AbsVal)| !(s.0 < h && rg.lo < s.0 + 8), stk1[k]);
            choose|k0: int| 0 <= k0 < a.stk.len() && a.stk[k0] == stk1[k]
        } else {
            k
        }
    }
}

/// What a store claims public: an old claim it cannot have overwritten (an inexact store of public lanes overwrites
/// nothing it claims), or a public byte an exact store wrote.
#[verifier::spinoff_prover]
pub proof fn lemma_store_pub(a: AbsSt, r: Region, rg: Range, n: nat, sec: spec_fn(int) -> bool, v: AbsVal, slot: bool,
    r2: Region, q: int)
    requires rg.lo <= rg.hi, rg.hi + n <= i128_max(), pub_at(store(a, r, rg, n, sec, v, slot), r2, q),
    ensures
        (pub_at(a, r2, q) && (r2 == r && rg.lo <= q < rg.hi + n ==> !exact(rg) && forall|j: int| 0 <= j < n ==> !#[trigger] sec(j)))
        || (r2 == r && exact(rg) && rg.lo <= q < rg.lo + n && !sec(q - rg.lo)),
{
    reveal(store);
    let a2 = store(a, r, rg, n, sec, v, slot);
    let h = (rg.hi + n) as i128;
    let allpub = forall|j: int| 0 <= j < n ==> !#[trigger] sec(j);
    let cut = exact(rg) || !allpub;
    let mem1 = if cut { cut_region(a.mem, r, rg.lo, h) } else { a.mem };
    let (i, j) = choose|i: int, j: int| #![trigger a2.mem[i].ivs[j]] 0 <= i < a2.mem.len() && a2.mem[i].region == r2
        && 0 <= j < a2.mem[i].ivs.len() && !a2.mem[i].ivs[j].2 && a2.mem[i].ivs[j].0 <= q < a2.mem[i].ivs[j].1;
    if i < mem1.len() {
        assert(a2.mem[i] == mem1[i]);
        if cut && a.mem[i].region == r {
            let jj = j / 2;
            assert(a.mem[i].ivs[jj].0 <= q < a.mem[i].ivs[jj].1 && !a.mem[i].ivs[jj].2 && (q < rg.lo || q >= h));
            assert(pub_at(a, r2, q)) by { assert(a.mem[i].ivs[jj] == a.mem[i].ivs[jj]); }
        } else {
            assert(a.mem[i] == mem1[i]);
            assert(pub_at(a, r2, q));
        }
    } else {
        assert(q == rg.lo + j);
    }
}

// ---- the concrete store ----

pub open spec fn put_st(s: MState, x: u64, n: nat, v: nat) -> MState {
    MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: put_bytes(s.mem, x, n, v), wr: s.wr }
}

/// A mapped store keeps the domain, writes `v`'s bytes at `[x, x + n)` and keeps the others.
pub proof fn lemma_put_st(s: MState, x: u64, n: nat, v: nat)
    requires x + n <= 0x1_0000_0000_0000_0000int, mapped(s, x, n),
    ensures
        put_st(s, x, n, v).mem.dom() == s.mem.dom(),
        forall|y: u64| #[trigger] put_st(s, x, n, v).mem[y] == if x <= y < x + n { byte_of(v as int, y - x) } else { s.mem[y] },
{
    let t = put_st(s, x, n, v);
    assert forall|y: u64| #[trigger] t.mem[y] == if x <= y < x + n { byte_of(v as int, y - x) } else { s.mem[y] } by {
        lemma_put_bytes(s.mem, x, n, v, y);
    }
    assert forall|y: u64| t.mem.dom().contains(y) == s.mem.dom().contains(y) by {
        lemma_put_bytes(s.mem, x, n, v, y);
        if x <= y < x + n {
            lemma_wrap_id(y as int);
            assert(cwrap(x + (y - x)) == y);
        }
    }
    assert(t.mem.dom() =~= s.mem.dom());
}

/// An offset of a region that is not one of the store's own lies outside the stored bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_unwritten(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat, r2: Region, q: int)
    requires frame_ok(e, f, s), wreg(e, r), span_at(e, f, r, o, x, n), in_reg(e, f, r2, q), !(r2 == r && o <= q < o + n),
    ensures !(x <= addr(f, r2, q) < x + n),
{
    let y = addr(f, r2, q);
    if x <= y < x + n {
        let j = y - x;
        assert(in_reg(e, f, r, o + j) && addr(f, r, o + j) == (x + j) as u64);
        lemma_alias(e, f, s, r, o + j, r2, q);
    }
}

/// An image address lies outside the stored bytes.
pub proof fn lemma_unwritten_img(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat, y: u64)
    requires frame_ok(e, f, s), wreg(e, r), span_at(e, f, r, o, x, n), crate::seed::in_image_ro(e.img, f.b, y),
    ensures !(x <= y < x + n),
{
    lemma_wrap_id(y as int);
    assert(addr(f, Region::Image, y - f.b) == y);
    lemma_unwritten(e, f, s, r, o, x, n, Region::Image, y - f.b);
}

/// A store to a region that takes stores keeps the frame.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_put(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat, v: nat)
    requires frame_ok(e, f, s), wreg(e, r), span_at(e, f, r, o, x, n), mapped(s, x, n),
    ensures frame_ok(e, f, put_st(s, x, n, v)),
{
    let t = put_st(s, x, n, v);
    lemma_put_st(s, x, n, v);
    assert(loaded(e.img, f.b, s.mem, s.wr));
    assert forall|y: u64| #[trigger] covers(e.img, f.b, y as int) && !crate::elf::img_w(e.img, f.b, y as int) implies t.mem[y] == s.mem[y] by {
        lemma_unwritten_img(e, f, s, r, o, x, n, y);
    }
    assert(loaded(e.img, f.b, t.mem, t.wr));
}

/// A slot's 8 bytes inside the stack, apart from the stored ones, read the same after the store.
pub proof fn lemma_slot_kept(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat, v: nat, p: int)
    requires frame_ok(e, f, s), wreg(e, r), span_at(e, f, r, o, x, n), mapped(s, x, n),
        in_reg(e, f, Region::Stack, p), in_reg(e, f, Region::Stack, p + 7), !(r is Stack && o < p + 8 && p < o + n),
    ensures read64(put_st(s, x, n, v), addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
{
    let t = put_st(s, x, n, v);
    let a0 = addr(f, Region::Stack, p);
    lemma_put_st(s, x, n, v);
    assert forall|k: int| 0 <= k < 8 implies t.mem.dom().contains(#[trigger] wrap(a0 + k)) == s.mem.dom().contains(wrap(a0 + k))
        && t.mem[wrap(a0 + k)] == s.mem[wrap(a0 + k)] by {
        assert(in_reg(e, f, Region::Stack, p + k));
        lemma_wrap_add(f.rsp0 + p, k);
        lemma_unwritten(e, f, s, r, o, x, n, Region::Stack, p + k);
    }
    lemma_read64_frame(s, t, a0);
}

/// An 8-byte store reads back as written.
pub proof fn lemma_slot_new(s: MState, x: u64, v: u64)
    requires x + 8 <= 0x1_0000_0000_0000_0000int, mapped(s, x, 8),
    ensures read64(put_st(s, x, 8, v as nat), x) == Some(v),
{
    let t = put_st(s, x, 8, v as nat);
    lemma_put_st(s, x, 8, v as nat);
    assert(mapped(t, x, 8));
    lemma_read64_le(t, x);
    let l = le_bytes_t(t, x);
    lemma_pow256_8();
    lemma_le_bytes(t.mem, x, 8, 0);
    assert forall|j: int| #![trigger byte_of(l as u64 as int, j)] 0 <= j < 8 implies byte_of(l as u64 as int, j) == byte_of(v as int, j) by {
        lemma_le_bytes(t.mem, x, 8, j);
        assert(t.mem[(x + j) as u64] == byte_of(v as int, j));
    }
    lemma_bytes_eq(l as u64, v);
}

pub open spec fn le_bytes_t(t: MState, x: u64) -> nat { crate::sem_core::le_bytes(t.mem, x, 8) }

// ---- wr1 ----

/// A register write.
#[verifier::spinoff_prover]
pub proof fn lemma_wr1_reg(e: Env, f: Frame, a: AbsSt, s: MState, r: Gpr, w: Width, v: AbsVal, x: u64, nx: u64)
    requires desc(e, f, a, s), a.cmp is None, val_ok(f, v, x), w != Width::W16,
    ensures wr1(e, f, a, s, Opnd::Reg(r), w, v, x, nx),
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let a2 = set_gpr(a, r, merge(w, gpr(a, r), v));
    let t = write_opnd(s, Opnd::Reg(r), w, x, wrap(f.b + nx))->Some_0.0;
    assert(val_ok(f, a.gpr[i], s.gpr[i]));
    lemma_merge_val_ok(f, gpr(a, r), v, s.gpr[i], x, w);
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

/// A store.
#[verifier::spinoff_prover]
pub proof fn lemma_wr1_mem(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, w: Width, v: AbsVal, x: u64, nx: u64)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), a.cmp is None, val_ok(f, v, x), w != Width::W16, acc(e, a, m, nx, width_bytes(w), true) is Some,
    ensures wr1(e, f, a, s, Opnd::Mem(m), w, v, x, nx),
{
    let n = width_bytes(w);
    lemma_wmod_pow(w);
    let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
    let x0 = ea(s, m, wrap(f.b + nx));
    let o = lemma_acc_off(e, f, a, s, m, nx, n, true);
    lemma_span_mapped(e, f, s, r, o, x0, n);
    let sec = |j: int| bit8(v.sec, j);
    let a2 = store(a, r, rg, n, sec, v, w == Width::W8);
    let t = put_st(s, x0, n, x as nat);
    assert(write_opnd(s, Opnd::Mem(m), w, x, wrap(f.b + nx)) == Some((t, seq![crate::sem::Leak::Wr(x0, n)])));
    lemma_store_keeps(a, r, rg, n, sec, v, w == Width::W8);
    lemma_frame_put(e, f, s, r, o, x0, n, x as nat);
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[k], t) by {
        let k0 = lemma_store_slot(a, r, rg, n, sec, v, w == Width::W8, k);
        let p = a2.stk[k].0 as int;
        if in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) {
            if k0 < 0 {
                assert(addr(f, r, o + 0) == x0);
                lemma_slot_new(s, x0, x);
            } else {
                assert(slot_ok(e, f, a.stk[k0], s));
                lemma_slot_kept(e, f, s, r, o, x0, n, x as nat, p);
            }
        }
    }
    assert(desc(e, f, a2, t));
}

/// `wr1`.
pub proof fn lemma_wr1(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64, nx: u64)
    ensures wr1(e, f, a, s, o, w, v, x, nx),
{
    if wr(e, a, o, w, v, nx) is Some && desc(e, f, a, s) && (o is Mem ==> rel_ok(e, f, a, s)) && a.cmp is None && val_ok(f, v, x) {
        match o {
            Opnd::Reg(r) => lemma_wr1_reg(e, f, a, s, r, w, v, x, nx),
            Opnd::Mem(m) => lemma_wr1_mem(e, f, a, s, m, w, v, x, nx),
            Opnd::RegH(r) => crate::sound_hb::lemma_wr1_regh(e, f, a, s, r, v, x, nx),
            _ => {},
        }
    }
}

// ---- wr2 ----

/// Two runs' register writes.
#[verifier::spinoff_prover]
pub proof fn lemma_wr2_reg(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, r: Gpr, w: Width, v: AbsVal, x1: u64,
    x2: u64, nx: u64)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), lanes_eq(v.sec, x1, x2), w != Width::W16,
    ensures ({
        let next = wrap(f.b + nx);
        let a2 = set_gpr(a, r, merge(w, gpr(a, r), v));
        agree(e, f, a2, write_opnd(s1, Opnd::Reg(r), w, x1, next)->Some_0.0, write_opnd(s2, Opnd::Reg(r), w, x2, next)->Some_0.0)
    }),
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let next = wrap(f.b + nx);
    let a2 = set_gpr(a, r, merge(w, gpr(a, r), v));
    let t1 = write_opnd(s1, Opnd::Reg(r), w, x1, next)->Some_0.0;
    let t2 = write_opnd(s2, Opnd::Reg(r), w, x2, next)->Some_0.0;
    assert(lanes_eq(a.gpr[i].sec, s1.gpr[i], s2.gpr[i]));
    lemma_merge_lanes(gpr(a, r), v, s1.gpr[i], s2.gpr[i], x1, x2, w);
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

/// The claims after two runs' stores at one address.
#[verifier::spinoff_prover]
pub proof fn lemma_wr2_claims(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, r: Region, rg: Range, n: nat,
    v: AbsVal, slot: bool, o: int, x: u64, x1: u64, x2: u64)
    requires frame_ok(e, f, s1), frame_ok(e, f, s2), agree(e, f, a, s1, s2), wreg(e, r), span_at(e, f, r, o, x, n),
        mapped(s1, x, n), mapped(s2, x, n), rg.lo <= o <= rg.hi, rg.hi + n <= i128_max(), n <= 8, lanes_eq(v.sec, x1, x2),
    ensures ({
        let a2 = store(a, r, rg, n, |j: int| bit8(v.sec, j), v, slot);
        let (t1, t2) = (put_st(s1, x, n, x1 as nat), put_st(s2, x, n, x2 as nat));
        &&& forall|r2: Region, q: int| #[trigger] pub_at(a2, r2, q) && in_reg(e, f, r2, q) ==> t1.mem[addr(f, r2, q)] == t2.mem[addr(f, r2, q)]
        &&& forall|y: u64| #[trigger] crate::seed::in_image_ro(e.img, f.b, y) ==> t1.mem[y] == t2.mem[y]
    }),
{
    let sec = |j: int| bit8(v.sec, j);
    let a2 = store(a, r, rg, n, sec, v, slot);
    let (t1, t2) = (put_st(s1, x, n, x1 as nat), put_st(s2, x, n, x2 as nat));
    lemma_put_st(s1, x, n, x1 as nat);
    lemma_put_st(s2, x, n, x2 as nat);
    assert forall|r2: Region, q: int| #[trigger] pub_at(a2, r2, q) && in_reg(e, f, r2, q)
        implies t1.mem[addr(f, r2, q)] == t2.mem[addr(f, r2, q)] by {
        lemma_store_pub(a, r, rg, n, sec, v, slot, r2, q);
        if r2 == r && o <= q < o + n {
            let j = q - o;
            assert(in_reg(e, f, r, o + j) && addr(f, r, o + j) == (x + j) as u64);
            assert(!sec(j));
            assert(byte_of(x1 as int, j) == byte_of(x2 as int, j));
        } else {
            lemma_unwritten(e, f, s1, r, o, x, n, r2, q);
        }
    }
    assert forall|y: u64| #[trigger] crate::seed::in_image_ro(e.img, f.b, y) implies t1.mem[y] == t2.mem[y] by {
        lemma_unwritten_img(e, f, s1, r, o, x, n, y);
    }
}

/// Two runs' stores.
#[verifier::spinoff_prover]
pub proof fn lemma_wr2_mem(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, w: Width, v: AbsVal, x1: u64,
    x2: u64, nx: u64)
    requires desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1), agree(e, f, a, s1, s2), lanes_eq(v.sec, x1, x2), w != Width::W16,
        acc(e, a, m, nx, width_bytes(w), true) is Some, val_ok(f, v, x1), val_ok(f, v, x2), a.cmp is None,
    ensures wr2(e, f, a, s1, s2, Opnd::Mem(m), w, v, x1, x2, nx),
{
    let n = width_bytes(w);
    lemma_wmod_pow(w);
    let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
    lemma_acc2(e, f, a, s1, s2, m, nx, n, true);
    let x = ea(s1, m, wrap(f.b + nx));
    let o = lemma_acc_off(e, f, a, s1, m, nx, n, true);
    lemma_span_mapped(e, f, s1, r, o, x, n);
    lemma_span_mapped(e, f, s2, r, o, x, n);
    let sec = |j: int| bit8(v.sec, j);
    let a2 = store(a, r, rg, n, sec, v, w == Width::W8);
    let (t1, t2) = (put_st(s1, x, n, x1 as nat), put_st(s2, x, n, x2 as nat));
    assert(write_opnd(s1, Opnd::Mem(m), w, x1, wrap(f.b + nx)) == Some((t1, seq![crate::sem::Leak::Wr(x, n)])));
    assert(write_opnd(s2, Opnd::Mem(m), w, x2, wrap(f.b + nx)) == Some((t2, seq![crate::sem::Leak::Wr(x, n)])));
    lemma_store_keeps(a, r, rg, n, sec, v, w == Width::W8);
    lemma_wr2_claims(e, f, a, s1, s2, r, rg, n, v, w == Width::W8, o, x, x1, x2);
    lemma_wr2_slots(e, f, a, s1, s2, r, rg, n, v, w == Width::W8, o, x, x1, x2);
    assert(agree(e, f, a2, t1, t2));
}

/// The slots after two runs' stores at one address.
#[verifier::spinoff_prover]
pub proof fn lemma_wr2_slots(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, r: Region, rg: Range, n: nat,
    v: AbsVal, slot: bool, o: int, x: u64, x1: u64, x2: u64)
    requires frame_ok(e, f, s1), frame_ok(e, f, s2), agree(e, f, a, s1, s2), wreg(e, r), span_at(e, f, r, o, x, n),
        mapped(s1, x, n), mapped(s2, x, n), rg.lo <= o <= rg.hi, rg.hi + n <= i128_max(), lanes_eq(v.sec, x1, x2),
        slot ==> n == 8,
    ensures ({
        let a2 = store(a, r, rg, n, |j: int| bit8(v.sec, j), v, slot);
        let (t1, t2) = (put_st(s1, x, n, x1 as nat), put_st(s2, x, n, x2 as nat));
        forall|k: int| 0 <= k < a2.stk.len() ==> slot_eq(e, f, #[trigger] a2.stk[k], t1, t2)
    }),
{
    let sec = |j: int| bit8(v.sec, j);
    let a2 = store(a, r, rg, n, sec, v, slot);
    let (t1, t2) = (put_st(s1, x, n, x1 as nat), put_st(s2, x, n, x2 as nat));
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_eq(e, f, #[trigger] a2.stk[k], t1, t2) by {
        let k0 = lemma_store_slot(a, r, rg, n, sec, v, slot, k);
        let p = a2.stk[k].0 as int;
        if in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) {
            if k0 < 0 {
                assert(addr(f, r, o + 0) == x);
                lemma_slot_new(s1, x, x1);
                lemma_slot_new(s2, x, x2);
            } else {
                assert(slot_eq(e, f, a.stk[k0], s1, s2));
                lemma_slot_kept(e, f, s1, r, o, x, n, x1 as nat, p);
                lemma_slot_kept(e, f, s2, r, o, x, n, x2 as nat, p);
            }
        }
    }
}

/// `wr2`.
pub proof fn lemma_wr2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64,
    x2: u64, nx: u64)
    ensures wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx),
{
    if wr(e, a, o, w, v, nx) is Some && desc(e, f, a, s1) && desc(e, f, a, s2) && (o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2))
        && agree(e, f, a, s1, s2) && a.cmp is None
        && val_ok(f, v, x1) && val_ok(f, v, x2) && lanes_eq(v.sec, x1, x2) {
        match o {
            Opnd::Reg(r) => lemma_wr2_reg(e, f, a, s1, s2, r, w, v, x1, x2, nx),
            Opnd::Mem(m) => lemma_wr2_mem(e, f, a, s1, s2, m, w, v, x1, x2, nx),
            Opnd::RegH(r) => crate::sound_hb::lemma_wr2_regh(e, f, a, s1, s2, r, v, x1, x2, nx),
            _ => {},
        }
    }
}

} // verus!
