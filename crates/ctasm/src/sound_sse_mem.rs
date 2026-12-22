//! The SSE group's memory side (B3e): 128-bit and narrower loads of an XMM register read lanes `mem16` describes,
//! stores of an XMM register's low lanes keep the frame and the claims, a 16-byte aligned access has an aligned
//! address, and an XMM write keeps the described state.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, mem_sec, store, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{aligned, mem16, set_xmm as aset_xmm};
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, le_bytes, mapped, writable};
#[cfg(verus_keep_ghost)]
use crate::sem_sse::set_xmm as sx;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_le_bytes;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_pow256_add, lemma_pow256_pos};
#[cfg(verus_keep_ghost)]
use crate::sound_sse_lane::{lemma_bit16_mk16, lemma_pow256_16};
#[cfg(verus_keep_ghost)]
use crate::sound_wr::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// An XMM write keeps the described state.
pub proof fn lemma_xmm_desc(e: Env, f: Frame, a: AbsSt, s: MState, x: u8, m: u16, v: u128)
    requires desc(e, f, a, s), x < 16,
    ensures desc(e, f, aset_xmm(a, x, m), sx(s, x, v)),
{
    let (a2, t) = (aset_xmm(a, x, m), sx(s, x, v));
    assert(wf(a2));
    assert(frame_ok(e, f, t));
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[k], t) by {
        assert(slot_ok(e, f, a.stk[k], s));
        assert(t.mem == s.mem);
        crate::sound_bytes::lemma_read64_frame(s, t, addr(f, Region::Stack, a.stk[k].0 as int));
    }
}

/// An XMM write of lanes that agree keeps two runs related.
pub proof fn lemma_xmm_agree(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, x: u8, m: u16, v1: u128, v2: u128)
    requires agree(e, f, a, s1, s2), wf(a), x < 16, s1.xmm.len() == 16, s2.xmm.len() == 16, lanes16_eq(m, v1, v2),
    ensures agree(e, f, aset_xmm(a, x, m), sx(s1, x, v1), sx(s2, x, v2)),
{
    let (a2, t1, t2) = (aset_xmm(a, x, m), sx(s1, x, v1), sx(s2, x, v2));
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a2.xmm[k], t1.xmm[k], t2.xmm[k]) by {
        if k != x as int {
            assert(lanes16_eq(a.xmm[k], s1.xmm[k], s2.xmm[k]));
        } else {
            assert(a2.xmm[k] == m && t1.xmm[k] == v1 && t2.xmm[k] == v2);
        }
    }
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_eq(e, f, #[trigger] a2.stk[k], t1, t2) by {
        assert(slot_eq(e, f, a.stk[k], s1, s2));
        let a0 = addr(f, Region::Stack, a.stk[k].0 as int);
        crate::sound_bytes::lemma_read64_frame(s1, t1, a0);
        crate::sound_bytes::lemma_read64_frame(s2, t2, a0);
    }
    assert forall|r2: Region, q: int| #[trigger] pub_at(a2, r2, q) implies pub_at(a, r2, q) by {
        assert(a2.mem == a.mem);
    }
}

/// `256^n <= 2^128` for `n <= 16`, so an `n`-byte load fits a `u128`.
pub proof fn lemma_pow256_le16(n: nat)
    requires n <= 16,
    ensures pow256(n) <= 0x1_0000_0000_0000_0000_0000_0000_0000_0000int,
{
    lemma_pow256_16();
    lemma_pow256_pos((16 - n) as nat);
    lemma_pow256_add(n, (16 - n) as nat);
    lemma_pow256_pos(n);
    assert(pow256(n) <= pow256(n) * pow256((16 - n) as nat)) by (nonlinear_arith) requires pow256((16 - n) as nat) >= 1, pow256(n) > 0;
}

/// An `n`-byte read at an access `acc` allows: both runs read at one address, every byte mapped, and the lanes
/// `mem16` calls public agree.
#[verifier::spinoff_prover]
pub proof fn lemma_load_lanes(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat)
    requires rel_ok(e, f, a, s1), rel_ok(e, f, a, s2), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), 1 <= n <= 16, acc(e, a, m, nx, n, false) is Some,
    ensures ({
        let (r, rg) = acc(e, a, m, nx, n, false)->Some_0;
        let x = ea(s1, m, wrap(f.b + nx));
        &&& ea(s2, m, wrap(f.b + nx)) == x
        &&& mapped(s1, x, n) && mapped(s2, x, n) && x + n <= 0x1_0000_0000_0000_0000int
        &&& lanes16_eq(mem16(a, r, rg, n), le_bytes(s1.mem, x, n) as u128, le_bytes(s2.mem, x, n) as u128)
    }),
{
    let (r, rg) = acc(e, a, m, nx, n, false)->Some_0;
    let o = lemma_acc_off(e, f, a, s1, m, nx, n, false);
    let x = ea(s1, m, wrap(f.b + nx));
    lemma_acc2(e, f, a, s1, s2, m, nx, n, false);
    lemma_span_mapped(e, f, s1, r, o, x, n);
    lemma_span_mapped(e, f, s2, r, o, x, n);
    lemma_pow256_le16(n);
    lemma_le_bytes(s1.mem, x, n, 0);
    lemma_le_bytes(s2.mem, x, n, 0);
    assert forall|j: int| #![trigger byte_of(le_bytes(s1.mem, x, n) as u128 as int, j)] 0 <= j < 16 && !bit16(mem16(a, r, rg, n), j)
        implies byte_of(le_bytes(s1.mem, x, n) as u128 as int, j) == byte_of(le_bytes(s2.mem, x, n) as u128 as int, j) by {
        lemma_bit16_mk16(|j: int| j < n && mem_sec(a, r, rg, j), j);
        lemma_le_bytes(s1.mem, x, n, j);
        lemma_le_bytes(s2.mem, x, n, j);
        if j < n {
            let y = addr(f, r, o + j);
            assert(in_reg(e, f, r, o + j) && y == (x + j) as u64);
            if r is Image {
                assert(in_image(e.img, f.b, y));
            } else {
                assert(all_pub(a, r, rg.lo + j, rg.hi + j));
                assert(pub_at(a, r, o + j));
            }
            assert(s1.mem[y] == s2.mem[y]);
        }
    }
}

/// A provably aligned access is at an address divisible by 16.
#[verifier::spinoff_prover]
pub proof fn lemma_acc_aligned(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool)
    requires rel_ok(e, f, a, s), desc(e, f, a, s), n >= 1, acc(e, a, m, nx, n, w) is Some, ({
        let (r, rg) = acc(e, a, m, nx, n, w)->Some_0;
        aligned(r, rg)
    }),
    ensures ea(s, m, wrap(f.b + nx)) % 16 == 0,
{
    let (r, rg) = acc(e, a, m, nx, n, w)->Some_0;
    let o = lemma_acc_off(e, f, a, s, m, nx, n, w);
    let x = ea(s, m, wrap(f.b + nx));
    assert(in_reg(e, f, r, o + 0));
    lemma_reg_addr(e, f, s, r, o);
    assert(o == rg.lo);
    match r {
        Region::Stack => {
            assert(x as int == f.rsp0 as int + o);
            assert((f.rsp0 + 8) % 16 == 0 && (rg.lo + 8) % 16 == 0);
            assert(x % 16 == 0) by (nonlinear_arith) requires x as int == f.rsp0 as int + o, (f.rsp0 + 8) % 16 == 0, (o + 8) % 16 == 0;
        },
        Region::Image => {
            assert(f.b % 4096 == 0);
            assert(x == wrap(f.b + o));
            assert((f.b + o) % 16 == 0) by (nonlinear_arith) requires f.b % 4096 == 0, o % 16 == 0;
            vstd::arithmetic::div_mod::lemma_mod_mod(f.b + o, 16, 0x1000_0000_0000_0000int);
            assert(16 * 0x1000_0000_0000_0000int == 0x1_0000_0000_0000_0000int);
        },
        _ => {},
    }
}

/// A store of an XMM register's low `n` lanes keeps the described state.
#[verifier::spinoff_prover]
pub proof fn lemma_xstore1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, mk: u16, v: nat)
    requires rel_ok(e, f, a, s), desc(e, f, a, s), a.cmp is None, 1 <= n <= 16, acc(e, a, m, nx, n, true) is Some,
    ensures ({
        let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
        let x = ea(s, m, wrap(f.b + nx));
        writable(s, x, n) && desc(e, f, store(a, r, rg, n, |j: int| bit16(mk, j), top8(), false), put_st(s, x, n, v))
    }),
{
    let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
    let x = ea(s, m, wrap(f.b + nx));
    let o = lemma_acc_off(e, f, a, s, m, nx, n, true);
    lemma_span_mapped(e, f, s, r, o, x, n);
    let sec = |j: int| bit16(mk, j);
    let a2 = store(a, r, rg, n, sec, top8(), false);
    let t = put_st(s, x, n, v);
    lemma_store_keeps(a, r, rg, n, sec, top8(), false);
    lemma_frame_put(e, f, s, r, o, x, n, v);
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[k], t) by {
        let k0 = lemma_store_slot(a, r, rg, n, sec, top8(), false, k);
        let p = a2.stk[k].0 as int;
        if in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) {
            assert(k0 >= 0);
            assert(slot_ok(e, f, a.stk[k0], s));
            lemma_slot_kept(e, f, s, r, o, x, n, v, p);
        }
    }
    assert(desc(e, f, a2, t));
}

/// Two runs' stores of lanes that agree on the public ones stay related.
#[verifier::spinoff_prover]
pub proof fn lemma_xstore2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat, mk: u16, v1: nat, v2: nat)
    requires rel_ok(e, f, a, s1), rel_ok(e, f, a, s2), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), 1 <= n <= 16, acc(e, a, m, nx, n, true) is Some,
        forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < n && !bit16(mk, j) ==> byte_of(v1 as int, j) == byte_of(v2 as int, j),
    ensures ({
        let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
        let x = ea(s1, m, wrap(f.b + nx));
        &&& ea(s2, m, wrap(f.b + nx)) == x && writable(s2, x, n)
        &&& agree(e, f, store(a, r, rg, n, |j: int| bit16(mk, j), top8(), false), put_st(s1, x, n, v1), put_st(s2, x, n, v2))
    }),
{
    let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
    lemma_acc2(e, f, a, s1, s2, m, nx, n, true);
    let x = ea(s1, m, wrap(f.b + nx));
    let o = lemma_acc_off(e, f, a, s1, m, nx, n, true);
    lemma_span_mapped(e, f, s1, r, o, x, n);
    lemma_span_mapped(e, f, s2, r, o, x, n);
    let sec = |j: int| bit16(mk, j);
    let a2 = store(a, r, rg, n, sec, top8(), false);
    let (t1, t2) = (put_st(s1, x, n, v1), put_st(s2, x, n, v2));
    lemma_store_keeps(a, r, rg, n, sec, top8(), false);
    lemma_put_st(s1, x, n, v1);
    lemma_put_st(s2, x, n, v2);
    assert forall|r2: Region, q: int| #[trigger] pub_at(a2, r2, q) && in_reg(e, f, r2, q) implies t1.mem[addr(f, r2, q)] == t2.mem[addr(f, r2, q)] by {
        lemma_store_pub(a, r, rg, n, sec, top8(), false, r2, q);
        if r2 == r && o <= q < o + n {
            let j = q - o;
            assert(in_reg(e, f, r, o + j) && addr(f, r, o + j) == (x + j) as u64);
            assert(!sec(j));
        } else {
            lemma_unwritten(e, f, s1, r, o, x, n, r2, q);
        }
    }
    assert forall|y: u64| #[trigger] crate::seed::in_image_ro(e.img, f.b, y) implies t1.mem[y] == t2.mem[y] by {
        lemma_unwritten_img(e, f, s1, r, o, x, n, y);
    }
    assert forall|k: int| 0 <= k < a2.stk.len() implies slot_eq(e, f, #[trigger] a2.stk[k], t1, t2) by {
        let k0 = lemma_store_slot(a, r, rg, n, sec, top8(), false, k);
        let p = a2.stk[k].0 as int;
        if in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) {
            assert(k0 >= 0);
            assert(slot_eq(e, f, a.stk[k0], s1, s2));
            lemma_slot_kept(e, f, s1, r, o, x, n, v1, p);
            lemma_slot_kept(e, f, s2, r, o, x, n, v2, p);
        }
    }
    assert(a2.gpr == a.gpr && a2.flags == a.flags && a2.xmm == a.xmm);
    assert(t1.gpr == s1.gpr && t2.gpr == s2.gpr && t1.xmm == s1.xmm && t2.xmm == s2.xmm && t1.flags == s1.flags && t2.flags == s2.flags);
    assert(agree(e, f, a2, t1, t2));
}

} // verus!
