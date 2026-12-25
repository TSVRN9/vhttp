//! **Stack bytes read otherwise than they were written**: the middle of a slot, several slots at once, and what is left of a slot that a store meets in part.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::{lemma_rel_ext, rel};
use crate::tv_ret::{x_sub, Sr};
#[cfg(verus_keep_ghost)]
use crate::tv_ret::{lemma_sr_ext, sr_is};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// Bytes `i` to `i + n` of a word in memory.
proof fn lemma_sub(m: Map<u64, u8>, p: u64, k: nat, i: nat, n: u8)
    requires n_ok(n), i + n <= k <= 8, p + k <= u64::MAX,
    ensures le_bytes(m, (p + i) as u64, n as nat) == (le_bytes(m, p, k) / pow2(8 * i)) % bmod(n),
{
    crate::mem_run::lemma_le_max(m, p);
    crate::xops::lemma_le_bound(m, p, k);
    lemma_pow2_top(k);
    let w = le_bytes(m, p, k) as u64;
    let f = mem_rd(m, p as int);
    assert forall|j: int| 0 <= j < n implies #[trigger] f(i + j) == crate::abi_pass::byte_of(w, (i + j) as int) by {
        crate::tv_step_rg::lemma_wrap_id(p);
        crate::ef_load::lemma_le_rd(m, p, 0, k, w, i + j);
    }
    crate::tv_ret::lemma_part(f, w, i as int, i, n);
    crate::tv_entry_sig::lemma_rd_mem(m, p as int, i as int, n as nat);
    crate::tv_step_rg::lemma_wrap_id((p + i) as u64);
}

proof fn lemma_pow2_top(k: nat)
    requires k <= 8,
    ensures pow2(8 * k) <= 0x1_0000_0000_0000_0000,
{
    lemma2_to64();
    if k < 8 { lemma_pow2_strictly_increases(8 * k, 64); }
}

/// A word is its low half and its high one.
proof fn lemma_cat(m: Map<u64, u8>, p: u64, n: nat, k: nat)
    requires p + n + k <= u64::MAX,
    ensures le_bytes(m, p, n + k) == le_bytes(m, p, n) + pow2(8 * n) * le_bytes(m, (p + n) as u64, k),
    decreases n,
{
    lemma2_to64();
    if n > 0 {
        let p1 = (p + 1) as u64;
        crate::tv_step_rg::lemma_wrap_id(p1);
        lemma_cat(m, p1, (n - 1) as nat, k);
        let (y, z) = (le_bytes(m, p1, (n - 1) as nat), le_bytes(m, (p + n) as u64, k));
        let e = pow2((8 * (n - 1)) as nat);
        assert(pow2(8 * n) == 0x100 * e) by { lemma_pow2_adds(8, (8 * (n - 1)) as nat); }
        assert(0x100 * (y + e * z) == 0x100 * y + (0x100 * e) * z) by (nonlinear_arith);
        assert(le_bytes(m, p, n + k) == m[p] as nat + 0x100 * le_bytes(m, p1, (n - 1 + k) as nat));
    } else {
        assert(1 * le_bytes(m, p, k) == le_bytes(m, p, k));
    }
}

/// The high half moved up, with the low one, is their sum.
pub proof fn lemma_or(h: u8, lo: u64, hi: u64)
    requires h == 1 || h == 2 || h == 4, lo < bmod(h), hi < bmod(h),
    ensures op_val(Op::Or, op_val(Op::Shl, hi, (8 * h) as u64), lo) == lo + pow2((8 * h) as nat) * hi,
{
    lemma2_to64();
    if h == 1 {
        assert(8u64 % 64 == 8 && pow2(8) == 0x100 && pow2((8 * h) as nat) == 0x100);
        assert(lo < 0x100 && hi < 0x100 ==> ((hi * 0x100) as u64 | lo) == hi * 0x100 + lo) by (bit_vector);
        crate::tv_step_rg::lemma_wrap_id((hi * 0x100) as u64);
        assert(pow2(8) * hi == hi * 0x100) by { assert(0x100 * hi == hi * 0x100) by (nonlinear_arith); }
        assert(op_val(Op::Shl, hi, 8) == wrap(hi * pow2(8)));
        assert(op_val(Op::Shl, hi, (8 * h) as u64) == hi * 0x100);
        assert(op_val(Op::Or, (hi * 0x100) as u64, lo) == ((hi * 0x100) as u64 | lo));
    } else if h == 2 {
        assert(16u64 % 64 == 16 && pow2(16) == 0x1_0000 && pow2((8 * h) as nat) == 0x1_0000);
        assert(lo < 0x1_0000 && hi < 0x1_0000 ==> ((hi * 0x1_0000) as u64 | lo) == hi * 0x1_0000 + lo) by (bit_vector);
        crate::tv_step_rg::lemma_wrap_id((hi * 0x1_0000) as u64);
        assert(pow2(16) * hi == hi * 0x1_0000) by { assert(0x1_0000 * hi == hi * 0x1_0000) by (nonlinear_arith); }
        assert(op_val(Op::Shl, hi, 16) == wrap(hi * pow2(16)));
        assert(op_val(Op::Shl, hi, (8 * h) as u64) == hi * 0x1_0000);
        assert(op_val(Op::Or, (hi * 0x1_0000) as u64, lo) == ((hi * 0x1_0000) as u64 | lo));
    } else {
        assert(32u64 % 64 == 32 && pow2(32) == 0x1_0000_0000 && pow2((8 * h) as nat) == 0x1_0000_0000);
        assert(lo < 0x1_0000_0000 && hi < 0x1_0000_0000 ==> ((hi * 0x1_0000_0000) as u64 | lo) == hi * 0x1_0000_0000 + lo) by (bit_vector);
        crate::tv_step_rg::lemma_wrap_id((hi * 0x1_0000_0000) as u64);
        assert(pow2(32) * hi == hi * 0x1_0000_0000) by { assert(0x1_0000_0000 * hi == hi * 0x1_0000_0000) by (nonlinear_arith); }
        assert(op_val(Op::Shl, hi, 32) == wrap(hi * pow2(32)));
        assert(op_val(Op::Shl, hi, (8 * h) as u64) == hi * 0x1_0000_0000);
        assert(op_val(Op::Or, (hi * 0x1_0000_0000) as u64, lo) == ((hi * 0x1_0000_0000) as u64 | lo));
    }
}

/// The `n` bytes at `rsp0 - off` are the term `t`.
pub open spec fn held(n0: Seq<Node>, m: MS, stk: u64, off: u64, n: u8, n1: Seq<Node>, t: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m, stk, s) ==> le_bytes(s.mem, (lay.rsp - off) as u64, n as nat) == val(n1, q, t)
}

/// A part of slot `k`.
fn of_slot(a: &mut Arena, stk: u64, m: &MS, i: usize, off: u64, n: u8) -> (t: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), n_ok(n), i < m.stk@.len(), off <= m.stk@[i as int].off, m.stk@[i as int].off - off + n <= m.stk@[i as int].n, n <= off,
    ensures grew(*old(a), *final(a), t), held(old(a).ns@, *m, stk, off, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    let k = m.stk[i];
    proof { assert(slot_in(a0.ns@, stk, m.stk@[i as int])); }
    let d = k.off - off;
    let t = x_sub(a, k.t, d as usize, n);
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies le_bytes(s.mem, (lay.rsp - off) as u64, n as nat) == val(a.ns@, q, t) by {
            let p = (lay.rsp - k.off) as u64;
            assert(le_bytes(s.mem, p, k.n as nat) == val(a0.ns@, q, k.t)) by { assert(m.stk@[i as int] == k); }
            lemma_sub(s.mem, p, k.n as nat, d as nat, n);
        }
    }
    t
}

/// The `n` bytes at `rsp0 - off`, from the slots that have them.
pub fn glued(a: &mut Arena, stk: u64, m: &MS, off: u64, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), n_ok(n), n <= off <= stk,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && held(old(a).ns@, *m, stk, off, n, final(a).ns@, t),
    decreases n,
{
    let ghost a0 = *a;
    let mut i: usize = 0;
    while i < m.stk.len()
        invariant i <= m.stk@.len(), *a == a0, a0 == *old(a), a0.wf(), ms_in(a0.ns@, stk, *m), n_ok(n), n <= off <= stk,
        decreases m.stk@.len() - i,
    {
        let k = m.stk[i];
        if k.off >= off && k.off - off <= 8 && k.off - off + n as u64 <= k.n as u64 { return Some(of_slot(a, stk, m, i, off, n)); }
        i += 1;
    }
    proof { lemma_ext_refl(a0); }
    if n == 1 { return None; }
    let h = n / 2;
    let lo = glued(a, stk, m, off, h)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, *m); }
    let hi = match glued(a, stk, m, off - h as u64, h) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    let u = bin_c(a, Op::Shl, hi, 8 * h as u64, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a1, a2); lemma_ext(a2, a3); }
    let t = bin(a, Op::Or, u, lo, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies le_bytes(s.mem, (lay.rsp - off) as u64, n as nat) == val(a.ns@, q, t) by {
            assert(rel(a1.ns@, q, lay, s0, *m, stk, s));
            let p = (lay.rsp - off) as u64;
            lemma_ext_val(a1, a2, q, lo);
            lemma_ext_val(a2, a3, q, lo);
            assert((lay.rsp - (off - h)) as u64 == (p + h) as u64);
            crate::tv_bits::lemma_le_bmod(s.mem, p, h);
            crate::tv_bits::lemma_le_bmod(s.mem, (p + h) as u64, h);
            lemma_or(h, val(a1.ns@, q, lo), val(a2.ns@, q, hi));
            lemma_cat(s.mem, p, h as nat, h as nat);
        }
    }
    Some(t)
}

// ---- several writes at once ----

proof fn lemma_rd_cat(rd: spec_fn(int) -> u8, o: int, n: nat, k: nat)
    ensures rd_le(rd, o, n + k) == rd_le(rd, o, n) + pow2(8 * n) * rd_le(rd, o + n, k),
    decreases n,
{
    lemma2_to64();
    if n > 0 {
        lemma_rd_cat(rd, o + 1, (n - 1) as nat, k);
        let (y, z) = (rd_le(rd, o + 1, (n - 1) as nat), rd_le(rd, o + n, k));
        let e = pow2((8 * (n - 1)) as nat);
        assert(pow2(8 * n) == 0x100 * e) by { lemma_pow2_adds(8, (8 * (n - 1)) as nat); }
        assert(0x100 * (y + e * z) == 0x100 * y + (0x100 * e) * z) by (nonlinear_arith);
    } else {
        assert(1 * rd_le(rd, o, k) == rd_le(rd, o, k));
    }
}

proof fn lemma_rd_top(rd: spec_fn(int) -> u8, o: int, n: nat)
    ensures n == 1 ==> rd_le(rd, o, n) < 0x100, n == 2 ==> rd_le(rd, o, n) < 0x1_0000, n == 4 ==> rd_le(rd, o, n) < 0x1_0000_0000,
{
    reveal_with_fuel(rd_le, 5);
}

/// The `n` bytes at `off` of the area at `p` after the writes, `tv_ret::x_log` in halves where no write has them all.
pub fn from_log(a: &mut Arena, p: usize, z: u64, log: &Vec<Wr>, off: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(p), log_in(old(a).ns@, log@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(old(a).ns@, q, Sr::Mem { p, z, log: *log }, rd)
            ==> val(final(a).ns@, q, t) == rd_le(rd, off as int, n as nat),
    decreases n,
{
    hide(rd_le);
    hide(op_val);
    let ghost a0 = *a;
    let ghost sr = Sr::Mem { p, z, log: *log };
    let r = crate::tv_ret::x_log(a, p, z, log, off, n);
    if r.is_some() || n == 1 || off > 0xffff_ff00 { return r; }
    let ghost a1 = *a;
    proof { lemma_sr_ext(a0, a1, sr); }
    let h = n / 2;
    let lo = match from_log(a, p, z, log, off, h) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_sr_ext(a0, a2, sr); }
    let hi = match from_log(a, p, z, log, off + h as usize, h) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    let ghost a3 = *a;
    let u = bin_c(a, Op::Shl, hi, 8 * h as u64, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a2, a3); lemma_ext(a3, a4); }
    let t = bin(a, Op::Or, u, lo, 8);
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(a0.ns@, q, sr, rd) implies val(a.ns@, q, t) == rd_le(rd, off as int, n as nat) by {
            assert(sr_is(a1.ns@, q, sr, rd) && sr_is(a2.ns@, q, sr, rd));
            lemma_ext_val(a2, a3, q, lo);
            lemma_ext_val(a3, a4, q, lo);
            lemma_rd_top(rd, off as int, h as nat);
            lemma_rd_top(rd, off + h, h as nat);
            lemma_or(h, val(a2.ns@, q, lo), val(a3.ns@, q, hi));
            lemma_rd_cat(rd, off as int, h as nat, h as nat);
        }
    }
    Some(t)
}

// ---- what a store leaves of a slot ----

/// `m1` is `m0` with more slots, and says no more of the state.
pub open spec fn more(n0: Seq<Node>, m0: MS, stk: u64, n1: Seq<Node>, m1: MS) -> bool {
    &&& ms_in(n1, stk, m1) && m1.g == m0.g && m1.fl == m0.fl && m1.pc == m0.pc && m1.log == m0.log && m1.x == m0.x && m1.hs == m0.hs
    &&& m0.stk@.len() <= m1.stk@.len() && forall|j: int| 0 <= j < m0.stk@.len() ==> #[trigger] m1.stk@[j] == m0.stk@[j]
    &&& forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m0, stk, s) ==> rel(n1, q, lay, s0, m1, stk, s)
}

/// A part of slot `i` is a slot too.
fn add_part(a: &mut Arena, stk: u64, m: &mut MS, i: usize, off: u64, n: u8)
    requires
        old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), n_ok(n), i < old(m).stk@.len(), n <= off,
        off <= old(m).stk@[i as int].off, old(m).stk@[i as int].off - off + n <= old(m).stk@[i as int].n,
    ensures final(a).wf(), ext(*old(a), *final(a)), more(old(a).ns@, *old(m), stk, final(a).ns@, *final(m)),
{
    let ghost (a0, m0) = (*a, *m);
    let t = of_slot(a, stk, m, i, off, n);
    m.stk.push(Slot { off, n, t });
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        assert(slot_in(a0.ns@, stk, m0.stk@[i as int]) && off_holes(m0.hs@, m0.stk@[i as int].off, m0.stk@[i as int].n));
        assert forall|j: int| 0 <= j < m.stk@.len() implies slot_in(a.ns@, stk, #[trigger] m.stk@[j]) && off_holes(m.hs@, m.stk@[j].off, m.stk@[j].n) by { if j < m0.stk@.len() { assert(m.stk@[j] == m0.stk@[j]); } }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) implies rel(a.ns@, q, lay, s0, *m, stk, s) by {
            assert(rel(a.ns@, q, lay, s0, m0, stk, s));
            assert forall|j: int| 0 <= j < m.stk@.len() implies le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[j]).off) as u64, m.stk@[j].n as nat) == val(a.ns@, q, m.stk@[j].t) by {
                if j < m0.stk@.len() { assert(m.stk@[j] == m0.stk@[j]); }
            }
        }
    }
}

/// The `r` bytes of slot `i` from `rsp0 - off` on, in words.
fn add_parts(a: &mut Arena, stk: u64, m: &mut MS, i: usize, off: u64, r: u8)
    requires
        old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), i < old(m).stk@.len(), r <= off, r < 8,
        off <= old(m).stk@[i as int].off, old(m).stk@[i as int].off - off + r <= old(m).stk@[i as int].n,
    ensures final(a).wf(), ext(*old(a), *final(a)), more(old(a).ns@, *old(m), stk, final(a).ns@, *final(m)),
    decreases r,
{
    let ghost (a0, m0) = (*a, *m);
    proof { lemma_ext_refl(a0); }
    if r == 0 { return; }
    let n: u8 = if r >= 4 { 4 } else if r >= 2 { 2 } else { 1 };
    add_part(a, stk, m, i, off, n);
    let ghost (a1, m1) = (*a, *m);
    add_parts(a, stk, m, i, off - n as u64, r - n);
    proof { lemma_ext_trans(a0, a1, *a); lemma_more_trans(a0.ns@, m0, stk, a1.ns@, m1, a.ns@, *m); }
}

proof fn lemma_more_trans(n0: Seq<Node>, m0: MS, stk: u64, n1: Seq<Node>, m1: MS, n2: Seq<Node>, m2: MS)
    requires more(n0, m0, stk, n1, m1), more(n1, m1, stk, n2, m2),
    ensures more(n0, m0, stk, n2, m2),
{
    assert forall|j: int| 0 <= j < m0.stk@.len() implies #[trigger] m2.stk@[j] == m0.stk@[j] by { assert(m1.stk@[j] == m0.stk@[j]); }
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m0, stk, s) implies rel(n2, q, lay, s0, m2, stk, s) by { assert(rel(n1, q, lay, s0, m1, stk, s)); }
}

/// Before a store of `n` bytes at `rsp0 - off`: the parts of the slots that it meets which it does not write.
pub fn spare(a: &mut Arena, stk: u64, m: &mut MS, off: u64, n: u8)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), n_ok(n), n <= off <= stk,
    ensures final(a).wf(), ext(*old(a), *final(a)), more(old(a).ns@, *old(m), stk, final(a).ns@, *final(m)),
{
    let ghost (a0, m0) = (*a, *m);
    proof { lemma_ext_refl(a0); }
    let l = m.stk.len();
    let mut i: usize = 0;
    while i < l
        invariant i <= l == m0.stk@.len(), a.wf(), ext(a0, *a), more(a0.ns@, m0, stk, a.ns@, *m), n_ok(n), n <= off <= stk,
        decreases l - i,
    {
        let k = m.stk[i];
        proof { assert(slot_in(a.ns@, stk, m.stk@[i as int])); }
        let e = k.off - k.n as u64;
        let f = off - n as u64;
        if e < off && f < k.off {
            let ghost (a1, m1) = (*a, *m);
            if k.off > off { add_parts(a, stk, m, i, k.off, (k.off - off) as u8); }
            else { proof { lemma_ext_refl(a1); } }
            let ghost (a2, m2) = (*a, *m);
            if f > e { assert(m2.stk@[i as int] == m1.stk@[i as int]); add_parts(a, stk, m, i, f, (f - e) as u8); }
            else { proof { lemma_ext_refl(a2); } }
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, *a);
                lemma_more_trans(a0.ns@, m0, stk, a1.ns@, m1, a2.ns@, m2);
                lemma_more_trans(a0.ns@, m0, stk, a2.ns@, m2, a.ns@, *m);
            }
        }
        i += 1;
    }
}

} // verus!
