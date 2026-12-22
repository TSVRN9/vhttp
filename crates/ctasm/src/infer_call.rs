//! Inference's helpers (docs/design/ct-asm.md §6.3, §8): the entry state of a root (the exec twin of
//! `judge::seed_state`), the context rule for merging entries (a callee's return address must survive a join, so one
//! entry per call site), and the stack bound that turns recursion into `Err`. Untrusted: `check_cert` decides.
use crate::isa::Gpr;
#[cfg(verus_keep_ghost)]
use crate::isa::gpr_index;
#[cfg(verus_keep_ghost)]
use crate::judge::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{i128_max, low8, ptr_at, top8};
use crate::seed::*;
use crate::taint::*;
use crate::taint_ops::{eq_kind, slot_at_x};
use vstd::prelude::*;

verus! {

/// A recursive callee grows the stack without bound: a root deeper than this is rejected.
pub const MAX_STACK: i128 = 0x10_0000;

/// A register's index in `AbsState::gpr`.
pub fn gx(g: Gpr) -> (r: usize)
    ensures r < 16, r == gpr_index(g),
{
    match g {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
        Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
        Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

const U64_MAX: i128 = 0xffff_ffff_ffff_ffff;

fn top8_x() -> (r: AbsVal)
    ensures r == top8(),
{
    AbsVal { sec: 0xff, kind: Kind::Num, range: Range { lo: 0, hi: U64_MAX, lt: None } }
}

fn low8_x(b: u8) -> (r: u8)
    ensures r == low8(b as nat),
{
    proof {
        if b >= 8 { assert(low8(b as nat) == low8(8)); assert(low8(8) == 0xffu8) by (compute); }
        else if b == 0 { assert(low8(0) == 0u8) by (compute); }
        else if b == 1 { assert(low8(1) == 1u8) by (compute); }
        else if b == 2 { assert(low8(2) == 3u8) by (compute); }
        else if b == 3 { assert(low8(3) == 7u8) by (compute); }
        else if b == 4 { assert(low8(4) == 15u8) by (compute); }
        else if b == 5 { assert(low8(5) == 31u8) by (compute); }
        else if b == 6 { assert(low8(6) == 63u8) by (compute); }
        else { assert(low8(7) == 127u8) by (compute); }
    }
    match b { 0 => 0, 1 => 1, 2 => 3, 3 => 7, 4 => 15, 5 => 31, 6 => 63, 7 => 127, _ => 0xff }
}

fn ptr_x(r: Region) -> (v: AbsVal)
    ensures v == ptr_at(r, 0),
{
    AbsVal { sec: 0, kind: Kind::Ptr(r), range: Range { lo: 0, hi: 0, lt: None } }
}

fn vlen_x(k: u64, z: u64) -> (v: AbsVal)
    ensures v == view_len(k as int, z),
{
    if z == 1 {
        AbsVal { sec: 0, kind: Kind::Ptr(Region::Len(k)), range: Range { lo: 0, hi: 0, lt: None } }
    } else {
        AbsVal { sec: 0, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: Some((Sym::ViewLen(k), 1)) } }
    }
}

/// `judge::seed_regs(seed, |views|)`.
fn seed_gpr_x(seed: &Seed) -> (gpr: Vec<AbsVal>)
    ensures gpr@ == seed_regs(*seed, seed.views@.len()),
{
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, gpr@.len() == k,
            forall|r: int| 0 <= r < k ==> #[trigger] gpr@[r] == (if r == 4 { ptr_at(Region::Stack, 0) } else { top8() }),
        decreases 16 - k,
    {
        gpr.push(if k == 4 { ptr_x(Region::Stack) } else { top8_x() });
        k += 1;
    }
    assert(gpr@ =~= seed_regs_pub(seed.pub_bytes@, 0));
    let mut i = 0;
    while i < seed.pub_bytes.len()
        invariant i <= seed.pub_bytes@.len(), gpr@.len() == 16, gpr@ == seed_regs_pub(seed.pub_bytes@, i as nat),
        decreases seed.pub_bytes.len() - i,
    {
        let (loc, b) = seed.pub_bytes[i];
        if let Loc::Reg(g) = loc {
            let x = gx(g);
            let v = gpr[x];
            gpr.set(x, AbsVal { sec: v.sec & !low8_x(b), ..v });
        }
        i += 1;
    }
    let mut j = 0;
    while j < seed.views.len()
        invariant j <= seed.views@.len(), gpr@.len() == 16, gpr@ == seed_regs(*seed, j as nat),
        decreases seed.views.len() - j,
    {
        let v = seed.views[j];
        if let Loc::Reg(g) = v.ptr { gpr.set(gx(g), ptr_x(Region::View(j as u64))); }
        if let ViewLen::At(Loc::Reg(g), z) = v.len { gpr.set(gx(g), vlen_x(j as u64, z)); }
        j += 1;
    }
    gpr
}

pub open spec fn pub_iv(p: (Loc, u8)) -> (i128, i128, bool) {
    match p {
        (Loc::Stack(o), b) => (o as i128, (o + if b < 8 { b as int } else { 8 }) as i128, false),
        _ => (0, 0, true),
    }
}

pub open spec fn view_iv(vs: Seq<ArgView>, j: int) -> (i128, i128, bool) {
    match (j % 2 == 0, vs[j / 2].ptr, vs[j / 2].len) {
        (true, Loc::Stack(o), _) | (false, _, ViewLen::At(Loc::Stack(o), _)) => (o as i128, (o + 8) as i128, false),
        _ => (0, 0, true),
    }
}

/// `judge::seed_stack(seed)`.
fn seed_stack_x(seed: &Seed) -> (r: Vec<(i128, i128, bool)>)
    ensures r@ == seed_stack(*seed),
{
    let ghost pb = seed.pub_bytes@;
    let ghost vs = seed.views@;
    let mut r: Vec<(i128, i128, bool)> = Vec::new();
    let mut i = 0;
    while i < seed.pub_bytes.len()
        invariant i <= pb.len(), pb == seed.pub_bytes@, r@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == pub_iv(pb[k]),
        decreases seed.pub_bytes.len() - i,
    {
        let (loc, b) = seed.pub_bytes[i];
        r.push(match loc { Loc::Stack(o) => (o as i128, o as i128 + if b < 8 { b as i128 } else { 8 }, false), _ => (0, 0, true) });
        i += 1;
    }
    let mut j = 0;
    while j < seed.views.len()
        invariant j <= vs.len(), vs == seed.views@, r@.len() == pb.len() + 2 * j,
            forall|k: int| 0 <= k < pb.len() ==> #[trigger] r@[k] == pub_iv(pb[k]),
            forall|k: int| 0 <= k < 2 * j ==> #[trigger] r@[pb.len() + k] == view_iv(vs, k),
        decreases seed.views.len() - j,
    {
        let v = seed.views[j];
        let ghost n = r@.len();
        r.push(match v.ptr { Loc::Stack(o) => (o as i128, o as i128 + 8, false), _ => (0, 0, true) });
        r.push(match v.len { ViewLen::At(Loc::Stack(o), _) => (o as i128, o as i128 + 8, false), _ => (0, 0, true) });
        proof {
            assert((2 * j) / 2 == j && (2 * j) % 2 == 0 && (2 * j + 1) / 2 == j && (2 * j + 1) % 2 == 1);
            assert(r@[pb.len() + 2 * j] == view_iv(vs, 2 * j));
            assert(r@[pb.len() + 2 * j + 1] == view_iv(vs, 2 * j + 1));
            assert forall|k: int| 0 <= k < 2 * (j + 1) implies #[trigger] r@[pb.len() + k] == view_iv(vs, k) by {
                if k >= 2 * j { assert(k == 2 * j || k == 2 * j + 1); }
            }
        }
        j += 1;
    }
    r.push((0, 8, false));
    proof {
        let s = seed_stack(*seed);
        assert forall|k: int| 0 <= k < r@.len() implies #[trigger] r@[k] == s[k] by {
            if pb.len() <= k < pb.len() + 2 * vs.len() { assert(r@[pb.len() + (k - pb.len())] == view_iv(vs, k - pb.len())); }
        }
        assert(r@ =~= s);
    }
    r
}

pub open spec fn slot_e(vs: Seq<ArgView>, j: int) -> (i128, AbsVal) {
    let k = j / 2;
    if j % 2 == 0 {
        match vs[k].ptr { Loc::Stack(o) => (o as i128, view_ptr(k)), _ => no_slot() }
    } else {
        match vs[k].len { ViewLen::At(Loc::Stack(o), z) => (o as i128, view_len(k, z)), _ => no_slot() }
    }
}

/// `judge::seed_slots(views)`.
fn seed_slots_x(seed: &Seed) -> (r: Vec<(i128, AbsVal)>)
    ensures r@ == seed_slots(seed.views@),
{
    let ghost vs = seed.views@;
    let mut r: Vec<(i128, AbsVal)> = Vec::new();
    let mut j = 0;
    while j < seed.views.len()
        invariant j <= vs.len(), vs == seed.views@, r@.len() == 2 * j,
            forall|k: int| 0 <= k < 2 * j ==> #[trigger] r@[k] == slot_e(vs, k),
        decreases seed.views.len() - j,
    {
        let v = seed.views[j];
        let no = (i128::MIN, top8_x());
        r.push(match v.ptr { Loc::Stack(o) => (o as i128, ptr_x(Region::View(j as u64))), _ => no });
        r.push(match v.len { ViewLen::At(Loc::Stack(o), z) => (o as i128, vlen_x(j as u64, z)), _ => no });
        proof {
            assert((2 * j) / 2 == j && (2 * j) % 2 == 0 && (2 * j + 1) / 2 == j && (2 * j + 1) % 2 == 1);
            assert(r@[2 * j] == slot_e(vs, 2 * j));
            assert(r@[2 * j + 1] == slot_e(vs, 2 * j + 1));
            assert forall|k: int| 0 <= k < 2 * (j + 1) implies #[trigger] r@[k] == slot_e(vs, k) by {
                if k >= 2 * j { assert(k == 2 * j || k == 2 * j + 1); }
            }
        }
        j += 1;
    }
    r.push((0, AbsVal { sec: 0, kind: Kind::RetAddr(0), range: Range { lo: 0, hi: 0, lt: None } }));
    assert(r@ =~= seed_slots(vs));
    r
}

pub open spec fn view_reg(vs: Seq<ArgView>, k: int) -> RegT {
    RegT { region: Region::View(k as u64), ivs: if vs[k].secret { seq![] } else { seq![(0i128, i128_max() as i128, false)] } }
}

/// `judge::seed_state(seed).mem`, element by element.
fn seed_mem_x(seed: &Seed) -> (r: Vec<RegionTaint>)
    ensures r@.len() == seed.views@.len() + 1,
        r@[0]@ == (RegT { region: Region::Stack, ivs: seed_stack(*seed) }),
        forall|k: int| 1 <= k < r@.len() ==> #[trigger] r@[k]@ == view_reg(seed.views@, k - 1),
{
    let mut r: Vec<RegionTaint> = Vec::new();
    r.push(RegionTaint { region: Region::Stack, ivs: seed_stack_x(seed) });
    let mut j = 0;
    while j < seed.views.len()
        invariant j <= seed.views@.len(), r@.len() == j + 1,
            r@[0]@ == (RegT { region: Region::Stack, ivs: seed_stack(*seed) }),
            forall|k: int| 1 <= k < r@.len() ==> #[trigger] r@[k]@ == view_reg(seed.views@, k - 1),
        decreases seed.views.len() - j,
    {
        let mut ivs: Vec<(i128, i128, bool)> = Vec::new();
        if !seed.views[j].secret { ivs.push((0, i128::MAX, false)); }
        proof {
            if seed.views@[j as int].secret { assert(ivs@ =~= seq![]); }
            else { assert(ivs@ =~= seq![(0i128, i128_max() as i128, false)]); }
        }
        r.push(RegionTaint { region: Region::View(j as u64), ivs });
        j += 1;
    }
    r
}

/// `judge::seed_state(seed)`: the entry state of a root.
pub fn seed_state_x(seed: &Seed) -> (r: AbsState)
    ensures r@ == seed_state(*seed),
{
    let gpr = seed_gpr_x(seed);
    let mem = seed_mem_x(seed);
    let stk = seed_slots_x(seed);
    let mut flags: Vec<FlagT> = Vec::new();
    let mut xmm: Vec<u16> = Vec::new();
    let mut m = 0;
    while m < 16
        invariant m <= 16, xmm@.len() == m, flags@.len() == if m < 6 { m } else { 6 },
            forall|k: int| 0 <= k < xmm@.len() ==> #[trigger] xmm@[k] == 0xffffu16,
            forall|k: int| 0 <= k < flags@.len() ==> #[trigger] flags@[k] == FlagT::Undef,
        decreases 16 - m,
    {
        xmm.push(0xffff);
        if m < 6 { flags.push(FlagT::Undef); }
        m += 1;
    }
    let mut lens: Vec<(i128, i128)> = Vec::new();
    let mut k = 0;
    while k < seed.views.len()
        invariant k <= seed.views.len(), lens@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] lens@[j] == seed_len(seed.views@[j]),
        decreases seed.views.len() - k,
    {
        lens.push(match seed.views[k].len { ViewLen::Fixed(n) => (n as i128, n as i128), ViewLen::At(_, _) => (0, 0x8000_0000_0000) });
        k += 1;
    }
    let r = AbsState { gpr, flags, xmm, mem, stk, cmp: None, depth: 0, lens,
        rel: crate::rel::NumRel { facts: Vec::new(), cong: Vec::new() } };
    proof {
        let s = seed_state(*seed);
        assert(r@.flags =~= s.flags);
        assert(r@.xmm =~= s.xmm);
        assert(r@.lens =~= s.lens);
        assert(r@.mem =~= s.mem) by {
            broadcast use crate::taint_ops::lemma_view_mem, crate::taint_ops::lemma_view_mem_len;
            assert forall|k: int| 0 <= k < r@.mem.len() implies #[trigger] r@.mem[k] == s.mem[k] by {
                if k >= 1 { assert(r.mem@[k]@ == view_reg(seed.views@, k - 1)); }
            }
        }
    }
    r
}

/// `a` has 16 registers, 6 flags and 16 XMM masks.
pub fn wf_x(a: &AbsState) -> (r: bool)
    ensures r == crate::taint_ops::wf(a@),
{
    proof { broadcast use crate::taint_ops::lemma_view_mem, crate::taint_ops::lemma_view_mem_len; }
    a.gpr.len() == 16 && a.flags.len() == 6 && a.xmm.len() == 16
}

/// Entry `e` and `s` carry the same return addresses and code pointers in `j`: joining them must not lose a
/// callee's way back.
pub fn ctx_ok(e: &AbsState, s: &AbsState, j: &AbsState) -> (r: bool) {
    ctx_keeps(e, j) && ctx_keeps(s, j)
}

fn ctx_keeps(a: &AbsState, j: &AbsState) -> (r: bool) {
    let mut i = 0;
    while i < a.stk.len()
        invariant i <= a.stk.len(),
        decreases a.stk.len() - i,
    {
        let (o, v) = a.stk[i];
        let code = match v.kind { Kind::Code(_) | Kind::RetAddr(_) => true, _ => false };
        if code {
            match slot_at_x(&j.stk, o) {
                Some(w) => { if !eq_kind(w.kind, v.kind) { return false; } },
                None => { return false; },
            }
        }
        i += 1;
    }
    true
}

/// Bytes (estimated: `state_mem`; the process holds about 1.5 times that) one inference pass's entries and worklist may
/// take (gdom's pass looks every `GSTEP` steps): past it the root is rejected, well under ct-check's 6 GiB cap on ct-front, whose
/// abort would lose every root's report (docs/rca/2026-12-20-ctfront-oom-past-stop.md).
pub const GMEM: u128 = 3_400_000_000;
pub const GSTEP: u64 = 256;

/// A state's estimated bytes: its registers, slots, memory intervals and NUM facts.
pub fn state_mem(s: &AbsState) -> (r: u128)
    ensures r <= GMEM + 0x1000_0000_0000_0000_0000,
{
    let mut n: u128 = 2048 + 128 * (s.stk.len() as u128) + 160 * (s.rel.facts.len() as u128) + 160 * (s.rel.cong.len() as u128);
    let mut k = 0;
    while k < s.mem.len() && n <= GMEM
        invariant k <= s.mem.len(), n <= GMEM + 0x1000_0000_0000_0000_0000,
        decreases s.mem.len() - k,
    {
        n = n + 64 + 48 * (s.mem[k].ivs.len() as u128);
        k += 1;
    }
    n
}

/// Stack slot `k` is a return address no lower than `lo` (`infer_norm::dead_lo`).
fn is_ret_at(a: &AbsState, k: usize, lo: i128) -> bool
    requires k < a.stk.len(),
{ a.stk[k].0 >= lo && match a.stk[k].1.kind { Kind::Code(_) | Kind::RetAddr(_) => true, _ => false } }

/// `a` and `b` carry the same return chain (§17.4): the same `Code`/`RetAddr` live stack slots, offset and kind, in order.
/// Inference keys its states by it: two chains never share an entry, so a callee's states stay per call string.
pub fn chain_eq(a: &AbsState, b: &AbsState) -> (r: bool) {
    let (mut i, mut j): (usize, usize) = (0, 0);
    let (la, lb) = (crate::infer_norm::dead_lo(a), crate::infer_norm::dead_lo(b));
    while i < a.stk.len() || j < b.stk.len()
        invariant i <= a.stk.len(), j <= b.stk.len(),
        decreases a.stk.len() - i + b.stk.len() - j,
    {
        if i < a.stk.len() && !is_ret_at(a, i, la) {
            i += 1;
        } else if j < b.stk.len() && !is_ret_at(b, j, lb) {
            j += 1;
        } else if i < a.stk.len() && j < b.stk.len() {
            if a.stk[i].0 != b.stk[j].0 || !eq_kind(a.stk[i].1.kind, b.stk[j].1.kind) { return false; }
            i += 1;
            j += 1;
        } else {
            return false;
        }
    }
    true
}

#[verifier::truncate]
fn low64(o: i128) -> u64 { o as u64 }

/// A key of the return chain: equal for two states `chain_eq` relates (it reads the same slots, in order).
pub fn chain_key(a: &AbsState) -> (r: u64) {
    let lo = crate::infer_norm::dead_lo(a);
    let mut h: u64 = 0;
    let mut i = 0;
    while i < a.stk.len()
        invariant i <= a.stk.len(),
        decreases a.stk.len() - i,
    {
        let (o, v) = a.stk[i];
        if o >= lo { match v.kind {
            Kind::Code(x) => { h = mix(mix(h, low64(o)), x); },
            Kind::RetAddr(x) => { h = mix(mix(h, low64(o)), !x); },
            _ => {},
        } }
        i += 1;
    }
    h
}

fn mix(h: u64, x: u64) -> u64 { let y = h ^ x; (((y & 0xffff_ffff) as u128 * 0x9E37_79B9_7F4A_7C15) % 0xffff_ffff_ffff_ffc5) as u64 ^ (y >> 32) }

/// `rsp`'s offset goes below the bound (a recursive callee), or `rsp` is not a stack offset.
pub fn too_deep(a: &AbsState) -> (r: bool) {
    if a.gpr.len() != 16 { return true; }
    let v = a.gpr[4];
    match v.kind { Kind::Ptr(Region::Stack) => v.range.lo < -MAX_STACK, _ => true }
}

/// The stack bytes below the entry `rsp` the cert needs: the deepest `rsp`, plus the 128-byte red zone.
pub fn stack_need(a: &AbsState, cur: u64) -> (r: u64) {
    if a.gpr.len() != 16 { return cur; }
    let lo = a.gpr[4].range.lo;
    if lo < -MAX_STACK { return cur; }
    // a leaf that never moves rsp still writes its red zone
    let d = (if lo < 0 { -lo } else { 0 }) as u64 + 128;
    if d > cur { d } else { cur }
}

} // verus!
