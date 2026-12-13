//! Inference's helpers (docs/design/ct-asm.md §6.3, §8): the entry state of a root (the exec twin of
//! `judge::seed_state`), the context rule for merging entries (a callee's return address must survive a join, so one
//! entry per call site), and the stack bound that turns recursion into `Err`. Untrusted: `check_cert` decides.
use crate::isa::Gpr;
use crate::seed::*;
use crate::taint::*;
use crate::taint_ops::{eq_kind, slot_at_x};
use vstd::prelude::*;

verus! {

/// A recursive callee grows the stack without bound: a root deeper than this is rejected.
pub const MAX_STACK: i128 = 0x10_0000;

/// A register's index in `AbsState::gpr`.
pub fn gx(g: Gpr) -> (r: usize)
    ensures r < 16,
{
    match g {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
        Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
        Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

const U64_MAX: i128 = 0xffff_ffff_ffff_ffff;

fn top8_x() -> (r: AbsVal) {
    AbsVal { sec: 0xff, kind: Kind::Num, range: Range { lo: 0, hi: U64_MAX, lt: None } }
}

fn low8_x(b: u8) -> (r: u8) {
    if b >= 8 { 0xff } else if b == 0 { 0 } else { 0xffu8 >> (8 - b) }
}

fn ptr_x(r: Region) -> (v: AbsVal) {
    AbsVal { sec: 0, kind: Kind::Ptr(r), range: Range { lo: 0, hi: 0, lt: None } }
}

/// `judge::seed_state(seed)`, built field by field in the spec's order.
pub fn seed_state_x(seed: &Seed) -> (r: AbsState) {
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, gpr.len() == k,
        decreases 16 - k,
    {
        gpr.push(if k == 4 { ptr_x(Region::Stack) } else { top8_x() });
        k += 1;
    }
    let mut stack_iv: Vec<(i128, i128, bool)> = Vec::new();
    let mut i = 0;
    while i < seed.pub_bytes.len()
        invariant i <= seed.pub_bytes.len(), gpr.len() == 16,
        decreases seed.pub_bytes.len() - i,
    {
        let (loc, b) = seed.pub_bytes[i];
        match loc {
            Loc::Reg(g) => {
                let x = gx(g);
                let v = gpr[x];
                gpr.set(x, AbsVal { sec: v.sec & !low8_x(b), ..v });
                stack_iv.push((0, 0, true));
            },
            Loc::Stack(o) => stack_iv.push((o as i128, o as i128 + if b < 8 { b as i128 } else { 8 }, false)),
        }
        i += 1;
    }
    let mut slots: Vec<(i128, AbsVal)> = Vec::new();
    let mut mem: Vec<RegionTaint> = Vec::new();
    let mut j = 0;
    while j < seed.views.len()
        invariant j <= seed.views.len(), gpr.len() == 16,
        decreases seed.views.len() - j,
    {
        let v = seed.views[j];
        let vp = ptr_x(Region::View(j as u64));
        let vl = AbsVal { sec: 0, kind: Kind::Num, range: Range { lo: 0, hi: U64_MAX, lt: Some((Sym::ViewLen(j as u64), 1)) } };
        let no = (i128::MIN, top8_x());
        match v.ptr {
            Loc::Reg(g) => { gpr.set(gx(g), vp); stack_iv.push((0, 0, true)); slots.push(no); },
            Loc::Stack(o) => { stack_iv.push((o as i128, o as i128 + 8, false)); slots.push((o as i128, vp)); },
        }
        match v.len {
            ViewLen::At(Loc::Reg(g)) => { gpr.set(gx(g), vl); stack_iv.push((0, 0, true)); slots.push(no); },
            ViewLen::At(Loc::Stack(o)) => { stack_iv.push((o as i128, o as i128 + 8, false)); slots.push((o as i128, vl)); },
            ViewLen::Fixed(_) => { stack_iv.push((0, 0, true)); slots.push(no); },
        }
        let mut ivs: Vec<(i128, i128, bool)> = Vec::new();
        if !v.secret { ivs.push((0, i128::MAX, false)); }
        mem.push(RegionTaint { region: Region::View(j as u64), ivs });
        j += 1;
    }
    stack_iv.push((0, 8, false));
    slots.push((0, AbsVal { sec: 0, kind: Kind::RetAddr(0), range: Range { lo: 0, hi: 0, lt: None } }));
    mem.insert(0, RegionTaint { region: Region::Stack, ivs: stack_iv });
    let mut flags: Vec<FlagT> = Vec::new();
    let mut xmm: Vec<u16> = Vec::new();
    let mut m = 0;
    while m < 16
        invariant m <= 16, xmm.len() == m, flags.len() == if m < 6 { m } else { 6 },
        decreases 16 - m,
    {
        xmm.push(0xffff);
        if m < 6 { flags.push(FlagT::Undef); }
        m += 1;
    }
    AbsState { gpr, flags, xmm, mem, stk: slots, cmp: None, depth: 0 }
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
    if lo >= 0 || lo < -MAX_STACK { return cur; }
    let d = (-lo) as u64 + 128;
    if d > cur { d } else { cur }
}

} // verus!
