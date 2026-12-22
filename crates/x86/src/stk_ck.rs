//! The check of a stack certificate (`stk`), run on the image's bytes: each part answers yes only where its spec holds.
use crate::decode::decode;
use crate::elf::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
use crate::mem_img::{holds_x, img_ok_x};
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::stk::*;
use crate::stk_fx::*;
use crate::tv_fun::code_at;
use crate::tv_mem::RLen;
use crate::tv_rom::rom_x;
use crate::tv_step_opnd::i2u;
#[cfg(verus_keep_ghost)]
use crate::tv_step_opnd::lemma_add_wrap_r;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{rom_at, rom_rg, segs_apart};
use vstd::prelude::*;

verus! {

/// A point at `a`, `d` bytes deep; the points ascend by both, or some are not found.
fn find(c: &Cert, a: u64, d: u64) -> (r: Option<usize>)
    ensures r matches Some(j) ==> j < c.pts@.len() && c.pts@[j as int].at == a,
{
    let (mut lo, mut hi) = (0, c.pts.len());
    while lo < hi
        invariant hi <= c.pts@.len(),
        decreases hi - lo,
    {
        let m = lo + (hi - lo) / 2;
        let (x, y) = (c.pts[m].at, c.pts[m].d);
        if x == a && y == d { return Some(m); }
        if x < a || (x == a && y < d) { lo = m + 1; } else { hi = m; }
    }
    None
}

fn rec_x(recs: &Vec<Rec>, a: u64) -> (r: Option<&Rec>)
    ensures match r { Some(x) => rec_at(recs@, a) == Some(*x), None => rec_at(recs@, a) is None },
{
    let mut n = recs.len();
    proof { assert(recs@.take(n as int) =~= recs@); }
    while n > 0
        invariant n <= recs@.len(), rec_at(recs@, a) == rec_at(recs@.take(n as int), a),
        decreases n,
    {
        proof { assert(recs@.take(n as int).drop_last() =~= recs@.take(n - 1)); assert(recs@.take(n as int).last() == recs@[n - 1]); }
        if recs[n - 1].f == a { return Some(&recs[n - 1]); }
        n -= 1;
    }
    None
}

fn has_k(k: &Vec<(u8, u64)>, x: (u8, u64)) -> (r: bool)
    ensures r ==> k@.contains(x),
{
    let mut h: usize = 0;
    while h < k.len()
        decreases k@.len() - h,
    {
        if k[h].0 == x.0 && k[h].1 == x.1 { assert(k@[h as int] == x); return true; }
        h += 1;
    }
    false
}

fn val_x(img: &Image, k: &Vec<(u8, u64)>, o: &Opnd, next: u64) -> (r: Option<u64>)
    requires segs_apart(*img),
    ensures r matches Some(v) ==> val_is(*img, k@, *o, next, v),
{
    match o {
        Opnd::Reg(g) => {
            let r = idx_x(*g) as u8;
            let mut h: usize = 0;
            while h < k.len()
                invariant r == gpr_index(*g), *o == Opnd::Reg(*g),
                decreases k@.len() - h,
            {
                if k[h].0 == r { assert(k@[h as int] == (r, k@[h as int].1)); return Some(k[h].1); }
                h += 1;
            }
            None
        },
        Opnd::Mem(m) => {
            if !m.rip { return None; }
            let at = add_wrap(next, m.disp);
            match rom_x(img, at, 8) {
                Some(g) => match g.len { RLen::Rom { v, .. } => Some(v), _ => None },
                None => None,
            }
        },
        _ => None,
    }
}

fn add_wrap(a: u64, d: i64) -> (r: u64)
    ensures r == wrap(a + d),
{
    proof { lemma_add_wrap_r(a as int, d as int); }
    a.wrapping_add(i2u(d))
}

fn near_x(o: &Opnd, left: u64) -> (r: bool)
    ensures r ==> near(*o, left as int),
{
    match o {
        Opnd::Mem(m) => m.rip || m.index.is_some() || !matches!(m.base, Some(Gpr::Rsp)) || m.disp >= 0 || (m.disp as i128 + left as i128 >= 0),
        _ => true,
    }
}

fn nears_x(i: &Instr, left: u64) -> (r: bool)
    ensures r ==> nears(*i, left as int),
{
    match i {
        Instr::Alu { dst, src, .. } | Instr::Mov { dst, src, .. } | Instr::Sse { dst, src, .. } => near_x(dst, left) && near_x(src, left),
        Instr::Movx { src, .. } | Instr::MulDiv { src, .. } | Instr::Imul { src, .. } | Instr::Cmov { src, .. } | Instr::Scan { src, .. }
            | Instr::Push { src } => near_x(src, left),
        Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Bit { dst, .. } | Instr::Setcc { dst, .. } => near_x(dst, left),
        Instr::Xchg { a, .. } => near_x(a, left),
        Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => near_x(o, left),
        _ => true,
    }
}

fn kills_x(i: &Instr, r: usize) -> (b: bool)
    ensures b == kills(*i, r as int),
{
    match i {
        Instr::Syscall => r == 0 || r == 1 || r == 11,
        Instr::Pop { dst } => match dst { Opnd::Reg(g) | Opnd::RegH(g) => idx_x(*g) == r, _ => false },
        _ => writes_x(i, r),
    }
}

fn puts_x(img: &Image, k: &Vec<(u8, u64)>, i: &Instr, next: u64, r: u8, v: u64) -> (b: bool)
    requires segs_apart(*img),
    ensures b ==> puts(*img, k@, *i, next, r, v),
{
    match i {
        Instr::Lea { w, dst, m } => matches!(w, Width::W8) && idx_x(*dst) == r as usize && m.rip && v == add_wrap(next, m.disp),
        Instr::Mov { w, dst: Opnd::Reg(g), src } => matches!(w, Width::W8) && idx_x(*g) == r as usize && match val_x(img, k, src, next) { Some(u) => u == v, None => false },
        _ => false,
    }
}

fn marks_x(p: &Pt, i: &Instr, r: u8, n: u64) -> (b: bool)
    ensures b ==> marks(*p, *i, r, n),
{
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Reg(Gpr::Rsp) } => idx_x(*g) == r as usize && n == p.d,
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(m) } => match p.b {
            Some((r0, n0)) => idx_x(*g) == r as usize && *m >= 0 && r0 == r && n0 as u128 + *m as u128 == n as u128,
            None => false,
        },
        _ => false,
    }
}

fn keeps_x(p: &Pt, i: &Instr, q: &Pt) -> (r: bool)
    ensures r ==> keeps_b(*p, *i, *q),
{
    hide(kills);
    hide(marks);
    let same = match (p.b, q.b) { (Some((r, n)), Some((r2, n2))) => r == r2 && n == n2, _ => false };
    if let Some((r, n)) = q.b {
        if r >= 16 || r == 4 || !((same && !kills_x(i, r as usize)) || marks_x(p, i, r, n)) { return false; }
    }
    if q.z {
        match (i, q.b) {
            (Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Reg(g) }, Some((r, _))) => same && idx_x(*g) == r as usize,
            _ => false,
        }
    } else { true }
}

/// `a + m * b <= c`, without overflow.
fn fits(a: u64, m: u64, b: u64, c: u64) -> (r: bool)
    ensures r == (a + m * b <= c),
{
    proof { assert(m * b <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires m <= 0xffff_ffff_ffff_ffff, b <= 0xffff_ffff_ffff_ffff; }
    let x = m as u128 * b as u128;
    x <= c as u128 && a as u128 <= c as u128 - x
}

/// `on`, where the activation is `d` bytes deep.
fn on_x(c: &Cert, p: &Pt, q: &Pt, d: u64) -> (r: bool)
    ensures r ==> on(*c, *p, *q, d as int),
{
    if q.d != d || p.left as i128 - (d as i128 - p.d as i128) < q.left as i128 || (q.ret && !p.ret) { return false; }
    match rec_x(&c.recs, q.at) {
        Some(r) => q.f == q.at && q.left <= r.need && (p.f == q.f || (d == 0 && r.max >= 1 && (p.d as u128 + p.left as u128) <= u64::MAX as u128
            && fits(r.need, r.max - 1, r.per, p.d + p.left))),
        None => q.f == 0 || q.f == p.f,
    }
}

#[verifier::spinoff_prover]
fn to_x(img: &Image, c: &Cert, p: &Pt, i: &Instr, next: u64, d: u64, a: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> to(*img, *c, *p, *i, next, d as int, a),
{
    hide(on);
    hide(keeps_b);
    hide(puts);
    hide(kills);
    let j = match find(c, a, d) { Some(j) => j, None => return false };
    let q = &c.pts[j];
    if !on_x(c, p, q, d) || !keeps_x(p, i, q) { return false; }
    let mut h: usize = 0;
    while h < q.k.len()
        invariant *q == c.pts@[j as int], segs_apart(*img), h <= q.k@.len(), forall|g: int| 0 <= g < h ==> holds_v(*img, p.k@, *i, next, #[trigger] q.k@[g]),
        decreases q.k@.len() - h,
    {
        let x = q.k[h];
        if !(!kills_x(i, x.0 as usize) && has_k(&p.k, x)) && !puts_x(img, &p.k, i, next, x.0, x.1) { return false; }
        assert(holds_v(*img, p.k@, *i, next, x));
        h += 1;
    }
    true
}

fn into_x(c: &Cert, p: &Pt, q: &Pt) -> (r: bool)
    ensures r ==> into(*c, *p, *q),
{
    if q.d != 0 || q.b.is_some() || q.z { return false; }
    let mut h: usize = 0;
    while h < q.k.len()
        invariant h <= q.k@.len(), forall|g: int| 0 <= g < h ==> p.k@.contains(#[trigger] q.k@[g]),
        decreases q.k@.len() - h,
    {
        if !has_k(&p.k, q.k[h]) { return false; }
        h += 1;
    }
    match rec_x(&c.recs, q.at) {
        Some(r) => q.f == q.at && q.left <= r.need && if p.f == q.at { r.per >= 8 && p.d <= r.per - 8 } else { r.max >= 1 && r.need <= u64::MAX - 8 && fits(8 + r.need, r.max - 1, r.per, p.left) },
        None => q.f == 0 && p.left >= 8 && p.left - 8 >= q.left,
    }
}

fn back_x(p: &Pt, q: &Pt) -> (r: bool)
    ensures r ==> back_at(*p, *q),
{
    if q.b.is_some() || q.z || q.d != p.d || q.left > p.left || !(q.f == 0 || q.f == p.f) || (q.ret && !p.ret) { return false; }
    let mut h: usize = 0;
    while h < q.k.len()
        invariant h <= q.k@.len(), forall|g: int| 0 <= g < h ==> saved((#[trigger] q.k@[g]).0 as int) && p.k@.contains(q.k@[g]),
        decreases q.k@.len() - h,
    {
        let r = q.k[h].0;
        if !(r == 3 || r == 5 || (12 <= r && r < 16)) || !has_k(&p.k, q.k[h]) { return false; }
        h += 1;
    }
    true
}

fn call_x(c: &Cert, p: &Pt, next: u64, a: u64) -> (r: bool)
    ensures r ==> call_ok(*c, *p, next, a),
{
    hide(into);
    hide(back_at);
    let j = match find(c, a, 0) { Some(j) => j, None => return false };
    if !into_x(c, p, &c.pts[j]) { return false; }
    if c.pts[j].ret {
        let h = match find(c, next, p.d) { Some(h) => h, None => return false };
        if !back_x(p, &c.pts[h]) { return false; }
        assert(c.pts@[h as int].at == next && back_at(*p, c.pts@[h as int]));
    }
    assert(c.pts@[j as int].at == a);
    true
}

fn tab_x(img: &Image, c: &Cert, p: &Pt, i: &Instr, next: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> tab_ok(*img, *c, *p, *i, next),
{
    hide(to);
    let mut j: usize = 0;
    while j < c.tabs.len()
        invariant segs_apart(*img),
        decreases c.tabs@.len() - j,
    {
        if c.tabs[j].at == p.at {
            let t = &c.tabs[j].to;
            let mut h: usize = 0;
            while h < t.len()
                invariant
                    segs_apart(*img), j < c.tabs@.len(), *t == c.tabs@[j as int].to, h <= t@.len(),
                    forall|g: int| 0 <= g < h ==> to(*img, *c, *p, *i, next, p.d as int, #[trigger] t@[g]),
                decreases t@.len() - h,
            {
                if !to_x(img, c, p, i, next, p.d, t[h]) { return false; }
                h += 1;
            }
            assert(c.tabs@[j as int].at == p.at);
            return true;
        }
        j += 1;
    }
    false
}

#[verifier::spinoff_prover]
fn step_x(img: &Image, c: &Cert, p: &Pt, i: &Instr, next: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> step_ok(*img, *c, *p, *i, next),
{
    hide(to);
    hide(tab_ok);
    hide(call_ok);
    hide(nears);
    hide(val_is);
    let d = p.d;
    if !nears_x(i, p.left) { return false; }
    match i {
        Instr::Push { .. } => d <= u64::MAX - 8 && to_x(img, c, p, i, next, d + 8, next),
        Instr::Pop { dst } => match dst { Opnd::Reg(g) => idx_x(*g) != 4 && d >= 8 && to_x(img, c, p, i, next, d - 8, next), _ => false },
        Instr::Alu { op, w, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n) } => {
            if !matches!(w, Width::W8) || *n < 0 { return false; }
            let n = *n as u64;
            match op {
                Alu::Add => n <= d && to_x(img, c, p, i, next, d - n, next),
                Alu::Sub => n <= u64::MAX - d && to_x(img, c, p, i, next, d + n, next),
                _ => false,
            }
        },
        Instr::Jcc { c: Cond::Ne, t } if p.z => match p.b { Some((_, n)) => to_x(img, c, p, i, next, d, if n == d { next } else { *t }), None => false },
        Instr::Jcc { t, .. } => to_x(img, c, p, i, next, d, next) && to_x(img, c, p, i, next, d, *t),
        Instr::Jmp { t: Target::Direct(a) } => to_x(img, c, p, i, next, d, *a),
        Instr::Jmp { t: Target::Ind(o) } => match val_x(img, &p.k, o, next) { Some(a) => to_x(img, c, p, i, next, d, a), None => tab_x(img, c, p, i, next) },
        Instr::Call { t: Target::Direct(a) } => call_x(c, p, next, *a),
        Instr::Call { t: Target::Ind(o) } => match val_x(img, &p.k, o, next) { Some(a) => call_x(c, p, next, a), None => false },
        Instr::Ret => p.ret && d == 0,
        Instr::Ud2 => true,
        Instr::Syscall => to_x(img, c, p, i, next, d, next),
        _ => plain_x(i) && !writes_x(i, 4) && to_x(img, c, p, i, next, d, next),
    }
}

/// The point `j`, or why not, for the producer.
fn pt_x(img: &Image, c: &Cert, j: usize) -> (r: bool)
    requires segs_apart(*img), j < c.pts@.len(),
    ensures r ==> pt_ok(*img, *c, c.pts@[j as int]),
{
    hide(step_ok);
    hide(holds);
    hide(dec);
    let p = &c.pts[j];
    let mut h: usize = 0;
    while h < p.k.len()
        invariant h <= p.k@.len(), forall|g: int| 0 <= g < h ==> (#[trigger] p.k@[g]).0 < 16 && p.k@[g].0 != 4,
        decreases p.k@.len() - h,
    {
        if p.k[h].0 >= 16 || p.k[h].0 == 4 { return false; }
        h += 1;
    }
    let bs = match code_at(img, p.at, 15) { Some(v) => v, None => return false };
    if bs.len() != 15 || !holds_x(img, p.at, bs.as_slice()) { return false; }
    let (i, l) = match decode(bs.as_slice(), p.at) { Some(x) => x, None => return false };
    let next = add_wrap(p.at, if l <= 15 { l as i64 } else { return false });
    let r = step_x(img, c, p, &i, next);
    assert(r ==> holds(*img, p.at, bs@) && step_ok(*img, *c, *p, i, wrap(p.at + l)));
    r
}

/// The first point that fails, for the producer.
pub fn first_bad(img: &Image, c: &Cert) -> (r: usize)
    requires segs_apart(*img),
    ensures r <= c.pts@.len(), forall|j: int| 0 <= j < r ==> pt_ok(*img, *c, #[trigger] c.pts@[j]),
{
    hide(pt_ok);
    let mut j: usize = 0;
    while j < c.pts.len()
        invariant segs_apart(*img), j <= c.pts@.len(), forall|g: int| 0 <= g < j ==> pt_ok(*img, *c, #[trigger] c.pts@[g]),
        decreases c.pts@.len() - j,
    {
        if !pt_x(img, c, j) { return j; }
        j += 1;
    }
    j
}

/// **The check**: yes only if `rsp` stays within `bound` bytes of its value at `at` in every run that is `fair`.
pub fn check_stack(img: &Image, c: &Cert, at: u64, bound: u64) -> (r: bool)
    ensures r ==> cert_ok(*img, *c, at, bound) && bounded(*img, *c, at, bound),
{
    hide(pt_ok);
    hide(bounded);
    if !img.fixed || !img_ok_x(img) || rec_x(&c.recs, at).is_some() { return false; }
    let mut j: usize = 0;
    while j < c.recs.len()
        invariant j <= c.recs@.len(), forall|g: int| 0 <= g < j ==> (#[trigger] c.recs@[g]).f != 0 && c.recs@[g].max >= 1,
        decreases c.recs@.len() - j,
    {
        if c.recs[j].f == 0 || c.recs[j].max == 0 { return false; }
        j += 1;
    }
    let e = match find(c, at, 0) { Some(e) => e, None => return false };
    let p = &c.pts[e];
    if p.d != 0 || p.b.is_some() || p.z || p.ret || p.f != 0 || p.k.len() != 0 || p.left > bound { return false; }
    if first_bad(img, c) != c.pts.len() { return false; }
    assert(c.pts@[e as int].at == at);
    proof { lemma_bounded(*img, *c, at, bound); }
    true
}

} // verus!
