//! The judgement's SSE and string groups (docs/design/ct-asm.md §6.2, CTASM-R5, R18, R21): XMM lane masks move as
//! `sem_sse` moves bytes (punpck*, pshuf*, packuswb exactly; element shifts by element); an aligned 128-bit access
//! needs a provably aligned address; `rep movs`/`rep stos` need a public count and pointers whose whole range lies in
//! their regions.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::rel::{Fact, Var};
#[cfg(verus_keep_ghost)]
use crate::sem_sse::sel;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// A 16-byte aligned address: an exact stack offset congruent to 8 (the entry `rsp + 8` is 16-aligned, H1), or an
/// exact image offset that is (the load bias is a multiple of 4096, `seed::entry_ok`;
/// `seed::lemma_base_align16`). A view's base alignment is unknown.
pub open spec fn aligned(r: Region, rg: Range) -> bool {
    exact(rg) && match r { Region::Stack => (rg.lo + 8) % 16 == 0, Region::Image => rg.lo % 16 == 0, _ => false }
}

/// The 16 lanes of an access at offsets `rg` of `r`, of which the low `n` are read.
pub open spec fn mem16(a: AbsSt, r: Region, rg: Range, n: nat) -> u16 { mk16(|j: int| j < n && mem_sec(a, r, rg, j)) }

/// A 128-bit source (`sem_sse::sse_src`).
pub open spec fn src16(e: Env, a: AbsSt, o: Opnd, al: bool, next: u64) -> Option<u16> {
    match o {
        Opnd::Xmm(y) => if y < 16 { Some(a.xmm[y as int]) } else { None },
        Opnd::Mem(m) => match acc(e, a, m, next, 16, false) {
            Some((r, rg)) => if al && !aligned(r, rg) { None } else { Some(mem16(a, r, rg, 16)) },
            None => None,
        },
        _ => None,
    }
}

pub open spec fn set_xmm(a: AbsSt, x: u8, m: u16) -> AbsSt { AbsSt { xmm: a.xmm.update(x as int, m), ..a } }

/// A store of the low `n` lanes of mask `m` through `dst` (aligned if `al`).
pub open spec fn store16(e: Env, a: AbsSt, m: Mem, x: u16, n: nat, al: bool, next: u64) -> Option<AbsSt> {
    match acc(e, a, m, next, n, true) {
        Some((r, rg)) => if al && !aligned(r, rg) { None } else { Some(store(a, r, rg, n, |j: int| bit16(x, j), top8(), false)) },
        None => None,
    }
}

/// Each lane set if any lane of its `b`-byte element is.
pub open spec fn elem16(m: u16, b: int) -> u16 { mk16(|j: int| exists|k: int| (j / b) * b <= k < (j / b) * b + b && #[trigger] bit16(m, k)) }

/// PUNPCKL*/PUNPCKH* (`sem_sse::unpack`) on lanes: element `j` of width `eb` bytes is element `j / 2` (of the high
/// half if `hi`) of `d` (even `j`) or `s` (odd).
pub open spec fn unpack16(hi: bool, eb: int, d: u16, s: u16) -> u16 {
    mk16(|lj: int| {
        let j = lj / eb;
        let k = j / 2 + if hi { 8int / eb } else { 0int };
        if j % 2 == 0 { bit16(d, k * eb + lj % eb) } else { bit16(s, k * eb + lj % eb) }
    })
}

/// The lanes of the register-register `op` (`sem_sse::sse_val`) on destination `d` and source `s`; `same` is a
/// register with itself (`pxor x, x` and `pcmpeqb x, x` give constants).
pub open spec fn sse_mask(op: Sse, d: u16, s: u16, imm: u8, same: bool) -> Option<u16> {
    match op {
        Sse::Pxor | Sse::Xorps | Sse::Xorpd | Sse::Pcmpeqb => Some(if same { 0 } else { d | s }),
        // a dword lane: one secret byte decides all four result bytes
        Sse::Pcmpeqd => Some(if same { 0 } else { elem16(d | s, 4) }),
        Sse::Pand | Sse::Pandn | Sse::Por | Sse::Pcmpgtb | Sse::Paddb => Some(d | s),
        Sse::Paddq => Some(elem16(d | s, 8)),
        Sse::Punpcklbw => Some(unpack16(false, 1, d, s)),
        Sse::Punpcklwd => Some(unpack16(false, 2, d, s)),
        Sse::Punpckldq => Some(unpack16(false, 4, d, s)),
        Sse::Punpcklqdq => Some(unpack16(false, 8, d, s)),
        Sse::Punpckhbw => Some(unpack16(true, 1, d, s)),
        Sse::Punpckhdq => Some(unpack16(true, 4, d, s)),
        Sse::Packuswb => Some(mk16(|j: int| if j < 8 { bit16(d, 2 * j) || bit16(d, 2 * j + 1) }
            else { bit16(s, 2 * (j - 8)) || bit16(s, 2 * (j - 8) + 1) })),
        Sse::Pshufd => Some(mk16(|j: int| bit16(s, 4 * sel(imm, (j / 4) as nat) as int + j % 4))),
        Sse::Pshuflw => Some(mk16(|j: int| if j < 8 { bit16(s, 2 * sel(imm, (j / 2) as nat) as int + j % 2) } else { bit16(s, j) })),
        Sse::Pshufhw => Some(mk16(|j: int| if j >= 8 { bit16(s, 8 + 2 * sel(imm, ((j - 8) / 2) as nat) as int + j % 2) } else { bit16(s, j) })),
        _ => None,
    }
}

/// PSLL*/PSRL*/PSRA* by element (`ps_val`; the forms it refuses fault), PSLLDQ/PSRLDQ by whole bytes.
pub open spec fn ps_mask(k: PsKind, d: u16, c: int) -> Option<u16> {
    match k {
        PsKind::Sll(b) | PsKind::Srl(b) => if b == 2 || b == 4 || b == 8 { Some(elem16(d, b as int)) } else { None },
        PsKind::Sra(b) => if b == 2 || b == 4 { Some(elem16(d, b as int)) } else { None },
        PsKind::Slldq => Some(mk16(|j: int| c <= j && bit16(d, j - c))),
        PsKind::Srldq => Some(mk16(|j: int| j + c < 16 && bit16(d, j + c))),
    }
}

/// MOVD/MOVQ (`sem_sse::mov_gx`), `n` bytes: into an XMM register zero-extended, or out of one.
pub open spec fn post_movgx(e: Env, a: AbsSt, dst: Opnd, src: Opnd, n: nat, next: u64) -> Option<AbsSt> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            match src {
                Opnd::Xmm(y) => if y < 16 { Some(set_xmm(a, x, a.xmm[y as int] & low16(n))) } else { None },
                Opnd::Reg(r) => Some(set_xmm(a, x, (gpr(a, r).sec as u16) & low16(n))),
                Opnd::Mem(m) => match acc(e, a, m, next, n, false) { Some((r, rg)) => Some(set_xmm(a, x, mem16(a, r, rg, n))), None => None },
                _ => None,
            }
        },
        _ => match src {
            Opnd::Xmm(y) => if y < 16 {
                let w = if n == 4 { Width::W4 } else { Width::W8 };
                wr(e, a, dst, w, num((a.xmm[y as int] & low16(n)) as u8, full_w(w)), next)
            } else { None },
            _ => None,
        },
    }
}

/// The 128-bit moves (`mov128`, aligned for MOVAPS/MOVDQA).
pub open spec fn post_mov128(e: Env, a: AbsSt, dst: Opnd, src: Opnd, al: bool, next: u64) -> Option<AbsSt> {
    match (dst, src) {
        (Opnd::Xmm(x), _) => if x >= 16 { None } else { match src16(e, a, src, al, next) { Some(m) => Some(set_xmm(a, x, m)), None => None } },
        (Opnd::Mem(m), Opnd::Xmm(y)) => if y >= 16 { None } else { store16(e, a, m, a.xmm[y as int], 16, al, next) },
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn post_sse(e: Env, a: AbsSt, op: Sse, ps: PsKind, dst: Opnd, src: Opnd, imm: u8, next: u64) -> Option<AbsSt> {
    match op {
        Sse::Movd => post_movgx(e, a, dst, src, 4, next),
        Sse::Movq => post_movgx(e, a, dst, src, 8, next),
        Sse::Movaps | Sse::Movdqa => post_mov128(e, a, dst, src, true, next),
        Sse::Movups | Sse::Movdqu | Sse::Movupd => post_mov128(e, a, dst, src, false, next),
        // MOVSD: register to register keeps the upper 8 lanes, a load zero-extends, a store writes 8.
        Sse::Movsd => match (dst, src) {
            (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
                Some(set_xmm(a, x, (a.xmm[x as int] & 0xff00u16) | (a.xmm[y as int] & 0x00ffu16)))
            } else { None },
            (Opnd::Xmm(x), Opnd::Mem(m)) => if x >= 16 { None } else {
                match acc(e, a, m, next, 8, false) { Some((r, rg)) => Some(set_xmm(a, x, mem16(a, r, rg, 8))), None => None }
            },
            (Opnd::Mem(m), Opnd::Xmm(y)) => if y >= 16 { None } else { store16(e, a, m, a.xmm[y as int], 8, false, next) },
            _ => None,
        },
        // PINSRW: word `imm mod 8` from the low two lanes of the source.
        Sse::Pinsrw => match dst {
            Opnd::Xmm(x) => if x >= 16 { None } else {
                let k = (imm % 8) as int;
                let lanes: Option<u16> = match src {
                    Opnd::Reg(r) => Some((gpr(a, r).sec as u16) & 3u16),
                    Opnd::Mem(m) => match acc(e, a, m, next, 2, false) { Some((r, rg)) => Some(mem16(a, r, rg, 2)), None => None },
                    _ => None,
                };
                match lanes {
                    Some(l) => Some(set_xmm(a, x, mk16(|j: int| if j == 2 * k || j == 2 * k + 1 { bit16(l, j - 2 * k) } else { bit16(a.xmm[x as int], j) }))),
                    None => None,
                }
            },
            _ => None,
        },
        // PMOVMSKB r32, xmm: bit j is byte j's sign, so result lane 0 reads bytes 0-7 and lane 1 bytes 8-15.
        Sse::Pmovmskb => match (dst, src) {
            (Opnd::Reg(_), Opnd::Xmm(y)) => if y < 16 {
                let m = a.xmm[y as int];
                wr(e, a, dst, Width::W4, num((if m & 0x00ffu16 != 0 { 1u8 } else { 0u8 }) | (if m & 0xff00u16 != 0 { 2u8 } else { 0u8 }),
                    num_w(Width::W4, 0, 0xffff, None)), next)
            } else { None },
            _ => None,
        },
        Sse::PsImm => match dst {
            Opnd::Xmm(x) => if x < 16 { match ps_mask(ps, a.xmm[x as int], imm as int) { Some(m) => Some(set_xmm(a, x, m)), None => None } } else { None },
            _ => None,
        },
        _ => match dst {
            Opnd::Xmm(x) => if x < 16 {
                match src16(e, a, src, true, next) {
                    Some(s) => match sse_mask(op, a.xmm[x as int], s, imm, src == dst) { Some(m) => Some(set_xmm(a, x, m)), None => None },
                    None => None,
                }
            } else { None },
            _ => None,
        },
    }
}

// ---- rep movs / rep stos ----

/// The end bound of a `rep` range `[ptr, ptr + rcx * eb)`: the pointer's bound moved by the largest count, or (bytes)
/// the count's bound moved by the pointer's largest offset.
pub open spec fn rep_elt(p: AbsVal, c: AbsVal, eb: int) -> Option<(Sym, i64)> {
    if p.range.lt is Some { lt_add(p.range.lt, c.range.hi * eb) } else if eb == 1 && c.range.lt is Some { lt_add(c.range.lt, p.range.hi as int) } else { None }
}

/// The region a `rep` pointer covers, if it is public and its whole range lies inside it.
pub open spec fn rep_span(e: Env, p: AbsVal, c: AbsVal, eb: int, wr: bool) -> Option<Region> {
    match p.kind {
        Kind::Ptr(r) => if p.sec == 0 && span_ok(e, r, p.range.lo as int, p.range.hi + c.range.hi * eb, rep_elt(p, c, eb), wr) { Some(r) } else { None },
        _ => None,
    }
}

/// `rep_span`'s relational rule (CT-ASM NUM §15.3, `span_rel`'s check with `rcx` the index): the pointer in `pr` is
/// public, into the stack or view `k`, its window from the region's low end and under 2^64 wide, `rcx`'s window under
/// 2^64 wide, and the facts give `G(pr) + eb*G(rcx)` at most view `k`'s length (or the frame's top). The span's end:
/// the region's top.
pub open spec fn rep_rel(e: Env, a: AbsSt, pr: Gpr, eb: int, wr: bool) -> Option<(Region, int)> {
    let p = gpr(a, pr);
    let c = gpr(a, Gpr::Rcx);
    match p.kind {
        Kind::Ptr(r) => if p.sec == 0 && rel_reg(e, r, wr) && reg_lo(e, r) <= p.range.lo && p.range.hi < p.range.lo + two64()
            && c.range.hi < c.range.lo + two64() && p.range.hi + c.range.hi * eb <= i128_max()
            && unit_got(a.rel, span_fact(e, r, pr, Some(Gpr::Rcx), eb, 0)) {
            Some((r, reg_top(e, r)))
        } else {
            None
        },
        _ => None,
    }
}

/// The windows of `pr` (a pointer) and `rcx` are under 2^64 wide, so a fact reads the offset and the count (`rel::nu`).
pub open spec fn rep_wok(a: AbsSt, pr: Gpr) -> bool {
    let p = gpr(a, pr);
    let c = gpr(a, Gpr::Rcx);
    p.kind is Ptr && !(p.kind->Ptr_0 is Len) && p.range.hi < p.range.lo + two64() && c.range.hi < c.range.lo + two64()
}

/// Rule REP-END (docs/design/ct-asm.md §15.3): the fact `pr + eb*rcx + c <= 0` ends a span at `-c`.
pub open spec fn rep_cut(g: Fact, pr: Gpr, eb: int, h: int) -> int {
    if g.t0.v == Var::G(pr) && g.t0.a == 1 && g.t1.v == Var::G(Gpr::Rcx) && g.t1.a == eb && g.t2.a == 0 && -g.c < h { -g.c } else { h }
}

/// The least end `h` and the facts `fs` give (`rep_cut`).
pub open spec fn rep_end(fs: Seq<Fact>, pr: Gpr, eb: int, h: int) -> int
    decreases fs.len(),
{
    if fs.len() == 0 { h } else { rep_cut(fs.last(), pr, eb, rep_end(fs.drop_last(), pr, eb, h)) }
}

/// The region a `rep` pointer (in `pr`) covers and the end of its span (`rep_reg0`), cut to the end the facts give
/// (`rep_end`): the window's end is the pointer's and the count's largest together, which no run may reach (memset's
/// `rdi + 8*rcx` after its alignment head).
pub open spec fn rep_reg(e: Env, a: AbsSt, pr: Gpr, eb: int, wr: bool) -> Option<(Region, int)> {
    match rep_reg0(e, a, pr, eb, wr) {
        Some((r, h)) => Some((r, if rep_wok(a, pr) { rep_end(a.rel.facts, pr, eb, h) } else { h })),
        None => None,
    }
}

/// The region a `rep` pointer (in `pr`) covers and the end of its span: by its window (`rep_span`) or by the facts
/// (`rep_rel`).
pub open spec fn rep_reg0(e: Env, a: AbsSt, pr: Gpr, eb: int, wr: bool) -> Option<(Region, int)> {
    let p = gpr(a, pr);
    let c = gpr(a, Gpr::Rcx);
    match rep_span(e, p, c, eb, wr) {
        Some(r) => Some((r, p.range.hi + c.range.hi * eb)),
        None => rep_rel(e, a, pr, eb, wr),
    }
}

/// A pointer advanced by `rcx * eb` bytes.
pub open spec fn rep_adv(p: AbsVal, c: AbsVal, eb: int) -> AbsVal {
    AbsVal { range: rng(p.range.lo + imax0(c.range.lo as int) * eb, p.range.hi + c.range.hi * eb, None), ..p }
}

pub open spec fn imax0(x: int) -> int { if x > 0 { x } else { 0 } }

/// `rep movs` (`movs`) or `rep stos` of element width `w` (`sem_str::exec_str`): the count public, bounded and a
/// number; the written range loses its claims unless the data is public (both runs then write equal bytes at equal
/// addresses); `rsi`/`rdi` advance and `rcx` ends 0.
#[verifier::opaque]
pub open spec fn post_rep(e: Env, a: AbsSt, w: Width, movs: bool) -> Option<AbsSt> {
    let c = gpr(a, Gpr::Rcx);
    let eb = width_bytes(w) as int;
    let di = gpr(a, Gpr::Rdi);
    let si = gpr(a, Gpr::Rsi);
    if w == Width::W16 || c.sec != 0 || !(c.kind is Num) || c.range.lo < 0 || c.range.hi < 0 {
        None
    } else {
        let src_pub: Option<bool> = if movs {
            match rep_reg(e, a, Gpr::Rsi, eb, false) {
                Some((r, hs)) => Some(all_pub(a, r, si.range.lo as int, hs - 1)),
                None => None,
            }
        } else {
            Some(gpr(a, Gpr::Rax).sec & wmask(w) == 0)
        };
        match (src_pub, rep_reg(e, a, Gpr::Rdi, eb, true)) {
            (Some(p), Some((r, h))) => {
                let a1 = AbsSt {
                    mem: if p { a.mem } else { cut_region(a.mem, r, di.range.lo, h as i128) },
                    stk: if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && di.range.lo < s.0 + 8)) } else { a.stk },
                    ..a
                };
                let a2 = set_gpr(set_gpr(a1, Gpr::Rdi, rep_adv(di, c, eb)), Gpr::Rcx, cst(Width::W8, 0));
                Some(if movs { set_gpr(a2, Gpr::Rsi, rep_adv(si, c, eb)) } else { a2 })
            },
            _ => None,
        }
    }
}

} // verus!
