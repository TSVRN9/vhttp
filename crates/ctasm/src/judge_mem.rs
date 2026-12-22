//! The judgement's operands (docs/design/ct-asm.md §6.2 item 2, CTASM-R3): abstract addresses, the memory rule (a
//! public pointer whose bytes lie inside its region, writes only to the stack and writable views), and abstract
//! operand reads and writes mirroring `sem_core::read_opnd`/`write_opnd`.
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::rel::{rel_none, with_rel, Fact, NumRelS, Term, Var};
#[cfg(verus_keep_ghost)]
use crate::rel_ops::comb_ok;
#[cfg(verus_keep_ghost)]
use crate::seed::*;
use crate::seed::Seed;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// What every rule reads besides the state: the image (offsets from the load base), the root's seed and the stack
/// depth `d` its report line claims.
pub struct Env { pub img: Image, pub seed: Seed, pub depth: nat }

pub open spec fn gpr(a: AbsSt, r: Gpr) -> AbsVal { a.gpr[gpr_index(r) as int] }

pub open spec fn set_gpr(a: AbsSt, r: Gpr, v: AbsVal) -> AbsSt {
    AbsSt { gpr: a.gpr.update(gpr_index(r) as int, v), ..a }
}

// ---- arithmetic on abstract values ----

/// `p + q` at width `w` (both `w`-wide). A pointer plus a number stays a pointer (64-bit only); the bound `lt`
/// moves by an exact addend, or comes from the number's bound when the pointer is exact.
pub open spec fn add_val(w: Width, p: AbsVal, q: AbsVal) -> AbsVal {
    let sec = pfx8(p.sec | q.sec) & wmask(w);
    match (p.kind, q.kind) {
        (Kind::Ptr(r), Kind::Num) if w == Width::W8 => AbsVal { sec, kind: Kind::Ptr(r), range: add_range(Width::W8, p.range, q.range, true) },
        (Kind::Num, Kind::Ptr(r)) if w == Width::W8 => AbsVal { sec, kind: Kind::Ptr(r), range: add_range(Width::W8, q.range, p.range, true) },
        (Kind::Num, Kind::Num) => num(sec, add_range(w, p.range, q.range, false)),
        _ => num(sec, full_w(w)),
    }
}

/// The range of `x + y`, `y` a number: its unsigned range when it carries a bound, else its signed delta. A pointer
/// offset (`ptr`) needs no wrap check: offsets are modulo 2^64. A point summand keeps the other's bound when it has
/// none of its own (b64's `-2(%rax,%r8)`, `rax` a view's start and `r8 < len`).
#[verifier::opaque]
pub open spec fn add_range(w: Width, x: Range, y: Range, ptr: bool) -> Range {
    let (dl, dh) = if y.lt is None { sdelta(w, y) } else { (y.lo as int, y.hi as int) };
    let lt = if dl == dh && (x.lt is Some || !(exact(x) && y.lt is Some)) { lt_add(x.lt, dl) } else if exact(x) && y.lt is Some { lt_add(y.lt, x.lo as int) } else { None };
    if ptr { rng(x.lo + dl, x.hi + dh, lt) } else if w == Width::W8 { win8u(exact(y) && 0 <= x.lo, x.lo + dl, x.hi + dh, lt) }
        else if 0 <= x.lo && 0 <= y.lo { num_w(w, x.lo + dl, x.hi + dh, lt) } else { full_w(w) }
}

/// `p - q` at width `w`: a pointer minus a number stays a pointer; two pointers into one region give a number.
pub open spec fn sub_val(w: Width, p: AbsVal, q: AbsVal) -> AbsVal {
    let sec = pfx8(p.sec | q.sec) & wmask(w);
    match (p.kind, q.kind) {
        (Kind::Ptr(r), Kind::Num) if w == Width::W8 => AbsVal { sec, kind: Kind::Ptr(r), range: sub_range(Width::W8, p.range, q.range, true) },
        (Kind::Ptr(r1), Kind::Ptr(r2)) if w == Width::W8 && r1 == r2 => num(sec, win8(p.range.lo - q.range.hi,
            p.range.hi - q.range.lo, if exact(q.range) { lt_add(p.range.lt, -q.range.lo) } else { None })),
        (Kind::Num, Kind::Num) => num(sec, sub_range(w, p.range, q.range, false)),
        _ => num(sec, full_w(w)),
    }
}

#[verifier::opaque]
pub open spec fn sub_range(w: Width, x: Range, y: Range, ptr: bool) -> Range {
    let (dl, dh) = if y.lt is None { sdelta(w, y) } else { (y.lo as int, y.hi as int) };
    let lt = lt_add(x.lt, -dl);
    if ptr { rng(x.lo - dh, x.hi - dl, lt) } else if w == Width::W8 { win8u(exact(y) && 0 <= x.lo, x.lo - dh, x.hi - dl, lt) }
        else if 0 <= x.lo && 0 <= y.lo { num_w(w, x.lo - dh, x.hi - dl, lt) } else { full_w(w) }
}

/// `v * s` (an index register scaled): a carry moves data up only.
pub open spec fn scale_val(v: AbsVal, s: u8) -> AbsVal {
    if s == 1 {
        v
    } else {
        num(pfx8(v.sec), if v.kind is Num { win8(v.range.lo * s, v.range.hi * s, None) }
            else { full_w(Width::W8) })
    }
}

/// `v` read as a `w`-wide number under the length ranges `l` (DOM-LEN): a length-relative value `len_k + o` whose
/// every reading stays in `[0, 2^64)` is the number in `[lo_k + o.lo, hi_k + o.hi]` below `len_k + o.hi + 1`; one
/// that may wrap is, at width 8, any 64-bit number; a number whose window leaves `[0, 2^64)` reads, at width 8, as any
/// 64-bit number (§15.2 N2: the unsigned view); anything else is itself.
pub open spec fn nvw(l: Seq<(i128, i128)>, v: AbsVal, w: Width) -> AbsVal {
    match v.kind {
        Kind::Ptr(Region::Len(k)) => if k < l.len() && 0 <= l[k as int].0 + v.range.lo
            && l[k as int].0 + v.range.lo <= l[k as int].1 + v.range.hi && l[k as int].1 + v.range.hi < two64()
            && i64::MIN <= v.range.hi < i64::MAX {
            num(v.sec, Range { lo: (l[k as int].0 + v.range.lo) as i128, hi: (l[k as int].1 + v.range.hi) as i128,
                lt: Some((Sym::ViewLen(k), (v.range.hi + 1) as i64)) })
        } else if w == Width::W8 {
            num(v.sec, full_w(Width::W8))
        } else {
            v
        },
        Kind::Num => if w == Width::W8 && v.range.lo < 0 { num(v.sec, full_w(Width::W8)) } else { v },
        _ => v,
    }
}

/// A length-relative value (`len_k + o`).
pub open spec fn is_len(v: AbsVal) -> bool { v.kind matches Kind::Ptr(Region::Len(_)) }

/// A pointer into memory (not a length).
pub open spec fn is_mptr(v: AbsVal) -> bool { v.kind is Ptr && !is_len(v) }

/// `m`'s base and index registers as read from `g` (a missing one is `0`).
pub open spec fn ea_b0(g: Seq<AbsVal>, m: Mem) -> AbsVal { match m.base { Some(r) => g[gpr_index(r) as int], None => cst(Width::W8, 0) } }

pub open spec fn ea_i0(g: Seq<AbsVal>, m: Mem) -> AbsVal { match m.index { Some(r) => g[gpr_index(r) as int], None => cst(Width::W8, 0) } }

/// The base term: a length added to a pointer is the number it reads as under `l` (DOM-LEN).
#[verifier::opaque]
pub open spec fn ea_base(g: Seq<AbsVal>, l: Seq<(i128, i128)>, m: Mem) -> AbsVal {
    if is_len(ea_b0(g, m)) && is_mptr(ea_i0(g, m)) { nvw(l, ea_b0(g, m), Width::W8) } else { ea_b0(g, m) }
}

/// The index term, scaled, read like the base.
#[verifier::opaque]
pub open spec fn ea_idx(g: Seq<AbsVal>, l: Seq<(i128, i128)>, m: Mem) -> AbsVal {
    match m.index {
        Some(_) => scale_val(if is_len(ea_i0(g, m)) && is_mptr(ea_b0(g, m)) { nvw(l, ea_i0(g, m), Width::W8) } else { ea_i0(g, m) }, m.scale),
        None => cst(Width::W8, 0),
    }
}

/// The 64-bit value of `m`'s effective address (`sem_core::ea`): a RIP-relative operand is an exact image offset.
pub open spec fn abs_ea(a: AbsSt, m: Mem, next: u64) -> AbsVal {
    if m.rip {
        ptr_at(Region::Image, next + m.disp)
    } else {
        add_val(Width::W8, add_val(Width::W8, ea_base(a.gpr, a.lens, m), ea_idx(a.gpr, a.lens, m)), cst(Width::W8, m.disp as int % two64()))
    }
}

// ---- the memory rule ----

/// No byte of image offsets `[xlo, ehi)` is writable once loaded: the range is inside RELRO, or no writable segment
/// reaches it.
pub open spec fn span_ro(img: Image, xlo: int, ehi: int) -> bool {
    (img.relro_lo as int <= xlo && ehi <= img.relro_hi as int)
    || forall|s: int| #![trigger img.segs@[s]] 0 <= s < img.segs@.len() && img.segs@[s].w ==>
        !((img.segs@[s].vaddr as int) < ehi && xlo < img.segs@[s].vaddr as int + img.segs@[s].memsz as int)
}

/// The bytes `[x, e)` with `x >= xlo` and `e <= ehi` (or `e < len_k + c` for `elt = (ViewLen(k), c)`, `c <= 1`) lie
/// inside region `r`, writable if `wr`: a view's `[0, len)`, the stack's `[-d, 8 + 8 * stack_args)`, or one image
/// segment (never written).
pub open spec fn span_ok(e: Env, r: Region, xlo: int, ehi: int, elt: Option<(Sym, i64)>, wr: bool) -> bool {
    &&& ehi <= i128_max()
    &&& match r {
        Region::Stack => -(e.depth as int) <= xlo && ehi <= 8 + 8 * e.seed.stack_args as int,
        Region::View(k) => k < e.seed.views@.len() && (wr ==> e.seed.views@[k as int].writable) && 0 <= xlo && (
            (e.seed.views@[k as int].len matches ViewLen::Fixed(n) && ehi <= n as int)
            || (elt matches Some((Sym::ViewLen(j), c)) && j == k && c <= 1)),
        Region::Image => !wr && span_ro(e.img, xlo, ehi) && exists|s: int| #![trigger e.img.segs@[s]] 0 <= s < e.img.segs@.len()
            && e.img.segs@[s].vaddr as int <= xlo && ehi <= e.img.segs@[s].vaddr as int + e.img.segs@[s].memsz as int,
        Region::Len(_) => false,
    }
}

/// The bytes `[x, e)` with `x >= xlo` and `e <= ehi` lie inside view `r` (writable if `wr`) because `ehi` is at most
/// the low end of the view's length range in `a` (DOM-LEN).
#[verifier::opaque]
pub open spec fn span_len(e: Env, l: Seq<(i128, i128)>, r: Region, xlo: int, ehi: int, wr: bool) -> bool {
    r matches Region::View(k) && k < e.seed.views@.len() && k < l.len()
        && (wr ==> e.seed.views@[k as int].writable) && 0 <= xlo && ehi <= l[k as int].0
}

// ---- the relational memory rule (CT-ASM NUM, docs/design/ct-asm.md §15.3 `span_rel`) ----

/// Region `r`'s lowest offset: the stack's `-d`, a view's 0.
pub open spec fn reg_lo(e: Env, r: Region) -> int { if r is Stack { -(e.depth as int) } else { 0 } }

/// An end no span of region `r` passes: the stack's `8 + 8 * stack_args`; 2^64 for a view (`frame_ok`).
pub open spec fn reg_top(e: Env, r: Region) -> int { if r is Stack { 8 + 8 * e.seed.stack_args as int } else { two64() } }

/// The stack, or view `k` (writable if `wr`).
pub open spec fn rel_reg(e: Env, r: Region, wr: bool) -> bool {
    r is Stack || (r matches Region::View(k) && k < e.seed.views@.len() && (wr ==> e.seed.views@[k as int].writable))
}

/// The fact `G(b) + s*G(x) + c - L(k) <= 0` (view `k`), or `G(b) + s*G(x) + c - (8 + 8 * stack_args) <= 0` (the
/// stack); no index is a zero term.
pub open spec fn span_fact(e: Env, r: Region, b: Gpr, x: Option<Gpr>, s: int, c: int) -> Fact {
    let t0 = Term { v: Var::G(b), a: 1 };
    let t1 = match x { Some(g) => Term { v: Var::G(g), a: s as i64 }, None => Term { v: Var::G(b), a: 0 } };
    match r {
        Region::View(k) => Fact { t0, t1, t2: Term { v: Var::L(k), a: -1i64 }, c: c as i128 },
        _ => Fact { t0, t1, t2: Term { v: Var::G(b), a: 0 }, c: (c - (8 + 8 * e.seed.stack_args as int)) as i128 },
    }
}

/// The fact `-G(b) - s*G(x) + reg_lo - d <= 0`: the offset `G(b) + s*G(x) + d` is at least the region's low end (the
/// lower bound from the facts when the windows do not give it).
pub open spec fn span_lo_fact(e: Env, r: Region, b: Gpr, x: Option<Gpr>, s: int, d: int) -> Fact {
    let t1 = match x { Some(g) => Term { v: Var::G(g), a: (-s) as i64 }, None => Term { v: Var::G(b), a: 0 } };
    Fact { t0: Term { v: Var::G(b), a: -1i64 }, t1, t2: Term { v: Var::G(b), a: 0 }, c: (reg_lo(e, r) - d) as i128 }
}

/// `g` is one of the facts `r` or the sum of two (`l1 = 1`, `l2` 0 or 1 in `rel_ops::comb_ok`): the "directly or by
/// one combination" of §15.3 with unit multipliers, so the checker decides it exactly (`span_rel_x::unit_got_x`).
pub open spec fn unit_got(r: NumRelS, g: Fact) -> bool {
    exists|i1: int, i2: int, l2: int| 0 <= i1 < r.facts.len() && 0 <= i2 < r.facts.len() && (l2 == 0 || l2 == 1)
        && #[trigger] comb_ok(r.facts[i1], r.facts[i2], g, 1, l2)
}

/// Below 2^80 in size: what the checker's i128 arithmetic on a window end needs (no real window comes near).
pub open spec fn small80(x: int) -> bool { -0x1_0000_0000_0000_0000_0000 < x < 0x1_0000_0000_0000_0000_0000 }

/// `acc`'s relational rule (`span_rel`): an `n`-byte access at `m`, its base `b` a pointer into the stack or view `k`
/// and its index a number or a view's length plus an offset (SPAN-LENIDX: `movb $1, 32(%rbx,%r14)`, `r14` a slice's
/// length; its representative is at least the window's low end, as a length is not negative) scaled by `s`, is inside the region when the windows give the offset `G(b) + s*G(x) + d`
/// at least the region's low end (or a fact does, `span_lo_fact`) and the facts give `G(b) + s*G(x) + d + n` at most
/// view `k`'s length (or the frame's top). The offsets: from the windows' low bound (the region's low end when a fact
/// gives it) to the top less `n`.
#[verifier::opaque]
pub open spec fn span_rel(e: Env, a: AbsSt, m: Mem, n: nat, wr: bool) -> Option<(Region, Range)> {
    let p = ea_b0(a.gpr, m);
    let q = ea_i0(a.gpr, m);
    match (m.base, p.kind) {
        (Some(b), Kind::Ptr(r)) => {
            let lw = p.range.lo + m.scale as int * q.range.lo + m.disp as int;
            let lo = if reg_lo(e, r) <= lw { lw } else { reg_lo(e, r) };
            let hi = reg_top(e, r) - n;
            if !m.rip && n > 0 && (q.kind is Num || is_len(q)) && rel_reg(e, r, wr) && small80(p.range.lo as int) && small80(q.range.lo as int)
                && (reg_lo(e, r) <= lw || (small80(reg_lo(e, r)) && unit_got(a.rel, span_lo_fact(e, r, b, m.index, m.scale as int, m.disp as int)))) && lo <= hi
                && unit_got(a.rel, span_fact(e, r, b, m.index, m.scale as int, m.disp as int + n as int)) {
                Some((r, Range { lo: lo as i128, hi: hi as i128, lt: None }))
            } else {
                None
            }
        },
        _ => None,
    }
}

/// An `n`-byte access at `m`: its address is public, and either a pointer whose every possible span is inside its
/// region (`span_ok`, `span_len`) or an access `span_rel` bounds. Gives the region and the offset range.
#[verifier::opaque]
pub open spec fn acc(e: Env, a: AbsSt, m: Mem, next: u64, n: nat, wr: bool) -> Option<(Region, Range)> {
    let v = abs_ea(a, m, next);
    if v.sec != 0 {
        None
    } else if v.kind is Ptr && (span_ok(e, v.kind->Ptr_0, v.range.lo as int, v.range.hi + n, lt_add(v.range.lt, n as int), wr)
        || span_len(e, a.lens, v.kind->Ptr_0, v.range.lo as int, v.range.hi + n, wr)) {
        Some((v.kind->Ptr_0, v.range))
    } else {
        span_rel(e, a, m, n, wr)
    }
}

/// The RELATIVE relocation at image offset `o`, inside RELRO, that no other relocation overlaps: its 8 bytes hold
/// `b + addend` (`elf::loaded`, P-OS 2).
pub open spec fn rel_slot(img: Image, o: int) -> Option<i64> {
    if exists|k: int| 0 <= k < img.rels@.len() && #[trigger] img.rels@[k].off == o && rel_alone(img, k) {
        Some(img.rels@[choose|k: int| 0 <= k < img.rels@.len() && #[trigger] img.rels@[k].off == o && rel_alone(img, k)].addend)
    } else {
        None
    }
}

pub open spec fn rel_alone(img: Image, k: int) -> bool {
    let o = img.rels@[k].off as int;
    &&& img.rels@[k].kind is Relative
    &&& img.relro_lo as int <= o && o + 8 <= img.relro_hi as int
    &&& forall|j: int| 0 <= j < img.rels@.len() && j != k ==> #[trigger] img.rels@[j].off as int + 8 <= o
        || o + 8 <= img.rels@[j].off as int
    // Disjoint modulo 2^64 too: the run checks import slots at wrapped addresses (`sem_ctl::hits_slot`); RCA
    // docs/rca/2026-12-13-ctasm-import-slot-wrap.md.
    &&& forall|j: int| 0 <= j < img.rels@.len() && j != k ==> 8 <= #[trigger] ((img.rels@[j].off as int - o) % 0x1_0000_0000_0000_0000)
        <= 0x1_0000_0000_0000_0000 - 8
}

/// Lane `j` of an access over offsets `[rg.lo, rg.hi]` of `r` is secret.
pub open spec fn mem_sec(a: AbsSt, r: Region, rg: Range, j: int) -> bool { !all_pub(a, r, rg.lo + j, rg.hi + j) }

/// The `w`-wide value an access at offsets `rg` of `r` reads: an exact stack slot's value, a pointer from an image
/// RELATIVE slot, else a number whose lanes are the claims'.
pub open spec fn load(e: Env, a: AbsSt, r: Region, rg: Range, w: Width) -> AbsVal {
    if w == Width::W8 && exact(rg) && r is Stack && slot_at(a.stk, rg.lo as int) is Some {
        slot_at(a.stk, rg.lo as int)->Some_0
    } else if w == Width::W8 && exact(rg) && r is Image && rel_slot(e.img, rg.lo as int) is Some {
        ptr_at(Region::Image, rel_slot(e.img, rg.lo as int)->Some_0 as int)
    } else {
        num(mk8(|j: int| j < width_bytes(w) && mem_sec(a, r, rg, j)), full_w(w))
    }
}

/// `read_opnd` abstracted: `None` where the read may fault or the memory rule fails.
pub open spec fn rd(e: Env, a: AbsSt, o: Opnd, w: Width, next: u64) -> Option<AbsVal> {
    if w == Width::W16 {
        None
    } else {
        match o {
            Opnd::Reg(r) => Some(trunc(w, gpr(a, r))),
            Opnd::Imm(i) => Some(cst(w, i as int % wmod(w) as int)),
            Opnd::Xmm(x) => if x < 16 { Some(num((a.xmm[x as int] as u8) & wmask(w), full_w(w))) } else { None },
            Opnd::RegH(r) => if w == Width::W1 { Some(hi_byte(gpr(a, r))) } else { None },
            Opnd::Mem(m) => match acc(e, a, m, next, width_bytes(w), false) {
                Some((r, rg)) => Some(load(e, a, r, rg, w)),
                None => None,
            },
        }
    }
}

/// A high-byte register's reading (`ah`..`bh`): lane 1 of the register as a byte.
pub open spec fn hi_byte(v: AbsVal) -> AbsVal { num((v.sec >> 1u8) & 1u8, full_w(Width::W1)) }

/// `merge_gprh` abstracted: lane 1 the written value's lane 0, every other lane the old value's; no range kept.
pub open spec fn merge_h(old: AbsVal, v: AbsVal) -> AbsVal { num((old.sec & !2u8) | ((v.sec & 1u8) << 1u8), full_w(Width::W8)) }

/// `merge_gpr` abstracted: a 32-bit write zero-extends, an 8- or 16-bit one keeps the upper lanes.
pub open spec fn merge(w: Width, old: AbsVal, v: AbsVal) -> AbsVal {
    match w {
        Width::W8 => v,
        Width::W4 => trunc(Width::W4, v),
        _ => num((old.sec & !wmask(w)) | (v.sec & wmask(w)),
            if old.kind is Num && 0 <= old.range.lo && old.range.hi < wmod(w) { trunc(w, v).range } else { full_w(Width::W8) }),
    }
}

/// An `n`-byte store at offsets `rg` of `r` whose lane `j` is secret iff `sec(j)`: an exact store replaces the claims
/// on its bytes; an inexact one keeps them if every lane is public (both runs write equal bytes at equal addresses),
/// else drops them. Stack slots it overlaps go; an exact 8-byte stack store of `v` (if `slot`) becomes one.
#[verifier::opaque]
pub open spec fn store(a: AbsSt, r: Region, rg: Range, n: nat, sec: spec_fn(int) -> bool, v: AbsVal, slot: bool) -> AbsSt {
    let h = (rg.hi + n) as i128;
    let allpub = forall|j: int| 0 <= j < n ==> !#[trigger] sec(j);
    let mem1 = if exact(rg) || !allpub { cut_region(a.mem, r, rg.lo, h) } else { a.mem };
    let mem2 = if exact(rg) {
        mem1.push(RegT { region: r, ivs: Seq::new(n, |j: int| ((rg.lo + j) as i128, (rg.lo + j + 1) as i128, sec(j))) })
    } else {
        mem1
    };
    let stk1 = if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && rg.lo < s.0 + 8)) } else { a.stk };
    let stk2 = if r is Stack && exact(rg) && slot { stk1.push((rg.lo, v)) } else { stk1 };
    AbsSt { mem: mem2, stk: stk2, ..a }
}

/// `write_opnd` abstracted, `v` the value written (its `w`-wide reading).
pub open spec fn wr(e: Env, a: AbsSt, o: Opnd, w: Width, v: AbsVal, next: u64) -> Option<AbsSt> {
    if w == Width::W16 {
        None
    } else {
        match o {
            Opnd::Reg(r) => Some(set_gpr(a, r, merge(w, gpr(a, r), v))),
            Opnd::RegH(r) => if w == Width::W1 { Some(set_gpr(a, r, merge_h(gpr(a, r), v))) } else { None },
            Opnd::Mem(m) => match acc(e, a, m, next, width_bytes(w), true) {
                Some((r, rg)) => Some(store(a, r, rg, width_bytes(w), |j: int| bit8(v.sec, j), v, w == Width::W8)),
                None => None,
            },
            _ => None,
        }
    }
}

/// `[rsp + d]` as an operand.
pub open spec fn at_rsp(d: i64) -> Opnd { Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: d, rip: false }) }

/// `push64` abstracted: store at `rsp - 8`, then `rsp -= 8`.
pub open spec fn push(e: Env, a: AbsSt, v: AbsVal, next: u64) -> Option<AbsSt> {
    match wr(e, a, at_rsp(-8i64), Width::W8, v, next) {
        Some(a1) => Some(set_gpr(a1, Gpr::Rsp, sub_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8)))),
        None => None,
    }
}

/// `pop64` abstracted: the value at `rsp` and the state with `rsp += 8`, no facts (`rsp` moved: R-A1; a successor's
/// facts are `rel::rel_post`'s, and `pop`'s memory destination reads none).
pub open spec fn pop(e: Env, a: AbsSt, next: u64) -> Option<(AbsVal, AbsSt)> {
    match rd(e, a, at_rsp(0i64), Width::W8, next) {
        Some(v) => Some((v, with_rel(set_gpr(a, Gpr::Rsp, add_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8))), rel_none()))),
        None => None,
    }
}

} // verus!
