//! Inference (docs/design/ct-asm.md §6.3, §8, §9): the worklist fixpoint that builds a root's certificate, with
//! context-sensitive call re-analysis, loop widening and an explicit fuel. Unproved beyond termination and memory
//! safety: `judge::check_cert` validates whatever it returns. `Err` names the pc and the rule that failed, or fuel.
//!
//! The certificate is a set of entries per pc. A state reaching a pc is dropped if an entry is above it
//! (`le_x`: this is the memo of §8, keyed by callee pc and entry state, since the return address sits in the
//! state), else joined into an entry whose return addresses it keeps (`infer_call::ctx_ok`), else it opens a new
//! entry, each state first put in normal form (`infer_norm::norm_x`: claims grow as 2^k over k stores otherwise). An
//! entry joined a 4th time widens, a bound that moved jumping first to the nearest constant some `cmp $K` of the
//! function compares with or -1 (a finite set, so the chain stays finite), then to the extreme. Recursion grows `rsp` without bound and hits `MAX_STACK`.
//!
//! Relational facts (§15.3, NUM-I): a successor carries `rel_x::rel_post_x`'s facts (the ones `check_cert` derives)
//! closed by one Fourier-Motzkin round (`infer_norm::close_x`), so each recorded fact is one combination of the edge's
//! facts. A join or a widening keeps the facts the entry and the new state share whose variables keep their meaning
//! (`rel_x::rel_meet_x`, recomputed after the thresholds and R-W5's re-normalisation move the windows): an entry's
//! facts only shrink, and a fact whose constant changed is dropped, so the chains stay finite.
use crate::decode::decode;
use crate::isa::{Alu, Instr, Opnd};
use crate::elf::Image;
use crate::infer_call::*;
use crate::infer_norm::{close_x, norm_x};
use crate::rel::NumRel;
use crate::rel_x::rel_post_x;
use crate::post_x::{post_x, ranges_ok_x};
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::{clone_state, join_x, le_x};
use ctmir::pipeline::cat;
use vstd::prelude::*;

verus! {

pub fn hex(v: u64) -> (r: Vec<u8>) {
    let mut r: Vec<u8> = Vec::new();
    let mut k: u64 = 0;
    while k < 16
        invariant k <= 16,
        decreases 16 - k,
    {
        let n = ((v >> (60 - 4 * k)) & 15) as u8;
        r.push(if n < 10 { b'0' + n } else if n < 16 { b'a' + (n - 10) } else { b'?' });
        k += 1;
    }
    r
}

fn fail(msg: &[u8], pc: u64) -> (r: Vec<u8>) {
    cat(&cat(msg, b" at pc 0x"), &hex(pc))
}

pub fn lower_bound(at: &Vec<(u64, AbsState)>, pc: u64) -> (r: usize)
    ensures r <= at.len(),
{
    let mut lo = 0;
    let mut hi = at.len();
    while lo < hi
        invariant lo <= hi, hi <= at.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if at[mid].0 < pc { lo = mid + 1; } else { hi = mid; }
    }
    lo
}

/// The instruction at image offset `pc` and its length.
fn fetch(img: &Image, pc: u64) -> (r: Option<(crate::isa::Instr, usize)>) {
    let mut k = 0;
    while k < img.segs.len()
        invariant k <= img.segs.len(),
        decreases img.segs.len() - k,
    {
        let s = &img.segs[k];
        if s.vaddr <= pc && pc - s.vaddr < s.data.len() as u64 {
            return decode(&s.data, s.vaddr, (pc - s.vaddr) as usize);
        }
        k += 1;
    }
    None
}

/// The `[start, end)` of the function symbol covering `pc`.
pub fn fn_span(img: &Image, pc: u64) -> (r: Option<(u64, u64)>) {
    let mut k = 0;
    while k < img.syms.len()
        invariant k <= img.syms.len(),
        decreases img.syms.len() - k,
    {
        let s = &img.syms[k];
        if s.value <= pc && pc - s.value < s.size && s.size <= u64::MAX - s.value { return Some((s.value, s.value + s.size)); }
        k += 1;
    }
    None
}

/// Every constant a `cmp $K` of `[lo, hi)` compares with (as an unsigned 64-bit number), each with its two neighbours,
/// and -1 (C8's negative counters); widening thresholds.
pub fn cmp_consts(img: &Image, lo: u64, hi: u64) -> (r: Vec<i128>) {
    let mut r: Vec<i128> = Vec::new();
    // -1 too: a counter run up from a negative window (`inc; jne`, §15.1 C8) exits at 0 with no `cmp`, and its head needs hi = -1
    r.push(-1);
    let mut p = lo;
    while p < hi
        invariant true,
        decreases hi - p,
    {
        let (i, n) = match fetch(img, p) { Some(x) => x, None => { break; } };
        if n == 0 || n as u64 > hi - p { break; }
        if let Instr::Alu { op, src: Opnd::Imm(k), .. } = i {
            if matches!(op, Alu::Cmp) {
                // K - 1 too: `inc; cmp $K; jne` needs the head's bound at K - 1 for the != refinement to close the loop
                let v = (k as u64) as i128;
                r.push(v);
                if v > 0 { r.push(v - 1); }
                if v < 0xffff_ffff_ffff_ffffi128 { r.push(v + 1); }
            }
        }
        p += n as u64;
    }
    r
}

/// `w` (the widening of a range) with a bound that moved to the extreme pulled in to the nearest threshold in `ts`
/// beyond the join `jn`'s bound: still above `jn`, so above both sides.
pub fn thr_range(ts: &Vec<i128>, jn: Range, w: Range) -> (r: Range) {
    let mut hi = w.hi;
    let mut lo = w.lo;
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        let t = ts[k];
        if w.hi > jn.hi && t >= jn.hi && t < hi { hi = t; }
        if w.lo < jn.lo && t <= jn.lo && t > lo { lo = t; }
        k += 1;
    }
    Range { lo, hi, lt: w.lt }
}

/// A widened pointer window `w` (join `jn`) kept inside its region, so under 2^64 wide and its relations kept (`compat`):
/// an image pointer within the segment `jn` lies in, a view pointer within `[0, len_k]`'s widest `len_k`.
pub fn ptr_clamp(img: &Image, lens: &Vec<(i128, i128)>, k: Kind, jn: Range, w: Range) -> (r: Range) {
    let (lo, hi) = match k {
        Kind::Ptr(Region::Image) => {
            let mut q = 0;
            let mut b: Option<(i128, i128)> = None;
            while q < img.segs.len()
                invariant q <= img.segs.len(),
                decreases img.segs.len() - q,
            {
                let (va, ms) = (img.segs[q].vaddr as i128, img.segs[q].memsz as i128);
                if ms > 0 && va <= jn.lo && jn.hi < va + ms { b = Some((va, va + ms - 1)); }
                q += 1;
            }
            match b { Some(x) => x, None => return w }
        },
        Kind::Ptr(Region::View(v)) => if v < lens.len() as u64 && 0 <= lens[v as usize].1 { (0, lens[v as usize].1) } else { return w },
        _ => return w,
    };
    Range {
        lo: if w.lo < jn.lo && w.lo < lo { if jn.lo < lo { jn.lo } else { lo } } else { w.lo },
        hi: if w.hi > jn.hi && w.hi > hi { if jn.hi > hi { jn.hi } else { hi } } else { w.hi },
        lt: w.lt,
    }
}

/// The `cmp` constants of the function holding `pc`, cached by its start.
fn fn_consts(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, pc: u64, out: &mut Vec<i128>) {
    if let Some((lo, hi)) = fn_span(img, pc) {
        let mut c = 0;
        while c < cache.len() && cache[c].0 != lo
            invariant c <= cache.len(),
            decreases cache.len() - c,
        { c += 1; }
        if c == cache.len() { let v = cmp_consts(img, lo, hi); cache.push((lo, v)); }
        if c < cache.len() {
            let v = &cache[c].1;
            let mut k = 0;
            while k < v.len()
                invariant k <= v.len(),
                decreases v.len() - k,
            { out.push(v[k]); k += 1; }
        }
    }
}

/// The callers' widening thresholds for `pc` in context `s`: the `cmp` constants of every code address on the stack at
/// or above `rsp` (INF-6: every caller's, not only the nearest; encrypt_rk's `cmp $0xa0,%r13` bounds its r13 spilled two
/// frames down in `sbox_ct`). A callee joins its caller's loop counters (callee-saved spills, live registers) once per
/// iteration of the caller, so they need the caller's bounds, which the callee's own constants lack (INF-3:
/// expand_key's `cmp $0x2d,%rbx` widened to infinity in `sbox_ct`). `thr2_x` applies them
/// only to callee-saved registers and stack slots, the values a callee passes through.
pub fn caller_consts(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, s: &AbsState) -> (r: Vec<i128>) {
    let mut out: Vec<i128> = Vec::new();
    if s.gpr.len() == 16 && matches!(s.gpr[4].kind, Kind::Ptr(Region::Stack)) {
        let sp = s.gpr[4].range.lo;
        let mut k = 0;
        while k < s.stk.len()
            invariant k <= s.stk.len(),
            decreases s.stk.len() - k,
        {
            if let Kind::Code(x) = s.stk[k].1.kind {
                if s.stk[k].0 >= sp { fn_consts(img, cache, x, &mut out); }
            }
            k += 1;
        }
    }
    out
}

/// `thr_range` over the thresholds `own` and `fb` together (each only tightens a widened bound).
fn thr2_range(own: &Vec<i128>, fb: &Vec<i128>, jn: Range, w: Range) -> (r: Range) {
    let a = thr_range(own, jn, w);
    let b = thr_range(fb, jn, w);
    Range { lo: if a.lo > b.lo { a.lo } else { b.lo }, hi: if a.hi < b.hi { a.hi } else { b.hi }, lt: a.lt }
}

/// The largest length a view's seed window has (`judge::seed_len`): no step raises one, so a widening stops there.
const LEN_MAX: i128 = 0x8000_0000_0000;

/// The widening `w` of a join `jn`, its pointers' bounds pulled to their regions (`ptr_clamp`) and its numbers' to thresholds (`thr2_range`): the function's own thresholds and, for callee-saved registers and stack slots, the
/// caller's (`caller_consts`); a view's length to `LEN_MAX`.
pub fn thr2_x(img: &Image, own: &Vec<i128>, fb: &Vec<i128>, jn: &AbsState, w: AbsState) -> (r: AbsState) {
    let mut w = w;
    let (ng, ns) = (w.gpr.len(), w.stk.len());
    let mut k = 0;
    while k < ng && k < jn.gpr.len()
        invariant k <= ng, k <= jn.gpr.len(), w.gpr.len() == ng,
        decreases ng - k,
    {
        let v = w.gpr[k];
        if v.kind == Kind::Num && jn.gpr[k].kind == Kind::Num {
            // the caller's thresholds only for callee-saved registers (rbx, rbp, r12-r15): the values a callee passes
            // through for its caller
            let cs = k == 3 || k == 5 || k >= 12;
            let r = if cs { thr2_range(own, fb, jn.gpr[k].range, v.range) } else { thr_range(own, jn.gpr[k].range, v.range) };
            w.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: r });
        } else if v.kind == jn.gpr[k].kind {
            w.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: ptr_clamp(img, &jn.lens, v.kind, jn.gpr[k].range, v.range) });
        }
        k += 1;
    }
    let mut k = 0;
    while k < ns && k < jn.stk.len()
        invariant k <= ns, k <= jn.stk.len(), w.stk.len() == ns,
        decreases ns - k,
    {
        let (o, v) = w.stk[k];
        if o == jn.stk[k].0 && v.kind == Kind::Num && jn.stk[k].1.kind == Kind::Num {
            w.stk.set(k, (o, AbsVal { sec: v.sec, kind: v.kind, range: thr2_range(own, fb, jn.stk[k].1.range, v.range) }));
        }
        k += 1;
    }
    let nl = w.lens.len();
    let mut k = 0;
    while k < nl && k < jn.lens.len()
        invariant k <= nl, k <= jn.lens.len(), w.lens.len() == nl,
        decreases nl - k,
    {
        let (lo, hi) = w.lens[k];
        if hi > LEN_MAX && jn.lens[k].1 <= LEN_MAX { w.lens.set(k, (lo, LEN_MAX)); }
        k += 1;
    }
    w
}

/// The thresholds of a function that ends in a jump to this one, whose own frame is gone: the return address its last call
/// left just below `rsp` still names it (`mul_row_into`'s `cmp $0x601` bounds the length it leaves `add_w_into` in rsi).
fn tail_consts(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, s: &AbsState, out: &mut Vec<i128>) {
    if s.gpr.len() != 16 || !matches!(s.gpr[4].kind, Kind::Ptr(Region::Stack)) { return; }
    let sp = s.gpr[4].range.lo;
    let mut b: Option<(i128, u64)> = None;
    let mut k = 0;
    while k < s.stk.len()
        invariant k <= s.stk.len(),
        decreases s.stk.len() - k,
    {
        if let Kind::Code(x) = s.stk[k].1.kind {
            let o = s.stk[k].0 as i128;
            if o < sp && (match b { Some(y) => o > y.0, None => true }) { b = Some((o, x)); }
        }
        k += 1;
    }
    if let Some((_, x)) = b { fn_consts(img, cache, x, out); }
}

/// The registers of the join `jn` that hold one number, each with the one below: `cmp %rsi,%rdx; jae` with `rsi` a constant
/// length bounds `rdx` at `rsi - 1`, a constant no `cmp $K` names (`crypto::bytes::byte_at` under copy_at's loop).
fn reg_points(jn: &AbsState, out: &mut Vec<i128>) {
    let mut k = 0;
    while k < jn.gpr.len()
        invariant k <= jn.gpr.len(),
        decreases jn.gpr.len() - k,
    {
        let v = jn.gpr[k];
        if v.kind == Kind::Num && v.range.lo == v.range.hi && v.range.lo > 0 {
            out.push(v.range.lo);
            out.push(v.range.lo - 1);
        }
        k += 1;
    }
}

/// The widening thresholds at `pc` in context `s`, own and caller's, applied to `w` (the widening of the join `jn`).
pub fn thr_ctx_x(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, pc: u64, s: &AbsState, jn: &AbsState, w: AbsState) -> (r: AbsState) {
    let mut own: Vec<i128> = Vec::new();
    fn_consts(img, cache, pc, &mut own);
    tail_consts(img, cache, s, &mut own);
    reg_points(jn, &mut own);
    let fb = caller_consts(img, cache, s);
    thr2_x(img, &own, &fb, jn, w)
}

/// Each register a `cmp $K, %r` of `[lo, hi)` (a loop's body) names, with `K` and its two neighbours.
pub fn loop_consts(img: &Image, lo: u64, hi: u64) -> (r: Vec<(usize, i128)>) {
    let mut r: Vec<(usize, i128)> = Vec::new();
    let mut p = lo;
    while p < hi
        invariant true,
        decreases hi - p,
    {
        let (i, n) = match fetch(img, p) { Some(x) => x, None => { break; } };
        if n == 0 || n as u64 > hi - p { break; }
        if let Instr::Alu { op: Alu::Cmp, dst: Opnd::Reg(g), src: Opnd::Imm(k), .. } = i {
            let v = (k as u64) as i128;
            let q = crate::taint_ops::gi(g) as usize;
            if v > 0 { r.push((q, v - 1)); }
            r.push((q, v));
            if v < 0xffff_ffff_ffff_ffffi128 { r.push((q, v + 1)); }
        }
        p += n as u64;
    }
    r
}

/// `thr_ctx_x`'s result `t` for the widening `w` of the join `jn` at a loop's head: a register's upper bound that `w`
/// lost goes to the nearest constant the loop itself compares that register with (`lp`), if there is one. The function's
/// other constants are other loops' bounds, and each one below the loop's own costs every callee a walk
/// (sha256's round counter climbed 60, 64, 252; docs/rca/2026-12-22-ctasm-creeping-bounds.md).
pub fn loop_pull(lp: &Vec<(usize, i128)>, jn: &AbsState, w: &AbsState, t: AbsState) -> (r: AbsState) {
    let mut t = t;
    let n = t.gpr.len();
    let mut k = 0;
    while k < n && k < jn.gpr.len() && k < w.gpr.len()
        invariant k <= n, t.gpr.len() == n,
        decreases n - k,
    {
        let (v, j, x) = (t.gpr[k], jn.gpr[k], w.gpr[k]);
        if v.kind == Kind::Num && j.kind == Kind::Num && x.kind == Kind::Num && x.range.hi > j.range.hi {
            let mut hi = x.range.hi;
            let mut q = 0;
            while q < lp.len()
                invariant q <= lp.len(),
                decreases lp.len() - q,
            {
                if lp[q].0 == k && lp[q].1 >= j.range.hi && lp[q].1 < hi { hi = lp[q].1; }
                q += 1;
            }
            if hi < x.range.hi { t.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: v.range.lo, hi, lt: v.range.lt } }); }
        }
        k += 1;
    }
    t
}

/// An entry of a running pass: its return chain's key (`chain_key`), its estimated bytes (`state_mem`) and its state.
struct Ent { key: u64, m: u128, s: AbsState }

/// A running pass's entries by pc (sorted), and the estimated bytes of entries and worklist. An insertion moves one pc's
/// list, a lookup compares keys before chains: with every entry in one vector p256's 10^5 entries took 20 minutes in
/// moves and chain walks (docs/rca/2026-12-22-ctasm-num-quadratic.md).
struct Ents { at: Vec<(u64, Vec<Ent>)>, mem: u128 }

/// The first index of `at` whose pc is `>= pc`.
fn pc_slot(at: &Vec<(u64, Vec<Ent>)>, pc: u64) -> (r: usize)
    ensures r <= at.len(),
{
    let mut lo = 0;
    let mut hi = at.len();
    while lo < hi
        invariant lo <= hi, hi <= at.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if at[mid].0 < pc { lo = mid + 1; } else { hi = mid; }
    }
    lo
}

/// `n + m - o`, held at 0 and at the top.
fn retotal(n: u128, m: u128, o: u128) -> u128 {
    let t = if m <= u128::MAX - n { n + m } else { u128::MAX };
    if o <= t { t - o } else { 0 }
}

/// Record `s` at `pc`: covered, joined into an entry, or a new entry; the changed entry is queued.
fn absorb(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, st: &mut Ents, work: &mut Vec<(u64, AbsState)>, pc: u64, s: AbsState) {
    let s = crate::infer_norm::points_x(norm_x(crate::infer_norm::live_x(s)));
    let key = chain_key(&s);
    let q = pc_slot(&st.at, pc);
    if q >= st.at.len() || st.at[q].0 != pc { st.at.insert(q, (pc, Vec::new())); }
    if q >= st.at.len() { return; }
    let mut es: Vec<Ent> = Vec::new();
    core::mem::swap(&mut st.at[q].1, &mut es);
    let mut mem = st.mem;
    absorb_at(img, cache, &mut es, &mut mem, work, pc, s, key);
    st.mem = mem;
    st.at[q].1 = es;
}

/// `absorb` in the entries `es` of `pc`.
fn absorb_at(img: &Image, cache: &mut Vec<(u64, Vec<i128>)>, es: &mut Vec<Ent>, mem: &mut u128, work: &mut Vec<(u64, AbsState)>, pc: u64, s: AbsState, key: u64) {
    let mut k = 0;
    while k < es.len()
        invariant k <= es.len(),
        decreases es.len() - k,
    {
        // only an entry of the same return chain covers `s` (§17.1: a slot-less entry would absorb every context)
        if es[k].key == key && chain_eq(&s, &es[k].s) && le_x(&s, &es[k].s) { return; }
        k += 1;
    }
    let mut k = 0;
    while k < es.len()
        invariant k <= es.len(),
        decreases es.len() - k,
    {
        if es[k].key == key && wf_x(&es[k].s) && wf_x(&s) && chain_eq(&es[k].s, &s) {
            let d = es[k].s.depth;
            let mut j = join_x(&es[k].s, &s, d >= 3);
            if d >= 3 {
                let jn = join_x(&es[k].s, &s, false);
                j = thr_ctx_x(img, cache, pc, &s, &jn, j);
            }
            // the windows moved (thresholds, R-W5): the facts are the entry's and `s`'s that keep their meaning in `j`
            j = crate::infer_norm::wide_x(j);
            j.rel = if j.gpr.len() == 16 { crate::rel_x::rel_meet_x(&es[k].s, &s, &j.gpr, &j.stk) } else { NumRel { facts: Vec::new(), cong: Vec::new() } };
            if ctx_ok(&es[k].s, &s, &j) {
                j = norm_x(j);
                j.depth = if d < u64::MAX { d + 1 } else { d };
                let c = clone_state(&j);
                let m = state_mem(&j);
                // the entry's new bytes for its old ones, and the queued copy's
                let t = retotal(*mem, m, es[k].m);
                *mem = retotal(t, m, 0);
                let key = chain_key(&j);
                es.set(k, Ent { key, m, s: j });
                work.push((pc, c));
                return;
            }
        }
        k += 1;
    }
    let mut s = s;
    s.depth = 0;
    let c = clone_state(&s);
    let m = state_mem(&s);
    let t = retotal(*mem, m, 0);
    *mem = retotal(t, m, 0);
    es.push(Ent { key, m, s });
    work.push((pc, c));
}

/// The entries in one vector, by pc.
fn flat(at: Vec<(u64, Vec<Ent>)>) -> (r: Vec<(u64, AbsState)>) {
    let mut at = at;
    let mut out: Vec<(u64, AbsState)> = Vec::new();
    let mut rev: Vec<(u64, Vec<Ent>)> = Vec::new();
    while at.len() > 0
        decreases at.len(),
    {
        if let Some(p) = at.pop() { rev.push(p); }
    }
    while rev.len() > 0
        decreases rev.len(),
    {
        if let Some((pc, es)) = rev.pop() {
            let mut es = es;
            let mut b: Vec<AbsState> = Vec::new();
            while es.len() > 0
                decreases es.len(),
            {
                if let Some(e) = es.pop() { b.push(e.s); }
            }
            while b.len() > 0
                decreases b.len(),
            {
                if let Some(s) = b.pop() { out.push((pc, s)); }
            }
        }
    }
    out
}

/// One pass at stack depth `d`: the entries and the stack they need, and the fuel left.
fn run(img: &Image, sym: u64, seed: &Seed, fuel: u64, d: u64) -> (r: Result<(Vec<(u64, AbsState)>, u64, u64), Vec<u8>>) {
    let s0 = seed_state_x(seed);
    let mut st = Ents { at: Vec::new(), mem: 0 };
    let mut work: Vec<(u64, AbsState)> = Vec::new();
    let mut cache: Vec<(u64, Vec<i128>)> = Vec::new();
    let mut es: Vec<Ent> = Vec::new();
    let m = state_mem(&s0);
    st.mem = retotal(m, m, 0);
    es.push(Ent { key: chain_key(&s0), m, s: clone_state(&s0) });
    st.at.push((sym, es));
    work.push((sym, s0));
    let mut fuel = fuel;
    let mut need: u64 = 0;
    while work.len() > 0
        invariant true,
        decreases fuel,
    {
        if fuel == 0 { return Err(cat(b"fuel", b"")); }
        if st.mem > GMEM { return Err(cat(b"memory", b"")); }
        fuel -= 1;
        let (pc, s) = match work.pop() { Some(p) => p, None => { return Err(cat(b"ctasm: empty worklist", b"")); } };
        st.mem = retotal(st.mem, 0, state_mem(&s));
        if !wf_x(&s) || !ranges_ok_x(&s) { return Err(fail(b"ctasm: ill-formed state", pc)); }
        if too_deep(&s) { return Err(fail(b"ctasm: recursion or stack bound", pc)); }
        need = stack_need(&s, need);
        let (i, n) = match fetch(img, pc) { Some(p) => p, None => { return Err(fail(b"ctasm: undecodable", pc)); } };
        if n as u64 > u64::MAX - pc { return Err(fail(b"ctasm: pc overflow", pc)); }
        let mut succ = match post_x(img, seed, d, i, pc, n as u64, &s) {
            Some(v) => v,
            None => {
                let m: &[u8] = match i { Instr::Ret => b"ctasm: rule fails (ret: no code address at rsp)", _ => b"ctasm: rule fails" };
                return Err(fail(m, pc));
            },
        };
        while succ.len() > 0
            invariant crate::taint_ops::wf(s@), crate::post_xm::ranges_ok(s@), pc + n <= u64::MAX,
            decreases succ.len(),
        {
            match succ.pop() {
                Some((p2, s2)) => {
                    // successor `succ.len()`'s facts, as `check_cert` derives them, closed before they are joined
                    let rp = rel_post_x(img, seed, d, i, pc, n as u64, &s, succ.len(), &s2);
                    let mut s2 = s2;
                    s2.rel = close_x(&rp);
                    absorb(img, &mut cache, &mut st, &mut work, p2, s2)
                },
                None => {},
            }
        }
    }
    Ok((flat(st.at), need, fuel))
}

/// The NUM path's certificate (no gdom part).
fn infer_num(img: &Image, sym: u64, seed: &Seed, fuel: u64) -> (r: Result<Cert, Vec<u8>>) {
    // pass 1 at the stack bound finds the depth `d` the root needs, pass 2 re-derives the entries at exactly `d`
    let (_, need, left) = match run(img, sym, seed, fuel, MAX_STACK as u64 + 128) { Ok(x) => x, Err(e) => { return Err(e); } };
    match run(img, sym, seed, left, need) {
        Ok((at, need2, _)) => Ok(Cert { at, depth: if need2 > need { need2 } else { need }, g: Vec::new(), g0: None }),
        Err(e) => Err(e),
    }
}

/// The NUM path's certificate if `check_cert` takes it, else one with a gdom part (`infer_g`, §16.7 cutover); the
/// NUM path stays until gdom covers every root it does (the retirement, §16.7).
pub fn infer(img: &Image, sym: u64, seed: &Seed, fuel: u64) -> (r: Result<Cert, Vec<u8>>) {
    let r = infer_num(img, sym, seed, fuel);
    match &r { Ok(c) => { if crate::judge::check_cert(img, sym, seed, c) { return r; } }, Err(_) => {} }
    match crate::infer_g::ginfer(img, sym, seed, fuel) {
        Ok(c) => Ok(c),
        Err(e) => match r { Ok(c) => Ok(c), Err(e0) => Err(cat(e0.as_slice(), cat(b"; gdom: ", e.as_slice()).as_slice())) },
    }
}

} // verus!
