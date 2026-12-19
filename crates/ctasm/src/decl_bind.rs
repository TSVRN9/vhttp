//! The declassify binding (CTASM-STMT2; replaces scripts/declassify-binary.sh). The judge releases a value at every
//! direct call to a declassify shim (`theorem::decl_w`). `decl_bound` ties those calls to the dumps' MIR:
//! - every such call in the image lies in the symbol of a dumped fn whose MIR calls a shim (a reviewed fn);
//! - each reviewed fn is `#[inline(never)]` and either ships no symbol or one symbol (no clone) holding exactly as many
//!   such calls as its MIR has call terminators to a policy `declassify` path.
//!
//! So each release in the binary is one of the MIR's declassify sites. Binding a site to its TRUSTED row stays with
//! scripts/declassify-gate.sh.
#[cfg(verus_keep_ghost)]
use crate::decode_call::lemma_insn_call;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, mem_byte, seg_hit, seg_idx};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{code_byte, insn_at};
use crate::judge_x::{insn_at_x, seg_byte_x, seg_of_x};
#[cfg(verus_keep_ghost)]
use crate::judge_x::rel_free;
#[cfg(verus_keep_ghost)]
use crate::pipeline::inline_never;
use crate::pipeline_x::{inline_never_x, same_name_x};
#[cfg(verus_keep_ghost)]
use crate::sound::lemma_seg_idx_hit;
#[cfg(verus_keep_ghost)]
use crate::theorem::{decl_w, no_symbol, same_root_name};
use crate::v0_path_x::decl_w_x;
use ctmir::look::{x_callee_of, x_inst_body};
use ctmir::mir::{MirCrate, Terminator, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::mir::BasicBlock;
use ctmir::policy::{has_exec, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::policy::has;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{callee_of, inst_body};
use vstd::prelude::*;

verus! {

/// Image offset `o` holds a direct call to a declassify shim.
pub open spec fn dcall(img: Image, o: u64) -> bool {
    insn_at(img, o) matches Some((Instr::Call { t: Target::Direct(t) }, _)) && decl_w(img, t) is Some
}

/// A MIR terminator that calls a policy `declassify` path.
pub open spec fn dcall_term(m: MirCrate, pol: Policy, t: Terminator) -> bool {
    t.kind matches TerminatorKind::Call { func, .. } && callee_of(m, func) matches Some((j, _))
        && j < m.insts@.len() && has(pol.declassify@, m.insts@[j as int].key@)
}

pub open spec fn dcalls_in(m: MirCrate, pol: Policy, bs: Seq<BasicBlock>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 { 0 } else { dcalls_in(m, pol, bs.drop_last()) + if dcall_term(m, pol, bs.last().terminator) { 1nat } else { 0nat } }
}

/// How many declassify calls instance `i`'s MIR body has.
pub open spec fn mir_dcalls(m: MirCrate, pol: Policy, i: nat) -> nat {
    match inst_body(m, i) { Some(b) => dcalls_in(m, pol, b.blocks@), None => 0 }
}

/// How many offsets in `[lo, hi)` hold a direct call to a declassify shim.
pub open spec fn dcount(img: Image, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        dcount(img, lo, hi - 1) + if 0 <= hi - 1 <= u64::MAX && dcall(img, (hi - 1) as u64) { 1nat } else { 0nat }
    }
}

/// `name` is one symbol at `[lo, hi)`, and no other symbol is it or a clone of it.
pub open spec fn fn_range(img: Image, name: Seq<u8>, lo: int, hi: int) -> bool {
    exists|q: int| 0 <= q < img.syms@.len() && #[trigger] img.syms@[q].name@ == name && lo == img.syms@[q].value as int
        && hi == img.syms@[q].value as int + img.syms@[q].size as int
        && forall|j: int| 0 <= j < img.syms@.len() && j != q ==> !same_root_name(#[trigger] img.syms@[j].name@, name)
}

pub open spec fn reviewed(m: MirCrate, pol: Policy, i: nat) -> bool { i < m.insts@.len() && mir_dcalls(m, pol, i) > 0 }

/// What the binary holds of reviewed fn `i`: no inlined copy, and no symbol or exactly its MIR's calls.
pub open spec fn bound_ok(img: Image, m: MirCrate, pol: Policy, i: nat) -> bool {
    &&& inline_never(m, i)
    &&& m.insts@[i as int].mangled matches Some(nm) && (no_symbol(img, nm@)
        || exists|lo: int, hi: int| #[trigger] fn_range(img, nm@, lo, hi) && dcount(img, lo, hi) == mir_dcalls(m, pol, i))
}

pub open spec fn rev_at(img: Image, m: MirCrate, pol: Policy, i: nat, lo: int, hi: int) -> bool {
    &&& reviewed(m, pol, i)
    &&& m.insts@[i as int].mangled matches Some(nm) && fn_range(img, nm@, lo, hi)
}

/// `[lo, hi)` is the symbol of a reviewed fn of one of the dumps.
pub open spec fn rev_range(img: Image, ms: Seq<MirCrate>, pol: Policy, lo: int, hi: int) -> bool {
    exists|k: int, i: nat| 0 <= k < ms.len() && #[trigger] rev_at(img, ms[k], pol, i, lo, hi)
}

/// **The binding**: every reviewed fn is `bound_ok`, and every declassify call lies in a reviewed fn's symbol.
pub open spec fn decl_bound(img: Image, ms: Seq<MirCrate>, pol: Policy) -> bool {
    &&& forall|k: int, i: nat| 0 <= k < ms.len() && #[trigger] reviewed(ms[k], pol, i) ==> bound_ok(img, ms[k], pol, i)
    &&& forall|o: u64| #[trigger] dcall(img, o) ==> exists|lo: int, hi: int| #[trigger] rev_range(img, ms, pol, lo, hi)
        && lo <= o < hi
}

/// Not vacuous: an image without symbols has no shim, so no dumps bind it.
pub proof fn witness_decl_bound(img: Image, pol: Policy)
    requires img.syms@.len() == 0,
    ensures decl_bound(img, Seq::empty(), pol),
{
    assert forall|t: u64| decl_w(img, t) is None by {
        assert(!crate::theorem::shim_w(img, t, Width::W1));
        assert(!crate::theorem::shim_w(img, t, Width::W2));
        assert(!crate::theorem::shim_w(img, t, Width::W4));
        assert(!crate::theorem::shim_w(img, t, Width::W8));
    }
}

// ---- exec

fn dcall_term_x(m: &MirCrate, pol: &Policy, t: &Terminator) -> (r: bool)
    ensures r == dcall_term(*m, *pol, *t),
{
    match &t.kind {
        TerminatorKind::Call { func, .. } => match x_callee_of(m, func) {
            Some((j, _)) => j < m.insts.len() && has_exec(&pol.declassify, m.insts[j].key.as_slice()),
            None => false,
        },
        _ => false,
    }
}

fn mir_dcalls_x(m: &MirCrate, pol: &Policy, i: usize) -> (r: u64)
    ensures r as nat == mir_dcalls(*m, *pol, i as nat),
{
    match x_inst_body(m, i) {
        None => 0,
        Some(b) => {
            let mut c: u64 = 0;
            let mut q: usize = 0;
            while q < b.blocks.len()
                invariant q <= b.blocks@.len(), c <= q, c as nat == dcalls_in(*m, *pol, b.blocks@.take(q as int)),
                decreases b.blocks.len() - q,
            {
                proof { assert(b.blocks@.take(q + 1).drop_last() =~= b.blocks@.take(q as int)); }
                if dcall_term_x(m, pol, &b.blocks[q].terminator) { c += 1; }
                q += 1;
            }
            proof { assert(b.blocks@.take(q as int) =~= b.blocks@); }
            c
        },
    }
}

/// `code_byte`, exactly.
fn code_byte_x(img: &Image, o: u64) -> (r: Option<u8>)
    ensures r == code_byte(*img, o as int),
{
    match seg_of_x(img, o) {
        None => None,
        Some(k) => {
            let s = &img.segs[k];
            if s.w && !(img.relro_lo <= o && o < img.relro_hi) { return None; }
            let mut q: usize = 0;
            while q < img.rels.len()
                invariant q <= img.rels@.len(), rel_free(*img, o as int, q as int),
                decreases img.rels.len() - q,
            {
                let off = img.rels[q].off;
                if off <= o && (o as u128) < off as u128 + 8 { return None; }
                q += 1;
            }
            let d = o - s.vaddr;
            Some(if d < s.data.len() as u64 { s.data[d as usize] } else { 0 })
        },
    }
}

/// `dcall`, exactly, or `None` where the decoder does not decode five code bytes starting with `E8` (fail closed).
fn is_dcall_x(img: &Image, o: u64) -> (r: Option<bool>)
    ensures r matches Some(b) ==> b == dcall(*img, o),
{
    match seg_byte_x(img, o) {
        Some(b) => if b != 0xe8 {
            proof { if dcall(*img, o) { lemma_insn_call(*img, o); } }
            return Some(false);
        },
        None => {
            proof { if dcall(*img, o) { lemma_insn_call(*img, o); } }
            return Some(false);
        },
    }
    if o > u64::MAX - 5 { return None; }
    let mut k: u64 = 0;
    while k < 5
        invariant k <= 5, o <= u64::MAX - 5,
        decreases 5 - k,
    {
        if code_byte_x(img, o + k).is_none() {
            proof { if dcall(*img, o) { lemma_insn_call(*img, o); assert(code_byte(*img, o + k as int) is Some); } }
            return Some(false);
        }
        k += 1;
    }
    match insn_at_x(img, o) {
        Some((Instr::Call { t: Target::Direct(t) }, _)) => Some(decl_w_x(img, t).is_some()),
        Some(_) => Some(false),
        None => None,
    }
}

/// `dcount`, exactly, or `None` if a decode fails closed.
fn count_x(img: &Image, lo: u64, hi: u64) -> (r: Option<u64>)
    ensures r matches Some(c) ==> c as nat == dcount(*img, lo as int, hi as int),
{
    let mut c: u64 = 0;
    let mut o: u64 = lo;
    if hi <= lo { return Some(0); }
    while o < hi
        invariant lo <= o <= hi, c <= o - lo, c as nat == dcount(*img, lo as int, o as int),
        decreases hi - o,
    {
        match is_dcall_x(img, o) {
            None => return None,
            Some(b) => if b { c += 1; },
        }
        o += 1;
    }
    Some(c)
}

pub enum SymR { Absent, At(u64, u64), Bad }

/// Where `name`'s code is: no symbol of it or a clone, one symbol (no clone) and its range, or anything else.
fn sym_range_x(img: &Image, name: &Vec<u8>) -> (r: SymR)
    ensures r is Absent ==> no_symbol(*img, name@), r matches SymR::At(lo, hi) ==> fn_range(*img, name@, lo as int, hi as int),
{
    let mut n: usize = 0;
    let mut h: usize = 0;
    let mut k: usize = 0;
    while k < img.syms.len()
        invariant
            k <= img.syms@.len(), n <= k,
            n == 0 ==> forall|j: int| 0 <= j < k ==> !same_root_name(#[trigger] img.syms@[j].name@, name@),
            n == 1 ==> h < k && same_root_name(img.syms@[h as int].name@, name@)
                && forall|j: int| 0 <= j < k && j != h ==> !same_root_name(#[trigger] img.syms@[j].name@, name@),
        decreases img.syms.len() - k,
    {
        if same_name_x(&img.syms[k].name, name) {
            if n == 0 { h = k; }
            n += 1;
        }
        k += 1;
    }
    if n == 0 { return SymR::Absent; }
    if n == 1 && ctmir::json::bytes_eq(img.syms[h].name.as_slice(), name.as_slice()) && img.syms[h].value <= u64::MAX - img.syms[h].size {
        proof { assert(img.syms@[h as int].name@ == name@); }
        return SymR::At(img.syms[h].value, img.syms[h].value + img.syms[h].size);
    }
    SymR::Bad
}

fn in_ranges_x(rs: &Vec<(u64, u64)>, o: u64) -> (r: bool)
    ensures r == exists|q: int| 0 <= q < rs@.len() && #[trigger] rs@[q].0 <= o < rs@[q].1,
{
    let mut q: usize = 0;
    while q < rs.len()
        invariant q <= rs@.len(), forall|j: int| 0 <= j < q ==> !(#[trigger] rs@[j].0 <= o < rs@[j].1),
        decreases rs.len() - q,
    {
        if rs[q].0 <= o && o < rs[q].1 { return true; }
        q += 1;
    }
    false
}

/// `decl_bound`, checked: the reviewed fns' symbols and counts, then a scan of every image offset.
pub fn decl_bound_x(img: &Image, ms: &Vec<MirCrate>, pol: &Policy) -> (r: bool)
    ensures r ==> decl_bound(*img, ms@, *pol),
{
    let mut rs: Vec<(u64, u64)> = Vec::new();
    let mut k: usize = 0;
    while k < ms.len()
        invariant
            k <= ms@.len(),
            forall|kk: int, i: nat| 0 <= kk < k && #[trigger] reviewed(ms@[kk], *pol, i) ==> bound_ok(*img, ms@[kk], *pol, i),
            forall|q: int| 0 <= q < rs@.len() ==> #[trigger] rev_range(*img, ms@, *pol, rs@[q].0 as int, rs@[q].1 as int),
        decreases ms.len() - k,
    {
        let m = &ms[k];
        let mut i: usize = 0;
        while i < m.insts.len()
            invariant
                k < ms@.len(), *m == ms@[k as int], i <= m.insts@.len(),
                forall|kk: int, ii: nat| 0 <= kk < k && #[trigger] reviewed(ms@[kk], *pol, ii) ==> bound_ok(*img, ms@[kk], *pol, ii),
                forall|ii: nat| ii < i && #[trigger] reviewed(*m, *pol, ii) ==> bound_ok(*img, *m, *pol, ii),
                forall|q: int| 0 <= q < rs@.len() ==> #[trigger] rev_range(*img, ms@, *pol, rs@[q].0 as int, rs@[q].1 as int),
            decreases m.insts.len() - i,
        {
            let c = mir_dcalls_x(m, pol, i);
            if c > 0 {
                if !inline_never_x(m, i) { return false; }
                match &m.insts[i].mangled {
                    None => { return false; },
                    Some(nm) => match sym_range_x(img, nm) {
                        SymR::Bad => { return false; },
                        SymR::Absent => {},
                        SymR::At(lo, hi) => match count_x(img, lo, hi) {
                            Some(n) => {
                                if n != c { return false; }
                                proof {
                                    assert(fn_range(*img, nm@, lo as int, hi as int));
                                    assert(rev_at(*img, ms@[k as int], *pol, i as nat, lo as int, hi as int));
                                    assert(rev_range(*img, ms@, *pol, lo as int, hi as int));
                                }
                                rs.push((lo, hi));
                            },
                            None => { return false; },
                        },
                    },
                }
                proof { assert(bound_ok(*img, *m, *pol, i as nat)); }
            }
            i += 1;
        }
        k += 1;
    }
    let mut s: usize = 0;
    while s < img.segs.len()
        invariant
            s <= img.segs@.len(),
            forall|q: int| 0 <= q < rs@.len() ==> #[trigger] rev_range(*img, ms@, *pol, rs@[q].0 as int, rs@[q].1 as int),
            forall|o: u64, q: int| 0 <= q < s && #[trigger] seg_hit(*img, 0, q, o as int) && #[trigger] dcall(*img, o)
                ==> exists|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j].0 <= o < rs@[j].1,
        decreases img.segs.len() - s,
    {
        let lo = img.segs[s].vaddr;
        let n = img.segs[s].memsz;
        if lo > u64::MAX - n { return false; }
        let mut o: u64 = lo;
        let end = lo + n;
        while o < end
            invariant
                s < img.segs@.len(), lo == img.segs@[s as int].vaddr, n == img.segs@[s as int].memsz, end == lo + n,
                lo <= o <= end,
                forall|q: int| 0 <= q < rs@.len() ==> #[trigger] rev_range(*img, ms@, *pol, rs@[q].0 as int, rs@[q].1 as int),
                forall|p: u64, q: int| 0 <= q < s && #[trigger] seg_hit(*img, 0, q, p as int) && #[trigger] dcall(*img, p)
                    ==> exists|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j].0 <= p < rs@[j].1,
                forall|p: u64| lo <= p < o && #[trigger] dcall(*img, p) ==> exists|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j].0 <= p < rs@[j].1,
            decreases end - o,
        {
            match is_dcall_x(img, o) {
                None => { return false; },
                Some(b) => if b && !in_ranges_x(&rs, o) { return false; },
            }
            o += 1;
        }
        s += 1;
    }
    proof {
        assert forall|o: u64| #[trigger] dcall(*img, o) implies exists|lo: int, hi: int| #[trigger] rev_range(*img, ms@, *pol, lo, hi)
            && lo <= o < hi by {
            lemma_insn_call(*img, o);
            let q = seg_idx(*img, 0, o as int, img.segs@.len());
            lemma_seg_idx_hit(*img, 0, o as int, img.segs@.len());
            let j = choose|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j].0 <= o < rs@[j].1;
            assert(rev_range(*img, ms@, *pol, rs@[j].0 as int, rs@[j].1 as int));
        }
    }
    true
}

} // verus!
