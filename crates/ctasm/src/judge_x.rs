//! `judge::check_cert`'s exec parts: the instruction at a pc (`insn_at`), `covered` and `ok_at`. Each is sound
//! one way (`true` implies the spec); a certificate is looked up by pc with a binary search, so one that is not sorted
//! by pc (`infer`'s order) may be rejected, never wrongly accepted.
use crate::decode::{decode, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, lemma_unambiguous};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, mem_byte, seg_hit, seg_idx};
use crate::infer::lower_bound;
use crate::infer_call::wf_x;
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::*;
#[cfg(verus_keep_ghost)]
use crate::post_x::succ_v;
use crate::post_x::{post_x, ranges_ok_x};
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::le_cert;
use crate::taint_ops::le_base_x;
use crate::rel::NumRel;
use crate::rel_x::{rel_le_cert_x, rel_post_x, rel_wf_x};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_post;
use vstd::prelude::*;

verus! {

/// No relocation among the first `n` patches image offset `o`.
pub open spec fn rel_free(img: Image, o: int, n: int) -> bool {
    forall|q: int| 0 <= q < n ==> !(#[trigger] img.rels@[q].off as int <= o && o < img.rels@[q].off as int + 8)
}

/// The segment `seg_idx` picks for image offset `o` at base 0.
pub fn seg_of_x(img: &Image, o: u64) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < img.segs@.len() && seg_hit(*img, 0, k as int, o as int)
        && seg_idx(*img, 0, o as int, img.segs@.len()) == k as int,
        r is None ==> !covers(*img, 0, o as int),
{
    let mut n = img.segs.len();
    while n > 0
        invariant n <= img.segs@.len(), seg_idx(*img, 0, o as int, img.segs@.len()) == seg_idx(*img, 0, o as int, n as nat),
        decreases n,
    {
        let s = &img.segs[n - 1];
        if s.vaddr <= o && o - s.vaddr < s.memsz { return Some(n - 1); }
        n -= 1;
    }
    None
}

/// The byte the loader leaves at image offset `o` before relocation, if a segment covers it.
pub fn seg_byte_x(img: &Image, o: u64) -> (r: Option<u8>)
    ensures r matches Some(b) ==> covers(*img, 0, o as int) && mem_byte(*img, 0, o as int, 0) == Some(b),
        r is None ==> !covers(*img, 0, o as int),
{
    match seg_of_x(img, o) {
        None => None,
        Some(k) => {
            let s = &img.segs[k];
            let d = o - s.vaddr;
            Some(if d < s.data.len() as u64 { s.data[d as usize] } else { 0 })
        },
    }
}

/// `seg_byte_x` where the byte is not writable once loaded (`elf::img_w` at base 0).
fn ro_byte_x(img: &Image, o: u64) -> (r: Option<u8>)
    ensures r matches Some(b) ==> covers(*img, 0, o as int) && !crate::elf::img_w(*img, 0, o as int)
        && mem_byte(*img, 0, o as int, 0) == Some(b),
{
    match seg_of_x(img, o) {
        None => None,
        Some(k) => {
            let s = &img.segs[k];
            if s.w && !(img.relro_lo <= o && o < img.relro_hi) {
                return None;
            }
            let d = o - s.vaddr;
            Some(if d < s.data.len() as u64 { s.data[d as usize] } else { 0 })
        },
    }
}

/// How many bytes from `pc` (at most `MAX_LEN`) no relocation patches: one pass over the relocations.
fn rel_free_x(img: &Image, pc: u64) -> (lim: u64)
    ensures lim <= MAX_LEN, forall|j: int| 0 <= j < lim ==> #[trigger] rel_free(*img, pc + j, img.rels@.len() as int),
{
    let mut lim: u64 = MAX_LEN as u64;
    let mut k = 0;
    while k < img.rels.len()
        invariant k <= img.rels@.len(), lim <= MAX_LEN,
            forall|j: int| 0 <= j < lim ==> #[trigger] rel_free(*img, pc + j, k as int),
        decreases img.rels.len() - k,
    {
        let off = img.rels[k].off;
        let ghost lim0 = lim;
        if (off as u128) < pc as u128 + lim as u128 && (pc as u128) < off as u128 + 8 {
            lim = if off > pc { off - pc } else { 0 };
        }
        assert forall|j: int| 0 <= j < lim implies #[trigger] rel_free(*img, pc + j, k + 1) by {
            assert(rel_free(*img, pc + j, k as int));
            assert(j < lim0);
        }
        k += 1;
    }
    lim
}

/// The code bytes at `pc`, as many as `code_byte` gives in a row (at most `MAX_LEN`).
fn code_x(img: &Image, pc: u64) -> (r: Vec<u8>)
    ensures r@.len() <= MAX_LEN, forall|j: int| 0 <= j < r@.len() ==> #[trigger] code_byte(*img, pc + j) == Some(r@[j]),
{
    let lim = rel_free_x(img, pc);
    let mut r: Vec<u8> = Vec::new();
    let mut j: u64 = 0;
    while j < lim && j <= u64::MAX - pc
        invariant j <= lim <= MAX_LEN, r@.len() == j,
            forall|q: int| 0 <= q < lim ==> #[trigger] rel_free(*img, pc + q, img.rels@.len() as int),
            forall|q: int| 0 <= q < j ==> #[trigger] code_byte(*img, pc + q) == Some(r@[q]),
        decreases lim - j,
    {
        match ro_byte_x(img, pc + j) {
            Some(b) => {
                r.push(b);
                assert(rel_free(*img, pc + j, img.rels@.len() as int));
                assert(code_byte(*img, pc + j) == Some(b));
            },
            None => { return r; },
        }
        j += 1;
    }
    r
}

/// A run of code bytes is `code_at` for each of its prefixes.
proof fn lemma_code_prefix(img: Image, pc: u64, bs: Seq<u8>, n: nat)
    requires n <= bs.len(), forall|j: int| 0 <= j < bs.len() ==> #[trigger] code_byte(img, pc + j) == Some(bs[j]),
    ensures code_at(img, pc, n) == Some(bs.subrange(0, n as int)),
{
    assert forall|k: int| 0 <= k < n implies #[trigger] code_byte(img, pc + k) is Some by {}
    assert(Seq::new(n, |k: int| code_byte(img, pc + k)->Some_0) =~= bs.subrange(0, n as int));
}

/// An encoding of the code bytes at `pc` is `insn_at(img, pc)` (`decode::lemma_unambiguous`).
proof fn lemma_insn_at(img: Image, pc: u64, i: Instr, n: nat)
    requires 1 <= n <= MAX_LEN, code_at(img, pc, n) is Some, encodes(i, pc, code_at(img, pc, n)->Some_0),
    ensures insn_at(img, pc) == Some((i, n)),
{
    hide(encodes);
    assert(exists|i2: Instr, n2: nat| 1 <= n2 <= MAX_LEN && code_at(img, pc, n2) is Some
        && #[trigger] encodes(i2, pc, code_at(img, pc, n2)->Some_0)) by { assert(encodes(i, pc, code_at(img, pc, n)->Some_0)); }
    let q0 = (i, n);
    assert(exists|q: (Instr, nat)| 1 <= q.1 <= MAX_LEN && code_at(img, pc, q.1) is Some
        && #[trigger] encodes(q.0, pc, code_at(img, pc, q.1)->Some_0)) by { assert(encodes(q0.0, pc, code_at(img, pc, q0.1)->Some_0)); }
    let p = insn_at(img, pc)->Some_0;
    assert(1 <= p.1 <= MAX_LEN && code_at(img, pc, p.1) is Some && encodes(p.0, pc, code_at(img, pc, p.1)->Some_0));
    let c1 = code_at(img, pc, n)->Some_0;
    let c2 = code_at(img, pc, p.1)->Some_0;
    if n <= p.1 {
        assert(c1 =~= c2.subrange(0, n as int));
        lemma_unambiguous(i, p.0, pc, c1, c2);
    } else {
        assert(c2 =~= c1.subrange(0, p.1 as int));
        lemma_unambiguous(p.0, i, pc, c2, c1);
    }
}

/// The instruction at `pc` and its length, when the code bytes there decode.
pub fn insn_at_x(img: &Image, pc: u64) -> (r: Option<(Instr, usize)>)
    ensures r matches Some((i, n)) ==> insn_at(*img, pc) == Some((i, n as nat)),
{
    let c = code_x(img, pc);
    match decode(c.as_slice(), pc, 0) {
        Some((i, n)) => {
            if n == 0 { return None; }
            proof {
                lemma_code_prefix(*img, pc, c@, n as nat);
                lemma_insn_at(*img, pc, i, n as nat);
            }
            Some((i, n))
        },
        None => None,
    }
}

/// Some entry at `pc` is above `s`: the entries at `pc` from the binary search's start.
pub fn covered_x(at: &Vec<(u64, AbsState)>, pc: u64, s: &AbsState, r: &NumRel) -> (res: bool)
    ensures res ==> covered(at@, pc, s@, r@),
{
    let mut k = lower_bound(at, pc);
    while k < at.len() && at[k].0 == pc
        invariant k <= at@.len(),
        decreases at.len() - k,
    {
        if le_base_x(s, &at[k].1) && rel_le_cert_x(s, r, &at[k].1) {
            assert(at@[k as int].0 == pc && le_cert(s@, r@, at@[k as int].1@));
            return true;
        }
        k += 1;
    }
    false
}

/// Entry `k` is `ok_at`. An entry `wf_x` or `ranges_ok_x` refuses is rejected (stricter than `ok_at`, ruling COORD-CT6).
pub fn ok_at_x(img: &Image, seed: &Seed, depth: u64, at: &Vec<(u64, AbsState)>, k: usize) -> (r: bool)
    requires k < at@.len(),
    ensures r ==> ok_at(env(*img, *seed, depth as nat), at@, k as int),
{
    let pc = at[k].0;
    let a = &at[k].1;
    if !wf_x(a) || !ranges_ok_x(a) || !rel_wf_x(&a.rel) { return false; }
    let (i, n) = match insn_at_x(img, pc) { Some(p) => p, None => { return false; } };
    if n as u64 > u64::MAX - pc { return false; }
    let r = post_x(img, seed, depth, i, pc, n as u64, a);
    let succ = match &r { Some(v) => v, None => { return false; } };
    let mut j = 0;
    while j < succ.len()
        invariant j <= succ@.len(), crate::taint_ops::wf(a@), crate::post_xm::ranges_ok(a@), pc + n <= u64::MAX,
            forall|q: int| 0 <= q < j ==> #[trigger] covered(at@, succ@[q].0, succ@[q].1@,
            rel_post(env(*img, *seed, depth as nat), i, pc, n as nat, a@, q, succ@[q].1@)),
        decreases succ.len() - j,
    {
        let rp = rel_post_x(img, seed, depth, i, pc, n as u64, a, j, &succ[j].1);
        if !covered_x(at, succ[j].0, &succ[j].1, &rp) { return false; }
        j += 1;
    }
    proof {
        let sv = succ_v(r)->Some_0;
        assert forall|q: int| 0 <= q < sv.len() implies covered(at@, #[trigger] sv[q].0, sv[q].1,
            rel_post(env(*img, *seed, depth as nat), i, pc, n as nat, a@, q, sv[q].1)) by {
            assert(covered(at@, succ@[q].0, succ@[q].1@, rel_post(env(*img, *seed, depth as nat), i, pc, n as nat, a@, q, succ@[q].1@)));
        }
    }
    true
}

} // verus!
