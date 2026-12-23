//! The judgement (docs/design/ct-asm.md §6.2, CTASM-R7): `cert_ok` holds when the certificate covers the root's seed
//! at its entry and every entry's instruction meets the control, memory and variable-time rules (`judge_post::post`)
//! with each successor state below some entry at its pc. A pc may carry several entries (a callee reached from two
//! call sites carries one per return address). `check_cert` decides it. The judgement task proves `theorem_cert_ct`:
//! `cert_ok(img, sym, seed, cert) ==> ct_asm(img, sym, seed, cert.depth)` (no bodiless proof fn is declared before
//! the proof exists).
//!
//! Entry assumption (ruling 1, 2026-12-13): DF is clear at a root's entry. The machine model has no DF and runs every
//! `rep` forwards; no instruction of the subset sets DF (no STD), and rustc keeps the SysV ABI, which requires DF clear
//! on entry and return (psABI §3.2.1), under the guarantee's own premise that rustc is correct.
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, mem_byte};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::seed::{ArgView, Loc, ViewLen};
use crate::seed::Seed;
#[cfg(verus_keep_ghost)]
use crate::rel::{rel_none, rel_post, with_rel, NumRelS};
#[cfg(verus_keep_ghost)]
use crate::seed::user_top;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

// ---- the code at an image offset ----

/// The byte at image offset `o` if it is the same at every load base and every entry: inside a segment, not writable
/// once loaded, and under no relocation.
pub open spec fn code_byte(img: Image, o: int) -> Option<u8> {
    if covers(img, 0, o) && !crate::elf::img_w(img, 0, o) && forall|k: int| 0 <= k < img.rels@.len() ==> !(#[trigger] img.rels@[k].off as int <= o
        && o < img.rels@[k].off as int + 8) {
        Some(mem_byte(img, 0, o, 0)->Some_0)
    } else {
        None
    }
}

pub open spec fn code_at(img: Image, pc: u64, n: nat) -> Option<Seq<u8>> {
    if forall|k: int| 0 <= k < n ==> #[trigger] code_byte(img, pc + k) is Some {
        Some(Seq::new(n, |k: int| code_byte(img, pc + k)->Some_0))
    } else {
        None
    }
}

/// The instruction at image offset `pc` and its length (`sem::decoded` at base 0; `decode::lemma_unambiguous` makes
/// it unique, and at base `b` the run decodes it with its direct targets moved by `b`).
pub open spec fn insn_at(img: Image, pc: u64) -> Option<(Instr, nat)> {
    if exists|i: Instr, n: nat| 1 <= n <= MAX_LEN && code_at(img, pc, n) is Some && #[trigger] encodes(i, pc, code_at(img, pc, n)->Some_0) {
        Some(choose|p: (Instr, nat)| 1 <= p.1 <= MAX_LEN && code_at(img, pc, p.1) is Some && encodes(p.0, pc, code_at(img, pc, p.1)->Some_0))
    } else {
        None
    }
}

// ---- the seed ----

/// View `k`'s pointer at entry: public, offset 0.
pub open spec fn view_ptr(k: int) -> AbsVal { ptr_at(Region::View(k as u64), 0) }

/// View `k`'s length at entry: public, `len_k + 0` (DOM-LEN).
pub open spec fn view_len(k: int, z: u64) -> AbsVal {
    if z == 1 { ptr_at(Region::Len(k as u64), 0) } else { num(0, Range { lo: 0, hi: (two64() - 1) as i128, lt: Some((Sym::ViewLen(k as u64), 1)) }) }
}

/// View `k`'s length range at entry: a fixed size, or `[0, user_top]` (a non-empty view ends below `user_top`).
pub open spec fn seed_len(v: ArgView) -> (i128, i128) {
    match v.len { ViewLen::Fixed(n) => (n as i128, n as i128), ViewLen::At(_, _) => (0i128, user_top() as i128) }
}

/// The root's return address at `[rsp]`.
pub open spec fn ret_addr() -> AbsVal { AbsVal { sec: 0, kind: Kind::RetAddr(0), range: rng(0, 0, None) } }

/// Registers with the first `n` public scalars' low bytes public: everything secret but `rsp` (stack offset 0).
pub open spec fn seed_regs_pub(pb: Seq<(Loc, u8)>, n: nat) -> Seq<AbsVal>
    decreases n,
{
    if n == 0 {
        Seq::new(16, |r: int| if r == 4 { ptr_at(Region::Stack, 0) } else { top8() })
    } else {
        let g = seed_regs_pub(pb, (n - 1) as nat);
        match pb[n - 1] {
            (Loc::Reg(r), b) => g.update(gpr_index(r) as int, AbsVal { sec: g[gpr_index(r) as int].sec & !low8(b as nat), ..g[gpr_index(r) as int] }),
            _ => g,
        }
    }
}

/// Then the first `n` views' pointer and length registers.
pub open spec fn seed_regs(seed: Seed, n: nat) -> Seq<AbsVal>
    decreases n,
{
    if n == 0 {
        seed_regs_pub(seed.pub_bytes@, seed.pub_bytes@.len())
    } else {
        let g = seed_regs(seed, (n - 1) as nat);
        let k = n - 1;
        let v = seed.views@[k];
        let g1 = match v.ptr { Loc::Reg(r) => g.update(gpr_index(r) as int, view_ptr(k)), _ => g };
        match v.len { ViewLen::At(Loc::Reg(r), z) => g1.update(gpr_index(r) as int, view_len(k, z)), _ => g1 }
    }
}

/// A stack slot or claim nothing reads: below every region.
pub open spec fn no_slot() -> (i128, AbsVal) { (i128_min() as i128, top8()) }

/// The views' pointers and lengths passed on the stack, then the return address (last, so it is the slot at 0).
pub open spec fn seed_slots(vs: Seq<ArgView>) -> Seq<(i128, AbsVal)> {
    Seq::new(2 * vs.len(), |j: int| {
        let k = j / 2;
        if j % 2 == 0 {
            match vs[k].ptr { Loc::Stack(o) => (o as i128, view_ptr(k)), _ => no_slot() }
        } else {
            match vs[k].len { ViewLen::At(Loc::Stack(o), z) => (o as i128, view_len(k, z)), _ => no_slot() }
        }
    }).push((0, ret_addr()))
}

/// The public stack bytes at entry: public scalars' low bytes, the views' pointer and length words, the return
/// address.
pub open spec fn seed_stack(seed: Seed) -> Seq<(i128, i128, bool)> {
    let pb = seed.pub_bytes@;
    let vs = seed.views@;
    Seq::new(pb.len(), |k: int| match pb[k] {
        (Loc::Stack(o), b) => (o as i128, (o + if b < 8 { b as int } else { 8 }) as i128, false),
        _ => (0, 0, true),
    }) + Seq::new(2 * vs.len(), |j: int| match (j % 2 == 0, vs[j / 2].ptr, vs[j / 2].len) {
        (true, Loc::Stack(o), _) | (false, _, ViewLen::At(Loc::Stack(o), _)) => (o as i128, (o + 8) as i128, false),
        _ => (0, 0, true),
    }) + seq![(0i128, 8i128, false)]
}

/// The abstract state at a root's entry (§7): what `seed` declares public is public with its kind (views' pointers
/// and lengths, scalars' low bytes, public views' bytes), `rsp` is stack offset 0 holding the return address, every
/// flag undefined, everything else secret. Each fact holds of any `Seed` on its own (`seed::pub_eq`, `entry_ok`), so
/// later views override earlier ones soundly; for a seed `seed_core::seed_is` gives, `seed_wf` (distinct pointer words,
/// no length word a pointer, no location `rsp`) makes the order immaterial.
pub open spec fn seed_state(seed: Seed) -> AbsSt {
    let vs = seed.views@;
    AbsSt {
        gpr: seed_regs(seed, vs.len()),
        flags: Seq::new(6, |k: int| FlagT::Undef),
        xmm: Seq::new(16, |k: int| 0xffffu16),
        mem: seq![RegT { region: Region::Stack, ivs: seed_stack(seed) }] + Seq::new(vs.len(), |k: int| RegT {
            region: Region::View(k as u64),
            ivs: if vs[k].secret { seq![] } else { seq![(0i128, i128_max() as i128, false)] },
        }),
        stk: seed_slots(vs),
        cmp: None,
        depth: 0,
        lens: Seq::new(vs.len(), |k: int| seed_len(vs[k])),
        rel: rel_none(),
    }
}

// ---- the certificate ----

pub open spec fn env(img: Image, seed: Seed, d: nat) -> Env { Env { img, seed, depth: d } }

/// Some entry at `pc` is above `s` with the facts `r` (`le_cert`: a fact may be one combination of two of `r`'s,
/// §15.3).
pub open spec fn covered(at: Seq<(u64, AbsState)>, pc: u64, s: AbsSt, r: NumRelS) -> bool {
    exists|k: int| 0 <= k < at.len() && #[trigger] at[k].0 == pc && le_cert(s, r, at[k].1@)
}

/// Successor `j` of `post` as the certificate checks it: its facts are those `rel::rel_post` gives from `a`'s.
pub open spec fn succ_at(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, succ: Seq<(u64, AbsSt)>, j: int) -> AbsSt {
    with_rel(succ[j].1, rel_post(e, i, pc, n, a, j, succ[j].1))
}

/// Entry `k`'s instruction decodes, meets the rules, and each successor is covered.
pub open spec fn ok_at(e: Env, at: Seq<(u64, AbsState)>, k: int) -> bool {
    match insn_at(e.img, at[k].0) {
        None => false,
        Some((i, n)) => match post(e, i, at[k].0, n, at[k].1@) {
            None => false,
            Some(succ) => forall|j: int| 0 <= j < succ.len() ==> covered(at, #[trigger] succ[j].0, succ[j].1,
                rel_post(e, i, at[k].0, n, at[k].1@, j, succ[j].1)),
        },
    }
}

/// §6.2: the seed is below an entry at the root's symbol value `sym`, and every entry is `ok_at`; with a gdom part
/// (§16.7 cutover), that part's own cover (`gdom_cert::gcert_ok`) instead.
pub open spec fn cert_ok(img: Image, sym: u64, seed: Seed, cert: Cert) -> bool {
    let e = env(img, seed, cert.depth as nat);
    let at = cert.at@;
    &&& cert.g@.len() == 0 ==> covered(at, sym, seed_state(seed), rel_none())
    &&& cert.g@.len() == 0 ==> forall|k: int| 0 <= k < at.len() ==> #[trigger] ok_at(e, at, k)
    &&& crate::gdom_cert::gcert_ok(img, sym, seed, cert)
}

/// Why entry `k` fails, for the report (`ok` if it does not).
pub open spec fn reject_reason(img: Image, seed: Seed, cert: Cert, k: int) -> Seq<u8> {
    let e = env(img, seed, cert.depth as nat);
    let at = cert.at@;
    if k < 0 || k >= at.len() {
        b"no such entry"@
    } else {
        match insn_at(img, at[k].0) {
            None => b"undecodable"@,
            Some((i, n)) => match post(e, i, at[k].0, n, at[k].1@) {
                None => b"rule"@,
                Some(succ) => if ok_at(e, at, k) { b"ok"@ } else { b"uncovered successor"@ },
            },
        }
    }
}

/// Validate `cert` for the root at `sym`.
pub fn check_cert(img: &Image, sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> cert_ok(*img, sym, *seed, *cert),
{
    hide(ok_at);
    if cert.g.len() == 0 {
        let s0 = crate::infer_call::seed_state_x(seed);
        if !crate::judge_x::covered_x(&cert.at, sym, &s0, &s0.rel) { return false; }
        let mut k = 0;
        while k < cert.at.len()
            invariant k <= cert.at@.len(), forall|j: int| 0 <= j < k ==> #[trigger] ok_at(env(*img, *seed, cert.depth as nat), cert.at@, j),
            decreases cert.at.len() - k,
        {
            if !crate::judge_x::ok_at_x(img, seed, cert.depth, &cert.at, k) { return false; }
            k += 1;
        }
    }
    crate::gdom_cert::gcert_x(img, sym, seed, cert)
}

} // verus!
