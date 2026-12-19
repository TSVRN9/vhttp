//! The control group's step obligation (plan Task B3c): `lemma_step_ctl` proves `sound::steps_ok(e, Grp::Ctl)` for
//! PUSH, POP, CALL, JMP, Jcc, RET, UD2 and NOP, terminal calls and declassify included. Each instruction has a one-run
//! lemma (`lemma_one_*_ctl`: no fault, a successor's state describes the next state, or the root returned) and a
//! two-run lemma (`lemma_two_*_ctl`: equal events and one successor relating both, or events parting at `Declass`).
//! The operand layer is `opnd_ok`'s (`rd1`, `rd2`, `wr1`, `wr2`, `acc1`, `acc2`); the branch refinement is
//! `sound_ctl_ref`'s.
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::{cond_t, post};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_acc::{lemma_agree_rel, lemma_desc_rel, lemma_rel_ok_same};
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, user_top, wrap, Seed};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, Flags, Leak, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{cond, ea, read_opnd, wmod, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sem_ctl::{hits_slot, pop64, push64, rsp_of, target_of, with_rsp_rip};
#[cfg(verus_keep_ghost)]
use crate::sem_data::rv;
#[cfg(verus_keep_ghost)]
use crate::sound::{
    addr, agree, at_pc, flag_ok, lt_ok, at_succ, base, desc, frame_ok, lanes_eq, lemma_fetch_code, lemma_lanes_all, one_ok, opnd_ok,
    ptr_off, returned, slot_ok, steps_ok, two_ok, val_ok, acc1, acc2, rd1, rd2, wr1, wr2, Frame, Grp,
};
#[cfg(verus_keep_ghost)]
use crate::sound_ctl_ref::{lemma_refine_agree_ctl, lemma_refine_desc_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_add_val, lemma_cwrap, lemma_lt_add, lemma_wrap_add};
#[cfg(verus_keep_ghost)]
use crate::sound_wr::lemma_store_keeps;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::{ctx_of, parts_at_declass};
use vstd::prelude::*;

verus! {

// ---- what `desc` and `agree` read of a state ----

/// `t` is `s` but for `rip` and the GPRs (16 of them).
pub open spec fn but_gpr_ctl(s: MState, t: MState) -> bool {
    t.xmm == s.xmm && t.flags == s.flags && t.mem == s.mem && t.wr == s.wr && t.gpr.len() == 16
}

/// `a` with its GPR claims replaced by `g`, the rest kept: the claims of a register `t` holds (and, unless the
/// registers are unchanged, no recorded comparison) describe `t`.
pub proof fn lemma_desc_gpr_ctl(e: Env, f: Frame, a: AbsSt, g: Seq<AbsVal>, s: MState, t: MState)
    requires
        desc(e, f, a, s), but_gpr_ctl(s, t), g.len() == 16,
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] g[k], t.gpr[k]),
        a.cmp is None || t.gpr == s.gpr,
    ensures desc(e, f, AbsSt { gpr: g, ..a }, t),
{
    let a2 = AbsSt { gpr: g, ..a };
    assert(frame_ok(e, f, t));
    assert forall|j: int| 0 <= j < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[j], t) by {
        assert(slot_ok(e, f, a.stk[j], s));
        assert(read64(t, addr(f, Region::Stack, a.stk[j].0 as int)) == read64(s, addr(f, Region::Stack, a.stk[j].0 as int)));
    }
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] a2.flags[k], crate::sound::flag_at(t.flags, k)) by {
        assert(flag_ok(a.flags[k], crate::sound::flag_at(s.flags, k)));
    }
}

/// The same for two runs: the claims' public lanes agree.
#[verifier::spinoff_prover]
pub proof fn lemma_agree_gpr_ctl(e: Env, f: Frame, a: AbsSt, g: Seq<AbsVal>, s1: MState, s2: MState, t1: MState,
    t2: MState)
    requires
        agree(e, f, a, s1, s2), but_gpr_ctl(s1, t1), but_gpr_ctl(s2, t2),
        forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] g[k]).sec, t1.gpr[k], t2.gpr[k]),
    ensures agree(e, f, AbsSt { gpr: g, ..a }, t1, t2),
{
    let a2 = AbsSt { gpr: g, ..a };
    assert forall|r: Region, o: int| #[trigger] pub_at(a2, r, o) && crate::sound::in_reg(e, f, r, o)
        implies t1.mem[addr(f, r, o)] == t2.mem[addr(f, r, o)] by {
        assert(pub_at(a, r, o));
    }
    assert forall|j: int| 0 <= j < a2.stk.len() implies crate::sound::slot_eq(e, f, #[trigger] a2.stk[j], t1, t2) by {
        assert(crate::sound::slot_eq(e, f, a.stk[j], s1, s2));
        let x = addr(f, Region::Stack, a.stk[j].0 as int);
        assert(read64(t1, x) == read64(s1, x));
        assert(read64(t2, x) == read64(s2, x));
    }
    assert forall|k: int| 0 <= k < 6 implies (#[trigger] a2.flags[k]) is Pub
        ==> crate::sound::flag_at(t1.flags, k) == crate::sound::flag_at(t2.flags, k) by {
        assert(a.flags[k] == a2.flags[k]);
    }
    assert forall|k: int| 0 <= k < 16 implies crate::sound::lanes16_eq(#[trigger] a2.xmm[k], t1.xmm[k], t2.xmm[k]) by {
        assert(crate::sound::lanes16_eq(a.xmm[k], s1.xmm[k], s2.xmm[k]));
    }
}

/// What `desc` says that the step lemmas read without unfolding it.
pub proof fn lemma_desc_parts_ctl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures wf(a), s.gpr.len() == 16,
{
}

/// A described state's registers.
pub proof fn lemma_desc_vals_ctl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
{
}

pub proof fn lemma_desc_frame_ctl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures frame_ok(e, f, s),
{
}

/// A state whose GPRs are unchanged keeps `desc` (`rip` is not read).
pub proof fn lemma_desc_same_ctl(e: Env, f: Frame, a: AbsSt, s: MState, t: MState)
    requires desc(e, f, a, s), but_gpr_ctl(s, t), t.gpr == s.gpr,
    ensures desc(e, f, a, t),
{
    lemma_desc_gpr_ctl(e, f, a, a.gpr, s, t);
    assert(AbsSt { gpr: a.gpr, ..a } == a);
}

pub proof fn lemma_agree_same_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, t1: MState, t2: MState)
    requires agree(e, f, a, s1, s2), but_gpr_ctl(s1, t1), but_gpr_ctl(s2, t2), t1.gpr == s1.gpr, t2.gpr == s2.gpr,
    ensures agree(e, f, a, t1, t2),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a.gpr[k]).sec, t1.gpr[k], t2.gpr[k]) by {
        assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]));
    }
    lemma_agree_gpr_ctl(e, f, a, a.gpr, s1, s2, t1, t2);
    assert(AbsSt { gpr: a.gpr, ..a } == a);
}

/// Dropping the recorded comparison keeps `desc` and `agree`.
pub proof fn lemma_nocmp_ctl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures desc(e, f, AbsSt { cmp: None, ..a }, s),
{
    let a2 = AbsSt { cmp: None, ..a };
    assert forall|j: int| 0 <= j < a2.stk.len() implies slot_ok(e, f, #[trigger] a2.stk[j], s) by {
        assert(slot_ok(e, f, a.stk[j], s));
    }
}

pub proof fn lemma_nocmp2_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2),
    ensures agree(e, f, AbsSt { cmp: None, ..a }, s1, s2),
{
    let a2 = AbsSt { cmp: None, ..a };
    assert forall|r: Region, o: int| #[trigger] pub_at(a2, r, o) && crate::sound::in_reg(e, f, r, o)
        implies s1.mem[addr(f, r, o)] == s2.mem[addr(f, r, o)] by {
        assert(pub_at(a, r, o));
    }
    assert forall|j: int| 0 <= j < a2.stk.len() implies crate::sound::slot_eq(e, f, #[trigger] a2.stk[j], s1, s2) by {
        assert(crate::sound::slot_eq(e, f, a.stk[j], s1, s2));
    }
}

// ---- values ----

/// `rsp - 8` (`push`'s `sub_val`).
pub proof fn lemma_sub8_ctl(f: Frame, p: AbsVal, x: u64)
    requires val_ok(f, p, x),
    ensures val_ok(f, sub_val(Width::W8, p, cst(Width::W8, 8)), wrap(x - 8)),
{
    reveal(sub_range);
    let q = cst(Width::W8, 8);
    assert(q.range == Range { lo: 8, hi: 8, lt: None });
    assert(sdelta(Width::W8, q.range) == (8int, 8int));
    let v = sub_val(Width::W8, p, q);
    match p.kind {
        Kind::Ptr(r) => {
            let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
            lemma_wrap_add(base(f, r) + o, -8);
            if i128_min() <= p.range.lo - 8 {
                lemma_lt_add(f, p.range.lt, o, -8);
                assert(ptr_off(f, r, o - 8, wrap(x - 8)));
            } else {
                let o2 = if o - 8 >= i128_min() { o - 8 } else { o - 8 + 0x1_0000_0000_0000_0000int };
                crate::sound_val::lemma_wrap_m(base(f, r) + o - 8);
                assert(ptr_off(f, r, o2, wrap(x - 8)));
            }
        },
        Kind::Num => crate::sound_alu_mov_val::lemma_sub_num8_alu_mov(f, p, q, x, 8u64, v.sec),
        _ => {},
    }
}

/// `rsp + 8` (`pop`'s `add_val`).
pub proof fn lemma_add8_ctl(f: Frame, p: AbsVal, x: u64)
    requires val_ok(f, p, x),
    ensures val_ok(f, add_val(Width::W8, p, cst(Width::W8, 8)), wrap(x + 8)),
{
    assert(cst(Width::W8, 8).range == Range { lo: 8, hi: 8, lt: None });
    lemma_add_val(f, p, cst(Width::W8, 8), x, 8u64);
}

/// A public code address (`target_pc`) is `b` plus its offset.
pub proof fn lemma_target_pc_ctl(f: Frame, v: AbsVal, y: u64)
    requires target_pc(v) is Some, val_ok(f, v, y),
    ensures y == wrap(f.b + target_pc(v)->Some_0),
{
    if v.kind is Ptr {
        let o = choose|o: int| #[trigger] ptr_off(f, Region::Image, o, y) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
        assert(o == v.range.lo);
    }
}

// ---- the run context ----

/// A terminal entry point's symbol value is in `ctx_of`'s `term` at `b`.
pub proof fn lemma_term_ctl(img: Image, seed: Seed, b: u64, x: u64)
    requires is_term(img, x),
    ensures ctx_of(img, seed, b).term.dom().contains(wrap(b + x)),
        ctx_of(img, seed, b).term[wrap(b + x)] == crate::theorem::term_n(img, crate::theorem::ar_rows(seed), x, img.syms@.len()),
{
    reveal(crate::theorem::term_map);
    let k = choose|k: int| 0 <= k < img.syms@.len() && #[trigger] img.syms@[k].value == x
        && (crate::elf::v0_path(img.syms@[k].name@) matches Some(p) && crate::theorem::terminal_paths().contains(p));
    let pred = |s: crate::elf::Sym| crate::elf::v0_path(s.name@) matches Some(p) && crate::theorem::terminal_paths().contains(p);
    let at = |s: crate::elf::Sym| wrap(b as int + s.value as int);
    img.syms@.lemma_filter_contains(pred, k);
    let fs = img.syms@.filter(pred);
    let idx = choose|idx: int| 0 <= idx < fs.len() && fs[idx] == img.syms@[k];
    let ms = fs.map_values(at);
    assert(ms[idx] == wrap(b + x));
    ms.to_set_ensures();
    assert(ms.to_set().contains(ms[idx]));
    lemma_wrap_add(b + x, -(b as int));
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
    assert(wrap(wrap(b + x) as int - b as int) == x);
}

/// An element of a filtered sequence is an element of the sequence.
pub proof fn lemma_filter_in<A>(s: Seq<A>, p: spec_fn(A) -> bool, i: int)
    requires 0 <= i < s.filter(p).len(),
    ensures exists|k: int| 0 <= k < s.len() && s[k] == s.filter(p)[i],
    decreases s.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if s.len() > 0 {
        let t = s.drop_last();
        if p(s.last()) && i == t.filter(p).len() {
            assert(s[s.len() - 1] == s.filter(p)[i]);
        } else {
            lemma_filter_in(t, p, i);
            let k = choose|k: int| 0 <= k < t.len() && t[k] == t.filter(p)[i];
            assert(s[k] == s.filter(p)[i]);
        }
    }
}

/// The converse of `lemma_term_ctl`: an address `ctx_of` treats as terminal is a terminal symbol's value.
pub proof fn lemma_term_conv_ctl(img: Image, seed: Seed, b: u64, x: u64)
    requires ctx_of(img, seed, b).term.dom().contains(wrap(b + x)),
    ensures is_term(img, x),
{
    reveal(crate::theorem::term_map);
    let pred = |s: crate::elf::Sym| crate::elf::v0_path(s.name@) matches Some(p) && crate::theorem::terminal_paths().contains(p);
    let at = |s: crate::elf::Sym| wrap(b as int + s.value as int);
    let fs = img.syms@.filter(pred);
    let ms = fs.map_values(at);
    ms.to_set_ensures();
    let idx = choose|idx: int| 0 <= idx < ms.len() && ms[idx] == wrap(b + x);
    fs.filter_lemma(pred);
    img.syms@.filter_lemma(pred);
    assert(pred(fs[idx]));
    lemma_filter_in(img.syms@, pred, idx);
    let k = choose|k: int| 0 <= k < img.syms@.len() && img.syms@[k] == fs[idx];
    crate::sound_rel_ref::lemma_wrap_inj(b as int, img.syms@[k].value, x);
    assert(img.syms@[k].value == x);
}

/// A terminal call's leaked arguments agree when `post` let it through.
pub proof fn lemma_term_args_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, n: nat)
    requires agree(e, f, a, s1, s2), term_args_pub(a, n), a.gpr.len() == 16,
    ensures crate::sem::term_args(s1, n) == crate::sem::term_args(s2, n),
{
    if n > 0 { assert(lanes_eq(a.gpr[7].sec, s1.gpr[7], s2.gpr[7])); crate::sound::lemma_lanes_all(s1.gpr[7], s2.gpr[7]); }
    if n > 1 { assert(lanes_eq(a.gpr[6].sec, s1.gpr[6], s2.gpr[6])); crate::sound::lemma_lanes_all(s1.gpr[6], s2.gpr[6]); }
    if n > 2 { assert(lanes_eq(a.gpr[2].sec, s1.gpr[2], s2.gpr[2])); crate::sound::lemma_lanes_all(s1.gpr[2], s2.gpr[2]); }
    if n > 3 { assert(lanes_eq(a.gpr[1].sec, s1.gpr[1], s2.gpr[1])); crate::sound::lemma_lanes_all(s1.gpr[1], s2.gpr[1]); }
    if n > 4 { assert(lanes_eq(a.gpr[8].sec, s1.gpr[8], s2.gpr[8])); crate::sound::lemma_lanes_all(s1.gpr[8], s2.gpr[8]); }
    if n > 5 { assert(lanes_eq(a.gpr[9].sec, s1.gpr[9], s2.gpr[9])); crate::sound::lemma_lanes_all(s1.gpr[9], s2.gpr[9]); }
    assert(crate::sem::term_args(s1, n) =~= crate::sem::term_args(s2, n));
}

/// A declassify shim's symbol value is in `ctx_of`'s `declass` at `b`, with its width.
pub proof fn lemma_declass_ctl(img: Image, seed: Seed, b: u64, x: u64)
    requires crate::theorem::decl_w(img, x) is Some,
    ensures ctx_of(img, seed, b).declass.dom().contains(wrap(b + x)),
        ctx_of(img, seed, b).declass[wrap(b + x)] == crate::theorem::decl_w(img, x)->Some_0,
{
    let k = choose|k: int| #[trigger] crate::theorem::shim_at(img, k, x, crate::theorem::decl_w(img, x)->Some_0);
    let pred = |s: crate::elf::Sym| crate::elf::v0_path(s.name@) matches Some(p) && crate::theorem::is_declassify(p)
        && crate::theorem::declass_arg_w(s.name@) is Some;
    let at = |s: crate::elf::Sym| wrap(b as int + s.value as int);
    img.syms@.lemma_filter_contains(pred, k);
    let fs = img.syms@.filter(pred);
    let idx = choose|idx: int| 0 <= idx < fs.len() && fs[idx] == img.syms@[k];
    let ms = fs.map_values(at);
    assert(ms[idx] == wrap(b + x));
    ms.to_set_ensures();
    assert(ms.to_set().contains(ms[idx]));
    lemma_wrap_add(b + x, -(b as int));
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
    assert(wrap(wrap(b + x) as int - b as int) == x);
}

/// Lane `j` of `m & !wmask(w)`: `m`'s, above the low `w` lanes only.
pub proof fn lemma_bit8_nwmask(m: u8, w: Width, j: int)
    requires w != Width::W16, 0 <= j < 8,
    ensures bit8(m & !wmask(w), j) == (bit8(m, j) && j >= width_bytes(w)),
{
    let k = j as u8;
    assert(k < 8 ==> ((((m & !0x01u8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k >= 1))) by (bit_vector);
    assert(k < 8 ==> ((((m & !0x03u8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k >= 2))) by (bit_vector);
    assert(k < 8 ==> ((((m & !0x0fu8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k >= 4))) by (bit_vector);
    assert(k < 8 ==> ((((m & !0xffu8) >> k) & 1u8 == 1u8) == false)) by (bit_vector);
}

/// Declassifying the low `w` bytes: two values agreeing on them, and on the lanes `m` leaves public, agree on the
/// lanes `m & !wmask(w)` leaves public.
pub proof fn lemma_decl_lanes(m: u8, w: Width, x1: u64, x2: u64)
    requires w != Width::W16, lanes_eq(m, x1, x2), x1 as nat % wmod(w) == x2 as nat % wmod(w),
    ensures lanes_eq(m & !wmask(w), x1, x2),
{
    crate::sound_bytes::lemma_wmod_pow(w);
    let n = width_bytes(w);
    assert forall|j: int| #![trigger crate::elf::byte_of(x1 as int, j)] 0 <= j < 8 && !bit8(m & !wmask(w), j)
        implies crate::elf::byte_of(x1 as int, j) == crate::elf::byte_of(x2 as int, j) by {
        lemma_bit8_nwmask(m, w, j);
        if j < n {
            crate::sound_lane::lemma_byte_mod(x1 as int, x2 as int, n, j);
        }
    }
}

/// Two offsets `8 <= (oj - ok) mod 2^64 <= 2^64 - 8` apart are never within 7 bytes of each other at base `b`.
proof fn lemma_far_ctl(b: u64, ok: u64, oj: u64, d: int)
    requires -7 <= d <= 7, 8 <= (oj - ok) % 0x1_0000_0000_0000_0000int <= 0x1_0000_0000_0000_0000int - 8,
    ensures wrap(b + ok + d) != wrap(b + oj),
{
}

/// An 8-byte read at a RELATIVE slot `rel_alone` admits overlaps no import slot (`sem_ctl::hits_slot`).
pub proof fn lemma_no_hit_ctl(img: Image, seed: Seed, b: u64, k: int, xa: u64)
    requires 0 <= k < img.rels@.len(), rel_alone(img, k), xa == wrap(b + img.rels@[k].off),
    ensures !hits_slot(ctx_of(img, seed, b), xa),
{
    let c = ctx_of(img, seed, b);
    if hits_slot(c, xa) {
        let d = choose|d: int| -7 <= d <= 7 && c.import_slots.contains(#[trigger] crate::sem_core::wrap(xa as int + d));
        lemma_cwrap(xa + d);
        let pred = |r: crate::elf::Rel| r.kind is GlobDat || r.kind is JumpSlot;
        let at = |r: crate::elf::Rel| wrap(b as int + r.off as int);
        let fs = img.rels@.filter(pred);
        let ms = fs.map_values(at);
        ms.to_set_ensures();
        assert(ms.contains(wrap(xa + d)));
        let idx = choose|idx: int| 0 <= idx < ms.len() && ms[idx] == wrap(xa + d);
        img.rels@.lemma_filter_len(pred);
        img.rels@.lemma_filter_pred(pred, idx);
        let r = fs[idx];
        assert(fs.contains(r));
        img.rels@.lemma_filter_contains_rev(pred, r);
        let j = choose|j: int| 0 <= j < img.rels@.len() && img.rels@[j] == r;
        assert(j != k);
        assert(8 <= ((img.rels@[j].off as int - img.rels@[k].off as int) % 0x1_0000_0000_0000_0000)
            <= 0x1_0000_0000_0000_0000 - 8);
        lemma_wrap_add(b + img.rels@[k].off, d);
        lemma_far_ctl(b, img.rels@[k].off, img.rels@[j].off, d);
    }
}

// ---- transfer targets ----

pub open spec fn tpc_ctl(e: Env, a: AbsSt, t: Target, next: u64) -> Option<u64> {
    match t { Target::Direct(x) => Some(x), Target::Ind(o) => ind_target(e, a, o, next) }
}

/// A target as the run decodes it at base `b` (`sound::moved`).
pub open spec fn mt_ctl(t: Target, b: u64) -> Target {
    match t { Target::Direct(x) => Target::Direct(wrap(b + x)), _ => t }
}

/// The run reads the target `post` names, and an indirect one is its data operand.
pub proof fn lemma_tgt1_ctl(e: Env, f: Frame, a: AbsSt, s: MState, t: Target, next: u64)
    requires opnd_ok(e), desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + next), tpc_ctl(e, a, t, next) is Some,
    ensures
        target_of(ctx_of(e.img, e.seed, f.b), mt_ctl(t, f.b), s) matches Some((y, _)) && y == wrap(f.b + tpc_ctl(e, a, t, next)->Some_0),
        t matches Target::Ind(o) ==> rv(s, o, Width::W8) == wrap(f.b + tpc_ctl(e, a, t, next)->Some_0),
{
    match t {
        Target::Direct(x) => {},
        Target::Ind(o) => match o {
            Opnd::Reg(r) => {
                lemma_gpr_of(r);
                let k = gpr_index(r) as int;
                assert(val_ok(f, a.gpr[k], s.gpr[k]));
                lemma_target_pc_ctl(f, gpr(a, r), s.gpr[k]);
            },
            Opnd::Mem(m) => lemma_tgt1_mem_ctl(e, f, a, s, m, next),
            _ => {},
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tgt1_mem_ctl(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, next: u64)
    requires opnd_ok(e), desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + next), ind_target(e, a, Opnd::Mem(m), next) is Some,
    ensures
        target_of(ctx_of(e.img, e.seed, f.b), Target::Ind(Opnd::Mem(m)), s) matches Some((y, _))
            && y == wrap(f.b + ind_target(e, a, Opnd::Mem(m), next)->Some_0),
        rv(s, Opnd::Mem(m), Width::W8) == wrap(f.b + ind_target(e, a, Opnd::Mem(m), next)->Some_0),
{
    let img = e.img;
    let (r, rg) = acc(e, a, m, next, 8, false)->Some_0;
    let lo = rg.lo as int;
    let ad = rel_slot(img, lo)->Some_0;
    assert(acc1(e, f, a, s, m, next, 8, false));
    assert(rd1(e, f, a, s, Opnd::Mem(m), Width::W8, next));
    let xa = ea(s, m, wrap(f.b + next));
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, xa) && rg.lo <= o <= rg.hi
        && forall|j: int| 0 <= j < 8 ==> #[trigger] crate::sound::in_reg(e, f, r, o + j);
    assert(o == lo);
    let k = choose|k: int| 0 <= k < img.rels@.len() && #[trigger] img.rels@[k].off == lo && rel_alone(img, k);
    lemma_no_hit_ctl(img, e.seed, f.b, k, xa);
    let v = load(e, a, r, rg, Width::W8);
    assert(v == ptr_at(Region::Image, ad as int));
    let y = read_opnd(s, Opnd::Mem(m), Width::W8, s.rip)->Some_0.0;
    let o2 = choose|o2: int| #[trigger] ptr_off(f, Region::Image, o2, y) && v.range.lo <= o2 <= v.range.hi && lt_ok(f, v.range.lt, o2);
    assert(o2 == ad);
}

/// Two runs read the same target with the same events.
pub proof fn lemma_tgt2_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, t: Target, next: u64)
    requires opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), s1.rip == wrap(f.b + next),
        s2.rip == s1.rip, tpc_ctl(e, a, t, next) is Some, rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
    ensures
        target_of(ctx_of(e.img, e.seed, f.b), mt_ctl(t, f.b), s1) matches Some((y1, l1))
            && target_of(ctx_of(e.img, e.seed, f.b), mt_ctl(t, f.b), s2) matches Some((y2, l2)) && y1 == y2 && l1 == l2,
        t matches Target::Ind(o) ==> rv(s1, o, Width::W8) == rv(s2, o, Width::W8),
{
    lemma_tgt1_ctl(e, f, a, s1, t, next);
    lemma_tgt1_ctl(e, f, a, s2, t, next);
    if let Target::Ind(Opnd::Mem(m)) = t {
        assert(rd2(e, f, a, s1, s2, Opnd::Mem(m), Width::W8, next));
    }
}

// ---- push and pop ----

/// A write keeps the registers and the recorded comparison (`store` touches memory claims and slots only).
pub proof fn lemma_wr_keeps_ctl(e: Env, a: AbsSt, o: Opnd, w: Width, v: AbsVal, next: u64)
    requires o is Mem, wr(e, a, o, w, v, next) is Some,
    ensures wr(e, a, o, w, v, next)->Some_0.gpr == a.gpr, wr(e, a, o, w, v, next)->Some_0.cmp == a.cmp,
{
    if let Opnd::Mem(m) = o {
        let (r, rg) = acc(e, a, m, next, width_bytes(w), true)->Some_0;
        lemma_store_keeps(a, r, rg, width_bytes(w), |j: int| bit8(v.sec, j), v, w == Width::W8);
    }
}

/// `push`'s abstract state describes `push64`'s.
#[verifier::spinoff_prover]
pub proof fn lemma_push1_ctl(e: Env, f: Frame, a: AbsSt, s: MState, v: AbsVal, y: u64, next: u64)
    requires opnd_ok(e), desc(e, f, a, s), a.cmp is None, val_ok(f, v, y), s.rip == wrap(f.b + next),
        push(e, a, v, next) is Some, rel_ok(e, f, a, s),
    ensures
        push64(s, y) matches Some((p, l)) && desc(e, f, push(e, a, v, next)->Some_0, p) && p.rip == s.rip
            && l == seq![Leak::Wr(wrap(s.gpr[4] - 8), 8)],
{
    let m = at_rsp(-8i64);
    let a1 = wr(e, a, m, Width::W8, v, next)->Some_0;
    assert(wr1(e, f, a, s, m, Width::W8, v, y, next));
    let ra = wrap(s.gpr[4] - 8);
    assert(ea(s, at_rsp(-8i64)->Mem_0, s.rip) == ra);
    let u = write_opnd(s, m, Width::W8, y, s.rip)->Some_0.0;
    lemma_wr_keeps_ctl(e, a, m, Width::W8, v, next);
    assert(a1.gpr == a.gpr && a1.cmp is None);
    let p = push64(s, y)->Some_0.0;
    let sv = sub_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8));
    assert(val_ok(f, a.gpr[4], s.gpr[4]));
    lemma_sub8_ctl(f, a.gpr[4], s.gpr[4]);
    let g = a1.gpr.update(4, sv);
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] g[k], p.gpr[k]) by {
        if k != 4 { assert(val_ok(f, a1.gpr[k], u.gpr[k])); }
    }
    lemma_desc_gpr_ctl(e, f, a1, g, u, p);
}

/// Two runs' pushes of values with equal public lanes leak the same and stay related.
#[verifier::spinoff_prover]
pub proof fn lemma_push2_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, v: AbsVal, y1: u64, y2: u64, next: u64)
    requires opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        val_ok(f, v, y1), val_ok(f, v, y2), lanes_eq(v.sec, y1, y2), s1.rip == wrap(f.b + next), s2.rip == s1.rip,
        push(e, a, v, next) is Some, gpr(a, Gpr::Rsp).sec == 0, rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
    ensures
        push64(s1, y1) matches Some((p1, l1)) && push64(s2, y2) matches Some((p2, l2)) && l1 == l2
            && agree(e, f, push(e, a, v, next)->Some_0, p1, p2),
{
    lemma_push1_ctl(e, f, a, s1, v, y1, next);
    lemma_push1_ctl(e, f, a, s2, v, y2, next);
    let m = at_rsp(-8i64);
    let a1 = wr(e, a, m, Width::W8, v, next)->Some_0;
    assert(wr2(e, f, a, s1, s2, m, Width::W8, v, y1, y2, next));
    assert(lanes_eq(a.gpr[4].sec, s1.gpr[4], s2.gpr[4]));
    lemma_lanes_all(s1.gpr[4], s2.gpr[4]);
    lemma_wr_keeps_ctl(e, a, m, Width::W8, v, next);
    let u1 = write_opnd(s1, m, Width::W8, y1, s1.rip)->Some_0.0;
    let u2 = write_opnd(s2, m, Width::W8, y2, s2.rip)->Some_0.0;
    let p1 = push64(s1, y1)->Some_0.0;
    let p2 = push64(s2, y2)->Some_0.0;
    let sv = sub_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8));
    let g = a1.gpr.update(4, sv);
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] g[k]).sec, p1.gpr[k], p2.gpr[k]) by {
        if k != 4 { assert(lanes_eq(a1.gpr[k].sec, u1.gpr[k], u2.gpr[k])); }
    }
    lemma_agree_gpr_ctl(e, f, a1, g, u1, u2, p1, p2);
}

/// `pop`'s value describes `pop64`'s and its state the state after.
#[verifier::spinoff_prover]
pub proof fn lemma_pop1_ctl(e: Env, f: Frame, a: AbsSt, s: MState, next: u64)
    requires opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + next), pop(e, a, next) is Some,
        rel_ok(e, f, a, s),
    ensures
        pop64(s) matches Some((y, q, l)) && val_ok(f, pop(e, a, next)->Some_0.0, y)
            && desc(e, f, pop(e, a, next)->Some_0.1, q) && q.rip == s.rip && l == seq![Leak::Rd(s.gpr[4], 8)],
{
    hide(desc);
    lemma_desc_parts_ctl(e, f, a, s);
    lemma_desc_vals_ctl(e, f, a, s);
    let m = at_rsp(0i64);
    assert(rd1(e, f, a, s, m, Width::W8, next));
    assert(ea(s, at_rsp(0i64)->Mem_0, s.rip) == s.gpr[4]);
    let q = pop64(s)->Some_0.1;
    let av = add_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8));
    assert(val_ok(f, a.gpr[4], s.gpr[4]));
    lemma_add8_ctl(f, a.gpr[4], s.gpr[4]);
    let g = a.gpr.update(4, av);
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] g[k], q.gpr[k]) by {
        if k != 4 { assert(val_ok(f, a.gpr[k], s.gpr[k])); }
    }
    lemma_desc_gpr_ctl(e, f, a, g, s, q);
    lemma_desc_rel(e, f, AbsSt { gpr: g, ..a }, crate::rel::rel_none(), q);
}

#[verifier::spinoff_prover]
pub proof fn lemma_pop2_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, next: u64)
    requires opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + next), s2.rip == s1.rip, pop(e, a, next) is Some, gpr(a, Gpr::Rsp).sec == 0,
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
    ensures
        pop64(s1) matches Some((y1, q1, l1)) && pop64(s2) matches Some((y2, q2, l2)) && l1 == l2
            && lanes_eq(pop(e, a, next)->Some_0.0.sec, y1, y2) && agree(e, f, pop(e, a, next)->Some_0.1, q1, q2),
{
    hide(desc);
    hide(crate::sound::cmp_ok);
    lemma_desc_parts_ctl(e, f, a, s1);
    lemma_desc_parts_ctl(e, f, a, s2);
    let m = at_rsp(0i64);
    assert(rd2(e, f, a, s1, s2, m, Width::W8, next));
    assert(ea(s1, at_rsp(0i64)->Mem_0, s1.rip) == s1.gpr[4]);
    assert(ea(s2, at_rsp(0i64)->Mem_0, s2.rip) == s2.gpr[4]);
    assert(lanes_eq(a.gpr[4].sec, s1.gpr[4], s2.gpr[4]));
    lemma_lanes_all(s1.gpr[4], s2.gpr[4]);
    assert(pop64(s1) is Some && pop64(s2) is Some);
    lemma_pop2_agree_ctl(e, f, a, s1, s2);
    lemma_agree_rel(e, f, set_gpr(a, Gpr::Rsp, add_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8))),
        crate::rel::rel_none(), pop64(s1)->Some_0.1, pop64(s2)->Some_0.1);
}

/// `lemma_pop2_ctl`'s tail: equal `rsp`s pop to states that agree on `a` with `rsp` moved up by 8.
#[verifier::spinoff_prover]
pub proof fn lemma_pop2_agree_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2), s1.gpr[4] == s2.gpr[4], pop64(s1) is Some, pop64(s2) is Some,
        s1.gpr.len() == 16, s2.gpr.len() == 16, a.gpr.len() == 16,
    ensures
        agree(e, f, set_gpr(a, Gpr::Rsp, add_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8))),
            pop64(s1)->Some_0.1, pop64(s2)->Some_0.1),
{
    let q1 = pop64(s1)->Some_0.1;
    let q2 = pop64(s2)->Some_0.1;
    let g = a.gpr.update(4, add_val(Width::W8, gpr(a, Gpr::Rsp), cst(Width::W8, 8)));
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] g[k]).sec, q1.gpr[k], q2.gpr[k]) by {
        if k != 4 { assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k])); }
    }
    lemma_agree_gpr_ctl(e, f, a, g, s1, s2, q1, q2);
}

// ---- the step ----

/// `step`'s state after the fetch: `rip` at the next instruction.
pub open spec fn s1_ctl(s: MState, n: nat) -> MState {
    MState { rip: ((s.rip + n) % 0x1_0000_0000_0000_0000) as u64, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: s.mem,
        wr: s.wr }
}

/// One run at a certified `pc` of the group.
pub open spec fn pre1_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>) -> bool {
    pre0_ctl(e, f, pc, a, s, i, n, succ) && rel_ok(e, f, a, s)
}

/// `pre1_ctl` without the relational facts (what the gdom edge lemmas have, `gdom_sound::gctx`).
pub open spec fn pre0_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>) -> bool {
    insn_at(e.img, pc) == Some((i, n)) && post(e, i, pc, n, a) == Some(succ) && at_pc(e, f, pc, s) && desc(e, f, a, s)
}

/// `one_ok`'s conclusion.
pub open spec fn ok1_ctl(e: Env, f: Frame, succ: Seq<(u64, AbsSt)>, o: StepOut) -> bool {
    match o {
        StepOut::Fault => false,
        StepOut::Halt(_) => true,
        StepOut::Next(t, _) => returned(f, t) || exists|j: int| #[trigger] at_succ(e, f, succ, j, t),
    }
}

/// `two_ok`'s conclusion.
pub open spec fn ok2_ctl(e: Env, f: Frame, succ: Seq<(u64, AbsSt)>, o1: StepOut, o2: StepOut) -> bool {
    match (o1, o2) {
        (StepOut::Halt(l1), StepOut::Halt(l2)) => l1 == l2,
        (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) => parts_at_declass(l1, l2) || (l1 == l2 && (
            (returned(f, t1) && returned(f, t2))
            || exists|j: int| #[trigger] at_succ(e, f, succ, j, t1) && at_succ(e, f, succ, j, t2) && agree(e, f, succ[j].1, t1, t2))),
        _ => false,
    }
}

/// What a certified `pc` gives: the decoding, the next offset without wrap, `rip` there after the fetch, and the
/// state after the fetch still described.
#[verifier::spinoff_prover]
pub proof fn lemma_pre0_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>)
    requires pre0_ctl(e, f, pc, a, s, i, n, succ),
    ensures
        decoded(s) == Some((crate::sound::moved(i, f.b), n)),
        s.rip as int == f.b + pc, ((pc + n) as u64) as int == pc + n, f.b + pc + n <= user_top(),
        s1_ctl(s, n).rip == wrap(f.b + ((pc + n) as u64)),
        desc(e, f, a, s1_ctl(s, n)),
        wf(a), gpr(a, Gpr::Rsp).sec == 0, s.gpr.len() == 16,
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(crate::judge_post::post_data);
    hide(crate::judge_post::vt_ok);
    lemma_desc_parts_ctl(e, f, a, s);
    lemma_desc_frame_ctl(e, f, a, s);
    let img = e.img;
    let (wi, wn) = choose|i: Instr, n: nat| 1 <= n <= crate::decode::MAX_LEN && crate::judge::code_at(img, pc, n) is Some
        && #[trigger] crate::decode::encodes(i, pc, crate::judge::code_at(img, pc, n)->Some_0);
    let w = (wi, wn);
    assert(1 <= w.1 <= crate::decode::MAX_LEN && crate::judge::code_at(img, pc, w.1) is Some
        && crate::decode::encodes(w.0, pc, crate::judge::code_at(img, pc, w.1)->Some_0));
    assert(crate::judge::code_at(e.img, pc, n) is Some);
    lemma_fetch_code(e, f, pc, n, s);
    lemma_desc_same_ctl(e, f, a, s, s1_ctl(s, n));
}

/// `lemma_pre0_ctl` with the relational facts after the fetch.
#[verifier::spinoff_prover]
pub proof fn lemma_pre_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>)
    requires pre1_ctl(e, f, pc, a, s, i, n, succ),
    ensures
        decoded(s) == Some((crate::sound::moved(i, f.b), n)),
        s.rip as int == f.b + pc, ((pc + n) as u64) as int == pc + n, f.b + pc + n <= user_top(),
        s1_ctl(s, n).rip == wrap(f.b + ((pc + n) as u64)),
        desc(e, f, a, s1_ctl(s, n)),
        wf(a), gpr(a, Gpr::Rsp).sec == 0, s.gpr.len() == 16,
        rel_ok(e, f, a, s1_ctl(s, n)), rel_ok(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s, n)),
{
    lemma_pre0_ctl(e, f, pc, a, s, i, n, succ);
    lemma_rel_ok_same(e, f, a, a, s, s1_ctl(s, n));
    lemma_rel_ok_same(e, f, a, AbsSt { cmp: None, ..a }, s, s1_ctl(s, n));
}

/// `[Pc(r), Declass(d1), ..]` and `[Pc(r), Declass(d2), ..]` part at index 1.
pub proof fn lemma_parts_ctl(r: u64, d1: u64, d2: u64, v1: Seq<Leak>, v2: Seq<Leak>, x1: Seq<Leak>, x2: Seq<Leak>)
    requires d1 != d2,
    ensures parts_at_declass(seq![Leak::Pc(r)] + seq![Leak::Declass(d1)] + v1 + x1,
        seq![Leak::Pc(r)] + seq![Leak::Declass(d2)] + v2 + x2),
{
    let l1 = seq![Leak::Pc(r)] + seq![Leak::Declass(d1)] + v1 + x1;
    let l2 = seq![Leak::Pc(r)] + seq![Leak::Declass(d2)] + v2 + x2;
    assert(l1[1] == Leak::Declass(d1));
    assert(l2[1] == Leak::Declass(d2));
    assert(l1.subrange(0, 1) =~= l2.subrange(0, 1));
    assert(l1[1] is Declass && l2[1] is Declass && l1[1] != l2[1]);
}

// ---- NOP, JMP ----

proof fn lemma_one_nop_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, n: nat, succ: Seq<(u64, AbsSt)>)
    requires pre1_ctl(e, f, pc, a, s, Instr::Nop, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Nop, n, succ);
    reveal(post_ctl);
    assert(at_succ(e, f, succ, 0, s1_ctl(s, n)));
}

proof fn lemma_two_nop_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, n: nat, succ: Seq<(u64, AbsSt)>)
    requires pre1_ctl(e, f, pc, a, s1, Instr::Nop, n, succ), pre1_ctl(e, f, pc, a, s2, Instr::Nop, n, succ),
        agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Nop, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Nop, n, succ);
    reveal(post_ctl);
    lemma_agree_same_ctl(e, f, a, s1, s2, s1_ctl(s1, n), s1_ctl(s2, n));
    assert(at_succ(e, f, succ, 0, s1_ctl(s1, n)) && at_succ(e, f, succ, 0, s1_ctl(s2, n)));
}

proof fn lemma_one_jmp_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, t: Target, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s, Instr::Jmp { t }, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Jmp { t }, n, succ);
    reveal(post_ctl);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    lemma_tgt1_ctl(e, f, a, u, t, next);
    assert(crate::sound::moved(Instr::Jmp { t }, f.b) == Instr::Jmp { t: mt_ctl(t, f.b) });
    let y = target_of(ctx_of(e.img, e.seed, f.b), mt_ctl(t, f.b), u)->Some_0.0;
    let w = with_rsp_rip(u, rsp_of(u), y);
    assert(w.gpr =~= u.gpr);
    lemma_desc_same_ctl(e, f, a, u, w);
    assert(at_succ(e, f, succ, 0, w));
}

#[verifier::spinoff_prover]
proof fn lemma_two_jmp_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, t: Target, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Jmp { t }, n, succ),
        pre1_ctl(e, f, pc, a, s2, Instr::Jmp { t }, n, succ), agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Jmp { t }, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Jmp { t }, n, succ);
    reveal(post_ctl);
    let next = (pc + n) as u64;
    let c = ctx_of(e.img, e.seed, f.b);
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    lemma_agree_same_ctl(e, f, a, s1, s2, u1, u2);
    lemma_tgt2_ctl(e, f, a, u1, u2, t, next);
    lemma_tgt1_ctl(e, f, a, u1, t, next);
    let mi = Instr::Jmp { t: mt_ctl(t, f.b) };
    assert(crate::sound::moved(Instr::Jmp { t }, f.b) == mi);
    assert(crate::sem::data_operands(mi, u1) == crate::sem::data_operands(mi, u2));
    let y = target_of(c, mt_ctl(t, f.b), u1)->Some_0.0;
    let (w1, w2) = (with_rsp_rip(u1, rsp_of(u1), y), with_rsp_rip(u2, rsp_of(u2), y));
    assert(w1.gpr =~= u1.gpr && w2.gpr =~= u2.gpr);
    lemma_desc_same_ctl(e, f, a, u1, w1);
    lemma_desc_same_ctl(e, f, a, u2, w2);
    lemma_agree_same_ctl(e, f, a, u1, u2, w1, w2);
    assert(at_succ(e, f, succ, 0, w1) && at_succ(e, f, succ, 0, w2));
}

// ---- Jcc ----

/// A `Jcc`'s events: its `Pc` and its direction `b` as the non-DOIT `Vt`.
pub open spec fn jcc_leaks_ctl(r: u64, b: bool) -> Seq<Leak> {
    seq![Leak::Pc(r)] + Seq::<Leak>::empty() + seq![Leak::Vt(seq![crate::sem_data::jcc_dir(Some(b))])] + Seq::<Leak>::empty()
}

/// `step` at a `Jcc` whose condition is `b`: the branch's target or the next instruction, `rsp` unchanged.
#[verifier::spinoff_prover]
pub proof fn lemma_jcc_step_ctl(ctx: crate::sem::Ctx, s: MState, c: Cond, t: u64, n: nat, b: bool)
    requires decoded(s) == Some((Instr::Jcc { c, t }, n)), cond(c, s1_ctl(s, n).flags) == Some(b),
    ensures step(ctx, s) == StepOut::Next(with_rsp_rip(s1_ctl(s, n), rsp_of(s1_ctl(s, n)), if b { t } else { s1_ctl(s, n).rip }),
        jcc_leaks_ctl(s.rip, b)),
{
    hide(cond);
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(decoded);
    assert(crate::sem::data_operands(Instr::Jcc { c, t }, s1_ctl(s, n)) =~= seq![crate::sem_data::jcc_dir(Some(b))]);
}

/// A public condition reads defined flags.
pub proof fn lemma_cond_some_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond)
    requires desc(e, f, a, s), cond_t(a.flags, c) is Pub,
    ensures cond(c, s.flags) is Some,
{
    assert(flag_ok(a.flags[0], crate::sound::flag_at(s.flags, 0)));
    assert(flag_ok(a.flags[1], crate::sound::flag_at(s.flags, 1)));
    assert(flag_ok(a.flags[3], crate::sound::flag_at(s.flags, 3)));
    assert(flag_ok(a.flags[4], crate::sound::flag_at(s.flags, 4)));
    assert(flag_ok(a.flags[5], crate::sound::flag_at(s.flags, 5)));
}

/// A public condition is the same in two runs whose public flags agree.
pub proof fn lemma_cond_eq_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, c: Cond)
    requires agree(e, f, a, s1, s2), a.flags.len() == 6, cond_t(a.flags, c) is Pub,
    ensures cond(c, s1.flags) == cond(c, s2.flags),
{
    assert(a.flags[0] is Pub ==> crate::sound::flag_at(s1.flags, 0) == crate::sound::flag_at(s2.flags, 0));
    assert(a.flags[1] is Pub ==> crate::sound::flag_at(s1.flags, 1) == crate::sound::flag_at(s2.flags, 1));
    assert(a.flags[3] is Pub ==> crate::sound::flag_at(s1.flags, 3) == crate::sound::flag_at(s2.flags, 3));
    assert(a.flags[4] is Pub ==> crate::sound::flag_at(s1.flags, 4) == crate::sound::flag_at(s2.flags, 4));
    assert(a.flags[5] is Pub ==> crate::sound::flag_at(s1.flags, 5) == crate::sound::flag_at(s2.flags, 5));
}

#[verifier::spinoff_prover]
proof fn lemma_one_jcc_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, t: u64, n: nat, succ: Seq<(u64, AbsSt)>)
    requires pre1_ctl(e, f, pc, a, s, Instr::Jcc { c, t }, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(refine);
    hide(decoded);
    hide(step);
    hide(crate::judge_post::post);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Jcc { c, t }, n, succ);
    lemma_post_jcc_ctl(e, c, t, pc, n, a, succ);
    let u = s1_ctl(s, n);
    lemma_desc_parts_ctl(e, f, a, u);
    lemma_cond_some_ctl(e, f, a, u, c);
    let b = cond(c, u.flags)->Some_0;
    let w = with_rsp_rip(u, rsp_of(u), if b { wrap(f.b + t) } else { u.rip });
    assert(w.gpr =~= u.gpr);
    lemma_jcc_step_ctl(ctx_of(e.img, e.seed, f.b), s, c, wrap(f.b + t), n, b);
    lemma_refine_desc_ctl(e, f, a, u, c, b);
    lemma_desc_same_ctl(e, f, refine(a, c, b), u, w);
    if b { assert(at_succ(e, f, succ, 0, w)); } else { assert(at_succ(e, f, succ, 1, w)); }
}

/// What `post` gives at a `Jcc`: a public condition and the two refined edges.
#[verifier::spinoff_prover]
pub proof fn lemma_post_jcc_ctl(e: Env, c: Cond, t: u64, pc: u64, n: nat, a: AbsSt, succ: Seq<(u64, AbsSt)>)
    requires post(e, Instr::Jcc { c, t }, pc, n, a) == Some(succ),
    ensures cond_t(a.flags, c) is Pub, succ == seq![(t, refine(a, c, true)), ((pc + n) as u64, refine(a, c, false))],
{
    hide(crate::judge_post::vt_ok);
    hide(crate::judge_post::post_data);
    hide(refine);
    hide(cond_t);
    reveal(post_ctl);
}

/// The states after a branch both runs take: described by the edge's refinement and related by it.
#[verifier::spinoff_prover]
proof fn lemma_jcc_states_ctl(e: Env, f: Frame, a: AbsSt, u1: MState, u2: MState, c: Cond, b: bool, w1: MState, w2: MState)
    requires desc(e, f, a, u1), desc(e, f, a, u2), agree(e, f, a, u1, u2), cond(c, u1.flags) == Some(b),
        cond(c, u2.flags) == Some(b), but_gpr_ctl(u1, w1), but_gpr_ctl(u2, w2), w1.gpr == u1.gpr, w2.gpr == u2.gpr,
    ensures desc(e, f, refine(a, c, b), w1), desc(e, f, refine(a, c, b), w2), agree(e, f, refine(a, c, b), w1, w2),
{
    let r = refine(a, c, b);
    lemma_refine_desc_ctl(e, f, a, u1, c, b);
    lemma_refine_desc_ctl(e, f, a, u2, c, b);
    lemma_desc_same_ctl(e, f, r, u1, w1);
    lemma_desc_same_ctl(e, f, r, u2, w2);
    lemma_desc_parts_ctl(e, f, a, u2);
    lemma_refine_agree_ctl(e, f, a, u1, u2, c, b);
    lemma_agree_same_ctl(e, f, r, u1, u2, w1, w2);
}

#[verifier::spinoff_prover]
proof fn lemma_two_jcc_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, c: Cond, t: u64, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires pre1_ctl(e, f, pc, a, s1, Instr::Jcc { c, t }, n, succ), pre1_ctl(e, f, pc, a, s2, Instr::Jcc { c, t }, n, succ),
        agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(agree);
    hide(refine);
    hide(decoded);
    hide(step);
    hide(crate::judge_post::post);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Jcc { c, t }, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Jcc { c, t }, n, succ);
    lemma_post_jcc_ctl(e, c, t, pc, n, a, succ);
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    lemma_desc_parts_ctl(e, f, a, u1);
    lemma_desc_parts_ctl(e, f, a, u2);
    lemma_agree_same_ctl(e, f, a, s1, s2, u1, u2);
    lemma_cond_some_ctl(e, f, a, u1, c);
    lemma_cond_eq_ctl(e, f, a, u1, u2, c);
    let b = cond(c, u1.flags)->Some_0;
    let y = if b { wrap(f.b + t) } else { u1.rip };
    let (w1, w2) = (with_rsp_rip(u1, rsp_of(u1), y), with_rsp_rip(u2, rsp_of(u2), y));
    assert(w1.gpr =~= u1.gpr && w2.gpr =~= u2.gpr);
    lemma_jcc_step_ctl(ctx_of(e.img, e.seed, f.b), s1, c, wrap(f.b + t), n, b);
    lemma_jcc_step_ctl(ctx_of(e.img, e.seed, f.b), s2, c, wrap(f.b + t), n, b);
    let r = refine(a, c, b);
    lemma_jcc_states_ctl(e, f, a, u1, u2, c, b, w1, w2);
    let j: int = if b { 0 } else { 1 };
    assert(at_succ(e, f, succ, j, w1) && at_succ(e, f, succ, j, w2) && agree(e, f, succ[j].1, w1, w2));
}

// ---- CALL ----

/// `call_to`'s return-address value.
pub open spec fn ra_ctl(next: u64) -> AbsVal { AbsVal { sec: 0, kind: Kind::Code(next), range: rng(0, 0, None) } }

/// A direct call to a terminal entry point (`post_ctl` gives no successor).
pub open spec fn term_ctl(e: Env, t: Target) -> bool {
    match t { Target::Direct(x) => is_term(e.img, x), _ => false }
}

/// The declassify width `post_ctl` passes to `call_to`.
pub open spec fn dw_ctl(e: Env, t: Target) -> Option<Width> {
    match t { Target::Direct(x) => crate::theorem::decl_w(e.img, x), _ => None }
}

/// `call_to`'s state, `rdi`'s low lanes made public for a shim.
pub proof fn lemma_call_post_ctl(e: Env, f: Frame, a: AbsSt, t: Target, next: u64, w: MState, p: MState)
    requires desc(e, f, push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next)->Some_0, p), but_gpr_ctl(p, w),
        w.gpr == p.gpr, push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next) is Some,
    ensures ({
        let a1 = push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next)->Some_0;
        desc(e, f, match dw_ctl(e, t) { Some(wd) => decl_rdi(a1, wd), None => a1 }, w)
    }),
{
    let a1 = push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next)->Some_0;
    lemma_desc_same_ctl(e, f, a1, p, w);
    if let Some(wd) = dw_ctl(e, t) {
        let g = a1.gpr.update(7, AbsVal { sec: gpr(a1, Gpr::Rdi).sec & !wmask(wd), ..gpr(a1, Gpr::Rdi) });
        assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] g[k], w.gpr[k]) by {
            assert(val_ok(f, a1.gpr[k], w.gpr[k]));
        }
        lemma_desc_gpr_ctl(e, f, a1, g, w, w);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_call_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, t: Target, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s, Instr::Call { t }, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Call { t }, n, succ);
    reveal(post_ctl);
    let c = ctx_of(e.img, e.seed, f.b);
    let next = (pc + n) as u64;
    let mi = Instr::Call { t: mt_ctl(t, f.b) };
    assert(crate::sound::moved(Instr::Call { t }, f.b) == mi);
    if term_ctl(e, t) {
        if let Target::Direct(x) = t { lemma_term_ctl(e.img, e.seed, f.b, x); }
    } else if crate::sem::call_target(mi) matches Some(z) && c.term.dom().contains(z) {
    } else {
        let u = s1_ctl(s, n);
        let a0 = AbsSt { cmp: None, ..a };
        lemma_nocmp_ctl(e, f, a, u);
        lemma_tgt1_ctl(e, f, a, u, t, next);
        lemma_push1_ctl(e, f, a0, u, ra_ctl(next), u.rip, next);
        let y = target_of(c, mt_ctl(t, f.b), u)->Some_0.0;
        let p = push64(u, u.rip)->Some_0.0;
        let w = with_rsp_rip(p, rsp_of(p), y);
        assert(w.gpr =~= p.gpr);
        lemma_call_post_ctl(e, f, a, t, next, w, p);
        assert(at_succ(e, f, succ, 0, w));
    }
}

/// The shared start of the two-run steps: both runs' `lemma_pre_ctl` facts, and the fetched states still described and
/// related with the comparison dropped.
proof fn two_prep_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, i, n, succ), pre1_ctl(e, f, pc, a, s2, i, n, succ),
        agree(e, f, a, s1, s2),
    ensures
        decoded(s1) == Some((crate::sound::moved(i, f.b), n)), decoded(s2) == Some((crate::sound::moved(i, f.b), n)),
        s1.rip as int == f.b + pc, s2.rip as int == f.b + pc, ((pc + n) as u64) as int == pc + n,
        f.b + pc + n <= user_top(),
        s1_ctl(s1, n).rip == wrap(f.b + ((pc + n) as u64)), s1_ctl(s2, n).rip == wrap(f.b + ((pc + n) as u64)),
        desc(e, f, a, s1_ctl(s1, n)), desc(e, f, a, s1_ctl(s2, n)),
        wf(a), gpr(a, Gpr::Rsp).sec == 0, s1.gpr.len() == 16, s2.gpr.len() == 16,
        rel_ok(e, f, a, s1_ctl(s1, n)), rel_ok(e, f, a, s1_ctl(s2, n)),
        rel_ok(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s1, n)), rel_ok(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s2, n)),
        desc(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s1, n)), desc(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s2, n)),
        agree(e, f, AbsSt { cmp: None, ..a }, s1_ctl(s1, n), s1_ctl(s2, n)),
{
    lemma_pre_ctl(e, f, pc, a, s1, i, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, i, n, succ);
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    lemma_nocmp_ctl(e, f, a, u1);
    lemma_nocmp_ctl(e, f, a, u2);
    lemma_agree_same_ctl(e, f, a, s1, s2, u1, u2);
    lemma_nocmp2_ctl(e, f, a, u1, u2);
}

/// The operand read's soundness for two runs, standalone so the caller's context stays small.
proof fn lemma_rd12_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64)
    requires opnd_ok(e),
    ensures rd1(e, f, a, s1, o, w, nx), rd1(e, f, a, s2, o, w, nx), rd2(e, f, a, s1, s2, o, w, nx),
{
    assert(rd1(e, f, a, s1, o, w, nx));
    assert(rd1(e, f, a, s2, o, w, nx));
    assert(rd2(e, f, a, s1, s2, o, w, nx));
}

/// The operand write's soundness for two runs, standalone.
proof fn lemma_wr12_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64,
    x2: u64, nx: u64)
    requires opnd_ok(e),
    ensures wr1(e, f, a, s1, o, w, v, x1, nx), wr1(e, f, a, s2, o, w, v, x2, nx),
        wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx),
{
    assert(wr1(e, f, a, s1, o, w, v, x1, nx));
    assert(wr1(e, f, a, s2, o, w, v, x2, nx));
    assert(wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx));
}

/// `step` at a `push`: the fetch's `Pc`, the data operands' events if off the DOIT list, the read's and the push's.
#[verifier::spinoff_prover]
proof fn lemma_step_push_ctl(ctx: crate::sem::Ctx, s: MState, o: Opnd, n: nat)
    requires decoded(s) == Some((Instr::Push { src: o }, n)),
        read_opnd(s1_ctl(s, n), o, Width::W8, s1_ctl(s, n).rip) is Some,
        push64(s1_ctl(s, n), read_opnd(s1_ctl(s, n), o, Width::W8, s1_ctl(s, n).rip)->Some_0.0) is Some,
    ensures ({
        let u = s1_ctl(s, n);
        let (v, l1) = read_opnd(u, o, Width::W8, u.rip)->Some_0;
        let (p, l2) = push64(u, v)->Some_0;
        step(ctx, s) == StepOut::Next(p, seq![Leak::Pc(s.rip)] + seq![] + (if crate::doit::doit(Instr::Push { src: o }) { seq![] }
            else { seq![Leak::Vt(crate::sem::data_operands(Instr::Push { src: o }, u))] }) + (l1 + l2))
    }),
{
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
}

/// `step` at a `pop`.
#[verifier::spinoff_prover]
proof fn lemma_step_pop_ctl(ctx: crate::sem::Ctx, s: MState, o: Opnd, n: nat)
    requires decoded(s) == Some((Instr::Pop { dst: o }, n)), pop64(s1_ctl(s, n)) is Some,
        write_opnd(pop64(s1_ctl(s, n))->Some_0.1, o, Width::W8, pop64(s1_ctl(s, n))->Some_0.0, s1_ctl(s, n).rip) is Some,
    ensures ({
        let u = s1_ctl(s, n);
        let (y, q, l1) = pop64(u)->Some_0;
        let (w, l2) = write_opnd(q, o, Width::W8, y, u.rip)->Some_0;
        step(ctx, s) == StepOut::Next(w, seq![Leak::Pc(s.rip)] + seq![] + (if crate::doit::doit(Instr::Pop { dst: o }) { seq![] }
            else { seq![Leak::Vt(crate::sem::data_operands(Instr::Pop { dst: o }, u))] }) + (l1 + l2))
    }),
{
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
}

/// The operand-level facts of two runs' `push`: the read, then the pushed value and stack, standalone.
#[verifier::spinoff_prover]
proof fn lemma_push_core_ctl(e: Env, f: Frame, a0: AbsSt, u1: MState, u2: MState, o: Opnd, next: u64)
    requires opnd_ok(e), desc(e, f, a0, u1), desc(e, f, a0, u2), agree(e, f, a0, u1, u2), a0.cmp is None,
        u1.rip == wrap(f.b + next), u2.rip == u1.rip, rel_ok(e, f, a0, u1), rel_ok(e, f, a0, u2),
        gpr(a0, Gpr::Rsp).sec == 0, rd(e, a0, o, Width::W8, next) is Some,
        push(e, a0, rd(e, a0, o, Width::W8, next)->Some_0, next) is Some,
    ensures ({
        let v = rd(e, a0, o, Width::W8, next)->Some_0;
        let y1 = read_opnd(u1, o, Width::W8, u1.rip)->Some_0.0;
        let y2 = read_opnd(u2, o, Width::W8, u2.rip)->Some_0.0;
        &&& read_opnd(u1, o, Width::W8, u1.rip) is Some && read_opnd(u2, o, Width::W8, u2.rip) is Some
        &&& read_opnd(u1, o, Width::W8, u1.rip)->Some_0.1 == read_opnd(u2, o, Width::W8, u2.rip)->Some_0.1
        &&& push64(u1, y1) is Some && push64(u2, y2) is Some
        &&& push64(u1, y1)->Some_0.1 == push64(u2, y2)->Some_0.1
        &&& desc(e, f, push(e, a0, v, next)->Some_0, push64(u1, y1)->Some_0.0)
        &&& desc(e, f, push(e, a0, v, next)->Some_0, push64(u2, y2)->Some_0.0)
        &&& agree(e, f, push(e, a0, v, next)->Some_0, push64(u1, y1)->Some_0.0, push64(u2, y2)->Some_0.0)
    }),
{
    let v = rd(e, a0, o, Width::W8, next)->Some_0;
    lemma_rd12_ctl(e, f, a0, u1, u2, o, Width::W8, next);
    let y1 = read_opnd(u1, o, Width::W8, u1.rip)->Some_0.0;
    let y2 = read_opnd(u2, o, Width::W8, u2.rip)->Some_0.0;
    lemma_push1_ctl(e, f, a0, u1, v, y1, next);
    lemma_push1_ctl(e, f, a0, u2, v, y2, next);
    lemma_push2_ctl(e, f, a0, u1, u2, v, y1, y2, next);
}

/// The operand-level facts of two runs' `pop`, standalone.
#[verifier::spinoff_prover]
proof fn lemma_pop_core_ctl(e: Env, f: Frame, a0: AbsSt, u1: MState, u2: MState, o: Opnd, next: u64)
    requires opnd_ok(e), desc(e, f, a0, u1), desc(e, f, a0, u2), agree(e, f, a0, u1, u2), a0.cmp is None,
        u1.rip == wrap(f.b + next), u2.rip == u1.rip, rel_ok(e, f, a0, u1), rel_ok(e, f, a0, u2),
        gpr(a0, Gpr::Rsp).sec == 0, pop(e, a0, next) is Some,
        wr(e, pop(e, a0, next)->Some_0.1, o, Width::W8, pop(e, a0, next)->Some_0.0, next) is Some,
    ensures ({
        let (v, a1) = pop(e, a0, next)->Some_0;
        let (y1, q1, l1) = pop64(u1)->Some_0;
        let (y2, q2, l2) = pop64(u2)->Some_0;
        let a2 = wr(e, a1, o, Width::W8, v, next)->Some_0;
        &&& pop64(u1) is Some && pop64(u2) is Some && l1 == l2
        &&& write_opnd(q1, o, Width::W8, y1, u1.rip) is Some && write_opnd(q2, o, Width::W8, y2, u2.rip) is Some
        &&& write_opnd(q1, o, Width::W8, y1, u1.rip)->Some_0.1 == write_opnd(q2, o, Width::W8, y2, u2.rip)->Some_0.1
        &&& desc(e, f, a2, write_opnd(q1, o, Width::W8, y1, u1.rip)->Some_0.0)
        &&& desc(e, f, a2, write_opnd(q2, o, Width::W8, y2, u2.rip)->Some_0.0)
        &&& agree(e, f, a2, write_opnd(q1, o, Width::W8, y1, u1.rip)->Some_0.0, write_opnd(q2, o, Width::W8, y2, u2.rip)->Some_0.0)
    }),
{
    lemma_pop1_ctl(e, f, a0, u1, next);
    lemma_pop1_ctl(e, f, a0, u2, next);
    lemma_pop2_ctl(e, f, a0, u1, u2, next);
    let (v, a1) = pop(e, a0, next)->Some_0;
    let (y1, q1, l1) = pop64(u1)->Some_0;
    let (y2, q2, l2) = pop64(u2)->Some_0;
    crate::sound_rel::lemma_seed_rel(e, f, a1, q1);
    crate::sound_rel::lemma_seed_rel(e, f, a1, q2);
    lemma_wr12_ctl(e, f, a1, q1, q2, o, Width::W8, v, y1, y2, next);
    assert(u1.rip == wrap(f.b + next) && u2.rip == wrap(f.b + next));
}

/// The two runs' `rdi` after a call: either the `Declass` events part, or `rdi` agrees where the successor makes it
/// public.
#[verifier::spinoff_prover]
proof fn lemma_two_call_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, t: Target, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Call { t }, n, succ),
        pre1_ctl(e, f, pc, a, s2, Instr::Call { t }, n, succ), agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    hide(crate::sound::cmp_ok);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Call { t }, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Call { t }, n, succ);
    reveal(post_ctl);
    let c = ctx_of(e.img, e.seed, f.b);
    let next = (pc + n) as u64;
    let mi = Instr::Call { t: mt_ctl(t, f.b) };
    assert(crate::sound::moved(Instr::Call { t }, f.b) == mi);
    if term_ctl(e, t) {
        if let Target::Direct(x) = t {
            lemma_term_ctl(e.img, e.seed, f.b, x);
            let k = crate::theorem::term_n(e.img, crate::theorem::ar_rows(e.seed), x, e.img.syms@.len());
            lemma_term_args_ctl(e, f, a, s1, s2, k);
        }
    } else if crate::sem::call_target(mi) matches Some(z) && c.term.dom().contains(z) {
        if let Target::Direct(x) = t { lemma_term_conv_ctl(e.img, e.seed, f.b, x); }
    } else {
        lemma_two_go_ctl(e, f, pc, a, s1, s2, t, n, succ);
    }
}

/// A shim's `rdi` low lanes made public: the claims stay related when the runs' `rdi` agree there.
proof fn lemma_decl_agree_ctl(e: Env, f: Frame, a1: AbsSt, w1: MState, w2: MState, wd: Width)
    requires agree(e, f, a1, w1, w2), a1.gpr.len() == 16, w1.gpr.len() == 16, w2.gpr.len() == 16, wd != Width::W16, w1.gpr[7] as nat % wmod(wd) == w2.gpr[7] as nat % wmod(wd),
    ensures agree(e, f, decl_rdi(a1, wd), w1, w2),
{
    let g = a1.gpr.update(7, AbsVal { sec: gpr(a1, Gpr::Rdi).sec & !wmask(wd), ..gpr(a1, Gpr::Rdi) });
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] g[k]).sec, w1.gpr[k], w2.gpr[k]) by {
        assert(lanes_eq(a1.gpr[k].sec, w1.gpr[k], w2.gpr[k]));
        if k == 7 { lemma_decl_lanes(a1.gpr[7].sec, wd, w1.gpr[7], w2.gpr[7]); }
    }
    lemma_agree_gpr_ctl(e, f, a1, g, w1, w2, w1, w2);
    assert(decl_rdi(a1, wd) == AbsSt { gpr: g, ..a1 });
}

/// The pushed return address and the jump to `y`, for two runs: both described, the claims related. Standalone: `y` is
/// any address.
#[verifier::spinoff_prover]
proof fn lemma_call_core_ctl(e: Env, f: Frame, a: AbsSt, u1: MState, u2: MState, t: Target, next: u64, y: u64)
    requires opnd_ok(e), desc(e, f, AbsSt { cmp: None, ..a }, u1), desc(e, f, AbsSt { cmp: None, ..a }, u2),
        agree(e, f, AbsSt { cmp: None, ..a }, u1, u2), u1.rip == wrap(f.b + next), u2.rip == u1.rip,
        rel_ok(e, f, AbsSt { cmp: None, ..a }, u1), rel_ok(e, f, AbsSt { cmp: None, ..a }, u2),
        gpr(a, Gpr::Rsp).sec == 0, push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next) is Some,
    ensures ({
        let a1 = push(e, AbsSt { cmp: None, ..a }, ra_ctl(next), next)->Some_0;
        let (p1, p2) = (push64(u1, u1.rip)->Some_0.0, push64(u2, u2.rip)->Some_0.0);
        let (w1, w2) = (with_rsp_rip(p1, rsp_of(p1), y), with_rsp_rip(p2, rsp_of(p2), y));
        &&& push64(u1, u1.rip) is Some && push64(u2, u2.rip) is Some
        &&& push64(u1, u1.rip)->Some_0.1 == push64(u2, u2.rip)->Some_0.1
        &&& agree(e, f, a1, w1, w2) && w1.gpr =~= p1.gpr && w2.gpr =~= p2.gpr
        &&& desc(e, f, match dw_ctl(e, t) { Some(wd) => decl_rdi(a1, wd), None => a1 }, w1)
        &&& desc(e, f, match dw_ctl(e, t) { Some(wd) => decl_rdi(a1, wd), None => a1 }, w2)
    }),
{
    let a0 = AbsSt { cmp: None, ..a };
    lemma_push2_ctl(e, f, a0, u1, u2, ra_ctl(next), u1.rip, u2.rip, next);
    let (p1, p2) = (push64(u1, u1.rip)->Some_0.0, push64(u2, u2.rip)->Some_0.0);
    let (w1, w2) = (with_rsp_rip(p1, rsp_of(p1), y), with_rsp_rip(p2, rsp_of(p2), y));
    assert(w1.gpr =~= p1.gpr && w2.gpr =~= p2.gpr);
    lemma_push1_ctl(e, f, a0, u1, ra_ctl(next), u1.rip, next);
    lemma_push1_ctl(e, f, a0, u2, ra_ctl(next), u2.rip, next);
    lemma_call_post_ctl(e, f, a, t, next, w1, p1);
    lemma_call_post_ctl(e, f, a, t, next, w2, p2);
    let a1 = push(e, a0, ra_ctl(next), next)->Some_0;
    lemma_agree_same_ctl(e, f, a1, p1, p2, w1, w2);
}

/// `lemma_two_call_ctl` for a call that does not halt (split from it for its rlimit).
#[verifier::spinoff_prover]
proof fn lemma_two_go_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, t: Target, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Call { t }, n, succ),
        pre1_ctl(e, f, pc, a, s2, Instr::Call { t }, n, succ), agree(e, f, a, s1, s2), !term_ctl(e, t),
        !(crate::sem::call_target(Instr::Call { t: mt_ctl(t, f.b) }) matches Some(z) && ctx_of(e.img, e.seed, f.b).term.dom().contains(z)),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    hide(crate::sound::cmp_ok);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Call { t }, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Call { t }, n, succ);
    reveal(post_ctl);
    let c = ctx_of(e.img, e.seed, f.b);
    let next = (pc + n) as u64;
    let mi = Instr::Call { t: mt_ctl(t, f.b) };
    assert(crate::sound::moved(Instr::Call { t }, f.b) == mi);
    {
        let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
        let a0 = AbsSt { cmp: None, ..a };
        lemma_agree_same_ctl(e, f, a, s1, s2, u1, u2);
        lemma_nocmp_ctl(e, f, a, u1);
        lemma_nocmp_ctl(e, f, a, u2);
        lemma_nocmp2_ctl(e, f, a, u1, u2);
        lemma_tgt1_ctl(e, f, a, u1, t, next);
        lemma_tgt2_ctl(e, f, a, u1, u2, t, next);
        assert(crate::sem::data_operands(mi, u1) == crate::sem::data_operands(mi, u2));
        let y = target_of(c, mt_ctl(t, f.b), u1)->Some_0.0;
        lemma_call_core_ctl(e, f, a, u1, u2, t, next, y);
        let (p1, p2) = (push64(u1, u1.rip)->Some_0.0, push64(u2, u2.rip)->Some_0.0);
        let (w1, w2) = (with_rsp_rip(p1, rsp_of(p1), y), with_rsp_rip(p2, rsp_of(p2), y));
        let a1 = push(e, a0, ra_ctl(next), next)->Some_0;
        let dz = crate::sem::call_target(mi) matches Some(z) && c.declass.dom().contains(z);
        let dwz = c.declass[crate::sem::call_target(mi)->Some_0];
        let (d1, d2) = ((s1.gpr[7] as nat % wmod(dwz)) as u64, (s2.gpr[7] as nat % wmod(dwz)) as u64);
        if dz && d1 != d2 {
            let ev1 = target_of(c, mt_ctl(t, f.b), u1)->Some_0.1 + push64(u1, u1.rip)->Some_0.1;
            let ev2 = target_of(c, mt_ctl(t, f.b), u2)->Some_0.1 + push64(u2, u2.rip)->Some_0.1;
            lemma_parts_ctl(s1.rip, d1, d2, seq![Leak::Vt(crate::sem::data_operands(mi, u1))],
                seq![Leak::Vt(crate::sem::data_operands(mi, u2))], ev1, ev2);
        } else {
            if let Some(wd) = dw_ctl(e, t) {
                if let Target::Direct(x) = t {
                    lemma_declass_ctl(e.img, e.seed, f.b, x);
                    assert(crate::sem::call_target(mi) == Some(wrap(f.b + x)));
                }
                assert(dz && dwz == wd && d1 == d2 && wd != Width::W16);
                assert(w1.gpr[7] == s1.gpr[7] && w2.gpr[7] == s2.gpr[7]);
                assert(s1.gpr[7] as nat % wmod(wd) == s2.gpr[7] as nat % wmod(wd));
                lemma_decl_agree_ctl(e, f, a1, w1, w2, wd);
            }
            assert(at_succ(e, f, succ, 0, w1) && at_succ(e, f, succ, 0, w2) && agree(e, f, succ[0].1, w1, w2));
        }
    }
}

// ---- RET ----

proof fn lemma_one_ret_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s, Instr::Ret, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Ret, n, succ);
    reveal(post_ctl);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    let a0 = AbsSt { cmp: None, ..a };
    lemma_nocmp_ctl(e, f, a, u);
    lemma_pop1_ctl(e, f, a0, u, next);
    let (v, a1) = pop(e, a0, next)->Some_0;
    let (y, q, l) = pop64(u)->Some_0;
    let w = with_rsp_rip(q, rsp_of(q), y);
    assert(w.gpr =~= q.gpr);
    lemma_desc_same_ctl(e, f, a1, q, w);
    if v.sec == 0 && v.kind == Kind::RetAddr(0) && gpr(a, Gpr::Rsp).sec == 0 && gpr(a, Gpr::Rsp).kind == Kind::Ptr(Region::Stack)
        && gpr(a, Gpr::Rsp).range.lo == 0 && gpr(a, Gpr::Rsp).range.hi == 0 {
        lemma_ret_root_ctl(e, f, a, u, w);
    } else {
        lemma_target_pc_ctl(f, v, y);
        assert(at_succ(e, f, succ, 0, w));
    }
}

/// The root's `ret`: `rsp` at offset 0 of the stack, so after the pop it is `rsp0 + 8`.
proof fn lemma_ret_root_ctl(e: Env, f: Frame, a: AbsSt, u: MState, w: MState)
    requires desc(e, f, a, u), gpr(a, Gpr::Rsp).kind == Kind::Ptr(Region::Stack), gpr(a, Gpr::Rsp).range.lo == 0,
        gpr(a, Gpr::Rsp).range.hi == 0, w.gpr[4] == wrap(u.gpr[4] + 8),
    ensures w.gpr[4] == f.rsp0 + 8,
{
    assert(val_ok(f, a.gpr[4], u.gpr[4]));
    let o = choose|o: int| #[trigger] ptr_off(f, Region::Stack, o, u.gpr[4]) && 0 <= o <= 0 && lt_ok(f, a.gpr[4].range.lt, o);
    assert(o == 0);
    assert(u.gpr[4] == f.rsp0);
}

#[verifier::spinoff_prover]
proof fn lemma_two_ret_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Ret, n, succ), pre1_ctl(e, f, pc, a, s2, Instr::Ret, n, succ),
        agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(agree);
    hide(crate::judge_post::vt_ok);
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::judge_post::post_data);
    lemma_pre_ctl(e, f, pc, a, s1, Instr::Ret, n, succ);
    lemma_pre_ctl(e, f, pc, a, s2, Instr::Ret, n, succ);
    reveal(post_ctl);
    let next = (pc + n) as u64;
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    let a0 = AbsSt { cmp: None, ..a };
    lemma_nocmp_ctl(e, f, a, u1);
    lemma_nocmp_ctl(e, f, a, u2);
    lemma_agree_same_ctl(e, f, a, s1, s2, u1, u2);
    lemma_nocmp2_ctl(e, f, a, u1, u2);
    lemma_pop1_ctl(e, f, a0, u1, next);
    lemma_pop1_ctl(e, f, a0, u2, next);
    lemma_pop2_ctl(e, f, a0, u1, u2, next);
    let (v, a1) = pop(e, a0, next)->Some_0;
    let (y1, q1, l1) = pop64(u1)->Some_0;
    let (y2, q2, l2) = pop64(u2)->Some_0;
    assert(v.sec == 0);
    lemma_lanes_all(y1, y2);
    let (w1, w2) = (with_rsp_rip(q1, rsp_of(q1), y1), with_rsp_rip(q2, rsp_of(q2), y2));
    assert(w1.gpr =~= q1.gpr && w2.gpr =~= q2.gpr);
    lemma_desc_same_ctl(e, f, a1, q1, w1);
    lemma_desc_same_ctl(e, f, a1, q2, w2);
    lemma_agree_same_ctl(e, f, a1, q1, q2, w1, w2);
    if v.sec == 0 && v.kind == Kind::RetAddr(0) && gpr(a, Gpr::Rsp).sec == 0 && gpr(a, Gpr::Rsp).kind == Kind::Ptr(Region::Stack)
        && gpr(a, Gpr::Rsp).range.lo == 0 && gpr(a, Gpr::Rsp).range.hi == 0 {
        lemma_ret_root_ctl(e, f, a, u1, w1);
        lemma_ret_root_ctl(e, f, a, u2, w2);
        assert(returned(f, w1) && returned(f, w2));
    } else {
        lemma_target_pc_ctl(f, v, y1);
        assert(at_succ(e, f, succ, 0, w1) && at_succ(e, f, succ, 0, w2) && agree(e, f, succ[0].1, w1, w2));
    }
}

// ---- PUSH, POP ----

proof fn lemma_one_push_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, o: Opnd, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s, Instr::Push { src: o }, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Push { src: o }, n, succ);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    let a0 = AbsSt { cmp: None, ..a };
    lemma_nocmp_ctl(e, f, a, u);
    let v = rd(e, a0, o, Width::W8, next)->Some_0;
    assert(rd1(e, f, a0, u, o, Width::W8, next));
    let y = read_opnd(u, o, Width::W8, u.rip)->Some_0.0;
    lemma_push1_ctl(e, f, a0, u, v, y, next);
    crate::sound_fact::lemma_fin_id(e, Instr::Push { src: o }, next, a, push(e, a0, v, next)->Some_0);
    assert(at_succ(e, f, succ, 0, push64(u, y)->Some_0.0));
}

#[verifier::spinoff_prover]
proof fn lemma_two_push_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, o: Opnd, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Push { src: o }, n, succ),
        pre1_ctl(e, f, pc, a, s2, Instr::Push { src: o }, n, succ), agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::sem::step);
    hide(crate::decode::encodes);
    two_prep_ctl(e, f, pc, a, s1, s2, Instr::Push { src: o }, n, succ);
    let next = (pc + n) as u64;
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    let a0 = AbsSt { cmp: None, ..a };
    assert(crate::judge_post::post_data(e, Instr::Push { src: o }, next, a0) is Some);
    let v = rd(e, a0, o, Width::W8, next)->Some_0;
    lemma_push_core_ctl(e, f, a0, u1, u2, o, next);
    crate::sound_fact::lemma_fin_id(e, Instr::Push { src: o }, next, a, push(e, a0, v, next)->Some_0);
    let (y1, y2) = (read_opnd(u1, o, Width::W8, u1.rip)->Some_0.0, read_opnd(u2, o, Width::W8, u2.rip)->Some_0.0);
    let (p1, p2) = (push64(u1, y1)->Some_0.0, push64(u2, y2)->Some_0.0);
    assert(crate::sound::moved(Instr::Push { src: o }, f.b) == Instr::Push { src: o });
    lemma_step_push_ctl(ctx_of(e.img, e.seed, f.b), s1, o, n);
    lemma_step_push_ctl(ctx_of(e.img, e.seed, f.b), s2, o, n);
    assert(crate::doit::doit(Instr::Push { src: o }));
    assert(at_succ(e, f, succ, 0, p1) && at_succ(e, f, succ, 0, p2) && agree(e, f, succ[0].1, p1, p2));
}

proof fn lemma_one_pop_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, o: Opnd, n: nat, succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s, Instr::Pop { dst: o }, n, succ),
    ensures ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)),
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(crate::judge_post::vt_ok);
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    lemma_pre_ctl(e, f, pc, a, s, Instr::Pop { dst: o }, n, succ);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    let a0 = AbsSt { cmp: None, ..a };
    lemma_nocmp_ctl(e, f, a, u);
    lemma_pop1_ctl(e, f, a0, u, next);
    let (v, a1) = pop(e, a0, next)->Some_0;
    crate::sound_fact::lemma_fin_id(e, Instr::Pop { dst: o }, next, a, crate::judge_post::post_data(e, Instr::Pop { dst: o }, next, a0)->Some_0);
    let (y, q, l) = pop64(u)->Some_0;
    crate::sound_rel::lemma_seed_rel(e, f, a1, q);
    assert(wr1(e, f, a1, q, o, Width::W8, v, y, next));
    let w = write_opnd(q, o, Width::W8, y, u.rip)->Some_0.0;
    assert(at_succ(e, f, succ, 0, w));
}

#[verifier::spinoff_prover]
proof fn lemma_two_pop_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, o: Opnd, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), pre1_ctl(e, f, pc, a, s1, Instr::Pop { dst: o }, n, succ),
        pre1_ctl(e, f, pc, a, s2, Instr::Pop { dst: o }, n, succ), agree(e, f, a, s1, s2),
    ensures ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    hide(crate::sem::step);
    hide(crate::decode::encodes);
    two_prep_ctl(e, f, pc, a, s1, s2, Instr::Pop { dst: o }, n, succ);
    let next = (pc + n) as u64;
    let (u1, u2) = (s1_ctl(s1, n), s1_ctl(s2, n));
    let a0 = AbsSt { cmp: None, ..a };
    lemma_pop_core_ctl(e, f, a0, u1, u2, o, next);
    crate::sound_fact::lemma_fin_id(e, Instr::Pop { dst: o }, next, a, crate::judge_post::post_data(e, Instr::Pop { dst: o }, next, a0)->Some_0);
    let (y1, q1, l1) = pop64(u1)->Some_0;
    let (y2, q2, l2) = pop64(u2)->Some_0;
    let w1 = write_opnd(q1, o, Width::W8, y1, u1.rip)->Some_0.0;
    let w2 = write_opnd(q2, o, Width::W8, y2, u2.rip)->Some_0.0;
    assert(crate::sound::moved(Instr::Pop { dst: o }, f.b) == Instr::Pop { dst: o });
    lemma_step_pop_ctl(ctx_of(e.img, e.seed, f.b), s1, o, n);
    lemma_step_pop_ctl(ctx_of(e.img, e.seed, f.b), s2, o, n);
    assert(crate::doit::doit(Instr::Pop { dst: o }));
    assert(at_succ(e, f, succ, 0, w1) && at_succ(e, f, succ, 0, w2) && agree(e, f, succ[0].1, w1, w2));
}

// ---- the group ----

proof fn lemma_one_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState)
    requires opnd_ok(e),
    ensures one_ok(e, Grp::Ctl, f, pc, a, s),
{
    hide(crate::decode::encodes);
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if crate::sound::grp(i) == Grp::Ctl && at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s) {
                match i {
                    Instr::Nop => lemma_one_nop_ctl(e, f, pc, a, s, n, succ),
                    Instr::Jmp { t } => lemma_one_jmp_ctl(e, f, pc, a, s, t, n, succ),
                    Instr::Jcc { c, t } => lemma_one_jcc_ctl(e, f, pc, a, s, c, t, n, succ),
                    Instr::Call { t } => lemma_one_call_ctl(e, f, pc, a, s, t, n, succ),
                    Instr::Ret => lemma_one_ret_ctl(e, f, pc, a, s, n, succ),
                    Instr::Push { src } => lemma_one_push_ctl(e, f, pc, a, s, src, n, succ),
                    Instr::Pop { dst } => lemma_one_pop_ctl(e, f, pc, a, s, dst, n, succ),
                    _ => { reveal(post_ctl); },
                }
                assert(ok1_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s)));
            }
        }
    }
}

proof fn lemma_two_ctl(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState)
    requires opnd_ok(e),
    ensures two_ok(e, Grp::Ctl, f, pc, a, s1, s2),
{
    hide(crate::decode::encodes);
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if crate::sound::grp(i) == Grp::Ctl && at_pc(e, f, pc, s1) && at_pc(e, f, pc, s2) && desc(e, f, a, s1)
                && desc(e, f, a, s2) && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2) && agree(e, f, a, s1, s2) {
                match i {
                    Instr::Nop => lemma_two_nop_ctl(e, f, pc, a, s1, s2, n, succ),
                    Instr::Jmp { t } => lemma_two_jmp_ctl(e, f, pc, a, s1, s2, t, n, succ),
                    Instr::Jcc { c, t } => lemma_two_jcc_ctl(e, f, pc, a, s1, s2, c, t, n, succ),
                    Instr::Call { t } => lemma_two_call_ctl(e, f, pc, a, s1, s2, t, n, succ),
                    Instr::Ret => lemma_two_ret_ctl(e, f, pc, a, s1, s2, n, succ),
                    Instr::Push { src } => lemma_two_push_ctl(e, f, pc, a, s1, s2, src, n, succ),
                    Instr::Pop { dst } => lemma_two_pop_ctl(e, f, pc, a, s1, s2, dst, n, succ),
                    _ => { reveal(post_ctl); },
                }
                assert(ok2_ctl(e, f, succ, step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)));
            }
        }
    }
}

/// B3c's frozen obligation (`sound::steps_all`).
pub proof fn lemma_step_ctl(e: Env)
    requires opnd_ok(e),
    ensures steps_ok(e, Grp::Ctl),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] one_ok(e, Grp::Ctl, f, pc, a, s) by {
        lemma_one_ctl(e, f, pc, a, s);
    }
    assert forall|f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState| #[trigger] two_ok(e, Grp::Ctl, f, pc, a, s1, s2) by {
        lemma_two_ctl(e, f, pc, a, s1, s2);
    }
}

} // verus!
