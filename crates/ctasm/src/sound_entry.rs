//! The entry case of the soundness proof (`sound::entry_sound`): two entry states (`seed::entry_ok`) that agree on the
//! public inputs (`seed::pub_eq`) are described and related by the seed's abstract state (`judge::seed_state`) under
//! the frame of the first, which is the frame of the second. The entry facts and the views are read through opaque
//! wrappers (`entries`, `sound::va`, `lv`): unfolded, every stack location brings `read64`'s quantifier.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, Image};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{env, no_slot, ret_addr, seed_regs, seed_regs_pub, seed_slots, seed_stack, seed_state, view_len, view_ptr};
#[cfg(verus_keep_ghost)]
use crate::seed::*;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// Two entry states of one root at one base and return address, agreeing on the public inputs.
#[verifier::opaque]
pub open spec fn entries(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState) -> bool {
    entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2)
}

/// `loc_val`, opaque.
#[verifier::opaque]
pub open spec fn lv(s: MState, l: Loc) -> Option<u64> { loc_val(s, l) }

/// What `lv` reads: a register, or the word at `rsp + o`.
pub proof fn lemma_lv(s: MState, l: Loc)
    ensures match l {
        Loc::Reg(r) => lv(s, l) == Some(s.gpr[gpr_index(r) as int]),
        Loc::Stack(o) => lv(s, l) == rd64(s, wrap(rsp(s) + o)),
    },
{
    reveal(lv);
    reveal(rd64);
}

/// What `va` reads: the pointer at its location, the length fixed or at its location.
pub proof fn lemma_va(s: MState, v: ArgView)
    requires va(s, v) is Some,
    ensures
        lv(s, v.ptr) == Some(va(s, v)->Some_0.0),
        match v.len {
            ViewLen::Fixed(n) => va(s, v)->Some_0.1 == n as nat,
            ViewLen::At(l, z) => lv(s, l) is Some && z >= 1 && va(s, v)->Some_0.1 == lv(s, l)->Some_0 as nat * z as nat,
        },
{
    reveal(va);
    reveal(lv);
}

/// A seed's views fit `u64` indices (`Vec`'s length is a `usize`).
pub proof fn lemma_views_len(seed: Seed)
    ensures seed.views@.len() <= u64::MAX,
{
    vstd::std_specs::vec::axiom_spec_len(&seed.views);
}

pub proof fn lemma_ent_ok(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2),
{
    reveal(entries);
}

/// Registers, `rsp`, `rip`, the stack's bounds, and the frame.
pub proof fn lemma_ent_basic(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures
        s1.gpr.len() == 16, s2.gpr.len() == 16, s1.xmm.len() == 16, s2.xmm.len() == 16, rsp(s1) == rsp(s2), s1.rip == s2.rip,
        d <= rsp(s1), rsp(s1) + 8 + 8 * seed.stack_args <= user_top(),
        ({
            let f = frame_of(seed, b, ret, s1);
            f.b == b && f.ret == ret && f.rsp0 == rsp(s1) && f.views.len() == seed.views@.len()
        }),
{
    reveal(entries);
    lemma_stack_no_wrap(img, b, sym, ret, seed, d, s1);
    lemma_frame_of(seed, b, ret, s1);
}

/// The return address.
pub proof fn lemma_ent_ret(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures rd64(s1, rsp(s1)) == Some(ret), rd64(s2, rsp(s2)) == Some(ret), rsp(s1) == rsp(s2),
{
    reveal(entries);
    reveal(rd64);
}

/// View `k` resolves alike in both, without wrapping, and is the frame's.
pub proof fn lemma_ent_view(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, k: int)
    requires entries(img, b, sym, ret, seed, d, s1, s2), 0 <= k < seed.views@.len(),
    ensures
        va(s1, seed.views@[k]) is Some, va(s1, seed.views@[k]) == va(s2, seed.views@[k]),
        frame_of(seed, b, ret, s1).views[k] == va(s1, seed.views@[k])->Some_0,
        ({
            let (p, n) = va(s1, seed.views@[k])->Some_0;
            p as int + n <= 0x1_0000_0000_0000_0000 && (n > 0 ==> p as int + n <= user_top())
        }),
{
    reveal(entries);
    reveal(va);
    lemma_view_no_wrap(img, b, sym, ret, seed, d, s1, k);
    lemma_frame_of(seed, b, ret, s1);
}

/// Public scalar `m`'s low bytes.
pub proof fn lemma_ent_pub(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, m: int)
    requires entries(img, b, sym, ret, seed, d, s1, s2), 0 <= m < seed.pub_bytes@.len(),
    ensures ({
        let (l, n) = seed.pub_bytes@[m];
        lv(s1, l) is Some && lv(s2, l) is Some
            && (lv(s1, l)->Some_0 as int) % pow256(n as nat) == (lv(s2, l)->Some_0 as int) % pow256(n as nat)
    }),
{
    reveal(entries);
    reveal(lv);
}

/// A public view's bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_ent_view_byte(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, k: int, o: int)
    requires
        entries(img, b, sym, ret, seed, d, s1, s2), 0 <= k < seed.views@.len(), !seed.views@[k].secret,
        va(s1, seed.views@[k]) is Some, 0 <= o < va(s1, seed.views@[k])->Some_0.1,
        va(s1, seed.views@[k])->Some_0.0 + va(s1, seed.views@[k])->Some_0.1 <= 0x1_0000_0000_0000_0000int,
    ensures ({
        let a = wrap(va(s1, seed.views@[k])->Some_0.0 + o);
        s1.mem[a] == s2.mem[a]
    }),
{
    lemma_ent_pubeq(img, b, sym, ret, seed, d, s1, s2);
    reveal(va);
    let a = wrap(va(s1, seed.views@[k])->Some_0.0 + o);
    lemma_wrap_id(va(s1, seed.views@[k])->Some_0.0 + o);
    assert(in_view(s1, seed.views@[k], a));
}

pub proof fn lemma_ent_pubeq(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures pub_eq(img, b, seed, s1, s2),
{
    reveal(entries);
}

/// The image's bytes.
pub proof fn lemma_ent_image(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures forall|x: u64| #[trigger] crate::seed::in_image_ro(img, b, x) ==> s1.mem[x] == s2.mem[x],
{
    reveal(entries);
}

/// The frames of both are one.
pub proof fn lemma_frame_eq(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures frame_of(seed, b, ret, s1) == frame_of(seed, b, ret, s2),
{
    let vs = seed.views@;
    let f1 = frame_of(seed, b, ret, s1);
    let f2 = frame_of(seed, b, ret, s2);
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_frame_of(seed, b, ret, s1);
    lemma_frame_of(seed, b, ret, s2);
    assert forall|k: int| 0 <= k < vs.len() implies f1.views[k] == f2.views[k] by {
        lemma_ent_view(img, b, sym, ret, seed, d, s1, s2, k);
    }
    assert(f1.views =~= f2.views);
}

/// `entry_ok`'s mappings hold against the entry's frame.
#[verifier::spinoff_prover]
pub proof fn lemma_entry_frame(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState)
    requires entry_ok(img, b, sym, ret, seed, d, s),
    ensures frame_ok(env(img, seed, d), frame_of(seed, b, ret, s), s),
{
    let e = env(img, seed, d);
    let f = frame_of(seed, b, ret, s);
    let vs = seed.views@;
    reveal(va);
    lemma_frame_of(seed, b, ret, s);
    lemma_stack_no_wrap(img, b, sym, ret, seed, d, s);
    assert forall|a: u64| #[trigger] in_stack_f(e, f, a) implies s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(img, b, a) by {
        assert(in_stack(s, seed, d, a));
    }
    assert forall|k: int| 0 <= k < vs.len() implies (f.views[k].0 + f.views[k].1 <= 0x1_0000_0000_0000_0000int
        && ((#[trigger] f.views[k]).1 > 0 ==> f.views[k].0 + f.views[k].1 <= user_top())
        && (vs[k].len matches ViewLen::Fixed(n) ==> f.views[k].1 == n)) by {
        lemma_view_no_wrap(img, b, sym, ret, seed, d, s, k);
    }
    assert forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] in_view_f(f, k, a) implies {
        &&& s.mem.dom().contains(a) && (vs[k].writable ==> s.wr.contains(a))
        &&& !in_stack_f(e, f, a)
        &&& vs[k].writable ==> !in_image(img, b, a)
        &&& forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable ==> !#[trigger] in_view_f(f, j, a)
    } by {
        assert(in_view(s, vs[k], a));
        assert(!in_stack(s, seed, d, a));
        assert forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable implies !#[trigger] in_view_f(f, j, a) by {
            assert(!in_view(s, vs[j], a));
        }
    }
}

// ---- registers ----

pub open spec fn reg_ok(f: Frame, v: AbsVal, x1: u64, x2: u64) -> bool {
    val_ok(f, v, x1) && val_ok(f, v, x2) && lanes_eq(v.sec, x1, x2)
}

pub open spec fn regs_ok(f: Frame, g: Seq<AbsVal>, s1: MState, s2: MState) -> bool {
    g.len() == 16 && forall|r: int| 0 <= r < 16 ==> reg_ok(f, #[trigger] g[r], s1.gpr[r], s2.gpr[r])
}

/// The public scalars' low bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_regs_pub(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, m: nat)
    requires entries(img, b, sym, ret, seed, d, s1, s2), m <= seed.pub_bytes@.len(),
    ensures regs_ok(frame_of(seed, b, ret, s1), seed_regs_pub(seed.pub_bytes@, m), s1, s2),
    decreases m,
{
    let f = frame_of(seed, b, ret, s1);
    let pb = seed.pub_bytes@;
    let g = seed_regs_pub(pb, m);
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    if m == 0 {
        assert forall|r: int| 0 <= r < 16 implies reg_ok(f, #[trigger] g[r], s1.gpr[r], s2.gpr[r]) by {
            if r == 4 {
                assert(ptr_off(f, Region::Stack, 0, s1.gpr[4]));
                assert(ptr_off(f, Region::Stack, 0, s2.gpr[4]));
            } else {
                assert forall|j: int| #![trigger byte_of(s1.gpr[r] as int, j)] 0 <= j < 8 && !bit8(g[r].sec, j)
                    implies byte_of(s1.gpr[r] as int, j) == byte_of(s2.gpr[r] as int, j) by {
                    lemma_bit8_ends(j);
                }
            }
        }
    } else {
        lemma_regs_pub(img, b, sym, ret, seed, d, s1, s2, (m - 1) as nat);
        let g0 = seed_regs_pub(pb, (m - 1) as nat);
        match pb[m - 1] {
            (Loc::Reg(q), nb) => {
                let i = gpr_index(q) as int;
                lemma_ent_pub(img, b, sym, ret, seed, d, s1, s2, m - 1);
                lemma_lv(s1, Loc::Reg(q));
                lemma_lv(s2, Loc::Reg(q));
                assert forall|r: int| 0 <= r < 16 implies reg_ok(f, #[trigger] g[r], s1.gpr[r], s2.gpr[r]) by {
                    assert(reg_ok(f, g0[r], s1.gpr[r], s2.gpr[r]));
                    if r == i {
                        assert forall|j: int| #![trigger byte_of(s1.gpr[r] as int, j)] 0 <= j < 8 && !bit8(g[r].sec, j)
                            implies byte_of(s1.gpr[r] as int, j) == byte_of(s2.gpr[r] as int, j) by {
                            lemma_bit8_andnot(g0[r].sec, low8(nb as nat), j);
                            lemma_bit8_mk8(|k: int| k < nb as nat, j);
                            if j < nb {
                                lemma_byte_mod(s1.gpr[r] as int, s2.gpr[r] as int, nb as nat, j);
                            }
                        }
                    }
                }
            },
            _ => {},
        }
    }
}

/// Then the views' pointer and length registers.
#[verifier::spinoff_prover]
pub proof fn lemma_regs_views(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, n: nat)
    requires entries(img, b, sym, ret, seed, d, s1, s2), n <= seed.views@.len(),
    ensures regs_ok(frame_of(seed, b, ret, s1), seed_regs(seed, n), s1, s2),
    decreases n,
{
    let f = frame_of(seed, b, ret, s1);
    if n == 0 {
        lemma_regs_pub(img, b, sym, ret, seed, d, s1, s2, seed.pub_bytes@.len());
    } else {
        lemma_regs_views(img, b, sym, ret, seed, d, s1, s2, (n - 1) as nat);
        let k = n - 1;
        let v = seed.views@[k];
        let g = seed_regs(seed, (n - 1) as nat);
        let g1 = match v.ptr { Loc::Reg(r) => g.update(gpr_index(r) as int, view_ptr(k)), _ => g };
        let g2 = match v.len { ViewLen::At(Loc::Reg(r), z) => g1.update(gpr_index(r) as int, view_len(k, z)), _ => g1 };
        assert(seed_regs(seed, n) == g2);
        lemma_views_len(seed);
        lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
        lemma_ent_view(img, b, sym, ret, seed, d, s1, s2, k);
        lemma_va(s1, v);
        lemma_va(s2, v);
        assert(regs_ok(f, g1, s1, s2)) by {
            if let Loc::Reg(r) = v.ptr {
                let i = gpr_index(r) as int;
                lemma_lv(s1, v.ptr);
                lemma_lv(s2, v.ptr);
                assert(s1.gpr[i] == s2.gpr[i]);
                assert(ptr_off(f, Region::View(k as u64), 0, s1.gpr[i]));
                assert forall|q: int| 0 <= q < 16 implies reg_ok(f, #[trigger] g1[q], s1.gpr[q], s2.gpr[q]) by {
                    assert(reg_ok(f, g[q], s1.gpr[q], s2.gpr[q]));
                }
            }
        }
        if let ViewLen::At(Loc::Reg(r), z) = v.len {
            let i = gpr_index(r) as int;
            lemma_lv(s1, Loc::Reg(r));
            lemma_lv(s2, Loc::Reg(r));
            lemma_elems_le(s1.gpr[i] as nat, z as nat);
            assert(s1.gpr[i] == s2.gpr[i]);
            if z == 1 {
                lemma_wrap_id(f.views[k].1 as int);
                assert(ptr_off(f, Region::Len(k as u64), 0, s1.gpr[i]));
            }
            assert forall|q: int| 0 <= q < 16 implies reg_ok(f, #[trigger] g2[q], s1.gpr[q], s2.gpr[q]) by {
                assert(reg_ok(f, g1[q], s1.gpr[q], s2.gpr[q]));
            }
        }
    }
}

// ---- stack slots ----

/// A view word on the stack at `rsp + o`: what both runs read there, equal.
pub proof fn lemma_view_word(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, k: int, o: u64, len: bool)
    requires
        entries(img, b, sym, ret, seed, d, s1, s2), 0 <= k < seed.views@.len(),
        if len { seed.views@[k].len is At && seed.views@[k].len->At_0 == Loc::Stack(o) } else { seed.views@[k].ptr == Loc::Stack(o) },
    ensures ({
        let (p, n) = frame_of(seed, b, ret, s1).views[k];
        let a = addr(frame_of(seed, b, ret, s1), Region::Stack, o as int);
        &&& rd64(s1, a) is Some && rd64(s1, a) == rd64(s2, a)
        &&& if len {
            let z = seed.views@[k].len->At_1;
            z >= 1 && rd64(s1, a)->Some_0 as nat * z as nat == n
        } else { rd64(s1, a)->Some_0 == p }
    }),
{
    let v = seed.views@[k];
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_view(img, b, sym, ret, seed, d, s1, s2, k);
    lemma_va(s1, v);
    lemma_va(s2, v);
    lemma_lv(s1, Loc::Stack(o));
    lemma_lv(s2, Loc::Stack(o));
    if len {
        lemma_elems_le(lv(s1, Loc::Stack(o))->Some_0 as nat, v.len->At_1 as nat);
    }
}

/// The return address slot.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_ret(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures ({
        let e = env(img, seed, d);
        let f = frame_of(seed, b, ret, s1);
        slot_ok(e, f, (0i128, ret_addr()), s1) && slot_ok(e, f, (0i128, ret_addr()), s2) && slot_eq(e, f, (0i128, ret_addr()), s1, s2)
    }),
{
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_ret(img, b, sym, ret, seed, d, s1, s2);
    lemma_rd64(s1, rsp(s1));
    lemma_rd64(s2, rsp(s2));
    lemma_wrap_id(rsp(s1) + 0);
}

/// View `k`'s pointer or length word on the stack.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_view(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, k: int, o: u64, len: bool)
    requires
        entries(img, b, sym, ret, seed, d, s1, s2), 0 <= k < seed.views@.len(),
        if len { seed.views@[k].len is At && seed.views@[k].len->At_0 == Loc::Stack(o) } else { seed.views@[k].ptr == Loc::Stack(o) },
    ensures ({
        let e = env(img, seed, d);
        let f = frame_of(seed, b, ret, s1);
        let sl = (o as i128, if len { view_len(k, seed.views@[k].len->At_1) } else { view_ptr(k) });
        slot_ok(e, f, sl, s1) && slot_ok(e, f, sl, s2) && slot_eq(e, f, sl, s1, s2)
    }),
{
    let f = frame_of(seed, b, ret, s1);
    let a = addr(f, Region::Stack, o as int);
    let sl = (o as i128, if len { view_len(k, seed.views@[k].len->At_1) } else { view_ptr(k) });
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_views_len(seed);
    lemma_view_word(img, b, sym, ret, seed, d, s1, s2, k, o, len);
    let x = rd64(s1, a)->Some_0;
    if !len {
        assert(ptr_off(f, Region::View(k as u64), 0, x));
    } else {
        lemma_elems_le(x as nat, seed.views@[k].len->At_1 as nat);
        if seed.views@[k].len->At_1 == 1 {
            lemma_wrap_id(f.views[k].1 as int);
            assert(ptr_off(f, Region::Len(k as u64), 0, x));
        }
    }
    lemma_slot_word(env(img, seed, d), f, sl, s1, s2);
}

/// A slice's element count is at most its byte extent, and the extent fixes the count (elements of at least one
/// byte).
pub proof fn lemma_elems_le(x: nat, z: nat)
    requires z >= 1,
    ensures x <= x * z, forall|y: nat| #[trigger] (y * z) == x * z ==> y == x,
{
    assert(x <= x * z) by (nonlinear_arith) requires z >= 1;
    assert forall|y: nat| #[trigger] (y * z) == x * z implies y == x by {
        assert(y == x) by (nonlinear_arith) requires z >= 1, y * z == x * z;
    }
}

/// A slot whose word is the same in both runs and described by its value.
pub proof fn lemma_slot_word(e: Env, f: Frame, sl: (i128, AbsVal), s1: MState, s2: MState)
    requires ({
        let a = addr(f, Region::Stack, sl.0 as int);
        rd64(s1, a) is Some && rd64(s1, a) == rd64(s2, a) && val_ok(f, sl.1, rd64(s1, a)->Some_0)
    }),
    ensures slot_ok(e, f, sl, s1) && slot_ok(e, f, sl, s2) && slot_eq(e, f, sl, s1, s2),
{
    let a = addr(f, Region::Stack, sl.0 as int);
    lemma_rd64(s1, a);
    lemma_rd64(s2, a);
}

/// Each seeded slot holds what it says in both runs, with equal public lanes.
pub proof fn lemma_seed_slots(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, j: int)
    requires entries(img, b, sym, ret, seed, d, s1, s2), 0 <= j < seed_slots(seed.views@).len(),
    ensures ({
        let e = env(img, seed, d);
        let f = frame_of(seed, b, ret, s1);
        let sl = seed_slots(seed.views@)[j];
        slot_ok(e, f, sl, s1) && slot_ok(e, f, sl, s2) && slot_eq(e, f, sl, s1, s2)
    }),
{
    let vs = seed.views@;
    let sl = seed_slots(vs)[j];
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    if j == 2 * vs.len() {
        assert(sl == (0i128, ret_addr()));
        lemma_slot_ret(img, b, sym, ret, seed, d, s1, s2);
    } else {
        let k = j / 2;
        if j % 2 == 0 && vs[k].ptr is Stack {
            assert(sl == (vs[k].ptr->Stack_0 as i128, view_ptr(k)));
            lemma_slot_view(img, b, sym, ret, seed, d, s1, s2, k, vs[k].ptr->Stack_0, false);
        } else if j % 2 == 1 && (vs[k].len matches ViewLen::At(Loc::Stack(_), _)) {
            assert(sl == (vs[k].len->At_0->Stack_0 as i128, view_len(k, vs[k].len->At_1)));
            lemma_slot_view(img, b, sym, ret, seed, d, s1, s2, k, vs[k].len->At_0->Stack_0, true);
        } else {
            assert(sl == no_slot());
        }
    }
}

// ---- memory claims ----

/// A public scalar's low bytes on the stack.
#[verifier::spinoff_prover]
pub proof fn lemma_stack_pub(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, j: int, o0: u64, nb: u8, q: int)
    requires entries(img, b, sym, ret, seed, d, s1, s2), 0 <= j < seed.pub_bytes@.len(), seed.pub_bytes@[j] == (Loc::Stack(o0), nb),
        0 <= q < 8, q < nb, o0 + q < 8 + 8 * seed.stack_args,
    ensures ({
        let f = frame_of(seed, b, ret, s1);
        s1.mem[addr(f, Region::Stack, o0 + q)] == s2.mem[addr(f, Region::Stack, o0 + q)]
    }),
{
    let f = frame_of(seed, b, ret, s1);
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_pub(img, b, sym, ret, seed, d, s1, s2, j);
    lemma_lv(s1, Loc::Stack(o0));
    lemma_lv(s2, Loc::Stack(o0));
    let a = wrap(rsp(s1) + o0);
    lemma_rd64_mod(s1, s2, a, nb as nat, q);
    lemma_wrap_id(rsp(s1) + o0);
    lemma_wrap_id(rsp(s1) + o0 + q);
    lemma_wrap_id(a + q);
}

/// A word both runs hold alike at stack offset `o0`: its bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_stack_word(f: Frame, s1: MState, s2: MState, o0: int, q: int)
    requires rd64(s1, addr(f, Region::Stack, o0)) is Some, rd64(s1, addr(f, Region::Stack, o0)) == rd64(s2, addr(f, Region::Stack, o0)),
        0 <= q < 8, f.rsp0 + o0 + q < 0x1_0000_0000_0000_0000int, 0 <= f.rsp0 + o0,
    ensures s1.mem[addr(f, Region::Stack, o0 + q)] == s2.mem[addr(f, Region::Stack, o0 + q)],
{
    let a = addr(f, Region::Stack, o0);
    lemma_rd64_eq(s1, s2, a, q);
    lemma_wrap_id(f.rsp0 + o0);
    lemma_wrap_id(f.rsp0 + o0 + q);
    lemma_wrap_id(a + q);
}

/// A public interval of the seeded stack claims bytes both runs agree on.
pub proof fn lemma_seed_stack(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, j: int, o: int)
    requires
        entries(img, b, sym, ret, seed, d, s1, s2), 0 <= j < seed_stack(seed).len(), !seed_stack(seed)[j].2,
        seed_stack(seed)[j].0 <= o < seed_stack(seed)[j].1, -(d as int) <= o < 8 + 8 * seed.stack_args,
    ensures ({
        let f = frame_of(seed, b, ret, s1);
        s1.mem[addr(f, Region::Stack, o)] == s2.mem[addr(f, Region::Stack, o)]
    }),
{
    let f = frame_of(seed, b, ret, s1);
    let pb = seed.pub_bytes@;
    let vs = seed.views@;
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    if j < pb.len() {
        let (l, nb) = pb[j];
        let o0 = l->Stack_0;
        lemma_stack_pub(img, b, sym, ret, seed, d, s1, s2, j, o0, nb, o - o0);
    } else if j < pb.len() + 2 * vs.len() {
        let i = j - pb.len();
        let k = i / 2;
        let len = i % 2 == 1;
        let o0: u64 = if len { vs[k].len->At_0->Stack_0 } else { vs[k].ptr->Stack_0 };
        lemma_view_word(img, b, sym, ret, seed, d, s1, s2, k, o0, len);
        lemma_stack_word(f, s1, s2, o0 as int, o - o0);
    } else {
        lemma_ent_ret(img, b, sym, ret, seed, d, s1, s2);
        lemma_wrap_id(rsp(s1) + 0);
        lemma_stack_word(f, s1, s2, 0, o);
    }
}

/// Every claim of the seed's memory holds of the two entry states.
#[verifier::spinoff_prover]
pub proof fn lemma_seed_mem(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState, rg: Region, o: int)
    requires entries(img, b, sym, ret, seed, d, s1, s2), pub_at(seed_state(seed), rg, o), in_reg(env(img, seed, d), frame_of(seed, b, ret, s1), rg, o),
    ensures ({
        let f = frame_of(seed, b, ret, s1);
        s1.mem[addr(f, rg, o)] == s2.mem[addr(f, rg, o)]
    }),
{
    let a = seed_state(seed);
    let f = frame_of(seed, b, ret, s1);
    let vs = seed.views@;
    let (i, j) = choose|i: int, j: int| #![trigger a.mem[i].ivs[j]]
        0 <= i < a.mem.len() && a.mem[i].region == rg && 0 <= j < a.mem[i].ivs.len() && !a.mem[i].ivs[j].2
            && a.mem[i].ivs[j].0 <= o < a.mem[i].ivs[j].1;
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_views_len(seed);
    if i == 0 {
        lemma_seed_stack(img, b, sym, ret, seed, d, s1, s2, j, o);
    } else {
        let k = i - 1;
        assert(rg == Region::View(k as u64));
        assert(!vs[k].secret);
        lemma_ent_view(img, b, sym, ret, seed, d, s1, s2, k);
        lemma_ent_view_byte(img, b, sym, ret, seed, d, s1, s2, k, o);
    }
}

/// The seed's length ranges hold: a fixed size is the length, and a length at a location is below `user_top`.
pub proof fn lemma_seed_lens(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures lens_ok(frame_of(seed, b, ret, s1), seed_state(seed).lens),
{
    let f = frame_of(seed, b, ret, s1);
    let l = seed_state(seed).lens;
    let vs = seed.views@;
    lemma_frame_of(seed, b, ret, s1);
    reveal(lens_ok);
    assert forall|k: int| 0 <= k < l.len() implies (#[trigger] l[k]).0 <= f.views[k].1 <= l[k].1
        && f.views[k].1 < 0x1_0000_0000_0000_0000int by {
        lemma_ent_view(img, b, sym, ret, seed, d, s1, s2, k);
        lemma_va(s1, vs[k]);
    }
}

/// The entry: the seed's state describes both entry states and relates them (`sound::entry_sound`).
#[verifier::spinoff_prover]
pub proof fn lemma_entry(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entries(img, b, sym, ret, seed, d, s1, s2),
    ensures rel(env(img, seed, d), frame_of(seed, b, ret, s1), seed_state(seed), s1, s2),
{
    let e = env(img, seed, d);
    let f = frame_of(seed, b, ret, s1);
    let a = seed_state(seed);
    let vs = seed.views@;
    lemma_frame_eq(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_ok(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_basic(img, b, sym, ret, seed, d, s1, s2);
    lemma_ent_image(img, b, sym, ret, seed, d, s1, s2);
    lemma_entry_frame(img, b, sym, ret, seed, d, s1);
    lemma_entry_frame(img, b, sym, ret, seed, d, s2);
    lemma_regs_views(img, b, sym, ret, seed, d, s1, s2, vs.len());
    lemma_seed_lens(img, b, sym, ret, seed, d, s1, s2);
    assert(wf(a));
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] a.gpr[k], s1.gpr[k]) && val_ok(f, a.gpr[k], s2.gpr[k])
        && lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]) by {
        assert(reg_ok(f, a.gpr[k], s1.gpr[k], s2.gpr[k]));
    }
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_ok(e, f, #[trigger] a.stk[j], s1) && slot_ok(e, f, a.stk[j], s2)
        && slot_eq(e, f, a.stk[j], s1, s2) by {
        lemma_seed_slots(img, b, sym, ret, seed, d, s1, s2, j);
    }
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a.xmm[k], s1.xmm[k], s2.xmm[k]) by {
        assert forall|j: int| #![trigger byte_of(s1.xmm[k] as int, j)] 0 <= j < 16 && !bit16(a.xmm[k], j)
            implies byte_of(s1.xmm[k] as int, j) == byte_of(s2.xmm[k] as int, j) by {
            lemma_bit16_ff(j);
        }
    }
    assert forall|rg: Region, o: int| #[trigger] pub_at(a, rg, o) && in_reg(e, f, rg, o) implies s1.mem[addr(f, rg, o)] == s2.mem[addr(f, rg, o)] by {
        lemma_seed_mem(img, b, sym, ret, seed, d, s1, s2, rg, o);
    }
    assert(desc(e, f, a, s1));
    assert(desc(e, f, a, s2));
}

pub proof fn lemma_entry_sound(img: Image, seed: Seed, d: nat)
    ensures entry_sound(img, seed, d),
{
    assert forall|b: u64, sym: u64, ret: u64, s1: MState, s2: MState| #![trigger entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2)
        implies rel(env(img, seed, d), frame_of(seed, b, ret, s1), seed_state(seed), s1, s2) by {
        reveal(entries);
        lemma_entry(img, b, sym, ret, seed, d, s1, s2);
    }
}

} // verus!
