//! Parameters in memory by a shape (docs/x86/design.md §8.5): what a `&T` or a `&mut T` refers to, and a by-value one that psABI passes as the
//! address of a copy the caller made. The bytes are a region of `z` bytes; the last two are the callee's to write, and at the return a `&mut`'s
//! hold the final value of its slot.
#[cfg(verus_keep_ghost)]
use crate::abi::{arg_rep, entry_rel, owned_ok, shared_ok, stack_ok, World};
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_entry::*;
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sat::*;
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::*;
use crate::tv_entry_sig::{AtK, Par, SHAPE_DEPTH, WIT_BYTES};
use crate::tv_exact::x_exact;
#[cfg(verus_keep_ghost)]
use crate::tv_exact::sh_exact;
use crate::tv_layout::{x_shape, Sh};
#[cfg(verus_keep_ghost)]
use crate::tv_layout::{holds, sh_right};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_mode::{x_align, x_fat, x_pass, x_size, x_strip, RM};
#[cfg(verus_keep_ghost)]
use crate::tv_par::{reads, src_is, zero_rd, Src, ZEROS};
#[cfg(verus_keep_ghost)]
use crate::tv_ret::RK;
#[cfg(verus_keep_ghost)]
use crate::tv_term::bmod;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use ctmir::eval_tab::{t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
use vstd::prelude::*;

verus! {

/// `t` is `&mut p`.
pub open spec fn mut_to(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) { Some(RigidTy::Ref(_, p, Mutability::Mut)) => Some(p), _ => None }
}

/// The type of the bytes: a by-value parameter's own, or what the reference refers to.
pub open spec fn at_ty(m: MirCrate, t: Ty, k: AtK) -> Ty { match k { AtK::Own => t, AtK::Shr => shared_to(m, t)->Some_0, AtK::Mut => mut_to(m, t)->Some_0 } }

/// `t` is passed as an address of `z` bytes, and `sh` says exactly what they hold.
#[verifier::opaque]
pub open spec fn at_is(m: MirCrate, t: Ty, z: u64, sh: Sh, k: AtK) -> bool {
    let p = at_ty(m, t, k);
    &&& match k { AtK::Own => pass_mode(m, t) == Some(Mode::Indirect), AtK::Shr => shared_to(m, t) is Some && fat(m, p) == Some(false),
            AtK::Mut => mut_to(m, t) is Some && fat(m, p) == Some(false) }
    &&& strip_pat(m, strip_pat(m, p)) == strip_pat(m, p)
    &&& 0 < z <= WIT_BYTES && size_of(m, strip_pat(m, p), tfuel(m)) == Some(z as nat)
    &&& align_of(m, strip_pat(m, p), tfuel(m)) matches Some(al) && (al == 1 || al == 2 || al == 4 || al == 8 || al == 16)
    &&& sh_right(m, p, sh) && sh_exact(m, p, sh)
}

/// The parts of `at_is` that do not speak of values.
pub proof fn lemma_at_is(m: MirCrate, t: Ty, z: u64, sh: Sh, k: AtK)
    requires at_is(m, t, z, sh, k),
    ensures
        0 < z <= WIT_BYTES, is_mut_ref(m, t) == (k is Mut), is_mut_ref(m, strip_pat(m, t)) == (k is Mut), pass_mode(m, strip_pat(m, t)) == pass_mode(m, t),
        pass_mode(m, t) == Some(if k is Own { Mode::Indirect } else { Mode::One(8) }), k is Own ==> size_of(m, strip_pat(m, t), tfuel(m)) == Some(z as nat),
        !(k is Own) ==> strip_pat(m, t) == t && size_of(m, t, tfuel(m)) == Some(8nat), k is Shr ==> shared_to(m, t) is Some, k is Mut ==> mut_to(m, t) is Some,
        align_of(m, strip_pat(m, at_ty(m, t, k)), tfuel(m)) matches Some(al) && (al == 1 || al == 2 || al == 4 || al == 8 || al == 16),
{
    reveal(at_is);
}

/// `t` behind an address, if its shape is exact.
pub fn x_at(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize, k: AtK, Ghost(b): Ghost<Body>, Ghost(j): Ghost<int>) -> (r: Option<Par>)
    requires tabs_ok(*m, *tb), t == b.locals@[j + 1].ty, tf == tfuel(*m),
    ensures r matches Some(q) ==> par_is(*m, b, j, q),
{
    let p = match k {
        AtK::Own => match x_pass(m, tb, t, tf) { Some(RM::Area) => t, _ => return None },
        AtK::Shr => match t_rigid(m, tb, t) { Some(RigidTy::Ref(_, p, Mutability::Not)) => *p, _ => return None },
        AtK::Mut => match t_rigid(m, tb, t) { Some(RigidTy::Ref(_, p, Mutability::Mut)) => *p, _ => return None },
    };
    if !matches!(k, AtK::Own) { match x_fat(m, tb, p) { Some(false) => {}, _ => return None } }
    let s = x_strip(m, tb, p);
    if x_strip(m, tb, s) != s { return None; }
    let z = match x_size(m, tb, s, tf) { Some(z) => z as u64, None => return None };
    let al = match x_align(m, tb, s, tf) { Some(al) => al, None => return None };
    if z == 0 || z > WIT_BYTES || !(al == 1 || al == 2 || al == 4 || al == 8 || al == 16) { return None; }
    let sh = x_shape(m, tb, p, tf, SHAPE_DEPTH);
    if !x_exact(m, tb, p, &sh, tf) { return None; }
    proof { reveal(at_is); }
    Some(Par::At { z, sh, k })
}

/// `repr` and `holds` agree on the bytes at the address.
pub proof fn lemma_at_repr(m: MirCrate, t: Ty, z: u64, sh: Sh, k: AtK, v: Val, rd: spec_fn(int) -> u8, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires at_is(m, t, z, sh, k),
    ensures repr(m, strip_pat(m, at_ty(m, t, k)), v, rd, 0, mem, ok) == holds(sh, v, rd, 0),
{
    reveal(at_is);
    let p = at_ty(m, t, k);
    assert(repr(m, strip_pat(m, p), v, rd, 0, mem, ok) == repr(m, p, v, rd, 0, mem, ok)) by { reveal_with_fuel(repr, 1); }
    if holds(sh, v, rd, 0) { assert(repr(m, p, v, rd, 0, mem, ok)); }
}

/// What a `&mut T` refers to: its bytes hold the slot by the shape, in an allowed region.
pub proof fn lemma_mut_at(m: MirCrate, t: Ty, z: u64, sh: Sh, v: Val, a: u64, len: nat, mem: Map<u64, u8>, here: spec_fn(int, int) -> bool, ok: spec_fn(int, int) -> bool)
    requires at_is(m, t, z, sh, AtK::Mut),
    ensures ({
        let p = at_ty(m, t, AtK::Mut);
        let al = align_of(m, strip_pat(m, p), tfuel(m))->Some_0;
        &&& rigid(m, t)->Some_0->Ref_1 == p && rigid(m, strip_pat(m, t))->Some_0->Ref_1 == p
        &&& pointee_repr(m, p, v, a as int, len, mem, here, ok) == (holds(sh, v, mem_rd(mem, a as int), 0) && pointee_ok(mem, here, a as int, z as int, al as int))
        &&& mut_len(m, t, len as u64) == z
    }),
{
    hide(rd_le);
    hide(pointee_ok);
    let p = at_ty(m, t, AtK::Mut);
    lemma_at_is(m, t, z, sh, AtK::Mut);
    let s = strip_pat(m, p);
    assert(fat(m, p) == Some(false) && size_of(m, s, tfuel(m)) == Some(z as nat) && strip_pat(m, s) == s) by { reveal(at_is); }
    assert(!(rigid(m, s) matches Some(RigidTy::Slice(_))) && !(rigid(m, s) matches Some(RigidTy::Str)));
    lemma_at_repr(m, t, z, sh, AtK::Mut, v, mem_rd(mem, a as int), mem, ok);
    assert(fat(m, s) == fat(m, p));
}

/// `repr` of a `&T`: its bytes hold the value by the shape, in an allowed region.
#[verifier::spinoff_prover]
proof fn lemma_ref_at(m: MirCrate, t: Ty, z: u64, sh: Sh, v: Val, rd: spec_fn(int) -> u8, a: u64, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires at_is(m, t, z, sh, AtK::Shr), rd_le(rd, 0, 8) == a,
    ensures ({
        let al = align_of(m, strip_pat(m, at_ty(m, t, AtK::Shr)), tfuel(m))->Some_0;
        repr(m, t, v, rd, 0, mem, ok) == (v matches Val::Shr(u) && holds(sh, *u, mem_rd(mem, a as int), 0) && pointee_ok(mem, ok, a as int, z as int, al as int))
    }),
{
    hide(rd_le);
    hide(pointee_ok);
    let p = at_ty(m, t, AtK::Shr);
    lemma_at_is(m, t, z, sh, AtK::Shr);
    let s = strip_pat(m, p);
    let len = rd_le(rd, 8, 8);
    assert(fat(m, p) == Some(false) && size_of(m, s, tfuel(m)) == Some(z as nat) && strip_pat(m, s) == s) by { reveal(at_is); }
    assert(!(rigid(m, s) matches Some(RigidTy::Slice(_))) && !(rigid(m, s) matches Some(RigidTy::Str)));
    if v is Shr {
        let u = *v->Shr_0;
        lemma_at_repr(m, t, z, sh, AtK::Shr, u, mem_rd(mem, a as int), mem, ok);
        assert(fat(m, s) == fat(m, p));
        assert(repr(m, t, v, rd, 0, mem, ok) == pointee_repr(m, p, u, a as int, len, mem, ok, ok));
    }
}

/// The value of such a parameter: the pointee of a reference, the slot of a `&mut`.
pub open spec fn at_val(k: AtK, v: Val, slot: Val) -> Val { match k { AtK::Own => v, AtK::Shr => *v->Shr_0, AtK::Mut => slot } }

/// What an entry says of such an argument: its bytes hold it, in a region off the call's stack.
#[verifier::spinoff_prover]
pub proof fn lemma_entry_at(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), ps[j] is At,
    ensures
        !is_mut(ps[j]) ==> sl[j] is Unit, rg_ok(rg_of(hid(rk), ps, j), lay, s),
        inst_body(w.m, i) matches Some(b) && rg_clear(w, b, lay, rg_of(hid(rk), ps, j), s)
            && (is_own(ps[j]) ==> excl(w.m, b, lay.ptrs, j) == Some((s.gpr[rg_of(hid(rk), ps, j).p as int] as int, ps[j]->At_z as int))),
        ({
            let rd = mem_rd(s.mem, s.gpr[arg_reg(regs(hid(rk), ps, j as nat))] as int);
            &&& ps[j]->At_k is Shr ==> args[j] is Shr
            &&& holds(ps[j]->At_sh, at_val(ps[j]->At_k, args[j], sl[j]), rd, 0)
        }),
{
    hide(repr);
    hide(arg_rep);
    hide(cursor);
    hide(arg_places);
    hide(regs);
    hide(ret_is);
    hide(owned_ok);
    let b = inst_body(w.m, i)->Some_0;
    let t = b.locals@[j + 1].ty;
    let (z, sh, k) = (ps[j]->At_z, ps[j]->At_sh, ps[j]->At_k);
    assert(par_is(w.m, b, j, ps[j]));
    lemma_at_is(w.m, t, z, sh, k);
    if !(k is Mut) { lemma_zst_slot(w, i, args, sl, j); }
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    let st = cursor(w.m, b, b.arg_count as nat).1;
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    assert(owned_ok(w, b, lay, st, s, j));
    let g = rg_of(hid(rk), ps, j);
    let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, t, k)), tfuel(w.m))->Some_0;
    let a = s.gpr[arg_reg(r)];
    lemma_at_rep(w, b, lay, args[j], sl[j], j as nat, s, z, sh, k, r);
    assert(rg_len(g, s) * g.w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
    if k is Shr {
        lemma_region(w, b, lay, st, s, g, al as int);
    } else {
        lemma_own_region(w, b, lay, st, s, g, j, t, z, sh, k, al as int);
    }
}

/// The pointee of a `&mut` at the return, `v` by the shape in the memory `mem`.
pub proof fn lemma_exit_mut(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int, v: Val,
    mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), 0 <= j < ps.len(), is_mut(ps[j]), mem.dom() == s.mem.dom(),
        holds(ps[j]->At_sh, v, mem_rd(mem, lay.ptrs[j][0] as int), 0),
    ensures
        inst_body(w.m, i) matches Some(b) && pointee_repr(w.m, rigid(w.m, strip_pat(w.m, b.locals@[j + 1].ty))->Some_0->Ref_1, v,
            lay.ptrs[j][0] as int, lay.ptrs[j][1] as nat, mem, |a: int, n: int| true, ok),
{
    hide(arg_rep);
    hide(cursor);
    hide(arg_places);
    hide(regs);
    hide(ret_is);
    hide(pointee_repr);
    let b = inst_body(w.m, i)->Some_0;
    let t = b.locals@[j + 1].ty;
    let (z, sh, k) = (ps[j]->At_z, ps[j]->At_sh, ps[j]->At_k);
    assert(par_is(w.m, b, j, ps[j]));
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    lemma_at_rep(w, b, lay, args[j], sl[j], j as nat, s, z, sh, k, r);
    lemma_mut_at(w.m, t, z, sh, v, lay.ptrs[j][0], lay.ptrs[j][1] as nat, mem, |a: int, n: int| true, ok);
}

/// The region the callee may write behind such an address.
pub proof fn lemma_at_excl(m: MirCrate, b: Body, ptrs: Seq<Seq<u64>>, j: int, z: u64, sh: Sh, k: AtK)
    requires at_is(m, b.locals@[j + 1].ty, z, sh, k), 0 <= j < b.arg_count,
    ensures excl(m, b, ptrs, j) == if k is Shr { None } else { Some((ptrs[j][0] as int, z as int)) },
{
    let t = b.locals@[j + 1].ty;
    lemma_at_is(m, t, z, sh, k);
    if k is Mut { lemma_mut_at(m, t, z, sh, arbitrary(), 0, ptrs[j][1] as nat, arbitrary(), |a: int, n: int| true, |a: int, n: int| true); }
}

/// The caller's copy, or what a `&mut` refers to, is an exclusive region.
proof fn lemma_own_region(w: World, b: Body, lay: Layout, st: nat, s: MState, g: Rg, j: int, t: Ty, z: u64, sh: Sh, k: AtK, al: int)
    requires
        stack_ok(w.img, lay, st, s), lay.rsp == s.gpr[4], g.p < 16, g.w == 1, g.x, g.len == RLen::Fix(z), g.arg == j, z > 0,
        lay.ptrs.len() == b.arg_count + 1, 0 <= j < b.arg_count, lay.ptrs[j] == seq![s.gpr[g.p as int]], t == b.locals@[j + 1].ty,
        at_is(w.m, t, z, sh, k), !(k is Shr), owned_ok(w, b, lay, st, s, j),
        pointee_ok(s.mem, |a: int, n: int| true, s.gpr[g.p as int] as int, z as int, al),
    ensures rg_ok(g, lay, s), rg_clear(w, b, lay, g, s), excl(w.m, b, lay.ptrs, j) == Some((s.gpr[g.p as int] as int, z as int)),
{
    hide(excl);
    let p = s.gpr[g.p as int];
    assert(rg_len(g, s) * g.w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
    lemma_at_excl(w.m, b, lay.ptrs, j, z, sh, k);
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !crate::tv_sym::own(lay, a) && s.wr.contains(a) && !(lay.rsp <= a < lay.rsp + 8) by {
        let o = a - p;
        assert(wrap(p + o) == a);
        assert(s.mem.dom().contains(wrap(p + o)));
        assert(s.wr.contains(wrap(p + o)));
    }
    assert(clear(w.m, b, lay.ptrs, p as int, z as int, j));
}

/// `arg_rep` of such a parameter, from its word.
#[verifier::spinoff_prover]
proof fn lemma_at_rep(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, z: u64, sh: Sh, k: AtK, r: nat)
    requires at_is(w.m, b.locals@[j + 1int].ty, z, sh, k), arg_places(w.m, b, j) == seq![ArgAt::Reg(arg_reg(r))],
    ensures ({
        let a = s.gpr[arg_reg(r)];
        let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, b.locals@[j + 1int].ty, k)), tfuel(w.m))->Some_0;
        let rd = mem_rd(s.mem, a as int);
        arg_rep(w, b, lay, v, slot, j, s) == {
            &&& lay.ptrs[j as int] == seq![a]
            &&& if k is Shr {
                &&& pointee_ok(s.mem, shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1), a as int, z as int, al as int)
                &&& v matches Val::Shr(u) && holds(sh, *u, rd, 0)
            } else { pointee_ok(s.mem, |a: int, n: int| true, a as int, z as int, al as int) && holds(sh, at_val(k, v, slot), rd, 0) }
        }
    }),
{
    hide(repr);
    hide(shared_ok);
    hide(cursor);
    hide(arg_places);
    hide(pass_mode);
    hide(pointee_ok);
    let t = b.locals@[j + 1int].ty;
    let a = s.gpr[arg_reg(r)];
    let ok = shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1);
    lemma_at_is(w.m, t, z, sh, k);
    if k is Own {
        lemma_at_repr(w.m, t, z, sh, k, v, mem_rd(s.mem, a as int), s.mem, ok);
    } else if k is Mut {
        lemma_mut_at(w.m, t, z, sh, slot, a, 0, s.mem, |a: int, n: int| true, ok);
    } else {
        let rd = value_rd(Mode::One(8), a, 0);
        assert(rd_le(rd, 0, 8) == a) by {
            lemma_reg_le(a, 8, 8, 0);
            vstd::arithmetic::div_mod::lemma_small_mod(a as nat, bmod(8));
        }
        lemma_ref_at(w.m, t, z, sh, v, rd, a, s.mem, ok);
    }
}

// ---- the witness ----

/// The witness's address of such a parameter is allowed, and the zeros there hold its value.
#[verifier::spinoff_prover]
pub proof fn lemma_witness_at(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        ps[j] is At, wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs),
        lay.ptrs == wit_ptrs(hid(rk), ps, vs), lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8, zero_from(s.mem, rsp + 8),
        forall|a: u64| #[trigger] s.mem.dom().contains(a), cursor(w.m, b, b.arg_count as nat).1 == 0, wit_lay(lay, ps, rk, rsp),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(arg_rep);
    hide(ret_is);
    hide(cursor);
    hide(arg_places);
    hide(clear);
    hide(holds);
    let (z, sh, k) = (ps[j]->At_z, ps[j]->At_sh, ps[j]->At_k);
    let t = b.locals@[j + 1].ty;
    assert(par_is(w.m, b, j, ps[j])) by { reveal(par_is_all); }
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_at_is(w.m, t, z, sh, k);
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    lemma_regs_mono(hid(rk), ps, (j + 1) as nat, ps.len());
    assert(regs(hid(rk), ps, (j + 1) as nat) == r + nregs(ps[j]));
    let a = s.gpr[arg_reg(r)];
    assert(a == vs[r as int]);
    assert(lay.ptrs[j] =~= seq![a]);
    let rd = mem_rd(s.mem, a as int);
    assert(zero_rd(rd)) by {
        assert forall|i: int| 0 <= i < ZEROS implies #[trigger] rd(i) == 0 by { assert(wrap(a + i) == a + i); }
    }
    assert(src_is(Src::Zero, rd));
    if k is Shr { lemma_witness_clear(w, b, lay, ps, rk, rsp, a as int, z as int, -1); }
    let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, t, k)), tfuel(w.m))->Some_0;
    lemma_al(a, al);
    assert((shared_ok(w, b, lay, 0))(a as int, z as int) || !(k is Shr));
    lemma_at_rep(w, b, lay, v, slot, j as nat, s, z, sh, k, r);
}

proof fn lemma_al(a: u64, al: nat)
    requires a % 16 == 0, al == 1 || al == 2 || al == 4 || al == 8 || al == 16,
    ensures a as int % al as int == 0,
{
    if al == 1 {} else if al == 2 { assert(a % 2 == 0); } else if al == 4 { assert(a % 4 == 0); } else if al == 8 { assert(a % 8 == 0); }
}

} // verus!
