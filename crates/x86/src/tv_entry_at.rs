//! Parameters in memory by a shape (docs/x86/design.md §8.3): what a `&T` refers to, and a by-value one that psABI passes as the address of a
//! copy the caller made. The bytes are a region of `z` bytes the call only reads: a row that writes to its copy is refused.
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
use crate::tv_entry_sig::{Par, SHAPE_DEPTH, WIT_BYTES};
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

/// The type of the bytes: a by-value parameter's own, or what the reference refers to.
pub open spec fn at_ty(m: MirCrate, t: Ty, own: bool) -> Ty { if own { t } else { shared_to(m, t)->Some_0 } }

/// `t` is passed as an address of `z` bytes, and `sh` says exactly what they hold.
#[verifier::opaque]
pub open spec fn at_is(m: MirCrate, t: Ty, z: u64, sh: Sh, own: bool) -> bool {
    let p = at_ty(m, t, own);
    &&& if own { pass_mode(m, t) == Some(Mode::Indirect) } else { shared_to(m, t) is Some && fat(m, p) == Some(false) }
    &&& strip_pat(m, strip_pat(m, p)) == strip_pat(m, p)
    &&& 0 < z <= WIT_BYTES && size_of(m, strip_pat(m, p), tfuel(m)) == Some(z as nat)
    &&& align_of(m, strip_pat(m, p), tfuel(m)) matches Some(al) && (al == 1 || al == 2 || al == 4 || al == 8 || al == 16)
    &&& sh_right(m, p, sh) && sh_exact(m, p, sh)
}

/// The parts of `at_is` that do not speak of values.
pub proof fn lemma_at_is(m: MirCrate, t: Ty, z: u64, sh: Sh, own: bool)
    requires at_is(m, t, z, sh, own),
    ensures
        0 < z <= WIT_BYTES, !is_mut_ref(m, t), !is_mut_ref(m, strip_pat(m, t)), pass_mode(m, strip_pat(m, t)) == pass_mode(m, t),
        pass_mode(m, t) == Some(if own { Mode::Indirect } else { Mode::One(8) }), own ==> size_of(m, strip_pat(m, t), tfuel(m)) == Some(z as nat),
        !own ==> strip_pat(m, t) == t && shared_to(m, t) is Some && size_of(m, t, tfuel(m)) == Some(8nat),
        align_of(m, strip_pat(m, at_ty(m, t, own)), tfuel(m)) matches Some(al) && (al == 1 || al == 2 || al == 4 || al == 8 || al == 16),
{
    reveal(at_is);
}

/// `t` behind an address, if its shape is exact.
pub fn x_at(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize, own: bool, Ghost(b): Ghost<Body>, Ghost(j): Ghost<int>) -> (r: Option<Par>)
    requires tabs_ok(*m, *tb), t == b.locals@[j + 1].ty, tf == tfuel(*m),
    ensures r matches Some(q) ==> par_is(*m, b, j, q),
{
    let p = if own {
        match x_pass(m, tb, t, tf) { Some(RM::Area) => t, _ => return None }
    } else {
        match t_rigid(m, tb, t) { Some(RigidTy::Ref(_, p, Mutability::Not)) => *p, _ => return None }
    };
    if !own { match x_fat(m, tb, p) { Some(false) => {}, _ => return None } }
    let s = x_strip(m, tb, p);
    if x_strip(m, tb, s) != s { return None; }
    let z = match x_size(m, tb, s, tf) { Some(z) => z as u64, None => return None };
    let al = match x_align(m, tb, s, tf) { Some(al) => al, None => return None };
    if z == 0 || z > WIT_BYTES || !(al == 1 || al == 2 || al == 4 || al == 8 || al == 16) { return None; }
    let sh = x_shape(m, tb, p, tf, SHAPE_DEPTH);
    if !x_exact(m, tb, p, &sh, tf) { return None; }
    proof { reveal(at_is); }
    Some(Par::At { z, sh, own })
}

/// `repr` and `holds` agree on the bytes at the address.
proof fn lemma_at_repr(m: MirCrate, t: Ty, z: u64, sh: Sh, own: bool, v: Val, rd: spec_fn(int) -> u8, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires at_is(m, t, z, sh, own),
    ensures repr(m, strip_pat(m, at_ty(m, t, own)), v, rd, 0, mem, ok) == holds(sh, v, rd, 0),
{
    reveal(at_is);
    let p = at_ty(m, t, own);
    assert(repr(m, strip_pat(m, p), v, rd, 0, mem, ok) == repr(m, p, v, rd, 0, mem, ok)) by { reveal_with_fuel(repr, 1); }
    if holds(sh, v, rd, 0) { assert(repr(m, p, v, rd, 0, mem, ok)); }
}

/// `repr` of a `&T`: its bytes hold the value by the shape, in an allowed region.
#[verifier::spinoff_prover]
proof fn lemma_ref_at(m: MirCrate, t: Ty, z: u64, sh: Sh, v: Val, rd: spec_fn(int) -> u8, a: u64, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires at_is(m, t, z, sh, false), rd_le(rd, 0, 8) == a,
    ensures ({
        let al = align_of(m, strip_pat(m, at_ty(m, t, false)), tfuel(m))->Some_0;
        repr(m, t, v, rd, 0, mem, ok) == (v matches Val::Shr(u) && holds(sh, *u, mem_rd(mem, a as int), 0) && pointee_ok(mem, ok, a as int, z as int, al as int))
    }),
{
    hide(rd_le);
    hide(pointee_ok);
    let p = at_ty(m, t, false);
    lemma_at_is(m, t, z, sh, false);
    let s = strip_pat(m, p);
    let len = rd_le(rd, 8, 8);
    assert(fat(m, p) == Some(false) && size_of(m, s, tfuel(m)) == Some(z as nat) && strip_pat(m, s) == s) by { reveal(at_is); }
    assert(!(rigid(m, s) matches Some(RigidTy::Slice(_))) && !(rigid(m, s) matches Some(RigidTy::Str)));
    if v is Shr {
        let u = *v->Shr_0;
        lemma_at_repr(m, t, z, sh, false, u, mem_rd(mem, a as int), mem, ok);
        assert(fat(m, s) == fat(m, p));
        assert(repr(m, t, v, rd, 0, mem, ok) == pointee_repr(m, p, u, a as int, len, mem, ok, ok));
    }
}

/// What an entry says of such an argument: its bytes hold it, in a region off the call's stack and the result area.
#[verifier::spinoff_prover]
pub proof fn lemma_entry_at(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), ps[j] is At,
    ensures
        sl[j] is Unit, rg_ok(rg_of(hid(rk), ps, j), lay, s), inst_body(w.m, i) matches Some(b) && rg_clear(w, b, lay, rg_of(hid(rk), ps, j), s),
        ({
            let rd = mem_rd(s.mem, s.gpr[arg_reg(regs(hid(rk), ps, j as nat))] as int);
            if ps[j]->At_own { holds(ps[j]->At_sh, args[j], rd, 0) } else { args[j] matches Val::Shr(u) && holds(ps[j]->At_sh, *u, rd, 0) }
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
    let (z, sh, own) = (ps[j]->At_z, ps[j]->At_sh, ps[j]->At_own);
    assert(par_is(w.m, b, j, ps[j]));
    lemma_at_is(w.m, t, z, sh, own);
    lemma_zst_slot(w, i, args, sl, j);
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    let st = cursor(w.m, b, b.arg_count as nat).1;
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    assert(owned_ok(w, b, lay, st, s, j));
    let g = rg_of(hid(rk), ps, j);
    let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, t, own)), tfuel(w.m))->Some_0;
    let a = s.gpr[arg_reg(r)];
    lemma_at_rep(w, b, lay, args[j], sl[j], j as nat, s, z, sh, own, r);
    assert(rg_len(g, s) * g.w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
    if own {
        lemma_own_region(w, b, lay, st, s, g, j, t, z, al as int);
    } else {
        lemma_region(w, b, lay, st, s, g, al as int);
    }
}

/// The caller's copy is a region like a shared one.
proof fn lemma_own_region(w: World, b: Body, lay: Layout, st: nat, s: MState, g: Rg, j: int, t: Ty, z: u64, al: int)
    requires
        stack_ok(w.img, lay, st, s), lay.rsp == s.gpr[4], g.p < 16, g.w == 1, !g.x, g.len == RLen::Fix(z), g.arg == j, z > 0,
        lay.ptrs.len() == b.arg_count + 1, 0 <= j < b.arg_count, lay.ptrs[j] == seq![s.gpr[g.p as int]], t == b.locals@[j + 1].ty,
        pass_mode(w.m, t) == Some(Mode::Indirect), pass_mode(w.m, strip_pat(w.m, t)) == pass_mode(w.m, t), !is_mut_ref(w.m, strip_pat(w.m, t)),
        size_of(w.m, strip_pat(w.m, t), tfuel(w.m)) == Some(z as nat), owned_ok(w, b, lay, st, s, j),
        pointee_ok(s.mem, |a: int, n: int| true, s.gpr[g.p as int] as int, z as int, al),
    ensures rg_ok(g, lay, s), rg_clear(w, b, lay, g, s),
{
    let p = s.gpr[g.p as int];
    assert(rg_len(g, s) * g.w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
    assert(excl(w.m, b, lay.ptrs, j) == Some((p as int, z as int)));
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !crate::tv_sym::own(lay, a) by {
        let k = a - p;
        assert(wrap(p + k) == a);
        assert(s.mem.dom().contains(wrap(p + k)));
    }
    assert(clear(w.m, b, lay.ptrs, p as int, z as int, j));
}

/// `arg_rep` of such a parameter, from its word.
#[verifier::spinoff_prover]
proof fn lemma_at_rep(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, z: u64, sh: Sh, own: bool, r: nat)
    requires at_is(w.m, b.locals@[j + 1int].ty, z, sh, own), arg_places(w.m, b, j) == seq![ArgAt::Reg(arg_reg(r))],
    ensures ({
        let a = s.gpr[arg_reg(r)];
        let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, b.locals@[j + 1int].ty, own)), tfuel(w.m))->Some_0;
        let rd = mem_rd(s.mem, a as int);
        arg_rep(w, b, lay, v, slot, j, s) == {
            &&& lay.ptrs[j as int] == seq![a]
            &&& if own { pointee_ok(s.mem, |a: int, n: int| true, a as int, z as int, al as int) && holds(sh, v, rd, 0) } else {
                &&& pointee_ok(s.mem, shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1), a as int, z as int, al as int)
                &&& v matches Val::Shr(u) && holds(sh, *u, rd, 0)
            }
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
    lemma_at_is(w.m, t, z, sh, own);
    if own {
        lemma_at_repr(w.m, t, z, sh, own, v, mem_rd(s.mem, a as int), s.mem, ok);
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
        ps[j] is At, wit_at(v, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs),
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
    let (z, sh, own) = (ps[j]->At_z, ps[j]->At_sh, ps[j]->At_own);
    let t = b.locals@[j + 1].ty;
    assert(par_is(w.m, b, j, ps[j])) by { reveal(par_is_all); }
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_at_is(w.m, t, z, sh, own);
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
    if !own { lemma_witness_clear(w, b, lay, ps, rk, rsp, a as int, z as int, -1); }
    let al = align_of(w.m, strip_pat(w.m, at_ty(w.m, t, own)), tfuel(w.m))->Some_0;
    lemma_al(a, al);
    assert((shared_ok(w, b, lay, 0))(a as int, z as int) || own);
    lemma_at_rep(w, b, lay, v, slot, j as nat, s, z, sh, own, r);
}

proof fn lemma_al(a: u64, al: nat)
    requires a % 16 == 0, al == 1 || al == 2 || al == 4 || al == 8 || al == 16,
    ensures a as int % al as int == 0,
{
    if al == 1 {} else if al == 2 { assert(a % 2 == 0); } else if al == 4 { assert(a % 4 == 0); } else if al == 8 { assert(a % 8 == 0); }
}

} // verus!
