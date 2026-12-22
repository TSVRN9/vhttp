//! The signatures `tv_entry` accepts (docs/x86/design.md §8): parameters that are integers or `bool`s, or shared slices and
//! arrays of integers, or tuples, structs and enums of integers passed in registers (`tv_layout`'s shapes), at most six words, and a result that `tv_layout` reads, in registers, with
//! where psABI §3.2.3 puts each; or in an area of memory whose address comes in rdi before the parameters. Every other signature is refused.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::state::le_bytes;
use crate::tv_mir_int::width;
use crate::tv_exact::x_exact;
#[cfg(verus_keep_ghost)]
use crate::tv_exact::sh_exact;
use crate::tv_mode::{x_align, x_pass, x_ret_mode, x_size, x_strip, RM};
#[cfg(verus_keep_ghost)]
use crate::tv_mode::{mode_of, rm_ok};
use crate::tv_ret::RK;
use crate::tv_layout::{x_shape, Sh};
#[cfg(verus_keep_ghost)]
use crate::tv_layout::{holds, sh_right};
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
#[cfg(verus_keep_ghost)]
use crate::tv_term::bmod;
use ctmir::eval_tab::{t_const_usize, t_inst_body, t_int_ty, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::look::x_tfuel;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// A parameter: an integer or `bool` of so many bits, `&[T]`, or `&[T; N]`, `T` an integer of so many bytes, or a value of
/// a zero-sized type, or a tuple, struct or enum in one or two registers by its shape, or `z` bytes in memory read by a shape, whose
/// address is in a register (`AtK`).
pub enum Par { Int(u8), Slice(u8), Array(u8, u64), Zst, Val { at: RM, sh: Sh }, At { z: u64, sh: Sh, k: AtK } }

/// Bytes behind an address: what a `&T` refers to, a value too large for the registers of which the caller made this copy, or what a `&mut T` refers to.
#[derive(Clone, Copy)]
pub enum AtK { Shr, Own, Mut }

/// The registers a parameter takes.
pub open spec fn nregs(p: Par) -> nat { match p { Par::Slice(_) => 2, Par::Zst => 0, Par::Val { at, .. } => if at is Two { 2 } else { 1 }, _ => 1 } }

/// A shared slice or array.
pub open spec fn is_ref(p: Par) -> bool { p is Slice || p is Array }

/// A parameter whose value, or part of it, is in memory.
pub open spec fn has_rg(p: Par) -> bool { is_ref(p) || p is At }

/// Bytes the callee may write: a copy the caller made, or what a `&mut` refers to.
pub open spec fn is_own(p: Par) -> bool { p matches Par::At { k, .. } && !(k is Shr) }

/// A `&mut` parameter.
pub open spec fn is_mut(p: Par) -> bool { p matches Par::At { k, .. } && k is Mut }

pub fn x_nregs(p: &Par) -> (n: usize)
    ensures n == nregs(*p), n <= 2,
{
    match p { Par::Slice(_) => 2, Par::Zst => 0, Par::Val { at: RM::Two(_, _, _), .. } => 2, _ => 1 }
}

/// The register the hidden pointer to the result area takes.
pub open spec fn hid(rk: RK) -> nat { if rk.at is Area { 1 } else { 0 } }

/// The registers taken before parameter `j`, `h` of them by the hidden pointer.
pub open spec fn regs(h: nat, ps: Seq<Par>, j: nat) -> nat
    decreases j,
{
    if j == 0 { h } else { regs(h, ps, (j - 1) as nat) + nregs(ps[j - 1]) }
}

/// The bytes of an integer or `bool` of `w` bits.
pub open spec fn nbytes(w: u8) -> nat { if w == 1 { 1 } else { (w / 8) as nat } }

/// `e` is an integer type of `z` bytes (not `bool`).
pub open spec fn elem_is(m: MirCrate, e: Ty, z: u8) -> bool {
    &&& z == 1 || z == 2 || z == 4 || z == 8
    &&& int_ty(m, e) matches Some(it) && !(it is Bool) && ctcore::sem::bits(it) == 8 * z
}

/// `t` is `&p`.
pub open spec fn shared_to(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) { Some(RigidTy::Ref(_, p, Mutability::Not)) => Some(p), _ => None }
}

/// Parameter `j` of `b` is a `q`. An array has at least one element (a reference to a zero-sized one need not say where
/// it points).
pub open spec fn par_is(m: MirCrate, b: Body, j: int, q: Par) -> bool {
    let t = b.locals@[j + 1].ty;
    match q {
        Par::Int(w) => {
            &&& int_ty(m, t) matches Some(it) && ctcore::sem::bits(it) == w
            &&& w == 1 || w == 8 || w == 16 || w == 32 || w == 64
            &&& w == 1 <==> int_ty(m, t) == Some(ctcore::syntax::IntTy::Bool)
        },
        Par::Slice(z) => shared_to(m, t) matches Some(p) && (rigid(m, p) matches Some(RigidTy::Slice(e)) && elem_is(m, e, z)),
        Par::Array(z, n) => n > 0 && (shared_to(m, t) matches Some(p) && (rigid(m, p) matches Some(RigidTy::Array(e, c))
            && elem_is(m, e, z) && const_usize(m, c.id) == Some(n))),
        Par::Zst => size_of(m, t, tfuel(m)) == Some(0nat) && !(rigid(m, strip_pat(m, t)) matches Some(RigidTy::Ref(_, _, _)))
            && strip_pat(m, strip_pat(m, t)) == strip_pat(m, t),
        Par::Val { at, sh } => rm_ok(at) && (at is One || at is Two) && val_is(m, t, at, sh),
        Par::At { z, sh, k } => crate::tv_entry_at::at_is(m, t, z, sh, k),
    }
}

/// `t` is a tuple, struct or enum passed as `at`, and `sh` says exactly what its bytes hold.
#[verifier::opaque]
pub open spec fn val_is(m: MirCrate, t: Ty, at: RM, sh: Sh) -> bool {
    &&& rm_ok(at) && (at is One || at is Two) && pass_mode(m, t) == Some(mode_of(at))
    &&& is_agg(m, strip_pat(m, t)) && strip_pat(m, strip_pat(m, t)) == strip_pat(m, t)
    &&& sh_right(m, t, sh) && sh_exact(m, t, sh)
}

/// The parts of `val_is` that do not speak of values.
pub proof fn lemma_val_is(m: MirCrate, t: Ty, at: RM, sh: Sh)
    requires val_is(m, t, at, sh),
    ensures
        rm_ok(at), at is One || at is Two, pass_mode(m, t) == Some(mode_of(at)), is_agg(m, strip_pat(m, t)), strip_pat(m, strip_pat(m, t)) == strip_pat(m, t),
        pass_mode(m, strip_pat(m, t)) == pass_mode(m, t), !is_mut_ref(m, t), !is_mut_ref(m, strip_pat(m, t)),
{
    reveal(val_is);
}

/// Bytes represent a value of `t` exactly when they hold it.
pub proof fn lemma_val_repr(m: MirCrate, t: Ty, at: RM, sh: Sh, v: Val, rd: spec_fn(int) -> u8, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool)
    requires val_is(m, t, at, sh),
    ensures repr(m, strip_pat(m, t), v, rd, 0, mem, ok) == holds(sh, v, rd, 0),
{
    reveal(val_is);
    assert(repr(m, strip_pat(m, t), v, rd, 0, mem, ok) == repr(m, t, v, rd, 0, mem, ok)) by { reveal_with_fuel(repr, 1); }
    if holds(sh, v, rd, 0) { assert(repr(m, t, v, rd, 0, mem, ok)); }
}

/// A tuple, struct or enum.
pub open spec fn is_agg(m: MirCrate, t: Ty) -> bool { rigid(m, t) matches Some(RigidTy::Tuple(_)) || rigid(m, t) matches Some(RigidTy::Adt(_, _)) }

/// The bytes a witness call leaves for each pointee and for the result area.
pub const WIT_BYTES: u64 = 4096;

/// The result area of `rk` is that of a `t`.
pub open spec fn area_is(m: MirCrate, t: Ty, rk: RK) -> bool {
    &&& 0 < rk.z <= WIT_BYTES && size_of(m, t, tfuel(m)) == Some(rk.z as nat)
    &&& align_of(m, t, tfuel(m)) matches Some(al) && (al == 1 || al == 2 || al == 4 || al == 8 || al == 16)
}

/// The result of `b` is in registers, takes none, or is in the area of `rk.z` bytes, and its bytes are read by the shape `rk.sh`.
pub open spec fn ret_is(m: MirCrate, b: Body, rk: RK) -> bool {
    let t = b.locals@[0].ty;
    &&& rm_ok(rk.at) && (rk.at is Area ==> area_is(m, t, rk))
    &&& ret_mode(m, t) == Some(mode_of(rk.at))
    &&& sh_right(m, t, rk.sh)
}

/// `insts[i]` takes the parameters `ps`, all in registers, and returns as `rk` says.
pub open spec fn sig_is(m: MirCrate, i: nat, ps: Seq<Par>, rk: RK) -> bool {
    inst_body(m, i) matches Some(b) && {
        &&& b.spread_arg is None
        &&& b.arg_count == ps.len() && ps.len() <= 6 && ps.len() < b.locals@.len()
        &&& regs(hid(rk), ps, ps.len()) <= 6
        &&& rk.slots == ps.len()
        &&& forall|j: int| 0 <= j < ps.len() ==> par_is(m, b, j, #[trigger] ps[j])
        &&& ret_is(m, b, rk)
    }
}

pub proof fn lemma_widths()
    ensures pow2(1) == 2, pow2(8) == 0x100, pow2(16) == 0x1_0000, pow2(32) == 0x1_0000_0000, pow2(64) == 0x1_0000_0000_0000_0000,
{
    vstd::arithmetic::power2::lemma2_to64();
}

fn x_ret(m: &MirCrate, tb: &Tabs, t: Ty, slots: usize, Ghost(b): Ghost<Body>) -> (r: Option<RK>)
    requires tabs_ok(*m, *tb), b.locals@.len() > 0, t == b.locals@[0].ty,
    ensures r matches Some(rk) ==> rk.slots == slots && ret_is(*m, b, rk),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return None };
    let at = match x_ret_mode(m, tb, t, tf) { None => return None, Some(at) => at };
    let mut z: u64 = 0;
    if let RM::Area = at {
        z = match x_size(m, tb, t, tf) { Some(z) => z as u64, None => return None };
        let al = match x_align(m, tb, t, tf) { Some(al) => al, None => return None };
        if z == 0 || z > WIT_BYTES || !(al == 1 || al == 2 || al == 4 || al == 8 || al == 16) { return None; }
    }
    let sh = x_shape(m, tb, t, tf, SHAPE_DEPTH);
    let unit = match t_rigid(m, tb, t) { Some(RigidTy::Tuple(ts)) => ts.len() == 0, _ => false };
    Some(RK { sh, at, slots, z, unit })
}

/// How deep a type's fields are followed.
pub const SHAPE_DEPTH: usize = 16;

fn x_elem(m: &MirCrate, tb: &Tabs, e: Ty) -> (r: Option<u8>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(z) ==> elem_is(*m, e, z),
{
    let it = match t_int_ty(m, tb, e) { Some(it) => it, None => return None };
    let w = match width(&it) { Some(w) => w, None => return None };
    proof { assert(w == 1 <==> it == ctcore::syntax::IntTy::Bool); }
    if w == 8 { Some(1) } else if w == 16 { Some(2) } else if w == 32 { Some(4) } else if w == 64 { Some(8) } else { None }
}

/// A tuple, struct or enum whose shape is exact, in registers.
fn x_val_par(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize, Ghost(b): Ghost<Body>, Ghost(j): Ghost<int>) -> (r: Option<Par>)
    requires tabs_ok(*m, *tb), t == b.locals@[j + 1].ty, tf == tfuel(*m), is_agg(*m, strip_pat(*m, t)),
    ensures r matches Some(q) ==> par_is(*m, b, j, q),
{
    let at = match x_pass(m, tb, t, tf) { Some(at) => at, None => return None };
    match at { RM::One(_) | RM::Two(_, _, _) => {}, _ => return None }
    let sh = x_shape(m, tb, t, tf, SHAPE_DEPTH);
    if x_strip(m, tb, x_strip(m, tb, t)) != x_strip(m, tb, t) || !x_exact(m, tb, t, &sh, tf) { return None; }
    proof { reveal(val_is); }
    Some(Par::Val { at, sh })
}

fn x_par(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize, Ghost(b): Ghost<Body>, Ghost(j): Ghost<int>) -> (r: Option<Par>)
    requires tabs_ok(*m, *tb), t == b.locals@[j + 1].ty, tf == tfuel(*m),
    ensures r matches Some(q) ==> par_is(*m, b, j, q),
{
    if let Some(it) = t_int_ty(m, tb, t) {
        let w = match width(&it) { Some(w) => w, None => return None };
        proof { assert(w == 1 <==> it == ctcore::syntax::IntTy::Bool); }
        return Some(Par::Int(w));
    }
    if let Some(0) = x_size(m, tb, t, tf) {
        return if matches!(t_rigid(m, tb, x_strip(m, tb, t)), Some(RigidTy::Ref(_, _, _)) | Some(RigidTy::Pat(_, _))) { None } else { Some(Par::Zst) };
    }
    if let Some(RM::Area) = x_pass(m, tb, t, tf) { return crate::tv_entry_at::x_at(m, tb, t, tf, AtK::Own, Ghost(b), Ghost(j)); }
    if matches!(t_rigid(m, tb, x_strip(m, tb, t)), Some(RigidTy::Tuple(_)) | Some(RigidTy::Adt(_, _))) { return x_val_par(m, tb, t, tf, Ghost(b), Ghost(j)); }
    let p = match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => *p,
        Some(RigidTy::Ref(_, _, Mutability::Mut)) => return crate::tv_entry_at::x_at(m, tb, t, tf, AtK::Mut, Ghost(b), Ghost(j)),
        _ => return None,
    };
    match t_rigid(m, tb, p) {
        Some(RigidTy::Slice(e)) => match x_elem(m, tb, *e) { Some(z) => Some(Par::Slice(z)), None => None },
        Some(RigidTy::Array(e, c)) => {
            let z = match x_elem(m, tb, *e) { Some(z) => z, None => return crate::tv_entry_at::x_at(m, tb, t, tf, AtK::Shr, Ghost(b), Ghost(j)) };
            match t_const_usize(m, tb, c.id) { Some(n) => if n > 0 { Some(Par::Array(z, n)) } else { None }, None => None }
        },
        Some(RigidTy::Str) | None => None,
        _ => crate::tv_entry_at::x_at(m, tb, t, tf, AtK::Shr, Ghost(b), Ghost(j)),
    }
}

/// The parameters and the result's place, of a signature this module accepts.
pub fn x_sig(m: &MirCrate, tb: &Tabs, i: usize) -> (r: Option<(Vec<Par>, RK)>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some((ps, rk)) ==> sig_is(*m, i as nat, ps@, rk),
{
    let b = match t_inst_body(m, tb, i) { Some(b) => b, None => return None };
    let n = b.arg_count;
    if b.spread_arg.is_some() || n > 6 || n >= b.locals.len() { return None; }
    let rk = match x_ret(m, tb, b.locals[0].ty, n, Ghost(*b)) { Some(rk) => rk, None => return None };
    let tf = match x_tfuel(m) { Some(f) => f, None => return None };
    let mut ps: Vec<Par> = Vec::new();
    let mut j: usize = 0;
    let mut used: usize = if let RM::Area = rk.at { 1 } else { 0 };
    while j < n
        invariant
            tabs_ok(*m, *tb), tf == tfuel(*m), j <= n, n <= 6, n < b.locals@.len(), ps@.len() == j, used == regs(hid(rk), ps@, j as nat), used <= 6,
            forall|k: int| 0 <= k < j ==> par_is(*m, *b, k, #[trigger] ps@[k]),
        decreases n - j,
    {
        let q = match x_par(m, tb, b.locals[j + 1].ty, tf, Ghost(*b), Ghost(j as int)) { Some(q) => q, None => return None };
        let c: usize = x_nregs(&q);
        if used + c > 6 { return None; }
        let ghost old_ps = ps@;
        ps.push(q);
        proof { lemma_regs_prefix(hid(rk), old_ps, ps@, j as nat); }
        used += c;
        j += 1;
    }
    Some((ps, rk))
}

proof fn lemma_regs_prefix(h: nat, a: Seq<Par>, b: Seq<Par>, j: nat)
    requires j <= a.len() <= b.len(), forall|k: int| 0 <= k < a.len() ==> a[k] == #[trigger] b[k],
    ensures regs(h, a, j) == regs(h, b, j),
    decreases j,
{
    if j > 0 {
        lemma_regs_prefix(h, a, b, (j - 1) as nat);
        assert(a[j - 1] == b[j - 1]);
    }
}

/// The registers before a parameter only grow, so every one is within those of all.
pub proof fn lemma_regs_mono(h: nat, ps: Seq<Par>, i: nat, j: nat)
    requires i <= j,
    ensures regs(h, ps, i) <= regs(h, ps, j),
    decreases j - i,
{
    if i < j { lemma_regs_mono(h, ps, i, (j - 1) as nat); }
}

/// The pass mode of an integer parameter, and that it is no reference.
pub proof fn lemma_par(m: MirCrate, b: Body, j: int, w: u8)
    requires par_is(m, b, j, Par::Int(w)),
    ensures ({
        let t = b.locals@[j + 1].ty;
        &&& strip_pat(m, t) == t && !is_mut_ref(m, t) && !(rigid(m, t) matches Some(RigidTy::Ref(_, _, _)))
        &&& pass_mode(m, t) == Some(Mode::One(nbytes(w)))
        &&& size_of(m, t, tfuel(m)) == Some(nbytes(w))
    }),
{
}

/// The pass mode of a shared slice (two words) or array (one).
pub proof fn lemma_par_ref(m: MirCrate, b: Body, j: int, q: Par)
    requires par_is(m, b, j, q), is_ref(q),
    ensures ({
        let t = b.locals@[j + 1].ty;
        &&& strip_pat(m, t) == t && !is_mut_ref(m, t) && shared_to(m, t) is Some
        &&& strip_pat(m, shared_to(m, t)->Some_0) == shared_to(m, t)->Some_0
        &&& pass_mode(m, t) == Some(if q is Slice { Mode::Two(8, 8, 8) } else { Mode::One(8) })
        &&& size_of(m, t, tfuel(m)) == Some(if q is Slice { 16nat } else { 8nat })
    }),
{
    let t = b.locals@[j + 1].ty;
    let p = shared_to(m, t)->Some_0;
    assert(fat(m, p) == Some(q is Slice));
}

/// Every parameter takes one or two registers, in `lemma_par`'s or `lemma_par_ref`'s mode.
pub proof fn lemma_par_any(m: MirCrate, b: Body, j: int, q: Par)
    requires par_is(m, b, j, q),
    ensures
        is_mut_ref(m, b.locals@[j + 1].ty) == is_mut(q), is_mut_ref(m, strip_pat(m, b.locals@[j + 1].ty)) == is_mut(q),
        pass_mode(m, strip_pat(m, b.locals@[j + 1].ty)) == pass_mode(m, b.locals@[j + 1].ty),
        pass_mode(m, b.locals@[j + 1].ty) == Some(match q {
            Par::Zst => Mode::Ignore,
            Par::Int(w) => Mode::One(nbytes(w)),
            Par::Slice(_) => Mode::Two(8, 8, 8),
            Par::Array(_, _) => Mode::One(8),
            Par::Val { at, .. } => mode_of(at),
            Par::At { k, .. } => if k is Own { Mode::Indirect } else { Mode::One(8) },
        }),
{
    match q {
        Par::Int(w) => lemma_par(m, b, j, w),
        Par::Zst => {},
        Par::Val { at, sh } => lemma_val_is(m, b.locals@[j + 1].ty, at, sh),
        Par::At { z, sh, k } => crate::tv_entry_at::lemma_at_is(m, b.locals@[j + 1].ty, z, sh, k),
        _ => lemma_par_ref(m, b, j, q),
    }
}

/// With such parameters only, `j`'s words are in the argument registers from `regs` on.
pub proof fn lemma_cursor(m: MirCrate, b: Body, ps: Seq<Par>, rk: RK, j: nat)
    requires
        ret_is(m, b, rk), j <= ps.len(), regs(hid(rk), ps, ps.len()) <= 6,
        forall|k: int| 0 <= k < ps.len() ==> par_is(m, b, k, #[trigger] ps[k]),
    ensures cursor(m, b, j) == (regs(hid(rk), ps, j), 0nat),
    decreases j,
{
    hide(cursor);
    hide(par_is);
    hide(pass_mode);
    if j == 0 { reveal_with_fuel(cursor, 1); assert(ret_mode(m, b.locals@[0].ty) == Some(mode_of(rk.at))); }
    if j > 0 {
        lemma_cursor(m, b, ps, rk, (j - 1) as nat);
        assert(par_is(m, b, j - 1, ps[j - 1]));
        lemma_par_any(m, b, j - 1, ps[j - 1]);
        lemma_regs_mono(hid(rk), ps, j, ps.len());
        assert(ps[j - 1] matches Par::Val { at, .. } ==> at is One || at is Two) by { reveal_with_fuel(par_is, 1); }
        lemma_cursor_next(m, b, ps, rk, j);
    }
}

/// `cursor` past one more parameter.
#[verifier::spinoff_prover]
proof fn lemma_cursor_next(m: MirCrate, b: Body, ps: Seq<Par>, rk: RK, j: nat)
    requires
        0 < j <= ps.len(), regs(hid(rk), ps, j) <= 6, cursor(m, b, (j - 1) as nat) == (regs(hid(rk), ps, (j - 1) as nat), 0nat),
        pass_mode(m, b.locals@[j as int].ty) matches Some(md) && !(md is Wide)
            && nregs(ps[j - 1]) == if md is Ignore { 0nat } else if md is Two { 2 } else { 1 },
    ensures cursor(m, b, j) == (regs(hid(rk), ps, j), 0nat),
{
    hide(pass_mode);
    hide(ret_mode);
    hide(nregs);
}

pub proof fn lemma_at(m: MirCrate, b: Body, ps: Seq<Par>, rk: RK, j: nat)
    requires
        ret_is(m, b, rk), j < ps.len(), regs(hid(rk), ps, ps.len()) <= 6,
        forall|k: int| 0 <= k < ps.len() ==> par_is(m, b, k, #[trigger] ps[k]),
    ensures
        regs(hid(rk), ps, j) + nregs(ps[j as int]) <= 6,
        arg_places(m, b, j) == if nregs(ps[j as int]) == 2 { seq![ArgAt::Reg(arg_reg(regs(hid(rk), ps, j))), ArgAt::Reg(arg_reg(regs(hid(rk), ps, j) + 1))] }
            else if ps[j as int] is Zst { seq![] } else { seq![ArgAt::Reg(arg_reg(regs(hid(rk), ps, j)))] },
{
    lemma_cursor(m, b, ps, rk, j);
    lemma_par_any(m, b, j as int, ps[j as int]);
    lemma_regs_mono(hid(rk), ps, j + 1, ps.len());
    assert(regs(hid(rk), ps, j + 1) == regs(hid(rk), ps, j) + nregs(ps[j as int]));
}

/// The element type behind a slice or array parameter's `&p`.
pub open spec fn elem_ty(m: MirCrate, p: Ty, x: Par) -> Ty {
    if x is Slice { rigid(m, p)->Some_0->Slice_0 } else { rigid(m, p)->Some_0->Array_0 }
}

/// The bytes of an element; 0 for another parameter.
pub open spec fn elem_bytes(x: Par) -> u8 { match x { Par::Slice(z) => z, Par::Array(z, _) => z, _ => 0 } }

pub proof fn lemma_elem(m: MirCrate, e: Ty, z: u8)
    requires elem_is(m, e, z),
    ensures
        strip_pat(m, e) == e, size_of(m, e, tfuel(m)) == Some(z as nat), align_of(m, e, tfuel(m)) == Some(z as nat),
        int_ty(m, e) matches Some(it) && ibytes(it) == z && ctcore::sem::bits(it) == 8 * z,
{
}

pub proof fn lemma_array_size(m: MirCrate, p: Ty, z: u8, n: u64)
    requires
        strip_pat(m, p) == p,
        rigid(m, p) matches Some(RigidTy::Array(e, c)) && elem_is(m, e, z) && const_usize(m, c.id) == Some(n),
    ensures size_of(m, p, tfuel(m)) == Some(z as nat * n as nat), align_of(m, p, tfuel(m)) == Some(z as nat),
{
    let e = rigid(m, p)->Some_0->Array_0;
    lemma_elem(m, e, z);
    assert(m.tys@.len() > 0);
    assert(size_of(m, e, (tfuel(m) - 1) as nat) == Some(z as nat));
    assert(align_of(m, e, (tfuel(m) - 1) as nat) == Some(z as nat));
}

// ---- bytes ----

/// The bytes of a register's low `n` are its value modulo 2^(8n).
pub proof fn lemma_reg_le(w0: u64, n: u8, off1: nat, w1: u64)
    requires n == 1 || n == 2 || n == 4 || n == 8,
    ensures rd_le(reg_rd(n as nat, w0, off1, w1), 0, n as nat) == w0 as nat % bmod(n),
{
    reveal_with_fuel(rd_le, 9);
    reveal_with_fuel(byte_of, 8);
    if n == 2 {
        assert((w0 % 256) + 256 * ((w0 / 256) % 256) == w0 % 0x1_0000) by (bit_vector);
    } else if n == 4 {
        assert((w0 % 256) + 256 * (((w0 / 256) % 256) + 256 * (((w0 / 256 / 256) % 256) + 256 * ((w0 / 256 / 256 / 256) % 256)))
            == w0 % 0x1_0000_0000) by (bit_vector);
    } else if n == 8 {
        assert((w0 % 256) + 256 * (((w0 / 256) % 256) + 256 * (((w0 / 256 / 256) % 256) + 256 * (((w0 / 256 / 256 / 256) % 256)
            + 256 * (((w0 / 256 / 256 / 256 / 256) % 256) + 256 * (((w0 / 256 / 256 / 256 / 256 / 256) % 256)
            + 256 * (((w0 / 256 / 256 / 256 / 256 / 256 / 256) % 256)
            + 256 * ((w0 / 256 / 256 / 256 / 256 / 256 / 256 / 256) % 256))))))) == w0) by (bit_vector);
    }
}

pub proof fn lemma_rd_shift(f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, a: int, c: int, n: nat)
    requires forall|k: int| 0 <= k < n ==> f(a + k) == #[trigger] g(c + k),
    ensures rd_le(f, a, n) == rd_le(g, c, n),
    decreases n,
{
    if n > 0 {
        assert(f(a + 0) == g(c + 0));
        assert forall|k: int| 0 <= k < n - 1 implies f((a + 1) + k) == #[trigger] g((c + 1) + k) by { assert(f(a + (k + 1)) == g(c + (k + 1))); }
        lemma_rd_shift(f, g, a + 1, c + 1, (n - 1) as nat);
    }
}

/// The two words of a pair in registers.
pub proof fn lemma_pair_le(w0: u64, w1: u64)
    ensures rd_le(reg_rd(8, w0, 8, w1), 0, 8) == w0, rd_le(reg_rd(8, w0, 8, w1), 8, 8) == w1,
{
    lemma_reg_le(w0, 8, 8, w1);
    lemma_reg_le(w1, 8, 8, 0);
    vstd::arithmetic::div_mod::lemma_small_mod(w0 as nat, bmod(8));
    vstd::arithmetic::div_mod::lemma_small_mod(w1 as nat, bmod(8));
    lemma_rd_shift(reg_rd(8, w0, 8, w1), reg_rd(8, w1, 8, 0), 8, 0, 8);
}

/// Memory read through `mem_rd` is `le_bytes`.
pub proof fn lemma_rd_mem(mem: Map<u64, u8>, a: int, off: int, n: nat)
    ensures rd_le(mem_rd(mem, a), off, n) == le_bytes(mem, wrap(a + off), n),
    decreases n,
{
    if n > 0 {
        lemma_rd_mem(mem, a, off + 1, (n - 1) as nat);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(a + off, 1, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod(1, 0x1_0000_0000_0000_0000);
        assert(wrap(wrap(a + off) + 1) == wrap(a + (off + 1)));
    }
}

} // verus!
