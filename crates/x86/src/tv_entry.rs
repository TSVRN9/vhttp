//! The call's ends (docs/x86/design.md §8): the arguments of an instance `tv_entry_sig` accepts, as terms over the entry's
//! variables, the regions its shared references point to, and where its result is.
#[cfg(verus_keep_ghost)]
use crate::abi::{entry_rel, exit_rel, World};
#[cfg(verus_keep_ghost)]
use crate::abi::{arg_rep, kept, owned_ok, ret_rep, shared_ok, stack_ok, sysv_ret};
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::refine::entry;
#[cfg(verus_keep_ghost)]
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, Env};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_max::{bound_is, bounds_are, shaped};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::*;
use crate::tv_entry_sig::{x_nregs, x_sig, AtK, Par};
pub use crate::tv_entry_sat::sat_row;
#[cfg(verus_keep_ghost)]
use crate::tv_mx::at_ret;
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::rm_ok;
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_par::{x_mem_sv, x_reg_sv};
#[cfg(verus_keep_ghost)]
use crate::tv_par::{lemma_mem_sv_ext, lemma_reg_sv_ext, mem_sv, par_rd, reg_sv};
use crate::tv_ret::RK;
use crate::tv_shape::{Ends, Mu};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Val};
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::lemma_cv;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The arguments as terms, what else is known of them (a `bool` is at most 1), and the result's place.
pub struct En { pub a: Arena, pub args: Vec<SV>, pub sls: Vec<SV>, pub facts: Vec<Fact>, pub rk: RK, pub ends: Ends, pub gs: Vec<Rg> }

/// The arguments `args` and the slots `sls` of an entry as terms, the facts, where the result and the pointees of the `&mut` parameters are, and the regions.
/// Every entry of instance `i` is what `en` says (a valuation's `vals` are the arguments), and holds what `mrel` asks of the entry state.
pub open spec fn en_ok(m: MirCrate, i: nat, en: En) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] pinv(q, lay, s) && q.mem == s.mem && q.vals == args ==> en_at(en, w, r.sym, lay, args, sl, s, q)
}

/// A return as `at_ret` has it is one of the ABI.
pub open spec fn ex_ok(m: MirCrate, i: nat, rk: RK, en: Ends, gs: Seq<Rg>) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, en, gs, fr, lay, s, s2) ==> exit_rel(w, i, lay, fr, s, s2)
}

// ---- the entry ----

pub open spec fn reg_var(r: nat) -> int { V_GPR + arg_reg(r) }

/// Term `t` is the low bytes of the `r`th argument register at entry.
pub open spec fn arg_term(ns: Seq<Node>, t: usize, r: nat, w: u8) -> bool {
    t < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == q.vars[reg_var(r)] as nat % bmod(nbytes(w) as u8)
}

/// Term `t` is the `r`th argument register at entry.
pub open spec fn word_term(ns: Seq<Node>, t: usize, r: nat) -> bool {
    t < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == q.vars[reg_var(r)]
}

/// `v` is the term of a parameter `x` whose words start at the `r`th argument register.
pub open spec fn arg_is(ns: Seq<Node>, v: SV, x: Par, r: nat) -> bool {
    match x {
        Par::Int(w) => v matches SV::Int(t) && arg_term(ns, t, r, w),
        Par::Slice(z) => v matches SV::Shr(a) && (*a matches SV::Arr { p, n, w } && w == z && word_term(ns, p, r) && word_term(ns, n, r + 1)),
        Par::Array(z, c) => v matches SV::Shr(a) && (*a matches SV::Arr { p, n, w } && w == z && word_term(ns, p, r)
            && n < ns.len() && forall|q: Rho| #[trigger] val(ns, q, n) == c),
        Par::Zst => v is Free,
        Par::Val { at, sh } => reg_sv(ns, at, sh, reg_var(r), reg_var(r + 1), v),
        Par::At { sh, k, .. } => match k {
            AtK::Own => mem_sv(ns, sh, reg_var(r), v),
            AtK::Shr => v matches SV::Shr(b) && mem_sv(ns, sh, reg_var(r), *b),
            AtK::Mut => v is Free,
        },
    }
}

/// `v` is the term of the slot of a parameter `x`: what a `&mut` refers to, or nothing.
pub open spec fn slot_is(ns: Seq<Node>, v: SV, x: Par, r: nat) -> bool {
    if is_mut(x) { mem_sv(ns, x->At_sh, reg_var(r), v) } else { v == SV::C(CVal::Unit) }
}

pub open spec fn slots_are(h: nat, ns: Seq<Node>, sls: Seq<SV>, ps: Seq<Par>) -> bool {
    forall|j: int| 0 <= j < sls.len() ==> slot_is(ns, #[trigger] sls[j], ps[j], regs(h, ps, j as nat))
}

/// Every `&mut` parameter's pointee is in `us`.
pub open spec fn muts_are(us: Seq<Mu>, ps: Seq<Par>, from: int) -> bool {
    forall|j: int| from <= j < ps.len() && is_mut(#[trigger] ps[j]) ==> exists|k: int| 0 <= k < us.len() && (#[trigger] us[k]).arg == j && us[k].sh == ps[j]->At_sh
}

/// What no term describes is argument `j` itself.
pub open spec fn free_is(v: SV, j: int) -> bool { v matches SV::Free(k) ==> k == j }

pub open spec fn args_are(h: nat, ns: Seq<Node>, args: Seq<SV>, ps: Seq<Par>) -> bool {
    forall|j: int| 0 <= j < args.len() ==> arg_is(ns, #[trigger] args[j], ps[j], regs(h, ps, j as nat)) && free_is(args[j], j)
}

/// The caller zero-extended a `bool` in the `r`th register to 32 bits.
pub open spec fn ext_is(ns: Seq<Node>, t: usize, r: nat) -> bool {
    forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == b2u(q.vars[reg_var(r)] as nat % bmod(4) < 2)
}

/// `t` says of the `bool` argument `j` that its byte is 0 or 1, or that its register's low 32 bits are.
pub open spec fn fact_is(h: nat, ns: Seq<Node>, t: usize, args: Seq<SV>, ps: Seq<Par>, j: int) -> bool {
    &&& 0 <= j < args.len() && ps[j] == Par::Int(1)
    &&& (forall|q: Rho| #[trigger] val(ns, q, t) == b2u(val(ns, q, args[j]->Int_0) < 2)) || ext_is(ns, t, regs(h, ps, j as nat))
}

/// Each fact is one of a `bool` argument.
pub open spec fn facts_are(h: nat, ns: Seq<Node>, fs: Seq<Fact>, args: Seq<SV>, ps: Seq<Par>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).v == 1 && fs[k].t < ns.len() && exists|j: int| #[trigger] fact_is(h, ns, fs[k].t, args, ps, j)
}

/// The region of parameter `j`, exclusive if the callee may write it.
pub open spec fn rg_of(h: nat, ps: Seq<Par>, j: int) -> Rg {
    let r = regs(h, ps, j as nat);
    match ps[j] {
        Par::Slice(z) => Rg { arg: j as usize, p: arg_reg(r) as usize, len: RLen::Reg(arg_reg(r + 1) as usize), w: z, x: false },
        Par::Array(z, n) => Rg { arg: j as usize, p: arg_reg(r) as usize, len: RLen::Fix(n), w: z, x: false },
        Par::At { z, .. } => Rg { arg: j as usize, p: arg_reg(r) as usize, len: RLen::Fix(z), w: 1, x: is_own(ps[j]) },
        _ => Rg { arg: j as usize, p: 0, len: RLen::Fix(0), w: 0, x: false },
    }
}

/// Every region is that of a parameter in memory, no two of the same.
pub open spec fn gs_are(h: nat, gs: Seq<Rg>, ps: Seq<Par>) -> bool {
    &&& forall|k: int| 0 <= k < gs.len() ==> exists|j: int| 0 <= j < ps.len() && has_rg(ps[j]) && rg_of(h, ps, j) == #[trigger] gs[k]
    &&& forall|i: int, k: int| 0 <= i < k < gs.len() ==> (#[trigger] gs[i]).arg < (#[trigger] gs[k]).arg
}

/// The region of the result area: exclusive, at rdi.
pub open spec fn rg_area(rk: RK) -> Rg { Rg { arg: rk.slots, p: 7, len: RLen::Fix(rk.z), w: 1, x: true } }

/// The regions of a call: those of the reference parameters, then the result area.
pub open spec fn gs_all(rk: RK, gs: Seq<Rg>, ps: Seq<Par>) -> bool {
    if rk.at is Area { gs.len() > 0 && gs.last() == rg_area(rk) && gs_are(hid(rk), gs.drop_last(), ps) } else { gs_are(hid(rk), gs, ps) }
}

/// Region `g` meets nothing the callee may write but itself.
pub open spec fn rg_clear(w: World, b: Body, lay: Layout, g: Rg, s: MState) -> bool {
    rg_len(g, s) * g.w > 0 ==> clear(w.m, b, lay.ptrs, s.gpr[g.p as int] as int, rg_len(g, s) * g.w, g.arg as int)
}

/// Region `g` is what the callee may write of its parameter, or the result area.
pub open spec fn rg_excl(w: World, b: Body, lay: Layout, g: Rg, s: MState) -> bool {
    g.arg <= b.arg_count && excl(w.m, b, lay.ptrs, g.arg as int) == Some((s.gpr[g.p as int] as int, rg_len(g, s) * g.w))
}

proof fn lemma_arg_ext(a0: Arena, a1: Arena, v: SV, x: Par, r: nat)
    requires ext(a0, a1), arg_is(a0.ns@, v, x, r),
    ensures arg_is(a1.ns@, v, x, r), sv_in(a0.ns@, v), sv_in(a1.ns@, v),
{
    lemma_ext(a0, a1);
    match x {
        Par::Int(w) => {
            let t = v->Int_0;
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a1.ns@, q, t) == q.vars[reg_var(r)] as nat % bmod(nbytes(w) as u8) by {
                assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
            }
        },
        Par::Zst => {},
        Par::Val { at, sh } => { lemma_reg_sv_ext(a0, a1, at, sh, reg_var(r), reg_var(r + 1), v); },
        Par::At { sh, k, .. } => if !(k is Mut) {
            let u = if k is Own { v } else { *v->Shr_0 };
            lemma_mem_sv_ext(a0, a1, sh, reg_var(r), u);
            assert(sv_in(a0.ns@, u) && sv_in(a1.ns@, u));
        },
        _ => {
            let b = *v->Shr_0;
            let (p, n) = (b->Arr_p, b->Arr_n);
            assert(p < a0.ns@.len() && n < a0.ns@.len());
            assert forall|q: Rho| true implies #[trigger] val(a1.ns@, q, p) == val(a0.ns@, q, p) by {}
            assert forall|q: Rho| true implies #[trigger] val(a1.ns@, q, n) == val(a0.ns@, q, n) by {}
            assert(sv_in(a0.ns@, b) && sv_in(a1.ns@, b));
        },
    }
}

proof fn lemma_fact_ext(h: nat, a0: Arena, a1: Arena, t: usize, args: Seq<SV>, ps: Seq<Par>, j: int)
    requires ext(a0, a1), args_are(h, a0.ns@, args, ps), t < a0.ns@.len(), fact_is(h, a0.ns@, t, args, ps, j),
    ensures fact_is(h, a1.ns@, t, args, ps, j),
{
    lemma_ext(a0, a1);
    let r = regs(h, ps, j as nat);
    let u = args[j]->Int_0;
    assert(arg_is(a0.ns@, args[j], ps[j], r));
    if ext_is(a0.ns@, t, r) {
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a1.ns@, q, t) == b2u(q.vars[reg_var(r)] as nat % bmod(4) < 2) by {
            assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
        }
    } else {
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, t) == b2u(val(a1.ns@, q, u) < 2) by {
            assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
            assert(val(a1.ns@, q, u) == val(a0.ns@, q, u));
        }
    }
}

proof fn lemma_args_ext(h: nat, a0: Arena, a1: Arena, args: Seq<SV>, ps: Seq<Par>, fs: Seq<Fact>)
    requires ext(a0, a1), args_are(h, a0.ns@, args, ps), facts_are(h, a0.ns@, fs, args, ps),
    ensures args_are(h, a1.ns@, args, ps), facts_are(h, a1.ns@, fs, args, ps),
{
    lemma_ext(a0, a1);
    assert forall|j: int| 0 <= j < args.len() implies arg_is(a1.ns@, #[trigger] args[j], ps[j], regs(h, ps, j as nat)) && free_is(args[j], j) by {
        lemma_arg_ext(a0, a1, args[j], ps[j], regs(h, ps, j as nat));
    }
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).v == 1 && fs[k].t < a1.ns@.len() && exists|j: int| #[trigger] fact_is(h, a1.ns@, fs[k].t, args, ps, j) by {
        let j = choose|j: int| #[trigger] fact_is(h, a0.ns@, fs[k].t, args, ps, j);
        lemma_fact_ext(h, a0, a1, fs[k].t, args, ps, j);
    }
}

fn x_arg_reg(r: usize) -> (g: usize)
    requires r < 6,
    ensures g == arg_reg(r as nat), g < 16, g != 4,
{
    if r == 0 { 7 } else if r == 1 { 6 } else if r == 2 { 2 } else if r == 3 { 1 } else if r == 4 { 8 } else { 9 }
}

/// The `r`th argument register as a term.
fn x_word(a: &mut Arena, r: usize) -> (t: usize)
    requires old(a).wf(), r < 6,
    ensures final(a).wf(), ext(*old(a), *final(a)), word_term(final(a).ns@, t, r as nat),
{
    let g = x_arg_reg(r);
    intern(a, Node::Var(V_GPR + g))
}

/// An integer argument of `w` bits in the `r`th register, as a term, and for a `bool` the term that it is below 2.
fn x_int(a: &mut Arena, j: usize, w: u8) -> (r: (usize, Option<usize>))
    requires old(a).wf(), j < 6, w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), arg_term(final(a).ns@, r.0, j as nat, w),
        (r.1 is Some) == (w == 1),
        r.1 matches Some(c) ==> c < final(a).ns@.len() && forall|q: Rho| #[trigger] val(final(a).ns@, q, c) == b2u(val(final(a).ns@, q, r.0) < 2),
{
    let n: u8 = if w == 1 { 1 } else { w / 8 };
    let reg = x_arg_reg(j);
    let ghost a0 = *a;
    let v = intern(a, Node::Var(V_GPR + reg));
    let ghost a1 = *a;
    let t = low(a, n, v);
    let ghost a2 = *a;
    proof {
        lemma_ext(a1, a2);
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a2.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(w) as u8) by {
            assert(val(a1.ns@, q, v) == q.vars[V_GPR + reg]);
            assert(val(a2.ns@, q, t) == val(a1.ns@, q, v) as nat % bmod(n));
        }
    }
    if w != 1 { return (t, None); }
    let two = konst(a, 2);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); }
    let lt = bin(a, Op::Lt, t, two, 8);
    proof {
        lemma_ext(a3, *a);
        lemma_ext(a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, lt) == b2u(val(a.ns@, q, t) < 2) by {
            assert(val(a3.ns@, q, two) == 2 && val(a3.ns@, q, t) == val(a2.ns@, q, t));
        }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(w) as u8) by {
            assert(val(a.ns@, q, t) == val(a2.ns@, q, t));
        }
    }
    (t, Some(lt))
}

/// Parameter `x`, from the `r`th register on, and for a `bool` its fact's term.
fn x_arg(a: &mut Arena, j: usize, r: usize, x: &Par) -> (q: Option<(SV, Option<usize>)>)
    requires
        old(a).wf(), r + nregs(*x) <= 6, par_ok(*x),
        *x matches Par::Int(w) ==> w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
    ensures
        q matches Some(o) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && arg_is(final(a).ns@, o.0, *x, r as nat) && free_is(o.0, j as int) && sv_in(final(a).ns@, o.0)
            &&& (o.1 is Some) == (*x == Par::Int(1))
            &&& o.1 matches Some(c) ==> c < final(a).ns@.len() && forall|q: Rho| #[trigger] val(final(a).ns@, q, c) == b2u(val(final(a).ns@, q, o.0->Int_0) < 2)
        },
{
    let ghost a0 = *a;
    match x {
        Par::Int(w) => {
            let (t, c) = x_int(a, r, *w);
            Some((SV::Int(t), c))
        },
        Par::Zst => Some((SV::Free(j), None)),
        Par::Val { at, sh } => {
            let g1 = if r + 1 < 6 { x_arg_reg(r + 1) } else { 9 };
            match x_reg_sv(a, *at, sh, x_arg_reg(r), g1) { Some(v) => Some((v, None)), None => None }
        },
        Par::At { k: AtK::Mut, .. } => Some((SV::Free(j), None)),
        Par::At { sh, k, .. } => match x_mem_sv(a, sh, x_arg_reg(r)) {
            Some(v) => {
                let u = match k { AtK::Own => v, _ => SV::Shr(Box::new(v)) };
                proof { lemma_arg_ext(*a, *a, u, *x, r as nat); }
                Some((u, None))
            },
            None => None,
        },
        Par::Slice(z) => {
            let p = x_word(a, r);
            let ghost a1 = *a;
            let n = x_word(a, r + 1);
            let v = SV::Shr(Box::new(SV::Arr { p, n, w: *z }));
            proof {
                lemma_ext(a1, *a);
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, p) == q.vars[reg_var(r as nat)] by {
                    assert(val(a.ns@, q, p) == val(a1.ns@, q, p));
                }
                lemma_arg_ext(*a, *a, v, *x, r as nat);
            }
            Some((v, None))
        },
        Par::Array(z, c) => {
            let p = x_word(a, r);
            let ghost a1 = *a;
            let n = konst(a, *c);
            let v = SV::Shr(Box::new(SV::Arr { p, n, w: *z }));
            proof {
                lemma_ext(a1, *a);
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, p) == q.vars[reg_var(r as nat)] by {
                    assert(val(a.ns@, q, p) == val(a1.ns@, q, p));
                }
                lemma_arg_ext(*a, *a, v, *x, r as nat);
            }
            Some((v, None))
        },
    }
}

/// The registers of a tuple, struct or enum.
pub open spec fn par_ok(x: Par) -> bool { x matches Par::Val { at, .. } ==> rm_ok(at) && (at is One || at is Two) }

pub open spec fn widths_ok(ps: Seq<Par>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j] matches Par::Int(w) ==> w == 1 || w == 8 || w == 16 || w == 32 || w == 64) && par_ok(ps[j])
}

/// The region of parameter `j`, whose words start at the `r`th register.
fn x_rg(j: usize, r: usize, x: &Par, Ghost(ps): Ghost<Seq<Par>>, Ghost(h): Ghost<nat>) -> (o: Option<Rg>)
    requires r + nregs(*x) <= 6, j < ps.len(), ps[j as int] == *x, r == regs(h, ps, j as nat),
    ensures (o is Some) == has_rg(*x), o matches Some(g) ==> g == rg_of(h, ps, j as int),
{
    match x {
        Par::Slice(z) => Some(Rg { arg: j, p: x_arg_reg(r), len: RLen::Reg(x_arg_reg(r + 1)), w: *z, x: false }),
        Par::Array(z, n) => Some(Rg { arg: j, p: x_arg_reg(r), len: RLen::Fix(*n), w: *z, x: false }),
        Par::At { z, k, .. } => Some(Rg { arg: j, p: x_arg_reg(r), len: RLen::Fix(*z), w: 1, x: !matches!(k, AtK::Shr) }),
        _ => None,
    }
}

/// The arguments as terms, the facts and the regions.
fn x_args(ps: &Vec<Par>, h: usize) -> (r: Option<(Arena, Vec<SV>, Vec<Fact>, Vec<Rg>)>)
    requires h <= 1, ps@.len() <= 6, widths_ok(ps@), regs(h as nat, ps@, ps@.len()) <= 6,
    ensures
        r matches Some(o) ==> {
            &&& o.0.wf() && o.1@.len() == ps@.len() && args_are(h as nat, o.0.ns@, o.1@, ps@) && svs_in(o.0.ns@, o.1@)
            &&& facts_are(h as nat, o.0.ns@, o.2@, o.1@, ps@) && gs_are(h as nat, o.3@, ps@)
        },
{
    let mut a = Arena { ns: Vec::new() };
    let mut args: Vec<SV> = Vec::new();
    let mut facts: Vec<Fact> = Vec::new();
    let mut gs: Vec<Rg> = Vec::new();
    let mut j: usize = 0;
    let mut r: usize = h;
    proof { lemma_regs_mono(h as nat, ps@, 0, ps@.len()); }
    while j < ps.len()
        invariant
            ps@.len() <= 6, widths_ok(ps@), regs(h as nat, ps@, ps@.len()) <= 6, j <= ps@.len(), r == regs(h as nat, ps@, j as nat), a.wf(),
            args@.len() == j, args_are(h as nat, a.ns@, args@, ps@), svs_in(a.ns@, args@), facts_are(h as nat, a.ns@, facts@, args@, ps@), gs_are(h as nat, gs@, ps@),
            forall|k: int| 0 <= k < gs@.len() ==> (#[trigger] gs@[k]).arg < j,
        decreases ps.len() - j,
    {
        let x = &ps[j];
        proof {
            assert(regs(h as nat, ps@, (j + 1) as nat) == r + nregs(*x));
            lemma_regs_mono(h as nat, ps@, (j + 1) as nat, ps@.len());
        }
        let ghost a0 = a;
        let ghost args0 = args@;
        let ghost facts0 = facts@;
        let (v, c) = match x_arg(&mut a, j, r, x) { Some(o) => o, None => return None };
        args.push(v);
        proof { lemma_push_arg(h as nat, a0, a, args0, facts0, ps@, v); }
        match c {
            Some(c) => {
                let ghost f1 = facts@;
                facts.push(Fact { t: c, v: 1 });
                proof {
                    assert(fact_is(h as nat, a.ns@, c, args@, ps@, j as int));
                    lemma_push_fact(h as nat, a.ns@, f1, args@, ps@, j as int, c);
                }
                let ghost (a2, f2) = (a, facts@);
                let c = x_ext(&mut a, r);
                facts.push(Fact { t: c, v: 1 });
                proof {
                    lemma_args_ext(h as nat, a2, a, args@, ps@, f2);
                    assert forall|k: int| 0 <= k < args@.len() implies sv_in(a.ns@, #[trigger] args@[k]) by { lemma_sval_ext(a2, a, arbitrary(), args@[k]); }
                    assert(fact_is(h as nat, a.ns@, c, args@, ps@, j as int));
                    lemma_push_fact(h as nat, a.ns@, f2, args@, ps@, j as int, c);
                }
            },
            None => {},
        }
        match x_rg(j, r, x, Ghost(ps@), Ghost(h as nat)) {
            Some(g) => {
                let ghost g0 = gs@;
                gs.push(g);
                proof { lemma_push_rg(h as nat, g0, ps@, j as int); }
            },
            None => {},
        }
        r = r + x_nregs(x);
        j += 1;
    }
    Some((a, args, facts, gs))
}

/// The slots as terms.
fn x_slots(a: &mut Arena, ps: &Vec<Par>, h: usize) -> (r: Option<Vec<SV>>)
    requires old(a).wf(), h <= 1, ps@.len() <= 6, regs(h as nat, ps@, ps@.len()) <= 6,
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && v@.len() == ps@.len() && slots_are(h as nat, final(a).ns@, v@, ps@) && svs_in(final(a).ns@, v@),
{
    let ghost a0 = *a;
    let mut sls: Vec<SV> = Vec::new();
    let mut j: usize = 0;
    let mut r: usize = h;
    proof { lemma_regs_mono(h as nat, ps@, 0, ps@.len()); }
    while j < ps.len()
        invariant
            ps@.len() <= 6, regs(h as nat, ps@, ps@.len()) <= 6, j <= ps@.len(), r == regs(h as nat, ps@, j as nat), a.wf(), ext(a0, *a),
            sls@.len() == j, slots_are(h as nat, a.ns@, sls@, ps@), svs_in(a.ns@, sls@),
        decreases ps.len() - j,
    {
        let x = &ps[j];
        let ghost (a1, s1) = (*a, sls@);
        proof {
            assert(regs(h as nat, ps@, (j + 1) as nat) == r + nregs(*x));
            lemma_regs_mono(h as nat, ps@, (j + 1) as nat, ps@.len());
        }
        let v = match x {
            Par::At { sh, k: AtK::Mut, .. } => match x_mem_sv(a, sh, x_arg_reg(r)) { Some(v) => v, None => return None },
            _ => SV::C(CVal::Unit),
        };
        sls.push(v);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|i: int| 0 <= i < sls@.len() implies slot_is(a.ns@, #[trigger] sls@[i], ps@[i], regs(h as nat, ps@, i as nat)) && sv_in(a.ns@, sls@[i]) by {
                if i < j {
                    assert(sls@[i] == s1[i]);
                    assert(slot_is(a1.ns@, s1[i], ps@[i], regs(h as nat, ps@, i as nat)));
                    if is_mut(ps@[i]) { lemma_mem_sv_ext(a1, *a, ps@[i]->At_sh, reg_var(regs(h as nat, ps@, i as nat)), s1[i]); }
                }
            }
        }
        r = r + x_nregs(x);
        j += 1;
    }
    Some(sls)
}

/// The pointees of the `&mut` parameters.
fn x_muts(ps: Vec<Par>) -> (us: Vec<Mu>)
    ensures muts_are(us@, ps@, 0),
{
    let ghost all = ps@;
    let mut ps = ps;
    let mut us: Vec<Mu> = Vec::new();
    while ps.len() > 0
        invariant ps@.len() <= all.len(), ps@ == all.take(ps@.len() as int), muts_are(us@, all, ps@.len() as int),
        decreases ps@.len(),
    {
        let ghost (u0, n) = (us@, ps@.len() as int);
        let x = match ps.pop() { Some(x) => x, None => return us };
        let arg = ps.len();
        proof { assert(x == all[arg as int]); assert(ps@ =~= all.take(arg as int)); }
        if let Par::At { z, sh, k: AtK::Mut } = x { us.push(Mu { arg, z, sh }); }
        proof {
            assert forall|j: int| arg <= j < all.len() && is_mut(#[trigger] all[j]) implies exists|k: int| 0 <= k < us@.len() && (#[trigger] us@[k]).arg == j && us@[k].sh == all[j]->At_sh by {
                if j == arg {
                    assert(us@[us@.len() - 1].arg == j);
                } else {
                    let k = choose|k: int| 0 <= k < u0.len() && (#[trigger] u0[k]).arg == j && u0[k].sh == all[j]->At_sh;
                    assert(us@[k] == u0[k]);
                }
            }
        }
    }
    us
}

proof fn lemma_push_rg(h: nat, gs: Seq<Rg>, ps: Seq<Par>, j: int)
    requires gs_are(h, gs, ps), 0 <= j < ps.len() <= 6, has_rg(ps[j]), forall|k: int| 0 <= k < gs.len() ==> (#[trigger] gs[k]).arg < j,
    ensures gs_are(h, gs.push(rg_of(h, ps, j)), ps),
{
    let all = gs.push(rg_of(h, ps, j));
    assert forall|k: int| 0 <= k < all.len() implies exists|x: int| 0 <= x < ps.len() && has_rg(ps[x]) && rg_of(h, ps, x) == #[trigger] all[k] by {
        if k < gs.len() {
            let x = choose|x: int| 0 <= x < ps.len() && has_rg(ps[x]) && #[trigger] rg_of(h, ps, x) == gs[k];
            assert(rg_of(h, ps, x) == all[k]);
        } else {
            assert(rg_of(h, ps, j) == all[k]);
        }
    }
}

proof fn lemma_push_arg(h: nat, a0: Arena, a1: Arena, args: Seq<SV>, fs: Seq<Fact>, ps: Seq<Par>, v: SV)
    requires
        ext(a0, a1), args.len() < ps.len(), args_are(h, a0.ns@, args, ps), facts_are(h, a0.ns@, fs, args, ps), svs_in(a0.ns@, args),
        arg_is(a1.ns@, v, ps[args.len() as int], regs(h, ps, args.len())), sv_in(a1.ns@, v), free_is(v, args.len() as int),
    ensures args_are(h, a1.ns@, args.push(v), ps), facts_are(h, a1.ns@, fs, args.push(v), ps), svs_in(a1.ns@, args.push(v)),
{
    lemma_args_ext(h, a0, a1, args, ps, fs);
    let all = args.push(v);
    assert forall|k: int| 0 <= k < all.len() implies arg_is(a1.ns@, #[trigger] all[k], ps[k], regs(h, ps, k as nat)) && free_is(all[k], k) && sv_in(a1.ns@, all[k]) by {
        if k < args.len() {
            assert(all[k] == args[k]);
            assert(arg_is(a0.ns@, args[k], ps[k], regs(h, ps, k as nat)));
            lemma_arg_ext(a0, a1, args[k], ps[k], regs(h, ps, k as nat));
        }
    }
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).v == 1 && fs[k].t < a1.ns@.len() && exists|x: int| #[trigger] fact_is(h, a1.ns@, fs[k].t, all, ps, x) by {
        let x = choose|x: int| #[trigger] fact_is(h, a1.ns@, fs[k].t, args, ps, x);
        assert(all[x] == args[x]);
        assert(fact_is(h, a1.ns@, fs[k].t, all, ps, x));
    }
}

proof fn lemma_push_fact(h: nat, ns: Seq<Node>, fs: Seq<Fact>, args: Seq<SV>, ps: Seq<Par>, j: int, c: usize)
    requires facts_are(h, ns, fs, args, ps), c < ns.len(), fact_is(h, ns, c, args, ps, j),
    ensures facts_are(h, ns, fs.push(Fact { t: c, v: 1 }), args, ps),
{
    let all = fs.push(Fact { t: c, v: 1 });
    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).v == 1 && all[k].t < ns.len() && exists|x: int| #[trigger] fact_is(h, ns, all[k].t, args, ps, x) by {
        if k < fs.len() {
            assert(all[k] == fs[k]);
        } else {
            assert(all[k].t == c);
        }
    }
}

/// The term of `ext_is`.
fn x_ext(a: &mut Arena, r: usize) -> (t: usize)
    requires old(a).wf(), r < 6,
    ensures final(a).wf(), ext(*old(a), *final(a)), t < final(a).ns@.len(), ext_is(final(a).ns@, t, r as nat),
{
    let ghost a0 = *a;
    let w = x_word(a, r);
    let ghost a1 = *a;
    let l = low(a, 4, w);
    let ghost a2 = *a;
    let t = bin_c(a, Op::Lt, l, 2, 8);
    proof {
        lemma_ext(a1, a2);
        lemma_ext(a2, *a);
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == b2u(q.vars[reg_var(r as nat)] as nat % bmod(4) < 2) by {
            assert(val(a1.ns@, q, w) == q.vars[reg_var(r as nat)]);
            assert(val(a2.ns@, q, l) == val(a1.ns@, q, w) as nat % bmod(4));
        }
    }
    t
}

// ---- what an entry says ----

/// The `n` ints of `z` bytes at `p`.
pub open spec fn arr_at(mem: Map<u64, u8>, p: u64, n: u64, z: u8) -> Seq<Val> {
    Seq::new(n as nat, |i: int| Val::Int(le_bytes(mem, wrap(p + i * z), z as nat) as u128))
}

/// The value of parameter `x`, from the `r`th register on, at the entry `s`.
pub open spec fn par_val(mem: Map<u64, u8>, g: Seq<u64>, x: Par, r: nat) -> Val {
    let w0 = g[arg_reg(r)];
    match x {
        Par::Int(w) => Val::Int((w0 as nat % bmod(nbytes(w) as u8)) as u128),
        Par::Slice(z) => Val::Shr(Box::new(Val::Arr(arr_at(mem, w0, g[arg_reg(r + 1)], z)))),
        Par::Array(z, n) => Val::Shr(Box::new(Val::Arr(arr_at(mem, w0, n, z)))),
        _ => Val::Unit,
    }
}

/// The byte is 0 or 1, and the caller cleared the bits above it (`abi_pass::extended`).
proof fn lemma_ext8(g: u64)
    requires g % 0x1_0000_0000 < 0x100, g % 0x100 < 2,
    ensures g % 0x1_0000_0000 < 2,
{
    assert(g % 0x1_0000_0000 < 0x100 && g % 0x100 < 2 ==> g % 0x1_0000_0000 < 2) by (bit_vector);
}

/// An integer argument in its register, by its `arg_rep`.
#[verifier::spinoff_prover]
proof fn lemma_int_rep(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, wj: u8, r: nat)
    requires par_is(w.m, b, j as int, Par::Int(wj)), arg_places(w.m, b, j) == seq![ArgAt::Reg(arg_reg(r))], arg_rep(w, b, lay, v, slot, j, s),
    ensures
        v == Val::Int((s.gpr[arg_reg(r)] as nat % bmod(nbytes(wj) as u8)) as u128),
        wj == 1 ==> s.gpr[arg_reg(r)] as nat % bmod(1) < 2 && s.gpr[arg_reg(r)] % 0x1_0000_0000 < 0x100,
{
    lemma_par(w.m, b, j as int, wj);
    lemma_widths();
    let g = s.gpr[arg_reg(r)];
    let n = nbytes(wj) as u8;
    let md = Mode::One(n as nat);
    assert(repr(w.m, b.locals@[j + 1int].ty, v, value_rd(md, g, 0), 0, s.mem, shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1)));
    lemma_reg_le(g, n, n as nat, 0);
}

/// What an entry of a signature `sig_is` accepts says of argument `j`: its `arg_rep`, and where it is.
#[verifier::spinoff_prover]
proof fn lemma_entry_rep(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int, wj: u8)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), 0 <= j < ps.len(), ps[j] == Par::Int(wj),
    ensures
        par_is(w.m, inst_body(w.m, i)->Some_0, j, ps[j]),
        arg_places(w.m, inst_body(w.m, i)->Some_0, j as nat) == seq![ArgAt::Reg(arg_reg(regs(hid(rk), ps, j as nat)))],
        arg_rep(w, inst_body(w.m, i)->Some_0, lay, args[j], sl[j], j as nat, s),
{
    hide(arg_rep);
    hide(arg_places);
    hide(regs);
    let b = inst_body(w.m, i)->Some_0;
    assert(par_is(w.m, b, j, ps[j]));
    lemma_at(w.m, b, ps, rk, j as nat);
}

/// What it says of an integer argument.
#[verifier::spinoff_prover]
proof fn lemma_entry_int(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int, wj: u8)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), ps[j] == Par::Int(wj),
    ensures
        args[j] == par_val(s.mem, s.gpr, ps[j], regs(hid(rk), ps, j as nat)),
        sl[j] is Unit,
        wj == 1 ==> s.gpr[arg_reg(regs(hid(rk), ps, j as nat))] as nat % bmod(1) < 2,
        wj == 1 ==> s.gpr[arg_reg(regs(hid(rk), ps, j as nat))] as nat % bmod(4) < 2,
{
    let b = inst_body(w.m, i)->Some_0;
    let r = regs(hid(rk), ps, j as nat);
    lemma_entry_rep(w, i, sym, lay, args, sl, s, ps, rk, j, wj);
    lemma_int_rep(w, b, lay, args[j], sl[j], j as nat, s, wj, r);
    assert(sl[j] is Unit) by { lemma_par(w.m, b, j, wj); }
    if wj == 1 { lemma_ext8(s.gpr[arg_reg(r)]); }
}

/// A shared region that `pointee_ok` accepts is `rg_ok`'s.
pub proof fn lemma_region(w: World, b: Body, lay: Layout, st: nat, s: MState, g: Rg, al: int)
    requires
        stack_ok(w.img, lay, st, s), lay.rsp == s.gpr[4], g.p < 16, n_ok(g.w), !g.x, crate::tv_mem::para(g), g.arg < lay.ptrs.len(),
        lay.ptrs[g.arg as int].len() >= 1, lay.ptrs[g.arg as int][0] == s.gpr[g.p as int],
        g.len matches RLen::Reg(r) ==> r < 16 && lay.ptrs[g.arg as int].len() >= 2 && lay.ptrs[g.arg as int][1] == s.gpr[r as int],
        pointee_ok(s.mem, shared_ok(w, b, lay, st), s.gpr[g.p as int] as int, rg_len(g, s) * g.w, al),
    ensures rg_ok(g, lay, s), rg_clear(w, b, lay, g, s),
{
    let p = s.gpr[g.p as int];
    let n = rg_len(g, s) * g.w;
    assert(n >= 0) by (nonlinear_arith) requires n == rg_len(g, s) * g.w, rg_len(g, s) >= 0, g.w >= 0;
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !own(lay, a) by {
        let k = a - p;
        assert(wrap(p + k) == a);
        assert(s.mem.dom().contains(wrap(p + k)));
        assert((shared_ok(w, b, lay, st))(p as int, n));
    }
    if n > 0 { assert((shared_ok(w, b, lay, st))(p as int, n)); assert(clear(w.m, b, lay.ptrs, p as int, n, -1)); assert(clear(w.m, b, lay.ptrs, p as int, n, g.arg as int)); }
}

/// Where a slice or array argument is: `repr` of it in its registers, and its words in `lay.ptrs`.
#[verifier::spinoff_prover]
proof fn lemma_arg_words(w: World, b: Body, lay: Layout, v: Val, slot: Val, s: MState, ps: Seq<Par>, rk: RK, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len(), regs(hid(rk), ps, ps.len()) <= 6, is_ref(ps[j]),
        forall|k: int| 0 <= k < ps.len() ==> par_is(w.m, b, k, #[trigger] ps[k]),
        arg_rep(w, b, lay, v, slot, j as nat, s),
    ensures
                ({
            let x = ps[j];
            let r = regs(hid(rk), ps, j as nat);
            let w0 = s.gpr[arg_reg(r)];
            let w1 = if x is Slice { s.gpr[arg_reg(r + 1)] } else { 0 };
            let rd = value_rd(if x is Slice { Mode::Two(8, 8, 8) } else { Mode::One(8) }, w0, w1);
            &&& repr(w.m, b.locals@[j + 1].ty, v, rd, 0, s.mem, shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1))
            &&& lay.ptrs[j] == if x is Slice { seq![w0, w1] } else { seq![w0] }
            &&& rd_le(rd, 0, 8) == w0
            &&& x is Slice ==> rd_le(rd, 8, 8) == w1
            &&& r + nregs(x) <= 6
        }),
{
    hide(repr);
    hide(rd_le);
    hide(shared_ok);
    let x = ps[j];
    assert(par_is(w.m, b, j, x));
    lemma_par_ref(w.m, b, j, x);
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    let w0 = s.gpr[arg_reg(r)];
    let w1 = if x is Slice { s.gpr[arg_reg(r + 1)] } else { 0 };
    if x is Slice {
        lemma_pair_le(w0, w1);
    } else {
        lemma_reg_le(w0, 8, 8, 0);
        vstd::arithmetic::div_mod::lemma_small_mod(w0 as nat, bmod(8));
    }
}

/// The value `repr` gives is the array read from memory.
proof fn lemma_ref_value(m: MirCrate, t: Ty, p: Ty, x: Par, v: Val, rd: spec_fn(int) -> u8, mem: Map<u64, u8>,
    ok: spec_fn(int, int) -> bool, a: u64, count: u64)
    requires
        is_ref(x), shared_to(m, t) == Some(p), strip_pat(m, t) == t, strip_pat(m, p) == p,
        size_of(m, t, tfuel(m)) == Some(if x is Slice { 16nat } else { 8nat }),
        x matches Par::Slice(z) ==> rigid(m, p) matches Some(RigidTy::Slice(e)) && elem_is(m, e, z) && count == rd_le(rd, 8, 8),
        x matches Par::Array(z, n) ==> n > 0 && count == n && (rigid(m, p) matches Some(RigidTy::Array(e, c)) && elem_is(m, e, z) && const_usize(m, c.id) == Some(n)),
        repr(m, t, v, rd, 0, mem, ok), a == rd_le(rd, 0, 8),
    ensures
        v == Val::Shr(Box::new(Val::Arr(arr_at(mem, a, count, elem_bytes(x))))),
        pointee_ok(mem, ok, a as int, count * elem_bytes(x), elem_bytes(x) as int),
{
    let z = elem_bytes(x);
    let len = rd_le(rd, 8, 8);
    let vs = lemma_shr(m, t, p, x, v, rd, mem, ok, a as int, len);
    assert(vs.len() == count);
    assert(vs =~= arr_at(mem, a, count, z)) by {
        assert forall|k: int| 0 <= k < vs.len() implies vs[k] == #[trigger] arr_at(mem, a, count, z)[k] by {
            lemma_rd_mem(mem, a as int, k * z, z as nat);
        }
    }
}

/// The region of parameter `j`, from its words and what `pointee_ok` says of them.
proof fn lemma_entry_region(h: nat, w: World, b: Body, lay: Layout, st: nat, s: MState, ps: Seq<Par>, j: int)
    requires
        stack_ok(w.img, lay, st, s), lay.rsp == s.gpr[4], 0 <= j < ps.len() <= 6, is_ref(ps[j]),
        regs(h, ps, j as nat) + nregs(ps[j]) <= 6, n_ok(elem_bytes(ps[j])), j < lay.ptrs.len(),
        ({
            let r = regs(h, ps, j as nat);
            let w0 = s.gpr[arg_reg(r)];
            let count: u64 = if ps[j] is Slice { s.gpr[arg_reg(r + 1)] } else { ps[j]->Array_1 };
            &&& lay.ptrs[j] == if ps[j] is Slice { seq![w0, s.gpr[arg_reg(r + 1)]] } else { seq![w0] }
            &&& pointee_ok(s.mem, shared_ok(w, b, lay, st), w0 as int, count * elem_bytes(ps[j]), elem_bytes(ps[j]) as int)
        }),
    ensures rg_ok(rg_of(h, ps, j), lay, s), rg_clear(w, b, lay, rg_of(h, ps, j), s),
{
    hide(shared_ok);
    hide(clear);
    let r = regs(h, ps, j as nat);
    let g = rg_of(h, ps, j);
    assert(g.arg == j && g.w == elem_bytes(ps[j]));
    assert(g.p < 16 && s.gpr[g.p as int] == s.gpr[arg_reg(r)]);
    if ps[j] is Slice {
        assert(g.len == RLen::Reg(arg_reg(r + 1) as usize));
        assert(rg_len(g, s) == s.gpr[arg_reg(r + 1)]);
    } else {
        assert(g.len == RLen::Fix(ps[j]->Array_1));
    }
    lemma_region(w, b, lay, st, s, g, elem_bytes(ps[j]) as int);
}

/// What it says of a slice or array argument: the value, and the region.
proof fn lemma_entry_ref(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), is_ref(ps[j]),
    ensures
        args[j] == par_val(s.mem, s.gpr, ps[j], regs(hid(rk), ps, j as nat)),
        sl[j] is Unit,
        rg_ok(rg_of(hid(rk), ps, j), lay, s),
        inst_body(w.m, i) matches Some(b) && rg_clear(w, b, lay, rg_of(hid(rk), ps, j), s),
{
    hide(clear);
    hide(repr);
    hide(rd_le);
    hide(value_rd);
    hide(shared_ok);
    let b = inst_body(w.m, i)->Some_0;
    let x = ps[j];
    assert(par_is(w.m, b, j, x));
    lemma_par_ref(w.m, b, j, x);
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    assert(sl[j] is Unit);
    lemma_arg_words(w, b, lay, args[j], sl[j], s, ps, rk, j);
    let r = regs(hid(rk), ps, j as nat);
    let t = b.locals@[j + 1].ty;
    let p = shared_to(w.m, t)->Some_0;
    let st = cursor(w.m, b, b.arg_count as nat).1;
    let ok = shared_ok(w, b, lay, st);
    let w0 = s.gpr[arg_reg(r)];
    let w1 = if x is Slice { s.gpr[arg_reg(r + 1)] } else { 0 };
    let rd = value_rd(if x is Slice { Mode::Two(8, 8, 8) } else { Mode::One(8) }, w0, w1);
    let count: u64 = if x is Slice { w1 } else { x->Array_1 };
    let z = elem_bytes(x);
    lemma_ref_value(w.m, t, p, x, args[j], rd, s.mem, ok, w0, count);
    lemma_entry_region(hid(rk), w, b, lay, st, s, ps, j);
}

/// What `repr` says of `&[T]` or `&[T; N]`: the elements `vs`, each the int its bytes hold, in an allowed region.
proof fn lemma_shr(m: MirCrate, t: Ty, p: Ty, x: Par, v: Val, rd: spec_fn(int) -> u8, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool,
    a: int, len: nat) -> (vs: Seq<Val>)
    requires
        is_ref(x), shared_to(m, t) == Some(p), strip_pat(m, t) == t, strip_pat(m, p) == p,
        size_of(m, t, tfuel(m)) == Some(if x is Slice { 16nat } else { 8nat }),
        x matches Par::Slice(z) ==> rigid(m, p) matches Some(RigidTy::Slice(e)) && elem_is(m, e, z),
        x matches Par::Array(z, n) ==> n > 0 && (rigid(m, p) matches Some(RigidTy::Array(e, c)) && elem_is(m, e, z) && const_usize(m, c.id) == Some(n)),
        repr(m, t, v, rd, 0, mem, ok), a == rd_le(rd, 0, 8), len == rd_le(rd, 8, 8),
    ensures
        v == Val::Shr(Box::new(Val::Arr(vs))),
        x matches Par::Slice(z) ==> vs.len() == len && pointee_ok(mem, ok, a, vs.len() * z, z as int),
        x matches Par::Array(z, n) ==> vs.len() == n && pointee_ok(mem, ok, a, n * z, z as int),
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] vs[k] == Val::Int(rd_le(mem_rd(mem, a), k * elem_bytes(x), elem_bytes(x) as nat) as u128),
{
    let z = elem_bytes(x);
    let e = elem_ty(m, p, x);
    lemma_elem(m, e, z);
    if x is Array {
        let n = x->Array_1;
        assert(z * n > 0) by (nonlinear_arith) requires z > 0, n > 0;
        assert(size_of(m, p, tfuel(m)) == Some(z as nat * n as nat)) by { lemma_array_size(m, p, z, n); }
        assert(fat(m, p) == Some(false));
        assert(align_of(m, p, tfuel(m)) == Some(z as nat)) by { lemma_array_size(m, p, z, n); }
        assert((z as nat * n as nat) as int == n * z) by (nonlinear_arith);
    } else {
        assert(size_of(m, p, tfuel(m)) is None);
    }
    let b = v->Shr_0;
    assert(v is Shr);
    assert(pointee_repr(m, p, *b, a, len, mem, ok, ok));
    let vs = (*b)->Arr_0;
    assert((*b) is Arr);
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Val::Int(rd_le(mem_rd(mem, a), k * z, z as nat) as u128) by {
        assert(repr(m, e, vs[k], mem_rd(mem, a), k * z, mem, ok));
    }
    if x is Array {
        assert(repr(m, p, *b, mem_rd(mem, a), 0, mem, ok));
        assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Val::Int(rd_le(mem_rd(mem, a), k * z, z as nat) as u128) by {
            assert(repr(m, e, vs[k], mem_rd(mem, a), 0 + k * z, mem, ok));
        }
    }
    vs
}

/// The stack of an entry: `mem_rel`'s part of `stack_ok`.
proof fn lemma_stack(img: Image, lay: Layout, st: nat, s: MState)
    requires stack_ok(img, lay, st, s), lay.ret == le_bytes(s.mem, s.gpr[4], 8), lay.rsp == s.gpr[4],
    ensures mem_rel(lay, s, s),
{
    assert forall|a: u64| lay.rsp - lay.stk <= a < lay.rsp + 8 implies #[trigger] s.mem.dom().contains(a) by {
        let k = a - (lay.rsp - lay.stk);
        assert(wrap((lay.rsp - lay.stk) as u64 + k) == a);
        assert(s.mem.dom().contains(wrap((lay.rsp - lay.stk) as u64 + k)));
    }
}

proof fn lemma_entry_parts(w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry(w, r, e, lay, args, sl, s),
    ensures entry_rel(w, r.inst as nat, r.sym, lay, args, sl, s), wt_args(w.m, r.inst as nat, args, sl),
{
}

/// The result area of an entry.
proof fn lemma_entry_area(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), rk.at is Area,
    ensures
        rg_ok(rg_area(rk), lay, s), lay.ptrs[rk.slots as int] == seq![s.gpr[7]],
        inst_body(w.m, i) matches Some(b) && rg_clear(w, b, lay, rg_area(rk), s) && rg_excl(w, b, lay, rg_area(rk), s) && excl(w.m, b, lay.ptrs, b.arg_count as int) == Some((s.gpr[7] as int, rk.z as int)),
{
    let b = inst_body(w.m, i)->Some_0;
    let st = cursor(w.m, b, b.arg_count as nat).1;
    let g = rg_area(rk);
    let (p, z) = (s.gpr[7], rk.z);
    assert(owned_ok(w, b, lay, st, s, b.arg_count as int));
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !own(lay, a) && s.wr.contains(a) && !(lay.rsp <= a < lay.rsp + 8) by {
        let k = a - p;
        assert(wrap(p + k) == a);
        assert(s.mem.dom().contains(wrap(p + k)));
        assert(s.wr.contains(wrap(p + k)));
    }
    assert(rg_len(g, s) * g.w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
}

/// A region that is clear of all the call may write but itself does not meet another the call may write.
proof fn lemma_two_apart(w: World, b: Body, lay: Layout, s: MState, g: Rg, x: Rg, a: u64)
    requires rg_clear(w, b, lay, g, s), rg_excl(w, b, lay, x, s), g.arg != x.arg, rg_has(x, s, a),
    ensures !rg_has(g, s, a),
{
    hide(excl);
    if rg_has(g, s, a) {
        assert(rg_len(g, s) * g.w > 0);
        assert(excl(w.m, b, lay.ptrs, x.arg as int) is Some);
    }
}

/// One region of a parameter.
proof fn lemma_entry_rg(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, gs: Seq<Rg>, k: int)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), gs_are(hid(rk), gs, ps), 0 <= k < gs.len(),
    ensures rg_ok(gs[k], lay, s), inst_body(w.m, i) matches Some(b) && rg_clear(w, b, lay, gs[k], s) && (gs[k].x ==> rg_excl(w, b, lay, gs[k], s)),
{
    hide(entry_rel);
    hide(wt_args);
    hide(rg_ok);
    hide(rg_clear);
    hide(sig_is);
    let j = choose|j: int| 0 <= j < ps.len() && has_rg(ps[j]) && #[trigger] rg_of(hid(rk), ps, j) == gs[k];
    if ps[j] is At {
        crate::tv_entry_at::lemma_entry_at(w, i, sym, lay, args, sl, s, ps, rk, j);
        let z = ps[j]->At_z;
        assert(rg_len(gs[k], s) * gs[k].w == z) by { assert(z * 1 == z) by (nonlinear_arith); }
        assert(ps.len() == inst_body(w.m, i)->Some_0.arg_count) by { reveal(sig_is); }
    } else { lemma_entry_ref(w, i, sym, lay, args, sl, s, ps, rk, j); }
}

/// The regions of a call are in the order of their parameters, the result area last.
proof fn lemma_gs_order(rk: RK, gs: Seq<Rg>, ps: Seq<Par>)
    requires gs_all(rk, gs, ps), rk.slots == ps.len(),
    ensures forall|j: int, k: int| 0 <= j < k < gs.len() ==> (#[trigger] gs[j]).arg < (#[trigger] gs[k]).arg,
{
    if rk.at is Area {
        let refs = gs.drop_last();
        assert forall|j: int, k: int| 0 <= j < k < gs.len() implies (#[trigger] gs[j]).arg < (#[trigger] gs[k]).arg by {
            assert(gs[j] == refs[j]);
            let x = choose|x: int| 0 <= x < ps.len() && has_rg(ps[x]) && rg_of(hid(rk), ps, x) == refs[j];
            if k < refs.len() { assert(gs[k] == refs[k]); }
        }
    }
}

/// Regions that are clear of all the call may write but themselves meet no exclusive one.
proof fn lemma_gs_apart(w: World, b: Body, lay: Layout, s: MState, gs: Seq<Rg>)
    requires
        forall|j: int, k: int| 0 <= j < k < gs.len() ==> (#[trigger] gs[j]).arg < (#[trigger] gs[k]).arg,
        forall|k: int| 0 <= k < gs.len() ==> rg_clear(w, b, lay, #[trigger] gs[k], s) && (gs[k].x ==> rg_excl(w, b, lay, gs[k], s)),
    ensures apart(gs, s),
{
    hide(rg_clear);
    hide(rg_excl);
    hide(rg_has);
    assert forall|j: int, k: int, a: u64| 0 <= j < gs.len() && 0 <= k < gs.len() && j != k && (#[trigger] gs[k]).x && #[trigger] rg_has(gs[k], s, a)
        implies !rg_has(#[trigger] gs[j], s, a) by {
        assert(gs[j].arg != gs[k].arg) by { if j < k { assert(gs[j].arg < gs[k].arg); } else { assert(gs[k].arg < gs[j].arg); } }
        lemma_two_apart(w, b, lay, s, gs[j], gs[k], a);
    }
}

/// The regions of an entry: each is `rg_ok`, and an exclusive one is what the call may write, and meets no other.
proof fn lemma_entry_gs(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, gs: Seq<Rg>)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), gs_all(rk, gs, ps),
    ensures
        rgs_ok(gs, lay, s), inst_body(w.m, i) is Some,
        forall|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x ==> rg_excl(w, inst_body(w.m, i)->Some_0, lay, gs[k], s),
{
    hide(entry_rel);
    hide(wt_args);
    hide(rg_ok);
    hide(rg_clear);
    hide(rg_excl);
    hide(rg_has);
    hide(par_is);
    hide(gs_are);
    hide(apart);
    hide(sig_is);
    let b = inst_body(w.m, i)->Some_0;
    let area = rk.at is Area;
    let refs = if area { gs.drop_last() } else { gs };
    assert(ps.len() == b.arg_count && rk.slots == b.arg_count && inst_body(w.m, i) is Some) by { reveal(sig_is); }
    if area { lemma_entry_area(w, i, sym, lay, args, sl, s, ps, rk); }
    assert forall|k: int| 0 <= k < gs.len() implies rg_ok(#[trigger] gs[k], lay, s) && rg_clear(w, b, lay, gs[k], s) && (gs[k].x ==> rg_excl(w, b, lay, gs[k], s)) by {
        if k < refs.len() { assert(gs[k] == refs[k]); lemma_entry_rg(w, i, sym, lay, args, sl, s, ps, rk, refs, k); }
    }
    lemma_gs_order(rk, gs, ps);
    lemma_gs_apart(w, b, lay, s, gs);
}

/// A bound of a parameter holds at the entry.
proof fn lemma_entry_bound(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, vs: Seq<SV>, us: Seq<SV>, t: usize, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), bound_is(ns, t, vs, us, ps, j),
        args[j] == sval(ns, q, vs[j]), sl[j] == sval(ns, q, us[j]),
    ensures val(ns, q, t) == 1,
{
    hide(entry_rel);
    hide(wt_args);
    hide(holds);
    hide(sig_is);
    hide(par_is);
    let (sh, v) = shaped(ps[j], vs[j], us[j])->Some_0;
    let r = regs(hid(rk), ps, j as nat);
    if ps[j] is Val {
        lemma_entry_agg(w, i, sym, lay, args, sl, s, ps, rk, j);
        let rd = par_rd(ps[j]->Val_at, s.gpr[arg_reg(r)], s.gpr[arg_reg(r + 1)]);
        assert(holds(sh, sval(ns, q, v), rd, 0));
    } else {
        crate::tv_entry_at::lemma_entry_at(w, i, sym, lay, args, sl, s, ps, rk, j);
        let rd = mem_rd(s.mem, s.gpr[arg_reg(r)] as int);
        assert(holds(sh, sval(ns, q, v), rd, 0));
    }
}

/// What `en_ok` asks of one entry.
pub open spec fn en_at(en: En, w: World, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho) -> bool {
    &&& args == svals(en.a.ns@, q, en.args@) && facts_ok(en.a.ns@, q, en.facts@)
    &&& sl == svals(en.a.ns@, q, en.sls@)
    &&& mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + sym) && !s.df && state_ok(s)
    &&& lay.rsp == s.gpr[4] && rgs_ok(en.gs@, lay, s)
}

/// `n` of the facts are of a `bool` argument, the others bounds of a parameter's ints.
pub open spec fn en_right(m: MirCrate, i: nat, en: En, ps: Seq<Par>, n: int) -> bool {
    &&& sig_is(m, i, ps, en.rk) && en.args@.len() == ps.len() && args_are(hid(en.rk), en.a.ns@, en.args@, ps)
    &&& 0 <= n <= en.facts@.len() && facts_are(hid(en.rk), en.a.ns@, en.facts@.take(n), en.args@, ps)
    &&& bounds_are(en.a.ns@, en.facts@.skip(n), en.args@, en.sls@, ps) && gs_all(en.rk, en.gs@, ps)
    &&& en.sls@.len() == ps.len() && slots_are(hid(en.rk), en.a.ns@, en.sls@, ps)
}

/// The arguments and the slots.
#[verifier::spinoff_prover]
proof fn lemma_en_vals(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho, en: En, ps: Seq<Par>, n: int)
    requires
        en_right(w.m, i, en, ps, n), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), pinv(q, lay, s), q.mem == s.mem, q.vals == args,
    ensures args == svals(en.a.ns@, q, en.args@), sl == svals(en.a.ns@, q, en.sls@), args.len() == ps.len(),
{
    hide(arg_is);
    hide(slot_is);
    assert(sl.len() == ps.len() && args.len() == ps.len());
    assert forall|j: int| 0 <= j < ps.len() implies #[trigger] args[j] == sval(en.a.ns@, q, en.args@[j]) && sl[j] == sval(en.a.ns@, q, en.sls@[j]) by {
        lemma_entry_value(w, i, sym, lay, args, sl, s, ps, en.rk, en.a.ns@, q, en.args@[j], j);
        lemma_entry_slot(w, i, sym, lay, args, sl, s, ps, en.rk, en.a.ns@, q, en.sls@[j], j);
    }
    assert(args =~= svals(en.a.ns@, q, en.args@));
    assert(sl =~= svals(en.a.ns@, q, en.sls@)) by {
        assert forall|k: int| 0 <= k < sl.len() implies sl[k] == sval(en.a.ns@, q, en.sls@[k]) by { assert(args[k] == sval(en.a.ns@, q, en.args@[k])); }
    }
}

/// A fact of a `bool` argument.
#[verifier::spinoff_prover]
proof fn lemma_entry_fact(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, vs: Seq<SV>, t: usize, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), pinv(q, lay, s), vs.len() == ps.len(),
        fact_is(hid(rk), ns, t, vs, ps, j), arg_is(ns, vs[j], ps[j], regs(hid(rk), ps, j as nat)), args[j] == sval(ns, q, vs[j]),
    ensures val(ns, q, t) == 1,
{
    lemma_entry_int(w, i, sym, lay, args, sl, s, ps, rk, j, 1);
    let r = regs(hid(rk), ps, j as nat);
    lemma_at(w.m, inst_body(w.m, i)->Some_0, ps, rk, j as nat);
    assert(q.vars[V_GPR + arg_reg(r)] == s.gpr[arg_reg(r)]);
}

#[verifier::spinoff_prover]
proof fn lemma_en_facts(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho, en: En, ps: Seq<Par>, n: int)
    requires
        en_right(w.m, i, en, ps, n), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), pinv(q, lay, s),
        args == svals(en.a.ns@, q, en.args@), sl == svals(en.a.ns@, q, en.sls@),
    ensures facts_ok(en.a.ns@, q, en.facts@),
{
    hide(arg_is);
    hide(slot_is);
    hide(sig_is);
    hide(entry_rel);
    hide(wt_args);
    hide(fact_is);
    let (ns, vs, us) = (en.a.ns@, en.args@, en.sls@);
    assert forall|k: int| 0 <= k < en.facts@.len() implies val(ns, q, (#[trigger] en.facts@[k]).t) == en.facts@[k].v by {
        let t = en.facts@[k].t;
        if k >= n {
            assert(en.facts@[k] == en.facts@.skip(n)[k - n]);
            let j = choose|j: int| #[trigger] bound_is(ns, t, vs, us, ps, j);
            lemma_entry_bound(w, i, sym, lay, args, sl, s, ps, en.rk, ns, q, vs, us, t, j);
        } else {
            assert(en.facts@[k] == en.facts@.take(n)[k]);
            let j = choose|j: int| #[trigger] fact_is(hid(en.rk), ns, t, vs, ps, j);
            assert(0 <= j < vs.len()) by { reveal(fact_is); }
            assert(arg_is(ns, vs[j], ps[j], regs(hid(en.rk), ps, j as nat)));
            lemma_entry_fact(w, i, sym, lay, args, sl, s, ps, en.rk, ns, q, vs, t, j);
        }
    }
}

proof fn lemma_en_ok(m: MirCrate, i: nat, en: En, ps: Seq<Par>, n: int)
    requires en_right(m, i, en, ps, n),
    ensures en_ok(m, i, en),
{
    hide(rgs_ok);
    assert forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] pinv(q, lay, s) && q.mem == s.mem && q.vals == args implies en_at(en, w, r.sym, lay, args, sl, s, q) by {
        lemma_entry_parts(w, r, e, lay, args, sl, s);
        lemma_entry_common(w, i, r.sym, lay, args, sl, s);
        lemma_en_vals(w, i, r.sym, lay, args, sl, s, q, en, ps, n);
        lemma_en_facts(w, i, r.sym, lay, args, sl, s, q, en, ps, n);
        lemma_entry_gs(w, i, r.sym, lay, args, sl, s, ps, en.rk, en.gs@);
    }
}

/// A parameter that is no `&mut` has the slot `Unit`.
pub proof fn lemma_zst_slot(w: World, i: nat, args: Seq<Val>, sl: Seq<Val>, j: int)
    requires
        wt_args(w.m, i, args, sl), inst_body(w.m, i) matches Some(b) && 0 <= j < b.arg_count && !is_mut_ref(w.m, b.locals@[j + 1].ty),
    ensures sl[j] is Unit,
{
    let b = inst_body(w.m, i)->Some_0;
    assert(ctmir::sem::wt_val(w.m, b.locals@[j + 1].ty, args[j]));
}

/// What an entry says of a tuple, struct or enum argument: its registers hold it by its shape.
proof fn lemma_entry_agg(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK, j: int)
    requires sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), ps[j] is Val,
    ensures
        sl[j] is Unit,
        ({
            let r = regs(hid(rk), ps, j as nat);
            holds(ps[j]->Val_sh, args[j], par_rd(ps[j]->Val_at, s.gpr[arg_reg(r)], s.gpr[arg_reg(r + 1)]), 0)
        }),
{
    hide(repr);
    hide(arg_rep);
    hide(cursor);
    hide(arg_places);
    hide(regs);
    hide(ret_is);
    let b = inst_body(w.m, i)->Some_0;
    assert(par_is(w.m, b, j, ps[j]));
    lemma_par_any(w.m, b, j, ps[j]);
    lemma_zst_slot(w, i, args, sl, j);
    lemma_at(w.m, b, ps, rk, j as nat);
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    lemma_agg_rep(w, b, lay, args[j], sl[j], j as nat, s, ps[j]->Val_at, ps[j]->Val_sh, regs(hid(rk), ps, j as nat));
}

/// `arg_rep` of a tuple, struct or enum is `holds` of its registers.
pub proof fn lemma_agg_rep(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, at: RM, sh: crate::tv_layout::Sh, r: nat)
    requires
        val_is(w.m, b.locals@[j + 1int].ty, at, sh),
        arg_places(w.m, b, j) == if at is Two { seq![ArgAt::Reg(arg_reg(r)), ArgAt::Reg(arg_reg(r + 1))] } else { seq![ArgAt::Reg(arg_reg(r))] },
    ensures
        arg_rep(w, b, lay, v, slot, j, s)
            == (lay.ptrs[j as int] == Seq::<u64>::empty() && holds(sh, v, par_rd(at, s.gpr[arg_reg(r)], s.gpr[arg_reg(r + 1)]), 0)
                && extended(w.m, strip_pat(w.m, b.locals@[j + 1int].ty), s.gpr[arg_reg(r)], if at is Two { s.gpr[arg_reg(r + 1)] } else { 0 })),
{
    hide(extended);
    hide(repr);
    hide(shared_ok);
    hide(value_rd);
    hide(cursor);
    hide(arg_places);
    hide(pass_mode);
    let t0 = b.locals@[j + 1int].ty;
    lemma_val_is(w.m, t0, at, sh);
    let rd = par_rd(at, s.gpr[arg_reg(r)], s.gpr[arg_reg(r + 1)]);
    lemma_val_repr(w.m, t0, at, sh, v, rd, s.mem, shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1));
}

/// `lemma_entry_value` of an argument in registers by its shape.
#[verifier::spinoff_prover]
proof fn lemma_value_agg(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, v: SV, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), pinv(q, lay, s), q.mem == s.mem, q.vals == args, free_is(v, j),
        arg_is(ns, v, ps[j], regs(hid(rk), ps, j as nat)), ps[j] is Val,
    ensures args[j] == sval(ns, q, v),
{
    hide(entry_rel);
    hide(wt_args);
    hide(par_is);
    hide(le_bytes);
    hide(cursor);
    hide(sig_is);
    let r = regs(hid(rk), ps, j as nat);
    let (at, sh) = (ps[j]->Val_at, ps[j]->Val_sh);
    lemma_entry_agg(w, i, sym, lay, args, sl, s, ps, rk, j);
    assert(holds(sh, args[j], par_rd(at, q.vars[reg_var(r)], q.vars[reg_var(r + 1)]), 0));
}

/// `lemma_entry_value` of an argument in memory.
#[verifier::spinoff_prover]
proof fn lemma_value_at(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, v: SV, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), pinv(q, lay, s), q.mem == s.mem, q.vals == args, free_is(v, j),
        arg_is(ns, v, ps[j], regs(hid(rk), ps, j as nat)), ps[j] is At,
    ensures args[j] == sval(ns, q, v),
{
    hide(entry_rel);
    hide(wt_args);
    hide(par_is);
    hide(le_bytes);
    hide(cursor);
    let b = inst_body(w.m, i)->Some_0;
    let r = regs(hid(rk), ps, j as nat);
    lemma_at(w.m, b, ps, rk, j as nat);
    assert(q.vars[V_GPR + arg_reg(r)] == s.gpr[arg_reg(r)]);
    let (sh, k) = (ps[j]->At_sh, ps[j]->At_k);
    if !(k is Mut) {
        crate::tv_entry_at::lemma_entry_at(w, i, sym, lay, args, sl, s, ps, rk, j);
        let u = if k is Own { args[j] } else { *args[j]->Shr_0 };
        assert(holds(sh, u, mem_rd(q.mem, q.vars[reg_var(r)] as int), 0));
    }
}

/// `lemma_entry_value` of a slice or an array behind a reference.
#[verifier::spinoff_prover]
proof fn lemma_value_ref(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, v: SV, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), pinv(q, lay, s), q.mem == s.mem, q.vals == args, free_is(v, j),
        arg_is(ns, v, ps[j], regs(hid(rk), ps, j as nat)), ps[j] is Slice || ps[j] is Array,
    ensures args[j] == sval(ns, q, v),
{
    hide(entry_rel);
    hide(wt_args);
    hide(par_is);
    hide(le_bytes);
    hide(cursor);
    let b = inst_body(w.m, i)->Some_0;
    let r = regs(hid(rk), ps, j as nat);
    lemma_at(w.m, b, ps, rk, j as nat);
    assert(q.vars[V_GPR + arg_reg(r)] == s.gpr[arg_reg(r)]);
    lemma_entry_ref(w, i, sym, lay, args, sl, s, ps, rk, j);
    let a = *v->Shr_0;
    let (p, n, z) = (a->Arr_p, a->Arr_n, a->Arr_w);
    assert(val(ns, q, p) == q.vars[reg_var(r)]);
    if ps[j] is Slice {
        assert(q.vars[V_GPR + arg_reg(r + 1)] == s.gpr[arg_reg(r + 1)]);
        assert(val(ns, q, n) == q.vars[reg_var(r + 1)]);
    }
    let count = val(ns, q, n);
    assert(sval(ns, q, a)->Arr_0 =~= arr_at(s.mem, val(ns, q, p), count, z));
    assert(sval(ns, q, a) == Val::Arr(arr_at(s.mem, val(ns, q, p), count, z)));
    assert(sval(ns, q, v) == Val::Shr(Box::new(sval(ns, q, a))));
}

/// Argument `j` is what its term says.
#[verifier::spinoff_prover]
proof fn lemma_entry_value(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, v: SV, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), pinv(q, lay, s), q.mem == s.mem, q.vals == args, free_is(v, j),
        arg_is(ns, v, ps[j], regs(hid(rk), ps, j as nat)),
    ensures args[j] == sval(ns, q, v),
{
    hide(entry_rel);
    hide(wt_args);
    hide(par_is);
    hide(le_bytes);
    hide(cursor);
    hide(holds);
    let b = inst_body(w.m, i)->Some_0;
    let r = regs(hid(rk), ps, j as nat);
    match ps[j] {
        Par::Int(wj) => {
            lemma_at(w.m, b, ps, rk, j as nat);
            assert(q.vars[V_GPR + arg_reg(r)] == s.gpr[arg_reg(r)]);
            lemma_entry_int(w, i, sym, lay, args, sl, s, ps, rk, j, wj);
            assert(val(ns, q, v->Int_0) == q.vars[reg_var(r)] as nat % bmod(nbytes(wj) as u8));
        },
        Par::Zst => { assert(par_is(w.m, b, j, ps[j])); lemma_par_any(w.m, b, j, ps[j]); },
        Par::Val { .. } => lemma_value_agg(w, i, sym, lay, args, sl, s, ps, rk, ns, q, v, j),
        Par::At { .. } => lemma_value_at(w, i, sym, lay, args, sl, s, ps, rk, ns, q, v, j),
        _ => lemma_value_ref(w, i, sym, lay, args, sl, s, ps, rk, ns, q, v, j),
    }
}

/// Slot `j` is what its term says.
proof fn lemma_entry_slot(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ps: Seq<Par>, rk: RK,
    ns: Seq<Node>, q: Rho, v: SV, j: int)
    requires
        sig_is(w.m, i, ps, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ps.len(), pinv(q, lay, s), q.mem == s.mem,
        slot_is(ns, v, ps[j], regs(hid(rk), ps, j as nat)),
    ensures sl[j] == sval(ns, q, v),
{
    hide(entry_rel);
    hide(wt_args);
    hide(holds);
    hide(par_is);
    let b = inst_body(w.m, i)->Some_0;
    assert(par_is(w.m, b, j, ps[j]));
    if is_mut(ps[j]) {
        let r = regs(hid(rk), ps, j as nat);
        lemma_at(w.m, b, ps, rk, j as nat);
        assert(q.vars[V_GPR + arg_reg(r)] == s.gpr[arg_reg(r)]);
        crate::tv_entry_at::lemma_entry_at(w, i, sym, lay, args, sl, s, ps, rk, j);
        assert(holds(ps[j]->At_sh, sl[j], mem_rd(q.mem, q.vars[reg_var(r)] as int), 0));
    } else {
        lemma_par_any(w.m, b, j, ps[j]);
        lemma_zst_slot(w, i, args, sl, j);
        lemma_cv(CVal::Unit);
    }
}

/// The parts of `entry_rel` that do not depend on the signature.
proof fn lemma_entry_common(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry_rel(w, i, sym, lay, args, sl, s),
    ensures
        mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + sym) && !s.df && state_ok(s),
        lay.rsp == s.gpr[4] && lay.ret == le_bytes(s.mem, s.gpr[4], 8),
{
    let b = inst_body(w.m, i)->Some_0;
    lemma_stack(w.img, lay, cursor(w.m, b, b.arg_count as nat).1, s);
}

/// The result part of `exit_rel`.
proof fn lemma_exit_ret(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState, ps: Seq<Par>, rk: RK, en: Ends, gs: Seq<Rg>)
    requires sig_is(w.m, i, ps, rk), gs_all(rk, gs, ps), entry_rel(w, i, sym, lay, args, sl, s), at_ret(rk, en, gs, fr, lay, s, s2),
    ensures ({
        let b = inst_body(w.m, i)->Some_0;
        let st = cursor(w.m, b, b.arg_count as nat).1;
        ret_rep(w, b, lay, fr.locals[0], s2, |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int))
    }),
{
    hide(arg_rep);
    hide(entry_rel);
    let b = inst_body(w.m, i)->Some_0;
    lemma_widths();
    let st = cursor(w.m, b, b.arg_count as nat).1;
    let ok = |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int);
    assert(ret_rep(w, b, lay, fr.locals[0], s2, ok)) by {
        if rk.at is Area {
            lemma_entry_area(w, i, sym, lay, args, sl, s, ps, rk);
            let rd = mem_rd(s2.mem, lay.ptrs[rk.slots as int][0] as int);
            assert(crate::tv_layout::holds(rk.sh, fr.locals[0], rd, 0));
            assert(repr(w.m, b.locals@[0].ty, fr.locals[0], rd, 0, s2.mem, ok));
        } else if !(rk.at is Ignore) {
            let rd = crate::tv_ret::ret_rd(rk.at, s2);
            assert(crate::tv_layout::holds(rk.sh, fr.locals[0], rd, 0));
            assert(repr(w.m, b.locals@[0].ty, fr.locals[0], rd, 0, s2.mem, ok));
        }
    }
}

/// What the call may not change is in no exclusive region.
proof fn lemma_kept_x(w: World, b: Body, lay: Layout, s: MState, gs: Seq<Rg>, a: u64)
    requires kept(w, b, lay, a), forall|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x ==> rg_excl(w, b, lay, gs[k], s),
    ensures !xset(gs, s, a),
{
    hide(excl);
    hide(cursor);
    if xset(gs, s, a) {
        let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], s, a);
        assert(excl(w.m, b, lay.ptrs, gs[k].arg as int) is Some);
    }
}

proof fn lemma_exit(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState, ps: Seq<Par>, rk: RK, en: Ends, gs: Seq<Rg>)
    requires sig_is(w.m, i, ps, rk), gs_all(rk, gs, ps), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), muts_are(en.muts@, ps, 0), at_ret(rk, en, gs, fr, lay, s, s2),
    ensures exit_rel(w, i, lay, fr, s, s2),
{
    hide(arg_rep);
    hide(entry_rel);
    hide(ret_rep);
    let b = inst_body(w.m, i)->Some_0;
    lemma_entry_common(w, i, sym, lay, args, sl, s);
    lemma_widths();
    let st = cursor(w.m, b, b.arg_count as nat).1;
    let ok = |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int);
    assert(sysv_ret(s, s2));
    lemma_exit_ret(w, i, sym, lay, args, sl, s, fr, s2, ps, rk, en, gs);
    assert forall|j: int| 0 <= j < b.arg_count && is_mut_ref(w.m, (#[trigger] b.locals@[j + 1]).ty) implies
        pointee_repr(w.m, rigid(w.m, strip_pat(w.m, b.locals@[j + 1].ty))->Some_0->Ref_1, fr.slots[j], lay.ptrs[j][0] as int, lay.ptrs[j][1] as nat, s2.mem, |a: int, n: int| true, ok) by {
        assert(par_is(w.m, b, j, ps[j]));
        lemma_par_any(w.m, b, j, ps[j]);
        let k = choose|k: int| 0 <= k < en.muts@.len() && (#[trigger] en.muts@[k]).arg == j && en.muts@[k].sh == ps[j]->At_sh;
        assert(crate::tv_shape::mu_ok(en.muts@[k], lay, fr, s2));
        crate::tv_entry_at::lemma_exit_mut(w, i, sym, lay, args, sl, s, ps, rk, j, fr.slots[j], s2.mem, ok);
    }
    lemma_entry_gs(w, i, sym, lay, args, sl, s, ps, rk, gs);
    assert forall|a: u64| #[trigger] s.mem.dom().contains(a) && kept(w, b, lay, a) implies s2.mem[a] == s.mem[a] by {
        assert(!own(lay, a));
        lemma_kept_x(w, b, lay, s, gs, a);
    }
}

proof fn lemma_ex_ok(m: MirCrate, i: nat, rk: RK, en: Ends, gs: Seq<Rg>, ps: Seq<Par>)
    requires sig_is(m, i, ps, rk), gs_all(rk, gs, ps), muts_are(en.muts@, ps, 0),
    ensures ex_ok(m, i, rk, en, gs),
{
    assert forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, en, gs, fr, lay, s, s2)
        implies exit_rel(w, i, lay, fr, s, s2) by {
        lemma_entry_parts(w, r, e, lay, args, sl, s);
        lemma_exit(w, i, r.sym, lay, args, sl, s, fr, s2, ps, rk, en, gs);
    }
}

pub fn entry_of(m: &MirCrate, tb: &Tabs, i: usize) -> (r: Option<En>)
    requires tabs_ok(*m, *tb),
    ensures
        r matches Some(en) ==> en.a.wf() && svs_in(en.a.ns@, en.args@) && svs_in(en.a.ns@, en.sls@) && facts_in(en.a.ns@, en.facts@) && en_ok(*m, i as nat, en) && ex_ok(*m, i as nat, en.rk, en.ends, en.gs@),
{
    let (ps, rk) = match x_sig(m, tb, i) { Some(x) => x, None => return None };
    proof {
        let b = inst_body(*m, i as nat)->Some_0;
        assert forall|j: int| 0 <= j < ps@.len() implies (#[trigger] ps@[j] matches Par::Int(w) ==> w == 1 || w == 8 || w == 16 || w == 32 || w == 64) && par_ok(ps@[j]) by {
            assert(par_is(*m, b, j, ps@[j]));
        }
    }
    let area = matches!(rk.at, RM::Area);
    let h: usize = if area { 1 } else { 0 };
    let (a, args, facts, mut gs) = match x_args(&ps, h) { Some(o) => o, None => return None };
    let (mut a, mut facts) = (a, facts);
    let ghost a0 = a;
    let sls = match x_slots(&mut a, &ps, h) { Some(v) => v, None => return None };
    let ghost a1 = a;
    proof {
        lemma_args_ext(h as nat, a0, a1, args@, ps@, facts@);
        assert forall|k: int| 0 <= k < args@.len() implies sv_in(a1.ns@, #[trigger] args@[k]) by { lemma_sval_ext(a0, a1, rho0(), args@[k]); }
    }
    let mut more = crate::tv_entry_max::x_all_bounds(&mut a, &ps, &args, &sls);
    let ghost (f0, f1) = (facts@, more@);
    facts.append(&mut more);
    proof {
        assert(facts@.take(f0.len() as int) =~= f0 && facts@.skip(f0.len() as int) =~= f1);
        lemma_args_ext(h as nat, a1, a, args@, ps@, f0);
        assert forall|k: int| 0 <= k < args@.len() implies sv_in(a.ns@, #[trigger] args@[k]) by { lemma_sval_ext(a1, a, rho0(), args@[k]); }
        assert forall|k: int| 0 <= k < sls@.len() implies sv_in(a.ns@, #[trigger] sls@[k]) by { lemma_sval_ext(a1, a, rho0(), sls@[k]); }
        assert forall|k: int| 0 <= k < sls@.len() implies slot_is(a.ns@, #[trigger] sls@[k], ps@[k], regs(h as nat, ps@, k as nat)) by {
            assert(slot_is(a1.ns@, sls@[k], ps@[k], regs(h as nat, ps@, k as nat)));
            if is_mut(ps@[k]) { lemma_mem_sv_ext(a1, a, ps@[k]->At_sh, reg_var(regs(h as nat, ps@, k as nat)), sls@[k]); }
        }
        assert forall|k: int| 0 <= k < facts@.len() implies (#[trigger] facts@[k]).t < a.ns@.len() by {
            if k < f0.len() { assert(facts@[k] == f0[k]); } else { assert(facts@[k] == f1[k - f0.len()]); }
        }
    }
    let ghost g0 = gs@;
    if area { gs.push(Rg { arg: rk.slots, p: 7, len: RLen::Fix(rk.z), w: 1, x: true }); }
    assert(area ==> gs@.drop_last() =~= g0);
    let ghost gps = ps@;
    let muts = x_muts(ps);
    let en = En { a, args, sls, facts, rk, ends: Ends { muts }, gs };
    proof {
        assert(facts_in(en.a.ns@, en.facts@));
        lemma_en_ok(*m, i as nat, en, gps, f0.len() as int);
        lemma_ex_ok(*m, i as nat, rk, en.ends, en.gs@, gps);
    }
    Some(en)
}

} // verus!
