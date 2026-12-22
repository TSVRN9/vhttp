//! What exchanges a step makes: none, or one, by the system call wrapper.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[allow(unused_imports)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[allow(unused_imports)]
use crate::sem_eff_sys::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// `b` is `a` and at most one exchange more.
pub open spec fn one_io(a: Io, b: Io) -> bool { b == a || (b.len() == a.len() + 1 && b.take(a.len() as int) == a) }

pub open spec fn one_l(io: Io, r: LRes) -> bool { r matches LRes::Val(_, io2, _) ==> one_io(io, io2) }

pub open spec fn one_s(io: Io, s: St) -> bool { s matches St::Go(c) ==> one_io(io, c.io) }

proof fn lemma_sys1(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures one_l(io, sys_leaf(e, mem, io, vs)),
{
    if let LRes::Val(_, io2, _) = sys_leaf(e, mem, io, vs) { if io2.len() == io.len() + 1 { assert(io2.take(io.len() as int) =~= io); } }
}

proof fn lemma_ptr1a(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    requires l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq,
    ensures ptr_leaf(m, e, mem, io, l, t, p, vs, rt) matches LRes::Val(_, io2, _) ==> io2 == io,
{
    hide(swap); hide(store); hide(load); hide(copy_mem); hide(ptr_dist); hide(arith_offset); hide(raw_eq); hide(ptr_arg); hide(num_arg); hide(crate::sem_eff_ty::int_val);
}

proof fn lemma_ptr1b(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    requires !(l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq),
    ensures ptr_leaf(m, e, mem, io, l, t, p, vs, rt) matches LRes::Val(_, io2, _) ==> io2 == io,
{
    hide(get); hide(set); hide(cxchg); hide(crate::sem_eff_ty::int_val); hide(ptr_arg);
}

proof fn lemma_ptr1(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures ptr_leaf(m, e, mem, io, l, t, p, vs, rt) matches LRes::Val(_, io2, _) ==> io2 == io,
{
    if l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq { lemma_ptr1a(m, e, mem, io, l, t, p, vs, rt); } else { lemma_ptr1b(m, e, mem, io, l, t, p, vs, rt); }
}

proof fn lemma_heap1(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures heap_leaf(e, mem, io, l, vs) matches LRes::Val(_, io2, _) ==> io2 == io,
{
}

proof fn lemma_leaf1(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures one_l(io, leaf(m, e, mem, io, l, g, vs, rt)),
{
    lemma_sys1(e, mem, io, vs);
    lemma_heap1(e, mem, io, l, vs);
    if vs.len() == nargs_of(l) && !(l is Nop) {
        if let Some(t) = ty_arg(g) { if let Ok(p) = ptr_arg(vs[0]) { lemma_ptr1(m, e, mem, io, l, t, p, vs, rt); } }
    }
}

proof fn lemma_call1(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    ensures one_s(c.io, call(m, e, c, mem, fr, t, dest, next)),
{
    if t.j < m.insts@.len() {
        if let Some(l) = leaf_of(m.insts@[t.j as int]) { lemma_leaf1(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 }); }
    }
}

proof fn lemma_ret1(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires t is Return, !e.strict,
    ensures one_s(c.io, term(m, e, c, b, mem, fr, t)),
{
    crate::leak_step::lemma_open_tret(m, e, c, b, mem, fr, t);
    crate::leak_step::lemma_open_ret(m, e, c, b, mem, fr);
}

proof fn lemma_drop1(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    ensures one_s(c.io, drop(m, e, c, mem, fr, pl, k)),
{
    crate::leak_step::lemma_open_drop(m, e, c, mem, fr, pl, k);
    if let Ok(Some(t)) = crate::leak_step::glue(m, e, mem, pl) { lemma_call1(m, e, c, mem, fr, t, None, Some(k)); }
}

proof fn lemma_tcall1(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires t is Call,
    ensures one_s(c.io, term(m, e, c, b, mem, fr, t)),
{
    crate::leak_step::lemma_open_tcall(m, e, c, b, mem, fr, t);
    if let TerminatorKind::Call { func, args, destination, target, .. } = t {
        if let Ok((g, d)) = crate::leak_step::callee(m, e, b, mem, fr, func, args@, destination) { lemma_call1(m, e, c, mem, fr, g, Some(d), crate::leak_step::next_of(target)); }
    }
}

proof fn lemma_tdrop1(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires t is Drop,
    ensures one_s(c.io, term(m, e, c, b, mem, fr, t)),
{
    crate::leak_step::lemma_open_dr(m, e, c, b, mem, fr, t);
    if let TerminatorKind::Drop { place: p, target, .. } = t { if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_drop1(m, e, c, mem, fr, pl, target as nat); } }
}

proof fn lemma_term1(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires !e.strict,
    ensures one_s(c.io, term(m, e, c, b, mem, fr, t)),
{
    if t is Call { lemma_tcall1(m, e, c, b, mem, fr, t); } else if t is Drop { lemma_tdrop1(m, e, c, b, mem, fr, t); } else if t is Return { lemma_ret1(m, e, c, b, mem, fr, t); }
    else { crate::leak_tm::lemma_term_stays(m, e, c, b, mem, fr, t); }
}

/// **A step makes one exchange at most.**
pub proof fn lemma_step1(m: MirCrate, e: EEnv, c: Cfg)
    requires !e.strict,
    ensures one_s(c.io, step(m, e, c)),
{
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let f = c.stk.last();
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let k = b.blocks@[f.bb as int];
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) { lemma_term1(m, e, c, b, m1, f1, k.terminator.kind); }
            }
        }
    }
}

} // verus!
