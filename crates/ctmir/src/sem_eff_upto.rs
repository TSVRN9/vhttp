//! **A block up to the call at its end.** `sem_eff_run::step` on a block that ends in `Call` is its statements, the evaluation of the call (`calls_to`: whom, with what, the result to where),
//! and `call`. What comes before `call` is the same under every environment that puts the block's new objects at the same places (`thm_upto`), as `thm_blank` says of the whole step.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_blank::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
use vstd::prelude::*;

verus! {

pub open spec fn next_of(t: Option<usize>) -> Option<nat> { match t { Some(k) => Some(k as nat), None => None } }

/// The call that the terminator `t` makes from the activation `fr` on the memory `mem`.
pub open spec fn calls_to(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, t: TerminatorKind) -> Result<(Tgt, Pl, Option<nat>), Er> {
    match t {
        TerminatorKind::Call { func, args, destination, target, .. } => match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args@, args@.len()), place(m, e, b, mem, fr, destination)) {
            (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) { Ok(g) => Ok((g, d, next_of(target))), Err(r) => Err(r) },
            (Err(r), _, _) => Err(r),
            (_, Err(r), _) => Err(r),
            (_, _, Err(r)) => Err(r),
        },
        _ => Err(Er::Unsup),
    }
}

pub open spec fn called(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, o: Result<(Tgt, Pl, Option<nat>), Er>) -> St {
    match o { Ok((g, d, k)) => call(m, e, c, mem, fr, g, Some(d), k), Err(r) => stop(c, r) }
}

/// A `Call` is that call.
proof fn lemma_term_call(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires t is Call,
    ensures term(m, e, c, b, mem, fr, t) == called(m, e, c, mem, fr, calls_to(m, e, b, mem, fr, t)),
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(call);
}

/// The block that `c` is at.
pub open spec fn at_code(m: MirCrate, c: Cfg, b: Body, k: BasicBlock) -> bool {
    c.stk.len() > 0 && ({ let f = c.stk.last(); f.inst < m.insts@.len() && m.insts@[f.inst as int].body == Some(b) && f.bb < b.blocks@.len() && b.blocks@[f.bb as int] == k })
}

/// **The step of a block that ends in a call**: the statements leave `mem` and `fr`, and the call follows.
pub proof fn lemma_step_call(m: MirCrate, e: EEnv, c: Cfg, b: Body, k: BasicBlock, r: Result<(Mem, EFr), Er>)
    requires at_code(m, c, b, k), k.terminator.kind is Call, stmts(m, e, b, c.mem, c.stk.last(), k.statements@, k.statements@.len()) == r,
    ensures step(m, e, c) == match r { Ok((mem, fr)) => called(m, e, c, mem, fr, calls_to(m, e, b, mem, fr, k.terminator.kind)), Err(x) => stop(c, x) },
{
    hide(stmts);
    hide(term);
    hide(called);
    hide(calls_to);
    if let Ok((mem, fr)) = r { lemma_term_call(m, e, c, b, mem, fr, k.terminator.kind); }
}

/// **What comes before the call is the same under `e` as under `u`**, if `u` finds an address for every object that the statements make.
pub proof fn thm_upto(m: MirCrate, e: EEnv, u: EEnv, n: nat, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>)
    requires up(e, u, n), u.strict == e.strict, u.num == e.num, u.glob == e.glob, u.func == e.func, u.cmp == e.cmp,
    ensures upr(stmts(m, e, b, mem, fr, ss, ss.len()), stmts(m, u, b, mem, fr, ss, ss.len())),
        forall|m1: Mem, f1: EFr, t: TerminatorKind| #[trigger] calls_to(m, e, b, m1, f1, t) == calls_to(m, u, b, m1, f1, t),
{
    hide(stmts);
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    assert(alt(e, u) == u);
    lemma_stmts(m, e, u, b, mem, fr, ss, ss.len(), n);
    assert forall|m1: Mem, f1: EFr, t: TerminatorKind| #[trigger] calls_to(m, e, b, m1, f1, t) == calls_to(m, u, b, m1, f1, t) by {
        if let TerminatorKind::Call { func, args, destination, .. } = t {
            lemma_oper(m, e, u, b, m1, f1, func);
            lemma_opers(m, e, u, b, m1, f1, args@, args@.len());
            lemma_place(m, e, u, b, m1, f1, destination);
            if let (Ok(g), Ok(vs)) = (oper(m, e, b, m1, f1, func), opers(m, e, b, m1, f1, args@, args@.len())) { lemma_target(m, e, u, m1, g, vs); }
        }
    }
}

} // verus!
