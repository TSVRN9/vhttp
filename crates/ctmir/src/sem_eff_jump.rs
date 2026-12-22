//! **Where a `SwitchInt` and an `Assert` go**, by the number of their operand.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::find_from;
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
use vstd::prelude::*;

verus! {

proof fn lemma_find<T>(s: Seq<T>, p: spec_fn(T) -> bool, k: nat)
    requires k <= s.len(),
    ensures match find_from(s, p, k) { Some(j) => k <= j < s.len() && p(s[j as int]), None => forall|j: int| k <= j < s.len() ==> !p(#[trigger] s[j]) },
    decreases s.len() - k,
{
    if k < s.len() && !p(s[k as int]) { lemma_find(s, p, k + 1); }
}

/// What `pick` picks: a branch with the number, or, if there is none, the last way.
pub proof fn lemma_pick(tg: SwitchTargets, x: u128)
    ensures (exists|k: int| 0 <= k < tg.branches@.len() && (#[trigger] tg.branches@[k]).0 == x && pick(tg, x) == tg.branches@[k].1)
        || ((forall|k: int| 0 <= k < tg.branches@.len() ==> (#[trigger] tg.branches@[k]).0 != x) && pick(tg, x) == tg.otherwise),
{
    let s = tg.branches@;
    assert forall|p: spec_fn((u128, BasicBlockIdx)) -> bool| match #[trigger] find_from(s, p, 0) { Some(j) => 0 <= j < s.len() && p(s[j as int]), None => forall|j: int| 0 <= j < s.len() ==> !p(#[trigger] s[j]) } by {
        lemma_find(s, p, 0);
    }
}

pub proof fn lemma_switch(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, d: Operand, tg: SwitchTargets, v: EV)
    requires oper(m, e, b, mem, fr, d) == Ok::<EV, Er>(v), v.bs.len() <= 16,
    ensures term(m, e, c, b, mem, fr, TerminatorKind::SwitchInt { discr: d, targets: tg }) == match dec(v.bs) { Some(x) => at(c, mem, fr, pick(tg, x as u128)), None => stop(c, Er::Ub(Uk::Invalid)) },
{
}

pub proof fn lemma_assert(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, k: TerminatorKind, d: Operand, v: EV, y: bool, to: usize)
    requires k matches TerminatorKind::Assert { cond, expected, target, .. } && cond == d && y == expected && target == to, oper(m, e, b, mem, fr, d) == Ok::<EV, Er>(v), v.bs.len() <= 16,
    ensures term(m, e, c, b, mem, fr, k) == match dec(v.bs) { Some(x) => if (x as u128 != 0) == y { at(c, mem, fr, to as nat) } else { stop(c, Er::Panic) }, None => stop(c, Er::Ub(Uk::Invalid)) },
{
    hide(call);
    hide(ret);
    hide(drop);
    hide(place);
    hide(oper);
    hide(opers);
    hide(target_of);
    hide(dec);
}

} // verus!
