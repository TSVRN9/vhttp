//! **What a terminator reads**: the number of a `SwitchInt`'s or an `Assert`'s operand, and of the configuration only what lies below the last activation.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::find_from;
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::{leaf, leaf_of};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::{int_val, norm, szal, tnorm};
#[cfg(verus_keep_ghost)]
use crate::sem_heap::BShape;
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

/// Where the operand has no value, neither goes on.
pub proof fn lemma_switch_err(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, k: TerminatorKind, d: Operand, r: Er)
    requires
        oper(m, e, b, mem, fr, d) == Err::<EV, Er>(r),
        match k { TerminatorKind::SwitchInt { discr, .. } => discr == d, TerminatorKind::Assert { cond, .. } => cond == d, _ => false },
    ensures term(m, e, c, b, mem, fr, k) == stop(c, r),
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

pub proof fn lemma_none(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, k: TerminatorKind)
    requires k is Unreachable || k is Abort,
    ensures term(m, e, c, b, mem, fr, k) == stop(c, if k is Abort { Er::Panic } else { Er::Ub(Uk::Unreachable) }),
{
    hide(call);
    hide(ret);
    hide(drop);
    hide(place);
    hide(oper);
    hide(opers);
}

/// The statements that do nothing.
pub open spec fn idle(k: StatementKind) -> bool {
    k is FakeRead || k is PlaceMention || k is AscribeUserType || k is Coverage || k is ConstEvalCounter || k is Nop
}

pub proof fn lemma_idle(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, k: StatementKind)
    requires idle(k),
    ensures stmt(m, e, b, mem, fr, k) == Ok::<(Mem, EFr), Er>((mem, fr)),
{
}

/// `Assume` is undefined unless its operand is 1.
pub proof fn lemma_hint(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, d: Operand)
    ensures stmt(m, e, b, mem, fr, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d))) == match oper(m, e, b, mem, fr, d) {
        Ok(v) => if int_val(v.bs) == Ok::<u128, Er>(1) { Ok::<(Mem, EFr), Er>((mem, fr)) } else { Err(Er::Ub(Uk::Unreachable)) }, Err(r) => Err(r) },
{
    hide(oper);
}

/// A call of a function with a body, on arguments that fit its parameters, as `args` has them.
pub proof fn lemma_call_body(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>, b: Body, args: Seq<Seq<AB>>)
    requires
        !e.strict, t.j < m.insts@.len(), ({ let x = m.insts@[t.j as int]; (x.kind is Item || x.kind is Shim) && x.body == Some(b) && leaf_of(x) is None && !(panics(x) && next is None) }),
        params(m, b, t.vs) matches Ok(ps) && ps.len() == b.arg_count && b.arg_count < b.locals@.len() && param_bytes(m, b, ps, ps.len()) == Ok::<Seq<Seq<AB>>, Er>(args),
    ensures
        call(m, e, c, mem, fr, t, dest, next) == match new_locals(m, e, mem, b, args, b.locals@.len()) {
            Ok((m1, locs)) => St::Go(Cfg { mem: m1, stk: c.stk.update(c.stk.len() - 1, fr).push(EFr { inst: t.j, bb: 0, locs, muts: muts_of(m, b, params(m, b, t.vs)->Ok_0), dest, next }), io: c.io }),
            Err(r) => stop(c, r),
        },
{
    hide(leaf);
    hide(leaf_of);
    hide(panics);
    hide(params);
    hide(param_bytes);
    hide(new_locals);
    hide(muts_of);
    hide(set);
}

/// The locals of a call: what was there stays, and the new ones are on the stack.
pub proof fn lemma_locals_new(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    ensures new_locals(m, e, mem, b, args, n) matches Ok((m1, _)) ==> m1.objs.len() == mem.objs.len() + n && m1.log == mem.log && m1.maps == mem.maps
        && (forall|k: int| 0 <= k < mem.objs.len() ==> #[trigger] m1.objs[k] == mem.objs[k]) && forall|k: int| mem.objs.len() <= k < m1.objs.len() ==> (#[trigger] m1.objs[k]).kind is Stack,
    decreases n,
{
    if n > 0 { lemma_locals_new(m, e, mem, b, args, (n - 1) as nat); }
}

/// Where they lie is all that they take from the environment.
pub proof fn lemma_locals_env(m: MirCrate, e: EEnv, e2: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    requires forall|sh: Seq<BShape>, z: nat, al: nat| mem.objs.len() <= sh.len() < mem.objs.len() + n ==> #[trigger] (e.stack)(sh, z, al) == (e2.stack)(sh, z, al),
    ensures new_locals(m, e, mem, b, args, n) == new_locals(m, e2, mem, b, args, n),
    decreases n,
{
    if n > 0 {
        lemma_locals_env(m, e, e2, mem, b, args, (n - 1) as nat);
        lemma_locals_new(m, e, mem, b, args, (n - 1) as nat);
    }
}

/// So a call ends alike in two environments that place its locals alike.
pub proof fn lemma_call_same(m: MirCrate, e: EEnv, e2: EEnv, c: Cfg, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>, b: Body, args: Seq<Seq<AB>>)
    requires
        !e.strict, !e2.strict, t.j < m.insts@.len(), ({ let x = m.insts@[t.j as int]; (x.kind is Item || x.kind is Shim) && x.body == Some(b) && leaf_of(x) is None && !(panics(x) && next is None) }),
        params(m, b, t.vs) matches Ok(ps) && ps.len() == b.arg_count && b.arg_count < b.locals@.len() && param_bytes(m, b, ps, ps.len()) == Ok::<Seq<Seq<AB>>, Er>(args),
        forall|sh: Seq<BShape>, z: nat, al: nat| c.mem.objs.len() <= sh.len() < c.mem.objs.len() + b.locals@.len() ==> #[trigger] (e.stack)(sh, z, al) == (e2.stack)(sh, z, al),
    ensures
        call(m, e, c, c.mem, fr, t, dest, next) == call(m, e2, c, c.mem, fr, t, dest, next),
        call(m, e, c, c.mem, fr, t, dest, next) matches St::Go(c2) ==> (new_locals(m, e, c.mem, b, args, b.locals@.len()) matches Ok((m1, _)) && c2.mem == m1) && c2.stk.len() == c.stk.len() + 1 && c2.stk.drop_last() == c.stk.update(c.stk.len() - 1, fr),
{
    hide(call);
    hide(params);
    hide(param_bytes);
    hide(new_locals);
    hide(muts_of);
    hide(leaf_of);
    hide(panics);
    lemma_call_body(m, e, c, c.mem, fr, t, dest, next, b, args);
    lemma_call_body(m, e2, c, c.mem, fr, t, dest, next, b, args);
    lemma_locals_env(m, e, e2, c.mem, b, args, b.locals@.len());
    if let St::Go(c2) = call(m, e, c, c.mem, fr, t, dest, next) { assert(c2.stk.drop_last() =~= c.stk.update(c.stk.len() - 1, fr)); }
}

/// A call whose callee and arguments have a value.
pub proof fn lemma_call_term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, k: TerminatorKind)
    requires k is Call,
    ensures term(m, e, c, b, mem, fr, k) == match (oper(m, e, b, mem, fr, k->Call_func), opers(m, e, b, mem, fr, k->Call_args@, k->Call_args@.len()), place(m, e, b, mem, fr, k->Call_destination)) {
        (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) { Ok(g) => call(m, e, c, mem, fr, g, Some(d), match k->Call_target { Some(k) => Some(k as nat), None => None }), Err(r) => stop(c, r) },
        (Err(r), _, _) => stop(c, r),
        (_, Err(r), _) => stop(c, r),
        (_, _, Err(r)) => stop(c, r),
    },
{
    hide(call);
    hide(ret);
    hide(drop);
    hide(place);
    hide(oper);
    hide(opers);
    hide(target_of);
}

proof fn lemma_call_top(m: MirCrate, e: EEnv, c: Cfg, d: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires c.stk.len() > 0, d.stk.len() == c.stk.len(), d.stk.drop_last() == c.stk.drop_last(), d.io == c.io,
    ensures call(m, e, d, mem, fr, t, dest, next) == call(m, e, c, mem, fr, t, dest, next),
{
    lemma_last_same(c, d);
}

proof fn lemma_last_same(c: Cfg, d: Cfg)
    requires c.stk.len() > 0, d.stk.len() == c.stk.len(), d.stk.drop_last() == c.stk.drop_last(),
    ensures forall|f: EFr| d.stk.update(d.stk.len() - 1, f) == #[trigger] c.stk.update(c.stk.len() - 1, f),
{
    assert forall|f: EFr| d.stk.update(d.stk.len() - 1, f) == #[trigger] c.stk.update(c.stk.len() - 1, f) by {
        assert forall|i: int| 0 <= i < c.stk.len() - 1 implies d.stk[i] == c.stk[i] by {
            assert(d.stk.drop_last() == d.stk.subrange(0, d.stk.len() - 1) && c.stk.drop_last() == c.stk.subrange(0, c.stk.len() - 1));
            assert(d.stk.subrange(0, d.stk.len() - 1)[i] == d.stk[i] && c.stk.subrange(0, c.stk.len() - 1)[i] == c.stk[i]);
        }
        assert(d.stk.update(d.stk.len() - 1, f) =~= c.stk.update(c.stk.len() - 1, f));
    }
}

proof fn lemma_drop_top(m: MirCrate, e: EEnv, c: Cfg, d: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    requires c.stk.len() > 0, d.stk.len() == c.stk.len(), d.stk.drop_last() == c.stk.drop_last(), d.io == c.io,
    ensures drop(m, e, d, mem, fr, pl, k) == drop(m, e, c, mem, fr, pl, k),
{
    hide(call);
    lemma_last_same(c, d);
    assert forall|t: Tgt| call(m, e, d, mem, fr, t, None, Some(k)) == #[trigger] call(m, e, c, mem, fr, t, None, Some(k)) by { lemma_call_top(m, e, c, d, mem, fr, t, None, Some(k)); }
}

/// **Two configurations that differ in memory and in the last activation alone** have the same end of a block that runs as `fr` on `mem`.
pub proof fn lemma_term_top(m: MirCrate, e: EEnv, c: Cfg, d: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires c.stk.len() > 0, d.stk.len() == c.stk.len(), d.stk.drop_last() == c.stk.drop_last(), d.io == c.io,
    ensures term(m, e, d, b, mem, fr, t) == term(m, e, c, b, mem, fr, t),
{
    hide(call);
    hide(drop);
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    lemma_last_same(c, d);
    assert forall|g: Tgt, q: Option<Pl>, k: Option<nat>| call(m, e, d, mem, fr, g, q, k) == #[trigger] call(m, e, c, mem, fr, g, q, k) by { lemma_call_top(m, e, c, d, mem, fr, g, q, k); }
    assert forall|pl: Pl, k: nat| drop(m, e, d, mem, fr, pl, k) == #[trigger] drop(m, e, c, mem, fr, pl, k) by { lemma_drop_top(m, e, c, d, mem, fr, pl, k); }
}

/// A step, where the body and the block are there.
pub proof fn lemma_step(m: MirCrate, e: EEnv, c: Cfg, b: Body)
    requires c.stk.len() > 0, c.stk.last().inst < m.insts@.len(), m.insts@[c.stk.last().inst as int].body == Some(b), c.stk.last().bb < b.blocks@.len(),
    ensures ({
        let k = b.blocks@[c.stk.last().bb as int];
        step(m, e, c) == match stmts(m, e, b, c.mem, c.stk.last(), k.statements@, k.statements@.len()) { Ok((m1, f1)) => term(m, e, c, b, m1, f1, k.terminator.kind), Err(r) => stop(c, r) }
    }),
{
    hide(stmts);
    hide(term);
}

// ---- a return ----

/// `d` reads the place of the result.
pub open spec fn is_res(d: Operand) -> bool { d matches Operand::Copy(p) && p.local == 0 && p.projection@.len() == 0 }

/// A write where no reference is watched.
pub open spec fn set0(m: MirCrate, mem: Mem, pl: Pl, bs: Seq<AB>) -> Result<Mem, Er> {
    match szal(m, pl.ty) { Some((n, al)) => if bs.len() != n || pl.meta is Some { Err(Er::Unsup) } else { store(false, mem, pl.p, bs, al) }, None => Err(Er::Unsup) }
}

pub proof fn lemma_set0(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    requires !e.strict,
    ensures set(m, e, mem, pl, bs) == set0(m, mem, pl, bs), pl.meta is None && (szal(m, pl.ty) matches Some((n, _)) && n == bs.len()) ==> (set0(m, mem, pl, bs) matches Err(r) ==> r is Ub),
{
    hide(szal);
}

/// The caller of `fr` goes on in the memory `mem`.
pub open spec fn back(c: Cfg, fr: EFr, mem: Mem) -> St {
    match fr.next { Some(k) => at(Cfg { mem, stk: c.stk.drop_last(), io: c.io }, mem, c.stk.drop_last().last(), k), None => stop(c, Er::Ub(Uk::Unreachable)) }
}

/// The result, of the type `v.ty`, goes where `fr` says; `mem` has the locals dead.
pub open spec fn hand(m: MirCrate, c: Cfg, fr: EFr, mem: Mem, v: EV) -> St {
    match fr.dest { Some(d) => if d.ty != v.ty { stop(c, Er::Ub(Uk::Abi)) } else { match set0(m, mem, d, v.bs) { Ok(m2) => back(c, fr, m2), Err(r) => stop(c, r) } }, None => back(c, fr, mem) }
}

proof fn lemma_get_ty(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures get(m, e, mem, pl) matches Ok(v) ==> v.ty == pl.ty,
{
    hide(szal);
    hide(tnorm);
    hide(load);
}

proof fn lemma_oper_res(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, d: Operand)
    requires is_res(d),
    ensures oper(m, e, b, mem, fr, d) == match loc_pl(b, mem, fr, 0) { Ok(p0) => get(m, e, mem, p0), Err(r) => Err(r) }, loc_pl(b, mem, fr, 0) matches Ok(p0) ==> p0.ty == b.locals@[0].ty && p0.var is None,
{
    hide(get);
    let p = d->Copy_0;
    let q = loc_pl(b, mem, fr, 0);
    if let Ok(p0) = q { assert(projs(m, e, b, mem, fr, p0, p.projection@, 0) == Ok::<Pl, Er>(p0)); }
}

/// **`Return`**, whoever is below: once the result is read as an operand the step is what `ret` makes of it, and an undefined read ends the run. A result that has bytes was in a live object.
pub proof fn lemma_res(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, d: Operand)
    requires !e.strict, is_res(d),
    ensures
        oper(m, e, b, mem, fr, d) matches Ok(v) ==> loc_pl(b, mem, fr, 0) is Ok && get(m, e, mem, loc_pl(b, mem, fr, 0)->Ok_0) == Ok::<EV, Er>(v) && v.ty == b.locals@[0].ty
            && term(m, e, c, b, mem, fr, TerminatorKind::Return) == ret(m, e, c, b, mem, fr) && (v.bs.len() > 0 ==> fr.locs.len() > 0 && fr.locs[0] < mem.objs.len() && mem.objs[fr.locs[0] as int].live),
        oper(m, e, b, mem, fr, d) matches Err(r) ==> term(m, e, c, b, mem, fr, TerminatorKind::Return) == stop(c, r),
{
    hide(call);
    hide(drop);
    hide(oper);
    hide(get);
    lemma_oper_res(m, e, b, mem, fr, d);
    if let Ok(v) = oper(m, e, b, mem, fr, d) { lemma_get_live(m, e, mem, loc_pl(b, mem, fr, 0)->Ok_0, v); }
}

proof fn lemma_get_live(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, v: EV)
    requires get(m, e, mem, pl) == Ok::<EV, Er>(v),
    ensures v.ty == pl.ty, v.bs.len() > 0 ==> (pl.p.prov matches Some(Prov::Obj { id, .. }) ==> id < mem.objs.len() && mem.objs[id as int].live),
{
    hide(szal);
    hide(norm);
    let (n, al) = szal(m, pl.ty)->Some_0;
    let (bs, k) = (load(e.strict, mem, pl.p, n, al)->Ok_0, crate::sem::tfuel(m));
    crate::sem_eff_agree_n::lemma_norm_len(m, pl.ty, bs, k);
    if let Some(f) = e.num { crate::sem_eff_agree_n::lemma_norm_len(m, pl.ty, as_nums(bs, tnorm(m, pl.ty, bs)->Ok_0, f(mem, pl.p)), k); }
}

/// What is left once the result is read.
proof fn lemma_hand(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, v: EV)
    requires !e.strict, c.stk.len() > 1, loc_pl(b, mem, fr, 0) matches Ok(p0) && get(m, e, mem, p0) == Ok::<EV, Er>(v), v.ty == b.locals@[0].ty,
    ensures ret(m, e, c, b, mem, fr) == hand(m, c, fr, kill_all(mem, fr.locs, fr.locs.len()), v),
{
    hide(get);
    hide(set);
    hide(set0);
    hide(loc_pl);
    hide(kill_all);
    let m1 = kill_all(mem, fr.locs, fr.locs.len());
    if let Some(q) = fr.dest { lemma_set0(m, e, m1, q, v.bs); }
}

/// **`Return`** to a caller.
pub proof fn lemma_return(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, d: Operand)
    requires !e.strict, c.stk.len() > 1, is_res(d),
    ensures term(m, e, c, b, mem, fr, TerminatorKind::Return) == match oper(m, e, b, mem, fr, d) { Ok(v) => hand(m, c, fr, kill_all(mem, fr.locs, fr.locs.len()), v), Err(r) => stop(c, r) },
{
    hide(call);
    hide(drop);
    hide(get);
    hide(oper);
    hide(hand);
    hide(loc_pl);
    hide(kill_all);
    lemma_oper_res(m, e, b, mem, fr, d);
    assert(term(m, e, c, b, mem, fr, TerminatorKind::Return) == ret(m, e, c, b, mem, fr));
    if let Ok(p0) = loc_pl(b, mem, fr, 0) {
        lemma_get_ty(m, e, mem, p0);
        if let Ok(v) = get(m, e, mem, p0) { lemma_hand(m, e, c, b, mem, fr, v); }
    }
}

} // verus!
