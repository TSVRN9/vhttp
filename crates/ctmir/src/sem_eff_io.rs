//! **The exchanges of a run, one step at a time** (docs/x86/landing.md §2): a step makes one exchange with the kernel or none (`lemma_step`), so if no
//! step asks for what a rule forbids, no run does (`lemma_rule`).
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, inst_idx, rigid};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// The calls that may be made after a history.
pub type Rule = spec_fn(Io, IoCall) -> bool;

/// Every call in `io` was one that `q` allows after what came before it.
pub open spec fn by_rule(q: Rule, io: Io) -> bool { forall|k: int| 0 <= k < io.len() ==> q(io.take(k), (#[trigger] io[k]).0) }

pub open spec fn end_io(o: EOut) -> Io { match o { EOut::Ret(_, _, io) | EOut::Exit(io) | EOut::Stop(_, io) | EOut::Fuel(io) => io } }

pub open spec fn st_io(t: St) -> Io { match t { St::Go(c) => c.io, St::Halt(o) => end_io(o) } }

/// The configuration after `n` steps, if the run gets there.
pub open spec fn cfg_at(m: MirCrate, e: EEnv, c: Cfg, n: nat) -> Option<Cfg>
    decreases n,
{
    if n == 0 { Some(c) } else { match cfg_at(m, e, c, (n - 1) as nat) { Some(d) => match step(m, e, d) { St::Go(d1) => Some(d1), St::Halt(_) => None }, None => None } }
}

/// If the step from `c` makes an exchange, `q` allows the call.
pub open spec fn step_asks(m: MirCrate, e: EEnv, q: Rule, c: Cfg) -> bool {
    st_io(step(m, e, c)).len() > c.io.len() ==> q(c.io, st_io(step(m, e, c)).last().0)
}

/// The same of every step from `c0` on.
pub open spec fn all_ask(m: MirCrate, e: EEnv, q: Rule, c0: Cfg) -> bool { forall|n: nat| #[trigger] cfg_at(m, e, c0, n) matches Some(c) ==> step_asks(m, e, q, c) }

// ---- a step makes at most one exchange ----

pub open spec fn one(a: Io, b: Io) -> bool { b == a || b.len() == a.len() + 1 && b.drop_last() == a }

spec fn res_one(a: Io, r: LRes) -> bool { match r { LRes::Val(_, io, _) | LRes::Exit(io) => one(a, io), LRes::Err(_) => true } }

proof fn lemma_push(a: Io)
    ensures forall|x: (IoCall, IoRet)| one(a, #[trigger] a.push(x)),
{
    assert forall|x: (IoCall, IoRet)| one(a, #[trigger] a.push(x)) by { assert(a.push(x).drop_last() =~= a); }
}

proof fn lemma_sys(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures res_one(io, sys_leaf(e, mem, io, vs)), res_one(io, exit_leaf(e, io, vs[0])),
{
    hide(scall);
    hide(named);
    hide(ret_ok);
    hide(write_outs);
    hide(delivered);
    hide(map_ok);
    hide(num_arg);
    lemma_push(io);
}

proof fn lemma_ptr(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures res_one(io, ptr_leaf(m, e, mem, io, l, t, p, vs, rt)),
{
    hide(ptr_arg);
    hide(num_arg);
    hide(swap);
    hide(store);
    hide(copy_mem);
    hide(ptr_dist);
    hide(arith_offset);
    hide(load);
    hide(raw_eq);
    hide(get);
    hide(set);
    hide(cxchg);
    hide(int_val);
    hide(szal);
}

proof fn lemma_heap(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures res_one(io, heap_leaf(e, mem, io, l, vs)),
{
    hide(ptr_arg);
    hide(num_arg);
    hide(heap_alloc);
    hide(dealloc);
    hide(realloc);
}

proof fn lemma_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures res_one(io, leaf(m, e, mem, io, l, g, vs, rt)),
{
    hide(sys_leaf);
    hide(exit_leaf);
    hide(ptr_leaf);
    hide(heap_leaf);
    hide(cmp_mem);
    hide(int_leaf);
    hide(select);
    hide(ptr_arg);
    hide(ty_arg);
    hide(inhabited);
    hide(szal);
    hide(tnorm);
    hide(split_ptr);
    hide(dsz);
    lemma_sys(e, mem, io, vs);
    lemma_heap(e, mem, io, l, vs);
    if let (Some(t), Ok(p)) = (ty_arg(g), ptr_arg(vs[0])) { lemma_ptr(m, e, mem, io, l, t, p, vs, rt); }
}

proof fn lemma_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    ensures one(c.io, st_io(call(m, e, c, mem, fr, t, dest, next))),
{
    hide(leaf);
    hide(enter);
    hide(set);
    if t.j < m.insts@.len() {
        if let Some(l) = leaf_of(m.insts@[t.j as int]) { lemma_leaf(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 }); }
    }
}

proof fn lemma_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr)
    ensures one(c.io, st_io(ret(m, e, c, b, mem, fr))),
{
    hide(get);
    hide(set);
    hide(kill_all);
    hide(muts_ok);
    hide(loc_pl);
}

proof fn lemma_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    ensures one(c.io, st_io(drop(m, e, c, mem, fr, pl, k))),
{
    hide(call);
    hide(vt_word);
    hide(fun_at);
    hide(drop_row);
    hide(inst_idx);
    assert forall|t: Tgt| one(c.io, st_io(#[trigger] call(m, e, c, mem, fr, t, None, Some(k)))) by { lemma_call(m, e, c, mem, fr, t, None, Some(k)); }
}

proof fn lemma_term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    ensures one(c.io, st_io(term(m, e, c, b, mem, fr, t))),
{
    hide(call);
    hide(ret);
    hide(drop);
    hide(place);
    hide(oper);
    hide(opers);
    hide(target_of);
    hide(int_val);
    hide(pick);
    lemma_ret(m, e, c, b, mem, fr);
    assert forall|g: Tgt, d: Option<Pl>, k: Option<nat>| one(c.io, st_io(#[trigger] call(m, e, c, mem, fr, g, d, k))) by { lemma_call(m, e, c, mem, fr, g, d, k); }
    assert forall|pl: Pl, k: nat| one(c.io, st_io(#[trigger] drop(m, e, c, mem, fr, pl, k))) by { lemma_drop(m, e, c, mem, fr, pl, k); }
}

/// `step` makes one exchange or none.
pub proof fn lemma_step(m: MirCrate, e: EEnv, c: Cfg)
    ensures one(c.io, st_io(step(m, e, c))),
{
    hide(stmts);
    hide(term);
    assert forall|b: Body, m1: Mem, f1: EFr, t: TerminatorKind| one(c.io, st_io(#[trigger] term(m, e, c, b, m1, f1, t))) by { lemma_term(m, e, c, b, m1, f1, t); }
}

// ---- from the steps to the runs ----

proof fn lemma_one(q: Rule, a: Io, b: Io)
    requires by_rule(q, a), one(a, b), b.len() > a.len() ==> q(a, b.last().0),
    ensures by_rule(q, b),
{
    if b != a {
        assert forall|k: int| 0 <= k < b.len() implies q(b.take(k), (#[trigger] b[k]).0) by {
            if k < a.len() { assert(b[k] == a[k]); assert(b.take(k) =~= a.take(k)); } else { assert(b.take(k) =~= a); }
        }
    }
}

/// `n` more steps from the `k`-th configuration.
proof fn lemma_run(m: MirCrate, e: EEnv, q: Rule, c0: Cfg, k: nat, c: Cfg, n: nat)
    requires all_ask(m, e, q, c0), cfg_at(m, e, c0, k) == Some(c), by_rule(q, c.io),
    ensures by_rule(q, end_io(run(m, e, c, n))),
    decreases n,
{
    hide(step);
    if n > 0 {
        lemma_step(m, e, c);
        lemma_one(q, c.io, st_io(step(m, e, c)));
        if let St::Go(c1) = step(m, e, c) {
            assert(cfg_at(m, e, c0, k + 1) == Some(c1));
            lemma_run(m, e, q, c0, k + 1, c1, (n - 1) as nat);
        }
    }
}

/// **If no step from `c` asks for what `q` forbids, no run does.**
pub proof fn lemma_rule(m: MirCrate, e: EEnv, q: Rule, c: Cfg, n: nat)
    requires all_ask(m, e, q, c), by_rule(q, c.io),
    ensures by_rule(q, end_io(run(m, e, c, n))),
{
    assert(cfg_at(m, e, c, 0) == Some(c));
    lemma_run(m, e, q, c, 0, c, n);
}

} // verus!
