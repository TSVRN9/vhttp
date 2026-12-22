//! Pieces of a MIR run of `ctmir::sem_eff_run` (docs/x86/calls.md §2.1): `adv` is `n` steps, a run goes on after them, and the exchanges only grow.
use ctmir::mir::*;
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
use vstd::prelude::*;

verus! {

/// `n` steps from `c`, fewer if the run ends.
#[verifier::opaque]
pub open spec fn adv(m: MirCrate, e: EEnv, c: Cfg, n: nat) -> St
    decreases n,
{
    if n == 0 { St::Go(c) } else { match step(m, e, c) { St::Go(c1) => adv(m, e, c1, (n - 1) as nat), h => h } }
}

/// The exchanges of an end.
pub open spec fn io_out(o: EOut) -> Io { match o { EOut::Ret(_, _, x) | EOut::Exit(x) | EOut::Stop(_, x) | EOut::Fuel(x) => x } }

pub open spec fn io_st(s: St) -> Io { match s { St::Go(c) => c.io, St::Halt(o) => io_out(o) } }

pub proof fn lemma_prefix_refl<T>(a: Seq<T>)
    ensures prefix(a, a),
{
    assert(a.take(a.len() as int) =~= a);
}

pub proof fn lemma_prefix_push<T>(a: Seq<T>, x: T)
    ensures prefix(a, a.push(x)),
{
    assert(a.push(x).take(a.len() as int) =~= a);
}

pub proof fn lemma_prefix_add<T>(a: Seq<T>, b: Seq<T>)
    ensures prefix(a, a + b),
{
    assert((a + b).take(a.len() as int) =~= a);
}

pub proof fn lemma_prefix_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires prefix(a, b), prefix(b, c),
    ensures prefix(a, c),
{
    assert(c.take(a.len() as int) =~= c.take(b.len() as int).take(a.len() as int));
}

/// Two beginnings of one sequence: one begins with the other.
pub proof fn lemma_prefix_two<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires prefix(a, c), prefix(b, c),
    ensures prefix(a, b) || prefix(b, a), a.len() <= b.len() ==> prefix(a, b),
{
    if a.len() <= b.len() { assert(b.take(a.len() as int) =~= c.take(a.len() as int)); } else { assert(a.take(b.len() as int) =~= c.take(b.len() as int)); }
}

// ---- the exchanges grow ----

/// The exchanges after a call without a body, if it does not stop the run.
pub open spec fn io_kept(io: Io, r: LRes) -> bool { match r { LRes::Val(_, x, _) | LRes::Exit(x) => prefix(io, x), LRes::Err(_) => true } }

proof fn lemma_ptr_io(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures io_kept(io, ptr_leaf(m, e, mem, io, l, t, p, vs, rt)),
{
    hide(swap);
    hide(copy_mem);
    hide(cxchg);
    hide(ptr_dist);
    hide(arith_offset);
    hide(ctmir::sem_eff_ev::get);
    hide(ctmir::sem_eff_ev::set);
    hide(prefix);
    assert(prefix(io, io)) by { reveal(prefix); lemma_prefix_refl(io); }
}

proof fn lemma_heap_io(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures io_kept(io, heap_leaf(e, mem, io, l, vs)),
{
    hide(num_arg);
    hide(ptr_arg);
    hide(prefix);
    assert(prefix(io, io)) by { reveal(prefix); lemma_prefix_refl(io); }
}

proof fn lemma_sys_io(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures io_kept(io, ctmir::sem_eff_sys::sys_leaf(e, mem, io, vs)), vs.len() > 0 ==> io_kept(io, ctmir::sem_eff_sys::exit_leaf(e, io, vs[0])),
{
    hide(ctmir::sem_eff_sys::scall);
    hide(ctmir::sem_eff_sys::delivered);
    hide(ctmir::sem_eff_sys::ret_ok);
    hide(ctmir::sem_eff_sys::write_outs);
    hide(ctmir::sem_eff_sys::total);
    hide(num_arg);
    hide(prefix);
    assert forall|x: (IoCall, IoRet)| prefix(io, #[trigger] io.push(x)) by { reveal(prefix); lemma_prefix_push(io, x); }
}

/// A call without a body makes one exchange at most.
proof fn lemma_leaf_io(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures io_kept(io, leaf(m, e, mem, io, l, g, vs, rt)),
{
    hide(ptr_leaf);
    hide(heap_leaf);
    hide(ctmir::sem_eff_sys::sys_leaf);
    hide(ctmir::sem_eff_sys::exit_leaf);
    hide(cmp_mem);
    hide(int_leaf);
    hide(select);
    hide(inhabited);
    hide(num_arg);
    hide(ptr_arg);
    hide(ty_arg);
    hide(prefix);
    assert(prefix(io, io)) by { reveal(prefix); lemma_prefix_refl(io); }
    lemma_sys_io(e, mem, io, vs);
    lemma_heap_io(e, mem, io, l, vs);
    assert forall|t: Ty, p: PV| io_kept(io, #[trigger] ptr_leaf(m, e, mem, io, l, t, p, vs, rt)) by { lemma_ptr_io(m, e, mem, io, l, t, p, vs, rt); }
}

/// A call of `t` keeps the exchanges made.
#[verifier::spinoff_prover]
proof fn lemma_call_io(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    ensures prefix(c.io, io_st(call(m, e, c, mem, fr, t, dest, next))),
{
    hide(leaf);
    hide(leaf_of);
    hide(panics);
    hide(enter);
    hide(prefix);
    assert(prefix(c.io, c.io)) by { reveal(prefix); lemma_prefix_refl(c.io); }
    if t.j < m.insts@.len() {
        if let Some(l) = leaf_of(m.insts@[t.j as int]) {
            lemma_leaf_io(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 });
        }
    }
}

proof fn lemma_ret_io(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr)
    ensures prefix(c.io, io_st(ret(m, e, c, b, mem, fr))),
{
    hide(ctmir::sem_eff_ev::get);
    hide(ctmir::sem_eff_ev::set);
    hide(kill_all);
    hide(muts_ok);
    lemma_prefix_refl(c.io);
}

proof fn lemma_drop_io(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    ensures prefix(c.io, io_st(drop(m, e, c, mem, fr, pl, k))),
{
    hide(call);
    hide(fun_at);
    lemma_prefix_refl(c.io);
    assert forall|t: Tgt, dest: Option<Pl>, next: Option<nat>| prefix(c.io, io_st(#[trigger] call(m, e, c, mem, fr, t, dest, next))) by {
        lemma_call_io(m, e, c, mem, fr, t, dest, next);
    }
}

proof fn lemma_term_io(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    ensures prefix(c.io, io_st(term(m, e, c, b, mem, fr, t))),
{
    hide(call);
    hide(drop);
    hide(ret);
    hide(target_of);
    hide(pick);
    hide(ctmir::sem_eff_ev::place);
    hide(ctmir::sem_eff_ev::oper);
    hide(ctmir::sem_eff_ev::opers);
    lemma_prefix_refl(c.io);
    lemma_ret_io(m, e, c, b, mem, fr);
    assert forall|t: Tgt, dest: Option<Pl>, next: Option<nat>| prefix(c.io, io_st(#[trigger] call(m, e, c, mem, fr, t, dest, next))) by {
        lemma_call_io(m, e, c, mem, fr, t, dest, next);
    }
    assert forall|pl: Pl, k: nat| prefix(c.io, io_st(#[trigger] drop(m, e, c, mem, fr, pl, k))) by { lemma_drop_io(m, e, c, mem, fr, pl, k); }
}

pub proof fn lemma_step_io(m: MirCrate, e: EEnv, c: Cfg)
    ensures prefix(c.io, io_st(step(m, e, c))),
{
    hide(term);
    hide(stmts);
    lemma_prefix_refl(c.io);
    assert forall|b: Body, mem: Mem, fr: EFr, t: TerminatorKind| prefix(c.io, io_st(#[trigger] term(m, e, c, b, mem, fr, t))) by { lemma_term_io(m, e, c, b, mem, fr, t); }
}

pub proof fn lemma_adv_io(m: MirCrate, e: EEnv, c: Cfg, n: nat)
    ensures prefix(c.io, io_st(adv(m, e, c, n))),
    decreases n,
{
    hide(step);
    reveal_with_fuel(adv, 2);
    lemma_prefix_refl(c.io);
    if n > 0 {
        lemma_step_io(m, e, c);
        if let St::Go(c1) = step(m, e, c) {
            lemma_adv_io(m, e, c1, (n - 1) as nat);
            lemma_prefix_trans(c.io, c1.io, io_st(adv(m, e, c, n)));
        }
    }
}

// ---- runs by pieces ----

/// `a` steps, then `b`.
pub proof fn lemma_adv_add(m: MirCrate, e: EEnv, c: Cfg, a: nat, b: nat)
    ensures adv(m, e, c, a + b) == match adv(m, e, c, a) { St::Go(c1) => adv(m, e, c1, b), h => h },
    decreases a,
{
    hide(step);
    reveal_with_fuel(adv, 2);
    if a > 0 {
        if let St::Go(c1) = step(m, e, c) { lemma_adv_add(m, e, c1, (a - 1) as nat, b); assert((a + b - 1) as nat == (a - 1) as nat + b); }
    }
}

/// A run of `n` steps is `adv`'s end, or out of fuel where `adv` is.
pub proof fn lemma_adv_run(m: MirCrate, e: EEnv, c: Cfg, n: nat)
    ensures run(m, e, c, n) == match adv(m, e, c, n) { St::Go(c1) => EOut::Fuel(c1.io), St::Halt(o) => o },
    decreases n,
{
    hide(step);
    reveal_with_fuel(adv, 2);
    if n > 0 { if let St::Go(c1) = step(m, e, c) { lemma_adv_run(m, e, c1, (n - 1) as nat); } }
}

/// Fewer steps have made no more exchanges.
pub proof fn lemma_adv_less(m: MirCrate, e: EEnv, c: Cfg, n: nat, k: nat)
    requires n <= k,
    ensures prefix(io_st(adv(m, e, c, n)), io_st(adv(m, e, c, k))), adv(m, e, c, n) is Halt ==> adv(m, e, c, k) == adv(m, e, c, n),
{
    lemma_adv_add(m, e, c, n, (k - n) as nat);
    match adv(m, e, c, n) { St::Go(c1) => lemma_adv_io(m, e, c1, (k - n) as nat), St::Halt(o) => lemma_prefix_refl(io_out(o)) }
}

} // verus!
