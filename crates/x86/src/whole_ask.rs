//! **What the program asks the kernel** (docs/x86/landing.md §2). `rt_start` never returns, so no `ensures` is a premise about its runs. What Verus
//! shows of a program without an end is that each call's `requires` holds when it is made. A `Rule` is such a `requires`, of the wrapper that
//! makes the system calls: which call may follow which history. `asks` says it of the MIR's runs, step by step, and `theorem_rule` that the
//! file then keeps to the rule. Nothing here is trusted: that `asks` holds is the premise a reader takes, or a checker's to prove.
#[cfg(verus_keep_ghost)]
use crate::eff::{call_in, io_in, MirEnv};
use crate::eff::Io;
use crate::elf::Image;
use crate::rt_boot::Boot;
use crate::sys::IoCall;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
#[cfg(verus_keep_ghost)]
use crate::whole_keep::*;
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_io::{all_ask, end_io};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::enter;
use vstd::prelude::*;

verus! {

/// The calls that may be made after a history.
pub type Rule = spec_fn(Io, IoCall) -> bool;

/// Every call in `io` was one that `q` allows after what came before it.
pub open spec fn by_rule(q: Rule, io: Io) -> bool { forall|k: int| 0 <= k < io.len() ==> q(io.take(k), (#[trigger] io[k]).0) }

/// `q` of the exchanges as `sem_eff` has them.
pub open spec fn inner(q: Rule) -> ctmir::sem_eff_io::Rule { |io: ctmir::sem_eff::Io, c: ctmir::sem_eff::IoCall| q(io_in(io), call_in(c)) }

/// The configuration `rt_start` is entered in.
pub open spec fn first(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64) -> Option<Cfg> {
    match m.insts@[i as int].body {
        Some(b) => {
            let vs = seq![EV { ty: b.locals@[1].ty, bs: enc_pv(obj_pv(at, m.allocs@.len())) }, EV { ty: b.locals@[2].ty, bs: enc(mode as nat, 8, None) }];
            match enter(m, e, main_mem(m, e, at), i, b, vs, None, None) { Ok((m1, f)) => Some(Cfg { mem: m1, stk: seq![f], io: seq![] }), Err(_) => None }
        },
        None => None,
    }
}

/// **Every step of every run of `insts[i]` as `rt_start` asks the kernel only what `q` allows there**, and none is undefined.
pub open spec fn asks(m: MirCrate, i: nat, q: Rule) -> bool {
    forall|me: MirEnv, pl: Places, at: nat, mode: u64| honest(pl) && mem_apart(main_mem(m, env_of(me, pl), at)) && mode <= 1 ==> #[trigger] asks_in(m, i, env_of(me, pl), at, mode, q)
}

pub open spec fn asks_in(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64, q: Rule) -> bool {
    &&& first(m, i, e, at, mode) matches Some(c0) ==> all_ask(m, e, inner(q), c0)
    &&& forall|fuel: nat| !((#[trigger] main_out(m, i, e, at, mode, fuel)) matches EOut::Stop(Er::Ub(_), _))
}

proof fn lemma_out(q: Rule, io: ctmir::sem_eff::Io)
    requires ctmir::sem_eff_io::by_rule(inner(q), io),
    ensures by_rule(q, io_in(io)),
{
    let y = io_in(io);
    assert forall|k: int| 0 <= k < y.len() implies q(y.take(k), (#[trigger] y[k]).0) by {
        assert(inner(q)(io.take(k), io[k].0));
        assert(io_in(io.take(k)) =~= y.take(k));
    }
}

proof fn lemma_main(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64, q: Rule, fuel: nat)
    requires asks_in(m, i, e, at, mode, q),
    ensures by_rule(q, io_in(end_io(main_out(m, i, e, at, mode, fuel)))),
{
    if let Some(c0) = first(m, i, e, at, mode) { ctmir::sem_eff_io::lemma_rule(m, e, inner(q), c0, fuel); }
    lemma_out(q, end_io(main_out(m, i, e, at, mode, fuel)));
}

pub open spec fn rule(q: Rule) -> spec_fn(Io) -> bool { |io: Io| by_rule(q, io) }

proof fn lemma_along(q: Rule, io: Io)
    requires by_rule(q, io),
    ensures along(rule(q), io),
{
    assert forall|k: int| 0 <= k <= io.len() implies rule(q)(#[trigger] io.take(k)) by {
        let h = io.take(k);
        assert forall|j: int| 0 <= j < h.len() implies q(h.take(j), (#[trigger] h[j]).0) by { assert(io[j] == h[j]); assert(h.take(j) =~= io.take(j)); }
    }
}

pub proof fn lemma_asks(m: MirCrate, i: nat, q: Rule)
    requires asks(m, i, q),
    ensures keeps(m, i, rule(q)),
{
    assert forall|me: MirEnv, pl: Places, at: nat, mode: u64, fuel: nat| honest(pl) && mem_apart(main_mem(m, env_of(me, pl), at)) && mode <= 1 implies
        match #[trigger] main_out(m, i, env_of(me, pl), at, mode, fuel) {
            EOut::Exit(x) | EOut::Fuel(x) | EOut::Stop(Er::Panic, x) => along(rule(q), io_in(x)),
            EOut::Stop(Er::Ub(_), _) => false,
            _ => true,
        } by {
        let e = env_of(me, pl);
        assert(asks_in(m, i, e, at, mode, q));
        lemma_main(m, i, e, at, mode, q, fuel);
        lemma_along(q, io_in(end_io(main_out(m, i, e, at, mode, fuel))));
        assert(!(main_out(m, i, e, at, mode, fuel) matches EOut::Stop(Er::Ub(_), _))) by { reveal(asks_in); }
    }
}

/// **The file asks the kernel only what the rule allows**, however it is started and whatever the kernel answers, until a panic it reports.
pub proof fn theorem_rule(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat, q: Rule)
    requires runs_as_mir(img, m, t, i, stk), asks(m, i, q),
    ensures file_keeps(img, t, stk, rule(q)),
{
    lemma_asks(m, i, q);
    theorem_keeps(img, m, t, i, stk, rule(q));
}

} // verus!
