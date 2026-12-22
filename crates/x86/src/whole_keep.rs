//! **What holds of the source holds of the file** (docs/x86/landing.md §1). `whole` says that the machine makes the exchanges of a MIR run.
//! Here is what a reader takes from it: a property that every run of `rt_start`'s MIR body keeps, the file keeps, whatever the kernel does.
//! For that some `me` must answer as the kernel did (`same_io` speaks of each such `me`), which `lemma_answered` proves.
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, Io, MirEnv};
#[cfg(verus_keep_ghost)]
use crate::sys::{IoCall, IoRet};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EOut, Er};
use vstd::prelude::*;

verus! {

/// `p` holds of an exchange history and of all that led to it.
pub open spec fn along(p: spec_fn(Io) -> bool, io: Io) -> bool { forall|k: int| 0 <= k <= io.len() ==> p(#[trigger] io.take(k)) }

/// No run of `insts[i]` as `rt_start` breaks `p` or comes to undefined behaviour, whatever the kernel answers and wherever objects lie. A
/// statement about the MIR alone.
pub open spec fn keeps(m: MirCrate, i: nat, p: spec_fn(Io) -> bool) -> bool {
    forall|me: MirEnv, pl: Places, at: nat, mode: u64, fuel: nat| honest(pl) && mem_apart(main_mem(m, env_of(me, pl), at)) && mode <= 1 ==>
        match #[trigger] main_out(m, i, env_of(me, pl), at, mode, fuel) {
            EOut::Exit(x) | EOut::Fuel(x) | EOut::Stop(Er::Panic, x) => along(p, io_in(x)),
            EOut::Stop(Er::Ub(_), _) => false,
            _ => true,
        }
}

/// `p` holds of `io`, or did until the program panicked, which it then reported.
pub open spec fn kept_till(p: spec_fn(Io) -> bool, io: Io) -> bool {
    along(p, io) || exists|k: int| 0 <= k <= io.len() && along(p, #[trigger] io.take(k)) && dying(io.skip(k))
}

/// However the kernel starts the file and whatever it answers, at every step what was exchanged keeps `p`.
pub open spec fn file_keeps(img: Image, t: Boot, stk: nat, p: spec_fn(Io) -> bool) -> bool {
    forall|x: Start, n: nat| #[trigger] started(img, t, stk, x) ==> kept_till(p, #[trigger] start_io(img, t, x)(n))
}

/// Of two lengths of a run one has the exchanges of the other first.
pub open spec fn grows(f: MachIo) -> bool { forall|a: nat, b: nat| a <= b ==> prefix(#[trigger] f(a), #[trigger] f(b)) }

/// In some length of the run `f`, `r` answers the call `c` made after `h`.
spec fn told(f: MachIo, h: Io, c: IoCall, r: IoRet) -> bool {
    exists|n: nat| h.len() < f(n).len() && #[trigger] f(n).take(h.len() as int) == h && f(n)[h.len() as int] == (c, r)
}

/// The kernel of the run `f`: to a call that the run makes, the answer it got.
spec fn heard(f: MachIo) -> MirEnv { |h: Io, c: IoCall| choose|r: IoRet| #[trigger] told(f, h, c, r) }

/// **Some environment answers as the kernel did.**
proof fn lemma_answered(f: MachIo)
    requires grows(f),
    ensures answers(f, heard(f)),
{
    let me = heard(f);
    assert forall|n: nat, j: int| 0 <= j < f(n).len() implies me(f(n).take(j), (#[trigger] f(n)[j]).0) == f(n)[j].1 by {
        let (h, c, r) = (f(n).take(j), f(n)[j].0, f(n)[j].1);
        assert(h.len() == j && f(n).take(h.len() as int) == h && f(n)[h.len() as int] == (c, r));
        assert(told(f, h, c, r));
        let r2 = me(h, c);
        assert(told(f, h, c, r2));
        let n2 = choose|n: nat| h.len() < f(n).len() && #[trigger] f(n).take(h.len() as int) == h && f(n)[h.len() as int] == (c, r2);
        if n <= n2 {
            assert(prefix(f(n), f(n2)));
            assert(f(n2).take(f(n).len() as int)[j] == f(n2)[j]);
        } else {
            assert(prefix(f(n2), f(n)));
            assert(f(n).take(f(n2).len() as int)[j] == f(n)[j]);
        }
    }
}

proof fn lemma_along(p: spec_fn(Io) -> bool, a: Io, b: Io)
    requires along(p, b), prefix(a, b),
    ensures along(p, a),
{
    assert forall|k: int| 0 <= k <= a.len() implies p(#[trigger] a.take(k)) by { assert(a.take(k) =~= b.take(k)); }
}

/// What a MIR run that keeps `p` allows, keeps it.
proof fn lemma_allowed_keeps(p: spec_fn(Io) -> bool, o: EOut, io: Io)
    requires
        allowed(o, io), o matches EOut::Exit(x) ==> along(p, io_in(x)), o matches EOut::Fuel(x) ==> along(p, io_in(x)),
        o matches EOut::Stop(Er::Panic, x) ==> along(p, io_in(x)), !(o matches EOut::Stop(Er::Ub(_), _)),
    ensures kept_till(p, io),
{
    match o {
        EOut::Exit(x) | EOut::Fuel(x) => lemma_along(p, io, io_in(x)),
        EOut::Stop(Er::Panic, x) => if prefix(io, io_in(x)) { lemma_along(p, io, io_in(x)); } else { assert(io.take(x.len() as int) == io_in(x)); },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_kept(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo, p: spec_fn(Io) -> bool, n: nat)
    requires same_io(m, i, at, mode, f), grows(f), keeps(m, i, p), mode <= 1,
    ensures kept_till(p, f(n)),
{
    hide(main_out);
    hide(allowed);
    hide(made);
    hide(kept_till);
    let me = heard(f);
    lemma_answered(f);
    let pl = choose|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl);
    let e = env_of(me, pl);
    assert(some_run(m, i, e, at, mode, f(n)));
    let fuel = choose|fuel: nat| allowed(#[trigger] main_out(m, i, e, at, mode, fuel), f(n));
    lemma_allowed_keeps(p, main_out(m, i, e, at, mode, fuel), f(n));
}

#[verifier::spinoff_prover]
proof fn lemma_file(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat, p: spec_fn(Io) -> bool, x: Start, n: nat)
    requires runs_as_mir(img, m, t, i, stk), keeps(m, i, p), started(img, t, stk, x),
    ensures kept_till(p, start_io(img, t, x)(n)),
{
    lemma_grows(img, x, crate::rt_boot::boot_ret(t, x.base), (x.s.gpr[4] - 8) as u64);
    lemma_kept(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x), p, n);
}

/// **What holds of every run of the MIR holds of the file.**
#[verifier::spinoff_prover]
pub proof fn theorem_keeps(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat, p: spec_fn(Io) -> bool)
    requires runs_as_mir(img, m, t, i, stk), keeps(m, i, p),
    ensures file_keeps(img, t, stk, p),
{
    assert forall|x: Start, n: nat| #[trigger] started(img, t, stk, x) implies kept_till(p, #[trigger] start_io(img, t, x)(n)) by {
        lemma_file(img, m, t, i, stk, p, x, n);
    }
}

} // verus!
