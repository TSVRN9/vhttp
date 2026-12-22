//! **From the row of `rt_start` to the claim about the executable**: `eff_abi::eff_refines` of a function that does not return, entered from `_start`, is
//! `whole::main_refines`. So the program needs one kind of row, and one hypothesis on the image: that it has the constants where the row says (`enters`).
use crate::abi::{Layout, World};
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, io_of};
use crate::eff_abi::*;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::boot_ret;
#[cfg(verus_keep_ghost)]
use crate::refine::run_at;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
use crate::whole::{Places, Start};
use ctmir::mir::Body;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{enc, enc_pv, obj_pv};
use ctmir::sem_eff::{Er, EOut, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_nest::{no_return, thm_no_return};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_same::{agree, fixed, lemma_glob_same, reach};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use vstd::prelude::*;

verus! {

/// `rt_start(records, mode)` takes two words.
pub open spec fn two_words(w: World, b: Body) -> bool {
    b.arg_count == 2 && b.locals@.len() >= 3 && szal(w.m, b.locals@[1].ty) == Some((8nat, 8nat)) && szal(w.m, b.locals@[2].ty) == Some((8nat, 8nat))
}

/// `c` is the call of `rt_start` that `_start` makes in `x`: from the globals and the records.
pub open spec fn main_call(w: World, t: Boot, r: EffRow, x: Start, c: ECall) -> bool {
    let at = (x.base + t.recs) as nat;
    &&& c.e == x.e && c.s == x.s && c.io == Seq::<(ctmir::sem_eff::IoCall, ctmir::sem_eff::IoRet)>::empty()
    &&& c.lay == Layout { base: x.base, fs: x.fs, ret: boot_ret(t, x.base), rsp: x.s.gpr[4], stk: c.lay.stk, ptrs: c.lay.ptrs }
    &&& c.mem == main_mem(w.m, env_of(|_h, _c| arbitrary(), c.pl), at)
    &&& w.m.insts@[r.inst as int].body matches Some(b) && two_words(w, b)
        && c.vs == seq![EV { ty: b.locals@[1].ty, bs: enc_pv(obj_pv(at, w.m.allocs@.len())) }, EV { ty: b.locals@[2].ty, bs: enc(x.s.gpr[6] as nat, 8, None) }]
}

/// Every start of `rt_start` is a call of its row. This is about the image's constants and the choice of MIR addresses, and not about code.
pub open spec fn enters(w: World, t: Boot, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat) -> bool {
    forall|x: Start| #[trigger] at_main(w.img, t, stk, x) ==> exists|c: ECall| #[trigger] eff_in(w, kn(x.base), r, c) && main_call(w, t, r, x, c)
}

/// The two ways to write a run of `rt_start` are one.
proof fn lemma_main_out(w: World, t: Boot, r: EffRow, x: Start, c: ECall, me: crate::eff::MirEnv, pl: Places, fuel: nat)
    requires main_call(w, t, r, x, c), agree(reach(c.mem), env_of(me, c.pl), env_of(me, pl)),
    ensures main_out(w.m, r.inst as nat, env_of(me, pl), (x.base + t.recs) as nat, x.s.gpr[6], fuel) == call_out(w, r, c, me, pl, fuel),
        main_mem(w.m, env_of(me, pl), (x.base + t.recs) as nat) == c.mem,
{
    let (d, e) = (env_of(|_h, _c| arbitrary(), c.pl), env_of(me, pl));
    assert(fixed(d, e)) by { assert(fixed(env_of(me, c.pl), e)); }
    lemma_glob_same(w.m, d, e);
}

/// The call's exchanges are the run's.
proof fn lemma_call_io(w: World, t: Boot, r: EffRow, x: Start, c: ECall, n: nat)
    requires main_call(w, t, r, x, c),
    ensures call_io(w, c)(n) == mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4])(n),
{
    assert(io_in(c.io) =~= Seq::empty());
    assert(call_io(w, c)(n) =~= io_of(run_at(w, c.e, c.lay, c.s, n).calls));
}

/// What a table of rows has to give of `rt_start`: its row `r`, wherever the image lies, that its body has no return, and that its starts are calls.
pub open spec fn main_row(w: World, t: Boot, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat) -> bool {
    (forall|b: u64| eff_refines(w, #[trigger] kn(b), r)) && no_return(w.m, r.inst as nat) && enters(w, t, kn, r, stk)
}

/// **`rt_start`'s row gives the last hypothesis of `theorem_whole`.**
pub proof fn theorem_main(w: World, t: Boot, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat)
    requires main_row(w, t, kn, r, stk),
    ensures main_refines(w.img, w.m, t, r.inst as nat, stk),
{
    let i = r.inst as nat;
    assert forall|x: Start| #[trigger] at_main(w.img, t, stk, x) implies
        same_io(w.m, i, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4])) by {
        let (at, mode, f, k) = ((x.base + t.recs) as nat, x.s.gpr[6], mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4]), kn(x.base));
        let c = choose|c: ECall| #[trigger] eff_in(w, k, r, c) && main_call(w, t, r, x, c);
        assert forall|me: crate::eff::MirEnv| #[trigger] answers(f, me) implies exists|pl: Places| #[trigger] fits(w.m, i, at, mode, f, me, pl) by {
            assert(answers(call_io(w, c), me)) by {
                assert forall|n: nat, j: int| 0 <= j < call_io(w, c)(n).len() implies me(call_io(w, c)(n).take(j), (#[trigger] call_io(w, c)(n)[j]).0) == call_io(w, c)(n)[j].1 by {
                    lemma_call_io(w, t, r, x, c, n);
                    assert(me(f(n).take(j), (#[trigger] f(n)[j]).0) == f(n)[j].1);
                }
            }
            assert(eff_refines(w, k, r));
            let pl = choose|pl: Places| #[trigger] eff_fits(w, k, r, c, me, pl);
            lemma_fits(w, t, k, r, x, c, me, pl);
        }
    }
}

/// A machine whose MIR run does not return has only its exchanges to show.
proof fn lemma_allowed(w: World, kn: Known, r: EffRow, c: ECall, n: nat, o: EOut)
    requires follows(w, kn, r, c, n, o), !(o is Ret),
    ensures allowed(o, call_io(w, c)(n)),
{
}

proof fn lemma_made(w: World, kn: Known, r: EffRow, c: ECall, o: EOut, f: MachIo)
    requires comes(w, kn, r, c, o), !(o is Ret), forall|n: nat| call_io(w, c)(n) == #[trigger] f(n),
    ensures made(f, o),
{
    match o {
        EOut::Exit(q) | EOut::Fuel(q) | EOut::Stop(Er::Panic, q) => {
            let n = choose|n: nat| crate::refine::prefix(io_in(q), #[trigger] call_io(w, c)(n));
            assert(crate::refine::prefix(io_in(q), f(n)));
        },
        _ => {},
    }
}

/// Functions are where they were at the call.
proof fn lemma_honest(old: Places, me: crate::eff::MirEnv, pl: Places, u: ctmir::sem_eff_same::Upto)
    requires env_good(env_of(|_h, _c| arbitrary(), old)), agree(u, env_of(me, old), env_of(me, pl)),
    ensures honest(pl),
{
    let d = env_of(|_h, _c| arbitrary(), old);
    assert(fixed(env_of(me, old), env_of(me, pl)));
    assert forall|i: ctmir::mir::InstanceDef| 0 < #[trigger] (pl.func)(i) < 0x1_0000_0000_0000_0000 by { assert((d.func)(i) == (env_of(me, pl).func)(i)); }
}

/// What `lemma_fits` needs of one number of steps, of MIR and of the machine.
proof fn lemma_one(w: World, t: Boot, kn: Known, r: EffRow, x: Start, c: ECall, me: crate::eff::MirEnv, pl: Places, fuel: nat, f: MachIo)
    requires main_call(w, t, r, x, c), eff_fits(w, kn, r, c, me, pl), no_return(w.m, r.inst as nat), f == mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4]),
    ensures made(f, main_out(w.m, r.inst as nat, env_of(me, pl), (x.base + t.recs) as nat, x.s.gpr[6], fuel)),
        !(call_out(w, r, c, me, pl, fuel) is Ret), main_out(w.m, r.inst as nat, env_of(me, pl), (x.base + t.recs) as nat, x.s.gpr[6], fuel) == call_out(w, r, c, me, pl, fuel),
{
    lemma_main_out(w, t, r, x, c, me, pl, fuel);
    thm_no_return(w.m, env_of(me, pl), r.inst as nat, c.vs, c.mem, c.io, fuel);
    assert forall|n: nat| call_io(w, c)(n) == #[trigger] f(n) by { lemma_call_io(w, t, r, x, c, n); }
    assert(comes(w, kn, r, c, call_out(w, r, c, me, pl, fuel)));
    lemma_made(w, kn, r, c, call_out(w, r, c, me, pl, fuel), f);
}

proof fn lemma_some(w: World, t: Boot, kn: Known, r: EffRow, x: Start, c: ECall, me: crate::eff::MirEnv, pl: Places, n: nat) -> (fuel: nat)
    requires main_call(w, t, r, x, c), eff_fits(w, kn, r, c, me, pl), no_return(w.m, r.inst as nat),
    ensures allowed(main_out(w.m, r.inst as nat, env_of(me, pl), (x.base + t.recs) as nat, x.s.gpr[6], fuel), mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4])(n)),
{
    assert(caught_up(w, kn, r, c, me, pl, n));
    let fuel = choose|fuel: nat| follows(w, kn, r, c, n, #[trigger] call_out(w, r, c, me, pl, fuel));
    lemma_one(w, t, kn, r, x, c, me, pl, fuel, mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4]));
    lemma_call_io(w, t, r, x, c, n);
    lemma_allowed(w, kn, r, c, n, call_out(w, r, c, me, pl, fuel));
    fuel
}

proof fn lemma_fits(w: World, t: Boot, kn: Known, r: EffRow, x: Start, c: ECall, me: crate::eff::MirEnv, pl: Places)
    requires mem_apart(c.mem), env_good(env_of(|_h, _c| arbitrary(), c.pl)), main_call(w, t, r, x, c), eff_fits(w, kn, r, c, me, pl), no_return(w.m, r.inst as nat),
    ensures fits(w.m, r.inst as nat, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4]), me, pl),
{
    let (i, at, mode, f) = (r.inst as nat, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(w.img, x, boot_ret(t, x.base), x.s.gpr[4]));
    let e = env_of(me, pl);
    lemma_main_out(w, t, r, x, c, me, pl, 0);
    lemma_honest(c.pl, me, pl, reach(c.mem));
    assert forall|n: nat| exists|fuel: nat| allowed(#[trigger] main_out(w.m, i, e, at, mode, fuel), #[trigger] f(n)) by {
        let fuel = lemma_some(w, t, kn, r, x, c, me, pl, n);
        assert(allowed(main_out(w.m, i, e, at, mode, fuel), f(n)));
    }
    assert forall|fuel: nat| made(f, #[trigger] main_out(w.m, i, e, at, mode, fuel)) by { lemma_one(w, t, kn, r, x, c, me, pl, fuel, f); }
}

} // verus!
