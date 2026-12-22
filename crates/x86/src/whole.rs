//! **The whole executable** (docs/x86/landing.md §1): the static server, in the state the kernel starts it in, makes the exchanges with the
//! kernel that the MIR semantics of its `main` allows, and makes all of those. `theorem_whole` puts start-up (`rt_boot`) before `main`'s row
//! (`eff::eff_refines`). Two things are still its hypotheses and not proved of the shipped file: the row, and `main_entered`, that the state
//! start-up leaves is one the row speaks of.
#[cfg(verus_keep_ghost)]
use crate::abi::off_image;
use crate::abi::{Layout, World};
use crate::eff::{Heap, Io, MirEnv};
#[cfg(verus_keep_ghost)]
use crate::eff::{allowed, eff_entry, eff_hyp, eff_out, eff_refines, eff_returns, env_sim, io_of, mach_io, makes, EffOut};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::code_of;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
#[cfg(verus_keep_ghost)]
use crate::mem_run::goes;
use crate::refine::Row;
#[cfg(verus_keep_ghost)]
use crate::refine::{prefix, run_at};
use crate::rt_boot::Boot;
use crate::rt_boot_x::check_boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::{boot_fix, boot_ok, boot_ret, boot_run, booted, handed};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, env_ok, run, step, window};
use crate::step::{Ctx, Env};
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// The stack the kernel gave has room for `n` bytes under the return address into `_start`, off the image, and is aligned as the psABI says
/// (§3.4.1: `rsp` is a multiple of 16 at the entry of the process).
pub open spec fn roomy(img: Image, base: u64, s: MState, n: nat) -> bool {
    &&& s.gpr[4] % 16 == 0 && n + 8 <= s.gpr[4]
    &&& mapped(s, (s.gpr[4] - 8 - n) as u64, n + 8) && writable(s, (s.gpr[4] - 8 - n) as u64, n + 8)
    &&& off_image(img, base, s.gpr[4] - 8 - n, (n + 8) as int)
}

/// A start: the load base, the FS base, the kernel's answers and the state it hands over.
pub struct Start { pub base: u64, pub fs: u64, pub e: Env, pub s: MState }

/// The kernel starts the executable: `_start` is next, and row `r`'s stack is there.
pub open spec fn started(w: World, t: Boot, r: Row, x: Start) -> bool {
    env_ok(x.e) && handed(w.img, x.base, x.s) && x.s.rip == x.base + t.start && roomy(w.img, x.base, x.s, r.stk as nat)
}

/// The exchanges with the kernel in the first `n` steps from `_start`.
pub open spec fn start_io(w: World, t: Boot, base: u64, fs: u64, e: Env, s: MState, n: nat) -> Io {
    let z = boot_fix(w.img, t, base, fs, e, s);
    io_of(run(z.ctx, e, s, z.ret, z.rsp0, 0, n).calls)
}

/// `me` answers every call of the run as the kernel did.
pub open spec fn answers(w: World, t: Boot, base: u64, fs: u64, e: Env, s: MState, me: MirEnv) -> bool {
    forall|n: nat, j: int| 0 <= j < start_io(w, t, base, fs, e, s, n).len() ==>
        me(start_io(w, t, base, fs, e, s, n).take(j), (#[trigger] start_io(w, t, base, fs, e, s, n)[j]).0) == start_io(w, t, base, fs, e, s, n)[j].1
}

/// The state at `main`'s entry is one row `r` speaks of, with the MIR arguments `a`, their pointees `sl` and the heap `h`.
pub open spec fn main_in(w: World, t: Boot, r: Row, base: u64, fs: u64, s2: MState, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap) -> bool {
    &&& lay.base == base && lay.fs == fs && lay.ret == boot_ret(t, base) && lay.rsp == s2.gpr[4] && r.stk <= lay.stk
    &&& eff_entry(w, r, lay, a, sl, h, s2)
}

pub open spec fn enters(w: World, t: Boot, r: Row, base: u64, fs: u64, s2: MState) -> bool {
    exists|lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap| #[trigger] main_in(w, t, r, base, fs, s2, lay, a, sl, h)
}

/// Start-up leads to such a state. Open until `eff::eff_entry` is filled.
pub open spec fn main_entered(w: World, t: Boot, r: Row) -> bool {
    forall|base: u64, fs: u64, s: MState, s2: MState|
        handed(w.img, base, s) && roomy(w.img, base, s, r.stk as nat) && #[trigger] booted(w.img, t, base, s, s2) ==>
            #[trigger] enters(w, t, r, base, fs, s2)
}

/// The machine makes, from `_start`, every exchange `o` has made.
pub open spec fn made(w: World, t: Boot, base: u64, fs: u64, e: Env, s: MState, o: EffOut) -> bool {
    match o {
        EffOut::Done(_, _, io) | EffOut::Fuel(io) => exists|n: nat| prefix(io, #[trigger] start_io(w, t, base, fs, e, s, n)),
        EffOut::Panic => true,
        EffOut::Unsup => false,
    }
}

/// From the kernel's state `s`, the machine and the MIR body of `main` make the same exchanges: each the other's, for enough steps, up to a
/// panic of MIR.
pub open spec fn same_io(w: World, t: Boot, r: Row, base: u64, fs: u64, e: Env, s: MState, a: Seq<Val>, sl: Seq<Val>, h: Heap) -> bool {
    forall|me: MirEnv| #[trigger] answers(w, t, base, fs, e, s, me) ==> {
        &&& forall|n: nat| exists|fuel: nat| allowed(#[trigger] eff_out(w, r, a, sl, h, me, fuel), #[trigger] start_io(w, t, base, fs, e, s, n))
        &&& forall|fuel: nat| made(w, t, base, fs, e, s, #[trigger] eff_out(w, r, a, sl, h, me, fuel))
    }
}

/// **The claim**: however the kernel starts the executable and whatever it answers, the run is one of `main`'s MIR body.
pub open spec fn runs_as_mir(w: World, t: Boot, r: Row) -> bool {
    forall|x: Start| #[trigger] started(w, t, r, x) ==>
        exists|a: Seq<Val>, sl: Seq<Val>, h: Heap| #[trigger] same_io(w, t, r, x.base, x.fs, x.e, x.s, a, sl, h)
}

// ---- the proof ----

/// More steps only add system calls.
proof fn lemma_more(ctx: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, k: nat, n: nat, m: nat)
    ensures prefix(run(ctx, e, s, ret, rsp0, k, n).calls, run(ctx, e, s, ret, rsp0, k, n + m).calls),
    decreases n,
{
    hide(dec);
    hide(step);
    hide(crate::sys::sys_pre);
    let (x, y) = (run(ctx, e, s, ret, rsp0, k, n).calls, run(ctx, e, s, ret, rsp0, k, n + m).calls);
    if s.rip == ret && s.gpr[4] == wrap(rsp0 + 8) || n == 0 {
        assert(y.take(x.len() as int) =~= x);
    } else {
        let n1 = (n - 1) as nat;
        assert((n + m - 1) as nat == n1 + m);
        match dec(window(ctx, s), s.rip) {
            Some((crate::isa::Instr::Syscall, l)) => {
                let s1 = at_rip(s, wrap(s.rip + l));
                let s2 = (e.ans)(k, s1);
                lemma_more(ctx, e, s2, ret, rsp0, k + 1, n1, m);
                let (p, q) = (run(ctx, e, s2, ret, rsp0, k + 1, n1).calls, run(ctx, e, s2, ret, rsp0, k + 1, n1 + m).calls);
                if crate::sys::sys_pre(s1) {
                    assert(x == seq![(s1, s2)] + p && y == seq![(s1, s2)] + q);
                    assert(y.take(x.len() as int) =~= seq![(s1, s2)] + q.take(p.len() as int));
                } else { assert(y.take(x.len() as int) =~= x); }
            },
            _ => match step(ctx, s) {
                Some((s2, _)) => lemma_more(ctx, e, s2, ret, rsp0, k, n1, m),
                None => assert(y.take(x.len() as int) =~= x),
            },
        }
    }
}

proof fn lemma_prefix_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires prefix(a, b), prefix(b, c),
    ensures prefix(a, c),
{
    assert(c.take(a.len() as int) =~= c.take(b.len() as int).take(a.len() as int));
}

/// So their exchanges are a prefix too.
proof fn lemma_io_prefix(p: Seq<(MState, MState)>, q: Seq<(MState, MState)>)
    requires prefix(p, q),
    ensures prefix(io_of(p), io_of(q)),
    decreases q.len(),
{
    hide(crate::sys::io_abs);
    if p.len() == q.len() {
        assert(q.take(p.len() as int) =~= q);
        assert(io_of(q).take(io_of(p).len() as int) =~= io_of(p));
    } else {
        let d = q.drop_last();
        assert(d.take(p.len() as int) =~= q.take(p.len() as int));
        lemma_io_prefix(p, d);
        assert(io_of(q).take(io_of(d).len() as int) =~= io_of(d));
        lemma_prefix_trans(io_of(p), io_of(d), io_of(q));
    }
}

/// The run from `_start` makes, `m` steps later, what the run from `main` makes; before that no more.
proof fn lemma_shift(w: World, t: Boot, base: u64, fs: u64, e: Env, s: MState, s2: MState, tr: Seq<crate::state::Leak>, m: nat, lay: Layout, n: nat)
    requires
        goes(boot_fix(w.img, t, base, fs, e, s), s, s2, tr, m), lay.base == base, lay.fs == fs, lay.ret == boot_ret(t, base),
        lay.rsp == (s.gpr[4] - 8) as u64,
    ensures
        start_io(w, t, base, fs, e, s, n + m) == mach_io(w, e, lay, s2, n),
        prefix(start_io(w, t, base, fs, e, s, n), mach_io(w, e, lay, s2, n)),
{
    let z = boot_fix(w.img, t, base, fs, e, s);
    reveal(goes);
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, n + m).calls == run(z.ctx, z.e, s2, z.ret, z.rsp0, 0, n).calls);
    assert(crate::abi::ctx_of(w.img, lay) == z.ctx);
    lemma_more(z.ctx, e, s, z.ret, z.rsp0, 0, n, m);
    lemma_io_prefix(run(z.ctx, e, s, z.ret, z.rsp0, 0, n).calls, run(z.ctx, e, s, z.ret, z.rsp0, 0, n + m).calls);
}

/// The two directions for one start.
proof fn lemma_one_start(w: World, t: Boot, r: Row, base: u64, fs: u64, e: Env, s: MState, s2: MState, tr: Seq<crate::state::Leak>, m: nat,
    lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap)
    requires
        eff_refines(w, r), env_ok(e), goes(boot_fix(w.img, t, base, fs, e, s), s, s2, tr, m), s.gpr[4] >= 8, s2.gpr[4] == s.gpr[4] - 8,
        main_in(w, t, r, base, fs, s2, lay, a, sl, h),
    ensures same_io(w, t, r, base, fs, e, s, a, sl, h),
{
    hide(goes);
    hide(start_io);
    hide(mach_io);
    hide(eff_out);
    hide(boot_fix);
    assert forall|me: MirEnv| #[trigger] answers(w, t, base, fs, e, s, me) implies {
        &&& forall|n: nat| exists|fuel: nat| allowed(#[trigger] eff_out(w, r, a, sl, h, me, fuel), #[trigger] start_io(w, t, base, fs, e, s, n))
        &&& forall|fuel: nat| made(w, t, base, fs, e, s, #[trigger] eff_out(w, r, a, sl, h, me, fuel))
    } by {
        assert(env_sim(w, me, e, lay, s2)) by {
            assert forall|n: nat, j: int| 0 <= j < mach_io(w, e, lay, s2, n).len() implies
                me(mach_io(w, e, lay, s2, n).take(j), (#[trigger] mach_io(w, e, lay, s2, n)[j]).0) == mach_io(w, e, lay, s2, n)[j].1 by {
                lemma_shift(w, t, base, fs, e, s, s2, tr, m, lay, n);
                assert(start_io(w, t, base, fs, e, s, n + m)[j] == mach_io(w, e, lay, s2, n)[j]);
            }
        }
        assert(eff_hyp(w, r, e, me, lay, a, sl, h, s2));
        assert forall|n: nat| exists|fuel: nat| allowed(#[trigger] eff_out(w, r, a, sl, h, me, fuel), #[trigger] start_io(w, t, base, fs, e, s, n)) by {
            lemma_shift(w, t, base, fs, e, s, s2, tr, m, lay, n);
            let io = mach_io(w, e, lay, s2, n);
            let fuel = choose|fuel: nat| allowed(#[trigger] eff_out(w, r, a, sl, h, me, fuel), io);
            match eff_out(w, r, a, sl, h, me, fuel) {
                EffOut::Done(_, _, x) | EffOut::Fuel(x) => lemma_prefix_trans(start_io(w, t, base, fs, e, s, n), io, x),
                _ => {},
            }
            assert(allowed(eff_out(w, r, a, sl, h, me, fuel), start_io(w, t, base, fs, e, s, n)));
        }
        assert forall|fuel: nat| made(w, t, base, fs, e, s, #[trigger] eff_out(w, r, a, sl, h, me, fuel)) by {
            match eff_out(w, r, a, sl, h, me, fuel) {
                EffOut::Done(fr, h2, io) => {
                    let n = choose|n: nat| #[trigger] eff_returns(w, r, e, lay, s2, fr, h2, io, n);
                    lemma_shift(w, t, base, fs, e, s, s2, tr, m, lay, n);
                    assert(mach_io(w, e, lay, s2, n) == io) by { reveal(mach_io); }
                    assert(io.take(io.len() as int) =~= io);
                    assert(prefix(io, start_io(w, t, base, fs, e, s, n + m)));
                },
                EffOut::Fuel(io) => {
                    let n = choose|n: nat| #[trigger] makes(w, e, lay, s2, io, n);
                    lemma_shift(w, t, base, fs, e, s, s2, tr, m, lay, n);
                    assert(prefix(io, start_io(w, t, base, fs, e, s, n + m)));
                },
                _ => {},
            }
        }
    }
}

/// **The whole executable runs as its MIR.**
pub proof fn theorem_whole(w: World, t: Boot, r: Row)
    requires boot_ok(w.img, t), eff_refines(w, r), main_entered(w, t, r),
    ensures runs_as_mir(w, t, r),
{
    hide(goes);
    hide(eff_refines);
    hide(same_io);
    hide(boot_fix);
    assert forall|x: Start| #[trigger] started(w, t, r, x) implies
        exists|a: Seq<Val>, sl: Seq<Val>, h: Heap| #[trigger] same_io(w, t, r, x.base, x.fs, x.e, x.s, a, sl, h) by {
        let Start { base, fs, e, s } = x;
        assert(boot_run(w.img, t, base, fs, e, s));
        let (s2, tr, m) = choose|s2: MState, tr: Seq<crate::state::Leak>, m: nat|
            #[trigger] goes(boot_fix(w.img, t, base, fs, e, s), s, s2, tr, m) && booted(w.img, t, base, s, s2);
        assert(enters(w, t, r, base, fs, s2));
        let (lay, a, sl, h) = choose|lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap| #[trigger] main_in(w, t, r, base, fs, s2, lay, a, sl, h);
        lemma_one_start(w, t, r, base, fs, e, s, s2, tr, m, lay, a, sl, h);
    }
}

/// The check of the shipped file: start-up is right, so the claim holds of it once `main` has its row.
pub fn check_start(img: &Image, t: &Boot) -> (ok: bool)
    ensures ok ==> forall|w: World, r: Row| w.img == *img && #[trigger] eff_refines(w, r) && main_entered(w, *t, r) ==> #[trigger] runs_as_mir(w, *t, r),
{
    hide(eff_refines);
    hide(runs_as_mir);
    hide(main_entered);
    hide(boot_ok);
    let ok = check_boot(img, t);
    proof {
        if ok {
            assert forall|w: World, r: Row| w.img == *img && #[trigger] eff_refines(w, r) && main_entered(w, *t, r) implies #[trigger] runs_as_mir(w, *t, r) by {
                theorem_whole(w, *t, r);
            }
        }
    }
    ok
}

} // verus!
