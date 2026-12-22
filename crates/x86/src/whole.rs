//! **The whole executable** (docs/x86/landing.md §1): the static server, in the state the kernel starts it in, makes the exchanges with the
//! kernel that the MIR semantics of its `rt_start` makes on the same answers, and no others. `theorem_whole` puts start-up (`rt_boot`) before
//! that function's row, `main_refines`, which is its only hypothesis about the compiled code and the one thing still open.
//!
//! The row is stated on `ctmir::sem_eff`'s memory: `rt_start` takes a raw pointer to the allocator's records, and no `Val` holds one. Where
//! objects lie is not the program's to say, so the claim is that some placement fits (`Places`); it is chosen after the machine's run, and one that breaks
//! the semantics' contract for it (`Er::Env`) does not count.
//!
//! **What it leaves open.** After undefined behaviour of the MIR nothing is claimed; `defined` says that there is none, and with it the claim is exact
//! (`runs_exactly`). After a panic the machine may only write to stderr and exit with 101, as the panic handler does (`rt::sys::die`): so a run that goes on
//! to serve is not excused by a panic, nor by an allocation the placement lets fail.
#[cfg(verus_keep_ghost)]
use crate::abi::{off_image, World};
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
#[cfg(verus_keep_ghost)]
use crate::eff::{call_in, io_in, io_of};
use crate::eff::{Io, MirEnv};
#[cfg(verus_keep_ghost)]
use crate::ef_begin::{begin_ok, stepped, theorem_begin};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{simulated, theorem_main as theorem_sim_main};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{EffRow, Known};
#[cfg(verus_keep_ghost)]
use crate::eff_whole::{main_row, theorem_main};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{code_of, loaded};
#[cfg(verus_keep_ghost)]
use crate::mem_run::goes;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::{boot_fix, boot_ok, boot_ret, boot_run, booted, handed, recs_zero, user_top, RECS};
use crate::rt_boot_x::check_boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot_x::{stack_at, start_at, start_sat, STK_WIT};
#[cfg(verus_keep_ghost)]
use crate::sys::{SYS_EXIT_GROUP, SYS_WRITE};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, mapped, state_ok, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, env_ok, run, step, window};
use crate::step::{Ctx, Env};
#[cfg(verus_keep_ghost)]
use crate::whole_keep::{file_keeps, grows, keeps, theorem_keeps};
use ctmir::mir::{InstanceDef, MirCrate};
use ctmir::sem_eff::{EEnv, Mem, OKind, Obj, Place3, AB, EOut, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{enc, enc_pv, obj_pv, room, Er};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::glob_mem;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::eff_run;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use vstd::prelude::*;

verus! {

// ---- the MIR side ----

/// Where the machine has the program's objects and areas: heap blocks, locals, globals and functions; and the number `compare_bytes` returns.
pub struct Places {
    /// The kernel's answers to `mmap`, by those so far and the length.
    pub map: spec_fn(Seq<(nat, nat)>, nat) -> nat,
    pub heap: Place3,
    pub stack: Place3,
    pub glob: spec_fn(nat) -> nat,
    pub func: spec_fn(InstanceDef) -> nat,
    pub cmp: spec_fn(Seq<u8>, Seq<u8>) -> nat,
}

/// The environment of a MIR run: the kernel answers as `me`, objects lie as `pl` says.
pub open spec fn env_of(me: MirEnv, pl: Places) -> EEnv {
    EEnv {
        io: |io: ctmir::sem_eff::Io, c: ctmir::sem_eff::IoCall| { let r = me(io_in(io), call_in(c)); ctmir::sem_eff::IoRet { ret: r.ret, got: r.got } },
        map: pl.map, heap: pl.heap, stack: pl.stack, glob: pl.glob, func: pl.func, cmp: pl.cmp, strict: false,
    }
}

/// Functions lie at addresses a pointer can hold, none at 0. `sem_eff` does not check this itself; the rest of a placement it does (`Er::Env`).
pub open spec fn honest(pl: Places) -> bool { forall|i: InstanceDef| 0 < #[trigger] (pl.func)(i) < 0x1_0000_0000_0000_0000 }

/// The memory `rt_start` begins with: the globals, and the allocator's records at `at`, 64 of 8 words, all 0. They are the one object the assembly
/// adds (`rt_recs` in rt.s); nothing frees it.
pub open spec fn main_mem(m: MirCrate, e: EEnv, at: nat) -> Mem {
    let g = glob_mem(m, e);
    Mem { objs: g.objs.push(Obj { addr: at, size: 4096, align: 8, live: true, kind: OKind::Global, wr: true, bytes: Seq::new(4096, |_i: int| AB::By(0, None)) }), ..g }
}

/// The objects a run begins with lie where they can be loaded, and apart.
pub open spec fn mem_apart(mem: Mem) -> bool {
    forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live ==>
        room(Mem { objs: mem.objs.update(k, Obj { live: false, ..mem.objs[k] }), ..mem }, mem.objs[k].addr, mem.objs[k].size, mem.objs[k].align)
}

/// The run of `insts[i]`, which is `rt_start(recs, mode)`: `fuel` steps. A function that does not take two words is none, and has no meaning here.
pub open spec fn main_out(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64, fuel: nat) -> EOut {
    match m.insts@[i as int].body {
        Some(b) => if b.arg_count != 2 || b.locals@.len() < 3 || szal(m, b.locals@[1].ty) != Some((8nat, 8nat)) || szal(m, b.locals@[2].ty) != Some((8nat, 8nat)) {
            EOut::Stop(Er::Unsup, seq![])
        } else {
            let vs = seq![EV { ty: b.locals@[1].ty, bs: enc_pv(obj_pv(at, m.allocs@.len())) }, EV { ty: b.locals@[2].ty, bs: enc(mode as nat, 8, None) }];
            eff_run(m, e, i, vs, main_mem(m, e, at), seq![], fuel)
        },
        None => EOut::Stop(Er::Unsup, seq![]),
    }
}

// ---- both sides ----

/// The exchanges of a machine run, by its number of steps.
pub type MachIo = spec_fn(nat) -> Io;

/// `me` answers every call of the run as the kernel did.
pub open spec fn answers(f: MachIo, me: MirEnv) -> bool {
    forall|n: nat, j: int| 0 <= j < f(n).len() ==> me(f(n).take(j), (#[trigger] f(n)[j]).0) == f(n)[j].1
}

/// All a program does once it panics: it writes to stderr, and exits with 101. What it writes is not said: a place in the source, by `rt::sys::die`.
pub open spec fn dying(io: Io) -> bool {
    forall|j: int| 0 <= j < io.len() ==> {
        let c = (#[trigger] io[j]).0;
        c.args.len() > 0 && (c.nr == SYS_WRITE && c.args[0] == 2 || c.nr == SYS_EXIT_GROUP && c.args[0] == 101 && j == io.len() - 1)
    }
}

/// What the machine has exchanged is what this MIR run exchanges, as far as both go. A run that has ended by itself exchanges nothing more, one that
/// panicked only what `dying` allows.
pub open spec fn allowed(o: EOut, io: Io) -> bool {
    match o {
        EOut::Exit(x) | EOut::Fuel(x) => prefix(io, io_in(x)),
        EOut::Stop(Er::Panic, x) => prefix(io, io_in(x)) || prefix(io_in(x), io) && dying(io.skip(x.len() as int)),
        EOut::Stop(Er::Ub(_), _) => true,
        EOut::Stop(_, _) | EOut::Ret(_, _, _) => false,
    }
}

/// The machine comes to make every exchange of this MIR run: it does not hang.
pub open spec fn made(f: MachIo, o: EOut) -> bool {
    match o {
        EOut::Exit(x) | EOut::Fuel(x) | EOut::Stop(Er::Panic, x) => exists|n: nat| prefix(io_in(x), #[trigger] f(n)),
        EOut::Stop(Er::Ub(_), _) => true,
        EOut::Stop(_, _) | EOut::Ret(_, _, _) => false,
    }
}

/// The exchanges `io` are allowed by a run of `rt_start`'s body, of some fuel.
pub open spec fn some_run(m: MirCrate, i: nat, e: EEnv, at: nat, mode: u64, io: Io) -> bool { exists|fuel: nat| allowed(#[trigger] main_out(m, i, e, at, mode, fuel), io) }

/// With its objects as `pl` says, `rt_start`'s MIR body and the machine make the same exchanges.
pub open spec fn fits(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo, me: MirEnv, pl: Places) -> bool {
    let e = env_of(me, pl);
    &&& honest(pl)
    &&& mem_apart(main_mem(m, e, at))
    &&& forall|n: nat| some_run(m, i, e, at, mode, #[trigger] f(n))
    &&& forall|fuel: nat| made(f, #[trigger] main_out(m, i, e, at, mode, fuel))
}

/// The machine's run `f` is one of `rt_start(at, mode)`'s MIR body, whatever `me` would answer to calls the run does not make.
pub open spec fn same_io(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo) -> bool {
    forall|me: MirEnv| #[trigger] answers(f, me) ==> exists|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl)
}

// ---- the machine side ----

/// `n` bytes of stack under the return address into `_start`, off the image. At the entry of the process `rsp` is a multiple of 16 (psABI §3.4.1).
pub open spec fn roomy(img: Image, base: u64, s: MState, n: nat) -> bool {
    &&& s.gpr[4] % 16 == 0 && n + 8 <= s.gpr[4]
    &&& mapped(s, (s.gpr[4] - 8 - n) as u64, n + 8) && writable(s, (s.gpr[4] - 8 - n) as u64, n + 8)
    &&& off_image(img, base, s.gpr[4] - 8 - n, (n + 8) as int)
}

/// A start: the load base, the FS base, the kernel's answers and the state it hands over.
pub struct Start { pub base: u64, pub fs: u64, pub e: Env, pub s: MState }

/// The kernel starts the executable: `_start` is next, and there are `stk` bytes of stack.
pub open spec fn started(img: Image, t: Boot, stk: nat, x: Start) -> bool {
    env_ok(x.e) && handed(img, x.base, x.s) && x.s.rip == x.base + t.start && roomy(img, x.base, x.s, stk)
}

/// There is such a start.
pub open spec fn can_start(img: Image, t: Boot, stk: nat) -> bool { exists|x: Start| started(img, t, stk, x) }

/// `x.s` is an entry of `rt_start(records, mode)`, called by `_start`.
pub open spec fn at_main(img: Image, t: Boot, stk: nat, x: Start) -> bool {
    let (s, sp) = (x.s, x.s.gpr[4]);
    &&& env_ok(x.e) && x.base <= user_top() && loaded(img, x.base, s) && s.rip == x.base + t.main && state_ok(s) && !s.df
    &&& sp % 16 == 8 && stk <= sp && mapped(s, (sp - stk) as u64, stk + 8) && writable(s, (sp - stk) as u64, stk + 8) && off_image(img, x.base, sp - stk, (stk + 8) as int)
    &&& le_bytes(s.mem, sp, 8) == boot_ret(t, x.base)
    &&& s.gpr[7] == x.base + t.recs && (x.base + t.recs) % 8 == 0 && recs_zero(s, x.base + t.recs) && s.gpr[6] == (if s.doitm is On { 1u64 } else { 0 })
}

/// The exchanges of the run from `x.s`, which would end by a return to `ret` with `rsp` 8 above `rsp0`.
pub open spec fn mach_io(img: Image, x: Start, ret: u64, rsp0: u64) -> MachIo {
    |n: nat| io_of(run(Ctx { fs: x.fs, code: code_of(img, x.base) }, x.e, x.s, ret, rsp0, 0, n).calls)
}

/// **The row of `rt_start`**, `insts[i]`: from every entry the machine makes the exchanges of its MIR body.
pub open spec fn main_refines(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat) -> bool {
    forall|x: Start| #[trigger] at_main(img, t, stk, x) ==>
        same_io(m, i, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4]))
}

/// The run from `_start`, seen from its call of `rt_start`.
pub open spec fn start_io(img: Image, t: Boot, x: Start) -> MachIo { mach_io(img, x, boot_ret(t, x.base), (x.s.gpr[4] - 8) as u64) }

/// What `rt_start` is told of the constant-time mode: whether the CPU and the kernel give it, so that `_start` could turn it on.
pub open spec fn mode_of(s: MState) -> u64 { if s.doitm is Nop { 0 } else { 1 } }

/// **The claim**: however the kernel starts the executable and whatever it answers, the run makes the exchanges of `rt_start`'s MIR body, on the
/// allocator's records and the constant-time mode as it is, and no others.
pub open spec fn runs_as_mir(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat) -> bool {
    forall|x: Start| #[trigger] started(img, t, stk, x) ==>
        same_io(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x))
}

/// No run of `insts[i]` as `rt_start` comes to undefined behaviour, whatever the kernel answers and wherever objects lie. A statement about the MIR alone.
pub open spec fn defined(m: MirCrate, i: nat) -> bool {
    forall|me: MirEnv, pl: Places, at: nat, mode: u64, fuel: nat| honest(pl) && mem_apart(main_mem(m, env_of(me, pl), at)) && mode <= 1 ==>
        !(#[trigger] main_out(m, i, env_of(me, pl), at, mode, fuel) matches EOut::Stop(Er::Ub(_), _))
}

/// `same_io` where the MIR run has a meaning throughout.
pub open spec fn exact_io(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo) -> bool {
    forall|me: MirEnv| #[trigger] answers(f, me) ==> exists|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl)
        && forall|fuel: nat| !(#[trigger] main_out(m, i, env_of(me, pl), at, mode, fuel) matches EOut::Stop(Er::Ub(_), _))
}

/// The claim without a way out.
pub open spec fn runs_exactly(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat) -> bool {
    forall|x: Start| #[trigger] started(img, t, stk, x) ==> exact_io(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x))
}

// ---- the proof ----

proof fn lemma_prefix_cons<T>(a: T, p: Seq<T>, q: Seq<T>)
    requires prefix(p, q),
    ensures prefix(seq![a] + p, seq![a] + q),
{
    assert((seq![a] + q).take(1 + p.len() as int) =~= seq![a] + q.take(p.len() as int));
}

/// More steps only add system calls.
pub proof fn lemma_more(ctx: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, k: nat, n: nat, m: nat)
    ensures prefix(run(ctx, e, s, ret, rsp0, k, n).calls, run(ctx, e, s, ret, rsp0, k, n + m).calls),
    decreases n,
{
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
                    lemma_prefix_cons((s1, s2), p, q);
                    assert(x == seq![(s1, s2)] + p && y == seq![(s1, s2)] + q);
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
pub proof fn lemma_io_prefix(p: Seq<(MState, MState)>, q: Seq<(MState, MState)>)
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

/// More steps only add exchanges.
pub proof fn lemma_grows(img: Image, x: Start, ret: u64, rsp0: u64)
    ensures grows(mach_io(img, x, ret, rsp0)),
{
    let (f, ctx) = (mach_io(img, x, ret, rsp0), Ctx { fs: x.fs, code: code_of(img, x.base) });
    assert forall|a: nat, b: nat| a <= b implies prefix(#[trigger] f(a), #[trigger] f(b)) by {
        lemma_more(ctx, x.e, x.s, ret, rsp0, 0, a, (b - a) as nat);
        lemma_io_prefix(run(ctx, x.e, x.s, ret, rsp0, 0, a).calls, run(ctx, x.e, x.s, ret, rsp0, 0, b).calls);
    }
}

/// `f` makes `m` steps later what `g` makes, and no more before that.
spec fn later(f: MachIo, g: MachIo, m: nat) -> bool { forall|n: nat| #[trigger] g(n) == f(n + m) && prefix(f(n), g(n)) }

/// The run from `_start` is `m` steps longer than the one from `rt_start`.
proof fn lemma_later(img: Image, t: Boot, x: Start, y: Start, tr: Seq<crate::state::Leak>, m: nat)
    requires goes(boot_fix(img, t, x.base, x.fs, x.e, x.s), x.s, y.s, tr, m), y == (Start { s: y.s, ..x }), y.s.gpr[4] == x.s.gpr[4] - 8,
    ensures later(start_io(img, t, x), mach_io(img, y, boot_ret(t, y.base), y.s.gpr[4]), m),
{
    let z = boot_fix(img, t, x.base, x.fs, x.e, x.s);
    let (f, g) = (start_io(img, t, x), mach_io(img, y, boot_ret(t, y.base), y.s.gpr[4]));
    reveal(goes);
    assert forall|n: nat| #[trigger] g(n) == f(n + m) && prefix(f(n), g(n)) by {
        assert(run(z.ctx, z.e, x.s, z.ret, z.rsp0, 0, n + m).calls == run(z.ctx, z.e, y.s, z.ret, z.rsp0, 0, n).calls);
        lemma_more(z.ctx, z.e, x.s, z.ret, z.rsp0, 0, n, m);
        lemma_io_prefix(run(z.ctx, z.e, x.s, z.ret, z.rsp0, 0, n).calls, run(z.ctx, z.e, x.s, z.ret, z.rsp0, 0, n + m).calls);
    }
}

/// Less of the machine's run is allowed too.
proof fn lemma_allowed_less(o: EOut, a: Io, b: Io)
    requires allowed(o, b), prefix(a, b),
    ensures allowed(o, a),
{
    match o {
        EOut::Exit(x) | EOut::Fuel(x) => lemma_prefix_trans(a, b, io_in(x)),
        EOut::Stop(Er::Panic, x) => {
            let p = io_in(x);
            if !prefix(b, p) && a.len() > p.len() {
                assert forall|j: int| 0 <= j < a.skip(p.len() as int).len() implies {
                    let c = (#[trigger] a.skip(p.len() as int)[j]).0;
                    c.args.len() > 0 && (c.nr == SYS_WRITE && c.args[0] == 2 || c.nr == SYS_EXIT_GROUP && c.args[0] == 101 && j == a.len() - p.len() - 1)
                } by {
                    assert(b.take(a.len() as int)[p.len() + j] == a[p.len() + j]);
                    assert(b.skip(p.len() as int)[j] == a[p.len() + j]);
                }
            }
            if prefix(b, p) { lemma_prefix_trans(a, b, p); } else if a.len() <= p.len() { assert(p.take(a.len() as int) =~= b.take(p.len() as int).take(a.len() as int)); assert(p.take(a.len() as int) =~= a); }
            else { assert(a.take(p.len() as int) =~= b.take(a.len() as int).take(p.len() as int)); assert(a.take(p.len() as int) =~= b.take(p.len() as int)); }
        },
        _ => {},
    }
}

/// So what holds of the run from `rt_start` holds of the run from `_start`.
proof fn lemma_same_io(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo, g: MachIo, k: nat)
    requires same_io(m, i, at, mode, g), later(f, g, k),
    ensures same_io(m, i, at, mode, f),
{
    assert forall|me: MirEnv| #[trigger] answers(f, me) implies exists|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl) by {
        assert(answers(g, me)) by {
            assert forall|n: nat, j: int| 0 <= j < g(n).len() implies me(g(n).take(j), (#[trigger] g(n)[j]).0) == g(n)[j].1 by { assert(f(n + k)[j] == g(n)[j]); }
        }
        let pl = choose|pl: Places| #[trigger] fits(m, i, at, mode, g, me, pl);
        let e = env_of(me, pl);
        assert forall|n: nat| some_run(m, i, e, at, mode, #[trigger] f(n)) by {
            assert(prefix(f(n), g(n)));
            assert(some_run(m, i, e, at, mode, g(n)));
            let fuel = choose|fuel: nat| allowed(#[trigger] main_out(m, i, e, at, mode, fuel), g(n));
            lemma_allowed_less(main_out(m, i, e, at, mode, fuel), f(n), g(n));
        }
        assert forall|fuel: nat| made(f, #[trigger] main_out(m, i, e, at, mode, fuel)) by {
            assert(made(g, main_out(m, i, e, at, mode, fuel)));
            match main_out(m, i, e, at, mode, fuel) {
                EOut::Exit(x) | EOut::Fuel(x) | EOut::Stop(Er::Panic, x) => {
                    let n = choose|n: nat| prefix(io_in(x), #[trigger] g(n));
                    assert(prefix(io_in(x), f(n + k)));
                },
                _ => {},
            }
        }
        assert(fits(m, i, at, mode, f, me, pl));
    }
}

/// `booted` is an entry of `rt_start`.
proof fn lemma_at_main(img: Image, t: Boot, stk: nat, x: Start, s2: MState)
    requires started(img, t, stk, x), booted(img, t, x.base, x.s, s2),
    ensures at_main(img, t, stk, Start { s: s2, ..x }),
{
    let (s, sp) = (x.s, x.s.gpr[4]);
    let lo = (sp - 8 - stk) as u64;
    assert forall|a: u64| sp - 8 <= a < sp implies #[trigger] s.mem.dom().contains(a) by {
        assert(wrap(lo + (a - lo)) == a);
    }
    crate::rt_boot_main::lemma_push(s, (sp - 8) as u64, boot_ret(t, x.base));
    assert(mapped(s2, lo, stk + 8));
    assert(writable(s2, lo, stk + 8));
}

/// **The whole executable runs as its MIR.**
pub proof fn theorem_whole(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat)
    requires boot_ok(img, t), main_refines(img, m, t, i, stk),
    ensures runs_as_mir(img, m, t, i, stk),
{
    assert forall|x: Start| #[trigger] started(img, t, stk, x) implies
        same_io(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x)) by {
        assert(boot_run(img, t, x.base, x.fs, x.e, x.s));
        let (s2, tr, k) = choose|s2: MState, tr: Seq<crate::state::Leak>, k: nat|
            #[trigger] goes(boot_fix(img, t, x.base, x.fs, x.e, x.s), x.s, s2, tr, k) && booted(img, t, x.base, x.s, s2);
        let y = Start { s: s2, ..x };
        lemma_at_main(img, t, stk, x, s2);
        assert(s2.gpr[4] == x.s.gpr[4] - 8 && s2.gpr[6] == mode_of(x.s)) by { reveal(booted); }
        lemma_later(img, t, x, y, tr, k);
        lemma_same_io(m, i, (x.base + t.recs) as nat, s2.gpr[6], start_io(img, t, x), mach_io(img, y, boot_ret(t, y.base), y.s.gpr[4]), k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_exact(m: MirCrate, i: nat, at: nat, mode: u64, f: MachIo)
    requires same_io(m, i, at, mode, f), defined(m, i), mode <= 1,
    ensures exact_io(m, i, at, mode, f),
{
    assert forall|me: MirEnv| #[trigger] answers(f, me) implies exists|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl)
        && forall|fuel: nat| !(#[trigger] main_out(m, i, env_of(me, pl), at, mode, fuel) matches EOut::Stop(Er::Ub(_), _)) by {
        let pl = choose|pl: Places| #[trigger] fits(m, i, at, mode, f, me, pl);
        assert(honest(pl) && mem_apart(main_mem(m, env_of(me, pl), at)));
    }
}

/// **With a program that has a meaning, exactly.**
#[verifier::spinoff_prover]
pub proof fn theorem_exact(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat)
    requires runs_as_mir(img, m, t, i, stk), defined(m, i),
    ensures runs_exactly(img, m, t, i, stk),
{
    assert forall|x: Start| #[trigger] started(img, t, stk, x) implies exact_io(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x)) by {
        lemma_exact(m, i, (x.base + t.recs) as nat, mode_of(x.s), start_io(img, t, x));
    }
}

/// There is a start, with as much stack as `STK_WIT`.
proof fn lemma_started_sat(img: Image, t: Boot, stk: nat)
    requires boot_ok(img, t), start_sat(img, t.start), stk + 8 <= STK_WIT(),
    ensures can_start(img, t, stk),
{
    crate::sys::lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    let s = choose|s: MState| #[trigger] start_at(img, t.start, s);
    let x = Start { base: 0, fs: 0, e, s };
    let lo = (s.gpr[4] - 8 - stk) as u64;
    assert forall|k: int| 0 <= k < stk + 8 implies s.mem.dom().contains(#[trigger] wrap(lo + k)) && s.wr.contains(wrap(lo + k)) by {
        assert(stack_at(img, s, wrap(lo + k)));
    }
    assert(off_image(img, 0, s.gpr[4] - 8 - stk, (stk + 8) as int));
    assert(started(img, t, stk, x));
}

/// What start-up proved right gives of the file `img`: the claim, once `rt_start` has its row; the row, once its MIR body can begin (`ef_begin::check_begin`) and goes in step with its code (`ef_begin::stepped`); the claim too from a row with effects (`eff_whole`); exactly, if the
/// MIR is defined; and then the file keeps what every run of the MIR keeps. And there is a start with `stk` bytes of stack, up to 16 MiB, so the claim is about something.
pub open spec fn start_right(img: Image, t: Boot) -> bool {
    &&& forall|m: MirCrate, i: nat, stk: nat| #[trigger] main_refines(img, m, t, i, stk) ==> runs_as_mir(img, m, t, i, stk)
    &&& forall|m: MirCrate, i: nat, stk: nat| begin_ok(m, t, i) && #[trigger] stepped(img, m, t, i, stk) ==> main_refines(img, m, t, i, stk)
    &&& forall|w: World, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat| w.img == img && #[trigger] main_row(w, t, kn, r, stk) ==>
        runs_as_mir(img, w.m, t, r.inst as nat, stk)
    &&& forall|m: MirCrate, i: nat, stk: nat| #[trigger] runs_as_mir(img, m, t, i, stk) && defined(m, i) ==> runs_exactly(img, m, t, i, stk)
    &&& forall|m: MirCrate, i: nat, stk: nat, p: spec_fn(Io) -> bool| #[trigger] runs_as_mir(img, m, t, i, stk) && #[trigger] keeps(m, i, p) ==> file_keeps(img, t, stk, p)
    &&& forall|stk: nat| stk + 8 <= STK_WIT() ==> #[trigger] can_start(img, t, stk)
}

#[verifier::spinoff_prover]
proof fn lemma_by_row(img: Image, t: Boot)
    requires boot_ok(img, t),
    ensures forall|w: World, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat| w.img == img && #[trigger] main_row(w, t, kn, r, stk) ==>
        runs_as_mir(img, w.m, t, r.inst as nat, stk),
{
    hide(main_row);
    hide(main_refines);
    hide(runs_as_mir);
    hide(boot_ok);
    assert forall|w: World, kn: spec_fn(u64) -> Known, r: EffRow, stk: nat| w.img == img && #[trigger] main_row(w, t, kn, r, stk) implies
        runs_as_mir(img, w.m, t, r.inst as nat, stk) by {
        theorem_main(w, t, kn, r, stk);
        theorem_whole(img, w.m, t, r.inst as nat, stk);
    }
}

proof fn lemma_right_whole(img: Image, t: Boot)
    requires boot_ok(img, t),
    ensures forall|m: MirCrate, i: nat, stk: nat| #[trigger] main_refines(img, m, t, i, stk) ==> runs_as_mir(img, m, t, i, stk),
{
    assert forall|m: MirCrate, i: nat, stk: nat| #[trigger] main_refines(img, m, t, i, stk) implies runs_as_mir(img, m, t, i, stk) by { theorem_whole(img, m, t, i, stk); }
}

proof fn lemma_right_sim(img: Image, t: Boot)
    ensures forall|m: MirCrate, i: nat, stk: nat| begin_ok(m, t, i) && #[trigger] stepped(img, m, t, i, stk) ==> main_refines(img, m, t, i, stk),
{
    hide(begin_ok);
    hide(stepped);
    hide(simulated);
    hide(main_refines);
    assert forall|m: MirCrate, i: nat, stk: nat| begin_ok(m, t, i) && #[trigger] stepped(img, m, t, i, stk) implies main_refines(img, m, t, i, stk) by {
        theorem_begin(img, m, t, i, stk);
        theorem_sim_main(img, m, t, i, stk);
    }
}

proof fn lemma_right_exact(img: Image, t: Boot)
    ensures forall|m: MirCrate, i: nat, stk: nat| #[trigger] runs_as_mir(img, m, t, i, stk) && defined(m, i) ==> runs_exactly(img, m, t, i, stk),
{
    assert forall|m: MirCrate, i: nat, stk: nat| #[trigger] runs_as_mir(img, m, t, i, stk) && defined(m, i) implies runs_exactly(img, m, t, i, stk) by {
        theorem_exact(img, m, t, i, stk);
    }
}

proof fn lemma_right_keeps(img: Image, t: Boot)
    ensures forall|m: MirCrate, i: nat, stk: nat, p: spec_fn(Io) -> bool| #[trigger] runs_as_mir(img, m, t, i, stk) && #[trigger] keeps(m, i, p) ==> file_keeps(img, t, stk, p),
{
    assert forall|m: MirCrate, i: nat, stk: nat, p: spec_fn(Io) -> bool| #[trigger] runs_as_mir(img, m, t, i, stk) && #[trigger] keeps(m, i, p) implies file_keeps(img, t, stk, p) by {
        theorem_keeps(img, m, t, i, stk, p);
    }
}

proof fn lemma_right_start(img: Image, t: Boot)
    requires boot_ok(img, t), start_sat(img, t.start),
    ensures forall|stk: nat| stk + 8 <= STK_WIT() ==> #[trigger] can_start(img, t, stk),
{
    assert forall|stk: nat| stk + 8 <= STK_WIT() implies #[trigger] can_start(img, t, stk) by { lemma_started_sat(img, t, stk); }
}

#[verifier::spinoff_prover]
proof fn lemma_start_right(img: Image, t: Boot)
    requires boot_ok(img, t), start_sat(img, t.start),
    ensures start_right(img, t),
{
    lemma_right_whole(img, t);
    lemma_right_sim(img, t);
    lemma_by_row(img, t);
    lemma_right_exact(img, t);
    lemma_right_keeps(img, t);
    lemma_right_start(img, t);
}

/// **The check of the shipped file.**
pub fn check_start(img: &Image, t: &Boot) -> (ok: bool)
    ensures ok ==> start_right(*img, *t),
{
    let ok = check_boot(img, t);
    proof { if ok { lemma_start_right(*img, *t); } }
    ok
}

} // verus!
