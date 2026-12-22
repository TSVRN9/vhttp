//! One step and a run (docs/x86/design.md §4). A step fetches from the state's memory, decodes, adds the leakage events
//! and applies the group's effect. A run follows one call from its entry to its return; a SYSCALL is answered by
//! the environment `Env`, and no other code outside the image runs.
use crate::decode::decode;
#[cfg(verus_keep_ghost)]
use crate::decode::{dec, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::sys::{sys_args, sys_post, sys_pre, sys_ret};
use crate::grp_alu::*;
use crate::grp_arith::*;
use crate::grp_atomic::*;
use crate::grp_ctl::*;
use crate::grp_flag::*;
use crate::grp_mov::*;
use crate::grp_shift::*;
use crate::grp_sse::*;
use crate::grp_str::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::{data_operands, doit};
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
use crate::state::{Leak, MState};
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// What stays fixed during a run: the FS base and the executable addresses.
pub struct Ctx { pub fs: u64, pub code: Set<u64> }

/// The environment: the state in which system call number `k` of the run, made in state `s`, comes back.
pub struct Env { pub ans: spec_fn(nat, MState) -> MState }

/// The kernel keeps its register convention and the contract of every call that may be made (`sys`).
pub open spec fn env_ok(e: Env) -> bool {
    forall|k: nat, s: MState| sys_pre(s) ==> {
        let s2 = #[trigger] (e.ans)(k, s);
        state_ok(s2) && sys_ret(s, s2) && sys_post(s, s2)
    }
}

/// How many bytes from `a` on, up to `n`, can be fetched: mapped, executable and not writable. Refusing writable code
/// makes every fetched byte constant through the run.
pub open spec fn avail(ctx: Ctx, s: MState, a: u64, n: nat) -> nat
    decreases n,
{
    if n == 0 || !s.mem.dom().contains(a) || !ctx.code.contains(a) || s.wr.contains(a) { 0 } else {
        1 + avail(ctx, s, wrap(a + 1), (n - 1) as nat)
    }
}

pub open spec fn window(ctx: Ctx, s: MState) -> Seq<u8> {
    Seq::new(avail(ctx, s, s.rip, MAX_LEN as nat), |k: int| s.mem[wrap(s.rip + k)])
}

pub open spec fn exec_instr(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Alu { .. } => exec_alu(fs, i, s),
        Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } => exec_mov(fs, i, s),
        Instr::Push { .. } | Instr::Pop { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret
            | Instr::Ud2 | Instr::Nop | Instr::Setdoitm | Instr::Rddoitm { .. } | Instr::Syscall => exec_ctl(fs, i, s),
        Instr::Sh { .. } | Instr::Shd { .. } => exec_shift(fs, i, s),
        Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. } | Instr::Conv { .. } | Instr::Cwd { .. } => exec_arith(fs, i, s),
        Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Scan { .. } => exec_flag(fs, i, s),
        Instr::Sse { .. } => exec_sse(fs, i, s),
        Instr::RepMovs { .. } | Instr::RepStos { .. } | Instr::Cld | Instr::Std => exec_str(fs, i, s),
        Instr::Atomic { .. } => exec_atomic(fs, i, s),
    }
}

pub open spec fn at_rip(s: MState, rip: u64) -> MState { MState { rip, ..s } }

/// `i`, `l` bytes long, executed at `s.rip`: `Pc`, the variable-time operands of a non-DOIT form, the accesses.
pub open spec fn step_instr(fs: u64, i: Instr, l: nat, s: MState) -> Option<(MState, Seq<Leak>)> {
    let s1 = at_rip(s, wrap(s.rip + l));
    match exec_instr(fs, i, s1) {
        Some((s2, ev)) => Some((s2, seq![Leak::Pc(s.rip)] + (if doit(i) { seq![] } else { seq![Leak::Vt(data_operands(i, s1))] }) + ev)),
        None => None,
    }
}

/// `None` is a fault: undecodable or unfetchable bytes, an access outside the mapped or writable set, #DE, #UD, #GP, an
/// undefined value read, or a SYSCALL, which `run` handles.
pub open spec fn step(ctx: Ctx, s: MState) -> Option<(MState, Seq<Leak>)> {
    match dec(window(ctx, s), s.rip) { Some((i, l)) => step_instr(ctx.fs, i, l, s), None => None }
}

pub enum End { Running(MState), Returned(MState), Faulted }

/// `calls` are the system calls made, each as the states before and after it.
pub struct RunOut { pub trace: Seq<Leak>, pub calls: Seq<(MState, MState)>, pub end: End }

/// At most `n` steps from `s`, `k` system calls already made: `Returned` once `rip == ret` with `rsp == rsp0 + 8`
/// modulo 2^64, as RET computes it (`abi::sysv_ret`): the state after the entry's own RET. A system call leaks its address, number and arguments.
pub open spec fn run(ctx: Ctx, e: Env, s: MState, ret: u64, rsp0: u64, k: nat, n: nat) -> RunOut
    decreases n,
{
    if s.rip == ret && s.gpr[4] == wrap(rsp0 + 8) {
        RunOut { trace: seq![], calls: seq![], end: End::Returned(s) }
    } else if n == 0 {
        RunOut { trace: seq![], calls: seq![], end: End::Running(s) }
    } else {
        match dec(window(ctx, s), s.rip) {
            Some((Instr::Syscall, l)) => {
                let s1 = at_rip(s, wrap(s.rip + l));
                if sys_pre(s1) {
                    let s2 = (e.ans)(k, s1);
                    let r = run(ctx, e, s2, ret, rsp0, k + 1, (n - 1) as nat);
                    RunOut { trace: seq![Leak::Pc(s.rip), Leak::Vt(sys_args(s1))] + r.trace, calls: seq![(s1, s2)] + r.calls, end: r.end }
                } else {
                    RunOut { trace: seq![], calls: seq![], end: End::Faulted }
                }
            },
            _ => match step(ctx, s) {
                Some((s2, ev)) => {
                    let r = run(ctx, e, s2, ret, rsp0, k, (n - 1) as nat);
                    RunOut { trace: ev + r.trace, calls: r.calls, end: r.end }
                },
                None => RunOut { trace: seq![], calls: seq![], end: End::Faulted },
            },
        }
    }
}

/// `exec_instr` on a concrete state, over the groups' exec contracts.
pub fn exec_instr_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_instr(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_ctl);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(exec_str);
    hide(exec_atomic);
    match i {
        Instr::Alu { .. } => exec_alu_x(fs, i, s),
        Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } => exec_mov_x(fs, i, s),
        Instr::Push { .. } | Instr::Pop { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret
            | Instr::Ud2 | Instr::Nop | Instr::Setdoitm | Instr::Rddoitm { .. } | Instr::Syscall => exec_ctl_x(fs, i, s),
        Instr::Sh { .. } | Instr::Shd { .. } => exec_shift_x(fs, i, s),
        Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. } | Instr::Conv { .. } | Instr::Cwd { .. } => exec_arith_x(fs, i, s),
        Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Scan { .. } => exec_flag_x(fs, i, s),
        Instr::Sse { .. } => exec_sse_x(fs, i, s),
        Instr::RepMovs { .. } | Instr::RepStos { .. } | Instr::Cld | Instr::Std => exec_str_x(fs, i, s),
        Instr::Atomic { .. } => exec_atomic_x(fs, i, s),
    }
}

/// Decodes `code`, the bytes at `s.rip`, and executes the instruction: the model's side of the differential test. The
/// CPU's side is the same bytes run natively.
pub fn step_x(fs: u64, code: &[u8], s: &mut XState) -> (r: bool)
    requires
        old(s).wf(),
        code@.len() <= 15,
    ensures
        final(s).wf(),
        r ==> (dec(code@, old(s).rip) matches Some((i, l)) && (step_instr(fs, i, l, old(s)@) matches Some((s2, _)) && final(s)@ == s2)),
{
    hide(dec);
    hide(exec_instr);
    match decode(code, s.rip) {
        Some((i, l)) => {
            let ghost s0 = s@;
            s.rip = s.rip.wrapping_add(l as u64);
            proof { assert(s@ == at_rip(s0, wrap(s0.rip + l))); }
            exec_instr_x(fs, &i, s)
        },
        None => false,
    }
}

} // verus!
