//! `rep movs` / `rep stos` semantics (docs/design/ct-asm.md §5.3, CTASM-R18, plan Task A7d): `sem::exec_str`, one
//! step over `rcx` elements, forward only. DF is clear: the SysV ABI requires it at every call and the subset has no
//! STD, so no step sets it. Element-wise forward copy (SDM Vol. 2 MOVS, REP): an overlapping destination sees the
//! earlier elements it wrote. Leaks are the ranges, `Rd(rsi, rcx*size)` then `Wr(rdi, rcx*size)`; a zero count
//! touches nothing.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `k` elements of `eb` bytes copied forward from `si` to `di`, each read after the previous write.
pub open spec fn copy_fwd(m: Map<u64, u8>, si: u64, di: u64, k: nat, eb: nat) -> Map<u64, u8>
    decreases k,
{
    if k == 0 { m } else {
        copy_fwd(put_bytes(m, di, eb, le_bytes(m, si, eb)), wrap(si as int + eb as int), wrap(di as int + eb as int), (k - 1) as nat, eb)
    }
}

/// `k` elements of `eb` bytes of `v` stored forward from `di`.
pub open spec fn fill_fwd(m: Map<u64, u8>, di: u64, k: nat, eb: nat, v: nat) -> Map<u64, u8>
    decreases k,
{
    if k == 0 { m } else { fill_fwd(put_bytes(m, di, eb, v), wrap(di as int + eb as int), (k - 1) as nat, eb, v) }
}

pub open spec fn exec_str(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::RepMovs { w } => {
            let eb = width_bytes(w);
            let k = s.gpr[1] as nat;
            let n = k * eb;
            let si = s.gpr[6];
            let di = s.gpr[7];
            if w == Width::W16 {
                None
            } else if k == 0 {
                Some((s, seq![]))
            } else if mapped(s, si, n) && writable(s, di, n) {
                Some((MState { rip: s.rip,
                    gpr: s.gpr.update(6, wrap(si as int + n as int)).update(7, wrap(di as int + n as int)).update(1, 0),
                    xmm: s.xmm, flags: s.flags, mem: copy_fwd(s.mem, si, di, k, eb), wr: s.wr },
                    seq![Leak::Rd(si, n), Leak::Wr(di, n)]))
            } else {
                None
            }
        },
        Instr::RepStos { w } => {
            let eb = width_bytes(w);
            let k = s.gpr[1] as nat;
            let n = k * eb;
            let di = s.gpr[7];
            if w == Width::W16 {
                None
            } else if k == 0 {
                Some((s, seq![]))
            } else if writable(s, di, n) {
                Some((MState { rip: s.rip, gpr: s.gpr.update(7, wrap(di as int + n as int)).update(1, 0),
                    xmm: s.xmm, flags: s.flags, mem: fill_fwd(s.mem, di, k, eb, s.gpr[0] as nat % wmod(w)), wr: s.wr },
                    seq![Leak::Wr(di, n)]))
            } else {
                None
            }
        },
        _ => None,
    }
}

// ---- witnesses (plan Task A7c/A7d Step 1; no `requires`) ----

/// `rep movsb` with rcx = 3: `Rd` and `Wr` of 3 bytes, and rcx = 0 after.
proof fn witness_rep(ctx: Ctx, s: MState)
    ensures
        s.gpr.len() == 16 && s.gpr[1] == 3 && mapped(s, s.gpr[6], 3) && writable(s, s.gpr[7], 3) ==>
            match exec_str(ctx, Instr::RepMovs { w: Width::W1 }, s) {
                Some((s2, lk)) => lk == seq![Leak::Rd(s.gpr[6], 3), Leak::Wr(s.gpr[7], 3)] && s2.gpr[1] == 0,
                None => false,
            },
{
}

} // verus!
