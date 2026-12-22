//! exit_group(2) does not return, but the model lets a run go on past the call (`sys::sys_post`). A claim about the code
//! after such a SYSCALL is about code that never runs, so a faulting instruction must follow it: `stops`. Then every run
//! ends there (`over`). `check_exits` finds every SYSCALL in a piece of code, at every byte offset, and lists those
//! no UD2 follows. A listed one must be shown never to be made with rax = 231; until a checker of `eff` rows does that, the
//! gate compares the list with the one routine whose contract says so (`rt_sys6`).
#[cfg(verus_keep_ghost)]
use crate::{
    decode::{dec, dec_fam, fam, Fam}, grp_alu::dec_alu, grp_arith::dec_arith, grp_atomic::dec_atomic, grp_ctl::dec_ctl, grp_flag::dec_flag,
    grp_mov::dec_mov, grp_shift::dec_shift, grp_sse::dec_sse, grp_str::dec_str, isa::Instr, mem_code::at15, mem_run::{code_in, lemma_fetch, pc, Fix},
    prim::{no_pfx, prefixes, Pfx}, state::{state_ok, wrap, MState}, step::*, sys::*,
};
use vstd::prelude::*;

verus! {

/// The opcode bytes of a SYSCALL, `0F 05`, at `e`; prefixes may stand before them.
pub open spec fn sys_at(bs: Seq<u8>, e: int) -> bool { 0 <= e && e + 2 <= bs.len() && bs[e] == 0x0f && bs[e + 1] == 0x05 }

/// UD2 (`0F 0B`) follows the SYSCALL whose opcode is at `e`, and the code goes on for a whole fetch window from there.
pub open spec fn stops(bs: Seq<u8>, e: int) -> bool { sys_at(bs, e) && e + 17 <= bs.len() && bs[e + 2] == 0x0f && bs[e + 3] == 0x0b }

proof fn lemma_ud2(bs: Seq<u8>, at: u64)
    requires bs.len() == 15, bs[0] == 0x0f, bs[1] == 0x0b, at <= u64::MAX - 2,
    ensures dec(bs, at) == Some((Instr::Ud2, 2nat)),
{
    assert(prefixes(bs) == Some((no_pfx(), 0nat)));
    assert(fam(bs, no_pfx(), 0) is Ctl);
}

#[verifier::spinoff_prover]
proof fn lemma_no1(bs: Seq<u8>, p: Pfx, n: nat)
    ensures
        !(dec_alu(bs, p, n) matches Some((Instr::Syscall, _))), !(dec_shift(bs, p, n) matches Some((Instr::Syscall, _))),
        !(dec_arith(bs, p, n) matches Some((Instr::Syscall, _))), !(dec_flag(bs, p, n) matches Some((Instr::Syscall, _))),
{
}

#[verifier::spinoff_prover]
proof fn lemma_no2(bs: Seq<u8>, p: Pfx, n: nat)
    ensures
        !(dec_mov(bs, p, n) matches Some((Instr::Syscall, _))), !(dec_str(bs, p, n) matches Some((Instr::Syscall, _))),
        !(dec_atomic(bs, p, n) matches Some((Instr::Syscall, _))),
{
}

#[verifier::spinoff_prover]
proof fn lemma_no3(bs: Seq<u8>, p: Pfx, n: nat)
    ensures !(dec_sse(bs, p, n) matches Some((Instr::Syscall, _))),
{
}

#[verifier::spinoff_prover]
proof fn lemma_ctl(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_ctl(bs, p, n) matches Some((Instr::Syscall, l)) ==> l == n + 2 && sys_at(bs, n as int),
{
}

/// A SYSCALL ends in its opcode bytes.
proof fn lemma_sys_bytes(bs: Seq<u8>, at: u64)
    ensures dec(bs, at) matches Some((Instr::Syscall, l)) ==> 2 <= l <= 15 && sys_at(bs, l - 2),
{
    hide(prefixes);
    hide(fam);
    hide(dec_alu);
    hide(dec_shift);
    hide(dec_arith);
    hide(dec_flag);
    hide(dec_mov);
    hide(dec_str);
    hide(dec_atomic);
    hide(dec_sse);
    hide(dec_ctl);
    if let Some((p, n)) = prefixes(bs) {
        lemma_no1(bs, p, n);
        lemma_no2(bs, p, n);
        lemma_no3(bs, p, n);
        lemma_ctl(bs, p, n);
    }
}

/// **After exit_group, the run is over**: from a SYSCALL that UD2 follows, with 231 in rax, every run of two steps or more
/// makes that one system call and faults.
pub proof fn lemma_stops(z: Fix, s: MState, o: int, k: nat, n: nat)
    requires
        env_ok(z.e), state_ok(s), code_in(z, s.mem, s.wr), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o), s.gpr[0] == SYS_EXIT_GROUP, n >= 2,
        dec(window(z.ctx, s), s.rip) matches Some((Instr::Syscall, l)) && stops(z.bs, o + l - 2)
            // neither the call nor what follows it is where the entry returns to
            && z.ret != pc(z, o) && z.ret != pc(z, o + l),
    ensures ({
        let r = run(z.ctx, z.e, s, z.ret, z.rsp0, k, n);
        r.end is Faulted && r.calls.len() == 1 && r.calls[0].0.gpr[0] == SYS_EXIT_GROUP
    }),
{
    hide(dec);
    hide(step);
    let l = dec(window(z.ctx, s), s.rip)->Some_0.1;
    lemma_sys_bytes(window(z.ctx, s), s.rip);
    let s1 = at_rip(s, wrap(s.rip + l));
    assert(s1.rip == pc(z, o + l));
    let s2 = (z.e.ans)(k, s1);
    assert(sys_pre(s1));
    assert(sys_ret(s1, s2) && sys_post(s1, s2));
    assert(outputs(s1).len() == 0);
    assert(code_in(z, s2.mem, s2.wr)) by {
        assert forall|j: int| 0 <= j < z.bs.len() implies {
            let a = #[trigger] pc(z, j);
            s2.mem.dom().contains(a) && z.ctx.code.contains(a) && !s2.wr.contains(a) && s2.mem[a] == z.bs[j]
        } by {
            assert(!in_outputs(s1, pc(z, j)));
        }
    }
    lemma_fetch(z, s2, o + l as int);
    lemma_ud2(at15(z.bs, o + l), s2.rip);
    assert(step(z.ctx, s2) is None) by { reveal(step); }
    let r2 = run(z.ctx, z.e, s2, z.ret, z.rsp0, k + 1, (n - 1) as nat);
    assert(r2.end is Faulted && r2.calls =~= seq![]);
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, k, n).calls =~= seq![(s1, s2)]);
}

/// The SYSCALL whose opcode is at `e` ends every run in which it is an exit_group: the run makes that one call more and faults.
pub open spec fn over(bs: Seq<u8>, e: int) -> bool {
    forall|z: Fix, s: MState, o: int, k: nat, n: nat| #![trigger pc(z, o), run(z.ctx, z.e, s, z.ret, z.rsp0, k, n)]
        z.bs == bs && env_ok(z.e) && state_ok(s) && code_in(z, s.mem, s.wr) && 0 <= o && o + 15 <= bs.len() && s.rip == pc(z, o) && s.gpr[0] == SYS_EXIT_GROUP && n >= 2
            && (dec(window(z.ctx, s), s.rip) matches Some((Instr::Syscall, l)) && o + l - 2 == e && z.ret != pc(z, o) && z.ret != pc(z, o + l)) ==> {
                let r = run(z.ctx, z.e, s, z.ret, z.rsp0, k, n);
                r.end is Faulted && r.calls.len() == 1 && r.calls[0].0.gpr[0] == SYS_EXIT_GROUP
            }
}

proof fn lemma_over(bs: Seq<u8>, e: int)
    requires stops(bs, e),
    ensures over(bs, e),
{
    hide(dec);
    hide(run);
    hide(code_in);
    assert forall|z: Fix, s: MState, o: int, k: nat, n: nat| #![trigger pc(z, o), run(z.ctx, z.e, s, z.ret, z.rsp0, k, n)]
        z.bs == bs && env_ok(z.e) && state_ok(s) && code_in(z, s.mem, s.wr) && 0 <= o && o + 15 <= bs.len() && s.rip == pc(z, o) && s.gpr[0] == SYS_EXIT_GROUP && n >= 2
            && (dec(window(z.ctx, s), s.rip) matches Some((Instr::Syscall, l)) && o + l - 2 == e && z.ret != pc(z, o) && z.ret != pc(z, o + l)) implies {
                let r = run(z.ctx, z.e, s, z.ret, z.rsp0, k, n);
                r.end is Faulted && r.calls.len() == 1 && r.calls[0].0.gpr[0] == SYS_EXIT_GROUP
            } by { lemma_stops(z, s, o, k, n); }
}

/// **Every SYSCALL in `code`**, whatever offset execution enters at: an exit_group made there is the end, or its opcode's offset is in the list.
pub fn check_exits(code: &[u8]) -> (r: Vec<usize>)
    ensures forall|e: int| #[trigger] sys_at(code@, e) ==> over(code@, e) || r@.contains(e as usize),
{
    let mut r: Vec<usize> = Vec::new();
    let mut o: usize = 0;
    let n = code.len();
    while o < n && n - o >= 2
        invariant
            n == code@.len(), o <= n,
            forall|e: int| 0 <= e < o && #[trigger] sys_at(code@, e) ==> stops(code@, e) || r@.contains(e as usize),
        decreases n - o,
    {
        let ghost r0 = r@;
        if code[o] == 0x0f && code[o + 1] == 0x05 && !(n - o >= 17 && code[o + 2] == 0x0f && code[o + 3] == 0x0b) {
            r.push(o);
            proof {
                assert(r@[r0.len() as int] == o);
                assert forall|p: usize| r0.contains(p) implies r@.contains(p) by {
                    let i = choose|i: int| 0 <= i < r0.len() && r0[i] == p;
                    assert(r@[i] == p);
                }
            }
        }
        o += 1;
    }
    proof { assert forall|e: int| #[trigger] sys_at(code@, e) implies over(code@, e) || r@.contains(e as usize) by { if stops(code@, e) { lemma_over(code@, e); } } }
    r
}

} // verus!
