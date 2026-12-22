//! Running fixed code through `step::run`: the fetch of an instruction of a routine whose bytes are known, one step, runs
//! put end to end, and the effect and trace of each instruction form that the byte routines use. Proofs only.
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::*;
#[cfg(verus_keep_ghost)]
use crate::grp_mov::*;
#[cfg(verus_keep_ghost)]
use crate::grp_sse::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::state::*;
use crate::step::*;
use vstd::prelude::*;

verus! {

/// What stays fixed while a routine runs: the context, the run's end (`run` stops at `ret` with `rsp == rsp0 + 8`), `rsp`
/// inside the routine, its address and its bytes. For a routine that is run on its own `sp` is `rsp0`.
pub struct Fix { pub ctx: Ctx, pub e: Env, pub ret: u64, pub rsp0: u64, pub sp: u64, pub at: u64, pub bs: Seq<u8> }

/// The run does not end inside the routine: by `rsp`, or since the end is not the address of an instruction of it.
pub open spec fn away(z: Fix) -> bool { z.sp != wrap(z.rsp0 + 8) || z.ret > z.at + z.bs.len() - 15 || z.ret < z.at }

pub open spec fn pc(z: Fix, o: int) -> u64 { (z.at + o) as u64 }

/// The routine's bytes are at `z.at`, executable, not writable.
pub open spec fn code_in(z: Fix, m: Map<u64, u8>, wr: Set<u64>) -> bool {
    &&& z.at + z.bs.len() <= u64::MAX
    &&& forall|o: int| 0 <= o < z.bs.len() ==> {
        let a = #[trigger] pc(z, o);
        m.dom().contains(a) && z.ctx.code.contains(a) && !wr.contains(a) && m[a] == z.bs[o]
    }
}

/// `s` is inside the routine: whole, the code in place, `rsp` as at entry.
pub open spec fn inside(z: Fix, s: MState) -> bool { state_ok(s) && code_in(z, s.mem, s.wr) && s.gpr[4] == z.sp && away(z) }

/// `m` steps from `s`, none of them a system call or the return, lead to `s2` with trace `tr`.
#[verifier::opaque]
pub open spec fn goes(z: Fix, s: MState, s2: MState, tr: Seq<Leak>, m: nat) -> bool {
    forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + m) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k, n);
        RunOut { trace: tr + r.trace, calls: r.calls, end: r.end }
    }
}

pub proof fn lemma_goes_refl(z: Fix, s: MState)
    ensures goes(z, s, s, seq![], 0),
{
    reveal(goes);
    assert forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + 0) == {
        let r = run(z.ctx, z.e, s, z.ret, z.rsp0, k, n);
        RunOut { trace: seq![] + r.trace, calls: r.calls, end: r.end }
    } by {
        let r = run(z.ctx, z.e, s, z.ret, z.rsp0, k, n);
        assert(seq![] + r.trace =~= r.trace);
    }
}

pub proof fn lemma_goes_trans(z: Fix, a: MState, b: MState, c: MState, t1: Seq<Leak>, m1: nat, t2: Seq<Leak>, m2: nat)
    requires goes(z, a, b, t1, m1), goes(z, b, c, t2, m2),
    ensures goes(z, a, c, t1 + t2, m1 + m2),
{
    hide(run);
    reveal(goes);
    assert forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, a, z.ret, z.rsp0, k, n + (m1 + m2)) == {
        let r = run(z.ctx, z.e, c, z.ret, z.rsp0, k, n);
        RunOut { trace: (t1 + t2) + r.trace, calls: r.calls, end: r.end }
    } by {
        let r = run(z.ctx, z.e, c, z.ret, z.rsp0, k, n);
        let q = run(z.ctx, z.e, b, z.ret, z.rsp0, k, n + m2);
        assert(q == RunOut { trace: t2 + r.trace, calls: r.calls, end: r.end });
        assert(run(z.ctx, z.e, a, z.ret, z.rsp0, k, (n + m2) + m1) == RunOut { trace: t1 + q.trace, calls: q.calls, end: q.end });
        assert((n + m2) + m1 == n + (m1 + m2));
        assert(t1 + (t2 + r.trace) =~= (t1 + t2) + r.trace);
    }
}

/// `goes` whichever return the run stops at, if that is not in the routine: what a routine does is the same for every caller of its caller.
#[verifier::opaque]
pub open spec fn goesa(z: Fix, s: MState, s2: MState, tr: Seq<Leak>, m: nat) -> bool {
    forall|ret: u64, sp: u64| #[trigger] away(Fix { ret, rsp0: sp, ..z }) ==> goes(Fix { ret, rsp0: sp, ..z }, s, s2, tr, m)
}

pub proof fn lemma_goesa_at(z: Fix, s: MState, s2: MState, tr: Seq<Leak>, m: nat, ret: u64, sp: u64)
    requires goesa(z, s, s2, tr, m), away(Fix { ret, rsp0: sp, ..z }),
    ensures goes(Fix { ret, rsp0: sp, ..z }, s, s2, tr, m),
{
    reveal(goesa);
}

pub proof fn lemma_goesa_goes(z: Fix, s: MState, s2: MState, tr: Seq<Leak>, m: nat)
    requires goesa(z, s, s2, tr, m), away(z),
    ensures goes(z, s, s2, tr, m),
{
    assert(Fix { ret: z.ret, rsp0: z.rsp0, ..z } == z);
    lemma_goesa_at(z, s, s2, tr, m, z.ret, z.rsp0);
}

pub proof fn lemma_goesa_refl(z: Fix, s: MState)
    ensures goesa(z, s, s, seq![], 0),
{
    reveal(goesa);
    assert forall|ret: u64, sp: u64| #[trigger] away(Fix { ret, rsp0: sp, ..z }) implies goes(Fix { ret, rsp0: sp, ..z }, s, s, seq![], 0) by { lemma_goes_refl(Fix { ret, rsp0: sp, ..z }, s); }
}

pub proof fn lemma_goesa_trans(z: Fix, a: MState, b: MState, c: MState, t1: Seq<Leak>, m1: nat, t2: Seq<Leak>, m2: nat)
    requires goesa(z, a, b, t1, m1), goesa(z, b, c, t2, m2),
    ensures goesa(z, a, c, t1 + t2, m1 + m2),
{
    reveal(goesa);
    assert forall|ret: u64, sp: u64| #[trigger] away(Fix { ret, rsp0: sp, ..z }) implies goes(Fix { ret, rsp0: sp, ..z }, a, c, t1 + t2, m1 + m2) by {
        lemma_goes_trans(Fix { ret, rsp0: sp, ..z }, a, b, c, t1, m1, t2, m2);
    }
}

proof fn lemma_avail(z: Fix, s: MState, o: int, n: nat)
    requires code_in(z, s.mem, s.wr), 0 <= o, o + n <= z.bs.len(),
    ensures avail(z.ctx, s, pc(z, o), n) == n,
    decreases n,
{
    if n > 0 {
        lemma_avail(z, s, o + 1, (n - 1) as nat);
        assert(wrap(pc(z, o) + 1) == pc(z, o + 1));
    }
}

pub proof fn lemma_fetch(z: Fix, s: MState, o: int)
    requires code_in(z, s.mem, s.wr), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o),
    ensures window(z.ctx, s) == at15(z.bs, o),
{
    lemma_avail(z, s, o, 15);
    assert forall|k: int| 0 <= k < 15 implies s.mem[#[trigger] wrap(s.rip + k)] == z.bs[o + k] by {
        assert(wrap(s.rip + k) == pc(z, o + k));
    }
    assert(window(z.ctx, s) =~= at15(z.bs, o));
}

/// One step: the instruction at offset `o`, decoded by `*_dec`, with the effect one of the `f_*` below gives.
#[verifier::spinoff_prover]
pub proof fn lemma_one(z: Fix, s: MState, o: int, i0: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        inside(z, s), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o),
        dec0(at15(z.bs, o)) == Some((i0, l)), 1 <= l <= 15,
        !(i0 is Syscall),
        step_instr(z.ctx.fs, abs_target(i0, pc(z, o + l)), l, s) == Some((s2, ev)),
    ensures goes(z, s, s2, ev, 1),
{
    hide(step_instr);
    hide(dec_fam);
    hide(crate::prim::prefixes);
    lemma_fetch(z, s, o);
    let i = abs_target(i0, pc(z, o + l));
    assert(dec(window(z.ctx, s), s.rip) == Some((i, l)));
    assert(!(i is Syscall));
    assert(step(z.ctx, s) == Some((s2, ev)));
    reveal(goes);
    assert forall|k: nat, n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + 1) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k, n);
        RunOut { trace: ev + r.trace, calls: r.calls, end: r.end }
    } by {
        assert(!(s.rip == z.ret && s.gpr[4] == wrap(z.rsp0 + 8)));
        assert((n + 1 - 1) as nat == n);
    }
}

/// `lemma_one`, whichever return the run stops at.
pub proof fn lemma_one_a(z: Fix, s: MState, o: int, i0: Instr, l: nat, s2: MState, ev: Seq<Leak>)
    requires
        inside(z, s), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o),
        dec0(at15(z.bs, o)) == Some((i0, l)), 1 <= l <= 15,
        !(i0 is Syscall),
        step_instr(z.ctx.fs, abs_target(i0, pc(z, o + l)), l, s) == Some((s2, ev)),
    ensures goesa(z, s, s2, ev, 1),
{
    hide(step_instr);
    hide(dec0);
    hide(code_in);
    reveal(goesa);
    assert forall|ret: u64, sp: u64| #[trigger] away(Fix { ret, rsp0: sp, ..z }) implies goes(Fix { ret, rsp0: sp, ..z }, s, s2, ev, 1) by {
        let y = Fix { ret, rsp0: sp, ..z };
        assert(code_in(y, s.mem, s.wr)) by { reveal(code_in); assert forall|o: int| 0 <= o < y.bs.len() implies ({ let a = #[trigger] pc(y, o); s.mem.dom().contains(a) && y.ctx.code.contains(a) && !s.wr.contains(a) && s.mem[a] == y.bs[o] }) by { assert(pc(y, o) == pc(z, o)); } }
        lemma_one(y, s, o, i0, l, s2, ev);
    }
}

// ---- the instruction forms ----

/// `s` after an instruction of `l` bytes that writes GPR `r` and the flags.
pub open spec fn put_r(s: MState, l: nat, r: Gpr, v: u64, f: Flags) -> MState {
    MState { rip: wrap(s.rip + l), gpr: s.gpr.update(gpr_index(r) as int, v), flags: f, ..s }
}

pub open spec fn go_to(s: MState, a: u64) -> MState { MState { rip: a, ..s } }

pub open spec fn gv(s: MState, r: Gpr) -> u64 { s.gpr[gpr_index(r) as int] }

pub open spec fn pc1(s: MState) -> Seq<Leak> { seq![Leak::Pc(s.rip)] }

/// The group of each form used here, and whether it is on Intel's list.
#[verifier::spinoff_prover]
pub proof fn lemma_disp(fs: u64, i: Instr, s: MState)
    ensures
        i is Mov || i is Movx ==> exec_instr(fs, i, s) == exec_mov(fs, i, s) && doit(i),
        i is Alu ==> exec_instr(fs, i, s) == exec_alu(fs, i, s) && doit(i),
        i is Setcc ==> exec_instr(fs, i, s) == exec_flag(fs, i, s) && doit(i),
        i is Jcc || i is Jmp || i is Ret || i is Call ==> exec_instr(fs, i, s) == exec_ctl(fs, i, s) && !doit(i),
        i is Scan ==> exec_instr(fs, i, s) == exec_flag(fs, i, s) && !doit(i),
        i is Sh ==> exec_instr(fs, i, s) == crate::grp_shift::exec_shift(fs, i, s),
        i is Sse ==> exec_instr(fs, i, s) == exec_sse(fs, i, s),
        i matches Instr::Sse { op, .. } ==> op is Movups ==> doit(i),
{
    hide(exec_mov);
    hide(exec_alu);
    hide(exec_flag);
    hide(exec_ctl);
    hide(exec_sse);
    hide(crate::grp_shift::exec_shift);
    hide(crate::grp_arith::exec_arith);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
}

/// A form off the list: `Pc`, its data operands `d`, then the group's events.
#[verifier::spinoff_prover]
pub proof fn lemma_vt(fs: u64, i: Instr, l: nat, s: MState, s2: MState, d: Seq<u64>, ev: Seq<Leak>)
    requires
        !doit(i), exec_instr(fs, i, at_rip(s, wrap(s.rip + l))) == Some((s2, ev)),
        data_operands(i, at_rip(s, wrap(s.rip + l))) == d,
    ensures step_instr(fs, i, l, s) == Some((s2, pc1(s) + seq![Leak::Vt(d)] + ev)),
{
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
}

/// A form on Intel's list: `Pc`, then the group's events.
#[verifier::spinoff_prover]
pub proof fn lemma_doit(fs: u64, i: Instr, l: nat, s: MState, s2: MState, ev: Seq<Leak>)
    requires doit(i), exec_instr(fs, i, at_rip(s, wrap(s.rip + l))) == Some((s2, ev)),
    ensures step_instr(fs, i, l, s) == Some((s2, pc1(s) + ev)),
{
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    let x: Seq<Leak> = seq![];
    assert(pc1(s) + x =~= pc1(s));
}

/// The same without events.
#[verifier::spinoff_prover]
pub proof fn lemma_doit0(fs: u64, i: Instr, l: nat, s: MState, s2: MState, ev: Seq<Leak>)
    requires doit(i), exec_instr(fs, i, at_rip(s, wrap(s.rip + l))) == Some((s2, ev)), ev.len() == 0,
    ensures step_instr(fs, i, l, s) == Some((s2, pc1(s))),
{
    hide(step_instr);
    hide(exec_instr);
    lemma_doit(fs, i, l, s, s2, ev);
    assert(pc1(s) + ev =~= pc1(s));
}

/// A 64-bit register or non-negative immediate operand, read and written.
#[verifier::spinoff_prover]
pub proof fn lemma_opnds(s: MState, r: Gpr, v: u64, o: Opnd, next: u64)
    requires o is Reg || (o matches Opnd::Imm(k) && 0 <= k),
    ensures
        read_opnd(s, o, Width::W8, next) == Some((src_val(s, o), Seq::<Leak>::empty())),
        write_opnd(s, rg(r), Width::W8, v, next) == Some((MState { gpr: s.gpr.update(gpr_index(r) as int, v), ..s }, Seq::<Leak>::empty())),
{
    hide(gpr_index);
}

pub open spec fn src_val(s: MState, o: Opnd) -> u64 {
    match o { Opnd::Reg(q) => gv(s, q), Opnd::Imm(k) => k as u64, _ => 0 }
}

/// MOV r64, r64 and MOV r64, imm.
#[verifier::spinoff_prover]
pub proof fn f_mov(fs: u64, s: MState, r: Gpr, o: Opnd, l: nat)
    requires state_ok(s), o is Reg || (o matches Opnd::Imm(k) && 0 <= k),
    ensures step_instr(fs, Instr::Mov { w: Width::W8, dst: rg(r), src: o }, l, s) == Some((put_r(s, l, r, src_val(s, o), s.flags), pc1(s))),
{
    hide(gpr_index);
    hide(step_instr);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Mov { w: Width::W8, dst: rg(r), src: o };
    let s1 = at_rip(s, wrap(s.rip + l));
    lemma_opnds(s1, r, src_val(s, o), o, s1.rip);
    let e = Seq::<Leak>::empty();
    assert(exec_mov(fs, i, s1) == Some((put_r(s, l, r, src_val(s, o), s.flags), e + e)));
    lemma_disp(fs, i, s1);
    lemma_doit0(fs, i, l, s, put_r(s, l, r, src_val(s, o), s.flags), e + e);
}

/// The 64-bit ALU forms with a register destination and a register or non-negative immediate source.
#[verifier::spinoff_prover]
pub proof fn f_alu(fs: u64, s: MState, op: Alu, r: Gpr, o: Opnd, l: nat)
    requires
        state_ok(s), o is Reg || (o matches Opnd::Imm(k) && 0 <= k),
        op is Add || op is Sub || op is Cmp || op is Test || op is Or || op is Xor || op is And,
    ensures ({
        let (a, b) = (gv(s, r), src_val(s, o));
        let v = alu_val(op, Width::W8, a, b, false);
        let f = alu_flags(op, Width::W8, a, b, false, v);
        step_instr(fs, alu(op, rg(r), o), l, s) == Some((put_r(s, l, r, if op is Cmp || op is Test { a } else { v }, f), pc1(s)))
    }),
{
    hide(gpr_index);
    hide(alu_val);
    hide(alu_flags);
    hide(step_instr);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    let i = alu(op, rg(r), o);
    let s1 = at_rip(s, wrap(s.rip + l));
    let (a, b) = (gv(s, r), src_val(s, o));
    let v = alu_val(op, Width::W8, a, b, false);
    let f = alu_flags(op, Width::W8, a, b, false, v);
    let e = Seq::<Leak>::empty();
    lemma_opnds(s1, r, v, o, s1.rip);
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    if op is Cmp || op is Test {
        assert(s.gpr.update(gpr_index(r) as int, a) =~= s.gpr);
        assert(exec_alu(fs, i, s1) == Some((put_r(s, l, r, a, f), e + e)));
        lemma_disp(fs, i, s1);
        lemma_doit0(fs, i, l, s, put_r(s, l, r, a, f), e + e);
    } else {
        assert(exec_alu(fs, i, s1) == Some((put_r(s, l, r, v, f), e + e + e)));
        lemma_disp(fs, i, s1);
        lemma_doit0(fs, i, l, s, put_r(s, l, r, v, f), e + e + e);
    }
}

/// What the results and flags above are, for the operations and conditions used.
#[verifier::spinoff_prover]
pub proof fn f_vals(a: u64, b: u64)
    ensures
        alu_val(Alu::Add, Width::W8, a, b, false) == wrap(a + b),
        alu_val(Alu::Sub, Width::W8, a, b, false) == wrap(a - b),
        alu_val(Alu::Or, Width::W8, a, b, false) == a | b,
        alu_val(Alu::Xor, Width::W8, a, b, false) == a ^ b,
        alu_val(Alu::And, Width::W8, a, b, false) == a & b,
{
}

#[verifier::spinoff_prover]
pub proof fn f_cmp(a: u64, b: u64)
    ensures cond(Cond::B, alu_flags(Alu::Cmp, Width::W8, a, b, false, alu_val(Alu::Cmp, Width::W8, a, b, false))) == Some(a < b),
{
    hide(alu_val);
    hide(sx);
    hide(flags_res);
    let f = flags_sub(Width::W8, a, b, false);
    assert(wmod(Width::W8) == 0x1_0000_0000_0000_0000);
    assert(a as nat % 0x1_0000_0000_0000_0000 == a && b as nat % 0x1_0000_0000_0000_0000 == b);
    assert(f.cf == Some(a < b)) by { reveal(flags_res); }
}

#[verifier::spinoff_prover]
pub proof fn f_test(a: u64)
    ensures
        cond(Cond::E, alu_flags(Alu::Test, Width::W8, a, a, false, alu_val(Alu::Test, Width::W8, a, a, false))) == Some(a == 0),
        cond(Cond::Ne, alu_flags(Alu::Test, Width::W8, a, a, false, alu_val(Alu::Test, Width::W8, a, a, false))) == Some(a != 0),
{
    hide(pf_of);
    hide(msb);
    assert(a & a == a) by (bit_vector);
    assert(alu_val(Alu::Test, Width::W8, a, a, false) == a);
}

#[verifier::spinoff_prover]
pub proof fn f_jcc(fs: u64, s: MState, c: Cond, t: u64, l: nat, b: bool)
    requires state_ok(s), cond(c, s.flags) == Some(b),
    ensures step_instr(fs, Instr::Jcc { c, t }, l, s)
        == Some((go_to(s, if b { t } else { wrap(s.rip + l) }), pc1(s) + seq![Leak::Vt(seq![if b { 1u64 } else { 0 }])])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(cond);
    let i = Instr::Jcc { c, t };
    let s1 = at_rip(s, wrap(s.rip + l));
    let s2 = go_to(s, if b { t } else { wrap(s.rip + l) });
    let e = Seq::<Leak>::empty();
    let d = seq![if b { 1u64 } else { 0 }];
    assert(s.gpr.update(4, s.gpr[4]) =~= s.gpr);
    assert(exec_ctl(fs, i, s1) == Some((s2, e)));
    lemma_disp(fs, i, s1);
    lemma_vt(fs, i, l, s, s2, d, e);
    assert(pc1(s) + seq![Leak::Vt(d)] + e =~= pc1(s) + seq![Leak::Vt(d)]);
}

#[verifier::spinoff_prover]
pub proof fn f_jmp(fs: u64, s: MState, t: u64, l: nat)
    requires state_ok(s),
    ensures step_instr(fs, Instr::Jmp { t: Target::Direct(t) }, l, s) == Some((go_to(s, t), pc1(s) + seq![Leak::Vt(seq![])])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Jmp { t: Target::Direct(t) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    let d = Seq::<u64>::empty();
    assert(s.gpr.update(4, s.gpr[4]) =~= s.gpr);
    assert(exec_ctl(fs, i, s1) == Some((go_to(s, t), e)));
    lemma_disp(fs, i, s1);
    lemma_vt(fs, i, l, s, go_to(s, t), d, e);
    assert(pc1(s) + seq![Leak::Vt(d)] + e =~= pc1(s) + seq![Leak::Vt(d)]);
}

pub open spec fn after_ret(s: MState) -> MState {
    MState { rip: le_bytes(s.mem, s.gpr[4], 8) as u64, gpr: s.gpr.update(4, wrap(s.gpr[4] + 8)), ..s }
}

#[verifier::spinoff_prover]
pub proof fn f_ret(fs: u64, s: MState, l: nat)
    requires state_ok(s), mapped(s, s.gpr[4], 8),
    ensures step_instr(fs, Instr::Ret, l, s) == Some((after_ret(s), pc1(s) + seq![Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(le_bytes);
    hide(wrap);
    hide(mapped);
    let i = Instr::Ret;
    let s1 = at_rip(s, wrap(s.rip + l));
    let v = wrap(s.gpr[4] + 8);
    let ev = seq![Leak::Rd(s.gpr[4], 8)];
    let d = Seq::<u64>::empty();
    assert(s.gpr.update(4, v).update(4, v) =~= s.gpr.update(4, v));
    assert(mapped(s1, s1.gpr[4], 8)) by { reveal(mapped); }
    assert(exec_ctl(fs, i, s1) == Some((after_ret(s), ev)));
    lemma_disp(fs, i, s1);
    lemma_vt(fs, i, l, s, after_ret(s), d, ev);
    assert(pc1(s) + seq![Leak::Vt(d)] + ev =~= pc1(s) + seq![Leak::Vt(d), Leak::Rd(s.gpr[4], 8)]);
}

#[verifier::spinoff_prover]
pub proof fn lemma_ea(s: MState, r: Gpr, next: u64)
    ensures ea(s, Mem { base: Some(r), index: None, scale: 1, disp: 0, rip: false }, next) == gv(s, r),
{
}

pub open spec fn put_x(s: MState, l: nat, v: u128) -> MState { MState { rip: wrap(s.rip + l), xmm: s.xmm.update(0, v), ..s } }

pub open spec fn put_m(s: MState, l: nat, a: u64, n: nat, v: nat) -> MState {
    MState { rip: wrap(s.rip + l), mem: put_bytes(s.mem, a, n, v), ..s }
}

/// MOVUPS xmm0, [r].
#[verifier::spinoff_prover]
pub proof fn f_ld16(fs: u64, s: MState, r: Gpr, l: nat)
    requires state_ok(s), mapped(s, gv(s, r), 16),
    ensures step_instr(fs, ups(Opnd::Xmm(0), md(r)), l, s)
        == Some((put_x(s, l, le_bytes(s.mem, gv(s, r), 16) as u128), pc1(s) + seq![Leak::Rd(gv(s, r), 16)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(gpr_index);
    hide(le_bytes);
    hide(put_bytes);
    hide(mapped);
    hide(writable);
    hide(ea);
    hide(crate::grp_sse_val::sse_val);
    hide(crate::grp_sse_val::ps_val);
    let i = ups(Opnd::Xmm(0), md(r));
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, r);
    let ev = seq![Leak::Rd(a, 16)];
    let s2 = put_x(s, l, le_bytes(s.mem, a, 16) as u128);
    assert(mapped(s1, a, 16)) by { reveal(mapped); }
    assert(ea(s1, Mem { base: Some(r), index: None, scale: 1, disp: 0, rip: false }, s1.rip) == a) by { lemma_ea(s1, r, s1.rip); }
    assert(sse_src128(s1, md(r), false) == Some((le_bytes(s.mem, a, 16) as u128, ev)));
    assert(mov128(s1, Opnd::Xmm(0), md(r), false) == Some((s2, ev)));
    assert(exec_sse(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
}

/// MOVUPS [r], xmm0.
#[verifier::spinoff_prover]
pub proof fn f_st16(fs: u64, s: MState, r: Gpr, l: nat)
    requires state_ok(s), writable(s, gv(s, r), 16),
    ensures step_instr(fs, ups(md(r), Opnd::Xmm(0)), l, s)
        == Some((put_m(s, l, gv(s, r), 16, s.xmm[0] as nat), pc1(s) + seq![Leak::Wr(gv(s, r), 16)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(gpr_index);
    hide(le_bytes);
    hide(put_bytes);
    hide(mapped);
    hide(writable);
    hide(ea);
    hide(crate::grp_sse_val::sse_val);
    hide(crate::grp_sse_val::ps_val);
    let i = ups(md(r), Opnd::Xmm(0));
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, r);
    let ev = seq![Leak::Wr(a, 16)];
    let s2 = put_m(s, l, a, 16, s.xmm[0] as nat);
    assert(writable(s1, a, 16)) by { reveal(writable); }
    assert(ea(s1, Mem { base: Some(r), index: None, scale: 1, disp: 0, rip: false }, s1.rip) == a) by { lemma_ea(s1, r, s1.rip); }
    assert(write_mem(s1, a, 16, s.xmm[0] as nat) == Some(s2));
    assert(mov128(s1, md(r), Opnd::Xmm(0), false) == Some((s2, ev)));
    assert(exec_sse(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
}

/// MOV r64, [q].
#[verifier::spinoff_prover]
pub proof fn f_ld8(fs: u64, s: MState, r: Gpr, q: Gpr, l: nat)
    requires state_ok(s), mapped(s, gv(s, q), 8),
    ensures step_instr(fs, Instr::Mov { w: Width::W8, dst: rg(r), src: md(q) }, l, s)
        == Some((put_r(s, l, r, le_bytes(s.mem, gv(s, q), 8) as u64, s.flags), pc1(s) + seq![Leak::Rd(gv(s, q), 8)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(gpr_index);
    hide(le_bytes);
    hide(put_bytes);
    hide(mapped);
    hide(writable);
    hide(ea);
    hide(read_opnd);
    hide(write_opnd);
    let i = Instr::Mov { w: Width::W8, dst: rg(r), src: md(q) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, q);
    let v = le_bytes(s.mem, a, 8) as u64;
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Rd(a, 8)];
    let s2 = put_r(s, l, r, v, s.flags);
    assert(mapped(s1, a, 8)) by { reveal(mapped); }
    assert(ea(s1, Mem { base: Some(q), index: None, scale: 1, disp: 0, rip: false }, s1.rip) == a) by { lemma_ea(s1, q, s1.rip); }
    assert(read_opnd(s1, md(q), Width::W8, s1.rip) == Some((v, ev))) by { reveal(read_opnd); }
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    assert(ev + e =~= ev);
    assert(exec_mov(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
}

/// MOV [q], r64 (`w` 8) and MOV [q], r8 (`w` 1).
#[verifier::spinoff_prover]
pub proof fn f_st(fs: u64, s: MState, w: Width, q: Gpr, r: Gpr, l: nat)
    requires state_ok(s), w is W1 || w is W8, writable(s, gv(s, q), width_bytes(w)),
    ensures step_instr(fs, Instr::Mov { w, dst: md(q), src: rg(r) }, l, s)
        == Some((put_m(s, l, gv(s, q), width_bytes(w), gv(s, r) as nat % wmod(w)), pc1(s) + seq![Leak::Wr(gv(s, q), width_bytes(w))])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(gpr_index);
    hide(le_bytes);
    hide(put_bytes);
    hide(mapped);
    hide(writable);
    hide(ea);
    hide(read_opnd);
    hide(write_opnd);
    let i = Instr::Mov { w, dst: md(q), src: rg(r) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, q);
    let n = width_bytes(w);
    let v = (gv(s, r) as nat % wmod(w)) as u64;
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Wr(a, n)];
    let s2 = put_m(s, l, a, n, v as nat);
    assert(writable(s1, a, n)) by { reveal(writable); }
    assert(ea(s1, Mem { base: Some(q), index: None, scale: 1, disp: 0, rip: false }, s1.rip) == a) by { lemma_ea(s1, q, s1.rip); }
    assert(read_opnd(s1, rg(r), w, s1.rip) == Some((v, e))) by { reveal(read_opnd); }
    assert(write_opnd(s1, md(q), w, v, s1.rip) == Some((s2, ev))) by { reveal(write_opnd); }
    assert(e + ev =~= ev);
    assert(exec_mov(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
}

/// A 32-bit register write of a value below 2^32: the upper half is zeroed.
#[verifier::spinoff_prover]
pub proof fn lemma_w4(s: MState, r: Gpr, v: u64, next: u64)
    requires v < 0x1_0000_0000,
    ensures write_opnd(s, rg(r), Width::W4, v, next)
        == Some((MState { gpr: s.gpr.update(gpr_index(r) as int, v), ..s }, Seq::<Leak>::empty())),
{
    hide(gpr_index);
    assert(merge_gpr(s.gpr[gpr_index(r) as int], Width::W4, v) == v);
}

/// MOVZX r32, byte [q].
#[verifier::spinoff_prover]
pub proof fn f_ldb(fs: u64, s: MState, r: Gpr, q: Gpr, l: nat)
    requires state_ok(s), mapped(s, gv(s, q), 1),
    ensures step_instr(fs, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) }, l, s)
        == Some((put_r(s, l, r, s.mem[gv(s, q)] as u64, s.flags), pc1(s) + seq![Leak::Rd(gv(s, q), 1)])),
{
    hide(gpr_index);
    hide(step_instr);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, q);
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Rd(a, 1)];
    let v = s.mem[a] as u64;
    lemma_ea(s1, q, s1.rip);
    assert(le_bytes(s.mem, a, 1) == s.mem[a] as nat) by { reveal_with_fuel(le_bytes, 2); }
    assert(mapped(s1, a, 1));
    assert(read_opnd(s1, md(q), Width::W1, s1.rip) == Some((v, ev))) by { reveal(read_opnd); }
    lemma_w4(s1, r, v, s1.rip);
    assert(ev + e =~= ev);
    assert(exec_mov(fs, i, s1) == Some((put_r(s, l, r, v, s.flags), ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, put_r(s, l, r, v, s.flags), ev);
}

/// MOVZX r32, r8.
#[verifier::spinoff_prover]
pub proof fn f_zxb(fs: u64, s: MState, r: Gpr, q: Gpr, l: nat)
    requires state_ok(s),
    ensures step_instr(fs, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: rg(q) }, l, s)
        == Some((put_r(s, l, r, (gv(s, q) as nat % 0x100) as u64, s.flags), pc1(s))),
{
    hide(gpr_index);
    hide(step_instr);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: rg(q) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    let v = (gv(s, q) as nat % 0x100) as u64;
    assert(read_opnd(s1, rg(q), Width::W1, s1.rip) == Some((v, e))) by { reveal(read_opnd); }
    lemma_w4(s1, r, v, s1.rip);
    assert(exec_mov(fs, i, s1) == Some((put_r(s, l, r, v, s.flags), e + e)));
    lemma_disp(fs, i, s1);
    lemma_doit0(fs, i, l, s, put_r(s, l, r, v, s.flags), e + e);
}

/// XOR r64, [q].
#[verifier::spinoff_prover]
pub proof fn f_xorm(fs: u64, s: MState, r: Gpr, q: Gpr, l: nat)
    requires state_ok(s), mapped(s, gv(s, q), 8),
    ensures ({
        let v = gv(s, r) ^ (le_bytes(s.mem, gv(s, q), 8) as u64);
        step_instr(fs, alu(Alu::Xor, rg(r), md(q)), l, s)
            == Some((put_r(s, l, r, v, flags_logic(Width::W8, v)), pc1(s) + seq![Leak::Rd(gv(s, q), 8)]))
    }),
{
    hide(gpr_index);
    hide(step_instr);
    hide(flags_logic);
    hide(alu_val);
    hide(read_opnd);
    hide(write_opnd);
    hide(le_bytes);
    hide(exec_instr);
    hide(doit);
    let i = alu(Alu::Xor, rg(r), md(q));
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, q);
    let y = le_bytes(s.mem, a, 8) as u64;
    let v = gv(s, r) ^ y;
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Rd(a, 8)];
    lemma_ea(s1, q, s1.rip);
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    assert(mapped(s1, a, 8));
    assert(read_opnd(s1, md(q), Width::W8, s1.rip) == Some((y, ev))) by { reveal(read_opnd); }
    f_vals(gv(s, r), y);
    assert(e + ev + e =~= ev);
    assert(exec_alu(fs, i, s1) == Some((put_r(s, l, r, v, flags_logic(Width::W8, v)), ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, put_r(s, l, r, v, flags_logic(Width::W8, v)), ev);
}

/// XOR eax, eax.
#[verifier::spinoff_prover]
pub proof fn f_zero(fs: u64, s: MState, l: nat)
    requires state_ok(s),
    ensures step_instr(fs, Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, l, s)
        == Some((put_r(s, l, Gpr::Rax, 0, flags_logic(Width::W4, 0)), pc1(s))),
{
    hide(gpr_index);
    hide(step_instr);
    hide(flags_logic);
    hide(alu_val);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    let a = (gv(s, Gpr::Rax) as nat % 0x1_0000_0000) as u64;
    assert(read_opnd(s1, rg(Gpr::Rax), Width::W4, s1.rip) == Some((a, e))) by { reveal(read_opnd); }
    assert(alu_val(Alu::Xor, Width::W4, a, a, false) == 0) by {
        reveal(alu_val);
        assert(a ^ a == 0) by (bit_vector);
        assert((a ^ a) as nat % wmod(Width::W4) == 0);
    }
    lemma_w4(s1, Gpr::Rax, 0, s1.rip);
    let s2 = put_r(s, l, Gpr::Rax, 0, flags_logic(Width::W4, 0));
    assert(exec_alu(fs, i, s1) == Some((s2, e + e + e)));
    lemma_disp(fs, i, s1);
    lemma_doit0(fs, i, l, s, s2, e + e + e);
}

/// SETcc al.
#[verifier::spinoff_prover]
pub proof fn f_setcc(fs: u64, s: MState, c: Cond, l: nat, b: bool)
    requires state_ok(s), cond(c, s.flags) == Some(b),
    ensures step_instr(fs, Instr::Setcc { c, dst: rg(Gpr::Rax) }, l, s)
        == Some((put_r(s, l, Gpr::Rax, merge_gpr(s.gpr[0], Width::W1, if b { 1 } else { 0 }), s.flags), pc1(s))),
{
    hide(read_opnd);
    hide(read_mem);
    hide(write_mem);
    hide(bit_loc);
    hide(bit_new);
    hide(bt_flags);
    hide(low_bit);
    hide(high_bit);
    hide(scan_flags);
    hide(width_bytes);
    hide(wbits);
    hide(gpr_index);
    hide(step_instr);
    hide(cond);
    hide(merge_gpr);
    hide(exec_instr);
    hide(doit);
    let i = Instr::Setcc { c, dst: rg(Gpr::Rax) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    let v = merge_gpr(s.gpr[0], Width::W1, if b { 1 } else { 0 });
    assert(gpr_index(Gpr::Rax) == 0) by { reveal(gpr_index); }
    assert(write_opnd(s1, rg(Gpr::Rax), Width::W1, if b { 1 } else { 0 }, s1.rip)
        == Some((MState { gpr: s.gpr.update(0, v), ..s1 }, e)));
    let s2 = put_r(s, l, Gpr::Rax, v, s.flags);
    assert(exec_flag(fs, i, s1) == Some((s2, e)));
    lemma_disp(fs, i, s1);
    lemma_doit0(fs, i, l, s, s2, e);
}

// ---- several steps ----

/// One more step at the end of a run: `lemma_one` and `lemma_goes_trans`.
pub proof fn lemma_next(z: Fix, s0: MState, a: MState, tr: Seq<Leak>, m: nat, o: int, i0: Instr, l: nat, b: MState, ev: Seq<Leak>)
    requires
        goes(z, s0, a, tr, m), inside(z, a), 0 <= o, o + 15 <= z.bs.len(), a.rip == pc(z, o),
        dec0(at15(z.bs, o)) == Some((i0, l)), 1 <= l <= 15,
        !(i0 is Syscall),
        step_instr(z.ctx.fs, abs_target(i0, pc(z, o + l)), l, a) == Some((b, ev)),
    ensures goes(z, s0, b, tr + ev, m + 1),
{
    hide(step_instr);
    hide(dec0);
    lemma_one(z, a, o, i0, l, b, ev);
    lemma_goes_trans(z, s0, a, b, tr, m, ev, 1);
}

/// `rip` after an instruction that falls through, and a relative target `t` (two's complement) from there.
#[verifier::spinoff_prover]
pub proof fn lemma_rip(z: Fix, o: int, l: nat, t: u64, to: int)
    requires z.at + z.bs.len() <= u64::MAX, 0 <= o, o + l <= z.bs.len(), 0 <= to <= z.bs.len(), t == wrap(to - (o + l)),
    ensures
        wrap(pc(z, o) + l) == pc(z, o + l),
        ((pc(z, o + l) + t) % 0x1_0000_0000_0000_0000) as u64 == pc(z, to),
{
}

/// A store to writable bytes leaves the code, and everything outside `[a, a + n)`, as it was.
pub proof fn lemma_put_frame(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires a + n <= 0x1_0000_0000_0000_0000, forall|k: int| 0 <= k < n ==> m.dom().contains(#[trigger] wrap(a + k)),
    ensures
        put_bytes(m, a, n, v).dom() == m.dom(),
        forall|x: u64| !(a <= x < a + n) ==> #[trigger] put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        assert(wrap(a + 0) == a);
        assert(m1.dom() =~= m.dom());
        assert forall|k: int| 0 <= k < n - 1 implies m1.dom().contains(#[trigger] wrap(wrap(a + 1) + k)) by {
            assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1)));
        }
        lemma_put_frame(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
    }
}

pub proof fn lemma_code_store(z: Fix, s: MState, a: u64, n: nat, v: nat)
    requires code_in(z, s.mem, s.wr), a + n <= 0x1_0000_0000_0000_0000, mapped(s, a, n), writable(s, a, n),
    ensures code_in(z, put_bytes(s.mem, a, n, v), s.wr),
{
    lemma_put_frame(s.mem, a, n, v);
    let m2 = put_bytes(s.mem, a, n, v);
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let x = #[trigger] pc(z, o);
        m2.dom().contains(x) && z.ctx.code.contains(x) && !s.wr.contains(x) && m2[x] == z.bs[o]
    } by {
        let x = pc(z, o);
        if a <= x < a + n {
            assert(s.wr.contains(wrap(a + (x - a))));
        }
    }
}

/// A part of a mapped or writable range.
pub proof fn lemma_part(s: MState, a: u64, n: nat, i: nat, k: nat)
    requires i + k <= n, a + n <= 0x1_0000_0000_0000_0000,
    ensures
        mapped(s, a, n) ==> mapped(s, wrap(a + i), k),
        writable(s, a, n) ==> writable(s, wrap(a + i), k),
{
    assert forall|j: int| 0 <= j < k implies #[trigger] wrap(wrap(a + i) + j) == wrap(a + (i + j)) by {}
}

/// The little-endian value of bytes that are equal in two memories.
pub proof fn lemma_le_same(m: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat)
    requires forall|k: int| 0 <= k < n ==> m[#[trigger] wrap(a + k)] == m2[wrap(a + k)],
    ensures le_bytes(m, a, n) == le_bytes(m2, a, n),
    decreases n,
{
    if n > 0 {
        assert(wrap(a + 0) == a);
        assert forall|k: int| 0 <= k < n - 1 implies m[#[trigger] wrap(wrap(a + 1) + k)] == m2[wrap(wrap(a + 1) + k)] by {
            assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1)));
        }
        lemma_le_same(m, m2, wrap(a + 1), (n - 1) as nat);
    }
}

pub proof fn lemma_le_max(m: Map<u64, u8>, a: u64)
    ensures le_bytes(m, a, 8) <= u64::MAX, le_bytes(m, a, 16) <= u128::MAX,
{
    reveal_with_fuel(le_bytes, 17);
}

} // verus!
