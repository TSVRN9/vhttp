//! The steps start-up and the system-call wrappers take besides (`mem_tr`, `rt_run`): MOV of an immediate, LEA of an
//! address in the image, CALL, the constant-time mode's instructions, UD2; and runs that make system calls (`leads`).
//! Proofs only.
#[cfg(verus_keep_ghost)]
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::grp_mov::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_run::*;
use crate::mem_tr::*;
use crate::state::*;
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use vstd::prelude::*;

verus! {

/// The constant.
#[verifier::spinoff_prover]
proof fn movi_src(fs: u64, s1: MState, k: i64)
    requires 0 <= k < 0x8000_0000,
    ensures mov_src(fs, s1, Opnd::Imm(k), Width::W4) == Some((k as u64, Seq::<Leak>::empty())),
{
    assert(wmod(Width::W4) == 0x1_0000_0000);
    assert(k as int % 0x1_0000_0000 == k);
}

/// What it does to the state.
#[verifier::spinoff_prover]
proof fn movi_exec(fs: u64, s1: MState, r: Gpr, k: i64)
    requires state_ok(s1), r != Gpr::Rsp, 0 <= k < 0x8000_0000,
    ensures
        write_opnd(s1, rg(r), Width::W4, k as u64, s1.rip) is Some ==>
            exec_mov(fs, Instr::Mov { w: Width::W4, dst: rg(r), src: Opnd::Imm(k) }, s1) == Some((write_opnd(s1, rg(r), Width::W4, k as u64, s1.rip)->Some_0.0, write_opnd(s1, rg(r), Width::W4, k as u64, s1.rip)->Some_0.1)),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(mov_src);
    hide(ea);
    hide(gpr_index);
    let e = Seq::<Leak>::empty();
    movi_src(fs, s1, k);
    if let Some((_, w)) = write_opnd(s1, rg(r), Width::W4, k as u64, s1.rip) { assert(e + w =~= w); }
}

/// MOV r32, imm.
#[verifier::spinoff_prover]
pub proof fn x_movi(t: Tr, o: int, r: Gpr, k: i64, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Mov { w: Width::W4, dst: rg(r), src: Opnd::Imm(k) }, l), r != Gpr::Rsp, 0 <= k < 0x8000_0000,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        u.s == set_r(t, o + l, r, k as u64, t.s.flags),
{
    hide(step_instr);
    hide(exec_instr);
    hide(write_opnd);
    hide(doit);
    hide(gpr_index);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Mov { w: Width::W4, dst: rg(r), src: Opnd::Imm(k) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    lemma_w4(s1, r, k as u64, s1.rip);
    let s2 = put_r(s, l, r, k as u64, s.flags);
    movi_exec(fs, s1, r, k);
    assert(exec_mov(fs, i, s1) == Some((s2, e))) by { reveal(state_ok); }
    lemma_disp(fs, i, s1);
    lemma_doit0(fs, i, l, s, s2, e);
    assert(gpr_index(r) != 4) by { reveal(gpr_index); }
    x_one(t, o, i, l, s2, pc1(s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s2, t.tr + pc1(s))
}

pub open spec fn mrip(d: i64) -> Mem { Mem { base: None, index: None, scale: 1, disp: d, rip: true } }

/// LEA r64, [rip + d].
#[verifier::spinoff_prover]
pub proof fn x_lea(t: Tr, o: int, r: Gpr, d: i64, l: nat) -> (u: Tr)
    requires ok(t), next_is(t, o, Instr::Lea { w: Width::W8, dst: r, m: mrip(d) }, l), r != Gpr::Rsp,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        u.s == set_r(t, o + l, r, wrap(t.z.at + o + l + d), t.s.flags),
{
    hide(step_instr);
    hide(gpr_index);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Lea { w: Width::W8, dst: r, m: mrip(d) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    let v = wrap(z.at + o + l + d);
    assert(ea(s1, mrip(d), s1.rip) == v);
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    let s2 = put_r(s, l, r, v, s.flags);
    assert(exec_mov(fs, i, s1) == Some((s2, e)));
    assert(exec_instr(fs, i, s1) == exec_mov(fs, i, s1));
    assert(doit(i));
    lemma_doit0(fs, i, l, s, s2, e);
    assert(gpr_index(r) != 4) by { reveal(gpr_index); }
    x_one(t, o, i, l, s2, pc1(s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s2, t.tr + pc1(s))
}

/// The mode after SETDOITM, and what RDDOITM leaves in a register that held `v`.
pub open spec fn mode_set(d: Doitm) -> Doitm { if d is Nop { Doitm::Nop } else { Doitm::On } }

pub open spec fn mode_read(d: Doitm, v: u64) -> u64 { match d { Doitm::Nop => v, Doitm::Off => 0, Doitm::On => 1 } }

#[verifier::spinoff_prover]
pub proof fn x_setdoitm(t: Tr, o: int, l: nat) -> (u: Tr)
    requires ok(t), next_is(t, o, Instr::Setdoitm, l),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)).push(vt0()),
        u.s == (MState { rip: pc(t.z, o + l), doitm: mode_set(t.s.doitm), ..t.s }),
{
    hide(step_instr);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Setdoitm;
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    let s2 = MState { rip: wrap(s.rip + l), doitm: mode_set(s.doitm), ..s };
    assert(exec_instr(fs, i, s1) == Some((s2, e)));
    assert(!doit(i));
    lemma_vt(fs, i, l, s, s2, seq![], e);
    let ev = pc1(s) + seq![vt0()];
    assert(ev + e =~= ev);
    x_one(t, o, i, l, s2, ev);
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s2, t.tr + ev)
}

#[verifier::spinoff_prover]
pub proof fn x_rddoitm(t: Tr, o: int, r: Gpr, l: nat) -> (u: Tr)
    requires ok(t), next_is(t, o, Instr::Rddoitm { dst: r }, l), r != Gpr::Rsp,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)).push(vt0()),
        u.s == set_r(t, o + l, r, mode_read(t.s.doitm, gv(t.s, r)), t.s.flags),
{
    hide(step_instr);
    hide(gpr_index);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Rddoitm { dst: r };
    let s1 = at_rip(s, wrap(s.rip + l));
    let e = Seq::<Leak>::empty();
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    let s2 = put_r(s, l, r, mode_read(s.doitm, gv(s, r)), s.flags);
    assert(gpr_index(r) != 4 && gpr_index(r) < 16) by { reveal(gpr_index); }
    assert(s.gpr.update(gpr_index(r) as int, gv(s, r)) =~= s.gpr);
    assert(exec_instr(fs, i, s1) == Some((s2, e)));
    assert(!doit(i));
    lemma_vt(fs, i, l, s, s2, seq![], e);
    let ev = pc1(s) + seq![vt0()];
    assert(ev + e =~= ev);
    x_one(t, o, i, l, s2, ev);
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s2, t.tr + ev)
}

/// `s` after a CALL of `a` from which the callee returns to `next`.
pub open spec fn after_call(s: MState, next: u64, a: u64) -> MState {
    let sp = wrap(s.gpr[4] - 8);
    MState { rip: a, gpr: s.gpr.update(4, sp), mem: put_bytes(s.mem, sp, 8, next as nat), ..s }
}

#[verifier::spinoff_prover]
pub proof fn f_call(fs: u64, s: MState, a: u64, l: nat)
    requires state_ok(s), writable(s, wrap(s.gpr[4] - 8), 8),
    ensures
        step_instr(fs, Instr::Call { t: Target::Direct(a) }, l, s)
            == Some((after_call(s, wrap(s.rip + l), a), pc1(s) + seq![Leak::Vt(seq![]), Leak::Wr(wrap(s.gpr[4] - 8), 8)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(put_bytes);
    hide(wrap);
    hide(writable);
    let i = Instr::Call { t: Target::Direct(a) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let sp = wrap(s.gpr[4] - 8);
    let s2 = after_call(s, wrap(s.rip + l), a);
    let ev = seq![Leak::Wr(sp, 8)];
    let d = Seq::<u64>::empty();
    assert(s.gpr.update(4, sp).update(4, sp) =~= s.gpr.update(4, sp));
    assert(writable(s1, sp, 8)) by { reveal(writable); }
    assert(Seq::<Leak>::empty() + ev =~= ev);
    assert(exec_ctl(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_vt(fs, i, l, s, s2, d, ev);
    assert(pc1(s) + seq![Leak::Vt(d)] + ev =~= pc1(s) + seq![Leak::Vt(d), Leak::Wr(sp, 8)]);
}

/// CALL rel32: the run leaves the routine, so the result is `goes`.
#[verifier::spinoff_prover]
pub proof fn x_call(t: Tr, o: int, rel: u64, l: nat)
    requires ok(t), next_is(t, o, Instr::Call { t: Target::Direct(rel) }, l), writable(t.s, wrap(t.s.gpr[4] - 8), 8),
    ensures
        goes(t.z, t.s0, after_call(t.s, pc(t.z, o + l), wrap(t.z.at + o + l + rel)),
            t.tr + seq![p(t.z.at, o), vt0(), Leak::Wr(wrap(t.s.gpr[4] - 8), 8)], t.m + 1),
{
    hide(step_instr);
    hide(dec0);
    hide(writable);
    hide(put_bytes);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i0 = Instr::Call { t: Target::Direct(rel) };
    let a = wrap(z.at + o + l + rel);
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    assert(abs_target(i0, pc(z, o + l)) == Instr::Call { t: Target::Direct(a) });
    let sp = wrap(s.gpr[4] - 8);
    let ev = pc1(s) + seq![vt0(), Leak::Wr(sp, 8)];
    f_call(fs, s, a, l);
    assert(goes(z, t.s0, s, t.tr, t.m)) by { reveal(ok); }
    lemma_next(z, t.s0, s, t.tr, t.m, o, i0, l, after_call(s, pc(z, o + l), a), ev);
    assert(ev =~= seq![p(z.at, o), vt0(), Leak::Wr(sp, 8)]);
}

// ---- runs with system calls ----

/// Where a run is, whatever comes after: from `s`, the `k`-th system call next, `m` steps with trace `tr` that make the
/// calls `cs` lead to `s2`.
#[verifier::opaque]
pub open spec fn leads(z: Fix, s: MState, k: nat, s2: MState, tr: Seq<Leak>, cs: Seq<(MState, MState)>, m: nat) -> bool {
    forall|n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + m) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k + cs.len(), n);
        RunOut { trace: tr + r.trace, calls: cs + r.calls, end: r.end }
    }
}

/// Two runs with one end.
pub open spec fn same_run(z: Fix, y: Fix) -> bool { z.ctx == y.ctx && z.e == y.e && z.ret == y.ret && z.rsp0 == y.rsp0 }

pub proof fn lemma_leads_goes(z: Fix, y: Fix, s: MState, k: nat, s2: MState, tr: Seq<Leak>, m: nat)
    requires goes(y, s, s2, tr, m), same_run(z, y),
    ensures leads(z, s, k, s2, tr, seq![], m),
{
    hide(run);
    reveal(goes);
    reveal(leads);
    assert forall|n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + m) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k + Seq::<(MState, MState)>::empty().len(), n);
        RunOut { trace: tr + r.trace, calls: seq![] + r.calls, end: r.end }
    } by {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k, n);
        assert(run(y.ctx, y.e, s, y.ret, y.rsp0, k, n + m) == RunOut { trace: tr + r.trace, calls: r.calls, end: r.end });
        assert(seq![] + r.calls =~= r.calls);
    }
}

pub proof fn lemma_leads_trans(z: Fix, a: MState, k: nat, b: MState, t1: Seq<Leak>, c1: Seq<(MState, MState)>, m1: nat, c: MState, t2: Seq<Leak>,
    c2: Seq<(MState, MState)>, m2: nat)
    requires leads(z, a, k, b, t1, c1, m1), leads(z, b, k + c1.len(), c, t2, c2, m2),
    ensures leads(z, a, k, c, t1 + t2, c1 + c2, m1 + m2),
{
    hide(run);
    reveal(leads);
    assert forall|n: nat| #[trigger] run(z.ctx, z.e, a, z.ret, z.rsp0, k, n + (m1 + m2)) == {
        let r = run(z.ctx, z.e, c, z.ret, z.rsp0, k + (c1 + c2).len(), n);
        RunOut { trace: (t1 + t2) + r.trace, calls: (c1 + c2) + r.calls, end: r.end }
    } by {
        let r = run(z.ctx, z.e, c, z.ret, z.rsp0, k + (c1 + c2).len(), n);
        let q = run(z.ctx, z.e, b, z.ret, z.rsp0, k + c1.len(), n + m2);
        assert(q == RunOut { trace: t2 + r.trace, calls: c2 + r.calls, end: r.end });
        assert(run(z.ctx, z.e, a, z.ret, z.rsp0, k, (n + m2) + m1) == RunOut { trace: t1 + q.trace, calls: c1 + q.calls, end: q.end });
        assert((n + m2) + m1 == n + (m1 + m2));
        assert(t1 + (t2 + r.trace) =~= (t1 + t2) + r.trace);
        assert(c1 + (c2 + r.calls) =~= (c1 + c2) + r.calls);
    }
}

/// The state the kernel sees at a SYSCALL of two bytes at offset `o`.
pub open spec fn at_sys(z: Fix, s: MState, o: int) -> MState { MState { rip: pc(z, o + 2), ..s } }

proof fn lemma_dec_sys(z: Fix, s: MState, o: int)
    requires
        inside(z, s), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o), dec0(at15(z.bs, o)) == Some((Instr::Syscall, 2nat)),
        window(z.ctx, s) == at15(z.bs, o),
    ensures dec(window(z.ctx, s), s.rip) == Some((Instr::Syscall, 2nat)),
{
    hide(dec_fam);
    hide(crate::prim::prefixes);
}

/// A SYSCALL.
#[verifier::spinoff_prover]
pub proof fn lemma_sys_step(z: Fix, s: MState, k: nat, o: int)
    requires
        inside(z, s), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o), dec0(at15(z.bs, o)) == Some((Instr::Syscall, 2nat)),
        sys_pre(at_sys(z, s, o)),
    ensures ({
        let s1 = at_sys(z, s, o);
        leads(z, s, k, (z.e.ans)(k, s1), seq![p(z.at, o), Leak::Vt(sys_args(s1))], seq![(s1, (z.e.ans)(k, s1))], 1)
    }),
{
    hide(dec_fam);
    hide(crate::prim::prefixes);
    hide(sys_pre);
    hide(sys_args);
    hide(step);
    hide(window);
    hide(dec);
    hide(dec0);
    hide(code_in);
    lemma_fetch(z, s, o);
    assert(z.at + z.bs.len() <= u64::MAX) by { reveal(code_in); }
    assert(s.rip == z.at + o);
    assert(s.rip != z.ret || s.gpr[4] != wrap(z.rsp0 + 8));
    lemma_rip(z, o, 2, 0, o + 2);
    lemma_dec_sys(z, s, o);
    assert(!(s.rip == z.ret && s.gpr[4] == wrap(z.rsp0 + 8)));
    reveal(leads);
    let s1 = at_sys(z, s, o);
    let s2 = (z.e.ans)(k, s1);
    let (tr, cs) = (seq![p(z.at, o), Leak::Vt(sys_args(s1))], seq![(s1, s2)]);
    assert forall|n: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + 1) == {
        let r = run(z.ctx, z.e, s2, z.ret, z.rsp0, k + cs.len(), n);
        RunOut { trace: tr + r.trace, calls: cs + r.calls, end: r.end }
    } by {
        assert((n + 1 - 1) as nat == n);
        assert(cs.len() == 1);
    }
}

/// A UD2 ends the run.
#[verifier::spinoff_prover]
pub proof fn lemma_ud2(z: Fix, s: MState, k: nat, o: int, n: nat)
    requires
        inside(z, s), 0 <= o, o + 15 <= z.bs.len(), s.rip == pc(z, o), dec0(at15(z.bs, o)) == Some((Instr::Ud2, 2nat)), n > 0,
    ensures run(z.ctx, z.e, s, z.ret, z.rsp0, k, n) == (RunOut { trace: seq![], calls: seq![], end: End::Faulted }),
{
    hide(dec_fam);
    hide(crate::prim::prefixes);
    lemma_fetch(z, s, o);
    let s1 = at_rip(s, wrap(s.rip + 2));
    assert(dec(window(z.ctx, s), s.rip) == Some((Instr::Ud2, 2nat)));
    assert(exec_ctl(z.ctx.fs, Instr::Ud2, s1) is None);
    assert(step(z.ctx, s) is None);
}

} // verus!
