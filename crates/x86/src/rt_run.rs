//! The steps the runtime's routines take beyond the byte routines' (`mem_tr`): loads and stores at an offset, BSR, SHL by
//! an immediate, a branch on equality. Proofs only.
#[cfg(verus_keep_ghost)]
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::*;
#[cfg(verus_keep_ghost)]
use crate::grp_mov::*;
#[cfg(verus_keep_ghost)]
use crate::grp_shift::*;
#[cfg(verus_keep_ghost)]
use crate::grp_shift_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::mem_tr::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn ad(s: MState, r: Gpr, d: i64) -> u64 { wrap(gv(s, r) + d) }

#[verifier::spinoff_prover]
proof fn lemma_ead(s: MState, r: Gpr, d: i64, next: u64)
    ensures ea(s, Mem { base: Some(r), index: None, scale: 1, disp: d, rip: false }, next) == ad(s, r, d),
{
}

/// MOV r64, [q + d].
#[verifier::spinoff_prover]
pub proof fn x_ldd(t: Tr, o: int, r: Gpr, q: Gpr, d: i64, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Mov { w: Width::W8, dst: rg(r), src: mdd(q, d) }, l), r != Gpr::Rsp,
        mapped(t.s, ad(t.s, q, d), 8),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Rd(ad(t.s, q, d), 8)),
        u.s == set_r(t, o + l, r, le_bytes(t.s.mem, ad(t.s, q, d), 8) as u64, t.s.flags),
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
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Mov { w: Width::W8, dst: rg(r), src: mdd(q, d) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = ad(s, q, d);
    let v = le_bytes(s.mem, a, 8) as u64;
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Rd(a, 8)];
    let s2 = put_r(s, l, r, v, s.flags);
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    assert(mapped(s1, a, 8)) by { reveal(mapped); }
    lemma_ead(s1, q, d, s1.rip);
    lemma_le_max(s.mem, a);
    assert(read_opnd(s1, mdd(q, d), Width::W8, s1.rip) == Some((v, ev))) by { reveal(read_opnd); }
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    assert(ev + e =~= ev);
    assert(exec_mov(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
    assert(gpr_index(r) != 4) by { reveal(gpr_index); }
    x_one(t, o, i, l, s2, pc1(s) + ev);
    lemma_push(t.tr, p(z.at, o), Leak::Rd(a, 8));
    more(t, s2, t.tr + (pc1(s) + ev))
}

/// The write of `x_std`.
#[verifier::spinoff_prover]
proof fn f_std_w(s: MState, q: Gpr, d: i64, v: u64)
    requires ad(s, q, d) + 8 <= u64::MAX, writable(s, ad(s, q, d), 8),
    ensures
        write_opnd(s, mdd(q, d), Width::W8, v, s.rip)
            == Some((MState { mem: put_bytes(s.mem, ad(s, q, d), 8, v as nat), ..s }, seq![Leak::Wr(ad(s, q, d), 8)])),
{
    hide(gpr_index);
    hide(put_bytes);
    hide(writable);
    hide(ea);
    lemma_ead(s, q, d, s.rip);
}

/// The group's part of `x_std`.
#[verifier::spinoff_prover]
proof fn f_std(fs: u64, s: MState, q: Gpr, d: i64, r: Gpr, l: nat)
    requires ad(s, q, d) + 8 <= u64::MAX, writable(s, ad(s, q, d), 8),
    ensures
        step_instr(fs, Instr::Mov { w: Width::W8, dst: mdd(q, d), src: rg(r) }, l, s)
            == Some((put_m(s, l, ad(s, q, d), 8, gv(s, r) as nat), pc1(s) + seq![Leak::Wr(ad(s, q, d), 8)])),
{
    hide(step_instr);
    hide(exec_instr);
    hide(doit);
    hide(gpr_index);
    hide(put_bytes);
    hide(writable);
    hide(ea);
    hide(read_opnd);
    hide(write_opnd);
    let i = Instr::Mov { w: Width::W8, dst: mdd(q, d), src: rg(r) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = ad(s, q, d);
    let v = gv(s, r);
    let e = Seq::<Leak>::empty();
    let ev = seq![Leak::Wr(a, 8)];
    let s2 = put_m(s, l, a, 8, v as nat);
    assert(writable(s1, a, 8)) by { reveal(writable); }
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    f_std_w(s1, q, d, v);
    assert(e + ev =~= ev);
    assert(exec_mov(fs, i, s1) == Some((s2, ev)));
    lemma_disp(fs, i, s1);
    lemma_doit(fs, i, l, s, s2, ev);
}

/// MOV [q + d], r64.
#[verifier::spinoff_prover]
pub proof fn x_std(t: Tr, o: int, q: Gpr, d: i64, r: Gpr, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Mov { w: Width::W8, dst: mdd(q, d), src: rg(r) }, l), ad(t.s, q, d) + 8 <= u64::MAX,
        mapped(t.s, ad(t.s, q, d), 8), writable(t.s, ad(t.s, q, d), 8),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Wr(ad(t.s, q, d), 8)),
        u.s == set_m(t, o + l, ad(t.s, q, d), 8, gv(t.s, r) as nat),
{
    hide(step_instr);
    hide(gpr_index);
    hide(le_bytes);
    hide(put_bytes);
    hide(mapped);
    hide(writable);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Mov { w: Width::W8, dst: mdd(q, d), src: rg(r) };
    let a = ad(s, q, d);
    let v = gv(s, r);
    let ev = seq![Leak::Wr(a, 8)];
    let s2 = put_m(s, l, a, 8, v as nat);
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_std(fs, s, q, d, r, l);
    lemma_code_store(z, s, a, 8, v as nat);
    x_one(t, o, i, l, s2, pc1(s) + ev);
    lemma_push(t.tr, p(z.at, o), Leak::Wr(a, 8));
    more(t, s2, t.tr + (pc1(s) + ev))
}

/// BSR r64, r64 of a nonzero value. Off Intel's list, so its source leaks.
#[verifier::spinoff_prover]
pub proof fn x_bsr(t: Tr, o: int, r: Gpr, q: Gpr, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Scan { op: ScanOp::Bsr, w: Width::W8, dst: r, src: rg(q) }, l), r != Gpr::Rsp, gv(t.s, q) != 0,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)).push(vt(gv(t.s, q))),
        u.s == set_r(t, o + l, r, high_bit(gv(t.s, q) as nat) as u64, u.s.flags),
{
    hide(step_instr);
    hide(exec_instr);
    hide(gpr_index);
    hide(read_opnd);
    hide(write_opnd);
    hide(high_bit);
    hide(low_bit);
    hide(scan_flags);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Scan { op: ScanOp::Bsr, w: Width::W8, dst: r, src: rg(q) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let v = gv(s, q);
    let e = Seq::<Leak>::empty();
    let n = high_bit(v as nat) as u64;
    let s2 = put_r(s, l, r, n, scan_flags(ScanOp::Bsr, high_bit(v as nat)));
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    lemma_opnds(s1, r, n, rg(q), s1.rip);
    assert(e + e =~= e);
    assert(exec_flag(fs, i, s1) == Some((s2, e)));
    lemma_disp(fs, i, s1);
    let d = seq![v];
    assert(data_operands(i, s1) == d);
    lemma_vt(fs, i, l, s, s2, d, e);
    let ev = pc1(s) + seq![Leak::Vt(d)];
    assert(ev + e =~= ev);
    assert(gpr_index(r) != 4) by { reveal(gpr_index); }
    x_one(t, o, i, l, s2, ev);
    lemma_push(t.tr, p(z.at, o), vt(v));
    more(t, s2, t.tr + ev)
}

/// SHL r64, k with no bit lost.
#[verifier::spinoff_prover]
pub proof fn x_shl(t: Tr, o: int, r: Gpr, k: u8, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Sh { op: Shift::Shl, w: Width::W8, dst: rg(r), count: Count::Imm(k) }, l), r != Gpr::Rsp,
        k < 64, gv(t.s, r) * pow2(k as nat) <= u64::MAX,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        u.s == set_r(t, o + l, r, (gv(t.s, r) * pow2(k as nat)) as u64, u.s.flags),
{
    hide(step_instr);
    hide(exec_instr);
    hide(gpr_index);
    hide(read_opnd);
    hide(write_opnd);
    hide(flags_shift);
    hide(shift_val);
    hide(dec0);
    let (z, s, fs) = (t.z, t.s, t.z.ctx.fs);
    let i = Instr::Sh { op: Shift::Shl, w: Width::W8, dst: rg(r), count: Count::Imm(k) };
    let s1 = at_rip(s, wrap(s.rip + l));
    let a = gv(s, r);
    let e = Seq::<Leak>::empty();
    let v = (a * pow2(k as nat)) as u64;
    assert(shift_val(Shift::Shl, Width::W8, a, k as nat, s.flags.cf == Some(true)) == v) by {
        reveal(shift_val);
        assert(shift_count(Width::W8, k as nat) == k as nat);
        assert(a as nat % wmod(Width::W8) == a);
    }
    let s2 = put_r(s, l, r, v, flags_shift(Shift::Shl, Width::W8, a, k as nat, s.flags));
    assert(inside(z, s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    lemma_opnds(s1, r, v, rg(r), s1.rip);
    assert(e + e =~= e);
    assert(exec_shift(fs, i, s1) == Some((s2, e)));
    lemma_disp(fs, i, s1);
    assert(doit(i));
    lemma_doit0(fs, i, l, s, s2, e);
    assert(gpr_index(r) != 4) by { reveal(gpr_index); }
    x_one(t, o, i, l, s2, pc1(s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s2, t.tr + pc1(s))
}

#[verifier::spinoff_prover]
proof fn f_cmpe(a: u64, b: u64)
    ensures cond(Cond::E, cmp_flags(a, b)) == Some(a == b),
{
    hide(sx);
    hide(pf_of);
    let v = alu_val(Alu::Cmp, Width::W8, a, b, false);
    f_vals(a, b);
    assert(v == wrap(a - b));
    assert(v == 0 <==> a == b);
}

/// CMP of two registers and JE: `b` is whether they are equal.
#[verifier::spinoff_prover]
pub proof fn x_breq(t: Tr, o: int, r: Gpr, q: Gpr, l: nat, rel: u64, l2: nat, b: bool, to: int) -> (u: Tr)
    requires
        ok(t), next_is(t, o, alu(Alu::Cmp, rg(r), rg(q)), l),
        dec0(at15(t.z.bs, o + l)) == Some((Instr::Jcc { c: Cond::E, t: rel }, l2)), 1 <= l2 <= 15, o + l + 15 <= t.z.bs.len(),
        b == (gv(t.s, r) == gv(t.s, q)), 0 <= to <= t.z.bs.len(), b ==> rel == wrap(to - (o + l + l2)), !b ==> to == o + l + l2,
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 2,
        u.tr == t.tr.push(p(t.z.at, o)).push(p(t.z.at, o + l)).push(vt(if b { 1 } else { 0 })),
        u.s == (MState { rip: pc(t.z, to), flags: u.s.flags, ..t.s }),
{
    hide(step_instr);
    hide(dec0);
    hide(alu_val);
    hide(alu_flags);
    hide(cond);
    let (z, fs) = (t.z, t.z.ctx.fs);
    let (a, y) = (gv(t.s, r), gv(t.s, q));
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_alu(fs, t.s, Alu::Cmp, r, rg(q), l);
    let s1 = put_r(t.s, l, r, a, cmp_flags(a, y));
    assert(s1.gpr =~= t.s.gpr);
    x_one(t, o, alu(Alu::Cmp, rg(r), rg(q)), l, s1, pc1(t.s));
    let t1 = more(t, s1, t.tr + pc1(t.s));
    f_cmpe(a, y);
    let o2 = o + l;
    let next = pc(z, o2 + l2);
    lemma_rip(z, o2, l2, if b { rel } else { wrap(to - (o2 + l2)) }, to);
    f_jcc(fs, s1, Cond::E, ((next + rel) % 0x1_0000_0000_0000_0000) as u64, l2, b);
    let s2 = go_to(s1, pc(z, to));
    let ev = pc1(s1) + seq![vt(if b { 1 } else { 0 })];
    x_one(t1, o2, Instr::Jcc { c: Cond::E, t: rel }, l2, s2, ev);
    lemma_push(t.tr, p(z.at, o), vt0());
    lemma_push(t1.tr, p(z.at, o2), vt(if b { 1 } else { 0 }));
    more(t1, s2, t1.tr + ev)
}

/// XOR eax, eax.
#[verifier::spinoff_prover]
pub proof fn x_zero(t: Tr, o: int, l: nat) -> (u: Tr)
    requires ok(t), next_is(t, o, Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, l),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        u.s == set_r(t, o + l, Gpr::Rax, 0, u.s.flags),
{
    hide(step_instr);
    hide(dec0);
    hide(flags_logic);
    let z = t.z;
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_zero(z.ctx.fs, t.s, l);
    let s1 = put_r(t.s, l, Gpr::Rax, 0, flags_logic(Width::W4, 0));
    x_one(t, o, Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, l, s1, pc1(t.s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s1, t.tr + pc1(t.s))
}

} // verus!
