//! Runs of fixed code built one instruction at a time: a `Tr` is a run so far, and each `x_*` adds the instruction at an
//! offset, with its effect and events. `mem_run` has the facts below it. Proofs only.
#[cfg(verus_keep_ghost)]
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_run::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::*;
use vstd::prelude::*;

verus! {

/// `m` steps of `z`'s code from `s0` lead to `s` and leak `tr`.
pub struct Tr { pub z: Fix, pub s0: MState, pub s: MState, pub tr: Seq<Leak>, pub m: nat }

/// The run is a real one, and it is still inside the routine.
#[verifier::opaque]
pub open spec fn ok(t: Tr) -> bool { goes(t.z, t.s0, t.s, t.tr, t.m) && inside(t.z, t.s) && goesa(t.z, t.s0, t.s, t.tr, t.m) }

pub open spec fn p(at: u64, o: int) -> Leak { Leak::Pc((at + o) as u64) }

pub open spec fn vt(b: u64) -> Leak { Leak::Vt(seq![b]) }

pub open spec fn vt0() -> Leak { Leak::Vt(seq![]) }

pub proof fn x_start(z: Fix, s: MState) -> (u: Tr)
    requires inside(z, s),
    ensures ok(u), u == (Tr { z, s0: s, s, tr: seq![], m: 0 }),
{
    reveal(ok);
    lemma_goes_refl(z, s);
    lemma_goesa_refl(z, s);
    Tr { z, s0: s, s, tr: seq![], m: 0 }
}

pub proof fn x_done(t: Tr)
    requires ok(t),
    ensures goes(t.z, t.s0, t.s, t.tr, t.m), inside(t.z, t.s), goesa(t.z, t.s0, t.s, t.tr, t.m),
{
    reveal(ok);
}

/// `t` is about to run `i0`, `l` bytes long, at offset `o`.
pub open spec fn next_is(t: Tr, o: int, i0: Instr, l: nat) -> bool {
    &&& 0 <= o && o + 15 <= t.z.bs.len()
    &&& t.s.rip == pc(t.z, o)
    &&& dec0(at15(t.z.bs, o)) == Some((i0, l))
    &&& 1 <= l <= 15
}

/// `t` and one more instruction, now in state `s`.
pub open spec fn more(t: Tr, s: MState, tr: Seq<Leak>) -> Tr { Tr { z: t.z, s0: t.s0, s, tr, m: t.m + 1 } }

pub proof fn x_one(t: Tr, o: int, i0: Instr, l: nat, b: MState, ev: Seq<Leak>)
    requires
        ok(t), next_is(t, o, i0, l), inside(t.z, b), !(i0 is Syscall),
        step_instr(t.z.ctx.fs, abs_target(i0, pc(t.z, o + l)), l, t.s) == Some((b, ev)),
    ensures ok(more(t, b, t.tr + ev)),
{
    hide(step_instr);
    hide(dec0);
    reveal(ok);
    lemma_next(t.z, t.s0, t.s, t.tr, t.m, o, i0, l, b, ev);
    lemma_one_a(t.z, t.s, o, i0, l, b, ev);
    lemma_goesa_trans(t.z, t.s0, t.s, b, t.tr, t.m, ev, 1);
}

pub proof fn lemma_push(a: Seq<Leak>, x: Leak, y: Leak)
    ensures a + seq![x] == a.push(x), a + (seq![x] + seq![y]) == a.push(x).push(y),
{
    assert(a + seq![x] =~= a.push(x));
    assert(a + (seq![x] + seq![y]) =~= a.push(x).push(y));
}

/// The state after an instruction at offset `o`, `l` bytes long, that writes one GPR and maybe the flags.
pub open spec fn set_r(t: Tr, to: int, r: Gpr, v: u64, f: Flags) -> MState {
    MState { rip: pc(t.z, to), gpr: t.s.gpr.update(gpr_index(r) as int, v), flags: f, ..t.s }
}

pub open spec fn cmp_flags(a: u64, b: u64) -> Flags { alu_flags(Alu::Cmp, Width::W8, a, b, false, alu_val(Alu::Cmp, Width::W8, a, b, false)) }

pub open spec fn test_flags(a: u64) -> Flags { alu_flags(Alu::Test, Width::W8, a, a, false, alu_val(Alu::Test, Width::W8, a, a, false)) }

/// CMP or TEST, then a Jcc on it, at `o` and `o + l`: `b` is the direction, `to` the offset it goes to.
pub proof fn x_branch(t: Tr, o: int, op: Alu, r: Gpr, q: Opnd, l: nat, c: Cond, rel: u64, l2: nat, b: bool, to: int) -> (u: Tr)
    requires
        ok(t), next_is(t, o, alu(op, rg(r), q), l),
        dec0(at15(t.z.bs, o + l)) == Some((Instr::Jcc { c, t: rel }, l2)), 1 <= l2 <= 15, o + l + 15 <= t.z.bs.len(),
        q is Reg || (q matches Opnd::Imm(k) && 0 <= k),
        (op is Cmp && c is B && b == (gv(t.s, r) < src_val(t.s, q)))
            || (op is Test && q == rg(r) && ((c is E && b == (gv(t.s, r) == 0)) || (c is Ne && b == (gv(t.s, r) != 0)))),
        0 <= to <= t.z.bs.len(), b ==> rel == wrap(to - (o + l + l2)), !b ==> to == o + l + l2,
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
    let z = t.z;
    let fs = z.ctx.fs;
    let (a, y) = (gv(t.s, r), src_val(t.s, q));
    let f = alu_flags(op, Width::W8, a, y, false, alu_val(op, Width::W8, a, y, false));
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_alu(fs, t.s, op, r, q, l);
    let s1 = put_r(t.s, l, r, a, f);
    assert(s1.gpr =~= t.s.gpr);
    x_one(t, o, alu(op, rg(r), q), l, s1, pc1(t.s));
    let t1 = more(t, s1, t.tr + pc1(t.s));
    if op is Cmp { f_cmp(a, y); } else { f_test(a); }
    let o2 = o + l;
    let next = pc(z, o2 + l2);
    lemma_rip(z, o2, l2, if b { rel } else { wrap(to - (o2 + l2)) }, to);
    let i2 = Instr::Jcc { c, t: ((next + rel) % 0x1_0000_0000_0000_0000) as u64 };
    f_jcc(fs, s1, c, ((next + rel) % 0x1_0000_0000_0000_0000) as u64, l2, b);
    let s2 = go_to(s1, pc(z, to));
    let ev = pc1(s1) + seq![vt(if b { 1 } else { 0 })];
    x_one(t1, o2, Instr::Jcc { c, t: rel }, l2, s2, ev);
    lemma_push(t.tr, p(z.at, o), vt0());
    lemma_push(t1.tr, p(z.at, o2), vt(if b { 1 } else { 0 }));
    more(t1, s2, t1.tr + ev)
}

/// A 64-bit ADD, SUB, OR, XOR or AND into a register.
pub proof fn x_alu(t: Tr, o: int, op: Alu, r: Gpr, q: Opnd, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, alu(op, rg(r), q), l), r != Gpr::Rsp,
        op is Add || op is Sub || op is Or || op is Xor || op is And,
        q is Reg || (q matches Opnd::Imm(k) && 0 <= k),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        ({
            let (a, b) = (gv(t.s, r), src_val(t.s, q));
            u.s == set_r(t, o + l, r, if op is Add { wrap(a + b) } else if op is Sub { wrap(a - b) } else if op is Or { a | b } else if op is Xor { a ^ b } else { a & b },
                u.s.flags)
        }),
{
    hide(step_instr);
    hide(dec0);
    hide(alu_val);
    hide(alu_flags);
    let z = t.z;
    let (a, b) = (gv(t.s, r), src_val(t.s, q));
    let v = alu_val(op, Width::W8, a, b, false);
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_alu(z.ctx.fs, t.s, op, r, q, l);
    f_vals(a, b);
    let s1 = put_r(t.s, l, r, v, alu_flags(op, Width::W8, a, b, false, v));
    x_one(t, o, alu(op, rg(r), q), l, s1, pc1(t.s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s1, t.tr + pc1(t.s))
}

pub proof fn x_mov(t: Tr, o: int, r: Gpr, q: Opnd, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Mov { w: Width::W8, dst: rg(r), src: q }, l), r != Gpr::Rsp,
        q is Reg || (q matches Opnd::Imm(k) && 0 <= k),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)),
        u.s == set_r(t, o + l, r, src_val(t.s, q), t.s.flags),
{
    hide(step_instr);
    hide(dec0);
    let z = t.z;
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_mov(z.ctx.fs, t.s, r, q, l);
    let s1 = put_r(t.s, l, r, src_val(t.s, q), t.s.flags);
    x_one(t, o, Instr::Mov { w: Width::W8, dst: rg(r), src: q }, l, s1, pc1(t.s));
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s1, t.tr + pc1(t.s))
}

pub proof fn x_jmp(t: Tr, o: int, rel: u64, l: nat, to: int) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Jmp { t: Target::Direct(rel) }, l), 0 <= to <= t.z.bs.len(), rel == wrap(to - (o + l)),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1, u.tr == t.tr.push(p(t.z.at, o)).push(vt0()),
        u.s == (MState { rip: pc(t.z, to), ..t.s }),
{
    hide(step_instr);
    hide(dec0);
    let z = t.z;
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, rel, to);
    f_jmp(z.ctx.fs, t.s, pc(z, to), l);
    let s1 = go_to(t.s, pc(z, to));
    let ev = pc1(t.s) + seq![vt0()];
    x_one(t, o, Instr::Jmp { t: Target::Direct(rel) }, l, s1, ev);
    lemma_push(t.tr, p(z.at, o), vt0());
    more(t, s1, t.tr + ev)
}

/// The return: the run leaves the routine, so the result is `goes`, not `ok`.
pub proof fn x_ret(t: Tr, o: int, l: nat)
    requires ok(t), next_is(t, o, Instr::Ret, l), mapped(t.s, t.s.gpr[4], 8),
    ensures
        goes(t.z, t.s0, after_ret(t.s), t.tr + seq![p(t.z.at, o), vt0(), Leak::Rd(t.s.gpr[4], 8)], t.m + 1),
        goesa(t.z, t.s0, after_ret(t.s), t.tr + seq![p(t.z.at, o), vt0(), Leak::Rd(t.s.gpr[4], 8)], t.m + 1),
{
    hide(step_instr);
    hide(dec0);
    reveal(ok);
    let ev = pc1(t.s) + seq![vt0(), Leak::Rd(t.s.gpr[4], 8)];
    f_ret(t.z.ctx.fs, t.s, l);
    lemma_next(t.z, t.s0, t.s, t.tr, t.m, o, Instr::Ret, l, after_ret(t.s), ev);
    lemma_one_a(t.z, t.s, o, Instr::Ret, l, after_ret(t.s), ev);
    lemma_goesa_trans(t.z, t.s0, t.s, after_ret(t.s), t.tr, t.m, ev, 1);
    assert(ev =~= seq![p(t.z.at, o), vt0(), Leak::Rd(t.s.gpr[4], 8)]);
}

/// MOVUPS xmm0, [r].
pub proof fn x_ld16(t: Tr, o: int, r: Gpr, l: nat) -> (u: Tr)
    requires ok(t), next_is(t, o, ups(Opnd::Xmm(0), md(r)), l), mapped(t.s, gv(t.s, r), 16),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Rd(gv(t.s, r), 16)),
        u.s == (MState { rip: pc(t.z, o + l), xmm: t.s.xmm.update(0, le_bytes(t.s.mem, gv(t.s, r), 16) as u128), ..t.s }),
{
    hide(step_instr);
    hide(dec0);
    hide(le_bytes);
    let z = t.z;
    let x = Leak::Rd(gv(t.s, r), 16);
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_ld16(z.ctx.fs, t.s, r, l);
    let s1 = put_x(t.s, l, le_bytes(t.s.mem, gv(t.s, r), 16) as u128);
    x_one(t, o, ups(Opnd::Xmm(0), md(r)), l, s1, pc1(t.s) + seq![x]);
    lemma_push(t.tr, p(z.at, o), x);
    more(t, s1, t.tr + (pc1(t.s) + seq![x]))
}

/// MOVZX r32, byte [q].
pub proof fn x_ldb(t: Tr, o: int, r: Gpr, q: Gpr, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) }, l),
        r != Gpr::Rsp, mapped(t.s, gv(t.s, q), 1),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Rd(gv(t.s, q), 1)),
        u.s == set_r(t, o + l, r, t.s.mem[gv(t.s, q)] as u64, t.s.flags),
{
    hide(step_instr);
    hide(dec0);
    let z = t.z;
    let x = Leak::Rd(gv(t.s, q), 1);
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_ldb(z.ctx.fs, t.s, r, q, l);
    let s1 = put_r(t.s, l, r, t.s.mem[gv(t.s, q)] as u64, t.s.flags);
    x_one(t, o, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) }, l, s1, pc1(t.s) + seq![x]);
    lemma_push(t.tr, p(z.at, o), x);
    more(t, s1, t.tr + (pc1(t.s) + seq![x]))
}

/// A store's state: `n` bytes of `v` at `a`.
pub open spec fn set_m(t: Tr, to: int, a: u64, n: nat, v: nat) -> MState {
    MState { rip: pc(t.z, to), mem: put_bytes(t.s.mem, a, n, v), ..t.s }
}

/// MOVUPS [r], xmm0.
pub proof fn x_st16(t: Tr, o: int, r: Gpr, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, ups(md(r), Opnd::Xmm(0)), l), gv(t.s, r) + 16 <= 0x1_0000_0000_0000_0000,
        mapped(t.s, gv(t.s, r), 16), writable(t.s, gv(t.s, r), 16),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Wr(gv(t.s, r), 16)),
        u.s == set_m(t, o + l, gv(t.s, r), 16, t.s.xmm[0] as nat),
{
    hide(step_instr);
    hide(dec0);
    hide(put_bytes);
    let z = t.z;
    let a = gv(t.s, r);
    let x = Leak::Wr(a, 16);
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_st16(z.ctx.fs, t.s, r, l);
    lemma_code_store(z, t.s, a, 16, t.s.xmm[0] as nat);
    let s1 = put_m(t.s, l, a, 16, t.s.xmm[0] as nat);
    x_one(t, o, ups(md(r), Opnd::Xmm(0)), l, s1, pc1(t.s) + seq![x]);
    lemma_push(t.tr, p(z.at, o), x);
    more(t, s1, t.tr + (pc1(t.s) + seq![x]))
}

/// MOV [q], r64 and MOV [q], r8.
pub proof fn x_st(t: Tr, o: int, w: Width, q: Gpr, r: Gpr, l: nat) -> (u: Tr)
    requires
        ok(t), next_is(t, o, Instr::Mov { w, dst: md(q), src: rg(r) }, l), w is W1 || w is W8,
        gv(t.s, q) + width_bytes(w) <= 0x1_0000_0000_0000_0000,
        mapped(t.s, gv(t.s, q), width_bytes(w)), writable(t.s, gv(t.s, q), width_bytes(w)),
    ensures
        ok(u), u.z == t.z, u.s0 == t.s0, u.m == t.m + 1,
        u.tr == t.tr.push(p(t.z.at, o)).push(Leak::Wr(gv(t.s, q), width_bytes(w))),
        u.s == set_m(t, o + l, gv(t.s, q), width_bytes(w), gv(t.s, r) as nat % wmod(w)),
{
    hide(step_instr);
    hide(dec0);
    hide(put_bytes);
    let z = t.z;
    let a = gv(t.s, q);
    let n = width_bytes(w);
    let v = gv(t.s, r) as nat % wmod(w);
    let x = Leak::Wr(a, n);
    assert(inside(z, t.s)) by { reveal(ok); }
    lemma_rip(z, o, l, 0, o + l);
    f_st(z.ctx.fs, t.s, w, q, r, l);
    lemma_code_store(z, t.s, a, n, v);
    let s1 = put_m(t.s, l, a, n, v);
    x_one(t, o, Instr::Mov { w, dst: md(q), src: rg(r) }, l, s1, pc1(t.s) + seq![x]);
    lemma_push(t.tr, p(z.at, o), x);
    more(t, s1, t.tr + (pc1(t.s) + seq![x]))
}

} // verus!
