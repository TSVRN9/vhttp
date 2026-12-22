//! `tv_step`'s moves: MOV, MOVZX, MOVSX, LEA.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::grp_mov::{exec_mov, mov_src};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped};
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step::Go;
use crate::abi::Layout;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
#[verifier::spinoff_prover]
pub fn sym_mov(a: &mut Arena, stk: u64, m: &mut MS, w: Width, dst: Opnd, src: Opnd, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Mov { w, dst, src }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(exec_instr);
    hide(doit);
    hide(mrel);
    hide(sl_vals);
    hide(write_opnd);
    hide(read_opnd);
    hide(ea);
    if matches!(w, Width::W16) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (t, rd) = match sym_read(a, stk, m, src, w) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let wr = match sym_write(a, stk, m, dst, w, t) { Some(x) => x, None => return None };
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
    }
    let ev = evs(rd, wr, n, Ghost(a.ns@));
    proof {
        let i = Instr::Mov { w, dst, src };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            crate::mem_run::lemma_disp(lay.fs, i, s1);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (x, rl) = (val(a1.ns@, q, t), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, src, w, s1.rip) == Some((x, rl)));
            assert(!(src is MemFs)) by { reveal(read_opnd); }
            assert(mov_src(lay.fs, s1, src, w) == Some((x, rl)));
            let out = write_opnd(s1, dst, w, x, s1.rip);
            assert(out is Some);
            let (s2, wl) = out->Some_0;
            assert(rel(a.ns@, q, lay, s0, m1, stk, s2));
            assert(rd_ev(a.ns@, q, rd, n) == rl) by {
                if let Some(ad) = rd { assert(a1.has(ad)); }
            }
            assert(sl_vals(a.ns@, q, ev@) == rl + wl);
            assert(exec_instr(lay.fs, rebased(lay.base, i), s1) == Some((s2, rl + wl)));
            crate::tv_step_cc::lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((Go::On, None, ev))
}

/// Sign extension as XOR and SUB of the sign bit.
proof fn lemma_sx(w: Width, v: u64)
    requires w is W1 || w is W2 || w is W4, v < wmod(w),
    ensures
        wrap(sx(w, v as nat)) == op_val(Op::Sub, op_val(Op::Xor, v, (wmod(w) / 2) as u64), (wmod(w) / 2) as u64),
{
    let h = (wmod(w) / 2) as u64;
    assert(v < 0x100 ==> (v ^ 0x80) == if v >= 0x80 { sub(v, 0x80) } else { add(v, 0x80) }) by (bit_vector);
    assert(v < 0x1_0000 ==> (v ^ 0x8000) == if v >= 0x8000 { sub(v, 0x8000) } else { add(v, 0x8000) }) by (bit_vector);
    assert(v < 0x1_0000_0000 ==> (v ^ 0x8000_0000) == if v >= 0x8000_0000 { sub(v, 0x8000_0000) } else { add(v, 0x8000_0000) })
        by (bit_vector);
    assert(v as nat % wmod(w) == v);
}

pub fn sym_sext(a: &mut Arena, w: Width, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), w is W1 || w is W2 || w is W4,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, t) < wmod(w) ==> #[trigger] val(final(a).ns@, q, r) == wrap(sx(w, val(old(a).ns@, q, t) as nat)),
{
    hide(op_val);
    hide(sx);
    let h: u64 = match w { Width::W1 => 0x80, Width::W2 => 0x8000, _ => 0x8000_0000 };
    let ghost a0 = *a;
    let x = bin_c(a, Op::Xor, t, h, FUEL);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Sub, x, h, FUEL);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| val(a0.ns@, q, t) < wmod(w) implies #[trigger] val(a.ns@, q, r) == wrap(sx(w, val(a0.ns@, q, t) as nat)) by {
            assert(h == (wmod(w) / 2) as u64);
            lemma_sx(w, val(a0.ns@, q, t));
        }
    }
    r
}

/// The machine's side of a MOVZX or MOVSX to a register.
proof fn lemma_exec_movx(fs: u64, signed: bool, w: Width, src_w: Width, dst: Gpr, src: Opnd, s: MState, v: u64, rl: Seq<Leak>, y: u64, s2: MState, wl: Seq<Leak>)
    requires
        read_opnd(s, src, src_w, s.rip) == Some((v, rl)), y == (if signed { wrap(sx(src_w, v as nat)) } else { v }),
        write_opnd(s, Opnd::Reg(dst), w, y, s.rip) == Some((s2, wl)),
    ensures
        exec_instr(fs, Instr::Movx { signed, w, src_w, dst, src }, s) == Some((s2, rl + wl)), doit(Instr::Movx { signed, w, src_w, dst, src }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(sx);
}

/// The machine's side of LEA.
proof fn lemma_exec_lea(fs: u64, w: Width, dst: Gpr, mm: Mem, s: MState, v: u64, s2: MState, wl: Seq<Leak>)
    requires v == ea(s, mm, s.rip), write_opnd(s, Opnd::Reg(dst), w, v, s.rip) == Some((s2, wl)), wl == Seq::<Leak>::empty(),
    ensures exec_instr(fs, Instr::Lea { w, dst, m: mm }, s) == Some((s2, wl)), doit(Instr::Lea { w, dst, m: mm }),
{
    hide(ea);
    hide(write_opnd);
}

#[verifier::spinoff_prover]
pub fn sym_movx(a: &mut Arena, stk: u64, m: &mut MS, signed: bool, w: Width, src_w: Width, dst: Gpr, src: Opnd, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Movx { signed, w, src_w, dst, src }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(sx);
    hide(exec_instr);
    hide(doit);
    hide(mrel);
    hide(sl_vals);
    hide(write_opnd);
    hide(read_opnd);
    if matches!(w, Width::W16) || matches!(src_w, Width::W16) || (signed && matches!(src_w, Width::W8)) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (t, rd) = match sym_read(a, stk, m, src, src_w) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let x = if signed { sym_sext(a, src_w, t) } else { t };
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let wr = match sym_write(a, stk, m, Opnd::Reg(dst), w, x) { Some(x) => x, None => return None };
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let n = wn_x(src_w);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
    }
    let ev = evs(rd, None, n, Ghost(a.ns@));
    proof {
        let i = Instr::Movx { signed, w, src_w, dst, src };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let (v, rl) = (val(a1.ns@, q, t), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, src, src_w, s1.rip) == Some((v, rl)));
            lemma_read_bound(s1, src, src_w, s1.rip);
            let y: u64 = if signed { wrap(sx(src_w, v as nat)) } else { v };
            assert(y == val(a2.ns@, q, x));
            let out = write_opnd(s1, Opnd::Reg(dst), w, y, s1.rip);
            assert(out is Some);
            let (s2, wl) = out->Some_0;
            assert(wl =~= Seq::<Leak>::empty());
            assert(rel(a.ns@, q, lay, s0, m1, stk, s2));
            assert(rd_ev(a.ns@, q, rd, n) == rl) by {
                if let Some(ad) = rd { assert(a1.has(ad)); }
            }
            lemma_exec_movx(lay.fs, signed, w, src_w, dst, src, s1, v, rl, y, s2, wl);
            assert(sl_vals(a.ns@, q, ev@) == rl + wl) by { assert(rl + wl =~= rl); }
            crate::tv_step_cc::lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((Go::On, None, ev))
}

/// LEA's address as a term; a RIP-relative one is the load base plus a constant.
#[verifier::spinoff_prover]
fn sym_lea_addr(a: &mut Arena, stk: u64, m: &MS, mm: Mem, l: u64) -> (t: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), 1 <= l <= 15, m.pc + l <= u64::MAX,
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(old(a).ns@, q, lay, s0, *m, stk, s)
            ==> val(final(a).ns@, q, t) == ea(at_rip(s, wrap(s.rip + l)), mm, wrap(s.rip + l)),
{
    hide(op_val);
    hide(mrel);
    let ghost a0 = *a;
    let next = m.pc + l;
    if mm.rip {
        let b = intern(a, Node::Var(V_BASE));
        let ghost ab = *a;
        let k = next.wrapping_add(i2u(mm.disp));
        let t = bin_c(a, Op::Add, b, k, FUEL);
        proof {
            lemma_ext_trans(a0, ab, *a);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, *m, stk, s)
                implies val(a.ns@, q, t) == ea(at_rip(s, wrap(s.rip + l)), mm, wrap(s.rip + l)) by {
                lemma_rip_ea(q, lay, s0, a0.ns@, *m, stk, s, l, mm.disp, k);
                assert(val(ab.ns@, q, b) == lay.base);
                reveal(op_val);
            }
        }
        t
    } else {
        let t = sym_ea(a, stk, m, mm);
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, *m, stk, s)
                implies val(a.ns@, q, t) == ea(at_rip(s, wrap(s.rip + l)), mm, wrap(s.rip + l)) by {
                let s1 = at_rip(s, wrap(s.rip + l));
                assert(rel(a0.ns@, q, lay, s0, *m, stk, s1)) by { reveal(mrel); }
            }
        }
        t
    }
}

proof fn lemma_rip_ea(q: Rho, lay: Layout, s0: MState, ns: Seq<Node>, m: MS, stk: u64, s: MState, l: u64, disp: i64, k: u64)
    requires
        pre(ns, q, lay, s0, m, stk, s), m.pc + l <= u64::MAX, k == wrap((m.pc + l) + wrap(disp as int)),
    ensures
        q.vars.len() >= V_CUT, q.vars[0] == lay.base,
        wrap(lay.base + k) == wrap(wrap(s.rip + l) + disp),
{
    let next = m.pc + l;
    lemma_next(lay.base, m.pc, l as nat);
    lemma_add_wrap_r(next as int, disp as int);
    lemma_add_wrap_r(lay.base as int, next + disp);
    lemma_add_wrap_l(lay.base + next, disp as int);
}

#[verifier::spinoff_prover]
pub fn sym_lea(a: &mut Arena, stk: u64, m: &mut MS, w: Width, dst: Gpr, mm: Mem, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Lea { w, dst, m: mm }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(exec_instr);
    hide(doit);
    hide(mrel);
    hide(sl_vals);
    hide(write_opnd);
    hide(ea);
    if matches!(w, Width::W16) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let next = m.pc + l;
    let t = sym_lea_addr(a, stk, m, mm, l);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let wr = match sym_write(a, stk, m, Opnd::Reg(dst), w, t) { Some(x) => x, None => return None };
    let ghost m1 = *m;
    m.pc = next;
    proof {
        lemma_ext_trans(a0, a1, *a);
    }
    let ev: Vec<SL> = Vec::new();
    proof {
        let i = Instr::Lea { w, dst, m: mm };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let v = val(a1.ns@, q, t);
            assert(v == ea(s1, mm, s1.rip));
            let out = write_opnd(s1, Opnd::Reg(dst), w, v, s1.rip);
            assert(out is Some);
            let (s2, wl) = out->Some_0;
            assert(wl =~= Seq::<Leak>::empty());
            assert(rel(a.ns@, q, lay, s0, m1, stk, s2));
            lemma_exec_lea(lay.fs, w, dst, mm, s1, v, s2, wl);
            assert(sl_vals(a.ns@, q, ev@) =~= wl) by { reveal(sl_vals); }
            crate::tv_step_cc::lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((Go::On, None, ev))
}

} // verus!
