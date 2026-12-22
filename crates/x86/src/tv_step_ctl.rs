//! `tv_step`'s control transfers and stack moves: Jcc, direct JMP, RET, NOP, PUSH, POP.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped};
use crate::tv_step::Go;
use crate::tv_step_base::*;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// What `eff` asks of one instruction, at one state.
pub open spec fn eff_at(n1: Seq<Node>, m1: MS, i: Instr, l: nat, go: Go, vt: Option<Vec<usize>>, ev: Seq<SL>, q: Rho, lay: Layout,
    s0: MState, s: MState) -> bool {
    let i2 = rebased(lay.base, i);
    let s1 = at_rip(s, wrap(s.rip + l));
    &&& exec_instr(lay.fs, i2, s1) matches Some((s2, tr)) && tr == sl_vals(n1, q, ev) && stepped(n1, q, lay, s0, m1, go, s2)
    &&& doit(i2) <==> vt is None
    &&& vt matches Some(v) ==> data_operands(i2, s1) == vals(n1, q, v@)
}

/// Writing `rsp`'s own value changes nothing.
proof fn lemma_rsp_rip(s: MState, rip: u64)
    requires s.gpr.len() == 16,
    ensures with_rsp_rip(s, rsp_of(s), rip) == (MState { rip, ..s }),
{
    assert(s.gpr.update(4, s.gpr[4]) =~= s.gpr);
}

fn no_ids() -> (r: Vec<usize>)
    ensures r@ == Seq::<usize>::empty(),
{
    Vec::new()
}

#[verifier::spinoff_prover]
pub fn sym_jcc(a: &mut Arena, stk: u64, m: &mut MS, c: Cond, t: u64, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Jcc { c, t }, l as nat, go, vt, ev@),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    let k = cond_term(a, m.fl, c)?;
    let next = m.pc + l;
    m.pc = next;
    let mut v = no_ids();
    v.push(k);
    let go = Go::Br { c: k, t, f: next };
    let ev: Vec<SL> = Vec::new();
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        let i = Instr::Jcc { c, t };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, go, Some(v), ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a.ns@, q, lay, s0, *m, stk, s1));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags));
            let b = cond(c, s.flags)->Some_0;
            let rip: u64 = if b { wrap(lay.base + t) } else { s1.rip };
            lemma_rsp_rip(s1, rip);
            let s2 = MState { rip, ..s1 };
            assert(rel(a.ns@, q, lay, s0, *m, stk, s2));
            lemma_next(lay.base, m0.pc, l as nat);
            assert(sl_vals(a.ns@, q, ev@) =~= Seq::<Leak>::empty());
            assert(vals(a.ns@, q, v@) =~= seq![jcc_dir(cond(c, s1.flags))]);
        }
    }
    Some((go, Some(v), ev))
}

/// A direct JMP (`t` an image offset) or a NOP (`t` the next one): no access, and no data.
#[verifier::spinoff_prover]
pub fn sym_jmp(a: &mut Arena, stk: u64, m: &mut MS, t: u64, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Jmp { t: Target::Direct(t) }, l as nat, go, vt, ev@),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    m.pc = t;
    let v = no_ids();
    let ev: Vec<SL> = Vec::new();
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        let i = Instr::Jmp { t: Target::Direct(t) };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, Some(v), ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a.ns@, q, lay, s0, *m, stk, s1));
            let rip = wrap(lay.base + t);
            lemma_rsp_rip(s1, rip);
            let s2 = MState { rip, ..s1 };
            assert(rel(a.ns@, q, lay, s0, *m, stk, s2));
            assert(sl_vals(a.ns@, q, ev@) =~= Seq::<Leak>::empty());
            assert(vals(a.ns@, q, v@) =~= Seq::<u64>::empty());
        }
    }
    Some((Go::On, Some(v), ev))
}

#[verifier::spinoff_prover]
pub fn sym_nop(a: &mut Arena, stk: u64, m: &mut MS, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Nop, l as nat, go, vt, ev@),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    m.pc = m.pc + l;
    let v = no_ids();
    let ev: Vec<SL> = Vec::new();
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, Instr::Nop, l as nat, Go::On, Some(v), ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a.ns@, q, lay, s0, *m, stk, s1));
            lemma_next(lay.base, m0.pc, l as nat);
            assert(sl_vals(a.ns@, q, ev@) =~= Seq::<Leak>::empty());
            assert(vals(a.ns@, q, v@) =~= Seq::<u64>::empty());
        }
    }
    Some((Go::On, Some(v), ev))
}

/// RET at the entry's `rsp`.
/// PUSH, from what its operand reads and a writable slot.
proof fn lemma_exec_push(fs: u64, src: Opnd, s: MState, x: u64, rl: Seq<Leak>, ad: u64)
    requires
        state_ok(s), read_opnd(s, src, Width::W8, s.rip) == Some((x, rl)), ad == wrap(s.gpr[4] - 8), writable(s, ad, 8),
    ensures
        exec_ctl(fs, Instr::Push { src }, s) == Some((
            MState { mem: put_bytes(s.mem, ad, 8, x as nat), gpr: s.gpr.update(4, ad), ..s },
            rl + seq![Leak::Wr(ad, 8)],
        )),
{
    hide(read_opnd);
    hide(writable);
    hide(put_bytes);
}

/// RET, from a mapped return address.
proof fn lemma_exec_ret(fs: u64, s: MState, ret: u64, up: u64)
    requires state_ok(s), mapped(s, s.gpr[4], 8), le_bytes(s.mem, s.gpr[4], 8) == ret, up == wrap(s.gpr[4] + 8),
    ensures
        exec_ctl(fs, Instr::Ret, s) == Some((MState { rip: ret, gpr: s.gpr.update(4, up), ..s }, seq![Leak::Rd(s.gpr[4], 8)])),
{
    hide(mapped);
    hide(le_bytes);
    assert(s.gpr.update(4, up).update(4, up) =~= s.gpr.update(4, up));
}

/// POP to a register, from a mapped slot.
proof fn lemma_exec_pop(fs: u64, r: Gpr, s: MState, v: u64, up: u64)
    requires state_ok(s), mapped(s, s.gpr[4], 8), le_bytes(s.mem, s.gpr[4], 8) == v, up == wrap(s.gpr[4] + 8),
    ensures
        exec_ctl(fs, Instr::Pop { dst: Opnd::Reg(r) }, s) == Some((
            MState { gpr: s.gpr.update(4, up).update(gpr_index(r) as int, v), ..s },
            seq![Leak::Rd(s.gpr[4], 8)],
        )),
{
    hide(mapped);
    hide(le_bytes);
    assert(seq![Leak::Rd(s.gpr[4], 8)] + Seq::<Leak>::empty() =~= seq![Leak::Rd(s.gpr[4], 8)]);
}

#[verifier::spinoff_prover]
proof fn lemma_ret(a0: Arena, a1: Arena, a: Arena, m0: MS, m1: MS, m: MS, stk: u64, l: u64, sp: usize, c: u64, up: usize,
    v: Vec<usize>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        pre(a0.ns@, q, lay, s0, m0, stk, s), ext(a0, a1), ext(a0, a), 1 <= l <= 15, m0.pc + l <= u64::MAX,
        sp == m0.g@[4], a0.has(sp), c == 0, v@.len() == 0,
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a0.ns@, q, sp) == wrap(q.vars[3] + c),
        forall|q: Rho| #[trigger] val(a1.ns@, q, up) == op_val(Op::Add, val(a0.ns@, q, sp), 8),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64|
            #![trigger rel(a1.ns@, q, lay, s0, m0, stk, s), merged(s.gpr[4], Width::W8, false, x)]
            rel(a1.ns@, q, lay, s0, m0, stk, s) && x == val(a1.ns@, q, up) ==> rel(a.ns@, q, lay, s0, m1, stk,
                MState { gpr: s.gpr.update(4, merged(s.gpr[4], Width::W8, false, x)), ..s }),
        m == (MS { pc: m.pc, ..m1 }),
        rel(a0.ns@, q, lay, s0, m0, stk, at_rip(s, wrap(s.rip + l))) ==> rel(a1.ns@, q, lay, s0, m0, stk, at_rip(s, wrap(s.rip + l))),
        forall|m: Seq<Node>, q: Rho| #[trigger] sl_vals(m, q, ev) == rd_ev(m, q, Some(sp), 8) + wr_ev(m, q, None, 8),
    ensures eff_at(a.ns@, m, Instr::Ret, l as nat, Go::Ret, Some(v), ev, q, lay, s0, s),
{
    hide(mrel);
    hide(mem_rel);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    hide(put_bytes);
    hide(op_val);
    hide(exec_ctl);
    lemma_ext(a0, a);
    let s1 = at_rip(s, wrap(s.rip + l));
    lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
    assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
    lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s1);
    let rsp = s.gpr[4];
    assert(rsp == val(a0.ns@, q, m0.g@[4]));
    assert(q.vars[3] == lay.rsp);
    assert(rsp == lay.rsp) by { assert(val(a0.ns@, q, sp) == wrap(q.vars[3] + c)); }
    assert(le_bytes(s1.mem, lay.rsp, 8) == lay.ret && mapped(s1, lay.rsp, 8)) by {
        lemma_ret_slot(q, lay, s0, s1);
    }
    let x = val(a1.ns@, q, up);
    assert(x == wrap(rsp + 8)) by { reveal(op_val); }
    let s3 = MState { gpr: s1.gpr.update(4, x), ..s1 };
    assert(merged(s1.gpr[4], Width::W8, false, x) == x);
    assert(rel(a.ns@, q, lay, s0, m1, stk, s3));
    lemma_rel_pc(a.ns@, q, lay, s0, m1, stk, s3, m.pc);
    lemma_rel_facts(a.ns@, q, lay, s0, m, stk, s3);
    let s2 = MState { rip: lay.ret, ..s3 };
    assert(rel(a.ns@, q, lay, s0, m, stk, s2));
    lemma_exec_ret(lay.fs, s1, lay.ret, x);
    assert(val(a.ns@, q, sp) == rsp) by { assert(a0.has(sp)); }
    assert(sl_vals(a.ns@, q, ev) =~= seq![Leak::Rd(rsp, 8)]);
    assert(vals(a.ns@, q, v@) =~= Seq::<u64>::empty());
}

#[verifier::spinoff_prover]
pub fn sym_ret(a: &mut Arena, stk: u64, m: &mut MS, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Ret, l as nat, go, vt, ev@),
{
    hide(op_val);
    let ghost a0 = *a;
    let ghost m0 = *m;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let sp = m.g[4];
    let c = resolve(a, sp)?;
    if c != 0 {
        return None;
    }
    let up = bin_c(a, Op::Add, sp, 8, FUEL);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    write_reg(a, stk, m, Gpr::Rsp, Width::W8, false, up);
    let ghost m1 = *m;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a0, *a);
    }
    let v = no_ids();
    let ev = evs(Some(sp), None, 8, Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, Instr::Ret, l as nat, Go::Ret, Some(v), ev@, q, lay, s0, s) by {
            lemma_ret(a0, a1, *a, m0, m1, *m, stk, l, sp, c, up, v, ev@, q, lay, s0, s);
        }
    }
    Some((Go::Ret, Some(v), ev))
}

/// The return address stays at the entry's `rsp`.
proof fn lemma_ret_slot(q: Rho, lay: Layout, s0: MState, s: MState)
    requires mem_rel(lay, s0, s), same_off(q.gs, q.may, lay, s0, s.mem), may_ok(q.may, lay, s0), rgs_ok(q.gs, lay, s0),
    ensures le_bytes(s.mem, lay.rsp, 8) == lay.ret, mapped(s, lay.rsp, 8),
{
    let ad = lay.rsp;
    assert forall|j: int| 0 <= j < 8 implies s.mem.dom().contains(#[trigger] wrap(ad + j)) && s.mem[wrap(ad + j)] == s0.mem[wrap(ad + j)] by {
        assert(wrap(ad + j) == ad + j);
        assert(s0.mem.dom().contains((ad + j) as u64));
        assert(!own(lay, (ad + j) as u64));
        if xset(q.gs, s0, (ad + j) as u64) { lemma_xset(q.gs, lay, s0, (ad + j) as u64); }
        if q.may.contains(((ad + j) as u64, true)) { let b = (ad + j) as u64; assert(!(lay.rsp <= b && b < lay.rsp + 8)); }
    }
    crate::mem_run::lemma_le_same(s.mem, s0.mem, ad, 8);
}

/// Adding the pattern of -8 takes eight off.
pub proof fn lemma_minus8(x: u64)
    ensures op_val(Op::Add, x, 0xffff_ffff_ffff_fff8) == wrap(x - 8),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_mod_once(x - 8, m);
    lemma_mod_once(x + 0xffff_ffff_ffff_fff8, m);
}

/// The terms of a PUSH read the same in every arena it grew, and the address is eight below `rsp`.
#[verifier::spinoff_prover]
proof fn lemma_push_vals(a0: Arena, a1: Arena, a2: Arena, a3: Arena, a: Arena, m0: MS, t: usize, rd: Option<usize>, down: usize,
    c: u64, q: Rho, lay: Layout, rsp: u64)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), ext(a1, a), ext(a2, a), m0.g@.len() == 16, a0.has(m0.g@[4]), a1.has(t), a2.has(down),
        rd matches Some(r) ==> a1.has(r), rsp == val(a0.ns@, q, m0.g@[4]), q.vars.len() >= V_CUT, q.vars[3] == lay.rsp,
        val(a2.ns@, q, down) == op_val(Op::Add, val(a1.ns@, q, m0.g@[4]), 0xffff_ffff_ffff_fff8),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a2.ns@, q, down) == wrap(q.vars[3] + c),
    ensures
        val(a2.ns@, q, down) == wrap(rsp - 8), val(a2.ns@, q, down) == wrap(lay.rsp + c),
        val(a3.ns@, q, down) == val(a2.ns@, q, down), val(a.ns@, q, down) == val(a2.ns@, q, down),
        val(a2.ns@, q, t) == val(a1.ns@, q, t),
        rd_ev(a.ns@, q, rd, 8) == rd_ev(a1.ns@, q, rd, 8),
{
    hide(wrap);
    hide(op_val);
    lemma_minus8(rsp);
    lemma_ext_val(a0, a1, q, m0.g@[4]);
    lemma_ext_val(a1, a2, q, t);
    lemma_ext_val(a2, a3, q, down);
    lemma_ext_val(a2, a, q, down);
    if let Some(r) = rd {
        lemma_ext_val(a1, a, q, r);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_push(a2: Arena, a3: Arena, a: Arena, m0: MS, m2: MS, m1: MS, m: MS, stk: u64, l: u64, src: Opnd, t: usize,
    down: usize, c: u64, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState, x: u64, rl: Seq<Leak>)
    requires
        1 <= l <= 15, m0.pc + l <= u64::MAX, m == (MS { pc: m.pc, ..m1 }), m.pc == m0.pc + l,
        s.rip == wrap(lay.base + m0.pc), q.vars.len() >= V_CUT,
        ({
            let s1 = at_rip(s, wrap(s.rip + l));
            &&& rel(a2.ns@, q, lay, s0, m0, stk, s1)
            &&& read_opnd(s1, src, Width::W8, s1.rip) == Some((x, rl))
        }),
        val(a2.ns@, q, t) == x,
        val(a2.ns@, q, down) == wrap(s.gpr[4] - 8), val(a2.ns@, q, down) == wrap(lay.rsp + c),
        val(a3.ns@, q, down) == val(a2.ns@, q, down),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, y: nat|
            #![trigger rel(a2.ns@, q, lay, s0, m0, stk, s), put_bytes(s.mem, wrap(lay.rsp + c), 8, y)]
            rel(a2.ns@, q, lay, s0, m0, stk, s) && y % bmod(8) == val(a2.ns@, q, t) as nat % bmod(8) ==> {
                let ad = wrap(lay.rsp + c);
                writable(s, ad, 8) && rel(a3.ns@, q, lay, s0, m2, stk, MState { mem: put_bytes(s.mem, ad, 8, y), ..s })
            },
        forall|q: Rho, lay: Layout, s0: MState, s: MState, y: u64|
            #![trigger rel(a3.ns@, q, lay, s0, m2, stk, s), merged(s.gpr[4], Width::W8, false, y)]
            rel(a3.ns@, q, lay, s0, m2, stk, s) && y == val(a3.ns@, q, down) ==> rel(a.ns@, q, lay, s0, m1, stk,
                MState { gpr: s.gpr.update(4, merged(s.gpr[4], Width::W8, false, y)), ..s }),
        sl_vals(a.ns@, q, ev) == rl + seq![Leak::Wr(val(a2.ns@, q, down), 8)],
    ensures eff_at(a.ns@, m, Instr::Push { src }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(mem_rel);
    hide(writable);
    hide(put_bytes);
    hide(read_opnd);
    hide(sl_vals);
    hide(exec_ctl);
    let s1 = at_rip(s, wrap(s.rip + l));
    lemma_rel_facts(a2.ns@, q, lay, s0, m0, stk, s1);
    let ad = val(a2.ns@, q, down);
    let y = x as nat;
    let mem2 = put_bytes(s1.mem, ad, 8, y);
    let s3 = MState { mem: mem2, ..s1 };
    assert(writable(s1, ad, 8) && rel(a3.ns@, q, lay, s0, m2, stk, s3));
    let s2 = MState { gpr: s3.gpr.update(4, ad), ..s3 };
    assert(merged(s3.gpr[4], Width::W8, false, ad) == ad);
    assert(rel(a.ns@, q, lay, s0, m1, stk, s2));
    lemma_rel_pc(a.ns@, q, lay, s0, m1, stk, s2, m.pc);
    lemma_exec_push(lay.fs, src, s1, x, rl, ad);
    lemma_next(lay.base, m0.pc, l as nat);
}

#[verifier::spinoff_prover]
pub fn sym_push(a: &mut Arena, stk: u64, m: &mut MS, src: Opnd, l: u64) -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Push { src }, l as nat, go, vt, ev@),
{
    hide(op_val);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (t, rd) = sym_read(a, stk, m, src, Width::W8)?;
    let ghost a1 = *a;
    proof {
        lemma_rel_ext(a0, a1, stk, m0);
        assert(m.g@[4] < a.ns@.len());
    }
    let down = bin_c(a, Op::Add, m.g[4], 0xffff_ffff_ffff_fff8, FUEL);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let c = resolve(a, down)?;
    if !sym_store(a, stk, m, c, 8, t) {
        return None;
    }
    let ghost a3 = *a;
    let ghost m2 = *m;
    proof { assert(a3.has(down)); }
    write_reg(a, stk, m, Gpr::Rsp, Width::W8, false, down);
    let ghost m1 = *m;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a1, a2);
        lemma_ext(a2, a3);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
    }
    let ev = evs(rd, Some(down), 8, Ghost(a.ns@));
    proof {
        let i = Instr::Push { src };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a1, a2, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s1);
            lemma_push_vals(a0, a1, a2, a3, *a, m0, t, rd, down, c, q, lay, s.gpr[4]);
            let x = val(a1.ns@, q, t);
            let rl = rd_ev(a1.ns@, q, rd, 8);
            assert(read_opnd(s1, src, Width::W8, s1.rip) == Some((x, rl)));
            lemma_push(a2, a3, *a, m0, m2, m1, *m, stk, l, src, t, down, c, ev@, q, lay, s0, s, x, rl);
        }
    }
    Some((Go::On, None, ev))
}

/// POP to a register.
#[verifier::spinoff_prover]
pub fn sym_pop(a: &mut Arena, stk: u64, m: &mut MS, r: Gpr, l: u64) -> (res: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        res matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Pop { dst: Opnd::Reg(r) }, l as nat, go, vt, ev@),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let sp = m.g[4];
    let c = resolve(a, sp)?;
    let t = sym_load(a, stk, m, c, 8)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let up = bin_c(a, Op::Add, sp, 8, FUEL);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    write_reg(a, stk, m, Gpr::Rsp, Width::W8, false, up);
    let ghost a3 = *a;
    let ghost m2 = *m;
    proof { assert(a2.has(t)) by { assert(a1.has(t)); } }
    write_reg(a, stk, m, r, Width::W8, false, t);
    let ghost m1 = *m;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a1, a2);
        lemma_ext(a2, a3);
        lemma_ext(a0, *a);
    }
    let ev = evs(Some(sp), None, 8, Ghost(a.ns@));
    proof {
        let i = Instr::Pop { dst: Opnd::Reg(r) };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let rsp = s1.gpr[4];
            assert(rsp == val(a0.ns@, q, m0.g@[4]));
            assert(rsp == wrap(lay.rsp + c)) by { assert(q.vars[3] == lay.rsp); }
            let v = val(a1.ns@, q, t);
            assert(mapped(s1, rsp, 8) && le_bytes(s1.mem, rsp, 8) == v);
            let x = val(a2.ns@, q, up);
            assert(x == wrap(rsp + 8)) by { reveal(op_val); assert(a0.has(m0.g@[4])); assert(a1.has(sp)); }
            let s3 = MState { gpr: s1.gpr.update(4, x), ..s1 };
            assert(merged(s1.gpr[4], Width::W8, false, x) == x);
            assert(rel(a3.ns@, q, lay, s0, m2, stk, s3));
            let k = gpr_index(r) as int;
            let s2 = MState { gpr: s3.gpr.update(k, v), ..s3 };
            assert(val(a3.ns@, q, t) == v) by { assert(a1.has(t)); assert(a2.has(t)); }
            assert(merged(s3.gpr[k], Width::W8, false, v) == v);
            assert(rel(a.ns@, q, lay, s0, m1, stk, s2));
            assert(rel(a.ns@, q, lay, s0, *m, stk, s2));
            lemma_exec_pop(lay.fs, r, s1, v, x);
            lemma_next(lay.base, m0.pc, l as nat);
            assert(val(a.ns@, q, sp) == rsp) by { assert(a0.has(sp)); }
            assert(sl_vals(a.ns@, q, ev@) =~= seq![Leak::Rd(rsp, 8)]);
        }
    }
    Some((Go::On, None, ev))
}

} // verus!
