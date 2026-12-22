//! `tv_step`'s CALL, direct or through a register or memory whose value the path's facts fix (a GOT slot, `tv_rom`): the return address is
//! pushed and the machine is at the target, an image offset. What the callee does is not looked at here: `tv_call` puts a row's claim in its place.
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
use crate::tv_mx::simp;
use crate::tv_step::Go;
#[cfg(verus_keep_ghost)]
use crate::tv_step::rebased;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::{eff_at, lemma_minus8};
use crate::tv_step_opnd::*;
use crate::tv_step_rg::*;
use crate::tv_step_ro::off_base;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ro::lemma_transfers_vt;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `s` with `x` pushed.
pub open spec fn after_push(s: MState, x: u64) -> MState {
    let ad = wrap(s.gpr[4] - 8);
    MState { mem: put_bytes(s.mem, ad, 8, x as nat), gpr: s.gpr.update(4, ad), ..s }
}

/// `m1` describes what `m0` does with term `t` pushed; `d` is the slot's address.
pub open spec fn pushed(stk: u64, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, t: usize, d: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m0, stk, s) ==> {
        &&& val(n1, q, d) == wrap(s.gpr[4] - 8) && writable(s, wrap(s.gpr[4] - 8), 8)
        &&& rel(n1, q, lay, s0, m1, stk, after_push(s, val(n0, q, t)))
    }
}

#[verifier::spinoff_prover]
pub fn push_term(a: &mut Arena, stk: u64, m: &mut MS, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), old(a).has(t),
    ensures
        r matches Some(d) ==> final(a).wf() && ext(*old(a), *final(a)) && ms_in(final(a).ns@, stk, *final(m)) && final(a).has(d)
            && pushed(stk, old(a).ns@, *old(m), final(a).ns@, *final(m), t, d),
{
    hide(op_val);
    let ghost a0 = *a;
    let ghost m0 = *m;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let down = bin_c(a, Op::Add, m.g[4], 0xffff_ffff_ffff_fff8, FUEL);
    let ghost a2 = *a;
    proof { lemma_rel_ext(a0, a2, stk, m0); }
    let c = resolve(a, down)?;
    if !sym_store(a, stk, m, c, 8, t) { return None; }
    let ghost a3 = *a;
    let ghost m2 = *m;
    proof { assert(a3.has(down)); }
    write_reg(a, stk, m, Gpr::Rsp, Width::W8, false, down);
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a2, a3);
        lemma_ext(a3, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) implies {
            &&& val(a.ns@, q, down) == wrap(s.gpr[4] - 8) && writable(s, wrap(s.gpr[4] - 8), 8)
            &&& rel(a.ns@, q, lay, s0, *m, stk, after_push(s, val(a0.ns@, q, t)))
        } by { lemma_push_term(a0, a2, a3, *a, m0, m2, *m, stk, t, down, c, q, lay, s0, s); }
    }
    Some(down)
}

#[verifier::spinoff_prover]
proof fn lemma_push_term(a0: Arena, a2: Arena, a3: Arena, a: Arena, m0: MS, m2: MS, m1: MS, stk: u64, t: usize, down: usize, c: u64, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a2), ext(a2, a3), ext(a3, a), a0.has(t), a2.has(down), m0.g@.len() == 16, rel(a0.ns@, q, lay, s0, m0, stk, s), rel(a2.ns@, q, lay, s0, m0, stk, s),
        val(a2.ns@, q, down) == op_val(Op::Add, val(a0.ns@, q, m0.g@[4]), 0xffff_ffff_ffff_fff8),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a2.ns@, q, down) == wrap(q.vars[3] + c),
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
    ensures
        val(a.ns@, q, down) == wrap(s.gpr[4] - 8), writable(s, wrap(s.gpr[4] - 8), 8), rel(a.ns@, q, lay, s0, m1, stk, after_push(s, val(a0.ns@, q, t))),
{
    hide(mrel);
    hide(writable);
    hide(put_bytes);
    hide(op_val);
    lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
    lemma_minus8(s.gpr[4]);
    lemma_ext_val(a0, a2, q, t);
    lemma_ext_val(a2, a3, q, down);
    lemma_ext_trans(a2, a3, a);
    lemma_ext_val(a2, a, q, down);
    assert(s.gpr[4] == val(a0.ns@, q, m0.g@[4]));
    let ad = val(a2.ns@, q, down);
    assert(ad == wrap(s.gpr[4] - 8) && ad == wrap(lay.rsp + c));
    let y = val(a0.ns@, q, t) as nat;
    let s3 = MState { mem: put_bytes(s.mem, ad, 8, y), ..s };
    assert(writable(s, ad, 8) && rel(a3.ns@, q, lay, s0, m2, stk, s3));
    assert(merged(s3.gpr[4], Width::W8, false, ad) == ad);
    assert(rel(a.ns@, q, lay, s0, m1, stk, MState { gpr: s3.gpr.update(4, ad), ..s3 }));
}

/// CALL, from what its target reads.
proof fn lemma_exec_call(fs: u64, t: Target, s: MState, x: u64, rl: Seq<Leak>)
    requires state_ok(s), target_of(t, s) == Some((x, rl)), writable(s, wrap(s.gpr[4] - 8), 8),
    ensures ({
        let i = Instr::Call { t };
        &&& exec_instr(fs, i, s) == Some((MState { rip: x, ..after_push(s, s.rip) }, rl + seq![Leak::Wr(wrap(s.gpr[4] - 8), 8)])) && !doit(i)
        &&& data_operands(i, s) == if t is Ind { seq![x] } else { seq![] }
    }),
{
    hide(read_opnd);
    hide(writable);
    hide(put_bytes);
    let ad = wrap(s.gpr[4] - 8);
    assert(s.gpr.update(4, ad).update(4, ad) =~= s.gpr.update(4, ad));
}

/// What the target reads: its value's term, and its address if it is in memory.
#[verifier::spinoff_prover]
fn target(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, t: Target, l: u64) -> (r: Option<(u64, Option<usize>, Option<usize>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), 1 <= l <= 15, m.pc + l <= u64::MAX,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((c, x, ad)) ==> (x is Some <==> t is Ind) && (x matches Some(i) ==> final(a).has(i)) && (ad matches Some(i) ==> final(a).has(i))
            && targets(gs@, fs@, old(a).ns@, *m, final(a).ns@, stk, t, l, c, x, ad),
{
    hide(op_val);
    hide(read_opnd);
    let o = match t { Target::Direct(c) => { proof { lemma_ext(*a, *a); } return Some((c, None, None)) }, Target::Ind(o) => o };
    let ghost a0 = *a;
    let (t1, ad) = if off_stack(a, stk, m, o) {
        match o {
            Opnd::Mem(mm) => match sym_rg_read(a, stk, gs, fs, m, mm, Width::W8, m.pc + l) { Some((t, ad)) => (t, Some(ad)), None => return None },
            _ => return None,
        }
    } else {
        match sym_read(a, stk, m, o, Width::W8) { Some(x) => x, None => return None }
    };
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let u = simp(a, fs, t1, 32);
    let c = match off_base(a, u) { Some(c) => c, None => return None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && #[trigger] pre(a0.ns@, q, lay, s0, *m, stk, s)
            implies target_at(a.ns@, q, lay, t, l, c, Some(t1), ad, at_rip(s, wrap(s.rip + l))) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, *m, stk, s, wrap(s.rip + l));
            lemma_next(lay.base, m.pc, l as nat);
            let x = val(a1.ns@, q, t1);
            let rl = rd_ev(a1.ns@, q, ad, 8);
            assert(read_opnd(s1, o, Width::W8, s1.rip) == Some((x, rl))) by {
                if ad is Some { assert(rl =~= seq![Leak::Rd(val(a1.ns@, q, ad->Some_0), 8)]); }
            }
            assert(q.vars.len() >= V_CUT && q.vars[0] == lay.base) by { lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s1); }
            assert(val(a.ns@, q, u) == x);
            lemma_ext_val(a1, *a, q, t1);
            if let Some(r) = ad { lemma_ext_val(a1, *a, q, r); }
        }
    }
    Some((c, Some(t1), ad))
}

/// In `s1`, at the next instruction, target `t` is image offset `c`, read as `x` from `ad`.
pub open spec fn target_at(ns: Seq<Node>, q: Rho, lay: Layout, t: Target, l: u64, c: u64, x: Option<usize>, ad: Option<usize>, s1: MState) -> bool {
    target_of(rebased(lay.base, Instr::Call { t })->Call_t, s1) == Some((wrap(lay.base + c), rd_ev(ns, q, ad, 8))) && (x matches Some(i) ==> val(ns, q, i) == wrap(lay.base + c))
}

pub open spec fn targets(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m: MS, n1: Seq<Node>, stk: u64, t: Target, l: u64, c: u64, x: Option<usize>, ad: Option<usize>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(n0, q, fs) && #[trigger] pre(n0, q, lay, s0, m, stk, s)
        ==> target_at(n1, q, lay, t, l, c, x, ad, at_rip(s, wrap(s.rip + l)))
}

/// **CALL**, to an address in the image.
#[verifier::spinoff_prover]
pub fn sym_call(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, t: Target, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@) && go is On
            &&& crate::tv_step::transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Call { t }, l as nat, go, ls@)
        },
{
    hide(op_val);
    hide(crate::tv_step::transfers);
    hide(targets);
    hide(pushed);
    let ghost (a0, m0) = (*a, *m);
    let (c, x, ad) = match target(a, stk, gs, fs, m, t, l) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    let pc = m.pc;
    let b = intern(a, Node::Var(V_BASE));
    let ghost ab = *a;
    let ra = bin_c(a, Op::Add, b, pc + l, FUEL);
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a0, a1, ab);
        lemma_ext_trans(a0, ab, a2);
        lemma_ext_trans(a1, ab, a2);
        lemma_rel_ext(a0, a2, stk, m0);
    }
    let d = match push_term(a, stk, m, ra) { Some(d) => d, None => return None };
    let ghost m1 = *m;
    m.pc = c;
    let mut v: Vec<usize> = Vec::new();
    if let Some(i) = x { v.push(i); }
    let ev = evs(ad, Some(d), 8, Ghost(a.ns@));
    let ghost gev = ev@;
    let mut ls: Vec<SL> = Vec::new();
    ls.push(SL::Pc(pc));
    let ghost gv = v;
    ls.push(SL::Vt(v));
    let mut rest = ev;
    ls.append(&mut rest);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        assert(ls@ =~= seq![SL::Pc(pc), SL::Vt(gv)] + gev);
        assert(sls_in(a.ns@, ls@)) by {
            assert forall|k: int| 0 <= k < ls@.len() implies sl_in(a.ns@, #[trigger] ls@[k]) by { if k >= 2 { assert(ls@[k] == gev[k - 2]); } }
        }
        let i = Instr::Call { t };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, Some(gv), gev, q, lay, s0, s) by {
            assert(val(a2.ns@, q, ra) == wrap(lay.base + (pc + l))) by {
                reveal(op_val);
                lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, s.rip);
                lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, MState { rip: s.rip, ..s });
            }
            lemma_call_eff(gs@, fs@, a0, a1, a2, *a, m0, m1, *m, stk, t, l, c, x, ad, ra, d, gv, gev, q, lay, s0, s);
        }
        lemma_transfers_vt(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, i, l as nat, gv, gev, ls@);
    }
    Some((Go::On, ls))
}

#[verifier::spinoff_prover]
proof fn lemma_call_eff(gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, a1: Arena, a2: Arena, a: Arena, m0: MS, m1: MS, m: MS, stk: u64, t: Target, l: u64, c: u64, x: Option<usize>, ad: Option<usize>,
    ra: usize, d: usize, v: Vec<usize>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a2), ext(a1, a), ext(a2, a), a2.has(ra), x is Some <==> t is Ind, x matches Some(i) ==> a1.has(i), ad matches Some(i) ==> a1.has(i),
        targets(gs, fs, a0.ns@, m0, a1.ns@, stk, t, l, c, x, ad), pushed(stk, a2.ns@, m0, a.ns@, m1, ra, d),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) ==> rel(a2.ns@, q, lay, s0, m0, stk, s),
        val(a2.ns@, q, ra) == wrap(lay.base + (m0.pc + l)), 1 <= l <= 15, m0.pc + l <= u64::MAX,
        m == (MS { pc: c, ..m1 }), v@ == (match x { Some(i) => seq![i], None => Seq::<usize>::empty() }),
        sl_vals(a.ns@, q, ev) == rd_ev(a.ns@, q, ad, 8) + seq![Leak::Wr(val(a.ns@, q, d), 8)],
        q.gs == gs, facts_ok(a0.ns@, q, fs), pre(a0.ns@, q, lay, s0, m0, stk, s),
    ensures eff_at(a.ns@, m, Instr::Call { t }, l as nat, Go::On, Some(v), ev, q, lay, s0, s),
{
    hide(mrel);
    hide(read_opnd);
    hide(writable);
    hide(put_bytes);
    hide(exec_instr);
    hide(data_operands);
    let s1 = at_rip(s, wrap(s.rip + l));
    lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
    assert(target_at(a1.ns@, q, lay, t, l, c, x, ad, s1));
    lemma_next(lay.base, m0.pc, l as nat);
    assert(s1.rip == val(a2.ns@, q, ra));
    lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s1);
    assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
    let t2 = rebased(lay.base, Instr::Call { t })->Call_t;
    let (to, rl) = (wrap(lay.base + c), rd_ev(a1.ns@, q, ad, 8));
    lemma_exec_call(lay.fs, t2, s1, to, rl);
    let p = after_push(s1, s1.rip);
    assert(rel(a.ns@, q, lay, s0, m1, stk, p));
    lemma_rel_pc(a.ns@, q, lay, s0, m1, stk, p, c);
    lemma_rel_facts(a.ns@, q, lay, s0, m, stk, p);
    assert(rel(a.ns@, q, lay, s0, m, stk, MState { rip: to, ..p }));
    if let Some(r) = ad { lemma_ext_val(a1, a, q, r); }
    if let Some(r) = x { lemma_ext_val(a1, a, q, r); }
    assert(vals(a.ns@, q, v@) =~= if t is Ind { seq![to] } else { seq![] });
}

} // verus!
