//! SHLD and SHRD of 64 bits by a constant from 1 to 63: the word `tv_dsh` builds, which is also what MIR's shift of a 128-bit integer by a
//! constant builds. No flag is tracked after one. Refused: 32 bits. A count in CL is `tv_step_shcl`'s.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_shift::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The result as `dsh_val`.
#[verifier::spinoff_prover]
proof fn lemma_shd(left: bool, x: u64, y: u64, t: u64)
    requires 0 < t < 64,
    ensures
        crate::grp_shift_val::shd_val(left, Width::W8, x, y, t as nat)
            == Some(if left { crate::tv_dsh::dsh_val(y, x, (64 - t) as u64) } else { crate::tv_dsh::dsh_val(x, y, t) } as u64),
{
    let k = (64 - t) as u64;
    if left { crate::tv_dsh::lemma_dsh(y, x, k); } else { crate::tv_dsh::lemma_dsh(x, y, t); }
}

#[verifier::spinoff_prover]
pub fn sym_shd(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, left: bool, w: Width, dst: Opnd, src: Gpr, count: Count, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Shd { left, w, dst, src, count }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(crate::grp_shift_val::shd_val);
    hide(crate::grp_shift_val::flags_shd);
    hide(crate::tv_dsh::dsh_val);
    hide(sl_vals);
    hide(rd_ev);
    if !matches!(w, Width::W8) { return None; }
    let t: u64 = match count { Count::Imm(k) => k as u64, _ => return None };
    if t == 0 || t >= 64 { return None; }
    let ghost i = Instr::Shd { left, w, dst, src, count };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let y = read_reg(a, stk, m, src, w);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let v = if left { crate::tv_dsh::dsh(a, y, x, 64 - t) } else { crate::tv_dsh::dsh(a, x, y, t) };
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext(a1, a3); }
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    let ev = finish(a, stk, m, dst, w, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(a0.ns@, m0, a3.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (p, z) = (val(a2.ns@, q, x), val(a2.ns@, q, y));
            let rl = rd_ev(a3.ns@, q, rd, wn(w));
            assert(rl == rd_ev(a1.ns@, q, rd, wn(w))) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); }
            }
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            assert(read_opnd(s1, Opnd::Reg(src), w, s1.rip) == Some((z, Seq::<Leak>::empty())));
            lemma_shd(left, p, z, t);
            let o = val(a3.ns@, q, v);
            assert(crate::grp_shift_val::shd_val(left, w, p, z, t as nat) == Some(o));
            let f = crate::grp_shift_val::flags_shd(left, w, p, z, t as nat, s1.flags);
            assert(fl_ok(a3.ns@, q, fl, f));
            let (s2, wl) = write_opnd(s1, dst, w, o, s1.rip)->Some_0;
            assert(rl + rd_ev(a3.ns@, q, None, wn(w)) + wl =~= rl + wl) by { reveal(rd_ev); }
            assert(exec_instr(lay.fs, i, s1) == exec_shd(left, w, dst, src, count, s1));
            assert(exec_shd(left, w, dst, src, count, s1) == Some((MState { flags: f, ..s2 }, rl + wl)));
        }
    }
    Some((None, ev))
}

} // verus!
