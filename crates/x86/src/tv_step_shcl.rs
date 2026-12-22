//! Double shifts and rotates by CL: SHLD, SHRD, ROL and ROR of 64 bits, each a word of `tv_dshv` (a rotate is the double shift of a word with
//! itself), and `rol -2, cl` as `!(1 << cl)`, which is what LLVM made it from. The count, `cl`, leaks. No flag is tracked after a double shift;
//! a rotate keeps ZF and SF. Refused: 32 bits and less.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_shift::*;
#[cfg(verus_keep_ghost)]
use crate::grp_shift_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
use crate::tv_dshv::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
#[cfg(verus_keep_ghost)]
use crate::tv_step_alu::lemma_fl_ext;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_step_un::sym_count;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The four forms: a double shift with `src`, or a rotate.
pub open spec fn cl_instr(shd: Option<Gpr>, left: bool, dst: Opnd) -> Instr {
    match shd {
        Some(src) => Instr::Shd { left, w: Width::W8, dst, src, count: Count::Cl },
        None => Instr::Sh { op: if left { Shift::Rol } else { Shift::Ror }, w: Width::W8, dst, count: Count::Cl },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shd_cl(left: bool, x: u64, y: u64, cnt: nat)
    ensures shd_val(left, Width::W8, x, y, cnt) == Some(dshv_val(left, x, y, (cnt % 64) as u64)),
{
    let t = (cnt % 64) as u64;
    let k = (64 - t) as u64;
    assert(x as nat % wmod(Width::W8) == x && y as nat % wmod(Width::W8) == y);
    if t == 0 {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        assert(y as nat / pow2_64() == 0 && (y * pow2_64()) % (pow2_64() as int) == 0) by {
            vstd::arithmetic::div_mod::lemma_basic_div(y as int, pow2_64() as int);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(y as int, pow2_64() as int);
        }
        assert(x * 1 == x && x as nat / 1 == x);
    } else if left { crate::tv_dsh::lemma_dsh(y, x, k); } else { crate::tv_dsh::lemma_dsh(x, y, t); }
}

spec fn pow2_64() -> nat { 0x1_0000_0000_0000_0000 }

#[verifier::spinoff_prover]
proof fn lemma_rot_cl(left: bool, x: u64, cnt: nat, cf: bool)
    ensures shift_val(if left { Shift::Rol } else { Shift::Ror }, Width::W8, x, cnt, cf) == dshv_val(left, x, x, (cnt % 64) as u64),
{
    let t = (cnt % 64) as u64;
    let k = (64 - t) as u64;
    assert(x as nat % wmod(Width::W8) == x);
    assert(wbits(Width::W8) == 64 && shift_count(Width::W8, cnt) == t && t as nat % 64 == t);
    if t == 0 {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        assert(x as nat / pow2_64() == 0 && (x * pow2_64()) % (pow2_64() as int) == 0) by {
            vstd::arithmetic::div_mod::lemma_basic_div(x as int, pow2_64() as int);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(x as int, pow2_64() as int);
        }
        assert(x * 1 == x && x as nat / 1 == x);
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, pow2_64());
    } else if left { crate::tv_dsh::lemma_dsh(x, x, k); } else { crate::tv_dsh::lemma_dsh(x, x, t); }
}

/// The machine's side: the operand `p` read, the other one `z`, the result written.
#[verifier::spinoff_prover]
proof fn lemma_cl_exec(fs: u64, shd: Option<Gpr>, left: bool, dst: Opnd, s: MState, p: u64, rl: Seq<Leak>, z: u64, s2: MState, wl: Seq<Leak>)
    requires
        read_opnd(s, dst, Width::W8, s.rip) == Some((p, rl)),
        shd matches Some(src) ==> read_opnd(s, Opnd::Reg(src), Width::W8, s.rip) == Some((z, Seq::<Leak>::empty())),
        shd is None ==> z == p,
        write_opnd(s, dst, Width::W8, dshv_val(left, p, z, (count_val(s, Count::Cl) % 64) as u64), s.rip) == Some((s2, wl)),
    ensures ({
        let i = cl_instr(shd, left, dst);
        let f = cl_flags(shd, left, p, z, count_val(s, Count::Cl), s.flags);
        &&& exec_instr(fs, i, s) == Some((MState { flags: f, ..s2 }, rl + wl))
        &&& !doit(i) && data_operands(i, s) == seq![count_val(s, Count::Cl) as u64]
        &&& shd is None ==> f.zf == s.flags.zf && f.sf == s.flags.sf
    }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(shd_val);
    hide(flags_shd);
    hide(dshv_val);
    let cnt = count_val(s, Count::Cl);
    let i = cl_instr(shd, left, dst);
    match shd {
        Some(src) => {
            lemma_shd_cl(left, p, z, cnt);
            assert(exec_instr(fs, i, s) == exec_shd(left, Width::W8, dst, src, Count::Cl, s));
        },
        None => {
            lemma_rot_cl(left, p, cnt, s.flags.cf == Some(true));
            assert(exec_instr(fs, i, s) == exec_sh(if left { Shift::Rol } else { Shift::Ror }, Width::W8, dst, Count::Cl, s));
        },
    }
}

pub open spec fn cl_flags(shd: Option<Gpr>, left: bool, p: u64, z: u64, cnt: nat, f: Flags) -> Flags {
    match shd {
        Some(_) => flags_shd(left, Width::W8, p, z, cnt, f),
        None => flags_shift(if left { Shift::Rol } else { Shift::Ror }, Width::W8, p, cnt, f),
    }
}

/// The result's term.
#[verifier::spinoff_prover]
fn cl_term(a: &mut Arena, left: bool, x: usize, y: usize, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(t),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, t) < 64 ==>
            #[trigger] val(final(a).ns@, q, r) == dshv_val(left, val(old(a).ns@, q, x), val(old(a).ns@, q, y), val(old(a).ns@, q, t)),
{
    hide(op_val);
    hide(dshv_val);
    let ghost a0 = *a;
    if left && x == y && matches!(as_const(a, x), Some(0xffff_ffff_ffff_fffe)) {
        let one = konst(a, 1);
        let ghost a1 = *a;
        proof { lemma_ext(a0, a1); lemma_node_const(a0, x, 0xffff_ffff_ffff_fffe); }
        let b = bin(a, Op::Shl, one, t, 8);
        let ghost a2 = *a;
        proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
        let r = bin_c(a, Op::Xor, b, u64::MAX, 8);
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| val(a0.ns@, q, t) < 64 implies
                #[trigger] val(a.ns@, q, r) == dshv_val(left, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, t)) by {
                lemma_hole(val(a0.ns@, q, t));
                assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
            }
        }
        return r;
    }
    dshv(a, left, x, y, t)
}

/// The step.
#[verifier::spinoff_prover]
pub fn sym_cl(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, shd: Option<Gpr>, left: bool, dst: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, cl_instr(shd, left, dst), l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(dshv_val);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    hide(sl_vals);
    hide(rd_ev);
    hide(cl_flags);
    hide(count_val);
    let ghost i = cl_instr(shd, left, dst);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, Width::W8)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let y = match shd { Some(src) => read_reg(a, stk, m, src, Width::W8), None => x };
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_rel_ext(a0, a2, stk, m0); }
    let (t, data) = sym_count(a, stk, m, Width::W8, Count::Cl);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); }
    let d = data?;
    let v = cl_term(a, left, x, y, t);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a1, a3, a4); lemma_ext(a1, a4); }
    let fl = if shd.is_some() { SFl { cf: None, zf: None, sf: None, of: None, lt: None } } else { SFl { cf: None, zf: m.fl.zf, sf: m.fl.sf, of: None, lt: None } };
    let mut dv: Vec<usize> = Vec::new();
    dv.push(d);
    let vt = Some(dv);
    let ev = finish(a, stk, gs, fs, m, dst, Width::W8, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(vt))?;
    proof {
        let w = Width::W8;
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, vt, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a4.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, None, vt, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1) && rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let (p, z) = (val(a1.ns@, q, x), val(a2.ns@, q, y));
            let cnt = count_val(s1, Count::Cl);
            let rl = rd_ev(a4.ns@, q, rd, wn(w));
            assert(rl == rd_ev(a1.ns@, q, rd, wn(w))) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); }
            }
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            assert(val(a3.ns@, q, t) == cnt % 64 && val(a3.ns@, q, d) == cnt);
            assert(val(a3.ns@, q, x) == p && val(a3.ns@, q, y) == z);
            let o = val(a4.ns@, q, v);
            assert(o == dshv_val(left, p, z, (cnt % 64) as u64));
            let (s2, wl) = write_opnd(s1, dst, w, o, s1.rip)->Some_0;
            lemma_cl_exec(lay.fs, shd, left, dst, s1, p, rl, z, s2, wl);
            let f = cl_flags(shd, left, p, z, cnt, s1.flags);
            assert(fl_ok(a4.ns@, q, fl, f)) by {
                if shd is None {
                    assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
                    lemma_fl_ext(a0, a4, q, m0.fl, s.flags);
                }
            }
            assert(rl + rd_ev(a4.ns@, q, None, wn(w)) + wl =~= rl + wl) by { reveal(rd_ev); }
            assert(val(a4.ns@, q, d) == cnt);
            assert(vals(a4.ns@, q, vt->Some_0@) =~= data_operands(i, s1));
        }
    }
    Some((vt, ev))
}

} // verus!
