//! BT and BTS of a 32- or 64-bit register, the bit number a register or an immediate. CF is the bit, `(x >> k) & 1`; ZF stays, SF and OF
//! become unknown. BTS writes `x | (1 << k)`, as MIR builds it. `k` is the bit number and the width less 1.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::*;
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

/// The bit number, masked to the width.
#[verifier::spinoff_prover]
fn bit_term(a: &mut Arena, stk: u64, m: &MS, w: Width, bo: Opnd) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), w is W4 || w is W8,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(k) ==> final(a).has(k) && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) ==>
            bit_loc(s, w, bo, false) == Some((0int, val(final(a).ns@, q, k) as nat)) && val(final(a).ns@, q, k) < wbits(w),
{
    hide(op_val);
    hide(mrel);
    let mask: u64 = if matches!(w, Width::W8) { 63 } else { 31 };
    match bo {
        Opnd::Imm(k) => {
            let u = i2u(k);
            let c = (u % 256) % (mask + 1);
            proof {
                vstd::arithmetic::div_mod::lemma_mod_mod(k as int, 256, 0x100_0000_0000_0000);
            }
            Some(konst(a, c))
        },
        Opnd::Reg(r) => {
            let i = gix(r);
            proof { assert(m.g@[i as int] < a.ns@.len()); }
            let ghost a0 = *a;
            let t = bin_c(a, Op::And, m.g[i], mask, FUEL);
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies
                    bit_loc(s, w, bo, false) == Some((0int, val(a.ns@, q, t) as nat)) && val(a.ns@, q, t) < wbits(w) by {
                    lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                    let x = s.gpr[i as int];
                    assert(x == val(a0.ns@, q, m.g@[i as int]));
                    assert(val(a.ns@, q, t) == x & mask) by { reveal(op_val); }
                    assert(x & 63 == x % 64 && x & 31 == x % 32) by (bit_vector);
                    lemma_sx_low(w, x);
                }
            }
            Some(t)
        },
        _ => None,
    }
}

/// The low bits of the signed reading are the word's.
proof fn lemma_sx_low(w: Width, x: u64)
    requires w is W4 || w is W8,
    ensures sx(w, x as nat) % (wbits(w) as int) == x as int % (wbits(w) as int),
{
    let y = x as nat % wmod(w);
    if w is W4 {
        assert(y as int % 32 == x as int % 32) by { vstd::arithmetic::div_mod::lemma_mod_mod(x as int, 32, 0x800_0000); }
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-0x800_0000, y as int, 32);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-0x400_0000_0000_0000, y as int, 64);
    }
}

/// The bit as a term's value.
proof fn lemma_bit(x: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::And, op_val(Op::Shr, x, k), 1) == b2u(bit(x as nat, k as nat)),
{
    crate::tv_step_rot::lemma_shr_val(x, k);
    let y = op_val(Op::Shr, x, k);
    assert(y & 1 == y % 2) by (bit_vector);
}

/// Setting a bit is an OR.
#[verifier::spinoff_prover]
proof fn lemma_bts(w: Width, x: u64, k: u64)
    requires w is W4 || w is W8, x < wmod(w), k < wbits(w),
    ensures op_val(Op::Or, x, op_val(Op::Shl, 1, k)) == bit_set(x as nat, k as nat),
{
    vstd::arithmetic::power2::lemma2_to64();
    crate::tv_step_rot::lemma_shl_val(1, k);
    let p = pow2(k as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, k);
    vstd::bits::lemma_u64_shr_is_div(x, k);
    let b = 1u64 << k;
    assert(b == p);
    let y = x >> k;
    assert(y == x as nat / p);
    assert(y % 2 == 1 ==> x | b == x) by (bit_vector) requires k < 64, b == 1u64 << k, y == x >> k;
    assert(y % 2 != 1 ==> x | b == add(x, b) && x <= sub(0xffff_ffff_ffff_ffff, b)) by (bit_vector)
        requires k < 64, b == 1u64 << k, y == x >> k;
}

/// The flags after: CF the bit, ZF as it was.
proof fn lemma_bt_fl(a0: Arena, a: Arena, q: Rho, f0: SFl, fl: SFl, f: Flags, u: u64, k: u64)
    requires
        ext(a0, a), k < 64, f0.zf matches Some(z) ==> z < a0.ns@.len(), fl_ok(a0.ns@, q, f0, f),
        fl.zf == f0.zf, fl.sf is None, fl.of is None, fl.lt is None, fl.cf matches Some(c) && c < a.ns@.len() && val(a.ns@, q, c) == op_val(Op::And, op_val(Op::Shr, u, k), 1),
    ensures fl_ok(a.ns@, q, fl, bt_flags(f, bit(u as nat, k as nat))),
{
    hide(op_val);
    hide(bit);
    lemma_bit(u, k);
    if let Some(z) = f0.zf { lemma_ext_val(a0, a, q, z); }
}

/// The machine's side of BT of a register.
proof fn lemma_exec_bt(fs: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd, s: MState, u: u64, n: u64)
    requires op is Bt, w is W4 || w is W8, dst is Reg, bit_loc(s, w, bo, false) == Some((0int, n as nat)), read_opnd(s, dst, w, s.rip) == Some((u, Seq::<Leak>::empty())),
    ensures
        exec_instr(fs, Instr::Bit { op, w, dst, bit: bo }, s) == Some((MState { flags: bt_flags(s.flags, bit(u as nat, n as nat)), ..s }, Seq::<Leak>::empty())),
        doit(Instr::Bit { op, w, dst, bit: bo }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(bit_loc);
    hide(bit);
    hide(bt_flags);
}

/// The machine's side of BTS of a register.
proof fn lemma_exec_bts(fs: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd, s: MState, u: u64, n: u64, s2: MState, wl: Seq<Leak>)
    requires
        op is Bts, w is W4 || w is W8, dst is Reg, bit_loc(s, w, bo, false) == Some((0int, n as nat)), read_opnd(s, dst, w, s.rip) == Some((u, Seq::<Leak>::empty())),
        write_opnd(s, dst, w, bit_set(u as nat, n as nat) as u64, s.rip) == Some((s2, wl)),
    ensures
        exec_instr(fs, Instr::Bit { op, w, dst, bit: bo }, s) == Some((MState { flags: bt_flags(s.flags, bit(u as nat, n as nat)), ..s2 }, Seq::<Leak>::empty() + wl)),
        doit(Instr::Bit { op, w, dst, bit: bo }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(bit_loc);
    hide(bit);
    hide(bit_set);
    hide(bt_flags);
}

/// One state's BT, from the flags after.
proof fn lemma_bt_state(a: Arena, m0: MS, m: MS, stk: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd, l: u64, fl: SFl, ev: Seq<SL>, u: u64, n: u64,
    q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        op is Bt, w is W4 || w is W8, dst is Reg, 1 <= l <= 15, m0.pc + l <= u64::MAX, m == (MS { g: m0.g, fl, stk: m0.stk, pc: (m0.pc + l) as u64, log: m0.log, x: m0.x }),
        s.rip == wrap(lay.base + m0.pc), rel(a.ns@, q, lay, s0, m0, stk, next_of(s, l)),
        read_opnd(next_of(s, l), dst, w, next_of(s, l).rip) == Some((u, Seq::<Leak>::empty())), bit_loc(next_of(s, l), w, bo, false) == Some((0int, n as nat)),
        fl_ok(a.ns@, q, fl, bt_flags(s.flags, bit(u as nat, n as nat))), sl_vals(a.ns@, q, ev) == Seq::<Leak>::empty(),
    ensures eff_at(a.ns@, m, Instr::Bit { op, w, dst, bit: bo }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(bit);
    hide(bit_loc);
    hide(sl_vals);
    hide(exec_instr);
    hide(bt_flags);
    hide(read_opnd);
    hide(fl_ok);
    hide(eff_at);
    let s1 = next_of(s, l);
    let f = bt_flags(s1.flags, bit(u as nat, n as nat));
    let s3 = MState { flags: f, ..s1 };
    lemma_set_flags(a.ns@, q, lay, s0, m0, stk, s1, fl, f);
    lemma_exec_bt(lay.fs, op, w, dst, bo, s1, u, n);
    crate::tv_step_cc::lemma_on(a.ns@, MS { g: m0.g, fl, stk: m0.stk, pc: m0.pc, log: m0.log, x: m0.x }, m, stk, m0.pc, l, Instr::Bit { op, w, dst, bit: bo },
        None, ev, q, lay, s0, s, s3);
}

/// One state's BTS, from the written term and the flags after.
proof fn lemma_bts_state(a0: Arena, m0: MS, a5: Arena, a: Arena, m: MS, stk: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd, l: u64, v: usize, fl: SFl, ev: Seq<SL>,
    u: u64, n: u64, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        op is Bts, w is W4 || w is W8, dst is Reg, pre(a0.ns@, q, lay, s0, m0, stk, s),
        finished(a0.ns@, m0, a5.ns@, a.ns@, m, stk, Instr::Bit { op, w, dst, bit: bo }, l, dst, w, v, fl, None, None, None, ev, q, lay, s0, s),
        read_opnd(next_of(s, l), dst, w, next_of(s, l).rip) == Some((u, Seq::<Leak>::empty())), bit_loc(next_of(s, l), w, bo, false) == Some((0int, n as nat)),
        val(a5.ns@, q, v) == bit_set(u as nat, n as nat), fl_ok(a5.ns@, q, fl, bt_flags(s.flags, bit(u as nat, n as nat))),
    ensures eff_at(a.ns@, m, Instr::Bit { op, w, dst, bit: bo }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(bit);
    hide(bit_set);
    hide(bit_loc);
    hide(sl_vals);
    hide(exec_instr);
    hide(bt_flags);
    hide(read_opnd);
    hide(write_opnd);
    hide(fl_ok);
    hide(eff_at);
    hide(rel);
    let s1 = next_of(s, l);
    let (s2, wl) = write_opnd(s1, dst, w, val(a5.ns@, q, v), s1.rip)->Some_0;
    lemma_exec_bts(lay.fs, op, w, dst, bo, s1, u, n, s2, wl);
    assert(rd_ev(a5.ns@, q, None, wn(w)) =~= Seq::<Leak>::empty());
    assert(Seq::<Leak>::empty() + Seq::<Leak>::empty() + wl =~= Seq::<Leak>::empty() + wl);
}

#[verifier::spinoff_prover]
pub fn sym_bt(a: &mut Arena, stk: u64, Ghost(gs): Ghost<Seq<Rg>>, Ghost(fs): Ghost<Seq<Fact>>, m: &mut MS, op: BitOp, w: Width, dst: Opnd, bo: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs, fs, *old(a), *old(m), *final(a), *final(m), stk, Instr::Bit { op, w, dst, bit: bo }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(write_opnd);
    hide(bit_loc);
    hide(bit);
    hide(sl_vals);
    hide(exec_instr);
    hide(bt_flags);
    hide(bit_set);
    hide(read_opnd);
    if !matches!(w, Width::W4 | Width::W8) || !matches!(op, BitOp::Bt | BitOp::Bts) { return None; }
    let Opnd::Reg(g) = dst else { return None };
    let ghost i = Instr::Bit { op, w, dst, bit: bo };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let x = read_reg(a, stk, m, g, w);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let k = bit_term(a, stk, m, w, bo)?;
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_rel_ext(a0, a2, stk, m0); }
    let s1 = bin(a, Op::Shr, x, k, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let c = bin_c(a, Op::And, s1, 1, FUEL);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a2, a4); lemma_ext_trans(a0, a3, a4); lemma_rel_ext(a0, a4, stk, m0); }
    let fl = SFl { cf: Some(c), zf: m.fl.zf, sf: None, of: None, lt: None };
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) implies
            fl_ok(a4.ns@, q, fl, bt_flags(s.flags, bit(val(a2.ns@, q, x) as nat, val(a2.ns@, q, k) as nat))) by {
            assert(val(a4.ns@, q, c) == op_val(Op::And, op_val(Op::Shr, val(a2.ns@, q, x), val(a2.ns@, q, k)), 1)) by {
                assert(val(a3.ns@, q, s1) == op_val(Op::Shr, val(a2.ns@, q, x), val(a2.ns@, q, k)));
            }
            assert(val(a2.ns@, q, k) < wbits(w));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            lemma_bt_fl(a0, a4, q, m0.fl, fl, s.flags, val(a2.ns@, q, x), val(a2.ns@, q, k));
        }
    }
    if matches!(op, BitOp::Bt) {
        m.fl = fl;
        m.pc = m.pc + l;
        let ev = evs(None, None, 8, Ghost(a.ns@));
        proof {
            assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(a0.ns@, q, fs)
                && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
                let s1 = next_of(s, l);
                lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
                assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a4.ns@, q, lay, s0, m0, stk, s1));
                assert(sl_vals(a.ns@, q, ev@) =~= Seq::<Leak>::empty()) by { reveal(sl_vals); }
                lemma_bt_state(a4, m0, *m, stk, op, w, dst, bo, l, fl, ev@, val(a2.ns@, q, x), val(a2.ns@, q, k), q, lay, s0, s);
            }
        }
        return Some((None, ev));
    }
    let v = bts_term(a, x, k, Ghost(a2), Ghost(w));
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); lemma_ext_trans(a0, a4, a5); }
    let ev = finish(a, stk, m, dst, w, v, fl, None, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(a0.ns@, q, fs)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(a0.ns@, m0, a5.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, None, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            let (u, n) = (val(a2.ns@, q, x), val(a2.ns@, q, k));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((u, Seq::<Leak>::empty())));
            lemma_read_bound(s1, dst, w, s1.rip);
            assert(val(a5.ns@, q, v) == bit_set(u as nat, n as nat));
            crate::tv_step_alu::lemma_fl_ext(a4, a5, q, fl, bt_flags(s1.flags, bit(u as nat, n as nat)));
            lemma_bts_state(a0, m0, a5, *a, *m, stk, op, w, dst, bo, l, v, fl, ev@, u, n, q, lay, s0, s);
        }
    }
    Some((None, ev))
}

/// `x | (1 << k)`; `a2` is an earlier arena that holds both.
#[verifier::spinoff_prover]
fn bts_term(a: &mut Arena, x: usize, k: usize, Ghost(a2): Ghost<Arena>, Ghost(w): Ghost<Width>) -> (r: usize)
    requires old(a).wf(), ext(a2, *old(a)), a2.wf(), a2.has(x), a2.has(k), w is W4 || w is W8,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(a2.ns@, q, x) < wmod(w) && val(a2.ns@, q, k) < wbits(w) ==>
            #[trigger] val(final(a).ns@, q, r) == bit_set(val(a2.ns@, q, x) as nat, val(a2.ns@, q, k) as nat),
{
    hide(op_val);
    hide(bit_set);
    let ghost a0 = *a;
    proof { lemma_ext(a2, a0); }
    let o = konst(a, 1);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let b = bin(a, Op::Shl, o, k, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext(a1, a3); lemma_ext_trans(a0, a1, a3); lemma_ext(a0, a3); }
    let r = bin(a, Op::Or, x, b, FUEL);
    proof {
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho| val(a2.ns@, q, x) < wmod(w) && val(a2.ns@, q, k) < wbits(w) implies
            #[trigger] val(a.ns@, q, r) == bit_set(val(a2.ns@, q, x) as nat, val(a2.ns@, q, k) as nat) by {
            lemma_bts(w, val(a2.ns@, q, x), val(a2.ns@, q, k));
        }
    }
    r
}

} // verus!
