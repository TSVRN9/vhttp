//! SHL, SHR and SAR. The term of SAR is the one the MIR side builds for a signed `>>` (`tv_mir_int::t_sar`): the value with its
//! sign bit flipped is shifted and the shifted sign bit taken off again. ZF and SF follow the result when the count is a constant other
//! than 0; CF and OF are not tracked. Refused: SAR of a byte or word by CL or by a count of at least the width.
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
use crate::step::{at_rip, exec_instr};
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_un::shop;
use crate::tv_step_un::{sym_count, sym_shval};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `sar` of the `w`-wide `x` by `t`, before it is cut to the width; `h` is the sign bit.
pub open spec fn sar_raw(h: u64, x: u64, t: u64) -> u64 { op_val(Op::Sub, op_val(Op::Shr, x ^ h, t), op_val(Op::Shr, h, t)) }

proof fn lemma_flip(w: Width, x: u64)
    requires !(w is W16), x < wmod(w),
    ensures (x ^ half(w)) as int == sx(w, x as nat) + half(w), half(w) == pow2(top(w) as nat), half(w) * 2 == wmod(w),
{
    lemma_pows();
    assert(x as nat % wmod(w) == x);
    match w {
        Width::W1 => { assert(x < 0x100 ==> (x ^ 0x80) == if x >= 0x80 { sub(x, 0x80) } else { add(x, 0x80) }) by (bit_vector); },
        Width::W2 => { assert(x < 0x1_0000 ==> (x ^ 0x8000) == if x >= 0x8000 { sub(x, 0x8000) } else { add(x, 0x8000) }) by (bit_vector); },
        Width::W4 => { assert(x < 0x1_0000_0000 ==> (x ^ 0x8000_0000) == if x >= 0x8000_0000 { sub(x, 0x8000_0000) } else { add(x, 0x8000_0000) }) by (bit_vector); },
        _ => { assert((x ^ 0x8000_0000_0000_0000) == if x >= 0x8000_0000_0000_0000 { sub(x, 0x8000_0000_0000_0000) } else { add(x, 0x8000_0000_0000_0000) }) by (bit_vector); },
    }
}

/// `(i + h) / p - h / p` is `i / p` rounded down, for `p` a divisor of `h`.
proof fn lemma_unbias(i: int, h: int, p: int, k: int)
    requires p > 0, h == k * p,
    ensures (i + h) / p - h / p == i / p,
{
    vstd::arithmetic::div_mod::lemma_hoist_over_denominator(i, k, p as nat);
    vstd::arithmetic::div_mod::lemma_hoist_over_denominator(0, k, p as nat);
    vstd::arithmetic::div_mod::lemma_div_of0(p);
}

#[verifier::spinoff_prover]
proof fn lemma_sar_val(w: Width, x: u64, cnt: nat, cf: bool)
    requires !(w is W16), x < wmod(w), shift_count(w, cnt) <= top(w),
    ensures ({
        let t = shift_count(w, cnt);
        let r = shift_val(Shift::Sar, w, x, cnt, cf);
        r == sar_raw(half(w), x, t as u64) as nat % wmod(w) && r < wmod(w)
    }),
{
    hide(wmod);
    hide(half);
    hide(sx);
    let t = shift_count(w, cnt);
    let p = pow2(t) as int;
    let h = half(w) as int;
    let i = sx(w, x as nat);
    lemma_flip(w, x);
    lemma_wmod(w, x as int);
    assert(x as nat % wmod(w) == x);
    vstd::arithmetic::power2::lemma_pow2_pos(t);
    let k = pow2((top(w) - t) as nat) as int;
    vstd::arithmetic::power2::lemma_pow2_adds((top(w) - t) as nat, t);
    assert(h == k * p);
    lemma_unbias(i, h, p, k);
    assert((t as u64 % 64) as nat == t);
    let (a, b) = (x ^ half(w), half(w));
    assert(a as int / p <= a && b as int / p <= b && 0 <= a as int / p && 0 <= b as int / p) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(a as int, 1, p);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(b as int, 1, p);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a as int, p);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(b as int, p);
    }
    let d = i / p;
    assert(sar_raw(half(w), x, t as u64) == wrap(d));
    lemma_mod_narrow(d, w);
    vstd::arithmetic::div_mod::lemma_mod_bound(d, wmod(w) as int);
    if w is W8 {
        assert(wmod(w) == 0x1_0000_0000_0000_0000) by { reveal(wmod); }
        vstd::arithmetic::div_mod::lemma_small_mod(wrap(d) as nat, wmod(w));
    }
}

fn half_x(w: Width) -> (r: u64)
    requires !(w is W16),
    ensures r == half(w),
{
    match w { Width::W1 => 0x80, Width::W2 => 0x8000, Width::W4 => 0x8000_0000, _ => 0x8000_0000_0000_0000 }
}

/// The term of SAR's result.
#[verifier::spinoff_prover]
fn sar_term(a: &mut Arena, w: Width, x: usize, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(t), !(w is W16),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == sar_raw(half(w), val(old(a).ns@, q, x), val(old(a).ns@, q, t)) as nat % bmod(wn(w)),
{
    hide(op_val);
    hide(half);
    let h = half_x(w);
    let ghost a0 = *a;
    let b = bin_c(a, Op::Xor, x, h, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let s = bin(a, Op::Shr, b, t, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let k = konst(a, h);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let s0 = bin(a, Op::Shr, k, t, FUEL);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a2, a4); lemma_ext_trans(a0, a3, a4); }
    let d = bin(a, Op::Sub, s, s0, FUEL);
    let ghost a5 = *a;
    let r = low(a, wn_x(w), d);
    proof {
        lemma_ext_trans(a0, a4, a5);
        lemma_ext_trans(a0, a5, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == sar_raw(h, val(a0.ns@, q, x), val(a0.ns@, q, t)) as nat % bmod(wn(w)) by {
            let (p, c) = (val(a0.ns@, q, x), val(a0.ns@, q, t));
            assert(val(a1.ns@, q, b) == p ^ h) by { reveal(op_val); }
            assert(val(a4.ns@, q, s) == op_val(Op::Shr, p ^ h, c)) by { assert(a2.has(s)); }
            assert(val(a4.ns@, q, s0) == op_val(Op::Shr, h, c));
        }
    }
    r
}

/// ZF and SF of a shift by a masked count other than 0; none by 0 or an unknown one.
#[verifier::spinoff_prover]
fn sh_fl(a: &mut Arena, op: Shift, w: Width, r: usize, on: bool) -> (fl: SFl)
    requires old(a).wf(), old(a).has(r), !(w is W16), op is Shl || op is Shr || op is Sar,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho, v: u64, cnt: nat, f: Flags| #![trigger fl_for(fl, q), flags_shift(op, w, v, cnt, f)] (on ==> shift_count(w, cnt) != 0) && val(old(a).ns@, q, r) < wmod(w)
            && val(old(a).ns@, q, r) == shift_val(op, w, v, cnt, f.cf == Some(true))
            ==> fl_ok(final(a).ns@, q, fl_for(fl, q), flags_shift(op, w, v, cnt, f)),
{
    hide(op_val);
    hide(shift_val);
    hide(msb);
    if !on {
        return SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    }
    let ghost a0 = *a;
    let zf = bin_c(a, Op::Eq, r, 0, FUEL);
    let ghost a1 = *a;
    let sf = bin_c(a, Op::Shr, r, top_x(w), FUEL);
    let fl = SFl { cf: None, zf: Some(zf), sf: Some(sf), of: None, lt: None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a0, a1);
        lemma_ext(a1, *a);
        assert forall|q: Rho, v: u64, cnt: nat, f: Flags| #![trigger fl_for(fl, q), flags_shift(op, w, v, cnt, f)] (on ==> shift_count(w, cnt) != 0) && val(a0.ns@, q, r) < wmod(w)
            && val(a0.ns@, q, r) == shift_val(op, w, v, cnt, f.cf == Some(true))
            implies fl_ok(a.ns@, q, fl_for(fl, q), flags_shift(op, w, v, cnt, f)) by {
            let z = val(a0.ns@, q, r);
            let g = flags_shift(op, w, v, cnt, f);
            assert(g.zf == Some(z as nat % wmod(w) == 0) && g.sf == Some(msb(w, z as nat)));
            lemma_mod_once(z as int, wmod(w) as int);
            assert(val(a.ns@, q, zf) == b2u(z == 0)) by { reveal(op_val); }
            assert(val(a.ns@, q, sf) == b2u(msb(w, z as nat))) by { lemma_msb(w, z); }
        }
    }
    fl
}

/// `r` stands for the `w`-wide `x` shifted by the masked count `t`.
pub open spec fn sh_out(n0: Seq<Node>, n1: Seq<Node>, op: Shift, w: Width, x: usize, t: usize, r: usize, q: Rho, cnt: nat, cf: bool) -> bool {
    val(n0, q, x) < wmod(w) && val(n0, q, t) == shift_count(w, cnt)
        ==> val(n1, q, r) == shift_val(op, w, val(n0, q, x), cnt, cf) && val(n1, q, r) < wmod(w)
}

/// The result, whichever the shift.
#[verifier::spinoff_prover]
fn sh_term(a: &mut Arena, op: Shift, w: Width, x: usize, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(t), !(w is W16), op is Shl || op is Shr || op is Sar,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(v) ==> final(a).has(v) && forall|q: Rho, cnt: nat, cf: bool|
            #[trigger] sh_out(old(a).ns@, final(a).ns@, op, w, x, t, v, q, cnt, cf),
{
    hide(op_val);
    hide(shift_val);
    hide(sar_raw);
    let ghost a0 = *a;
    if !matches!(op, Shift::Sar) {
        let r = sym_shval(a, matches!(op, Shift::Shl), w, x, t);
        proof {
            assert(op == shop(op is Shl));
            assert forall|q: Rho, cnt: nat, cf: bool| #[trigger] sh_out(a0.ns@, a.ns@, op, w, x, t, r, q, cnt, cf) by {
                if val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, t) == shift_count(w, cnt) { lemma_shift_bound(op, w, val(a0.ns@, q, x), cnt, cf); }
            }
        }
        return Some(r);
    }
    let narrow = matches!(w, Width::W1 | Width::W2);
    if narrow {
        match as_const(a, t) { Some(k) => if k > top_x(w) { return None; }, None => return None }
    }
    let r = sar_term(a, w, x, t);
    proof {
        assert forall|q: Rho, cnt: nat, cf: bool| #[trigger] sh_out(a0.ns@, a.ns@, op, w, x, t, r, q, cnt, cf) by {
            if val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, t) == shift_count(w, cnt) { lemma_sar_val(w, val(a0.ns@, q, x), cnt, cf); }
        }
    }
    Some(r)
}

proof fn lemma_shift_bound(op: Shift, w: Width, v: u64, cnt: nat, cf: bool)
    requires !(w is W16), op is Shl || op is Shr,
    ensures shift_val(op, w, v, cnt, cf) < wmod(w),
{
    let p = pow2(shift_count(w, cnt));
    let x = v as nat % wmod(w);
    vstd::arithmetic::power2::lemma_pow2_pos(shift_count(w, cnt));
    vstd::arithmetic::div_mod::lemma_mod_bound((x * p) as int, wmod(w) as int);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x as int, 1, p as int);
}

/// The machine's side of the step, from the read of `x` and the write of the result.
proof fn lemma_sh_exec(fs: u64, op: Shift, w: Width, dst: Opnd, count: Count, s: MState, x: u64, rl: Seq<Leak>, z: u64, s2: MState, wl: Seq<Leak>)
    requires
        op is Shl || op is Shr || op is Sar, read_opnd(s, dst, w, s.rip) == Some((x, rl)),
        z == shift_val(op, w, x, count_val(s, count), s.flags.cf == Some(true)), write_opnd(s, dst, w, z, s.rip) == Some((s2, wl)),
    ensures
        exec_instr(fs, Instr::Sh { op, w, dst, count }, s)
            == Some((MState { flags: flags_shift(op, w, x, count_val(s, count), s.flags), ..s2 }, rl + wl)),
        doit(Instr::Sh { op, w, dst, count }) <==> !(count is Cl),
        count is Cl ==> data_operands(Instr::Sh { op, w, dst, count }, s) == seq![count_val(s, count) as u64],
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
}

/// The step, once the operand, the result and the flags are known to be the machine's.
proof fn lemma_shift_end(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, n2: Seq<Node>, m2: MS, stk: u64, op: Shift, w: Width, dst: Opnd, count: Count, l: u64,
    v: usize, fl: SFl, rd: Option<usize>, vt: Option<Vec<usize>>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState, p: u64)
    requires
        finished(gs, fs, n0, m0, n1, n2, m2, stk, Instr::Sh { op, w, dst, count }, l, dst, w, v, fl, rd, None, vt, ev, q, lay, s0, s),
        q.gs == gs, facts_ok(n0, q, fs), pre(n0, q, lay, s0, m0, stk, s), op is Shl || op is Shr || op is Sar,
        ({
            let s1 = next_of(s, l);
            let cnt = count_val(s1, count);
            &&& read_opnd(s1, dst, w, s1.rip) == Some((p, rd_ev(n1, q, rd, wn(w))))
            &&& val(n1, q, v) == shift_val(op, w, p, cnt, s1.flags.cf == Some(true))
            &&& fl_ok(n1, q, fl_for(fl, q), flags_shift(op, w, p, cnt, s1.flags))
            &&& vt is None <==> !(count is Cl)
            &&& vt matches Some(t) ==> vals(n1, q, t@) == seq![cnt as u64]
        }),
    ensures eff_at(n2, m2, Instr::Sh { op, w, dst, count }, l as nat, Go::On, vt, ev, q, lay, s0, s),
{
    hide(shift_val);
    hide(flags_shift);
    let s1 = next_of(s, l);
    let z = val(n1, q, v);
    let (s2, wl) = write_opnd(s1, dst, w, z, s1.rip)->Some_0;
    let rl = rd_ev(n1, q, rd, wn(w));
    assert(rl + rd_ev(n1, q, None, wn(w)) + wl =~= rl + wl) by { reveal(rd_ev); }
    lemma_sh_exec(lay.fs, op, w, dst, count, s1, p, rl, z, s2, wl);
}

/// SHL, SHR, SAR by a constant, by 1 or by CL, whose value then leaks.
#[verifier::spinoff_prover]
pub fn sym_shift(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Shift, w: Width, dst: Opnd, count: Count, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::Sh { op, w, dst, count }, l as nat, vt, ev@),
{
    hide(shift_val);
    hide(flags_shift);
    hide(exec_instr);
    hide(finished);
    if matches!(w, Width::W16) || !matches!(op, Shift::Shl | Shift::Shr | Shift::Sar) {
        return None;
    }
    let ghost i = Instr::Sh { op, w, dst, count };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (t, data) = sym_count(a, stk, m, w, count);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); }
    let on = match as_const(a, t) { Some(k) => k != 0, None => false };
    let v = sh_term(a, op, w, x, t)?;
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext(a2, a3); }
    let fl = sh_fl(a, op, w, v, on);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a1, a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a3, a4); lemma_ext(a1, a4); lemma_ext(a2, a4); }
    let vt = match data {
        Some(d) => {
            let mut s = Vec::new();
            s.push(d);
            Some(s)
        },
        None => None,
    };
    let ev = finish(a, stk, gs, fs, m, dst, w, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(vt))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, vt, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a4.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, None, vt, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let cnt = count_val(s1, count);
            let cf = s1.flags.cf == Some(true);
            let p = val(a1.ns@, q, x);
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rd_ev(a1.ns@, q, rd, wn(w)))) && p < wmod(w));
            assert(val(a2.ns@, q, x) == p && val(a2.ns@, q, t) == shift_count(w, cnt));
            let z = shift_val(op, w, p, cnt, cf);
            assert(sh_out(a2.ns@, a3.ns@, op, w, x, t, v, q, cnt, cf));
            assert(val(a3.ns@, q, v) == z && z < wmod(w) && val(a4.ns@, q, v) == z) by { reveal(sh_out); }
            let f = flags_shift(op, w, p, cnt, s1.flags);
            assert(fl_ok(a4.ns@, q, fl_for(fl, q), f));
            assert(rd_ev(a4.ns@, q, rd, wn(w)) == rd_ev(a1.ns@, q, rd, wn(w))) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); }
            }
            if let Some(d) = data {
                assert(a2.has(d) && val(a4.ns@, q, d) == cnt);
                assert(vals(a4.ns@, q, vt->Some_0@) =~= seq![cnt as u64]);
            }
            lemma_shift_end(gs@, fs@, a0.ns@, m0, a4.ns@, a.ns@, *m, stk, op, w, dst, count, l, v, fl, rd, vt, ev@, q, lay, s0, s, p);
        }
    }
    Some((vt, ev))
}

} // verus!
