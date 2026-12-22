//! ADC and SBB. With `s` the sum of the operands and `c` the carry in, the carry out of a word is `s < x` or `s + c < s`,
//! never both, so it is their sum: the shape the 128-bit additions of MIR have too (`tv_mir_wide`). A narrower sum cannot
//! wrap, and its carry is `s + c` above the width's mask. The borrow is `x < y` or `x - y < c`, likewise a sum.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
use crate::tv_rule_carry::carry;
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::xops::with_flags;
use vstd::prelude::*;

verus! {

pub open spec fn adc_op(sub: bool) -> Alu { if sub { Alu::Sbb } else { Alu::Adc } }

/// The unreduced result, the carry out and the two XORs whose AND has the overflow as its sign bit.
pub open spec fn adc_raw(sub: bool, w: Width, x: u64, y: u64, c: u64) -> (u64, u64) {
    let s = op_val(if sub { Op::Sub } else { Op::Add }, x, y);
    let v = op_val(if sub { Op::Sub } else { Op::Add }, s, c);
    let k = if sub {
        op_val(Op::Add, op_val(Op::Lt, x, y), op_val(Op::Lt, s, c))
    } else if w is W8 {
        op_val(Op::Add, op_val(Op::Lt, s, x), op_val(Op::Lt, v, s))
    } else {
        op_val(Op::Lt, (wmod(w) - 1) as u64, v)
    };
    (v, k)
}

proof fn lemma_adc_of(x: int, y: int, c: int, r: int, h: int)
    requires 0 <= x < 2 * h, 0 <= y < 2 * h, 0 <= c <= 1, r == if x + y + c >= 2 * h { x + y + c - 2 * h } else { x + y + c },
    ensures ({
        let t = (if x >= h { x - 2 * h } else { x }) + (if y >= h { y - 2 * h } else { y }) + c;
        (t < -h || t >= h) <==> ((x >= h) != (r >= h) && (y >= h) != (r >= h))
    }),
{
}

proof fn lemma_sbb_of(x: int, y: int, c: int, r: int, h: int)
    requires 0 <= x < 2 * h, 0 <= y < 2 * h, 0 <= c <= 1, r == if x < y + c { x - y - c + 2 * h } else { x - y - c },
    ensures ({
        let t = (if x >= h { x - 2 * h } else { x }) - (if y >= h { y - 2 * h } else { y }) - c;
        (t < -h || t >= h) <==> ((x >= h) != (y >= h) && (x >= h) != (r >= h))
    }),
{
}

/// The fields of `flags_add` that `fl_ok` reads, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_adc_fields(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x as nat % wmod(w) == x, y as nat % wmod(w) == y,
    ensures ({
        let c: int = if b { 1 } else { 0 };
        let f = flags_add(w, x, y, b);
        let v = ((x + y + c) % (wmod(w) as int)) as nat;
        let t = sx(w, x as nat) + sx(w, y as nat) + c;
        &&& f.cf == Some(x + y + c >= wmod(w))
        &&& f.zf == Some(v % wmod(w) == 0)
        &&& f.sf == Some(msb(w, v))
        &&& f.of == Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int)
    }),
{
    hide(wmod);
    hide(sx);
    hide(msb);
    let ci: nat = if b { 1 } else { 0 };
    let c: int = if b { 1 } else { 0 };
    lemma_wmod(w, 0);
    assert(x as nat + y as nat + ci == x + y + c);
    vstd::arithmetic::div_mod::lemma_mod_bound(x + y + c, wmod(w) as int);
    assert((x as nat + y as nat + ci) % wmod(w) == ((x + y + c) % (wmod(w) as int)) as nat);
}

/// The fields of `flags_sub`.
#[verifier::spinoff_prover]
proof fn lemma_sbb_fields(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x as nat % wmod(w) == x, y as nat % wmod(w) == y,
    ensures ({
        let c: int = if b { 1 } else { 0 };
        let f = flags_sub(w, x, y, b);
        let v = ((x - y - c) % (wmod(w) as int)) as nat;
        let t = sx(w, x as nat) - sx(w, y as nat) - c;
        &&& f.cf == Some(x < y + c)
        &&& f.zf == Some(v % wmod(w) == 0)
        &&& f.sf == Some(msb(w, v))
        &&& f.of == Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int)
    }),
{
    hide(wmod);
    hide(sx);
    hide(msb);
}

/// What the terms compute: the result and the flags of the ALU form in terms of `adc_raw`.
pub open spec fn adc_nums(sub: bool, w: Width, x: u64, y: u64, b: bool) -> bool {
    let op = adc_op(sub);
    let r = alu_val(op, w, x, y, b);
    let f = alu_flags(op, w, x, y, b, r);
    let (v, k) = adc_raw(sub, w, x, y, b2u(b));
    &&& r < wmod(w) && r == v as nat % wmod(w)
    &&& f.cf is Some && k == b2u(f.cf->Some_0)
    &&& f.zf == Some(r == 0)
    &&& f.sf == Some(msb(w, r as nat))
    &&& f.of == Some(if sub { msb(w, x as nat) != msb(w, y as nat) && msb(w, x as nat) != msb(w, r as nat) }
        else { msb(w, x as nat) != msb(w, r as nat) && msb(w, y as nat) != msb(w, r as nat) })
}

/// The carry of a sum of two values below `m`.
proof fn lemma_adc_raw(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures ({
        let (v, k) = adc_raw(false, w, x, y, b2u(b));
        v == wrap(x + y + b2u(b)) && k == b2u(x + y + b2u(b) >= wmod(w))
    }),
{
}

proof fn lemma_sbb_raw(w: Width, x: u64, y: u64, b: bool)
    ensures ({
        let (v, k) = adc_raw(true, w, x, y, b2u(b));
        v == wrap(x - y - b2u(b)) && k == b2u(x < y + b2u(b))
    }),
{
}

/// `sx` and `msb` of a value below the width's modulus `2 * h`, with `wmod` hidden.
#[verifier::spinoff_prover]
proof fn lemma_sign(w: Width, x: u64, h: int)
    requires x < wmod(w), wmod(w) == 2 * h,
    ensures
        x as nat % wmod(w) == x, h == (wmod(w) / 2) as int,
        sx(w, x as nat) == (if x >= h { x - 2 * h } else { x as int }), msb(w, x as nat) == (x >= h),
{
    hide(wmod);
    hide(sx);
    hide(msb);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
    lemma_sx_msb(w, x);
}

proof fn lemma_half_mod(w: Width)
    ensures wmod(w) == 2 * (wmod(w) as int / 2),
{
}

#[verifier::spinoff_prover]
proof fn lemma_adc_flags(w: Width, x: u64, y: u64, b: bool, r: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), r == (x + y + b2u(b)) % (wmod(w) as int),
    ensures ({
        let f = flags_add(w, x, y, b);
        let c = b2u(b);
        &&& f.cf == Some(x + y + c >= wmod(w))
        &&& f.zf == Some(r == 0)
        &&& f.sf == Some(msb(w, r as nat))
        &&& f.of == Some(msb(w, x as nat) != msb(w, r as nat) && msb(w, y as nat) != msb(w, r as nat))
    }),
{
    hide(flags_add);
    hide(sx);
    hide(msb);
    hide(wmod);
    let c = b2u(b) as int;
    let m = wmod(w) as int;
    let h = m / 2;
    lemma_half_mod(w);
    lemma_mod_once(x + y + c, m);
    assert(r == if x + y + c >= 2 * h { x + y + c - 2 * h } else { x + y + c });
    lemma_sign(w, x, h);
    lemma_sign(w, y, h);
    lemma_sign(w, r, h);
    lemma_adc_fields(w, x, y, b);
    lemma_adc_of(x as int, y as int, c, r as int, h);
}

/// The result: the unreduced word cut to the width.
#[verifier::spinoff_prover]
proof fn lemma_adc_val(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures ({
        let r = alu_val(Alu::Adc, w, x, y, b);
        r == (x + y + b2u(b)) % (wmod(w) as int) && r == wrap(x + y + b2u(b)) as nat % wmod(w) && r < wmod(w)
    }),
{
    hide(wmod);
    hide(wrap);
    let m = wmod(w) as int;
    let k = x + y + b2u(b);
    lemma_wmod(w, x as int);
    lemma_wmod(w, y as int);
    lemma_mod_narrow(k, w);
    vstd::arithmetic::div_mod::lemma_mod_bound(k, m);
    if w is W8 {
        assert(wmod(w) == 0x1_0000_0000_0000_0000) by { reveal(wmod); }
        vstd::arithmetic::div_mod::lemma_small_mod(wrap(k) as nat, wmod(w));
    }
}

proof fn lemma_adc_nums(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures adc_nums(false, w, x, y, b),
{
    hide(flags_add);
    hide(alu_val);
    hide(msb);
    hide(adc_raw);
    hide(wrap);
    hide(wmod);
    lemma_adc_val(w, x, y, b);
    lemma_adc_raw(w, x, y, b);
    lemma_adc_flags(w, x, y, b, alu_val(Alu::Adc, w, x, y, b));
}

#[verifier::spinoff_prover]
proof fn lemma_sbb_flags(w: Width, x: u64, y: u64, b: bool, r: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), r == (x - y - b2u(b)) % (wmod(w) as int),
    ensures ({
        let f = flags_sub(w, x, y, b);
        let c = b2u(b);
        &&& f.cf == Some(x < y + c)
        &&& f.zf == Some(r == 0)
        &&& f.sf == Some(msb(w, r as nat))
        &&& f.of == Some(msb(w, x as nat) != msb(w, y as nat) && msb(w, x as nat) != msb(w, r as nat))
    }),
{
    hide(flags_sub);
    hide(sx);
    hide(msb);
    hide(wmod);
    let c = b2u(b) as int;
    let m = wmod(w) as int;
    let h = m / 2;
    lemma_half_mod(w);
    lemma_mod_once(x - y - c, m);
    assert(r == if x < y + c { x - y - c + 2 * h } else { x - y - c });
    lemma_sign(w, x, h);
    lemma_sign(w, y, h);
    lemma_sign(w, r, h);
    lemma_sbb_fields(w, x, y, b);
    lemma_sbb_of(x as int, y as int, c, r as int, h);
}

/// The result: the unreduced word cut to the width.
#[verifier::spinoff_prover]
proof fn lemma_sbb_val(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures ({
        let r = alu_val(Alu::Sbb, w, x, y, b);
        r == (x - y - b2u(b)) % (wmod(w) as int) && r == wrap(x - y - b2u(b)) as nat % wmod(w) && r < wmod(w)
    }),
{
    hide(wmod);
    hide(wrap);
    let m = wmod(w) as int;
    let k = x - y - b2u(b);
    lemma_wmod(w, x as int);
    lemma_wmod(w, y as int);
    lemma_mod_narrow(k, w);
    vstd::arithmetic::div_mod::lemma_mod_bound(k, m);
    if w is W8 {
        assert(wmod(w) == 0x1_0000_0000_0000_0000) by { reveal(wmod); }
        vstd::arithmetic::div_mod::lemma_small_mod(wrap(k) as nat, wmod(w));
    }
}

proof fn lemma_sbb_nums(w: Width, x: u64, y: u64, b: bool)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures adc_nums(true, w, x, y, b),
{
    hide(flags_sub);
    hide(alu_val);
    hide(msb);
    hide(adc_raw);
    hide(wrap);
    hide(wmod);
    lemma_sbb_val(w, x, y, b);
    lemma_sbb_raw(w, x, y, b);
    lemma_sbb_flags(w, x, y, b, alu_val(Alu::Sbb, w, x, y, b));
}

/// The two carries of a sum or difference in two parts, and which comparisons they are.
#[verifier::spinoff_prover]
pub fn two_lt(a: &mut Arena, x: usize, y: usize, u: usize, v: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(u), old(a).has(v),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(Op::Add,
            op_val(Op::Lt, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
            op_val(Op::Lt, val(old(a).ns@, q, u), val(old(a).ns@, q, v))),
{
    hide(op_val);
    let ghost a0 = *a;
    let p = bin(a, Op::Lt, x, y, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let t = bin(a, Op::Lt, u, v, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let k = bin(a, Op::Add, p, t, FUEL);
    proof { lemma_ext_trans(a0, a2, *a); }
    k
}

/// The carries of `s = x + y` and `v = s + c`.
#[verifier::spinoff_prover]
pub fn two_carry(a: &mut Arena, s: usize, x: usize, y: usize, v: usize, c: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(s), old(a).has(x), old(a).has(y), old(a).has(v), old(a).has(c),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, s) == op_val(Op::Add, val(old(a).ns@, q, x), val(old(a).ns@, q, y))
            && val(old(a).ns@, q, v) == op_val(Op::Add, val(old(a).ns@, q, s), val(old(a).ns@, q, c))
            ==> #[trigger] val(final(a).ns@, q, r) == op_val(Op::Add,
                op_val(Op::Lt, val(old(a).ns@, q, s), val(old(a).ns@, q, x)),
                op_val(Op::Lt, val(old(a).ns@, q, v), val(old(a).ns@, q, s))),
{
    hide(op_val);
    let ghost a0 = *a;
    let p = carry(a, s, x, y);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let t = carry(a, v, s, c);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let k = bin(a, Op::Add, p, t, FUEL);
    proof { lemma_ext_trans(a0, a2, *a); }
    k
}

/// The unreduced result and the carry out.
#[verifier::spinoff_prover]
fn adc_sum(a: &mut Arena, sub: bool, w: Width, x: usize, y: usize, c: usize) -> (r: (usize, usize))
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(c), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1),
        forall|q: Rho| #![trigger val(final(a).ns@, q, r.0)] #![trigger val(final(a).ns@, q, r.1)]
            (val(final(a).ns@, q, r.0), val(final(a).ns@, q, r.1))
                == adc_raw(sub, w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), val(old(a).ns@, q, c)),
{
    hide(op_val);
    let o = if sub { Op::Sub } else { Op::Add };
    let ghost a0 = *a;
    let s = bin(a, o, x, y, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let v = bin(a, o, s, c, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); }
    let k = if sub {
        two_lt(a, x, y, s, c)
    } else if matches!(w, Width::W8) {
        two_carry(a, s, x, y, v, c)
    } else {
        let z = konst(a, mask_of(wn_x(w)));
        let ghost b1 = *a;
        proof { lemma_ext(a2, b1); }
        let k = bin(a, Op::Lt, z, v, FUEL);
        proof { lemma_ext_trans(a2, b1, *a); }
        k
    };
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext(a2, *a);
    }
    (v, k)
}

/// The two XORs whose AND has the overflow as its sign bit.
#[verifier::spinoff_prover]
fn adc_ov(a: &mut Arena, x: usize, y: usize, z: usize, r: usize) -> (ov: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(z), old(a).has(r),
    ensures
        grew(*old(a), *final(a), ov),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, ov) == (val(old(a).ns@, q, x) ^ val(old(a).ns@, q, y))
            & (val(old(a).ns@, q, z) ^ val(old(a).ns@, q, r)),
{
    let ghost a0 = *a;
    let u = bin(a, Op::Xor, x, y, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let t = bin(a, Op::Xor, z, r, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let ov = bin(a, Op::And, u, t, FUEL);
    proof { lemma_ext_trans(a0, a2, *a); }
    ov
}

/// The terms' values are the flags'.
#[verifier::spinoff_prover]
proof fn lemma_adc_point(sub: bool, w: Width, p: u64, d: u64, b: bool)
    requires !(w is W16), p < wmod(w), d < wmod(w),
    ensures ({
        let e = alu_val(adc_op(sub), w, p, d, b);
        let f = alu_flags(adc_op(sub), w, p, d, b, e);
        &&& e < wmod(w) && e == adc_raw(sub, w, p, d, b2u(b)).0 as nat % wmod(w)
        &&& f.cf is Some && f.of is Some && f.zf == Some(e == 0) && f.sf == Some(msb(w, e as nat))
        &&& adc_raw(sub, w, p, d, b2u(b)).1 == b2u(f.cf->Some_0)
        &&& op_val(Op::Shr, if sub { (p ^ d) & (p ^ e) } else { (p ^ e) & (d ^ e) }, top(w)) == b2u(f.of->Some_0)
    }),
{
    hide(op_val);
    hide(msb);
    hide(alu_val);
    hide(alu_flags);
    hide(wmod);
    hide(adc_raw);
    let e = alu_val(adc_op(sub), w, p, d, b);
    if sub {
        lemma_sbb_nums(w, p, d, b);
        lemma_sign2(w, p, d, p, e);
    } else {
        lemma_adc_nums(w, p, d, b);
        lemma_sign2(w, p, e, d, e);
    }
}

/// The result and the flags of the ALU form are what `r` and `fl` stand for.
pub open spec fn adc_out(n0: Seq<Node>, n1: Seq<Node>, q: Rho, sub: bool, w: Width, x: usize, y: usize, c: usize, b: bool, r: usize, fl: SFl) -> bool {
    val(n0, q, x) < wmod(w) && val(n0, q, y) < wmod(w) && val(n0, q, c) == b2u(b) ==> {
        let v = alu_val(adc_op(sub), w, val(n0, q, x), val(n0, q, y), b);
        val(n1, q, r) == v && fl_ok(n1, q, fl, alu_flags(adc_op(sub), w, val(n0, q, x), val(n0, q, y), b, v))
    }
}

/// The result's term and the flags'.
#[verifier::spinoff_prover]
fn adc_terms(a: &mut Arena, sub: bool, w: Width, x: usize, y: usize, c: usize) -> (r: (usize, SFl))
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(c), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0),
        forall|q: Rho, b: bool| #[trigger] adc_out(old(a).ns@, final(a).ns@, q, sub, w, x, y, c, b, r.0, r.1),
{
    hide(op_val);
    hide(msb);
    hide(alu_val);
    hide(alu_flags);
    hide(wmod);
    hide(adc_raw);
    hide(fl_ok);
    hide(fl_at);
    let ghost a0 = *a;
    let (v, k) = adc_sum(a, sub, w, x, y, c);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let r = low(a, wn_x(w), v);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); lemma_ext(a1, a2); }
    let ov = if sub { adc_ov(a, x, y, x, r) } else { adc_ov(a, x, r, y, r) };
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext(a1, a3); lemma_ext(a2, a3); }
    let fl = rest_fl(a, k, ov, r, w);
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a3, *a);
        assert forall|q: Rho, b: bool| #[trigger] adc_out(a0.ns@, a.ns@, q, sub, w, x, y, c, b, r, fl) by {
            if val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w) && val(a0.ns@, q, c) == b2u(b) {
            let (p, d) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            let e = alu_val(adc_op(sub), w, p, d, b);
            let f = alu_flags(adc_op(sub), w, p, d, b, e);
            lemma_adc_point(sub, w, p, d, b);
            assert(val(a1.ns@, q, v) == adc_raw(sub, w, p, d, b2u(b)).0);
            assert(bmod(wn(w)) == wmod(w)) by { reveal(wmod); }
            assert(val(a2.ns@, q, r) == e);
            assert(val(a3.ns@, q, r) == e);
            assert(val(a3.ns@, q, k) == b2u(f.cf->Some_0)) by { assert(val(a1.ns@, q, k) == adc_raw(sub, w, p, d, b2u(b)).1); }
            assert(val(a3.ns@, q, ov) == if sub { (p ^ d) & (p ^ e) } else { (p ^ e) & (d ^ e) });
            let (cf, of) = (f.cf->Some_0, f.of->Some_0);
            assert(op_val(Op::Shr, val(a3.ns@, q, ov), top(w)) == b2u(of));
            assert(fl_at(a.ns@, q, fl_for(fl, q), cf, e == 0, msb(w, e as nat), of)) by {
                assert(b2u(cf) == b2u(cf) && b2u(of) == b2u(of));
            }
            assert(fl_for(fl, q) == fl);
            lemma_fl_at(a.ns@, q, fl, f);
            assert(a3.has(r) && val(a.ns@, q, r) == e);
            }
        }
    }
    (r, fl)
}

/// ADC, or SBB if `sub`: the destination a register or a slot, the source anything `sym_src` reads, CF known.
#[verifier::spinoff_prover]
pub fn sym_adc(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, sub: bool, w: Width, dst: Opnd, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::Alu { op: adc_op(sub), w, dst, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if matches!(w, Width::W16) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let c = cond_term(a, m.fl, Cond::B)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); lemma_facts_ext(a0, a1, fs@); }
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a2 = *a;
    proof { lemma_rel_ext(a1, a2, stk, m0); lemma_facts_ext(a1, a2, fs@); lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let (y, rd2) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a3 = *a;
    proof { lemma_rel_ext(a2, a3, stk, m0); lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let (v, fl) = adc_terms(a, sub, w, x, y, c);
    let ghost a4 = *a;
    proof { lemma_rel_ext(a3, a4, stk, m0); lemma_ext_trans(a0, a3, a4); }
    let wr = sym_write(a, stk, m, dst, w, v)?;
    let ghost m1 = *m;
    m.fl = fl;
    m.pc = m.pc + l;
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext(a2, *a);
        lemma_ext(a3, *a);
        assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
    }
    let ev = evs2(rd, rd2, wr, n, Ghost(a.ns@));
    proof {
        let op = adc_op(sub);
        let i = Instr::Alu { op, w, dst, src };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a4.ns@, q, lay, s0, m0, stk, s1)) by { assert(rel(a3.ns@, q, lay, s0, m0, stk, s1)); }
            assert(fl_ok(a0.ns@, q, m0.fl, s1.flags)) by { reveal(mrel); }
            let b = s1.flags.cf->Some_0;
            assert(cond(Cond::B, s1.flags) == Some(b));
            assert(val(a1.ns@, q, c) == b2u(b));
            assert(a1.has(c));
            let (p, rl) = (val(a2.ns@, q, x), rd_ev(a2.ns@, q, rd, n));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            let (t, rl2) = (val(a3.ns@, q, y), rd_ev(a3.ns@, q, rd2, n));
            assert(read_opnd(s1, src, w, s1.rip) == Some((t, rl2)));
            assert(val(a3.ns@, q, x) == p && val(a3.ns@, q, c) == b2u(b));
            let z = alu_val(op, w, p, t, b);
            let fw = alu_flags(op, w, p, t, b, z);
            assert(adc_out(a3.ns@, a4.ns@, q, sub, w, x, y, c, b, v, fl));
            assert(val(a4.ns@, q, v) == z && fl_ok(a4.ns@, q, fl, fw));
            let out = write_opnd(s1, dst, w, z, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
            let (s2, wl) = out->Some_0;
            crate::tv_step_alu::lemma_fl_ext(a4, *a, q, fl, fw);
            lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, fl, fw);
            let s3 = MState { flags: fw, ..s2 };
            assert(rd_ev(a.ns@, q, rd, n) == rl && rd_ev(a.ns@, q, rd2, n) == rl2) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a2.has(ad)); }
                if let Some(ad) = rd2 { assert(a3.has(ad)); }
            }
            assert(exec_instr(lay.fs, i, s1) == exec_alu(lay.fs, i, s1));
            assert(exec_alu(lay.fs, i, s1) == Some((s3, rl + rl2 + wl)));
            lemma_on(a.ns@, MS { g: m1.g, fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x }, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some((None, ev))
}

/// Hand-derived carries (SDM Vol. 2 ADC, SBB): `2^64 - 1 + 0 + 1`, `0 - 0 - 1`, `0xff + 0xff + 1` at a byte.
proof fn witness_adc()
{
    lemma_adc_nums(Width::W8, u64::MAX, 0, true);
    lemma_sbb_nums(Width::W8, 0, 0, true);
    lemma_adc_nums(Width::W1, 0xff, 0xff, true);
    assert(adc_raw(false, Width::W8, u64::MAX, 0, 1) == (0u64, 1u64));
    assert(adc_raw(true, Width::W8, 0, 0, 1) == (u64::MAX, 1u64));
    assert(adc_raw(false, Width::W1, 0xff, 0xff, 1) == (0x1ffu64, 1u64));
}

} // verus!
