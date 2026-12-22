//! Labels of one run: moved pointers and places. A place of a run is where `leak_ca` says, and what it was found by is public.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ offsets

/// `x` and `y` are the same modulo `g`.
pub open spec fn cong(x: int, y: int, g: int) -> bool { exists|k: int| x - y == #[trigger] (g * k) }

pub proof fn lemma_cong(x: int, y: int, g: int)
    requires
        g > 0,
    ensures
        cong(x, y, g) <==> (x - y) % g == 0,
{
    if (x - y) % g == 0 { lemma_fundamental_div_mod(x - y, g); assert(x - y == g * ((x - y) / g)); }
    if cong(x, y, g) { let k = choose|k: int| x - y == #[trigger] (g * k); lemma_mod_multiples_basic(k, g); assert(g * k == k * g) by (nonlinear_arith); }
}

pub proof fn lemma_cong_add(x: int, y: int, z: int, g: int)
    requires
        cong(x, y, g),
        cong(y, z, g),
    ensures
        cong(x, z, g),
        cong(y, x, g),
{
    let k = choose|k: int| x - y == #[trigger] (g * k);
    let j = choose|j: int| y - z == #[trigger] (g * j);
    assert(x - z == g * (k + j)) by (nonlinear_arith) requires x - y == g * k, y - z == g * j;
    assert(y - x == g * (-k)) by (nonlinear_arith) requires x - y == g * k;
}

/// Down to a divisor.
pub proof fn lemma_cong_div(x: int, y: int, s: int, g: int)
    requires
        cong(x, y, s),
        g > 0,
        s % g == 0,
    ensures
        cong(x, y, g),
{
    let k = choose|k: int| x - y == #[trigger] (s * k);
    lemma_fundamental_div_mod(s, g);
    let q = s / g;
    assert(x - y == g * (q * k)) by (nonlinear_arith) requires x - y == s * k, s == g * q;
}

pub proof fn lemma_cong_mod(x: int, l: int)
    requires
        l > 0,
    ensures
        cong(x % l, x, l),
{
    lemma_fundamental_div_mod(x, l);
    assert(x % l - x == l * (-(x / l))) by (nonlinear_arith) requires x == l * (x / l) + x % l;
}

/// The position of an offset is one of its region.
pub proof fn lemma_pos(r: Reg, x: int, z: nat)
    requires
        0 <= x <= z,
        r.rep ==> r.cells@.len() > 0,
        !r.rep ==> z == r.cells@.len(),
    ensures
        0 <= pos(r, x) < top(r),
{
    if r.rep { lemma_mod_bound(x, r.cells@.len() as int); }
}

/// A `Pd` that is in its region.
pub open spec fn pin_ok(r: Reg, d: Pd) -> bool { d.st > 0 && d.lo < d.hi && d.hi <= top(r) && r.cells@.len() < usize::MAX && (r.rep ==> r.cells@.len() > 0) }

pub proof fn lemma_smear(r: Reg, d: Pd, g: nat, x: int, y: int, z: nat)
    requires
        pin_ok(r, d),
        pin(d, pos(r, x)),
        0 <= x <= z,
        0 <= y <= z,
        !r.rep ==> z == r.cells@.len(),
        g > 0 ==> cong(y, x, g as int) && (d.hi == d.lo + 1 || d.st as nat % g == 0),
    ensures
        pin(smear(r, d, g), pos(r, y)),
        pin_ok(r, smear(r, d, g)),
        smear(r, d, g).reg == d.reg,
{
    let (e, t, n) = (smear(r, d, g), top(r), r.cells@.len() as int);
    lemma_pos(r, x, z);
    lemma_pos(r, y, z);
    if g == 0 || g > t || r.rep && r.cells@.len() % g != 0 { } else {
        let h = g as int;
        let (a, b, l) = (pos(r, x), pos(r, y), d.lo as int);
        assert(cong(a, l, h)) by {
            if d.hi == d.lo + 1 { assert(a - l == h * 0); } else { lemma_cong(a, l, d.st as int); lemma_cong_div(a, l, d.st as int, h); }
        }
        if r.rep {
            lemma_cong_mod(x, n);
            lemma_cong_mod(y, n);
            lemma_cong_div(a, x, n, h);
            lemma_cong_div(b, y, n, h);
        } else { assert(a - x == h * 0); assert(b - y == h * 0); }
        lemma_cong_mod(l, h);
        // b = y = x = a = l = l mod h
        assert(x - x == h * 0);
        lemma_cong_add(a, x, x, h);
        lemma_cong_add(b, y, x, h);
        lemma_cong_add(b, x, a, h);
        lemma_cong_add(b, a, l, h);
        assert(l - l == h * 0);
        lemma_cong_add(l % h, l, l, h);
        lemma_cong_add(b, l, l % h, h);
        lemma_cong(b, l % h, h);
        lemma_mod_bound(l, h);
        // so b >= l mod h
        let k = choose|k: int| b - l % h == #[trigger] (h * k);
        assert(k >= 0) by (nonlinear_arith) requires b - l % h == h * k, b >= 0, l % h < h, h > 0;
        assert(h * k >= 0) by (nonlinear_arith) requires k >= 0, h > 0;
    }
}

/// **A pointer moved by `x` bytes.**
pub proof fn lemma_padd(r: Reg, d: Pd, o: int, x: nat, z: nat)
    requires
        pin_ok(r, d),
        pin(d, pos(r, o)),
        0 <= o,
        o + x <= z,
        !r.rep ==> z == r.cells@.len(),
    ensures
        pin(padd(r, d, x), pos(r, o + x)),
        pin_ok(r, padd(r, d, x)),
        padd(r, d, x).reg == d.reg,
{
    let n = r.cells@.len() as int;
    assert((o + x) - o == 1 * x);
    assert(cong(o + x, o, 1)) by { assert((o + x) - o == 1 * (x as int)); }
    lemma_pos(r, o + x, z);
    if x == 0 { } else if !r.rep {
        if d.hi + x > top(r) { lemma_smear(r, d, 1, o, o + x, z); }
    } else if d.hi == d.lo + 1 {
        lemma_add_mod_noop(o, x as int, n);
        lemma_mod_twice(o, n);
        lemma_add_mod_noop(o % n, x as int, n);
        lemma_mod_bound(d.lo + x, n);
    } else if x % (d.st as nat) == 0 {
        lemma_cong(o + x, o, d.st as int);
        lemma_mod_self_0(d.st as int);
        lemma_smear(r, d, d.st as nat, o, o + x, z);
    } else { lemma_smear(r, d, 1, o, o + x, z); }
}

/// **A pointer moved by `k` steps of `s` bytes**, forth or back, `k` below `n` if that is known.
pub proof fn lemma_pstep(r: Reg, d: Pd, o: int, s: nat, k: int, n: Option<nat>, z: nat)
    requires
        pin_ok(r, d),
        pin(d, pos(r, o)),
        0 <= o <= z,
        0 <= o + k * s <= z,
        n matches Some(n) ==> 0 <= k < n,
        !r.rep ==> z == r.cells@.len(),
    ensures
        pin(pstep(r, d, s, n), pos(r, o + k * s)),
        pin_ok(r, pstep(r, d, s, n)),
        pstep(r, d, s, n).reg == d.reg,
{
    let g = cstep(d, s);
    lemma_pos(r, o + k * s, z);
    if s == 0 || n == Some(1nat) { assert(k * s == 0) by (nonlinear_arith) requires s == 0 || k == 0; }
    else if n is Some && n->Some_0 > 0 && !r.rep && d.hi == d.lo + 1 && d.lo + n->Some_0 * s <= top(r) {
        let c = n->Some_0 as int;
        assert(0 <= k * s <= (c - 1) * s) by (nonlinear_arith) requires 0 <= k < c, s >= 0;
        assert(c * s == (c - 1) * s + s) by (nonlinear_arith);
        assert((c - 1) * s >= 0) by (nonlinear_arith) requires c > 0, s >= 0;
        lemma_mod_multiples_basic(k, s as int);
        assert(s <= top(r));
    } else {
        assert(cong(o + k * s, o, s as int)) by { assert((o + k * s) - o == s * k) by (nonlinear_arith); }
        if d.hi == d.lo + 1 || d.st as nat % s == 0 { }
        else if s % (d.st as nat) == 0 { lemma_cong_div(o + k * s, o, s as int, d.st as int); lemma_mod_self_0(d.st as int); }
        else { lemma_cong_div(o + k * s, o, s as int, 1); }
        lemma_smear(r, d, g, o, o + k * s, z);
    }
}

// ------------------------------------------------------------------ pointers

pub proof fn lemma_pd(c: Cert, d: Pd)
    requires
        regs_ok(c),
        d.reg < c.regs@.len(),
    ensures
        pd_ok(c, d) <==> pin_ok(reg_of(c, d.reg as nat), d),
        reg_of(c, d.reg as nat).rep ==> reg_of(c, d.reg as nat).cells@.len() > 0,
{
    assert(reg_ok(c, c.regs@[d.reg as int]));
}

/// The offset of `p` in its object.
pub open spec fn off_of(mem: Mem, p: PV) -> int { p.addr - mem.objs[p.prov->Some_0->Obj_id as int].addr }

pub open spec fn size_of(mem: Mem, p: PV) -> nat { mem.objs[p.prov->Some_0->Obj_id as int].size }

pub proof fn lemma_shift_add(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, x: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        pd_ok(c, d),
    ensures
        pd_ok(c, padd(reg_of(c, d.reg as nat), d, x)),
        shift(mem, p, x as int) matches Ok(q) ==> ptok(c, rm, mem, padd(reg_of(c, d.reg as nat), d, x), q),
{
    let r = reg_of(c, d.reg as nat);
    lemma_pd(c, d);
    lemma_padd_ok(r, d, x);
    lemma_pd(c, padd(r, d, x));
    if let Ok(q) = shift(mem, p, x as int) { if p.prov is Some && p.prov->Some_0 is Obj {
        let o = off_of(mem, p);
        assert(ook(c, rm, mem, reg_of(c, rm[p.prov->Some_0->Obj_id as int]), mem.objs[p.prov->Some_0->Obj_id as int]));
        if 0 <= o && o + x <= size_of(mem, p) { lemma_padd(r, d, o, x, size_of(mem, p)); }
    } }
}

pub proof fn lemma_padd_ok(r: Reg, d: Pd, x: nat)
    requires
        pin_ok(r, d),
    ensures
        pin_ok(r, padd(r, d, x)),
        padd(r, d, x).reg == d.reg,
{
    lemma_smear_ok(r, d, 1);
    lemma_smear_ok(r, d, d.st as nat);
    if r.rep { lemma_mod_bound(d.lo + x, r.cells@.len() as int); }
}

pub proof fn lemma_smear_ok(r: Reg, d: Pd, g: nat)
    requires
        pin_ok(r, d),
    ensures
        pin_ok(r, smear(r, d, g)),
        smear(r, d, g).reg == d.reg,
{
    if g > 0 { lemma_mod_bound(d.lo as int, g as int); lemma_mod_decreases(d.lo as nat, g); }
}

pub proof fn lemma_pstep_ok(r: Reg, d: Pd, s: nat, n: Option<nat>)
    requires
        pin_ok(r, d),
    ensures
        pin_ok(r, pstep(r, d, s, n)),
        pstep(r, d, s, n).reg == d.reg,
{
    lemma_smear_ok(r, d, cstep(d, s));
    if s > 0 && n is Some && n->Some_0 > 0 {
        let c = n->Some_0 as int;
        assert(c * s == (c - 1) * s + s && (c - 1) * s >= 0) by (nonlinear_arith) requires c > 0, s > 0;
    }
}

pub proof fn lemma_shift_step(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, s: nat, k: int, n: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        pd_ok(c, d),
        n matches Some(n) ==> 0 <= k < n,
    ensures
        pd_ok(c, pstep(reg_of(c, d.reg as nat), d, s, n)),
        shift(mem, p, k * s) matches Ok(q) ==> ptok(c, rm, mem, pstep(reg_of(c, d.reg as nat), d, s, n), q),
{
    let r = reg_of(c, d.reg as nat);
    lemma_pd(c, d);
    lemma_pstep_ok(r, d, s, n);
    lemma_pd(c, pstep(r, d, s, n));
    if let Ok(q) = shift(mem, p, k * s) { if p.prov is Some && p.prov->Some_0 is Obj {
        let o = off_of(mem, p);
        assert(ook(c, rm, mem, reg_of(c, rm[p.prov->Some_0->Obj_id as int]), mem.objs[p.prov->Some_0->Obj_id as int]));
        if 0 <= o <= size_of(mem, p) { lemma_pstep(r, d, o, s, k, n, size_of(mem, p)); }
    } }
}

/// In the world every pointer is where `wd()` says.
pub proof fn lemma_wd(c: Cert, rm: Rm, mem: Mem, p: PV)
    requires
        regs_ok(c),
        p.prov matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0,
    ensures
        ptok(c, rm, mem, wd(), p),
        pd_ok(c, wd()),
{
    if let Some(Prov::Obj { id, .. }) = p.prov { lemma_mod_bound(p.addr - mem.objs[id as int].addr, 1); }
}

/// A pointer into the world, or none.
pub open spec fn wptr(rm: Rm, p: PV) -> bool { p.prov matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0 }

/// The world is public.
pub proof fn lemma_wpub(c: Cert, rm: Rm, mem: Mem, p: PV, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        wptr(rm, p),
    ensures
        at_pub(labs(c, rm, mem), mem, p, n),
{
    if target(mem, p, n) is Some {
        lemma_wd(c, rm, mem, p);
        lemma_at(c, rm, mem, wd(), p, n);
        let (id, off) = target(mem, p, n)->Some_0;
        lemma_world(c, pos(reg_of(c, 0), off as int), n);
    }
}

/// **A pointer word**: where it goes.
pub proof fn lemma_aptr(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        regs_ok(c),
        raw(c, rm, mem, l, bs),
        aptr(l) is Some,
        l[0] is P ==> pd_ok(c, l[0]->P_0),
    ensures
        dec_pv(bs) matches Some(p) ==> ptok(c, rm, mem, aptr(l)->Some_0, p),
        pubw(l) ==> (dec_pv(bs) matches Some(p) ==> wptr(rm, p)),
        pd_ok(c, aptr(l)->Some_0),
        nos(l),
{
    assert(pd_ok(c, wd()));
    if let Some(p) = dec_pv(bs) {
        assert(bs.subrange(0, 8) =~= bs);
        if pubw(l) {
            if p.prov is Some { lemma_shared(bs, 0); assert(bok(rm, l[0], bs[0])); }
            lemma_wd(c, rm, mem, p);
        } else {
            let d = l[0]->P_0;
            if d.reg == 0 { assert(pw(d)[0] is W); }
            assert(full(l, 0, d)) by { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[0 + j] == Cell::P(d, j as u8) by { assert(pw(d)[j] == Cell::P(d, j as u8)); } }
            assert(wok(c, rm, mem, l, bs, 0));
        }
    }
    if !pubw(l) { assert forall|i: int| 0 <= i < l.len() implies !((#[trigger] l[i]) is S) by { assert(pw(l[0]->P_0)[i] == l[i]); } }
}

} // verus!
