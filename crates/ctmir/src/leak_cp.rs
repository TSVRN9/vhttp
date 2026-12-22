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
        if l % h + h >= t {
            if k >= 1 { assert(h * k >= h) by (nonlinear_arith) requires k >= 1, h > 0; }
            assert(k == 0 && h * k == 0);
        }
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

/// The step of a moved position divides both what it was and what moves it.
proof fn lemma_step_div(d: Pd, s: nat)
    requires
        s > 0,
        d.st > 0,
    ensures
        cstep(d, s) > 0,
        s % cstep(d, s) == 0,
        cstep(d, s) <= s,
        d.hi == d.lo + 1 || d.st as nat % cstep(d, s) == 0,
{
    lemma_mod_self_0(s as int);
    lemma_mod_self_0(d.st as int);
    if d.hi == d.lo + 1 || d.st as nat % s == 0 { } else if s % (d.st as nat) == 0 { if d.st > s { lemma_small_mod(s, d.st as nat); } }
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
    else if n is Some && n->Some_0 > 0 && !r.rep && s <= top(r) && d.hi + (n->Some_0 - 1) * s <= top(r) {
        let c = n->Some_0 as int;
        let (l, y, h) = (d.lo as int, o + k * s, g as int);
        assert(0 <= k * s <= (c - 1) * s) by (nonlinear_arith) requires 0 <= k < c, s >= 0;
        assert(cong(y, o, s as int)) by { assert((o + k * s) - o == s * k) by (nonlinear_arith); }
        lemma_cong(o, l, d.st as int);
        lemma_step_div(d, s);
        lemma_cong_div(y, o, s as int, h);
        assert(cong(o, l, h)) by { if d.hi == d.lo + 1 { assert(o - l == h * 0); } else { lemma_cong_div(o, l, d.st as int, h); } }
        lemma_cong_add(y, o, l, h);
        lemma_cong(y, l, h);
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
        lemma_step_div(d, s);
        assert((c - 1) * s >= 0) by (nonlinear_arith) requires c > 0, s > 0;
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
        p.addr < AW,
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
        assert(ook(c, rm, mem, reg_of(c, rm[p.prov->Some_0->Obj_id as int]), mem.objs[p.prov->Some_0->Obj_id as int]));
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
        lemma_dec(bs);
        lemma_cap();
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

// ------------------------------------------------------------------ places

/// **A place is as computed.**
pub open spec fn plok(c: Cert, rm: Rm, mem: Mem, pl: Pl, a: Ap) -> bool {
    &&& pl.ty == a.ty && pl.var == a.var && (pl.meta is Some <==> a.wide)
    &&& pd_ok(c, a.d) && ptok(c, rm, mem, a.d, pl.p)
    &&& pl.meta matches Some(q) ==> wptr(rm, q)
}

/// Each local's object is in its region.
pub open spec fn locs_ok(c: Cert, rm: Rm, locs: Seq<nat>, ls: Seq<usize>) -> bool {
    locs.len() == ls.len() && forall|x: int| 0 <= x < locs.len() ==> (#[trigger] locs[x]) < rm.len() && rm[locs[x] as int] == ls[x] && ls[x] < c.regs@.len()
}

pub proof fn lemma_base(c: Cert, rm: Rm, mem: Mem, b: Body, fr: EFr, ls: Seq<usize>, x: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        locs_ok(c, rm, fr.locs, ls),
        x < ls.len(),
        x < b.locals@.len(),
    ensures
        loc_pl(b, mem, fr, x) matches Ok(pl) && plok(c, rm, mem, pl, Ap { d: at0(ls[x as int]), ty: b.locals@[x as int].ty, var: None, wide: false }),
{
    let k = fr.locs[x as int];
    assert(rm[k as int] == ls[x as int]);
    assert(ook(c, rm, mem, reg_of(c, rm[k as int]), mem.objs[k as int]));
    let r = reg_of(c, ls[x as int] as nat);
    assert(reg_ok(c, c.regs@[ls[x as int] as int]));
    if r.rep { lemma_small_mod(0, r.cells@.len()); }
}

/// What a typed read of a scalar or a pointer finds public is public in memory.
pub proof fn lemma_rd_pub(c: Cert, rm: Rm, m: MirCrate, mem: Mem, d: Pd, pl: Pl)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, pl.p),
        prim(m, pl.ty) is Some || pointee(m, pl.ty) is Some,
        rd(c, m, d, pl.ty) matches Some(l) && nos(l),
    ensures
        pl_pub(m, labs(c, rm, mem), mem, pl),
{
    if let Some((n, _)) = szal(m, pl.ty) { if n > 0 && target(mem, pl.p, n) is Some {
        lemma_at(c, rm, mem, d, pl.p, n);
        let s = pos(reg_of(c, d.reg as nat), target(mem, pl.p, n)->Some_0.1 as int);
        lemma_nos_tc(m, pl.ty, cut(reg_of(c, d.reg as nat), s, n));
    } }
}

pub proof fn lemma_nos_tc(m: MirCrate, t: Ty, l: Cs)
    requires
        prim(m, t) is Some || pointee(m, t) is Some,
        szal(m, t) matches Some((n, _)) && n == l.len() && n > 0,
        tc(m, t, l, tfuel(m)) matches Some(v) && nos(v),
    ensures
        nos(l),
{
    let v = tc(m, t, l, tfuel(m))->Some_0;
    assert(!(v[0] is S));
    if prim(m, t) is None {
        if l.len() == 8 { lemma_nos_word(l); }
        else if l.len() == 16 {
            let (a, b) = (csub(l, 0, 8), csub(l, 8, 8));
            assert forall|i: int| 0 <= i < 8 implies !((#[trigger] tword(a)[i]) is S) by { assert(v[i] == tword(a)[i]); }
            assert forall|i: int| 0 <= i < 8 implies !((#[trigger] tword(b)[i]) is S) by { assert(v[i + 8] == tword(b)[i]); }
            lemma_nos_word(a);
            lemma_nos_word(b);
            assert forall|i: int| 0 <= i < 16 implies !((#[trigger] l[i]) is S) by { if i < 8 { assert(a[i] == l[i]); } else { assert(b[i - 8] == l[i]); } }
        }
    }
}

proof fn lemma_nos_word(l: Cs)
    requires
        l.len() == 8,
        nos(tword(l)),
    ensures
        nos(l),
{
    let k = tword(l);
    assert(!(k[0] is S));
    if !alnn(l) && !pubw(l) { assert forall|i: int| 0 <= i < 8 implies !((#[trigger] l[i]) is S) by { assert(pw(l[0]->P_0)[i] == l[i]); } }
}

/// Pointers in what is read stay in their regions.
pub open spec fn pds_ok(c: Cert, l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> ((#[trigger] l[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) }

pub proof fn lemma_cut_pds(c: Cert, k: nat, x: int, n: nat)
    requires
        regs_ok(c),
        k < c.regs@.len(),
    ensures
        pds_ok(c, cut(reg_of(c, k), x, n)),
{
    let r = reg_of(c, k);
    assert(reg_ok(c, c.regs@[k as int]));
    assert forall|i: int| 0 <= i < n implies ((#[trigger] cut(r, x, n)[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by {
        let j = pos(r, x + i);
        if 0 <= j < r.cells@.len() { assert(cut(r, x, n)[i] == r.cells@[j]); }
    }
}

pub proof fn lemma_cput_pds(c: Cert, a: Cs, o: nat, v: Cs)
    requires
        pds_ok(c, a),
        pds_ok(c, v),
        o + v.len() <= a.len(),
    ensures
        pds_ok(c, cput(a, o, v)),
{
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] cput(a, o, v)[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by {
        if o <= i < o + v.len() { assert(v[i - o] == v[i - o]); assert(a[i] == a[i]); }
    }
}

pub proof fn lemma_tc_pds(c: Cert, m: MirCrate, t: Ty, l: Cs, fuel: nat)
    requires
        pds_ok(c, l),
    ensures
        tc(m, t, l, fuel) matches Some(v) ==> pds_ok(c, v),
    decreases fuel, 0nat, 0nat,
{
    if fuel > 0 && szal(m, t) is Some && szal(m, t)->Some_0.0 == l.len() && rigid(m, t) is Some && prim(m, t) is None && tc(m, t, l, fuel) is Some {
        let f = (fuel - 1) as nat;
        match rigid(m, t)->Some_0 {
            RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => {
                if l.len() == 16 {
                    let v = tc(m, t, l, fuel)->Some_0;
                    assert forall|i: int| 0 <= i < 16 implies ((#[trigger] v[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by {
                        if v[i] is P { if i < 8 { assert(v[i] == l[i]); } else { assert(tword(csub(l, 8, 8))[i - 8] == csub(l, 8, 8)[i - 8]); assert(v[i] == l[i]); } }
                    }
                }
            },
            RigidTy::Pat(base, _) => lemma_tc_pds(c, m, base, l, f),
            RigidTy::Array(_, _) => if let (Some((e, z)), Some(k)) = (elem(m, t), arr_len(m, t)) { lemma_tc_elems_pds(c, m, e, z, l, f, k); lemma_mend_pds(c, tc_elems(m, e, z, l, f, k)->Some_0); },
            RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                if ts.len() == os.len() { lemma_tc_flds_pds(c, m, ts, os, l, f, ts.len()); lemma_mend_pds(c, tc_flds(m, ts, os, l, f, ts.len())->Some_0); }
            },
            RigidTy::Adt(_, _) => if let Some(row) = adt_row(m, t) {
                if row.kind is Union { lemma_mend_pds(c, l); } else { lemma_tc_vars_pds(c, m, t, l, f, row.variants@.len()); lemma_mend_pds(c, tc_vars(m, t, l, f, row.variants@.len())->Some_0); }
            },
            _ => {},
        }
    }
}

proof fn lemma_mend_pds(c: Cert, l: Cs)
    requires
        pds_ok(c, l),
    ensures
        pds_ok(c, mend(l)),
{
    assert forall|i: int| 0 <= i < l.len() implies ((#[trigger] mend(l)[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by { if whole(l, i) { assert(mend(l)[i] == l[i]); } }
}

proof fn lemma_tc_vars_pds(c: Cert, m: MirCrate, t: Ty, l: Cs, fuel: nat, n: nat)
    requires
        pds_ok(c, l),
    ensures
        tc_vars(m, t, l, fuel, n) matches Some(v) ==> pds_ok(c, v) && v.len() == l.len(),
    decreases fuel, 2nat, n,
{
    if n > 0 {
        let v = (n - 1) as nat;
        lemma_tc_vars_pds(c, m, t, l, fuel, v);
        if let (Some(ts), Some(os)) = (fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
            lemma_tc_flds_pds(c, m, ts, os, l, fuel, ts.len());
            if let (Some(a), Some(b)) = (tc_vars(m, t, l, fuel, v), tc_flds(m, ts, os, l, fuel, ts.len())) {
                assert forall|i: int| 0 <= i < l.len() implies ((#[trigger] cjoins(a, b)[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by { assert(a[i] == a[i] && b[i] == b[i]); }
            }
        }
    }
}

proof fn lemma_tc_flds_pds(c: Cert, m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Cs, fuel: nat, n: nat)
    requires
        pds_ok(c, l),
    ensures
        tc_flds(m, ts, os, l, fuel, n) matches Some(v) ==> pds_ok(c, v) && v.len() == l.len(),
    decreases fuel, 1nat, n,
{
    if 0 < n <= ts.len() {
        let i = (n - 1) as nat;
        lemma_tc_flds_pds(c, m, ts, os, l, fuel, i);
        if let (Some(a), Some(o), Some((z, _))) = (tc_flds(m, ts, os, l, fuel, i), off_at(os, i), szal(m, ts[i as int])) { if o + z <= l.len() {
            assert forall|j: int| 0 <= j < z implies ((#[trigger] csub(l, o, z)[j]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by { assert(csub(l, o, z)[j] == l[o + j]); }
            lemma_tc_pds(c, m, ts[i as int], csub(l, o, z), fuel);
            lemma_tc_len(m, ts[i as int], csub(l, o, z), fuel);
            if let Some(v) = tc(m, ts[i as int], csub(l, o, z), fuel) { lemma_cput_pds(c, a, o, v); }
        } }
    }
}

proof fn lemma_tc_elems_pds(c: Cert, m: MirCrate, e: Ty, z: nat, l: Cs, fuel: nat, n: nat)
    requires
        pds_ok(c, l),
    ensures
        tc_elems(m, e, z, l, fuel, n) matches Some(v) ==> pds_ok(c, v) && v.len() == l.len(),
    decreases fuel, 1nat, n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_tc_elems_pds(c, m, e, z, l, fuel, i);
        if let Some(a) = tc_elems(m, e, z, l, fuel, i) { if n * z <= l.len() {
            let o = i * z;
            assert(o + z == n * z) by (nonlinear_arith) requires o == i * z, n == i + 1;
            assert forall|j: int| 0 <= j < z implies ((#[trigger] csub(l, o, z)[j]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by { assert(csub(l, o, z)[j] == l[o + j]); }
            lemma_tc_pds(c, m, e, csub(l, o, z), fuel);
            lemma_tc_len(m, e, csub(l, o, z), fuel);
            if let Some(v) = tc(m, e, csub(l, o, z), fuel) { lemma_cput_pds(c, a, o, v); }
        } }
    }
}

/// A typed copy has as many cells.
pub proof fn lemma_tc_len(m: MirCrate, t: Ty, l: Cs, fuel: nat)
    ensures
        tc(m, t, l, fuel) matches Some(v) ==> v.len() == l.len(),
{
    // of uninitialised bytes, in a run without objects
    let c = Cert { regs: arbitrary(), qs: arbitrary(), wq: arbitrary() };
    let mem = Mem { objs: seq![], log: seq![], maps: seq![] };
    lemma_raw_blank(c, seq![], mem, l);
    lemma_tc(c, seq![], mem, m, t, l, blank(l.len()), fuel);
}

pub proof fn lemma_rd_pds(c: Cert, m: MirCrate, d: Pd, t: Ty)
    requires
        regs_ok(c),
        d.reg < c.regs@.len(),
    ensures
        rd(c, m, d, t) matches Some(l) ==> pds_ok(c, l),
{
    if let Some((n, _)) = szal(m, t) {
        lemma_cut_pds(c, d.reg as nat, d.lo as int, n);
        lemma_tc_pds(c, m, t, cut(reg_of(c, d.reg as nat), d.lo as int, n), tfuel(m));
    }
}

/// **A pointer value**, of one word or two.
pub proof fn lemma_aptrs(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        regs_ok(c),
        raw(c, rm, mem, l, bs),
        pds_ok(c, l),
        aptrs(l) is Some,
    ensures
        split_ptr(bs) matches Ok((p, meta)) ==> ptok(c, rm, mem, aptrs(l)->Some_0.0, p) && (meta is Some <==> aptrs(l)->Some_0.1) && (meta matches Some(q) ==> wptr(rm, q)),
        pd_ok(c, aptrs(l)->Some_0.0),
        nos(l),
{
    if l.len() == 8 { assert(l[0] == l[0]); lemma_aptr(c, rm, mem, l, bs); } else {
        let (a, b) = (csub(l, 0, 8), csub(l, 8, 8));
        lemma_raw_part(c, rm, mem, l, bs, 0, 8);
        lemma_raw_part(c, rm, mem, l, bs, 8, 8);
        assert(a[0] == l[0] && b[0] == l[8]);
        lemma_aptr(c, rm, mem, a, part(bs, 0, 8));
        lemma_aptr(c, rm, mem, b, part(bs, 8, 8));
        assert forall|i: int| 0 <= i < 16 implies !((#[trigger] l[i]) is S) by { if i < 8 { assert(a[i] == l[i]); } else { assert(b[i - 8] == l[i]); } }
    }
}

proof fn lemma_afld(c: Cert, rm: Rm, m: MirCrate, mem: Mem, pl: Pl, a: Ap, i: nat, ft: Ty)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        plok(c, rm, mem, pl, a),
        afld(c, m, a, i, ft) is Some,
    ensures
        meta_pub(labs(c, rm, mem), mem, pl.meta),
        fld_pl(m, mem, pl, i, ft) matches Ok(q) ==> plok(c, rm, mem, q, afld(c, m, a, i, ft)->Some_0),
{
    if let Some(d) = pl.meta {
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 1, prov: d.prov }, 8);
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 2, prov: d.prov }, 8);
    }
    if let Ok(q) = fld_pl(m, mem, pl, i, ft) {
        let (l, fl) = (layout(m, a.ty)->Some_0, layout(m, ft)->Some_0);
        let o = foff(m, l, a.ty, a.var, i)->Some_0;
        let p = match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p };
        assert(ptok(c, rm, mem, a.d, p));
        if unsz_lay(fl) {
            assert(q.p.prov == p.prov);
            assert(wptr(rm, q.p));
            if q.p != p && p.prov is Some && p.prov->Some_0 is Obj { assert(ook(c, rm, mem, reg_of(c, rm[p.prov->Some_0->Obj_id as int]), mem.objs[p.prov->Some_0->Obj_id as int])); }
            if q.p.prov is Some && q.p.prov->Some_0 is Obj { lemma_wd(c, rm, mem, q.p); }
        } else {
            assert(round(o, 1) == o);
            lemma_shift_add(c, rm, mem, a.d, p, o);
        }
    }
}

proof fn lemma_aelem(c: Cert, rm: Rm, m: MirCrate, mem: Mem, pl: Pl, a: Ap, i: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        plok(c, rm, mem, pl, a),
        aelem(c, m, a) is Some,
    ensures
        elem_pl(m, mem, pl, i) matches Ok(q) ==> plok(c, rm, mem, q, aelem(c, m, a)->Some_0),
{
    if elem_pl(m, mem, pl, i) is Ok { lemma_shift_step(c, rm, mem, a.d, pl.p, elem(m, a.ty)->Some_0.1, i as int, if a.wide { None } else { arr_len(m, a.ty) }); }
}

pub proof fn lemma_aproj(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, pl: Pl, a: Ap, pe: ProjectionElem)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        plok(c, rm, mem, pl, a),
        aproj(c, m, b, ls, a, pe) is Some,
    ensures
        proj_pub(m, labs(c, rm, mem), b, mem, fr, pl, pe),
        proj(m, e, b, mem, fr, pl, pe) matches Ok(q) ==> plok(c, rm, mem, q, aproj(c, m, b, ls, a, pe)->Some_0),
{
    match pe {
        ProjectionElem::Deref => {
            let l = rd(c, m, a.d, a.ty)->Some_0;
            lemma_rd_pds(c, m, a.d, a.ty);
            lemma_read(c, rm, m, e, mem, a.d, pl);
            lemma_raw_blank(c, rm, mem, l);
            lemma_aptrs(c, rm, mem, l, blank(l.len()));
            lemma_rd_pub(c, rm, m, mem, a.d, pl);
            if let Ok(v) = get(m, e, mem, pl) { lemma_aptrs(c, rm, mem, l, v.bs); }
        },
        ProjectionElem::Field(i, ft) => lemma_afld(c, rm, m, mem, pl, a, i as nat, ft),
        ProjectionElem::Index(x) => {
            lemma_base(c, rm, mem, b, fr, ls, x as nat);
            let ip = loc_pl(b, mem, fr, x as nat)->Ok_0;
            lemma_rd_pub(c, rm, m, mem, at0(ls[x as int]), ip);
            if let Ok(v) = get(m, e, mem, ip) { if let Ok(i) = int_val(v.bs) { lemma_aelem(c, rm, m, mem, pl, a, i as nat); } }
        },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => {
            if let (Some((_, z)), Ok(n)) = (elem(m, a.ty), pl_len(m, pl)) {
                if !from_end { lemma_shift_add(c, rm, mem, a.d, pl.p, offset as nat * z); }
                else if !a.wide && offset <= n { lemma_shift_add(c, rm, mem, a.d, pl.p, (n - offset) as nat * z); }
                else if offset <= n { lemma_aelem(c, rm, m, mem, pl, a, (n - offset) as nat); }
            }
        },
        ProjectionElem::Subslice { from, .. } => { lemma_shift_add(c, rm, mem, a.d, pl.p, from as nat * elem(m, a.ty)->Some_0.1); },
        _ => {},
    }
}

proof fn lemma_aprojs(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, base: Pl, a: Ap, ps: Seq<ProjectionElem>, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        plok(c, rm, mem, base, a),
        aprojs(c, m, b, ls, a, ps, n) is Some,
    ensures
        projs_pub(m, e, labs(c, rm, mem), b, mem, fr, base, ps, n),
        projs(m, e, b, mem, fr, base, ps, n) matches Ok(q) ==> plok(c, rm, mem, q, aprojs(c, m, b, ls, a, ps, n)->Some_0),
    decreases n,
{
    hide(aproj);
    hide(proj);
    hide(proj_pub);
    hide(plok);
    if n > 0 {
        lemma_aprojs(c, rm, m, e, b, mem, fr, ls, base, a, ps, (n - 1) as nat);
        if let Ok(q) = projs(m, e, b, mem, fr, base, ps, (n - 1) as nat) { lemma_aproj(c, rm, m, e, b, mem, fr, ls, q, aprojs(c, m, b, ls, a, ps, (n - 1) as nat)->Some_0, ps[n - 1]); }
    }
}

/// **A place of a run is where the certificate says**, and nothing it was found by is secret.
pub proof fn lemma_aplace(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, p: Place)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        aplace(c, m, b, ls, p) is Some,
    ensures
        place_pub(m, e, labs(c, rm, mem), b, mem, fr, p),
        place(m, e, b, mem, fr, p) matches Ok(q) ==> plok(c, rm, mem, q, aplace(c, m, b, ls, p)->Some_0),
{
    lemma_base(c, rm, mem, b, fr, ls, p.local as nat);
    lemma_aprojs(c, rm, m, e, b, mem, fr, ls, loc_pl(b, mem, fr, p.local as nat)->Ok_0, Ap { d: at0(ls[p.local as int]), ty: b.locals@[p.local as int].ty, var: None, wide: false }, p.projection@, p.projection@.len());
}

/// Computed places are in their regions, whatever the run.
pub proof fn lemma_aproj_ok(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, a: Ap, pe: ProjectionElem)
    requires
        regs_ok(c),
        pd_ok(c, a.d),
    ensures
        aproj(c, m, b, ls, a, pe) matches Some(q) ==> pd_ok(c, q.d),
{
    let r = reg_of(c, a.d.reg as nat);
    lemma_pd(c, a.d);
    assert forall|x: nat| pd_ok(c, #[trigger] padd(r, a.d, x)) by { lemma_padd_ok(r, a.d, x); lemma_pd(c, padd(r, a.d, x)); }
    assert forall|s: nat, n: Option<nat>| pd_ok(c, #[trigger] pstep(r, a.d, s, n)) by { lemma_pstep_ok(r, a.d, s, n); lemma_pd(c, pstep(r, a.d, s, n)); }
    assert(pd_ok(c, wd()));
    if pe is Deref {
        if let Some(l) = rd(c, m, a.d, a.ty) {
            lemma_rd_pds(c, m, a.d, a.ty);
            if aptrs(l) is Some { if l.len() == 16 { assert(csub(l, 0, 8)[0] == l[0]); } assert(l[0] == l[0]); }
        }
    }
}

pub proof fn lemma_aplace_ok(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, p: Place)
    requires
        regs_ok(c),
        forall|x: int| 0 <= x < ls.len() ==> (#[trigger] ls[x]) < c.regs@.len(),
    ensures
        aplace(c, m, b, ls, p) matches Some(a) ==> pd_ok(c, a.d),
{
    if p.local < ls.len() && p.local < b.locals@.len() {
        let a = Ap { d: at0(ls[p.local as int]), ty: b.locals@[p.local as int].ty, var: None, wide: false };
        assert(reg_ok(c, c.regs@[a.d.reg as int]));
        lemma_aprojs_ok(c, m, b, ls, a, p.projection@, p.projection@.len());
    }
}

proof fn lemma_aprojs_ok(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, a: Ap, ps: Seq<ProjectionElem>, n: nat)
    requires
        regs_ok(c),
        pd_ok(c, a.d),
    ensures
        aprojs(c, m, b, ls, a, ps, n) matches Some(q) ==> pd_ok(c, q.d),
    decreases n,
{
    hide(aproj);
    if 0 < n <= ps.len() {
        lemma_aprojs_ok(c, m, b, ls, a, ps, (n - 1) as nat);
        if let Some(q) = aprojs(c, m, b, ls, a, ps, (n - 1) as nat) { lemma_aproj_ok(c, m, b, ls, q, ps[n - 1]); }
    }
}

} // verus!
