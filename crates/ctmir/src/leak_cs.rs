//! Labels of one run: raw copies and statements.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ raw copies

/// A pointer's word around offset `x` of a region.
proof fn lemma_cat_word(r: Reg, x: int, d: Pd, j: u8)
    requires
        wf(r.cells@),
        r.rep ==> r.cells@.len() > 0,
        cat(r, x) == Cell::P(d, j),
    ensures
        j < 8,
        forall|h: int| 0 <= h < 8 ==> (#[trigger] cat(r, x - j + h)) == Cell::P(d, h as u8),
{
    let (l, i, z) = (r.cells@, pos(r, x), r.cells@.len() as int);
    assert(l[i] == Cell::P(d, j));
    assert(whole(l, i));
    assert forall|h: int| 0 <= h < 8 implies (#[trigger] cat(r, x - j + h)) == Cell::P(d, h as u8) by {
        assert(l[i - j + h] == Cell::P(d, h as u8));
        if r.rep { lemma_rep_at(x, h - j, z); assert(x + (h - j) == x - j + h); }
    }
}

/// The cells of a raw copy may go where they go.
proof fn lemma_mv_cto(c: Cert, d1: Pd, d2: Pd, z: nat, lim: Option<nat>, s: int, q: int, n: nat)
    requires
        regs_ok(c),
        d1.reg < c.regs@.len() && d2.reg < c.regs@.len(),
        mv_ok(c, d1, d2, z, lim),
        pin(d1, s) && pin(d2, q),
        roomy(reg_of(c, d1.reg as nat), s, n * z) && roomy(reg_of(c, d2.reg as nat), q, n * z),
        lim matches Some(k) ==> n * z <= k,
    ensures
        cto(mend(cut(reg_of(c, d1.reg as nat), s, n * z)), cut(reg_of(c, d2.reg as nat), q, n * z)),
{
    let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
    let w = n * z;
    let (v, k) = (cut(r1, s, w), cut(r2, q, w));
    assert(reg_ok(c, c.regs@[d1.reg as int]) && reg_ok(c, c.regs@[d2.reg as int]));
    if z == 0 { assert(w == 0) by (nonlinear_arith) requires w == n * z, z == 0; } else {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n as int, z as int);
        assert forall|i: int| 0 <= i < w implies cto1(#[trigger] mend(v)[i], k[i]) && (mend(v)[i] is N || whole(k, i)) by {
            assert(mv1(r1, r2, s, q, i, z));
            let (a, b) = (v[i], k[i]);
            assert(a == cat(r1, s + i) && b == cat(r2, q + i));
            if let Cell::P(d, j) = a {
                lemma_cat_word(r1, s + i, d, j);
                if !(b is S) {
                    lemma_rep_block(i, j as int, z as int, w as int);
                    assert(whole(v, i)) by { assert forall|h: int| 0 <= h < 8 implies (#[trigger] v[i - j + h]) == Cell::P(d, h as u8) by { assert(cat(r1, s + i - j + h) == Cell::P(d, h as u8)); } }
                    if let Cell::P(e, g) = b {
                        lemma_cat_word(r2, q + i, e, g);
                        assert(g == j);
                        assert(whole(k, i)) by { assert forall|h: int| 0 <= h < 8 implies (#[trigger] k[i - j + h]) == Cell::P(e, h as u8) by { assert(cat(r2, q + i - j + h) == Cell::P(e, h as u8)); } }
                    }
                }
            } else { assert(whole(v, i)); }
        }
    }
}

/// **A raw copy** of `n` values.
pub proof fn lemma_mv(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, d1: Pd, d2: Pd, p: PV, q: PV, t: Ty, n: nat, ap: bool, lim: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        ptok(c, rm, mem, d1, p),
        ptok(c, rm, mem, d2, q),
        szal(m, t) matches Some((z, _)) && mv_ok(c, d1, d2, z, lim) && (lim matches Some(k) ==> n * z <= k),
    ensures
        copy_mem(m, e, mem, t, p, q, n, ap) matches Ok(m2) ==> kpt(c, rm, mem, m2),
        move_to(labs(c, rm, mem), mem, p, q, n * szal(m, t)->Some_0.0),
{
    let (z, al) = szal(m, t)->Some_0;
    let w = n * z;
    if w > 0 && target(mem, p, w) is Some && target(mem, q, w) is Some {
        lemma_at(c, rm, mem, d1, p, w);
        lemma_at(c, rm, mem, d2, q, w);
        let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
        let ((i, o), (_, o2)) = (target(mem, p, w)->Some_0, target(mem, q, w)->Some_0);
        let (s1, s2) = (pos(r1, o as int), pos(r2, o2 as int));
        let v = cut(r1, s1, w);
        let bs = mem.objs[i as int].bytes.subrange(o as int, (o + w) as int);
        lemma_mv_cto(c, d1, d2, z, lim, s1, s2, n);
        lemma_mended(c, rm, mem, v, bs);
        lemma_write1(c, rm, mem, d2, q, mend(v), bs, al);
        lemma_mend(v);
        lemma_jup_cls(v, mend(v));
        lemma_lle_trans(clss(v), clss(mend(v)), cl_at(labs(c, rm, mem), mem, q, w));
    }
}

} // verus!
