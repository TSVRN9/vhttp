//! The deep tables' exec (CT-PROVE9 S3): the round over every instance, the fixpoint (fuel, fail-closed), the concrete
//! pair table `c`, and `d_closed` of the result.
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_deep::*;
use crate::taint_dx::*;
use crate::taint_dcall::*;
use crate::taint_dw::*;
use crate::taint_dterm::*;
use crate::taint_x::FnTab;
use vstd::prelude::*;

verus! {

/// What a round needs of the instance table.
pub open spec fn round_req(m: MirCrate, pol: crate::policy::Policy, tp: TPol, tabs: Seq<FnTab>, ins: Seq<XInst>, byfn: Seq<Vec<usize>>) -> bool {
    tabs_all(m, pol, tp, tabs) && byfn.len() == m.insts@.len() && xis_wf(ins) && byfn_ok(ins, byfn) && ins_shape(m, ins)
}

/// Every analysed instance of the table is closed but for its concrete pairs.
pub open spec fn all_ok(m: MirCrate, pol: crate::policy::Policy, tp: TPol, dt: DTabs, o: Seq<bool>, n: int) -> bool {
    forall|x: int| 0 <= x < n && #[trigger] analysed(m, pol, dt.ins[x].j)
        ==> inst_ok(m, pol, tp, dt, o, x as nat, dt.ins[x].j, inst_body(m, dt.ins[x].j)->Some_0)
}

/// One round: every instance's pass. When nothing changed, every analysed instance is closed (`inst_ok`).
pub fn x_round(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>,
    wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>, kmax: usize, tm: &mut crate::taint_kx::TyM) -> (ch: bool)
    requires round_req(*m, *pol, *tp, tabs@, old(ins)@, old(byfn)@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures round_req(*m, *pol, *tp, tabs@, final(ins)@, final(byfn)@), ins_keep(old(ins)@, final(ins)@),
        crate::taint_kx::tym_ok(*m, *final(tm)),
        !ch ==> xis_same(old(ins)@, final(ins)@) && forall|dt: DTabs| #[trigger] dt_of(dt, final(ins)@, wr@, wu@) ==>
            all_ok(*m, *pol, *tp, dt, ob@, final(ins)@.len() as int),
{
    let ghost i0 = ins@;
    let n0 = ins.len();
    let mut c = false;
    let mut x: usize = 0;
    while x < n0
        invariant x <= n0, n0 == i0.len(), round_req(*m, *pol, *tp, tabs@, ins@, byfn@), ins_keep(i0, ins@),
            crate::taint_kx::tym_ok(*m, *tm),
            !c ==> xis_same(i0, ins@) && forall|dt: DTabs| #[trigger] dt_of(dt, ins@, wr@, wu@) ==> all_ok(*m, *pol, *tp, dt, ob@, x as int),
        decreases n0 - x,
    {
        let ghost i1 = ins@;
        let j = ins[x].j;
        proof {
            assert(ins_shape(*m, ins@));
            assert(shape_ok(*m, ins@[x as int]));
            assert(j < tabs@.len()) by { lemma_body_lt(*m, j as nat); }
            assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int]));
        }
        if tabs[j].analysed {
            let b = match x_inst_body(m, j) { Some(b) => b, None => { proof { assert(false); } return true; } };
            x_inst(m, pol, tp, tabs, b, ins, byfn, x, j, wr, wu, ob, kmax, tm, &mut c);
        }
        proof {
            assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
                && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
                assert(i1[z].j == i0[z].j);
            }
            if !c {
                assert(xis_view(i1) == xis_view(ins@));
                assert forall|dt: DTabs| #[trigger] dt_of(dt, ins@, wr@, wu@) implies all_ok(*m, *pol, *tp, dt, ob@, x + 1) by {
                    assert(dt_of(dt, i1, wr@, wu@));
                    assert(dt.ins[x as int].j == j as nat);
                }
            }
        }
        x += 1;
    }
    proof {
        if !c { assert(xis_view(i0).len() == xis_view(ins@).len()); }
    }
    c
}

/// An instance of fn `j` lies in range.
pub proof fn lemma_body_lt(m: MirCrate, j: nat)
    requires inst_body(m, j) is Some,
    ensures j < m.insts@.len(),
{
}

} // verus!

verus! {

// ------------------------------------------------------------------ the fixpoint

/// Every analysed fn has an instance.
pub open spec fn has_entries(m: MirCrate, pol: crate::policy::Policy, ins: Seq<XInst>, n: nat) -> bool {
    forall|i: nat| i < n && #[trigger] analysed(m, pol, i) ==> exists|x: int| 0 <= x < ins.len() && #[trigger] ins[x].j == i
}

/// `n` empty context rows.
pub fn x_ctx_rows(n: usize) -> (r: Vec<Vec<XPair>>)
    ensures r@.len() == n, forall|k: int| 0 <= k < n ==> (#[trigger] r@[k])@.len() == 0,
{
    let mut r: Vec<Vec<XPair>> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n, forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k])@.len() == 0,
        decreases n - r@.len(),
    {
        r.push(Vec::new());
    }
    r
}

/// The entry instances: one per analysed fn, from no caller.
pub fn x_entries(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>) -> (r: (Vec<XInst>, Vec<Vec<usize>>))
    requires tabs_all(*m, *pol, *tp, tabs@),
    ensures round_req(*m, *pol, *tp, tabs@, r.0@, r.1@), has_entries(*m, *pol, r.0@, m.insts@.len()),
{
    let n = tabs.len();
    let mut ins: Vec<XInst> = Vec::new();
    let mut byfn: Vec<Vec<usize>> = Vec::new();
    while byfn.len() < n
        invariant byfn@.len() <= n, forall|j: int| 0 <= j < byfn@.len() ==> (#[trigger] byfn@[j])@.len() == 0,
        decreases n - byfn@.len(),
    {
        byfn.push(Vec::new());
    }
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == tabs@.len(), tabs_all(*m, *pol, *tp, tabs@), round_req(*m, *pol, *tp, tabs@, ins@, byfn@),
            has_entries(*m, *pol, ins@, i as nat),
        decreases n - i,
    {
        proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, i as nat, tabs@[i as int])); }
        if tabs[i].analysed {
            let b = match x_inst_body(m, i) { Some(b) => b, None => { proof { assert(false); } return (ins, byfn); } };
            let ghost i0 = ins@;
            let ghost y0 = byfn@;
            let y = ins.len();
            let xi = XInst { j: i, ctx: x_ctx_rows(b.arg_count), f: x_rows(b.locals.len()), cs: vec_zeros(b.blocks.len()) };
            ins.push(xi);
            let mut bl: Vec<usize> = Vec::new();
            std::mem::swap(&mut bl, &mut byfn[i]);
            bl.push(y);
            byfn.set(i, bl);
            proof {
                assert(ins@[y as int] == xi);
                assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by { if z < y { assert(ins@[z] == i0[z]); } }
                assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
                    if j2 != i as int || w2 < y0[j2]@.len() { assert(byfn_ok(i0, y0)); assert(byfn@[j2]@[w2] == y0[j2]@[w2]); }
                }
                assert forall|z: int| 0 <= z < ins@.len() implies #[trigger] shape_ok(*m, ins@[z]) by {
                    if z < y { assert(ins@[z] == i0[z]); assert(ins_shape(*m, i0)); }
                }
                assert forall|i2: nat| i2 < i + 1 && #[trigger] analysed(*m, *pol, i2) implies exists|x: int| 0 <= x < ins@.len() && #[trigger] ins@[x].j == i2 by {
                    if i2 < i { let x = choose|x: int| 0 <= x < i0.len() && #[trigger] i0[x].j == i2; assert(ins@[x] == i0[x]); }
                    else { assert(ins@[y as int].j == i2); }
                }
            }
        } else {
            proof {
                assert forall|i2: nat| i2 < i + 1 && #[trigger] analysed(*m, *pol, i2) implies exists|x: int| 0 <= x < ins@.len() && #[trigger] ins@[x].j == i2 by {}
            }
        }
        i += 1;
    }
    (ins, byfn)
}

/// The rounds, at most `fuel`: the instance table once a round changes nothing, or `None` (fail-closed).
pub fn x_dfix(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>,
    kmax: usize, fuel: usize, tm: &mut crate::taint_kx::TyM) -> (r: Option<Vec<XInst>>)
    requires tabs_all(*m, *pol, *tp, tabs@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures crate::taint_kx::tym_ok(*m, *final(tm)),
        r matches Some(ins) ==> xis_wf(ins@) && ins_shape(*m, ins@) && has_entries(*m, *pol, ins@, m.insts@.len())
            && forall|dt: DTabs| #[trigger] dt_of(dt, ins@, wr@, wu@) ==> all_ok(*m, *pol, *tp, dt, ob@, ins@.len() as int),
{
    let (mut ins, mut byfn) = x_entries(m, pol, tp, tabs);
    let mut k: usize = 0;
    while k < fuel
        invariant round_req(*m, *pol, *tp, tabs@, ins@, byfn@), has_entries(*m, *pol, ins@, m.insts@.len()), crate::taint_kx::tym_ok(*m, *tm),
        decreases fuel - k,
    {
        let ghost i0 = ins@;
        let ch = x_round(m, pol, tp, tabs, &mut ins, &mut byfn, wr, wu, ob, kmax, tm);
        proof {
            assert forall|i2: nat| i2 < m.insts@.len() && #[trigger] analysed(*m, *pol, i2) implies exists|x: int| 0 <= x < ins@.len() && #[trigger] ins@[x].j == i2 by {
                let x = choose|x: int| 0 <= x < i0.len() && #[trigger] i0[x].j == i2;
                assert(ins@[x].j == i0[x].j);
            }
        }
        if !ch { return Some(ins); }
        k += 1;
    }
    None
}

} // verus!

verus! {

// ------------------------------------------------------------------ the concrete pair table

pub open spec fn cc_view(c: Seq<Vec<Vec<XPair>>>) -> Seq<Seq<ISet<(Seq<DStep>, DK)>>> {
    Seq::new(c.len(), |i: int| xcs_view(c[i]@))
}

/// Every secrecy fact of instance `x`'s nodes is a pair of its fn's row.
pub open spec fn c_has(m: MirCrate, c: Seq<Vec<Vec<XPair>>>, x: XInst) -> bool {
    forall|l: nat, g: DF| #[trigger] dnode(xt_view(x.f@), l).contains(g) && dsk(g.k) ==> chas(cc_view(c), x.j as nat, l, (g.p, g.k))
}

/// Add instance `x`'s secrecy facts to row set `cr` (its fn's rows).
fn x_c_add(cr: &mut Vec<Vec<XPair>>, f: &Vec<Vec<XFact>>)
    requires old(cr)@.len() == f@.len(), xt_wf(f@),
    ensures final(cr)@.len() == old(cr)@.len(),
        forall|l: int, x: (Seq<DStep>, DK)| 0 <= l < old(cr)@.len() && #[trigger] xc_view(old(cr)@[l]@).contains(x) ==> xc_view(final(cr)@[l]@).contains(x),
        forall|l: int, g: DF| 0 <= l < f@.len() && #[trigger] xs_view(f@[l]@).contains(g) && dsk(g.k) ==> xc_view(final(cr)@[l]@).contains((g.p, g.k)),
{
    let ghost c0 = cr@;
    let mut l: usize = 0;
    while l < f.len()
        invariant l <= f@.len(), cr@.len() == f@.len(), c0.len() == f@.len(), xt_wf(f@),
            forall|l2: int| l <= l2 < cr@.len() ==> #[trigger] cr@[l2] == c0[l2],
            forall|l2: int, x: (Seq<DStep>, DK)| 0 <= l2 < c0.len() && #[trigger] xc_view(c0[l2]@).contains(x) ==> xc_view(cr@[l2]@).contains(x),
            forall|l2: int, g: DF| 0 <= l2 < l && #[trigger] xs_view(f@[l2]@).contains(g) && dsk(g.k) ==> xc_view(cr@[l2]@).contains((g.p, g.k)),
        decreases f.len() - l,
    {
        let mut row: Vec<XPair> = Vec::new();
        std::mem::swap(&mut row, &mut cr[l]);
        let ghost r0 = row@;
        let n = &f[l];
        let mut q: usize = 0;
        while q < n.len()
            invariant q <= n@.len(), *n == f@[l as int],
                forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(r0).contains(x) ==> xc_view(row@).contains(x),
                forall|w: int| 0 <= w < q && dsk((#[trigger] n@[w]).k) ==> xc_view(row@).contains((n@[w].p@, n@[w].k)),
            decreases n.len() - q,
        {
            if x_dsk(&n[q].k) {
                let ghost rw = row@;
                row.push((x_path_copy(&n[q].p), x_dk_copy(&n[q].k)));
                proof {
                    assert(row@[rw.len() as int].0@ == n@[q as int].p@);
                    assert forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(r0).contains(x) implies xc_view(row@).contains(x) by {
                        let z = choose|z: int| 0 <= z < rw.len() && (#[trigger] rw[z]).0@ == x.0 && rw[z].1 == x.1;
                        assert(row@[z] == rw[z]);
                    }
                    assert forall|w: int| 0 <= w < q + 1 && dsk((#[trigger] n@[w]).k) implies xc_view(row@).contains((n@[w].p@, n@[w].k)) by {
                        if w < q { let z = choose|z: int| 0 <= z < rw.len() && (#[trigger] rw[z]).0@ == n@[w].p@ && rw[z].1 == n@[w].k; assert(row@[z] == rw[z]); }
                    }
                }
            }
            q += 1;
        }
        let ghost c1 = cr@;
        cr.set(l, row);
        proof {
            assert forall|l2: int, x: (Seq<DStep>, DK)| 0 <= l2 < c0.len() && #[trigger] xc_view(c0[l2]@).contains(x) implies xc_view(cr@[l2]@).contains(x) by {
                if l2 != l as int { assert(cr@[l2] == c1[l2]); } else { assert(r0 == c0[l2]@); }
            }
            assert forall|l2: int, g: DF| 0 <= l2 < l + 1 && #[trigger] xs_view(f@[l2]@).contains(g) && dsk(g.k) implies xc_view(cr@[l2]@).contains((g.p, g.k)) by {
                if l2 < l { assert(cr@[l2] == c1[l2]); }
                else {
                    let w = choose|w: int| 0 <= w < n@.len() && xf_view(#[trigger] n@[w]) == g;
                }
            }
        }
        l += 1;
    }
}

} // verus!

verus! {

/// The concrete pair table: per fn and local, every secrecy pair some instance of the fn holds there.
pub fn x_ctab(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, ins: &Vec<XInst>) -> (c: Vec<Vec<Vec<XPair>>>)
    requires tabs_all(*m, *pol, *tp, tabs@), ins_shape(*m, ins@), xis_wf(ins@),
    ensures c@.len() == m.insts@.len(), forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i])@.len() == tabs@[i].nloc,
        forall|x: int| 0 <= x < ins@.len() ==> #[trigger] c_has(*m, c@, ins@[x]),
{
    let n = tabs.len();
    let mut c: Vec<Vec<Vec<XPair>>> = Vec::new();
    while c.len() < n
        invariant c@.len() <= n, n == tabs@.len(), forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i])@.len() == tabs@[i].nloc,
        decreases n - c@.len(),
    {
        let k = c.len();
        c.push(x_ctx_rows(tabs[k].nloc));
    }
    let mut x: usize = 0;
    while x < ins.len()
        invariant x <= ins@.len(), c@.len() == n, n == tabs@.len(), tabs_all(*m, *pol, *tp, tabs@), ins_shape(*m, ins@), xis_wf(ins@),
            forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i])@.len() == tabs@[i].nloc,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] c_has(*m, c@, ins@[x2]),
        decreases ins.len() - x,
    {
        let j = ins[x].j;
        proof {
            assert(shape_ok(*m, ins@[x as int]));
            lemma_body_lt(*m, j as nat);
            assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int]));
            assert(xi_wf(ins@[x as int]));
        }
        let ghost c0 = c@;
        let mut cr: Vec<Vec<XPair>> = Vec::new();
        std::mem::swap(&mut cr, &mut c[j]);
        x_c_add(&mut cr, &ins[x].f);
        c.set(j, cr);
        proof {
            assert forall|x2: int| 0 <= x2 < x + 1 implies #[trigger] c_has(*m, c@, ins@[x2]) by {
                let jj = ins@[x2].j;
                assert forall|l: nat, g: DF| #[trigger] dnode(xt_view(ins@[x2].f@), l).contains(g) && dsk(g.k) implies chas(cc_view(c@), jj as nat, l, (g.p, g.k)) by {
                    if jj < c@.len() && l < cc_view(c@)[jj as int].len() {
                        if x2 < x as int {
                            assert(c_has(*m, c0, ins@[x2]));
                            assert(chas(cc_view(c0), jj as nat, l, (g.p, g.k)));
                            if jj != j { assert(c@[jj as int] == c0[jj as int]); }
                            else { assert(xc_view(c0[jj as int]@[l as int]@).contains((g.p, g.k))); }
                        } else {
                            assert(xs_view(ins@[x2].f@[l as int]@).contains(g));
                        }
                    }
                }
            }
        }
        x += 1;
    }
    c
}

} // verus!

verus! {

// ------------------------------------------------------------------ the closed tables

pub open spec fn dt_from(ins: Seq<XInst>, c: Seq<Vec<Vec<XPair>>>, wr: Seq<bool>, wu: Seq<bool>) -> DTabs {
    DTabs { ins: xis_view(ins), c: cc_view(c), wr, wu }
}

/// The deep tables: the write tables, the instances' fixpoint (at most `fuel` rounds, `kmax` instances per fn before
/// widening) and the concrete pairs. `Some` only when closed (`d_closed`); `None` fails closed.
pub fn x_dtabs(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, ob: &Vec<bool>, kmax: usize, fuel: usize,
    tm: &mut crate::taint_kx::TyM) -> (r: Option<(Vec<XInst>, Vec<Vec<Vec<XPair>>>, Vec<bool>, Vec<bool>)>)
    requires tabs_all(*m, *pol, *tp, tabs@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures crate::taint_kx::tym_ok(*m, *final(tm)),
        r matches Some((ins, c, wr, wu)) ==> xis_wf(ins@) && d_closed(*m, *pol, *tp, ob@, dt_from(ins@, c@, wr@, wu@)),
{
    let (wr, wu) = match x_wtabs(m, pol, tp, tabs) { Some(w) => w, None => return None };
    let ins = match x_dfix(m, pol, tp, tabs, &wr, &wu, ob, kmax, fuel, tm) { Some(v) => v, None => return None };
    let c = x_ctab(m, pol, tp, tabs, &ins);
    proof {
        let dt = dt_from(ins@, c@, wr@, wu@);
        assert(dt_of(dt, ins@, wr@, wu@));
        assert(w_closed(*m, dt));
        assert(dshape(*m, dt)) by {
            assert forall|i: nat| i < m.insts@.len() && #[trigger] inst_body(*m, i) is Some implies dt.c[i as int].len() == inst_body(*m, i)->Some_0.locals@.len() by {
                assert(crate::taint_x::tab_ok(*m, *pol, *tp, i, tabs@[i as int]));
            }
            assert forall|x: int| 0 <= x < dt.ins.len() && #[trigger] inst_body(*m, dt.ins[x].j) is Some implies {
                let b = inst_body(*m, dt.ins[x].j)->Some_0;
                dt.ins[x].f.len() == b.locals@.len() && dt.ins[x].cs.len() == b.blocks@.len() && dt.ins[x].ctx.len() == b.arg_count
            } by { assert(shape_ok(*m, ins@[x])); }
        }
        assert forall|i: nat| i < m.insts@.len() && #[trigger] analysed(*m, *pol, i) implies exists|x: int| 0 <= x < dt.ins.len() && #[trigger] dt.ins[x].j == i by {
            let x = choose|x: int| 0 <= x < ins@.len() && #[trigger] ins@[x].j == i;
            assert(dt.ins[x].j == i);
        }
        assert forall|x: int| 0 <= x < dt.ins.len() && #[trigger] analysed(*m, *pol, dt.ins[x].j)
            implies d_inst(*m, *pol, *tp, dt, ob@, x as nat, dt.ins[x].j, inst_body(*m, dt.ins[x].j)->Some_0) by {
            assert(all_ok(*m, *pol, *tp, dt, ob@, ins@.len() as int));
            assert(c_has(*m, c@, ins@[x]));
            assert(dt.ins[x].f == xt_view(ins@[x].f@));
            lemma_inst_ok(*m, *pol, *tp, dt, ob@, x as nat, dt.ins[x].j, inst_body(*m, dt.ins[x].j)->Some_0);
        }
    }
    Some((ins, c, wr, wu))
}

} // verus!
