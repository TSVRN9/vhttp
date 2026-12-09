//! The deep tables' exec (CT-PROVE9 S3): the instance table, calls (followed, root, heap-model, opaque) and drops, each
//! adding its rule's conclusions so that, when nothing changed, the rule holds of the table (`taint_deep`).
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_deep::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
use crate::taint_dx::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the instance table

/// One instance (exec `DInst`).
pub struct XInst {
    pub j: usize,
    pub ctx: Vec<Vec<XPair>>,
    pub f: Vec<Vec<XFact>>,
    pub cs: Vec<usize>,
}

pub open spec fn xcs_view(c: Seq<Vec<XPair>>) -> Seq<ISet<(Seq<DStep>, DK)>> { Seq::new(c.len(), |k: int| xc_view(c[k]@)) }

pub open spec fn xi_view(x: XInst) -> DInst {
    DInst { j: x.j as nat, ctx: xcs_view(x.ctx@), f: xt_view(x.f@), cs: Seq::new(x.cs@.len(), |q: int| x.cs@[q] as nat) }
}

pub open spec fn xi_wf(x: XInst) -> bool {
    xt_wf(x.f@) && forall|k: int| 0 <= k < x.ctx@.len() ==> xc_wf((#[trigger] x.ctx@[k])@)
}

pub open spec fn xis_view(v: Seq<XInst>) -> Seq<DInst> { Seq::new(v.len(), |x: int| xi_view(v[x])) }

pub open spec fn xis_wf(v: Seq<XInst>) -> bool { forall|x: int| 0 <= x < v.len() ==> xi_wf(#[trigger] v[x]) }

/// Two instance tables have the same view.
pub open spec fn xis_same(a: Seq<XInst>, b: Seq<XInst>) -> bool { xis_view(a) == xis_view(b) }

/// Take instance `x`'s nodes out (to write them), leaving an empty table there.
pub fn x_take_f(ins: &mut Vec<XInst>, x: usize) -> (r: Vec<Vec<XFact>>)
    requires x < old(ins)@.len(),
    ensures r == old(ins)@[x as int].f, final(ins)@.len() == old(ins)@.len(),
        final(ins)@[x as int].j == old(ins)@[x as int].j, final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        final(ins)@[x as int].cs == old(ins)@[x as int].cs, final(ins)@[x as int].f@.len() == 0,
        forall|y: int| 0 <= y < old(ins)@.len() && y != x ==> final(ins)@[y] == old(ins)@[y],
{
    let mut f: Vec<Vec<XFact>> = Vec::new();
    std::mem::swap(&mut f, &mut ins[x].f);
    f
}

/// Put nodes `f` back as instance `x`'s.
pub fn x_put_f(ins: &mut Vec<XInst>, x: usize, f: Vec<Vec<XFact>>)
    requires x < old(ins)@.len(),
    ensures final(ins)@.len() == old(ins)@.len(), final(ins)@[x as int].f == f,
        final(ins)@[x as int].j == old(ins)@[x as int].j, final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        final(ins)@[x as int].cs == old(ins)@[x as int].cs,
        forall|y: int| 0 <= y < old(ins)@.len() && y != x ==> final(ins)@[y] == old(ins)@[y],
{
    let mut f = f;
    std::mem::swap(&mut f, &mut ins[x].f);
}

} // verus!

verus! {

/// The per-fn index lists instances of that fn.
pub open spec fn byfn_ok(ins: Seq<XInst>, byfn: Seq<Vec<usize>>) -> bool {
    forall|j: int, w: int| 0 <= j < byfn.len() && 0 <= w < byfn[j]@.len() ==> (#[trigger] byfn[j]@[w]) < ins.len() && ins[byfn[j]@[w] as int].j == j
}

/// Every pair of `pairs` is held by context `ctx` (same row count).
pub open spec fn ctx_covers(ctx: Seq<Vec<XPair>>, pairs: Seq<Vec<XPair>>) -> bool {
    ctx.len() == pairs.len() && forall|k: int, q: int| 0 <= k < pairs.len() && 0 <= q < pairs[k]@.len()
        ==> cheld(xc_view(ctx[k]@), ((#[trigger] pairs[k]@[q]).0@, pairs[k]@[q].1))
}

pub open spec fn pairs_wf(pairs: Seq<Vec<XPair>>) -> bool { forall|k: int| 0 <= k < pairs.len() ==> xc_wf((#[trigger] pairs[k])@) }

/// `ctx_covers`, exactly.
pub fn x_covers(ctx: &Vec<Vec<XPair>>, pairs: &Vec<Vec<XPair>>) -> (r: bool)
    ensures r == ctx_covers(ctx@, pairs@),
{
    if ctx.len() != pairs.len() { return false; }
    let mut k: usize = 0;
    while k < pairs.len()
        invariant k <= pairs@.len(), ctx@.len() == pairs@.len(),
            forall|k2: int, q: int| 0 <= k2 < k && 0 <= q < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q]).0@, pairs@[k2]@[q].1)),
        decreases pairs.len() - k,
    {
        let mut q: usize = 0;
        while q < pairs[k].len()
            invariant k < pairs@.len(), q <= pairs@[k as int]@.len(), ctx@.len() == pairs@.len(),
                forall|k2: int, q2: int| 0 <= k2 < k && 0 <= q2 < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q2]).0@, pairs@[k2]@[q2].1)),
                forall|q2: int| 0 <= q2 < q ==> cheld(xc_view(ctx@[k as int]@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)),
            decreases pairs@[k as int]@.len() - q,
        {
            if !x_cheld(&ctx[k], &pairs[k][q].0, &pairs[k][q].1) { return false; }
            q += 1;
        }
        k += 1;
    }
    true
}

/// Add every pair to the context (row counts equal).
pub fn x_ctx_add(ctx: &mut Vec<Vec<XPair>>, pairs: &Vec<Vec<XPair>>, ch: &mut bool)
    requires old(ctx)@.len() == pairs@.len(), pairs_wf(pairs@), pairs_wf(old(ctx)@),
    ensures final(ctx)@.len() == old(ctx)@.len(), pairs_wf(final(ctx)@), ctx_covers(final(ctx)@, pairs@),
        forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < old(ctx)@.len() && #[trigger] xc_view(old(ctx)@[k2]@).contains(x) ==> xc_view(final(ctx)@[k2]@).contains(x),
        *final(ch) == (*old(ch) || xcs_view(final(ctx)@) != xcs_view(old(ctx)@)),
{
    let ghost c0 = ctx@;
    let ghost ch0 = *ch;
    let mut k: usize = 0;
    while k < pairs.len()
        invariant k <= pairs@.len(), ctx@.len() == pairs@.len(), pairs_wf(pairs@), pairs_wf(ctx@), c0.len() == ctx@.len(),
            forall|k2: int, q: int| 0 <= k2 < k && 0 <= q < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q]).0@, pairs@[k2]@[q].1)),
            forall|k2: int| k <= k2 < ctx@.len() ==> #[trigger] ctx@[k2] == c0[k2],
            forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < ctx@.len() && #[trigger] xc_view(c0[k2]@).contains(x) ==> xc_view(ctx@[k2]@).contains(x),
            *ch == (ch0 || exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@)),
        decreases pairs.len() - k,
    {
        let ghost cs0 = ctx@;
        let ghost chs = *ch;
        let mut row: Vec<XPair> = Vec::new();
        std::mem::swap(&mut row, &mut ctx[k]);
        let ghost r0 = row@;
        proof { assert(r0 == c0[k as int]@); assert(xc_wf(r0)); }
        let mut q: usize = 0;
        let mut rch = false;
        while q < pairs[k].len()
            invariant k < pairs@.len(), q <= pairs@[k as int]@.len(), xc_wf(row@), pairs_wf(pairs@),
                forall|q2: int| 0 <= q2 < q ==> cheld(xc_view(row@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)),
                forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(r0).contains(x) ==> xc_view(row@).contains(x),
                !rch ==> row@ == r0,
                rch ==> exists|x: (Seq<DStep>, DK)| #[trigger] xc_view(row@).contains(x) && !xc_view(r0).contains(x),
            decreases pairs@[k as int]@.len() - q,
        {
            let ghost rw = row@;
            let ghost rc = rch;
            proof { assert(xc_wf(pairs@[k as int]@)); }
            let mut g = false;
            x_cadd(&mut row, &pairs[k][q].0, &pairs[k][q].1, &mut g);
            if g { rch = true; }
            proof {
                assert forall|q2: int| 0 <= q2 < q + 1 implies cheld(xc_view(row@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)) by {
                    if q2 < q {
                        let x2 = (pairs@[k as int]@[q2].0@, pairs@[k as int]@[q2].1);
                        let j = choose|j: int| 0 <= j <= x2.0.len() && #[trigger] xc_view(rw).contains((x2.0.take(j), x2.1));
                        assert(xc_view(row@).contains((x2.0.take(j), x2.1)));
                    }
                }
                if rc {
                    let x = choose|x: (Seq<DStep>, DK)| #[trigger] xc_view(rw).contains(x) && !xc_view(r0).contains(x);
                    assert(xc_view(row@).contains(x));
                } else if g {
                    let x = (pairs@[k as int]@[q as int].0@, pairs@[k as int]@[q as int].1);
                    assert(xc_view(row@).contains(x));
                }
            }
            q += 1;
        }
        let ghost c1 = ctx@;
        ctx.set(k, row);
        if rch { *ch = true; }
        proof {
            assert forall|k2: int, q2: int| 0 <= k2 < k + 1 && 0 <= q2 < pairs@[k2]@.len() implies cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q2]).0@, pairs@[k2]@[q2].1)) by {
                if k2 < k { assert(ctx@[k2] == c1[k2]); }
            }
            assert forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < ctx@.len() && #[trigger] xc_view(c0[k2]@).contains(x) implies xc_view(ctx@[k2]@).contains(x) by {
                if k2 != k as int { assert(ctx@[k2] == c1[k2]); }
            }
            if rch {
                let x = choose|x: (Seq<DStep>, DK)| #[trigger] xc_view(ctx@[k as int]@).contains(x) && !xc_view(r0).contains(x);
                assert(xc_view(ctx@[k as int]@) != xc_view(c0[k as int]@));
            }
            if !rch { assert(ctx@[k as int]@ == c0[k as int]@); }
            assert(chs == (ch0 || exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@)));
            assert forall|k2: int| 0 <= k2 < k implies #[trigger] cs0[k2] == c1[k2] by {}
            let eo = exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@);
            if eo { let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@); assert(cs0[k2] == c1[k2]); }
            if exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@) {
                let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@); assert(cs0[k2] == c1[k2]); assert(eo);
            }
            let en = exists|k2: int| 0 <= k2 < k + 1 && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
            if en {
                let k2 = choose|k2: int| 0 <= k2 < k + 1 && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
                if k2 < k { assert(ctx@[k2] == c1[k2]); assert(eo); } else { assert(rch); }
            }
            if eo {
                let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@);
                assert(ctx@[k2] == c1[k2]);
                assert(xc_view(ctx@[k2]@) != xc_view(c0[k2]@));
                assert(en);
            }
            if rch { assert(en); }
        }
        k += 1;
    }
    proof {
        if xcs_view(ctx@) != xcs_view(c0) {
            assert(!(xcs_view(ctx@) =~= xcs_view(c0)));
            let k2 = choose|k2: int| 0 <= k2 < ctx@.len() && xcs_view(ctx@)[k2] != xcs_view(c0)[k2];
            assert(xc_view(ctx@[k2]@) != xc_view(c0[k2]@));
        }
        if exists|k2: int| 0 <= k2 < ctx@.len() && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@) {
            let k2 = choose|k2: int| 0 <= k2 < ctx@.len() && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
            assert(xcs_view(ctx@)[k2] != xcs_view(c0)[k2]);
        }
    }
}

} // verus!

verus! {

/// A copy of a pairs table.
pub fn x_pairs_copy(p: &Vec<Vec<XPair>>) -> (r: Vec<Vec<XPair>>)
    ensures r@.len() == p@.len(), forall|k: int| 0 <= k < p@.len() ==> xc_view((#[trigger] r@[k])@) == xc_view(p@[k]@) && r@[k]@.len() == p@[k]@.len(),
        pairs_wf(p@) ==> pairs_wf(r@),
{
    let mut r: Vec<Vec<XPair>> = Vec::new();
    let mut k: usize = 0;
    while k < p.len()
        invariant k <= p@.len(), r@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> xc_view((#[trigger] r@[k2])@) == xc_view(p@[k2]@) && r@[k2]@.len() == p@[k2]@.len()
                && (xc_wf(p@[k2]@) ==> xc_wf(r@[k2]@)),
        decreases p.len() - k,
    {
        let mut row: Vec<XPair> = Vec::new();
        let mut q: usize = 0;
        while q < p[k].len()
            invariant k < p@.len(), q <= p@[k as int]@.len(), row@.len() == q,
                forall|w: int| 0 <= w < q ==> (#[trigger] row@[w]).0@ == p@[k as int]@[w].0@ && row@[w].1 == p@[k as int]@[w].1,
            decreases p@[k as int]@.len() - q,
        {
            row.push((x_path_copy(&p[k][q].0), x_dk_copy(&p[k][q].1)));
            q += 1;
        }
        proof {
            assert(xc_view(row@) =~= xc_view(p@[k as int]@)) by {
                assert forall|x: (Seq<DStep>, DK)| xc_view(row@).contains(x) <==> xc_view(p@[k as int]@).contains(x) by {
                    if xc_view(row@).contains(x) { let w = choose|w: int| 0 <= w < row@.len() && (#[trigger] row@[w]).0@ == x.0 && row@[w].1 == x.1; assert(p@[k as int]@[w].0@ == x.0); }
                    if xc_view(p@[k as int]@).contains(x) { let w = choose|w: int| 0 <= w < p@[k as int]@.len() && (#[trigger] p@[k as int]@[w]).0@ == x.0 && p@[k as int]@[w].1 == x.1; assert(row@[w].0@ == x.0); }
                }
            }
            if xc_wf(p@[k as int]@) { assert forall|w: int| 0 <= w < row@.len() implies (#[trigger] row@[w]).0@.len() <= dlim() && dsk(row@[w].1) by { assert(xc_wf(p@[k as int]@)); } }
        }
        r.push(row);
        k += 1;
    }
    r
}

/// A table of `n` empty rows.
pub fn x_rows(n: usize) -> (r: Vec<Vec<XFact>>)
    ensures r@.len() == n, xt_wf(r@), forall|l: int| 0 <= l < n ==> (#[trigger] r@[l])@.len() == 0,
{
    let mut r: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, r@.len() == k, xt_wf(r@), forall|l: int| 0 <= l < k ==> (#[trigger] r@[l])@.len() == 0,
        decreases n - k,
    {
        r.push(Vec::new());
        k += 1;
    }
    r
}

/// The frame of an instance pick: no instance's nodes, fn or block choices change, contexts only grow, and new instances
/// have the callee's shape.
pub open spec fn pick_frame(a: Seq<XInst>, b: Seq<XInst>, j: usize, nloc: usize, nblk: usize, na: nat) -> bool {
    &&& a.len() <= b.len()
    &&& forall|z: int| 0 <= z < a.len() ==> (#[trigger] b[z]).f == a[z].f && b[z].j == a[z].j && b[z].cs == a[z].cs
        && b[z].ctx@.len() == a[z].ctx@.len()
        && forall|k: int, x: (Seq<DStep>, DK)| 0 <= k < a[z].ctx@.len() && #[trigger] xc_view(a[z].ctx@[k]@).contains(x) ==> xc_view(b[z].ctx@[k]@).contains(x)
    &&& forall|z: int| a.len() <= z < b.len() ==> (#[trigger] b[z]).j == j && b[z].f@.len() == nloc && b[z].cs@.len() == nblk
        && b[z].ctx@.len() == na && forall|l: int| 0 <= l < nloc ==> (#[trigger] b[z].f@[l])@.len() == 0
}

/// Pick the instance of fn `j` a call with argument pairs `pairs` runs: `cur` when it is one of `j` and holds them,
/// else one of `j`'s that holds them, else a new one (at most `kmax` per fn), else `j`'s last, widened to hold them.
pub fn x_pick(ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, j: usize, pairs: &Vec<Vec<XPair>>, nloc: usize, nblk: usize,
    kmax: usize, cur: usize, ch: &mut bool) -> (y: usize)
    requires byfn_ok(old(ins)@, old(byfn)@), j < old(byfn)@.len(), xis_wf(old(ins)@), pairs_wf(pairs@),
    ensures y < final(ins)@.len(), final(ins)@[y as int].j == j, ctx_covers(final(ins)@[y as int].ctx@, pairs@),
        byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), xis_wf(final(ins)@),
        pick_frame(old(ins)@, final(ins)@, j, nloc, nblk, pairs@.len()),
        *final(ch) == (*old(ch) || !xis_same(old(ins)@, final(ins)@)),
{
    let ghost i0 = ins@;
    proof { lemma_pick_refl(i0, j, nloc, nblk, pairs@.len()); }
    if cur < ins.len() && ins[cur].j == j && x_covers(&ins[cur].ctx, pairs) { return cur; }
    let mut w: usize = 0;
    while w < byfn[j].len()
        invariant w <= byfn@[j as int]@.len(), ins@ == i0, byfn_ok(ins@, byfn@), j < byfn@.len(), xis_wf(ins@), pairs_wf(pairs@),
        decreases byfn@[j as int]@.len() - w,
    {
        let y = byfn[j][w];
        if x_covers(&ins[y].ctx, pairs) { return y; }
        w += 1;
    }
    let n = byfn[j].len();
    if n < kmax || n == 0 || ins[byfn[j][n - 1]].ctx.len() != pairs.len() {
        let x = XInst { j, ctx: x_pairs_copy(pairs), f: x_rows(nloc), cs: vec_zeros(nblk) };
        let y = ins.len();
        ins.push(x);
        let mut bl: Vec<usize> = Vec::new();
        std::mem::swap(&mut bl, &mut byfn[j]);
        bl.push(y);
        byfn.set(j, bl);
        *ch = true;
        proof {
            assert(ins@[y as int] == x);
            assert(xis_view(ins@).len() != xis_view(i0).len());
            assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {}
            assert forall|k: int, q: int| 0 <= k < pairs@.len() && 0 <= q < pairs@[k]@.len()
                implies cheld(xc_view(ins@[y as int].ctx@[k]@), ((#[trigger] pairs@[k]@[q]).0@, pairs@[k]@[q].1)) by {
                let p = pairs@[k]@[q].0@;
                assert(p.take(p.len() as int) == p);
                assert(xc_view(pairs@[k]@).contains((p, pairs@[k]@[q].1)));
                assert(xc_view(ins@[y as int].ctx@[k]@).contains((p.take(p.len() as int), pairs@[k]@[q].1)));
            }
            assert forall|x2: int| 0 <= x2 < ins@.len() implies xi_wf(#[trigger] ins@[x2]) by { if x2 < y { assert(ins@[x2] == i0[x2]); } }
        }
        return y;
    }
    let y = byfn[j][n - 1];
    let mut c: Vec<Vec<XPair>> = Vec::new();
    std::mem::swap(&mut c, &mut ins[y].ctx);
    let ghost c0 = c;
    proof { assert(xi_wf(i0[y as int])); assert(pairs_wf(c@)); }
    let ghost chb = *ch;
    x_ctx_add(&mut c, pairs, ch);
    std::mem::swap(&mut c, &mut ins[y].ctx);
    proof {
        assert(ins@[y as int].ctx == c0 ==> true);
        if xcs_view(ins@[y as int].ctx@) != xcs_view(c0@) { assert(xis_view(ins@)[y as int] != xis_view(i0)[y as int]); }
        if xcs_view(ins@[y as int].ctx@) == xcs_view(c0@) {
            assert(xis_view(ins@) =~= xis_view(i0)) by { assert forall|z: int| 0 <= z < ins@.len() implies xis_view(ins@)[z] == xis_view(i0)[z] by { if z != y as int { assert(ins@[z] == i0[z]); } } }
        }
        assert forall|x2: int| 0 <= x2 < ins@.len() implies xi_wf(#[trigger] ins@[x2]) by { if x2 != y as int { assert(ins@[x2] == i0[x2]); } }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).f == i0[z].f && ins@[z].j == i0[z].j && ins@[z].cs == i0[z].cs
            && ins@[z].ctx@.len() == i0[z].ctx@.len()
            && forall|k: int, x: (Seq<DStep>, DK)| 0 <= k < i0[z].ctx@.len() && #[trigger] xc_view(i0[z].ctx@[k]@).contains(x) ==> xc_view(ins@[z].ctx@[k]@).contains(x) by {
            if z != y as int { assert(ins@[z] == i0[z]); }
        }
    }
    y
}

pub proof fn lemma_pick_refl(a: Seq<XInst>, j: usize, nloc: usize, nblk: usize, na: nat)
    ensures pick_frame(a, a, j, nloc, nblk, na), xis_same(a, a),
{
}

/// `n` zeros.
pub fn vec_zeros(n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n,
{
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, r@.len() == k,
        decreases n - k,
    {
        r.push(0);
        k += 1;
    }
    r
}

} // verus!

verus! {

// ------------------------------------------------------------------ a followed call

/// The secrecy pairs of every argument's value (`dctx_ok`'s demand), one row per argument.
pub fn x_arg_pairs(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>) -> (r: Vec<Vec<XPair>>)
    requires xt_wf(t@),
    ensures r@.len() == args@.len(), pairs_wf(r@),
        forall|i: nat, k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k]).contains(h) && dsk(h.k)
            ==> xc_view(r@[k]@).contains((h.p, h.k)),
{
    let mut r: Vec<Vec<XPair>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, pairs_wf(r@), xt_wf(t@),
            forall|i: nat, k2: int, h: DF| 0 <= k2 < k && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k2]).contains(h) && dsk(h.k)
                ==> xc_view(r@[k2]@).contains((h.p, h.k)),
        decreases args.len() - k,
    {
        let v = x_dop(m, tp, b, t, &args[k]);
        let mut row: Vec<XPair> = Vec::new();
        let mut q: usize = 0;
        while q < v.len()
            invariant q <= v@.len(), xs_wf(v@), xc_wf(row@),
                forall|w: int| 0 <= w < q && dsk((#[trigger] v@[w]).k) ==> xc_view(row@).contains((v@[w].p@, v@[w].k)),
            decreases v.len() - q,
        {
            if x_dsk(&v[q].k) {
                let ghost r0 = row@;
                row.push((x_path_copy(&v[q].p), x_dk_copy(&v[q].k)));
                proof {
                    assert(row@[r0.len() as int].0@ == v@[q as int].p@);
                    assert forall|w: int| 0 <= w < q + 1 && dsk((#[trigger] v@[w]).k) implies xc_view(row@).contains((v@[w].p@, v@[w].k)) by {
                        if w < q { let z = choose|z: int| 0 <= z < r0.len() && (#[trigger] r0[z]).0@ == v@[w].p@ && r0[z].1 == v@[w].k; assert(row@[z] == r0[z]); }
                    }
                }
            }
            q += 1;
        }
        let ghost r1 = r@;
        r.push(row);
        proof {
            assert forall|i: nat, k2: int, h: DF| 0 <= k2 < k + 1 && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k2]).contains(h) && dsk(h.k)
                implies xc_view(r@[k2]@).contains((h.p, h.k)) by {
                if k2 < k { assert(r@[k2] == r1[k2]); }
                else {
                    assert(xs_view(v@).contains(h));
                    let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
                }
            }
        }
        k += 1;
    }
    r
}

/// The followed-callee part of `d_call`, over instance views `ins`.
pub open spec fn follow_ok(m: MirCrate, tp: TPol, b: Body, ins: Seq<DInst>, f: Seq<ISet<DF>>, i: nat, j: nat, y: nat,
    args: Seq<Operand>, dest: Place) -> bool
{
    &&& y < ins.len() && ins[y as int].j == j && ins[y as int].ctx.len() == args.len()
    &&& forall|k: int, h: DF| 0 <= k < args.len() && #[trigger] dop(m, tp, b, f, i, args[k]).contains(h) && dsk(h.k)
        ==> cheld(ins[y as int].ctx[k], (h.p, h.k))
    &&& dwrite(m, tp, b, f, i, dest, dret(m, b, args, dest, ins[y as int].f, dnode(ins[y as int].f, 0)))
    &&& forall|k: int| 0 <= k < args.len() ==> match #[trigger] args[k] {
        Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, ins[y as int].f, dback_set(ins[y as int].f, (k + 1) as nat))),
        Operand::Move(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, ins[y as int].f, dback_set(ins[y as int].f, (k + 1) as nat))),
        _ => true,
    }
}

} // verus!

verus! {

/// The shape an instance-table step keeps: no instance disappears, and each keeps its fn and its row counts.
pub open spec fn ins_keep(a: Seq<XInst>, b: Seq<XInst>) -> bool {
    a.len() <= b.len() && forall|z: int| 0 <= z < a.len() ==> (#[trigger] b[z]).j == a[z].j && b[z].f@.len() == a[z].f@.len()
        && b[z].cs@.len() == a[z].cs@.len() && b[z].ctx@.len() == a[z].ctx@.len()
}

/// Writes `vals` (the result) to `dest` and `backs[k]` to each argument place, on table `t`.
pub fn x_call_writes(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, vals: &Vec<XFact>, backs: &Vec<Vec<XFact>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), xs_wf(vals@), backs@.len() == args@.len(),
        forall|k: int| 0 <= k < backs@.len() ==> xs_wf((#[trigger] backs@[k])@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwr(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest), xs_view(vals@))
            &&& forall|k: int| 0 <= k < args@.len() ==> match #[trigger] args@[k] {
                Operand::Copy(q) => dwr(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q), xs_view(backs@[k]@)),
                Operand::Move(q) => dwr(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q), xs_view(backs@[k]@)),
                _ => true,
            }
        },
{
    hide(dwr);
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    x_dwrite(m, tp, b, t, pb, i, dest, vals, ch);
    let ghost t1 = t@;
    let ghost ch1 = *ch;
    proof { lemma_xt_ext_refl(t1); }
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), backs@.len() == args@.len(), forall|k2: int| 0 <= k2 < backs@.len() ==> xs_wf((#[trigger] backs@[k2])@),
            xt_wf(t@), xt_ext(t1, t@), *ch == (ch1 || !xt_same(t1, t@)), pb_ok(*m, *tp, i as nat, pb@),
            xt_same(t1, t@) ==> forall|k2: int| 0 <= k2 < k ==> match #[trigger] args@[k2] {
                Operand::Copy(q) => dwr(*m, *tp, xt_view(t@), i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, xt_view(t@), i as nat, q), xs_view(backs@[k2]@)),
                Operand::Move(q) => dwr(*m, *tp, xt_view(t@), i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, xt_view(t@), i as nat, q), xs_view(backs@[k2]@)),
                _ => true,
            },
        decreases args.len() - k,
    {
        let ghost t2 = t@;
        let ghost ch2 = *ch;
        match &args[k] {
            Operand::Copy(q) | Operand::Move(q) => {
                x_dwrite(m, tp, b, t, pb, i, q, &backs[k], ch);
                proof {
                    lemma_step(t1, t2, t@, ch1, ch2, *ch);
                    if xt_same(t1, t@) { lemma_same_view(t2, t@); }
                }
            },
            _ => { proof { lemma_xt_ext_refl(t@); assert(xt_same(t2, t@)) by { assert forall|l: int| 0 <= l < t2.len() implies (#[trigger] t2[l])@ == t@[l]@ by {} } } },
        }
        k += 1;
    }
    proof {
        lemma_step(t0, t1, t@, ch0, ch1, *ch);
        if xt_same(t0, t@) { lemma_same_view(t0, t1); lemma_same_view(t1, t@); }
    }
}

} // verus!

verus! {

/// Every argument's write-back set from instance nodes `fy` (`dret` of `dback_set`).
pub fn x_backs_of(m: &MirCrate, b: &Body, args: &Vec<Operand>, dest: &Place, fy: &Vec<Vec<XFact>>) -> (r: Vec<Vec<XFact>>)
    requires xt_wf(fy@),
    ensures r@.len() == args@.len(), forall|k: int| 0 <= k < r@.len() ==> xs_wf((#[trigger] r@[k])@),
        forall|k: int, e: DF| 0 <= k < args@.len() && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k + 1) as nat)).contains(e)
            ==> xs_view(r@[k]@).contains(e),
{
    let mut r: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, xt_wf(fy@), forall|k2: int| 0 <= k2 < r@.len() ==> xs_wf((#[trigger] r@[k2])@),
            forall|k2: int, e: DF| 0 <= k2 < k && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k2 + 1) as nat)).contains(e)
                ==> xs_view(r@[k2]@).contains(e),
        decreases args.len() - k,
    {
        let v = x_dret_node(m, b, args, dest, fy, k + 1, true);
        let ghost r0 = r@;
        r.push(v);
        proof {
            assert forall|k2: int, e: DF| 0 <= k2 < k + 1 && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k2 + 1) as nat)).contains(e)
                implies xs_view(r@[k2]@).contains(e) by { if k2 < k { assert(r@[k2] == r0[k2]); } }
        }
        k += 1;
    }
    r
}

} // verus!

verus! {

/// Set block `bb`'s choice of instance `x` to `y`.
pub fn x_set_cs(ins: &mut Vec<XInst>, x: usize, bb: usize, y: usize, ch: &mut bool)
    requires x < old(ins)@.len(), bb < old(ins)@[x as int].cs@.len(),
    ensures final(ins)@.len() == old(ins)@.len(), final(ins)@[x as int].cs@[bb as int] == y,
        final(ins)@[x as int].cs@.len() == old(ins)@[x as int].cs@.len(),
        final(ins)@[x as int].f == old(ins)@[x as int].f, final(ins)@[x as int].j == old(ins)@[x as int].j,
        final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        forall|z: int| 0 <= z < old(ins)@.len() && z != x ==> final(ins)@[z] == old(ins)@[z],
        *old(ch) ==> *final(ch), !*final(ch) ==> final(ins)@ == old(ins)@,
{
    if ins[x].cs[bb] == y { return; }
    let mut c: Vec<usize> = Vec::new();
    std::mem::swap(&mut c, &mut ins[x].cs);
    c.set(bb, y);
    std::mem::swap(&mut c, &mut ins[x].cs);
    *ch = true;
}

pub open spec fn calls_req(ins: Seq<XInst>, byfn: Seq<Vec<usize>>, x: usize, bb: usize, j: usize) -> bool {
    x < ins.len() && bb < ins[x as int].cs@.len() && xis_wf(ins) && byfn_ok(ins, byfn) && j < byfn.len()
}

/// A call to followed fn `j` (block `bb` of instance `x`, fn `i`, body `b`): pick its instance, write back its result
/// and argument write-backs. When nothing changed, `follow_ok` holds of the table.
pub fn x_call_follow(m: &MirCrate, tp: &TPol, b: &Body, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, pb: &Vec<bool>,
    x: usize, bb: usize, i: usize, j: usize, args: &Vec<Operand>, dest: &Place, nloc: usize, nblk: usize, kmax: usize, ch: &mut bool)
    requires calls_req(old(ins)@, old(byfn)@, x, bb, j), pb_ok(*m, *tp, i as nat, pb@),
    ensures xis_wf(final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), ins_keep(old(ins)@, final(ins)@),
        ins_new(old(ins)@, final(ins)@, j, nloc, nblk, args@.len()),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && follow_ok(*m, *tp, *b, xis_view(final(ins)@), xis_view(final(ins)@)[x as int].f,
            i as nat, j as nat, final(ins)@[x as int].cs@[bb as int] as nat, args@, *dest),
{
    let ghost i0 = ins@;
    proof { assert(xi_wf(ins@[x as int])); }
    let pairs = x_arg_pairs(m, tp, b, &ins[x].f, args);
    let cur = ins[x].cs[bb];
    let mut c = false;
    let y = x_pick(ins, byfn, j, &pairs, nloc, nblk, kmax, cur, &mut c);
    let ghost i1 = ins@;
    proof { assert(i1[x as int].cs == i0[x as int].cs); }
    x_set_cs(ins, x, bb, y, &mut c);
    let ghost i2 = ins@;
    proof { assert(xi_wf(ins@[y as int])); }
    let r0 = x_dret_node(m, b, args, dest, &ins[y].f, 0, false);
    let backs = x_backs_of(m, b, args, dest, &ins[y].f);
    let mut t = x_take_f(ins, x);
    let ghost t0 = t;
    proof { assert(xi_wf(i2[x as int])); }
    x_call_writes(m, tp, b, &mut t, pb, i, args, dest, &r0, &backs, &mut c);
    x_put_f(ins, x, t);
    if c { *ch = true; }
    proof {
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by {
            if z != x as int { assert(ins@[z] == i2[z]); assert(xis_wf(i2)); } else { assert(xi_wf(i2[x as int])); }
        }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i1, byfn@));
        }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].f == i0[z].f);
            if z == x as int { assert(xt_ext(t0@, t@)); }
        }
        if !c {
            // every step stood still
            assert(xis_same(i0, i1));
            assert(i2 == i1);
            assert(xt_same(t0@, t@));
            lemma_same_view(t0@, t@);
            assert(xis_view(ins@) =~= xis_view(i2)) by {
                assert forall|z: int| 0 <= z < ins@.len() implies xis_view(ins@)[z] == xis_view(i2)[z] by { if z != x as int { assert(ins@[z] == i2[z]); } }
            }
            let v = xis_view(ins@);
            assert(v == xis_view(i0));
            let f = v[x as int].f;
            assert(f == xt_view(i0[x as int].f@));
            assert(f == xt_view(t@));
            assert(v[y as int].f == xt_view(i2[y as int].f@));
            // the context holds every argument pair
            assert forall|k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, f, i as nat, args@[k]).contains(h) && dsk(h.k)
                implies cheld(v[y as int].ctx[k], (h.p, h.k)) by {
                let q = choose|q: int| 0 <= q < pairs@[k]@.len() && (#[trigger] pairs@[k]@[q]).0@ == h.p && pairs@[k]@[q].1 == h.k;
                assert(ctx_covers(i1[y as int].ctx@, pairs@));
                assert(cheld(xc_view(i1[y as int].ctx@[k]@), (pairs@[k]@[q].0@, pairs@[k]@[q].1)));
                assert(v[y as int].ctx[k] == xc_view(i1[y as int].ctx@[k]@));
            }
            let fy = v[y as int].f;
            lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                dloc(*m, *b, f, i as nat, *dest), dret(*m, *b, args@, *dest, fy, dnode(fy, 0)), xs_view(r0@));
            assert forall|k: int| 0 <= k < args@.len() implies match #[trigger] args@[k] {
                Operand::Copy(q) => dwrite(*m, *tp, *b, f, i as nat, q, dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat))),
                Operand::Move(q) => dwrite(*m, *tp, *b, f, i as nat, q, dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat))),
                _ => true,
            } by {
                match args@[k] {
                    Operand::Copy(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                        dloc(*m, *b, f, i as nat, q), dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat)), xs_view(backs@[k]@)),
                    Operand::Move(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                        dloc(*m, *b, f, i as nat, q), dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat)), xs_view(backs@[k]@)),
                    _ => {},
                }
            }
        }
    }
}

/// A call to an analysed fn `j` that is not followed (excluded): pick an instance whose context holds the arguments' facts
/// and record it as block `bb`'s choice; the caller's table is untouched. When nothing changed, the context covers them.
pub fn x_call_ctx(m: &MirCrate, tp: &TPol, b: &Body, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>,
    x: usize, bb: usize, i: usize, j: usize, args: &Vec<Operand>, nloc: usize, nblk: usize, kmax: usize, ch: &mut bool)
    requires calls_req(old(ins)@, old(byfn)@, x, bb, j),
    ensures xis_wf(final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), ins_keep(old(ins)@, final(ins)@),
        ins_new(old(ins)@, final(ins)@, j, nloc, nblk, args@.len()),
        final(ins)@[x as int].f == old(ins)@[x as int].f, final(ins)@[x as int].j == old(ins)@[x as int].j,
        bb < final(ins)@[x as int].cs@.len(),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && {
            let v = xis_view(final(ins)@);
            let y = final(ins)@[x as int].cs@[bb as int] as nat;
            &&& y < v.len() && v[y as int].j == j && v[y as int].ctx.len() == args@.len()
            &&& forall|k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, v[x as int].f, i as nat, args@[k]).contains(h) && dsk(h.k)
                ==> cheld(v[y as int].ctx[k], (h.p, h.k))
        },
{
    let ghost i0 = ins@;
    proof { assert(xi_wf(ins@[x as int])); }
    let pairs = x_arg_pairs(m, tp, b, &ins[x].f, args);
    let cur = ins[x].cs[bb];
    let mut c = false;
    let y = x_pick(ins, byfn, j, &pairs, nloc, nblk, kmax, cur, &mut c);
    let ghost i1 = ins@;
    proof { assert(i1[x as int].cs == i0[x as int].cs); assert(i1[x as int].f == i0[x as int].f); }
    x_set_cs(ins, x, bb, y, &mut c);
    if c { *ch = true; }
    proof {
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by {
            if z != x as int { assert(ins@[z] == i1[z]); assert(xis_wf(i1)); } else { assert(xi_wf(i1[x as int])); }
        }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i1, byfn@));
        }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].f == i0[z].f);
        }
        if !c {
            assert(xis_same(i0, i1));
            assert(ins@ == i1);
            let v = xis_view(ins@);
            assert(v == xis_view(i0));
            let f = v[x as int].f;
            assert(f == xt_view(i0[x as int].f@));
            assert forall|k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, f, i as nat, args@[k]).contains(h) && dsk(h.k)
                implies cheld(v[y as int].ctx[k], (h.p, h.k)) by {
                let q = choose|q: int| 0 <= q < pairs@[k]@.len() && (#[trigger] pairs@[k]@[q]).0@ == h.p && pairs@[k]@[q].1 == h.k;
                assert(ctx_covers(i1[y as int].ctx@, pairs@));
                assert(cheld(xc_view(i1[y as int].ctx@[k]@), (pairs@[k]@[q].0@, pairs@[k]@[q].1)));
                assert(v[y as int].ctx[k] == xc_view(i1[y as int].ctx@[k]@));
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ opaque callees

/// Some argument carries an information fact, or the callee may originate the secret (`orig`): `denter` holds the
/// secret (and nothing else).
pub fn x_denter(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>, orig: bool,
    Ghost(o): Ghost<Seq<bool>>, Ghost(func): Ghost<Operand>) -> (r: bool)
    requires xt_wf(t@), orig == call_orig(*m, o, func),
    ensures forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, func, args@).contains(l) <==> (r && l == dsrc()),
{
    let mut en = orig;
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), xt_wf(t@), orig == call_orig(*m, o, func),
            en == (orig || exists|i: nat, k2: int| 0 <= k2 < k && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc())),
            forall|i: nat, k2: int, l: DL| 0 <= k2 < args@.len() && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(l) ==> l == dsrc(),
        decreases args.len() - k,
    {
        let v = x_dop(m, tp, b, t, &args[k]);
        let mut q: usize = 0;
        let mut hit = false;
        while q < v.len()
            invariant q <= v@.len(), hit == exists|w: int| 0 <= w < q && dik((#[trigger] v@[w]).k),
            decreases v.len() - q,
        {
            if x_dik(&v[q].k) { hit = true; }
            q += 1;
        }
        proof {
            assert forall|i: nat| dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int])).contains(dsrc()) <==> hit by {
                if hit {
                    let w = choose|w: int| 0 <= w < v@.len() && dik((#[trigger] v@[w]).k);
                    assert(xs_view(v@).contains(xf_view(v@[w])));
                    assert(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int]).contains(xf_view(v@[w])));
                    assert(xf_view(v@[w]).l == dsrc());
                }
                if dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int])).contains(dsrc()) {
                    let h = choose|h: DF| #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k as int]).contains(h) && dik(h.k) && h.l == dsrc();
                    assert(xs_view(v@).contains(h));
                    let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
                }
            }
            if hit { assert(dsrcs(dop(*m, *tp, *b, xt_view(t@), 0, args@[k as int])).contains(dsrc())); }
        }
        if hit { en = true; }
        proof {
            if exists|i: nat, k2: int| 0 <= k2 < k + 1 && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc()) {
                let (i2, k2) = choose|i: nat, k2: int| 0 <= k2 < k + 1 && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc());
                if k2 == k as int { assert(hit); }
            }
        }
        k += 1;
    }
    proof {
        assert forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, func, args@).contains(l) <==> (en && l == dsrc()) by {
            if en && l == dsrc() && !orig {
                let (i2, k2) = choose|i2: nat, k2: int| 0 <= k2 < args@.len() && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i2, args@[k2])).contains(dsrc());
                assert(dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc()));
            }
        }
    }
    en
}

} // verus!

verus! {

/// `dxlinks(args)` onto `out`.
pub fn x_dxlinks(m: &MirCrate, b: &Body, args: &Vec<Operand>, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@), forall|g: DF| #[trigger] xs_view(old(out)@).contains(g) ==> xs_view(final(out)@).contains(g),
        forall|g: DF| #[trigger] dxlinks(*m, *b, args@).contains(g) ==> xs_view(final(out)@).contains(g),
{
    let ghost o = out@;
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), xs_wf(out@), forall|g: DF| #[trigger] xs_view(o).contains(g) ==> xs_view(out@).contains(g),
            forall|w: int| 0 <= w < k ==> match #[trigger] args@[w] {
                Operand::Copy(q) => xs_view(out@).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q))),
                Operand::Move(q) => xs_view(out@).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q))),
                _ => true,
            },
        decreases args.len() - k,
    {
        x_dxlink(m, b, &args[k], out);
        proof {
            match args@[k as int] {
                Operand::Copy(q) => { assert(dxlink(*m, *b, args@[k as int]).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)))); },
                Operand::Move(q) => { assert(dxlink(*m, *b, args@[k as int]).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)))); },
                _ => {},
            }
        }
        k += 1;
    }
    proof {
        assert forall|g: DF| #[trigger] dxlinks(*m, *b, args@).contains(g) implies xs_view(out@).contains(g) by {
            let w = choose|w: int| 0 <= w < args@.len() && match #[trigger] args@[w] {
                Operand::Copy(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)),
                Operand::Move(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)),
                _ => false,
            };
        }
    }
}

/// Every secrecy kind at `[]` when `en`, else nothing.
pub fn x_all_if(en: bool) -> (r: Vec<XFact>)
    ensures xs_wf(r@), forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()),
{
    let mut r: Vec<XFact> = Vec::new();
    if en { x_push_all(&mut r); }
    proof { assert forall|g: DF| !#[trigger] xs_view(Seq::<XFact>::empty()).contains(g) by {} }
    r
}

/// An opaque callee (excluded, bodiless and not modeled, or unknown), on the caller's table: its result carries every
/// kind of what enters and `X` links to the arguments; when it may write (`wc`), every argument place takes every kind of
/// what enters.
pub fn x_call_other(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, en: bool, wc: bool, Ghost(ls): Ghost<ISet<DL>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), forall|l: DL| #[trigger] ls.contains(l) ==> en && l == dsrc(),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, dalls(seq![], ls).union(dxlinks(*m, *b, args@)))
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, ls)
        },
{
    let mut vals = x_all_if(en);
    let ghost v0 = vals@;
    x_dxlinks(m, b, args, &mut vals);
    proof {
        assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
        assert forall|g: DF| #[trigger] dalls(seq![], ls).union(dxlinks(*m, *b, args@)).contains(g) implies xs_view(vals@).contains(g) by {
            if dalls(seq![], ls).contains(g) { assert(seq![] == Seq::<DStep>::empty()); assert(xs_view(v0).contains(g)); }
        }
    }
    x_call_opq(m, tp, b, t, pb, i, args, dest, &vals, Ghost(dalls(seq![], ls).union(dxlinks(*m, *b, args@))), en, wc, Ghost(ls), ch);
}

/// An opaque callee's effects: result values `vals` (covering `v`, a fact exactly or a secrecy fact by a prefix), and when
/// it may write (`wc`), every kind of what enters in every argument place.
pub fn x_call_opq(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, vals: &Vec<XFact>, Ghost(v): Ghost<ISet<DF>>, en: bool, wc: bool, Ghost(ls): Ghost<ISet<DL>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), forall|l: DL| #[trigger] ls.contains(l) ==> en && l == dsrc(), xs_wf(vals@),
        forall|g: DF| #[trigger] v.contains(g) ==> xs_view(vals@).contains(g)
            || dsk(g.k) && exists|g2: DF| #[trigger] xs_view(vals@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, v)
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, ls)
        },
{
    let mut backs: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), backs@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> xs_wf((#[trigger] backs@[k2])@)
                && forall|g: DF| #[trigger] xs_view(backs@[k2]@).contains(g) <==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()),
        decreases args.len() - k,
    {
        backs.push(x_all_if(en));
        k += 1;
    }
    let ghost t0 = t@;
    if wc {
        x_call_writes(m, tp, b, t, pb, i, args, dest, vals, &backs, ch);
    } else {
        x_dwrite(m, tp, b, t, pb, i, dest, vals, ch);
    }
    proof {
        if xt_same(t0, t@) {
            let f = xt_view(t@);
            assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
            assert forall|g: DF| #[trigger] dalls(seq![], ls).contains(g) ==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()) by {
                assert(seq![] == Seq::<DStep>::empty());
            }
            if !wc { lemma_same_view(t0, t@); }
            lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                dloc(*m, *b, f, i as nat, *dest), xs_view(vals@), xs_view(vals@));
            lemma_dwr_pre(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                v, xs_view(vals@));
            if wc {
                assert forall|k2: int| 0 <= k2 < args@.len() implies match #[trigger] args@[k2] {
                    Operand::Copy(q) => dwrite(*m, *tp, *b, f, i as nat, q, dalls(seq![], ls)),
                    Operand::Move(q) => dwrite(*m, *tp, *b, f, i as nat, q, dalls(seq![], ls)),
                    _ => true,
                } by {
                    match args@[k2] {
                        Operand::Copy(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                            dloc(*m, *b, f, i as nat, q), dalls(seq![], ls), xs_view(backs@[k2]@)),
                        Operand::Move(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                            dloc(*m, *b, f, i as nat, q), dalls(seq![], ls), xs_view(backs@[k2]@)),
                        _ => {},
                    }
                }
            }
        }
    }
}

} // verus!

verus! {

/// A prefix of a path, cut, is a prefix of the path cut.
pub proof fn lemma_dcut_pre(a: Seq<DStep>, b: Seq<DStep>, j: int)
    requires dpre(a, b), 0 <= j <= dcut(a).len(),
    ensures j <= dcut(b).len(), dcut(a).take(j) == dcut(b).take(j),
{
    assert(dcut(a).take(j) =~= b.take(j));
    assert(dcut(b).take(j) =~= b.take(j));
}

/// A write of `v2` covers a write of `v` when every fact of `v` is a secrecy fact with a fact of `v2` of the same kind
/// and source at a prefix of its path.
pub proof fn lemma_dwr_pre(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, pn: bool, ls: ISet<DL>,
    v: ISet<DF>, v2: ISet<DF>)
    requires dwr(m, tp, f, i, z, r, pn, ls, v2),
        forall|g: DF| #[trigger] v.contains(g) ==> v2.contains(g) || dsk(g.k) && exists|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p),
    ensures dwr(m, tp, f, i, z, r, pn, ls, v),
{
    if !pub_node(m, tp, i, z) {
        assert forall|g: DF| #[trigger] v.contains(g) implies dhas(f, z, df(r + g.p, g.k, g.l)) by {
            let g2 = choose|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
            if !v2.contains(g) && z < f.len() {
                assert(dhas(f, z, df(r + g2.p, g2.k, g2.l)));
                let a = r + g2.p;
                let b = r + g.p;
                assert(dpre(a, b)) by { assert(b.take(a.len() as int) =~= a); }
                let j = choose|j: int| 0 <= j <= dcut(a).len() && #[trigger] f[z as int].contains(DF { p: dcut(a).take(j), k: g.k, l: g.l });
                lemma_dcut_pre(a, b, j);
                assert(f[z as int].contains(DF { p: df(b, g.k, g.l).p.take(j), k: df(b, g.k, g.l).k, l: g.l }));
            }
        }
        if pn {
            assert forall|g: DF, k: DK| v.contains(g) && dik(g.k) && dsk(k) implies #[trigger] dhas(f, z, df(r, k, g.l)) by {
                let g2 = choose|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ a root callee

/// The sources of kind `k` among the arguments' values (`droot_ret`'s `ids` and `tags`).
pub open spec fn akind(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, args: Seq<Operand>, k: DK) -> ISet<DL> {
    akind_n(m, tp, b, f, i, args, k, args.len())
}

pub open spec fn akind_n(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, args: Seq<Operand>, k: DK, n: nat) -> ISet<DL> {
    ISet::new(|l: DL| exists|q: int| 0 <= q < n && q < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q]), k).contains(l))
}

/// Some fact of `v` has kind `kd`.
pub fn x_has_kind(v: &Vec<XFact>, kd: &DK) -> (r: bool)
    ensures r == exists|w: int| 0 <= w < v@.len() && (#[trigger] v@[w]).k == *kd,
{
    let mut w: usize = 0;
    while w < v.len()
        invariant w <= v@.len(), forall|w2: int| 0 <= w2 < w ==> (#[trigger] v@[w2]).k != *kd,
        decreases v.len() - w,
    {
        if x_dk_eq(&v[w].k, kd) { return true; }
        w += 1;
    }
    false
}

/// One argument's sources of secrecy kind `kc`: the secret, iff its value has a fact of that kind.
proof fn lemma_kind_one(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, a: Operand, v: Seq<XFact>, kc: DK, h1: bool)
    requires dsk(kc), forall|i: nat, g: DF| #[trigger] dop(m, tp, b, f, i, a).contains(g) <==> xs_view(v).contains(g),
        h1 == exists|w: int| 0 <= w < v.len() && (#[trigger] v[w]).k == kc,
    ensures forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) <==> (h1 && l == dsrc()),
{
    hide(dop);
    assert forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) <==> (h1 && l == dsrc()) by {
        if dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) {
            let h = choose|h: DF| #[trigger] dop(m, tp, b, f, i, a).contains(h) && h.k == kc && h.l == l;
            assert(xs_view(v).contains(h));
            let w2 = choose|w2: int| 0 <= w2 < v.len() && xf_view(#[trigger] v[w2]) == h;
        }
        if h1 && l == dsrc() {
            let w2 = choose|w2: int| 0 <= w2 < v.len() && (#[trigger] v[w2]).k == kc;
            assert(xs_view(v).contains(xf_view(v[w2])));
            assert(dop(m, tp, b, f, i, a).contains(xf_view(v[w2])));
        }
    }
}

proof fn lemma_akind_step(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, args: Seq<Operand>, kc: DK, q: nat, hit: bool, h1: bool)
    requires q < args.len(),
        forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q).contains(l) <==> (hit && l == dsrc()),
        forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q as int]), kc).contains(l) <==> (h1 && l == dsrc()),
    ensures forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) <==> ((hit || h1) && l == dsrc()),
{
    hide(dop);
    assert forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) <==> ((hit || h1) && l == dsrc()) by {
        if h1 && l == dsrc() { assert(dkind_srcs(dop(m, tp, b, f, i, args[q as int]), kc).contains(l)); }
        if hit && l == dsrc() { assert(akind_n(m, tp, b, f, i, args, kc, q).contains(l)); }
        if akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) {
            let q2 = choose|q2: int| 0 <= q2 < q + 1 && q2 < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q2]), kc).contains(l);
            if q2 < q { assert(akind_n(m, tp, b, f, i, args, kc, q).contains(l)); }
        }
    }
}

/// Some argument's value carries kind code `c` (from the secret, the only source a secrecy fact has).
pub fn x_args_kind(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>, c: usize) -> (r: bool)
    requires xt_wf(t@), c < 6,
    ensures forall|i: nat, l: DL| #[trigger] akind(*m, *tp, *b, xt_view(t@), i, args@, kind_of(c as int)).contains(l) <==> (r && l == dsrc()),
{
    hide(dop);
    let ghost kc = kind_of(c as int);
    let ghost f = xt_view(t@);
    let kd = x_kind(c);
    let mut hit = false;
    let mut q: usize = 0;
    proof { assert forall|i: nat, l: DL| !#[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, 0).contains(l) by {} }
    while q < args.len()
        invariant q <= args@.len(), xt_wf(t@), f == xt_view(t@), kd == kc, dsk(kc),
            forall|i: nat, l: DL| #[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, q as nat).contains(l) <==> (hit && l == dsrc()),
        decreases args.len() - q,
    {
        let v = x_dop(m, tp, b, t, &args[q]);
        let h1 = x_has_kind(&v, &kd);
        proof {
            lemma_kind_one(*m, *tp, *b, f, args@[q as int], v@, kc, h1);
            lemma_akind_step(*m, *tp, *b, f, args@, kc, q as nat, hit, h1);
        }
        let ghost hit0 = hit;
        let ghost qn: nat = q as nat + 1;
        if h1 { hit = true; }
        proof {
            assert forall|i: nat, l: DL| #[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, qn).contains(l) <==> (hit && l == dsrc()) by {
                assert(akind_n(*m, *tp, *b, f, i, args@, kc, q as nat + 1).contains(l) <==> ((hit0 || h1) && l == dsrc()));
            }
        }
        q += 1;
        proof { assert(qn == q as nat); }
    }
    proof { assert forall|i: nat, l: DL| #[trigger] akind(*m, *tp, *b, f, i, args@, kc).contains(l) <==> (hit && l == dsrc()) by {
        assert(akind_n(*m, *tp, *b, f, i, args@, kc, q as nat).contains(l) <==> (hit && l == dsrc()));
    } }
    hit
}

/// `droot_ret`'s `all`: kind `I` from the arguments' `I`, `K` from their `K`, every other kind from what enters.
pub open spec fn rall(hi: bool, hk: bool, en: bool) -> ISet<DF> {
    ISet::new(|g: DF| g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }))
}

/// `rall` at path `p` (each kind as `x_sf`) onto `out`.
pub fn x_push_rall(out: &mut Vec<XFact>, p: &Vec<DStep>, hi: bool, hk: bool, en: bool)
    requires xs_wf(old(out)@), p@.len() <= dlim(),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g)
            || (g.p == p@ && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en })),
{
    let ghost o = out@;
    let mut c: usize = 0;
    while c < 6
        invariant c <= 6, xs_wf(out@), p@.len() <= dlim(),
            forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> xs_view(o).contains(g)
                || (g.p == p@ && dsk(g.k) && g.l == dsrc() && kcode(g.k) < c && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en })),
        decreases 6 - c,
    {
        let on = if c == 3 { hi } else if c == 4 { hk } else { en };
        if on {
            let x = x_sf(x_path_copy(p), x_kind(c));
            proof { lemma_view_push(out@, x); }
            out.push(x);
        }
        c += 1;
    }
    proof { assert forall|g: DF| dsk(g.k) implies #[trigger] kcode(g.k) < 6 by {} }
}

} // verus!

verus! {

/// Every fact of `v` is a secrecy fact with one of `out` of its kind and source at a prefix of its path.
pub open spec fn pcover(v: ISet<DF>, out: ISet<DF>) -> bool {
    forall|g: DF| #[trigger] v.contains(g) ==> dsk(g.k) && exists|g2: DF| #[trigger] out.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p)
}

/// A root callee's result facts (`droot_ret`), covered: none for a verdict root; for an accept root (`va`), each of
/// `rall` at each non-bool field of its result tuple; else `rall` at `[]`.
pub fn x_droot_vals(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, j: usize, func: &Operand, args: &Vec<Operand>,
    vr: bool, va: bool, en: bool, Ghost(o): Ghost<Seq<bool>>) -> (r: Vec<XFact>)
    requires xt_wf(t@), vr == vroot(*m, *pol, *tp, j as nat), va ==> crate::taint_acc::vacc(*m, *pol, *tp, j as nat),
        forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xs_wf(r@), forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, xt_view(t@), o, i, j as nat, *func, args@), xs_view(r@)),
{
    let mut r: Vec<XFact> = Vec::new();
    proof { assert forall|g: DF| !#[trigger] xs_view(Seq::<XFact>::empty()).contains(g) by {} }
    if vr { return r; }
    let hi = x_args_kind(m, tp, b, t, args, 3);
    let hk = x_args_kind(m, tp, b, t, args, 4);
    let ghost f = xt_view(t@);
    proof {
        assert forall|i: nat| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@) == rall(hi, hk, en) by {
            assert(akind(*m, *tp, *b, f, i, args@, kind_of(3)).contains(dsrc()) <==> hi);
            assert(akind(*m, *tp, *b, f, i, args@, kind_of(4)).contains(dsrc()) <==> hk);
            assert forall|g: DF| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(g) <==> rall(hi, hk, en).contains(g) by {
                assert(akind(*m, *tp, *b, f, i, args@, kind_of(3)).contains(g.l) <==> (hi && g.l == dsrc()));
                assert(akind(*m, *tp, *b, f, i, args@, kind_of(4)).contains(g.l) <==> (hk && g.l == dsrc()));
                assert(seq![] == Seq::<DStep>::empty());
            }
            assert(droot_all(*m, *tp, *b, f, o, i, *func, args@) =~= rall(hi, hk, en));
        }
    }
    if va {
        match x_inst_body(m, j) {
            Some(cb) => if cb.locals.len() > 0 {
                let u = cb.locals[0].ty;
                if let Some(RigidTy::Tuple(ts)) = x_rigid(m, u) {
                    let mut q: usize = 0;
                    while q < ts.len()
                        invariant q <= ts@.len(), xs_wf(r@), rigid(*m, u) == Some(RigidTy::Tuple(*ts)),
                            forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> exists|q2: int| 0 <= q2 < q && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }),
                        decreases ts@.len() - q,
                    {
                        let ghost r0 = r@;
                        let isb = match x_rigid(m, ts[q]) { Some(RigidTy::Bool) => true, _ => false };
                        if !isb {
                            let mut p: Vec<DStep> = Vec::new();
                            p.push(DStep::Field(u, q));
                            x_push_rall(&mut r, &p, hi, hk, en);
                        }
                        proof {
                            assert forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> exists|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) by {
                                if !isb && g.p == seq![DStep::Field(u, q)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) {
                                    assert(xs_view(r@).contains(g));
                                }
                                if xs_view(r@).contains(g) && !xs_view(r0).contains(g) {
                                    assert(g.p == seq![DStep::Field(u, q)]);
                                }
                                if exists|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                    && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) {
                                    let q2 = choose|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                        && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en });
                                    if q2 == q as int { assert(!isb); }
                                }
                            }
                        }
                        q += 1;
                    }
                    proof {
                        assert forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@), xs_view(r@)) by {
                            let d = droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                            assert forall|g: DF| #[trigger] d.contains(g) implies dsk(g.k) && exists|g2: DF| #[trigger] xs_view(r@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
                                lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                                let (h, q2) = choose|h: DF, q2: int| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(h)
                                    && #[trigger] dacc_field(*m, inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2)
                                    && g == df(seq![DStep::Field(inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2 as usize)], h.k, h.l);
                                let g2 = DF { p: seq![DStep::Field(u, q2 as usize)], k: h.k, l: h.l };
                                assert(xs_view(r@).contains(g2));
                                assert(g.p == g2.p);
                                assert(dpre(g2.p, g.p)) by { assert(g.p.take(g2.p.len() as int) =~= g2.p); }
                            }
                        }
                    }
                    return r;
                }
            } else {},
            None => {},
        }
    }
    x_push_rall(&mut r, &Vec::new(), hi, hk, en);
    proof {
        assert forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@), xs_view(r@)) by {
            let d = droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
            assert forall|g: DF| #[trigger] d.contains(g) implies dsk(g.k) && exists|g2: DF| #[trigger] xs_view(r@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
                if crate::taint_acc::vacc(*m, *pol, *tp, j as nat) {
                    lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                                let (h, q2) = choose|h: DF, q2: int| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(h)
                        && #[trigger] dacc_field(*m, inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2)
                        && g == df(seq![DStep::Field(inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2 as usize)], h.k, h.l);
                    assert(xs_view(r@).contains(h));
                    assert(h.p == Seq::<DStep>::empty());
                    assert(dpre(h.p, g.p)) by { assert(g.p.take(0) =~= h.p); }
                } else {
                    lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                    assert(droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(g));
                    assert(xs_view(r@).contains(g));
                    assert(dpre(g.p, g.p)) by { assert(g.p.take(g.p.len() as int) =~= g.p); }
                }
            }
        }
    }
    r
}

} // verus!

verus! {

/// `droot_ret`'s `all`.
pub open spec fn droot_all(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, func: Operand, args: Seq<Operand>) -> ISet<DF> {
    let en = denter(m, tp, b, f, o, i, func, args);
    let ids = akind(m, tp, b, f, i, args, DK::I);
    let tags = akind(m, tp, b, f, i, args, DK::K);
    ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && (if g.k == DK::I { ids.contains(g.l) } else if g.k == DK::K { tags.contains(g.l) } else { en.contains(g.l) }))
}

/// `droot_ret` over `droot_all`.
pub proof fn lemma_droot_ret(m: MirCrate, pol: crate::policy::Policy, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, j: nat,
    func: Operand, args: Seq<Operand>)
    ensures droot_ret(m, pol, tp, b, f, o, i, j, func, args) == (if vroot(m, pol, tp, j) { ISet::empty() }
        else if crate::taint_acc::vacc(m, pol, tp, j) {
            ISet::new(|g: DF| exists|h: DF, q: int| #[trigger] droot_all(m, tp, b, f, o, i, func, args).contains(h)
                && #[trigger] dacc_field(m, inst_body(m, j)->Some_0.locals@[0].ty, q)
                && g == df(seq![DStep::Field(inst_body(m, j)->Some_0.locals@[0].ty, q as usize)], h.k, h.l))
        } else { droot_all(m, tp, b, f, o, i, func, args) }),
{
    let ids = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::I).contains(l));
    let tags = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::K).contains(l));
    assert(ids =~= akind(m, tp, b, f, i, args, DK::I));
    assert(tags =~= akind(m, tp, b, f, i, args, DK::K));
    let en = denter(m, tp, b, f, o, i, func, args);
    let all = ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && (if g.k == DK::I { ids.contains(g.l) } else if g.k == DK::K { tags.contains(g.l) } else { en.contains(g.l) }));
    assert(all =~= droot_all(m, tp, b, f, o, i, func, args));
    if !vroot(m, pol, tp, j) && crate::taint_acc::vacc(m, pol, tp, j) {
        assert(droot_ret(m, pol, tp, b, f, o, i, j, func, args) =~= ISet::new(|g: DF| exists|h: DF, q: int| #[trigger] droot_all(m, tp, b, f, o, i, func, args).contains(h)
                && #[trigger] dacc_field(m, inst_body(m, j)->Some_0.locals@[0].ty, q)
                && g == df(seq![DStep::Field(inst_body(m, j)->Some_0.locals@[0].ty, q as usize)], h.k, h.l)));
    }
}

} // verus!

verus! {

/// A root callee (`root_fn`, not followed): its result facts (`droot_ret`) and `X` links; when it may write (`wc`), every
/// argument place takes every kind of what enters.
pub fn x_call_root(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize,
    j: usize, func: &Operand, args: &Vec<Operand>, dest: &Place, vr: bool, va: bool, en: bool, wc: bool, Ghost(o): Ghost<Seq<bool>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), vr == vroot(*m, *pol, *tp, j as nat), va ==> crate::taint_acc::vacc(*m, *pol, *tp, j as nat),
        forall|i2: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(old(t)@), o, i2, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, droot_ret(*m, *pol, *tp, *b, f, o, i as nat, j as nat, *func, args@).union(dxlinks(*m, *b, args@)))
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, denter(*m, *tp, *b, f, o, i as nat, *func, args@))
        },
{
    let ghost f0 = xt_view(t@);
    let mut vals = x_droot_vals(m, pol, tp, b, t, j, func, args, vr, va, en, Ghost(o));
    let ghost v0 = vals@;
    x_dxlinks(m, b, args, &mut vals);
    let ghost v = droot_ret(*m, *pol, *tp, *b, f0, o, i as nat, j as nat, *func, args@).union(dxlinks(*m, *b, args@));
    proof {
        assert(pcover(droot_ret(*m, *pol, *tp, *b, f0, o, i as nat, j as nat, *func, args@), xs_view(v0)));
        assert forall|g: DF| #[trigger] v.contains(g) implies xs_view(vals@).contains(g)
            || dsk(g.k) && exists|g2: DF| #[trigger] xs_view(vals@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
            if !dxlinks(*m, *b, args@).contains(g) {
                let g2 = choose|g2: DF| #[trigger] xs_view(v0).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
                assert(xs_view(vals@).contains(g2));
            }
        }
    }
    let ghost t0 = t@;
    x_call_opq(m, tp, b, t, pb, i, args, dest, &vals, Ghost(v), en, wc, Ghost(denter(*m, *tp, *b, f0, o, i as nat, *func, args@)), ch);
    proof { if xt_same(t0, t@) { lemma_same_view(t0, t@); } }
}

} // verus!

verus! {

// ------------------------------------------------------------------ heap-model callees

/// `realloc`'s carried facts from its pointer argument's value `s`: below its `Deref` as they are, and its own secrecy
/// facts below a `Deref`; plus the `N` and `Z` of what enters (`en`), and the memory link.
pub open spec fn rea_v(s: ISet<DF>) -> ISet<DF> {
    ISet::new(|g: DF| exists|x: DF| #[trigger] s.contains(x) && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x
        || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l)))
}

pub fn x_rea_v(s: &Vec<XFact>) -> (r: Vec<XFact>)
    requires xs_wf(s@),
    ensures xs_wf(r@), forall|g: DF| #[trigger] rea_v(xs_view(s@)).contains(g) ==> xs_view(r@).contains(g),
{
    let mut out: Vec<XFact> = Vec::new();
    let mut k: usize = 0;
    while k < s.len()
        invariant k <= s@.len(), xs_wf(s@), xs_wf(out@),
            forall|w: int, g: DF| #![trigger s@[w], xs_view(out@).contains(g)] 0 <= w < k && (
                (s@[w].p@.len() > 0 && s@[w].p@[0] == DStep::Deref && g == xf_view(s@[w]))
                || (s@[w].p@.len() == 0 && dsk(s@[w].k) && g == df(seq![DStep::Deref], s@[w].k, dsrc()))) ==> xs_view(out@).contains(g),
        decreases s.len() - k,
    {
        let h = &s[k];
        if h.p.len() > 0 && matches!(h.p[0], DStep::Deref) {
            let x = x_fact_copy(h);
            proof { lemma_view_push(out@, x); }
            out.push(x);
        } else if h.p.len() == 0 && x_dsk(&h.k) {
            let mut p: Vec<DStep> = Vec::new();
            p.push(DStep::Deref);
            let x = x_sf(p, x_dk_copy(&h.k));
            proof { lemma_view_push(out@, x); assert(df(seq![DStep::Deref], h.k, dsrc()) == xf_view(x)); }
            out.push(x);
        }
        k += 1;
    }
    proof {
        assert forall|g: DF| #[trigger] rea_v(xs_view(s@)).contains(g) implies xs_view(out@).contains(g) by {
            let x = choose|x: DF| #[trigger] xs_view(s@).contains(x) && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x
                || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l));
            let w = choose|w: int| 0 <= w < s@.len() && xf_view(#[trigger] s@[w]) == x;
        }
    }
    out
}

/// A heap-model callee `h` (`dheap`).
pub fn x_call_heap(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, h: &crate::sem_heap::HeapFn,
    func: &Operand, args: &Vec<Operand>, dest: &Place, en: bool, Ghost(o): Ghost<Seq<bool>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@),
        forall|i2: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(old(t)@), o, i2, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> dheap(*m, *tp, *b, xt_view(final(t)@), o, i as nat, *h, *func, args@, *dest),
{
    let ghost t0 = t@;
    let ghost f0 = xt_view(t@);
    let ghost nb = ISet::new(|g: DF| g.p == seq![] && (g.k == DK::N || g.k == DK::Z) && denter(*m, *tp, *b, f0, o, i as nat, *func, args@).contains(g.l));
    let mut vals: Vec<XFact> = Vec::new();
    if en { x_push0(&mut vals, 1); x_push0(&mut vals, 2); }
    proof {
        assert forall|g: DF| #[trigger] nb.contains(g) implies xs_view(vals@).contains(g) by {
            assert(seq![] == Seq::<DStep>::empty());
            if g.k == DK::N { assert(g == sf0(1)); } else { assert(g == sf0(2)); }
        }
    }
    match h {
        crate::sem_heap::HeapFn::Alloc | crate::sem_heap::HeapFn::AllocZeroed => {
            x_dwrite(m, tp, b, t, pb, i, dest, &vals, ch);
            proof {
                if xt_same(t0, t@) {
                    let f = xt_view(t@);
                    lemma_same_view(t0, t@);
                    lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                        dloc(*m, *b, f, i as nat, *dest), nb, xs_view(vals@));
                }
            }
        },
        crate::sem_heap::HeapFn::Realloc => {
            if args.len() >= 1 {
                let s = x_dop(m, tp, b, t, &args[0]);
                let rv = x_rea_v(&s);
                let ghost v1 = vals@;
                let ghost v2;
                x_extend(&mut vals, rv);
                proof { v2 = vals@; }
                match &args[0] {
                    Operand::Copy(q) | Operand::Move(q) => {
                        let (pr, tr) = x_dpath(m, b, q);
                        let mut e: Vec<DStep> = Vec::new();
                        e.push(DStep::Deref);
                        let x = if tr { x_link(&e, DK::X, q.local, &pr) } else {
                            let (mut fl, _) = x_dfull(m, b, q);
                            fl.push(DStep::Deref);
                            x_link(&e, DK::C, q.local, &fl)
                        };
                        proof { lemma_view_push(vals@, x); assert(e@ =~= seq![DStep::Deref]); }
                        vals.push(x);
                    },
                    _ => {},
                }
                let ghost v = nb.union(rea_v(dop(*m, *tp, *b, f0, i as nat, args@[0]))).union(dmem_link(*m, *b, seq![DStep::Deref], args@[0], false));
                proof {
                    assert(dop(*m, *tp, *b, f0, i as nat, args@[0]) =~= xs_view(s@));
                    assert forall|g: DF| #[trigger] v.contains(g) implies xs_view(vals@).contains(g) by {
                        if nb.contains(g) { assert(xs_view(v1).contains(g)); assert(xs_view(v2).contains(g)); }
                        else if rea_v(xs_view(s@)).contains(g) { assert(xs_view(v2).contains(g)); }
                    }
                }
                x_dwrite(m, tp, b, t, pb, i, dest, &vals, ch);
                proof {
                    if xt_same(t0, t@) {
                        let f = xt_view(t@);
                        lemma_same_view(t0, t@);
                        lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                            dloc(*m, *b, f, i as nat, *dest), v, xs_view(vals@));
                        assert(v =~= nb.union(ISet::new(|g: DF| exists|x: DF| #[trigger] dop(*m, *tp, *b, f, i as nat, args@[0]).contains(x)
                            && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l))))
                            .union(dmem_link(*m, *b, seq![DStep::Deref], args@[0], false)));
                    }
                }
            } else { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } }
        },
        crate::sem_heap::HeapFn::WriteBytes => {
            if args.len() >= 2 {
                match &args[0] {
                    Operand::Copy(q) | Operand::Move(q) => {
                        let s1 = x_dop(m, tp, b, t, &args[1]);
                        let sc = x_scal(&s1);
                        let w = x_all_if(sc);
                        x_dwrite_thru(m, tp, b, t, pb, i, q, &w, ch);
                        proof {
                            if xt_same(t0, t@) {
                                let f = xt_view(t@);
                                lemma_same_view(t0, t@);
                                let r = dfull(*m, *b, *q).push(DStep::Deref);
                                let ls = dloc_r(*m, f, i as nat, q.local as nat, r, q.projection@, dtrunc(*m, *b, *q));
                                let dv = dalls(seq![], dscal(dop(*m, *tp, *b, f, i as nat, args@[1])));
                                assert(dop(*m, *tp, *b, f, i as nat, args@[1]) =~= xs_view(s1@));
                                assert forall|g: DF| #[trigger] dv.contains(g) implies xs_view(w@).contains(g) by {
                                    assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
                                    assert(seq![] == Seq::<DStep>::empty());
                                }
                                lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dcut(r), false, ls, ls, dv, xs_view(w@));
                            }
                        }
                    },
                    _ => { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } },
                }
            } else { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } }
        },
        _ => { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } },
    }
}

pub proof fn lemma_same_refl(t: Seq<Vec<XFact>>)
    ensures xt_same(t, t),
{
    assert forall|l: int| 0 <= l < t.len() implies (#[trigger] t[l])@ == t[l]@ by {}
}

} // verus!

verus! {

// ------------------------------------------------------------------ drops

/// Place `p`'s location carries the secret (`dloc`), exactly.
pub fn x_dloc(m: &MirCrate, b: &Body, t: &Vec<Vec<XFact>>, p: &Place) -> (r: bool)
    ensures forall|i: nat, l: DL| #[trigger] dloc(*m, *b, xt_view(t@), i, *p).contains(l) <==> (r && l == dsrc()),
{
    let (full, _) = x_dfull(m, b, p);
    let (_, tr) = x_dpath(m, b, p);
    let r = x_loc_r(m, t, p.local, &full, &p.projection, tr);
    proof {
        assert forall|i: nat, l: DL| #[trigger] dloc(*m, *b, xt_view(t@), i, *p).contains(l) <==> (r && l == dsrc()) by {
            assert(dloc(*m, *b, xt_view(t@), i, *p) == dloc_r(*m, xt_view(t@), i, p.local as nat, full@, p.projection@, tr));
        }
    }
    r
}

/// What a drop of `p` hands its glue's parameter: `p`'s secrecy facts below a `Deref`, and its location's `I` and `N`.
pub open spec fn drop_ok(m: MirCrate, tp: TPol, b: Body, ins: Seq<DInst>, f: Seq<ISet<DF>>, i: nat, g: nat, y: nat, p: Place) -> bool {
    &&& y < ins.len() && ins[y as int].j == g
    &&& ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dread(m, tp, b, f, i, p).contains(h) && dsk(h.k)
        ==> cheld(ins[y as int].ctx[0], (dcut(seq![DStep::Deref] + h.p), h.k))
    &&& ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dlocf(dloc(m, b, f, i, p)).contains(h)
        ==> cheld(ins[y as int].ctx[0], (h.p, h.k))
}

/// The instances `b` adds to `a` run fn `j`, shaped by `nloc` locals, `nblk` blocks and `na` parameters.
pub open spec fn ins_new(a: Seq<XInst>, b: Seq<XInst>, j: usize, nloc: usize, nblk: usize, na: nat) -> bool {
    forall|z: int| a.len() <= z < b.len() ==> (#[trigger] b[z]).j == j && b[z].f@.len() == nloc && b[z].cs@.len() == nblk && b[z].ctx@.len() == na
}

/// The pairs table of a drop of `p`, one row per parameter of the glue (`n`): what the drop hands it in the first.
pub fn x_drop_pairs(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, p: &Place, n: usize) -> (r: Vec<Vec<XPair>>)
    requires xt_wf(t@),
    ensures r@.len() == n, pairs_wf(r@),
        n >= 1 ==> forall|i: nat, h: DF| #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *p).contains(h) && dsk(h.k)
            ==> xc_view(r@[0]@).contains((dcut(seq![DStep::Deref] + h.p), h.k)),
        n >= 1 ==> forall|i: nat, h: DF| #[trigger] dlocf(dloc(*m, *b, xt_view(t@), i, *p)).contains(h) ==> xc_view(r@[0]@).contains((h.p, h.k)),
{
    if n == 0 { return Vec::new(); }
    let v = x_dread(m, tp, b, t, p);
    let mut row: Vec<XPair> = Vec::new();
    let mut d: Vec<DStep> = Vec::new();
    d.push(DStep::Deref);
    let mut q: usize = 0;
    while q < v.len()
        invariant q <= v@.len(), xs_wf(v@), xc_wf(row@), d@ == seq![DStep::Deref],
            forall|w: int| 0 <= w < q && dsk((#[trigger] v@[w]).k) ==> xc_view(row@).contains((dcut(seq![DStep::Deref] + v@[w].p@), v@[w].k)),
        decreases v.len() - q,
    {
        if x_dsk(&v[q].k) {
            let ghost r0 = row@;
            let pc = x_path_cat(&d, &v[q].p);
            let pp = x_path_cut(&pc);
            proof { lemma_dcut(pc@); }
            row.push((pp, x_dk_copy(&v[q].k)));
            proof {
                assert forall|w: int| 0 <= w < q + 1 && dsk((#[trigger] v@[w]).k) implies xc_view(row@).contains((dcut(seq![DStep::Deref] + v@[w].p@), v@[w].k)) by {
                    if w < q { let z = choose|z: int| 0 <= z < r0.len() && (#[trigger] r0[z]).0@ == dcut(seq![DStep::Deref] + v@[w].p@) && r0[z].1 == v@[w].k; assert(row@[z] == r0[z]); }
                    else { assert(row@[r0.len() as int].0@ == dcut(seq![DStep::Deref] + v@[w].p@)); }
                }
            }
        }
        q += 1;
    }
    let loc = x_dloc(m, b, t, p);
    let ghost r1 = row@;
    if loc {
        row.push((Vec::new(), DK::I));
        row.push((Vec::new(), DK::N));
    }
    proof {
        assert forall|i: nat, h: DF| #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *p).contains(h) && dsk(h.k)
            implies xc_view(row@).contains((dcut(seq![DStep::Deref] + h.p), h.k)) by {
            assert(xs_view(v@).contains(h));
            let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
            let z = choose|z: int| 0 <= z < r1.len() && (#[trigger] r1[z]).0@ == dcut(seq![DStep::Deref] + v@[w].p@) && r1[z].1 == v@[w].k;
            assert(row@[z] == r1[z]);
        }
        assert forall|i: nat, h: DF| #[trigger] dlocf(dloc(*m, *b, xt_view(t@), i, *p)).contains(h) implies xc_view(row@).contains((h.p, h.k)) by {
            assert(h.p == Seq::<DStep>::empty()) by { assert(seq![] == Seq::<DStep>::empty()); }
            if h.k == DK::I { assert(row@[r1.len() as int].0@ == h.p); } else { assert(row@[r1.len() as int + 1].0@ == h.p); }
        }
    }
    let mut r: Vec<Vec<XPair>> = Vec::new();
    r.push(row);
    let ghost r0 = r@[0];
    while r.len() < n
        invariant 1 <= r@.len() <= n, r@[0] == r0, forall|k: int| 0 <= k < r@.len() ==> xc_wf((#[trigger] r@[k])@),
        decreases n - r@.len(),
    {
        r.push(Vec::new());
    }
    r
}

/// A drop of `p` whose glue `g` has a body (block `bb` of instance `x`, fn `i`): pick its instance and hand it the pairs.
pub fn x_call_drop(m: &MirCrate, tp: &TPol, b: &Body, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, x: usize, bb: usize, i: usize,
    g: usize, p: &Place, nloc: usize, nblk: usize, na: usize, kmax: usize, ch: &mut bool)
    requires calls_req(old(ins)@, old(byfn)@, x, bb, g),
    ensures xis_wf(final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), ins_keep(old(ins)@, final(ins)@),
        ins_new(old(ins)@, final(ins)@, g, nloc, nblk, na as nat),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && drop_ok(*m, *tp, *b, xis_view(final(ins)@), xis_view(final(ins)@)[x as int].f,
            i as nat, g as nat, final(ins)@[x as int].cs@[bb as int] as nat, *p),
{
    let ghost i0 = ins@;
    proof { assert(xi_wf(ins@[x as int])); }
    let pairs = x_drop_pairs(m, tp, b, &ins[x].f, p, na);
    let cur = ins[x].cs[bb];
    let mut c = false;
    let y = x_pick(ins, byfn, g, &pairs, nloc, nblk, kmax, cur, &mut c);
    let ghost i1 = ins@;
    proof { assert(i1[x as int].cs == i0[x as int].cs); }
    x_set_cs(ins, x, bb, y, &mut c);
    if c { *ch = true; }
    proof {
        let i2 = ins@;
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by {
            if z != x as int { assert(ins@[z] == i1[z]); }
        }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i1, byfn@));
        }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].f == i0[z].f);
        }
        if !c {
            assert(xis_same(i0, i1));
            assert(i2 == i1);
            let v = xis_view(ins@);
            let f = v[x as int].f;
            assert(f == xt_view(i0[x as int].f@));
            assert(ctx_covers(i1[y as int].ctx@, pairs@));
            if na >= 1 {
            assert forall|h: DF| #[trigger] dread(*m, *tp, *b, f, i as nat, *p).contains(h) && dsk(h.k)
                implies cheld(v[y as int].ctx[0], (dcut(seq![DStep::Deref] + h.p), h.k)) by {
                let pr = (dcut(seq![DStep::Deref] + h.p), h.k);
                let q = choose|q: int| 0 <= q < pairs@[0]@.len() && (#[trigger] pairs@[0]@[q]).0@ == pr.0 && pairs@[0]@[q].1 == pr.1;
                assert(cheld(xc_view(i1[y as int].ctx@[0]@), (pairs@[0]@[q].0@, pairs@[0]@[q].1)));
            }
            assert forall|h: DF| #[trigger] dlocf(dloc(*m, *b, f, i as nat, *p)).contains(h)
                implies cheld(v[y as int].ctx[0], (h.p, h.k)) by {
                let q = choose|q: int| 0 <= q < pairs@[0]@.len() && (#[trigger] pairs@[0]@[q]).0@ == h.p && pairs@[0]@[q].1 == h.k;
                assert(cheld(xc_view(i1[y as int].ctx@[0]@), (pairs@[0]@[q].0@, pairs@[0]@[q].1)));
            }
            }
        }
    }
}

} // verus!
