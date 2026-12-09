//! The deep tables' exec (CT-PROVE9 S3): one terminator of one instance (`d_term`): a call's case split (followed,
//! root, heap-model, opaque, unknown) and drops.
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
use crate::taint_x::FnTab;
use crate::json::Json;
use vstd::prelude::*;

verus! {

/// A call whose callee is not followed, on the caller's table: `d_call_eff` holds (for any instance choice) once nothing
/// changed.
pub fn x_call_nf(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>,
    i: usize, func: &Operand, args: &Vec<Operand>, dest: &Place, target: &Option<BasicBlockIdx>, unwind: &Json,
    wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>, Ghost(dt): Ghost<DTabs>, Ghost(y): Ghost<nat>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), tabs_all(*m, *pol, *tp, tabs@), dt.wr == wr@, dt.wu == wu@,
        call_target(*m, *func, args@.len()) matches Some(j) ==> !follows(*m, *pol, *tp, j),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> d_call_eff(*m, *pol, *tp, *b, dt, xt_view(final(t)@), ob@, i as nat, y, *func, args@, *dest, *target, *unwind),
{
    let (cal, tg) = crate::taint_x::x_call_target(m, func, args.len());
    let orig = match cal { Some(j) => j < ob.len() && ob[j], None => false };
    let en = x_denter(m, tp, b, t, args, orig, Ghost(ob@), Ghost(*func));
    let ghost t0 = t@;
    let ghost f0 = xt_view(t@);
    let ghost ls = denter(*m, *tp, *b, f0, ob@, i as nat, *func, args@);
    let (w0, w1) = x_dcw(m, pol, tp, tabs, b, wr, wu, Ghost(dt), func, args);
    let wc = (w0 && target.is_some()) || (w1 && !x_unw_none(unwind));
    match tg {
        Some(j) => {
            proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].has_body && !tabs[j].analysed {
                x_call_root(m, pol, tp, b, t, pb, i, j, func, args, dest, tabs[j].vr, tabs[j].va, en, wc, Ghost(ob@), ch);
            } else if tabs[j].hm.is_some() {
                let h = match &tabs[j].hm { Some(h) => h, None => { proof { assert(false); } return; } };
                x_call_heap(m, tp, b, t, pb, i, h, func, args, dest, en, Ghost(ob@), ch);
            } else {
                x_call_other(m, tp, b, t, pb, i, args, dest, en, wc, Ghost(ls), ch);
            }
        },
        None => {
            x_call_other(m, tp, b, t, pb, i, args, dest, en, true, Ghost(ls), ch);
        },
    }
    proof {
        if xt_same(t0, t@) {
            lemma_same_view(t0, t@);
            assert(dalls(seq![], ls) == dalls(seq![], denter(*m, *tp, *b, xt_view(t@), ob@, i as nat, *func, args@)));
        }
    }
}

} // verus!

verus! {

/// What one block's terminator needs of the instance table: instance `x` runs fn `i` (body `b`), the per-fn index covers
/// every fn, and block `bb` has a choice.
pub open spec fn term_req(m: MirCrate, pol: crate::policy::Policy, tp: TPol, tabs: Seq<FnTab>, ins: Seq<XInst>, byfn: Seq<Vec<usize>>,
    x: usize, bb: usize, i: usize) -> bool
{
    &&& tabs_all(m, pol, tp, tabs) && byfn.len() == m.insts@.len()
    &&& x < ins.len() && bb < ins[x as int].cs@.len() && xis_wf(ins) && byfn_ok(ins, byfn) && ins[x as int].j == i && i < tabs.len()
}

/// Every instance runs a fn with a body and has its shape: a node per local, a choice per block, a context row per
/// parameter (`dshape`).
pub open spec fn ins_shape(m: MirCrate, ins: Seq<XInst>) -> bool {
    forall|z: int| 0 <= z < ins.len() ==> #[trigger] shape_ok(m, ins[z])
}

pub open spec fn shape_ok(m: MirCrate, x: XInst) -> bool {
    match inst_body(m, x.j as nat) {
        Some(b) => x.f@.len() == b.locals@.len() && x.cs@.len() == b.blocks@.len() && x.ctx@.len() == b.arg_count,
        None => false,
    }
}

/// The deep tables over the instance table's view and write tables `wr`, `wu`.
pub open spec fn dt_of(dt: DTabs, ins: Seq<XInst>, wr: Seq<bool>, wu: Seq<bool>) -> bool {
    dt.ins == xis_view(ins) && dt.wr == wr && dt.wu == wu
}

proof fn lemma_put_same(a: Seq<XInst>, b: Seq<XInst>, x: int)
    requires 0 <= x < a.len(), a.len() == b.len(), b[x].j == a[x].j, b[x].ctx == a[x].ctx, b[x].cs == a[x].cs,
        xt_same(a[x].f@, b[x].f@), forall|y: int| 0 <= y < a.len() && y != x ==> b[y] == a[y],
    ensures xis_same(a, b),
{
    lemma_same_view(a[x].f@, b[x].f@);
    assert(xis_view(a) =~= xis_view(b)) by {
        assert forall|z: int| 0 <= z < a.len() implies xis_view(a)[z] == xis_view(b)[z] by {
            if z == x { assert(xi_view(a[x]) =~= xi_view(b[x])); }
        }
    }
}

/// Block `bb`'s terminator `tk` in instance `x`: when nothing changed, `d_term` holds.
pub fn x_dterm(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, ins: &mut Vec<XInst>,
    byfn: &mut Vec<Vec<usize>>, x: usize, bb: usize, i: usize, tk: &TerminatorKind, wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>,
    kmax: usize, ch: &mut bool)
    requires term_req(*m, *pol, *tp, tabs@, old(ins)@, old(byfn)@, x, bb, i), pb_ok(*m, *tp, i as nat, tabs@[i as int].pb@),
        ins_shape(*m, old(ins)@),
    ensures term_req(*m, *pol, *tp, tabs@, final(ins)@, final(byfn)@, x, bb, i), ins_keep(old(ins)@, final(ins)@),
        ins_shape(*m, final(ins)@),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && forall|dt: DTabs| #[trigger] dt_of(dt, final(ins)@, wr@, wu@) ==>
            d_term(*m, *pol, *tp, *b, dt, xis_view(final(ins)@)[x as int].f, ob@, i as nat, final(ins)@[x as int].cs@[bb as int] as nat, *tk),
{
    let ghost i0 = ins@;
    match tk {
        TerminatorKind::Call { func, args, destination, target, unwind } => {
            let (_, tg) = crate::taint_x::x_call_target(m, func, args.len());
            let fo = match tg { Some(j) => tabs[j].fo, None => false };
            if fo {
                let j = match tg { Some(j) => j, None => { proof { assert(false); } return; } };
                proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
                let mut c = false;
                x_call_follow(m, tp, b, ins, byfn, &tabs[i].pb, x, bb, i, j, args, destination, tabs[j].nloc, tabs[j].tg.len(), kmax, &mut c);
                if c { *ch = true; }
                proof {
                    assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j by {}
                    assert(analysed(*m, *pol, j as nat));
                    assert forall|z: int| 0 <= z < ins@.len() implies #[trigger] shape_ok(*m, ins@[z]) by {
                        if z < i0.len() { assert(shape_ok(*m, i0[z])); }
                    }
                }
            } else {
                // an analysed callee that is not followed (excluded): its instance takes the arguments' facts
                let an = match tg { Some(j) => tabs[j].analysed, None => false };
                let mut c = false;
                if an {
                    let j = match tg { Some(j) => j, None => { proof { assert(false); } return; } };
                    proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }
                    x_call_ctx(m, tp, b, ins, byfn, x, bb, i, j, args, tabs[j].nloc, tabs[j].tg.len(), kmax, &mut c);
                    proof {
                        assert forall|z: int| 0 <= z < ins@.len() implies #[trigger] shape_ok(*m, ins@[z]) by {
                            if z < i0.len() { assert(shape_ok(*m, i0[z])); }
                        }
                    }
                }
                let ghost i1 = ins@;
                let ghost c1 = c;
                proof { assert(xi_wf(ins@[x as int])); }
                let mut t = x_take_f(ins, x);
                let ghost t0 = t@;
                x_call_nf(m, pol, tp, tabs, b, &mut t, &tabs[i].pb, i, func, args, destination, target, unwind, wr, wu, ob,
                    Ghost(DTabs { ins: xis_view(i1), c: Seq::empty(), wr: wr@, wu: wu@ }), Ghost(i1[x as int].cs@[bb as int] as nat), &mut c);
                x_put_f(ins, x, t);
                if c { *ch = true; }
                proof {
                    assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by { if z != x as int { assert(ins@[z] == i1[z]); } }
                    assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
                        assert(byfn_ok(i1, byfn@));
                        if byfn@[j2]@[w2] != x { assert(ins@[byfn@[j2]@[w2] as int] == i1[byfn@[j2]@[w2] as int]); }
                    }
                    assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
                        && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
                        assert(i1[z].j == i0[z].j);
                        if z != x as int { assert(ins@[z] == i1[z]); }
                    }
                    assert forall|z: int| 0 <= z < ins@.len() implies #[trigger] shape_ok(*m, ins@[z]) by {
                        if z != x as int { assert(ins@[z] == i1[z]); } else { assert(shape_ok(*m, i1[z])); }
                    }
                    if !c {
                        assert(!c1);
                        match tg { Some(j) => { assert(crate::taint_x::tab_ok(*m, *pol, *tp, j as nat, tabs@[j as int])); }, None => {} }
                        assert(ins@[x as int].cs == i1[x as int].cs);
                        lemma_put_same(i1, ins@, x as int);
                        assert(xis_same(i0, i1));
                        assert forall|dt: DTabs| #[trigger] dt_of(dt, ins@, wr@, wu@) implies
                            d_term(*m, *pol, *tp, *b, dt, xis_view(ins@)[x as int].f, ob@, i as nat, ins@[x as int].cs@[bb as int] as nat, *tk) by {
                            assert(dt == DTabs { ins: xis_view(i1), c: dt.c, wr: wr@, wu: wu@ });
                            lemma_same_view(t0, t@);
                            assert(xis_view(ins@)[x as int].f == xt_view(t@));
                            assert(xis_view(ins@) == xis_view(i1));
                        }
                    }
                }
            }
        },
        TerminatorKind::Drop { place, .. } => {
            match crate::taint_x::x_drop_target(m, b, place) {
                Some(Some(g)) => {
                    proof { assert(crate::taint_x::tab_ok(*m, *pol, *tp, g as nat, tabs@[g as int])); }
                    if tabs[g].has_body {
                        let mut c = false;
                        let na = match x_inst_body(m, g) { Some(gb) => gb.arg_count, None => 0 };
                        x_call_drop(m, tp, b, ins, byfn, x, bb, i, g, place, tabs[g].nloc, tabs[g].tg.len(), na, kmax, &mut c);
                        if c { *ch = true; }
                        proof {
                            assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j by {}
                            assert forall|z: int| 0 <= z < ins@.len() implies #[trigger] shape_ok(*m, ins@[z]) by {
                                if z < i0.len() { assert(shape_ok(*m, i0[z])); }
                            }
                        }
                    }
                },
                _ => {},
            }
        },
        _ => {},
    }
}

} // verus!

verus! {

/// Every terminator of instance `x` (fn `i`, body `b`): when nothing changed, `d_term` holds of each block.
pub fn x_terms(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, ins: &mut Vec<XInst>,
    byfn: &mut Vec<Vec<usize>>, x: usize, i: usize, wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>, kmax: usize, ch: &mut bool)
    requires x < old(ins)@.len(), xis_wf(old(ins)@), byfn_ok(old(ins)@, old(byfn)@), old(byfn)@.len() == m.insts@.len(),
        tabs_all(*m, *pol, *tp, tabs@), old(ins)@[x as int].j == i, i < tabs@.len(),
        old(ins)@[x as int].cs@.len() == b.blocks@.len(), pb_ok(*m, *tp, i as nat, tabs@[i as int].pb@), ins_shape(*m, old(ins)@),
    ensures x < final(ins)@.len(), xis_wf(final(ins)@), ins_shape(*m, final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(),
        ins_keep(old(ins)@, final(ins)@), *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && forall|dt: DTabs, bb: int| #[trigger] dt_of(dt, final(ins)@, wr@, wu@) && 0 <= bb < b.blocks@.len() ==>
            d_term(*m, *pol, *tp, *b, dt, xis_view(final(ins)@)[x as int].f, ob@, i as nat, final(ins)@[x as int].cs@[bb] as nat, #[trigger] b.blocks@[bb].terminator.kind),
{
    let ghost i0 = ins@;
    let ghost ch0 = *ch;
    let mut c = false;
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), x < ins@.len(), xis_wf(ins@), byfn_ok(ins@, byfn@), byfn@.len() == m.insts@.len(),
            tabs_all(*m, *pol, *tp, tabs@), ins@[x as int].j == i, i < tabs@.len(), ins@[x as int].cs@.len() == b.blocks@.len(),
            pb_ok(*m, *tp, i as nat, tabs@[i as int].pb@), ins_keep(i0, ins@), ins_shape(*m, ins@),
            !c ==> xis_same(i0, ins@) && forall|dt: DTabs, bb2: int| #[trigger] dt_of(dt, ins@, wr@, wu@) && 0 <= bb2 < bb ==>
                d_term(*m, *pol, *tp, *b, dt, xis_view(ins@)[x as int].f, ob@, i as nat, ins@[x as int].cs@[bb2] as nat, #[trigger] b.blocks@[bb2].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ghost i1 = ins@;
        let ghost c1 = c;
        x_dterm(m, pol, tp, tabs, b, ins, byfn, x, bb, i, &b.blocks[bb].terminator.kind, wr, wu, ob, kmax, &mut c);
        proof {
            assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
                && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
                assert(i1[z].j == i0[z].j);
            }
            if !c {
                assert(xis_same(i1, ins@));
                assert(xis_view(i1) == xis_view(ins@));
                assert forall|dt: DTabs, bb2: int| #[trigger] dt_of(dt, ins@, wr@, wu@) && 0 <= bb2 < bb + 1 implies
                    d_term(*m, *pol, *tp, *b, dt, xis_view(ins@)[x as int].f, ob@, i as nat, ins@[x as int].cs@[bb2] as nat, #[trigger] b.blocks@[bb2].terminator.kind) by {
                    assert(dt_of(dt, i1, wr@, wu@));
                    assert(xis_view(i1)[x as int].cs == xis_view(ins@)[x as int].cs);
                    assert(xis_view(ins@)[x as int].cs[bb2] == ins@[x as int].cs@[bb2] as nat);
                    assert(xis_view(i1)[x as int].cs[bb2] == i1[x as int].cs@[bb2] as nat);
                }
            }
        }
        bb += 1;
    }
    if c { *ch = true; }
}

} // verus!

verus! {

// ------------------------------------------------------------------ one instance

/// `d_inst` without its last conjunct (the concrete pairs, `chas`, which the round's `c` table meets by construction).
pub open spec fn inst_ok(m: MirCrate, pol: crate::policy::Policy, tp: TPol, dt: DTabs, o: Seq<bool>, x: nat, i: nat, b: Body) -> bool {
    let f = dt.ins[x as int].f;
    let cs = dt.ins[x as int].cs;
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> d_stmt(m, tp, b, f, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> d_term(m, pol, tp, b, dt, f, o, i, cs[bb], #[trigger] b.blocks@[bb].terminator.kind)
    &&& forall|z: nat| z < b.locals@.len() ==> #[trigger] dback(m, tp, f, i, z)
    &&& forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= b.arg_count && !pub_node(m, tp, i, l) && #[trigger] dt.ins[x as int].ctx[l - 1].contains(x2)
        ==> dhas(f, l, df(x2.0, x2.1, dsrc()))
    &&& forall|l: nat, k: DK| src_node(m, tp, i, l) && dsk(k) ==> #[trigger] dhas(f, l, df(seq![], k, dsrc()))
}

pub proof fn lemma_inst_ok(m: MirCrate, pol: crate::policy::Policy, tp: TPol, dt: DTabs, o: Seq<bool>, x: nat, i: nat, b: Body)
    requires inst_ok(m, pol, tp, dt, o, x, i, b),
        forall|l: nat, g: DF| #[trigger] dnode(dt.ins[x as int].f, l).contains(g) && dsk(g.k) ==> chas(dt.c, i, l, (g.p, g.k)),
    ensures d_inst(m, pol, tp, dt, o, x, i, b),
{
}

/// What one instance's pass needs: it runs analysed fn `i` with body `b`, shaped as `b`.
pub open spec fn inst_req(m: MirCrate, pol: crate::policy::Policy, tp: TPol, tabs: Seq<FnTab>, ins: Seq<XInst>, byfn: Seq<Vec<usize>>,
    x: usize, i: usize, b: Body) -> bool
{
    &&& tabs_all(m, pol, tp, tabs) && byfn.len() == m.insts@.len() && i < tabs.len()
    &&& x < ins.len() && xis_wf(ins) && byfn_ok(ins, byfn) && ins[x as int].j == i
    &&& inst_body(m, i as nat) == Some(b) && ins[x as int].cs@.len() == b.blocks@.len() && ins[x as int].ctx@.len() == b.arg_count
    &&& ins[x as int].f@.len() == b.locals@.len() && ins_shape(m, ins)
}

/// One pass over instance `x`: its statements, links, entry facts and terminators. When nothing changed, `inst_ok`.
pub fn x_inst(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, tabs: &Vec<FnTab>, b: &Body, ins: &mut Vec<XInst>,
    byfn: &mut Vec<Vec<usize>>, x: usize, i: usize, wr: &Vec<bool>, wu: &Vec<bool>, ob: &Vec<bool>, kmax: usize,
    tm: &mut crate::taint_kx::TyM, ch: &mut bool)
    requires inst_req(*m, *pol, *tp, tabs@, old(ins)@, old(byfn)@, x, i, *b), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures inst_req(*m, *pol, *tp, tabs@, final(ins)@, final(byfn)@, x, i, *b), ins_keep(old(ins)@, final(ins)@),
        crate::taint_kx::tym_ok(*m, *final(tm)), *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && forall|dt: DTabs| #[trigger] dt_of(dt, final(ins)@, wr@, wu@) ==>
            inst_ok(*m, *pol, *tp, dt, ob@, x as nat, i as nat, *b),
{
    let ghost i0 = ins@;
    proof {
        assert(crate::taint_x::tab_ok(*m, *pol, *tp, i as nat, tabs@[i as int]));
        assert(xi_wf(ins@[x as int]));
    }
    let mut t = x_take_f(ins, x);
    let ghost t0 = t@;
    let mut c = false;
    let pb = &tabs[i].pb;
    x_stmts(m, tp, b, &mut t, pb, i, tm, &mut c);
    let ghost t1 = t@;
    let ghost c1 = c;
    x_backs(m, tp, &mut t, pb, i, b.locals.len(), &mut c);
    let ghost t2 = t@;
    let ghost c2 = c;
    x_entry(m, tp, &mut t, pb, &tabs[i].sn, i, &ins[x].ctx, &mut c);
    let ghost t3 = t@;
    x_put_f(ins, x, t);
    let ghost i1 = ins@;
    proof {
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by { if z != x as int { assert(ins@[z] == i0[z]); } }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i0, byfn@));
            if byfn@[j2]@[w2] != x { assert(ins@[byfn@[j2]@[w2] as int] == i0[byfn@[j2]@[w2] as int]); }
        }
        assert(xt_ext(t0, t3)) by { lemma_xt_ext_trans(t0, t1, t2); lemma_xt_ext_trans(t0, t2, t3); }
        if !c { lemma_put_same(i0, ins@, x as int); }
    }
    x_terms(m, pol, tp, tabs, b, ins, byfn, x, i, wr, wu, ob, kmax, &mut c);
    if c { *ch = true; }
    proof {
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].j == i0[z].j);
            if z == x as int { assert(xt_ext(t0, t3)); }
        }
        if !c {
            assert(xt_same(t0, t1) && xt_same(t1, t2) && xt_same(t2, t3));
            lemma_same_view(t0, t1); lemma_same_view(t1, t2); lemma_same_view(t2, t3);
            assert(xis_same(i1, ins@));
            assert forall|dt: DTabs| #[trigger] dt_of(dt, ins@, wr@, wu@) implies inst_ok(*m, *pol, *tp, dt, ob@, x as nat, i as nat, *b) by {
                let f = dt.ins[x as int].f;
                assert(f == xis_view(i1)[x as int].f);
                assert(f == xt_view(t3));
                assert(dt.ins[x as int].ctx == xcs_view(i0[x as int].ctx@));
                assert forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= b.arg_count && !pub_node(*m, *tp, i as nat, l) && #[trigger] dt.ins[x as int].ctx[l - 1].contains(x2)
                    implies dhas(f, l, df(x2.0, x2.1, dsrc())) by {
                    assert(dt.ins[x as int].ctx[l - 1] == xc_view(i0[x as int].ctx@[l - 1]@));
                }
            }
        }
    }
}

} // verus!
