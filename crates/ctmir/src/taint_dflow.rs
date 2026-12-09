//! The deep flow test's exec (CT-PROVE9 S4): `dflow_ok` of a fn over closed deep tables (instances and concrete pairs),
//! each check implying its spec.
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
use crate::taint_dround::*;
use vstd::prelude::*;

verus! {

/// Some pair of `row` is a secret own pair (`dix`'s body).
fn x_row_ix(row: &Vec<XPair>) -> (r: bool)
    ensures r == exists|x: (Seq<DStep>, DK)| #[trigger] xc_view(row@).contains(x) && !has_deref(x.0) && dbits(x.1),
{
    let mut q: usize = 0;
    while q < row.len()
        invariant q <= row@.len(), forall|w: int| 0 <= w < q ==> !(!has_deref((#[trigger] row@[w]).0@) && dbits(row@[w].1)),
        decreases row.len() - q,
    {
        let hd = x_has_deref_from(&row[q].0, 0);
        let db = matches!(row[q].1, DK::O | DK::N | DK::Z | DK::I);
        proof { assert(row@[q as int].0@.skip(0) =~= row@[q as int].0@); }
        if !hd && db {
            proof { assert(xc_view(row@).contains((row@[q as int].0@, row@[q as int].1))); }
            return true;
        }
        q += 1;
    }
    proof {
        if exists|x: (Seq<DStep>, DK)| #[trigger] xc_view(row@).contains(x) && !has_deref(x.0) && dbits(x.1) {
            let x = choose|x: (Seq<DStep>, DK)| #[trigger] xc_view(row@).contains(x) && !has_deref(x.0) && dbits(x.1);
            let w = choose|w: int| 0 <= w < row@.len() && (#[trigger] row@[w]).0@ == x.0 && row@[w].1 == x.1;
        }
    }
    false
}

/// `dix`, exactly.
pub fn x_dix(c: &Vec<Vec<Vec<XPair>>>, i: usize, l: usize) -> (r: bool)
    ensures r == dix(dt_from(Seq::empty(), c@, Seq::empty(), Seq::empty()), i as nat, l as nat),
{
    let ghost dt = dt_from(Seq::empty(), c@, Seq::empty(), Seq::empty());
    if i < c.len() && l < c[i].len() {
        let r = x_row_ix(&c[i][l]);
        proof { assert(ctab(dt.c, i as nat, l as nat) == xc_view(c@[i as int]@[l as int]@)); }
        r
    } else {
        proof { assert(ctab(dt.c, i as nat, l as nat) == ISet::<(Seq<DStep>, DK)>::empty()); }
        false
    }
}

/// `dix` reads only the pair table.
pub proof fn lemma_dix_c(a: DTabs, b: DTabs, i: nat, l: nat)
    requires a.c == b.c,
    ensures dix(a, i, l) == dix(b, i, l),
{
}

pub open spec fn dtc(c: Seq<Vec<Vec<XPair>>>) -> DTabs { dt_from(Seq::empty(), c, Seq::empty(), Seq::empty()) }

/// `didx_ok`, exactly.
pub fn x_didx_ok(c: &Vec<Vec<Vec<XPair>>>, i: usize, ps: &Vec<ProjectionElem>) -> (r: bool)
    ensures r == didx_ok(dtc(c@), i as nat, ps@),
{
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), forall|q: int| 0 <= q < k && (#[trigger] ps@[q]) is Index ==> !dix(dtc(c@), i as nat, ps@[q]->Index_0 as nat),
        decreases ps.len() - k,
    {
        if let ProjectionElem::Index(l) = &ps[k] {
            if x_dix(c, i, *l) { return false; }
        }
        k += 1;
    }
    true
}

pub fn x_dop_iok(c: &Vec<Vec<Vec<XPair>>>, i: usize, o: &Operand) -> (r: bool)
    ensures r == dop_iok(dtc(c@), i as nat, *o),
{
    match o { Operand::Copy(p) | Operand::Move(p) => x_didx_ok(c, i, &p.projection), _ => true }
}

pub fn x_drv_iok(c: &Vec<Vec<Vec<XPair>>>, i: usize, rv: &Rvalue) -> (r: bool)
    ensures r ==> drv_iok(dtc(c@), i as nat, *rv),
{
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p) | Rvalue::Ref(_, _, p)
            | Rvalue::Reborrow(_, _, p) => x_didx_ok(c, i, &p.projection),
        Rvalue::Aggregate(ak, os) => {
            let mut k: usize = 0;
            while k < os.len()
                invariant k <= os@.len(), *rv == Rvalue::Aggregate(*ak, *os), forall|q: int| 0 <= q < k ==> dop_iok(dtc(c@), i as nat, #[trigger] os@[q]),
                decreases os.len() - k,
            {
                if !x_dop_iok(c, i, &os[k]) { return false; }
                k += 1;
            }
            true
        },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => x_dop_iok(c, i, x) && x_dop_iok(c, i, y),
        Rvalue::Cast(_, o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) | Rvalue::Use(o, _) => x_dop_iok(c, i, o),
        _ => true,
    }
}

/// Some fact of `v` is an own fact of the asked kinds (`dcown`'s body).
fn x_own_hit(v: &Vec<XFact>, zero: bool) -> (r: bool)
    ensures r == exists|w: int| 0 <= w < v@.len() && !has_deref((#[trigger] v@[w]).p@)
        && (if zero { v@[w].k == DK::Z || v@[w].k == DK::I } else { dbits(v@[w].k) }),
{
    let mut q: usize = 0;
    while q < v.len()
        invariant q <= v@.len(), forall|w: int| 0 <= w < q ==> !(!has_deref((#[trigger] v@[w]).p@)
            && (if zero { v@[w].k == DK::Z || v@[w].k == DK::I } else { dbits(v@[w].k) })),
        decreases v.len() - q,
    {
        let hd = x_has_deref_from(&v[q].p, 0);
        proof { assert(v@[q as int].p@.skip(0) =~= v@[q as int].p@); }
        let ok = if zero { matches!(v[q].k, DK::Z | DK::I) } else { matches!(v[q].k, DK::O | DK::N | DK::Z | DK::I) };
        if !hd && ok { return true; }
        q += 1;
    }
    false
}

/// `dcown` over the instances' view, exactly.
pub fn x_dcown(m: &MirCrate, tp: &TPol, b: &Body, ins: &Vec<XInst>, i: usize, o: &Operand, zero: bool, Ghost(dt): Ghost<DTabs>) -> (r: bool)
    requires xis_wf(ins@), dt.ins == xis_view(ins@),
    ensures r == dcown(*m, *tp, *b, dt, i as nat, *o, zero),
{
    let mut x: usize = 0;
    while x < ins.len()
        invariant x <= ins@.len(), xis_wf(ins@), dt.ins == xis_view(ins@),
            forall|x2: int, h: DF| 0 <= x2 < x && dt.ins[x2].j == i && #[trigger] dop(*m, *tp, *b, dt.ins[x2].f, i as nat, *o).contains(h)
                ==> !(!has_deref(h.p) && (if zero { h.k == DK::Z || h.k == DK::I } else { dbits(h.k) })),
        decreases ins.len() - x,
    {
        if ins[x].j == i {
            proof { assert(xi_wf(ins@[x as int])); }
            let v = x_dop(m, tp, b, &ins[x].f, o);
            if x_own_hit(&v, zero) {
                proof {
                    let w = choose|w: int| 0 <= w < v@.len() && !has_deref((#[trigger] v@[w]).p@)
                        && (if zero { v@[w].k == DK::Z || v@[w].k == DK::I } else { dbits(v@[w].k) });
                    assert(xs_view(v@).contains(xf_view(v@[w])));
                    assert(dt.ins[x as int].f == xt_view(ins@[x as int].f@));
                    assert(dop(*m, *tp, *b, dt.ins[x as int].f, i as nat, *o).contains(xf_view(v@[w])));
                }
                return true;
            }
            proof {
                assert(dt.ins[x as int].f == xt_view(ins@[x as int].f@));
                assert forall|h: DF| #[trigger] dop(*m, *tp, *b, dt.ins[x as int].f, i as nat, *o).contains(h)
                    implies !(!has_deref(h.p) && (if zero { h.k == DK::Z || h.k == DK::I } else { dbits(h.k) })) by {
                    assert(xs_view(v@).contains(h));
                    let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
                }
            }
        }
        x += 1;
    }
    false
}

} // verus!

verus! {

/// What the flow checks need of the tables: the instances' view and the pair table are the deep tables'.
pub open spec fn fl_req(dt: DTabs, ins: Seq<XInst>, c: Seq<Vec<Vec<XPair>>>) -> bool {
    xis_wf(ins) && dt.ins == xis_view(ins) && dt.c == cc_view(c)
}

pub fn x_dbin_ok(m: &MirCrate, tp: &TPol, b: &Body, ins: &Vec<XInst>, i: usize, op: &BinOp, x: &Operand, y: &Operand, Ghost(dt): Ghost<DTabs>) -> (r: bool)
    requires xis_wf(ins@), dt.ins == xis_view(ins@),
    ensures r == dbin_ok(*m, *tp, *b, dt, i as nat, *op, *x, *y),
{
    let dv = matches!(op, BinOp::Div | BinOp::Rem | BinOp::Unknown(_));
    let sh = matches!(op, BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked | BinOp::Offset);
    let ox = x_dcown(m, tp, b, ins, i, x, false, Ghost(dt));
    let oy = x_dcown(m, tp, b, ins, i, y, false, Ghost(dt));
    !(dv && (ox || oy)) && !(sh && oy)
}

pub fn x_dstmt_flow(m: &MirCrate, tp: &TPol, b: &Body, ins: &Vec<XInst>, c: &Vec<Vec<Vec<XPair>>>, i: usize, s: &Statement, Ghost(dt): Ghost<DTabs>) -> (r: bool)
    requires fl_req(dt, ins@, c@),
    ensures r ==> dstmt_flow_ok(*m, *tp, *b, dt, i as nat, *s),
{
    proof { lemma_dtc(dt, c@); }
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            if !x_didx_ok(c, i, &p.projection) || !x_drv_iok(c, i, rv) { return false; }
            match rv {
                Rvalue::BinaryOp(op, x, y) | Rvalue::CheckedBinaryOp(op, x, y) => x_dbin_ok(m, tp, b, ins, i, op, x, y, Ghost(dt)),
                Rvalue::Cast(k, o, ty) => !(crate::taint_flow::cast_vt_x(m, b, k, o, *ty) && x_dcown(m, tp, b, ins, i, o, false, Ghost(dt))),
                _ => true,
            }
        },
        StatementKind::SetDiscriminant { place, .. } => x_didx_ok(c, i, &place.projection),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => x_dop_iok(c, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(cn)) =>
            x_dop_iok(c, i, &cn.src) && x_dop_iok(c, i, &cn.dst) && x_dop_iok(c, i, &cn.count) && !x_dcown(m, tp, b, ins, i, &cn.count, false, Ghost(dt)),
        _ => true,
    }
}

/// The flow checks of the pair table read only `c`: `dtc` stands for the deep tables there.
pub proof fn lemma_dtc(dt: DTabs, c: Seq<Vec<Vec<XPair>>>)
    requires dt.c == cc_view(c),
    ensures forall|i: nat, ps: Seq<ProjectionElem>| #[trigger] didx_ok(dt, i, ps) == didx_ok(dtc(c), i, ps),
        forall|i: nat, o: Operand| #[trigger] dop_iok(dt, i, o) == dop_iok(dtc(c), i, o),
        forall|i: nat, rv: Rvalue| #[trigger] drv_iok(dt, i, rv) == drv_iok(dtc(c), i, rv),
{
    assert forall|i: nat, l: nat| #[trigger] dix(dt, i, l) == dix(dtc(c), i, l) by { lemma_dix_c(dt, dtc(c), i, l); }
    assert forall|i: nat, ps: Seq<ProjectionElem>| #[trigger] didx_ok(dt, i, ps) == didx_ok(dtc(c), i, ps) by {}
    assert forall|i: nat, o: Operand| #[trigger] dop_iok(dt, i, o) == dop_iok(dtc(c), i, o) by {}
    assert forall|i: nat, rv: Rvalue| #[trigger] drv_iok(dt, i, rv) == drv_iok(dtc(c), i, rv) by {
        match rv {
            Rvalue::Aggregate(_, os) => {
                assert forall|k: int| 0 <= k < os@.len() implies #[trigger] dop_iok(dt, i, os@[k]) == dop_iok(dtc(c), i, os@[k]) by {}
            },
            _ => {},
        }
    }
}

pub fn x_dterm_flow(m: &MirCrate, tp: &TPol, b: &Body, ins: &Vec<XInst>, c: &Vec<Vec<Vec<XPair>>>, i: usize, tk: &TerminatorKind, Ghost(dt): Ghost<DTabs>) -> (r: bool)
    requires fl_req(dt, ins@, c@),
    ensures r ==> dterm_flow_ok(*m, *tp, *b, dt, i as nat, *tk),
{
    proof { lemma_dtc(dt, c@); }
    match tk {
        TerminatorKind::SwitchInt { discr, targets } => {
            let zo = targets.branches.len() == 1 && targets.branches[0].0 == 0;
            x_dop_iok(c, i, discr) && !x_dcown(m, tp, b, ins, i, discr, zo, Ghost(dt))
        },
        TerminatorKind::Assert { cond, .. } => x_dop_iok(c, i, cond) && !x_dcown(m, tp, b, ins, i, cond, false, Ghost(dt)),
        TerminatorKind::Call { func, args, destination, .. } => {
            if !x_dop_iok(c, i, func) || !x_didx_ok(c, i, &destination.projection) { return false; }
            let mut k: usize = 0;
            while k < args.len()
                invariant k <= args@.len(), *tk == (TerminatorKind::Call { func: *func, args: *args, destination: *destination, target: tk->Call_target, unwind: tk->Call_unwind }),
                    forall|q: int| 0 <= q < k ==> dop_iok(dtc(c@), i as nat, #[trigger] args@[q]),
                decreases args.len() - k,
            {
                if !x_dop_iok(c, i, &args[k]) { return false; }
                k += 1;
            }
            true
        },
        TerminatorKind::Drop { place, .. } => x_didx_ok(c, i, &place.projection),
        _ => true,
    }
}

/// `dflow_ok` of fn `i` (body `b`, `opq` its `body_opq`), exactly; `(false, bb)` names the first block that breaks it.
pub fn x_dflow(m: &MirCrate, tp: &TPol, b: &Body, ins: &Vec<XInst>, c: &Vec<Vec<Vec<XPair>>>, i: usize, opq: bool, Ghost(dt): Ghost<DTabs>) -> (r: (bool, usize))
    requires fl_req(dt, ins@, c@), opq == body_opq(*b),
    ensures r.0 ==> dflow_ok(*m, *tp, dt, i as nat, *b),
{
    if opq { return (false, 0); }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), fl_req(dt, ins@, c@),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> dstmt_flow_ok(*m, *tp, *b, dt, i as nat, #[trigger] b.blocks@[x].statements@[k]),
            forall|x: int| 0 <= x < bb ==> dterm_flow_ok(*m, *tp, *b, dt, i as nat, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements, fl_req(dt, ins@, c@),
                forall|q: int| 0 <= q < k ==> dstmt_flow_ok(*m, *tp, *b, dt, i as nat, #[trigger] ss@[q]),
                forall|x: int, k2: int| 0 <= x < bb && 0 <= k2 < b.blocks@[x].statements@.len()
                    ==> dstmt_flow_ok(*m, *tp, *b, dt, i as nat, #[trigger] b.blocks@[x].statements@[k2]),
            decreases ss.len() - k,
        {
            if !x_dstmt_flow(m, tp, b, ins, c, i, &ss[k], Ghost(dt)) { return (false, bb); }
            k += 1;
        }
        if !x_dterm_flow(m, tp, b, ins, c, i, &b.blocks[bb].terminator.kind, Ghost(dt)) { return (false, bb); }
        bb += 1;
    }
    (true, 0)
}

} // verus!


verus! {

/// A dump's deep tables, when they settled: instances, concrete pairs, write tables.
pub type XDeep = Option<(Vec<XInst>, Vec<Vec<Vec<XPair>>>, Vec<bool>, Vec<bool>)>;

/// `dt` stands for the exec deep tables `dk` (nothing when they did not settle).
pub open spec fn dk_ok(dk: XDeep, dt: DTabs) -> bool {
    dk matches Some((ins, c, wr, wu)) ==> fl_req(dt, ins@, c@)
}

/// Instances per fn before widening (the prototype's `K`), and the rounds the fixpoint may take.
pub const DKMAX: usize = 16;
pub const DFUEL: usize = 4096;

/// `dflow_ok` of fn `i` on the deep tables `dk`, when they settled; `(false, bb)` names the first block that breaks it.
pub fn x_deep_ok(m: &MirCrate, tp: &TPol, b: &Body, dk: &XDeep, i: usize, opq: bool, Ghost(dt): Ghost<DTabs>) -> (r: (bool, usize))
    requires dk_ok(*dk, dt), opq == body_opq(*b),
    ensures r.0 ==> dflow_ok(*m, *tp, dt, i as nat, *b),
{
    proof { lemma_m_inert(ISet::empty()); }
    match dk {
        Some((ins, c, _, _)) => x_dflow(m, tp, b, ins, c, i, opq, Ghost(dt)),
        None => (false, 0),
    }
}

/// **No rule reads `M` as a value** (CTP9-R14 coverage). The flow test's value sinks (`dbits`: a decision's own bytes,
/// an index; `Z`/`I`: a switch on zero alone) and the channels that turn one kind into another (`dik`: a pun's tag, a
/// punned write, the sources entering a call) exclude it, so the sources a set of facts carries ignore its `M` facts.
pub proof fn lemma_m_inert(s: ISet<DF>)
    ensures !dbits(DK::M), !dik(DK::M), DK::M != DK::Z, DK::M != DK::I,
        dsrcs(s) == dsrcs(ISet::new(|h: DF| s.contains(h) && h.k != DK::M)),
{
    let s2 = ISet::new(|h: DF| s.contains(h) && h.k != DK::M);
    assert(dsrcs(s) =~= dsrcs(s2)) by {
        assert forall|l: DL| dsrcs(s).contains(l) implies dsrcs(s2).contains(l) by {
            let h = choose|h: DF| #[trigger] s.contains(h) && dik(h.k) && h.l == l;
            assert(s2.contains(h));
        }
        assert forall|l: DL| dsrcs(s2).contains(l) implies dsrcs(s).contains(l) by {
            let h = choose|h: DF| #[trigger] s2.contains(h) && dik(h.k) && h.l == l;
            assert(s.contains(h));
        }
    }
}

/// The fn tables of a dump, as `x_dtabs` takes them.
pub proof fn lemma_tabs_all(m: MirCrate, pol: crate::policy::Policy, tp: TPol, tabs: Seq<crate::taint_x::FnTab>, off: Seq<usize>, tl: nat)
    requires crate::taint_run::tabs_ok(m, pol, tp, tabs, off, tl),
    ensures crate::taint_dw::tabs_all(m, pol, tp, tabs),
{
    assert forall|j: int| 0 <= j < tabs.len() implies crate::taint_x::tab_ok(m, pol, tp, j as nat, #[trigger] tabs[j]) by {}
}

fn any_set(v: &Vec<bool>) -> bool {
    let mut k: usize = 0;
    while k < v.len()
        decreases v.len() - k,
    {
        if v[k] { return true; }
        k += 1;
    }
    false
}

/// Every dump's deep tables are closed and stand for the exec ones (opaque: the pipeline reads one dump's at a time).
#[verifier::opaque]
pub open spec fn deeps_ok(ms: Seq<MirCrate>, pol: crate::policy::Policy, tp: TPol, os: Seq<Vec<bool>>, dks: Seq<XDeep>, dts: Seq<DTabs>) -> bool {
    &&& dks.len() == ms.len() && dts.len() == ms.len() && os.len() == ms.len()
    &&& forall|x: int| 0 <= x < ms.len() ==> #[trigger] d_closed(ms[x], pol, tp, os[x]@, dts[x]) && dk_ok(dks[x], dts[x])
}

pub proof fn lemma_deeps(ms: Seq<MirCrate>, pol: crate::policy::Policy, tp: TPol, os: Seq<Vec<bool>>, dks: Seq<XDeep>, dts: Seq<DTabs>, x: int)
    requires deeps_ok(ms, pol, tp, os, dks, dts), 0 <= x < ms.len(),
    ensures dks.len() == ms.len(), dts.len() == ms.len(), d_closed(ms[x], pol, tp, os[x]@, dts[x]), dk_ok(dks[x], dts[x]),
{
    reveal(deeps_ok);
}

pub proof fn lemma_deeps_len(ms: Seq<MirCrate>, pol: crate::policy::Policy, tp: TPol, os: Seq<Vec<bool>>, dks: Seq<XDeep>, dts: Seq<DTabs>)
    requires deeps_ok(ms, pol, tp, os, dks, dts),
    ensures dks.len() == ms.len(), dts.len() == ms.len(),
{
    reveal(deeps_ok);
}

/// Every dump's deep tables, closed (`d_closed`); a dump whose fixpoint does not settle gets none (a `deep-unsettled`
/// line) and the full table stands for it (`lemma_d_top`), so its fns are allowed only as the shallow test allows them.
pub fn x_deep_all(ms: &Vec<MirCrate>, pol: &crate::policy::Policy, tp: &TPol, tbs: &Vec<Vec<crate::taint_x::FnTab>>, os: &Vec<Vec<bool>>,
    ts: &Vec<Vec<bool>>, hs: &Vec<Vec<bool>>, out: &mut Vec<u8>) -> (r: (Vec<XDeep>, Ghost<Seq<DTabs>>))
    requires tbs@.len() == ms@.len(), os@.len() == ms@.len(), ts@.len() == ms@.len(), hs@.len() == ms@.len(),
        forall|x: int| 0 <= x < ms@.len() ==> #[trigger] crate::taint_dw::tabs_all(ms@[x], *pol, *tp, tbs@[x]@),
    ensures deeps_ok(ms@, *pol, *tp, os@, r.0@, r.1@),
{
    let mut dks: Vec<XDeep> = Vec::new();
    let ghost mut dts: Seq<DTabs> = seq![];
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), dks@.len() == y, dts.len() == y, tbs@.len() == ms@.len(), os@.len() == ms@.len(),
            ts@.len() == ms@.len(), hs@.len() == ms@.len(),
            forall|x: int| 0 <= x < ms@.len() ==> #[trigger] crate::taint_dw::tabs_all(ms@[x], *pol, *tp, tbs@[x]@),
            forall|x: int| 0 <= x < y ==> #[trigger] d_closed(ms@[x], *pol, *tp, os@[x]@, dts[x]) && dk_ok(dks@[x], dts[x]),
        decreases ms.len() - y,
    {
        let m = &ms[y];
        let mut tm = crate::taint_kx::tym_new(m);
        proof { assert(crate::taint_dw::tabs_all(ms@[y as int], *pol, *tp, tbs@[y as int]@)); }
        // a dump the secret reaches nowhere needs no deep tables (the deep test is asked only of reached fns)
        let live = any_set(&ts[y]) || any_set(&hs[y]);
        let dk = if live { x_dtabs(m, pol, tp, &tbs[y], &os[y], DKMAX, DFUEL, &mut tm) } else { None };
        let ghost dt = match &dk { Some(x) => dt_from(x.0@, x.1@, x.2@, x.3@), None => dtop(*m) };
        proof {
            match &dk {
                Some(x) => { assert(d_closed(*m, *pol, *tp, os@[y as int]@, dt)); assert(xis_wf(x.0@)); assert(dk_ok(dk, dt)); },
                None => { lemma_d_top(*m, *pol, *tp, os@[y as int]@); },
            }
        }
        if live && dk.is_none() {
            crate::text::put(out, b"deep-unsettled ");
            crate::text::put_clean(out, m.crate_name.as_slice());
            crate::text::put(out, b"\n");
        }
        let ghost dks0 = dks@;
        proof { assert(d_closed(*m, *pol, *tp, os@[y as int]@, dt) && dk_ok(dk, dt)); }
        let ghost dts0 = dts;
        dks.push(dk);
        proof {
            dts = dts.push(dt);
            assert(dks@[y as int] == dk);
            assert forall|x: int| 0 <= x < y + 1 implies #[trigger] d_closed(ms@[x], *pol, *tp, os@[x]@, dts[x]) && dk_ok(dks@[x], dts[x]) by {
                if x < y {
                    assert(dts[x] == dts0[x]); assert(dks@[x] == dks0[x]);
                    assert(d_closed(ms@[x], *pol, *tp, os@[x]@, dts0[x]));
                    assert(dk_ok(dks0[x], dts0[x]));
                } else {
                    assert(dts[x] == dt); assert(dks@[x] == dk); assert(ms@[x] == *m);
                    assert(d_closed(ms@[x], *pol, *tp, os@[x]@, dt));
                    assert(dk_ok(dk, dt));
                }
            }
        }
        y += 1;
    }
    proof { reveal(deeps_ok); }
    (dks, Ghost(dts))
}

} // verus!
