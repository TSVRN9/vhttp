//! What a call to another row leaves as its MIR result (docs/x86/design.md §8.5): `()`, the value the callee's rax and rdx hold by its result's
//! shape, or the value it stored in the result area its caller gave it, read out of the words of `tv_wrote`. Refused: other zero-sized results.
use crate::tv_area::Pl;
use crate::tv_callee::*;
use crate::tv_cut::*;
use crate::tv_fits::fits_x;
#[cfg(verus_keep_ghost)]
use crate::tv_fits::{agree, lemma_fits};
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_mode::RM;
use crate::tv_mx::*;
#[cfg(verus_keep_ghost)]
use crate::tv_par::{wd_in, wd_rd};
use crate::tv_par::{x_sv, Wd};
use crate::tv_run::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_wrote::*;
#[cfg(verus_keep_ghost)]
use crate::{abi::Layout, abi_pass::value_rd, abi_val::mem_rd, state::MState, tv_mode::mode_of};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Val};
use ctmir::interp_val::CVal;
use vstd::prelude::*;

verus! {

/// The bytes of the result in the terms `g0` and `g2` of rax and rdx.
pub open spec fn res_rd(at: RM, ns: Seq<Node>, q: Rho, g0: usize, g2: usize) -> spec_fn(int) -> u8 { value_rd(mode_of(at), val(ns, q, g0), val(ns, q, g2)) }

/// The frame the callee returns, as far as its callers read it: its one local is the result, the value rax and rdx (`g0`, `g2`) hold by the
/// shape, or the result area, whose bytes are `ar`.
pub open spec fn res_ok(rk: RK, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, ar: Wd) -> bool {
    &&& cg.locals@.len() == 1 && g0 < ns.len() && g2 < ns.len()
    &&& match rk.at {
        RM::Ignore => rk.unit && cg.locals@[0] == SV::C(CVal::Unit),
        RM::Area => ar matches Wd::Vars { z, .. } && forall|q: Rho, x: Val, rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, x, rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int) ==> x == sval(ns, q, cg.locals@[0]),
        _ => forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, ns, q, g0, g2), 0) ==> x == sval(ns, q, cg.locals@[0]),
    }
}

pub proof fn lemma_res_ext(rk: RK, a: Arena, b: Arena, cg: SF, g0: usize, g2: usize, ar: Wd)
    requires res_ok(rk, a.ns@, cg, g0, g2, ar), ext(a, b), sf_in(a.ns@, cg), wd_in(a.ns@, ar),
    ensures res_ok(rk, b.ns@, cg, g0, g2, ar),
{
    let v = cg.locals@[0];
    assert(sv_in(a.ns@, v));
    match rk.at {
        RM::Ignore => {},
        RM::Area => {
            let z = ar->Vars_z;
            assert forall|q: Rho, x: Val, rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, x, rd, 0) && #[trigger] agree(rd, wd_rd(b.ns@, q, ar), z as int) implies x == sval(b.ns@, q, v) by {
                assert(wd_rd(b.ns@, q, ar) == wd_rd(a.ns@, q, ar));
                lemma_sval_ext(a, b, q, v);
            }
        },
        _ => {
            assert forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, b.ns@, q, g0, g2), 0) implies x == sval(b.ns@, q, v) by {
                lemma_ext_val(a, b, q, g0);
                lemma_ext_val(a, b, q, g2);
                lemma_sval_ext(a, b, q, v);
                assert(res_rd(rk.at, b.ns@, q, g0, g2) == res_rd(rk.at, a.ns@, q, g0, g2));
            }
        },
    }
}

pub fn result(a: &mut Arena, rk: &RK, g0: usize, g2: usize, ar: Wd) -> (r: Option<SF>)
    requires old(a).wf(), old(a).has(g0), old(a).has(g2), wd_in(old(a).ns@, ar),
    ensures r matches Some(cg) ==> final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, cg) && res_ok(*rk, final(a).ns@, cg, g0, g2, ar),
{
    let ghost a0 = *a;
    let mut l: Vec<SV> = Vec::new();
    match rk.at {
        RM::Ignore => if !rk.unit { return None; } else { l.push(SV::C(CVal::Unit)); },
        RM::Area => {
            let z = match ar { Wd::Vars { z, .. } => z, _ => return None };
            if !fits_x(&rk.sh, 0, z) { return None; }
            let v = match x_sv(a, &rk.sh, ar, 0) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho, x: Val, rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, x, rd, 0) && #[trigger] agree(rd, wd_rd(a.ns@, q, ar), z as int) implies x == sval(a.ns@, q, v) by {
                    lemma_fits(rk.sh, x, rd, wd_rd(a.ns@, q, ar), 0, z as int);
                }
            }
            l.push(v);
        },
        RM::One(n) => {
            if n > 8 { return None; }
            let z = konst(a, 0);
            let ghost a1 = *a;
            let w = Wd::Reg { p0: g0, n0: n, off1: n, p1: z };
            let v = match x_sv(a, &rk.sh, w, 0) { Some(v) => v, None => return None };
            proof {
                lemma_ext(a0, a1);
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, a.ns@, q, g0, g2), 0) implies x == sval(a.ns@, q, v) by {
                    lemma_ext_val(a1, *a, q, z);
                    assert(wd_rd(a.ns@, q, w) == res_rd(rk.at, a.ns@, q, g0, g2));
                }
            }
            l.push(v);
        },
        RM::Two(n, o, _) => {
            if n > o || o > 8 { return None; }
            let w = Wd::Reg { p0: g0, n0: n, off1: o, p1: g2 };
            let v = match x_sv(a, &rk.sh, w, 0) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, a.ns@, q, g0, g2), 0) implies x == sval(a.ns@, q, v) by {
                    assert(wd_rd(a.ns@, q, w) == res_rd(rk.at, a.ns@, q, g0, g2));
                }
            }
            l.push(v);
        },
    }
    proof { lemma_ext(a0, *a); }
    Some(SF { locals: l, slots: Vec::new() })
}

/// The result area's region, and its bytes as variables from `v` on; what the region's address is at the CALL.
pub open spec fn area_ok(rk: RK, gs: Seq<Rg>, ps: Seq<Pl>, v: int, g: Seq<usize>, ar: Wd, r0: Option<usize>) -> bool {
    match rk.at {
        RM::Area => exists|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == rk.slots && gs[k].p < g.len() && r0 == Some(g[gs[k].p as int])
            && (ar matches Wd::Vars { v: u, z } && u == vbase(gs, ps, v, k) && z == pz(ps[k])),
        _ => r0 is None,
    }
}

pub fn area_x(rk: &RK, gs: &Vec<Rg>, ps: &Vec<Pl>, v: usize, g: &Vec<usize>, Ghost(ns): Ghost<Seq<Node>>) -> (r: Option<(Wd, Option<usize>)>)
    requires ps@.len() == gs@.len(), vbase(gs@, ps@, v as int, gs@.len() as int) <= usize::MAX, forall|i: int| 0 <= i < g@.len() ==> #[trigger] g@[i] < ns.len(),
    ensures r matches Some((ar, r0)) ==> area_ok(*rk, gs@, ps@, v as int, g@, ar, r0) && wd_in(ns, ar) && (r0 matches Some(t) ==> t < ns.len()),
{
    match rk.at { RM::Area => {}, _ => return Some((Wd::Vars { v: 0, z: 0 }, None)) }
    let mut u = v;
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), ps@.len() == gs@.len(), rk.at is Area, u == vbase(gs@, ps@, v as int, k as int), forall|i: int| 0 <= i < g@.len() ==> #[trigger] g@[i] < ns.len(),
        decreases gs@.len() - k,
    {
        let z = match ps[k].z { Some(z) => if z <= AREA { z as usize } else { return None }, None => 0 };
        if u > usize::MAX - 0x1000 { return None; }
        if gs[k].x && gs[k].arg == rk.slots {
            if gs[k].p >= g.len() { return None; }
            let ar = Wd::Vars { v: u, z };
            let r0 = Some(g[gs[k].p]);
            proof { assert(gs@[k as int].x); assert(area_ok(*rk, gs@, ps@, v as int, g@, ar, r0)); }
            return Some((ar, r0));
        }
        if gs[k].x { u = u + (z + 7) / 8; }
        k += 1;
    }
    None
}

/// rax is the area's address, and the area's bytes are the variables'.
pub proof fn lemma_area(sg: Sig, x: Site, v: int, m: MS, ar: Wd, r0: Option<usize>, ns: Seq<Node>, q: Rho, fr: Frame, lay: Layout, s: MState, s2: MState)
    requires
        area_ok(sg.rk, sg.gs@, x.ps@, v, m.g@, ar, r0), args_ok(sg.gs@), at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2),
        all_words(sg.gs@, x.ps@, v, q, s, s2.mem, sg.gs@.len() as int), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> s.gpr[i] == val(ns, q, #[trigger] m.g@[i]),
    ensures
        r0 matches Some(t) ==> val(ns, q, t) == s2.gpr[0],
        sg.rk.at is Area ==> (ar matches Wd::Vars { z, .. } && exists|rd: spec_fn(int) -> u8| #[trigger] holds(sg.rk.sh, fr.locals[0], rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int)),
{
    if sg.rk.at is Area {
        let (gs, i) = (sg.gs@, sg.rk.slots as int);
        let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == sg.rk.slots && gs[k].p < m.g@.len() && r0 == Some(m.g@[gs[k].p as int])
            && (ar matches Wd::Vars { v: u, z } && u == vbase(gs, x.ps@, v, k) && z == pz(x.ps@[k]));
        let j = choose|j: int| 0 <= j < gs.len() && (#[trigger] gs[j]).arg == i;
        assert(gs[k].arg == i && gs[j].arg == i && gs[j].p == gs[k].p);
        let y = lay_of(sg, lay, s, x.off, x.ra);
        assert(y.ptrs[i] == words_of(gs, s, i));
        let p = s.gpr[gs[k].p as int];
        assert(y.ptrs[i][0] == p);
        assert(words_are(q, vbase(gs, x.ps@, v, k), p as int, pz(x.ps@[k]), s2.mem));
        let rd = mem_rd(s2.mem, p as int);
        assert(agree(rd, wd_rd(ns, q, ar), ar->Vars_z as int));
        assert(holds(sg.rk.sh, fr.locals[0], rd, 0));
    }
}

pub proof fn lemma_res(rk: RK, en: crate::tv_shape::Ends, gs: Seq<Rg>, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, ar: Wd, q: Rho, fr: Frame, y: Layout, s: MState, s2: MState)
    requires
        res_ok(rk, ns, cg, g0, g2, ar), at_ret(rk, en, gs, fr, y, s, s2), unit0(rk, fr), val(ns, q, g0) == s2.gpr[0], val(ns, q, g2) == s2.gpr[2],
        rk.at is Area ==> (ar matches Wd::Vars { z, .. } && exists|rd: spec_fn(int) -> u8| #[trigger] holds(rk.sh, fr.locals[0], rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), z as int)),
    ensures fr.locals.len() > 0, sframe(ns, q, cg).locals.len() > 0, sframe(ns, q, cg).locals[0] == fr.locals[0],
{
    assert(sframe(ns, q, cg).locals[0] == sval(ns, q, cg.locals@[0]));
    if !(rk.at is Ignore) && !(rk.at is Area) { assert(holds(rk.sh, fr.locals[0], res_rd(rk.at, ns, q, g0, g2), 0)); }
}

} // verus!
