//! What a call to another row leaves as its MIR result (docs/x86/design.md §8.3): `()`, or the value the callee's rax and rdx hold by its
//! result's shape, an int, a tuple, a struct or an enum (`tv_par::x_sv`). Refused: other zero-sized results and the result area.
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::{mode_of, rm_ok};
use crate::tv_layout::*;
use crate::tv_par::*;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::ret_rd;
use crate::tv_ret::RK;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::{abi::Layout, state::MState, tv_mem::*, tv_mx::at_ret, tv_run::unit0};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Val};
use ctmir::interp_val::CVal;
use vstd::prelude::*;

verus! {

/// The two result registers as `x_sv` reads them; `p1` is 0 when there is one.
pub open spec fn res_rd(at: RM, w0: u64, w1: u64) -> spec_fn(int) -> u8 { crate::abi_pass::value_rd(mode_of(at), w0, w1) }

/// The frame the callee returns, as far as its callers read it: the result that rax (`g0`) and rdx (`g2`) hold.
pub open spec fn res_ok(rk: RK, ns: Seq<Node>, cg: SF, g0: usize, g2: usize) -> bool {
    &&& cg.locals@.len() == 1 && g0 < ns.len() && g2 < ns.len()
    &&& if rk.at is Ignore { rk.unit && cg.locals@[0] == SV::C(CVal::Unit) } else {
        !(rk.at is Area) && forall|q: Rho, x: Val| #[trigger] holds(rk.sh, x, res_rd(rk.at, val(ns, q, g0), val(ns, q, g2)), 0) ==> x == sval(ns, q, cg.locals@[0])
    }
}

/// The result by the shape `s` in the registers `g0` and, for a pair, `g2`.
fn regs_sv(a: &mut Arena, at: RM, s: &Sh, g0: usize, g2: usize) -> (r: Option<SV>)
    requires old(a).wf(), old(a).has(g0), old(a).has(g2),
    ensures
        r matches Some(v) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && sv_in(final(a).ns@, v) && (at is One || at is Two)
            &&& forall|q: Rho, x: Val| #[trigger] holds(*s, x, res_rd(at, val(final(a).ns@, q, g0), val(final(a).ns@, q, g2)), 0) ==> x == sval(final(a).ns@, q, v)
        },
{
    let ghost a0 = *a;
    let (n0, off1, p1) = match at {
        RM::Two(n, o, _) => (n, o, g2),
        RM::One(n) => (n, n, konst(a, 0)),
        _ => return None,
    };
    if n0 > off1 || off1 > 8 { return None; }
    let ghost a1 = *a;
    let w = Wd::Reg { p0: g0, n0, off1, p1 };
    let v = match x_sv(a, s, w, 0) { Some(v) => v, None => return None };
    proof {
        lemma_ext(a0, a1);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, x: Val| #[trigger] holds(*s, x, res_rd(at, val(a.ns@, q, g0), val(a.ns@, q, g2)), 0) implies x == sval(a.ns@, q, v) by {
            assert(a1.has(p1));
            lemma_ext_val(a1, *a, q, p1);
            assert(wd_rd(a.ns@, q, w) == res_rd(at, val(a.ns@, q, g0), val(a.ns@, q, g2)));
        }
    }
    Some(v)
}

pub fn result(a: &mut Arena, rk: &RK, g0: usize, g2: usize) -> (r: Option<SF>)
    requires old(a).wf(), old(a).has(g0), old(a).has(g2),
    ensures r matches Some(cg) ==> final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, cg) && res_ok(*rk, final(a).ns@, cg, g0, g2),
{
    let v = if let RM::Ignore = rk.at {
        if !rk.unit { return None; }
        SV::C(CVal::Unit)
    } else {
        match regs_sv(a, rk.at, &rk.sh, g0, g2) { Some(v) => v, None => return None }
    };
    let ghost gv = v;
    let mut l: Vec<SV> = Vec::new();
    l.push(v);
    proof { assert(l@[0] == gv); }
    Some(SF { locals: l, slots: Vec::new() })
}

pub proof fn lemma_res(rk: RK, en: crate::tv_shape::Ends, gs: Seq<Rg>, ns: Seq<Node>, cg: SF, g0: usize, g2: usize, q: Rho, fr: Frame, y: Layout, s: MState, s2: MState)
    requires res_ok(rk, ns, cg, g0, g2), at_ret(rk, en, gs, fr, y, s, s2), unit0(rk, fr), val(ns, q, g0) == s2.gpr[0], val(ns, q, g2) == s2.gpr[2],
    ensures fr.locals.len() > 0, sframe(ns, q, cg).locals.len() > 0, sframe(ns, q, cg).locals[0] == fr.locals[0],
{
    hide(holds);
    assert(sframe(ns, q, cg).locals[0] == sval(ns, q, cg.locals@[0]));
    if !(rk.at is Ignore) { assert(ret_rd(rk.at, s2) == res_rd(rk.at, val(ns, q, g0), val(ns, q, g2))); }
}

} // verus!
