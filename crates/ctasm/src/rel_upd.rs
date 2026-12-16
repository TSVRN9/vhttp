//! CT-ASM NUM-A (widens NUM-R1's R1-1): the register self-update `add %z, %d` / `sub %z, %d` (64-bit, `z != d`)
//! rewrites the facts on `d` instead of killing them. `rel_alu::aff` gives `d = d_old + sz*z` (`sz = +-1`); when it
//! is an integer equation over the representatives (`rel_alu::ex`) and `z` is kept, `d_old = d - sz*z`, so a fact
//! `a*d_old + rest + c <= 0` becomes `a*d + rest - a*sz*z + c <= 0` (`rr`): `z`'s term (or an unused one) takes the
//! added coefficient. The facts rewritten include the state's own window facts (`rel_win::facts_w`). Soundness: `sound_rel_upd`.
use crate::isa::*;
use crate::rel::*;
use crate::rel_alu::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::keep_v;
use crate::rel_x::{eq_var, fact_wf_x};
#[cfg(verus_keep_ghost)]
use crate::rel_x::fact_wf;
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// `i` is `d = d_old + sz*z` over the representatives, `z` kept.
pub open spec fn rupd(i: Instr, a: AbsSt, b: AbsSt, d: Gpr) -> Option<Aff> {
    match aff(i) {
        Some(x) => if x.y == d && x.sy == 1 && x.c == 0 && (x.sz == 1 || x.sz == -1) && x.z != d && ex(a, b, d, x)
            && keep_v(a, b, kill_alu(i), Var::G(x.z)) { Some(x) } else { None },
        None => None,
    }
}

pub open spec fn on_z(t: Term, z: Gpr) -> bool { t.a != 0 && t.v == Var::G(z) }

/// The term that takes `z`'s added coefficient: the first on `z`, else the first unused one.
pub open spec fn zslot(g: Fact, z: Gpr) -> Option<nat> {
    if on_z(g.t0, z) { Some(0) } else if on_z(g.t1, z) { Some(1) } else if on_z(g.t2, z) { Some(2) }
    else if g.t0.a == 0 { Some(0) } else if g.t1.a == 0 { Some(1) } else if g.t2.a == 0 { Some(2) } else { None }
}

pub open spec fn tslot(g: Fact, s: nat) -> Term { if s == 0 { g.t0 } else if s == 1 { g.t1 } else { g.t2 } }

/// `t` (on `z`, or unused) with `k` added to `z`'s coefficient.
pub open spec fn addz(t: Term, z: Gpr, k: int) -> Term { Term { v: Var::G(z), a: (t.a + k) as i64 } }

/// `g` with `d`'s old value replaced by `d - sz*z`.
pub open spec fn rr(g: Fact, d: Gpr, x: Aff) -> Option<Fact> {
    if fact_wf(g) && one_on(g, d) && zslot(g, x.z) is Some && smi(tslot(g, zslot(g, x.z)->Some_0).a - ad(g, d) * x.sz) {
        let k = -ad(g, d) * x.sz;
        let s = zslot(g, x.z)->Some_0;
        Some(if s == 0 { Fact { t0: addz(g.t0, x.z, k), ..g } } else if s == 1 { Fact { t1: addz(g.t1, x.z, k), ..g } }
            else { Fact { t2: addz(g.t2, x.z, k), ..g } })
    } else {
        None
    }
}

pub open spec fn rr_ok(a: AbsSt, b: AbsSt, i: Instr, d: Gpr, x: Aff, g: Fact) -> bool {
    rr(g, d, x) is Some && rest_keep(a, b, kill_alu(i), g, d)
}

/// Over `a`'s facts and its window facts (`rel_win::facts_w`).
pub open spec fn rws_rx(a: AbsSt, b: AbsSt, i: Instr, d: Gpr, x: Aff) -> Seq<Fact> {
    crate::rel_win::facts_w(a).filter(|g: Fact| rr_ok(a, b, i, d, x, g)).map_values(|g: Fact| rr(g, d, x)->Some_0)
}

/// `a`'s facts on `d`, rewritten through the register self-update.
pub open spec fn rws_r(a: AbsSt, b: AbsSt, i: Instr, d: Gpr) -> Seq<Fact> {
    match rupd(i, a, b, d) {
        Some(x) => rws_rx(a, b, i, d, x),
        None => seq![],
    }
}

// ---- exec ----

pub fn rupd_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr) -> (r: Option<Aff>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == rupd(i, a@, b@, d),
{
    match aff_x(i) {
        Some(x) => {
            if crate::taint_ops::eq_gpr(x.y, d) && x.sy == 1 && x.c == 0 && (x.sz == 1 || x.sz == -1)
                && !crate::taint_ops::eq_gpr(x.z, d) && ex_x(a, b, d, x)
                && keep_v_x(a, b, wd_x(i), Var::G(x.z), Ghost(i)) {
                Some(x)
            } else {
                None
            }
        },
        None => None,
    }
}

fn on_z_x(t: Term, z: Gpr) -> (r: bool)
    ensures r == on_z(t, z),
{
    t.a != 0 && eq_var(t.v, Var::G(z))
}

fn zslot_x(g: Fact, z: Gpr) -> (r: Option<u8>)
    ensures r matches Some(s) ==> zslot(g, z) == Some(s as nat) && s <= 2, r is None ==> zslot(g, z) is None,
{
    if on_z_x(g.t0, z) { Some(0) } else if on_z_x(g.t1, z) { Some(1) } else if on_z_x(g.t2, z) { Some(2) }
    else if g.t0.a == 0 { Some(0) } else if g.t1.a == 0 { Some(1) } else if g.t2.a == 0 { Some(2) } else { None }
}

fn one_on_x(g: Fact, d: Gpr) -> (r: bool)
    ensures r == one_on(g, d),
{
    let (x, y, z) = (on_x(g.t0, d), on_x(g.t1, d), on_x(g.t2, d));
    (x && !y && !z) || (!x && y && !z) || (!x && !y && z)
}

pub fn rr_x(g: Fact, d: Gpr, x: Aff) -> (r: Option<Fact>)
    requires x.sz == 1 || x.sz == -1,
    ensures r == rr(g, d, x),
{
    if !(fact_wf_x(g) && one_on_x(g, d)) { return None; }
    let s = match zslot_x(g, x.z) { Some(s) => s, None => { return None; } };
    let a = if on_x(g.t0, d) { g.t0.a } else if on_x(g.t1, d) { g.t1.a } else { g.t2.a };
    let ts = if s == 0 { g.t0 } else if s == 1 { g.t1 } else { g.t2 };
    // |a|, |ts.a| <= 2^16 (fact_wf), sz = +-1
    let k: i64 = if x.sz == 1 { -a } else { a };
    proof { assert(k == -(a as int) * x.sz); }
    let na = ts.a + k;
    if na < -0x1_0000 || na > 0x1_0000 { return None; }
    let t = Term { v: Var::G(x.z), a: na };
    Some(if s == 0 { Fact { t0: t, ..g } } else if s == 1 { Fact { t1: t, ..g } } else { Fact { t2: t, ..g } })
}

/// `rws_rx`.
pub fn rws_r_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr, x: Aff) -> (r: Vec<Fact>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16, x.sz == 1 || x.sz == -1,
    ensures r@ == rws_rx(a@, b@, i, d, x),
{
    let kd = wd_x(i);
    let ghost p = |g: Fact| rr_ok(a@, b@, i, d, x, g);
    let ghost m = |g: Fact| rr(g, d, x)->Some_0;
    let fs = crate::rel_win::facts_w_x(a);
    let ghost fw = crate::rel_win::facts_w(a@);
    let mut out: Vec<Fact> = Vec::new();
    let mut j = 0;
    while j < fs.len()
        invariant
            j <= fs@.len(), fs@ == fw, a.gpr@.len() == 16, b.gpr@.len() == 16, kd == wd(i), x.sz == 1 || x.sz == -1,
            p == (|g: Fact| rr_ok(a@, b@, i, d, x, g)), m == (|g: Fact| rr(g, d, x)->Some_0),
            out@ == fw.take(j as int).filter(p).map_values(m),
        decreases fs.len() - j,
    {
        let g = fs[j];
        let ghost before = fw.take(j as int).filter(p);
        if let Some(h) = rr_x(g, d, x) {
            if (g.t0.a == 0 || on_x(g.t0, d) || keep_v_x(a, b, kd, g.t0.v, Ghost(i)))
                && (g.t1.a == 0 || on_x(g.t1, d) || keep_v_x(a, b, kd, g.t1.v, Ghost(i)))
                && (g.t2.a == 0 || on_x(g.t2, d) || keep_v_x(a, b, kd, g.t2.v, Ghost(i))) {
                proof { assert(before.push(g).map_values(m) =~= before.map_values(m).push(h)); }
                out.push(h);
            }
        }
        proof {
            reveal(Seq::filter);
            assert(fw.take(j as int + 1).drop_last() =~= fw.take(j as int));
            assert(fw.take(j as int + 1).last() == g);
        }
        j += 1;
    }
    proof { assert(fw.take(fs@.len() as int) =~= fw); }
    out
}

} // verus!
