//! **Aggregates on terms** (docs/x86/bytes.md §2, stage E3): `sem_eff_ev::ragg`, the value of a tuple, a closure, a struct, a variant, a union or an array
//! from its fields' chunks, with the tag that names the variant (`sem_eff_ty::set_tag`).
//!
//! Whether the bytes then hold the variant (a payload may have a niche's value) needs no check: where they do not, the program is undefined. `ef_rv::done` as there.
use crate::ef_callee::*;
use crate::ef_rv::{built, bytes_of, copied, int_ck};
#[cfg(verus_keep_ghost)]
use crate::ef_rv::done;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_term::*;
use ctmir::eval_tab::t_const_usize;
use ctmir::mir::{AggregateKind, MirCrate, Ty, TyConst};
#[cfg(verus_keep_ghost)]
use ctmir::sem::const_usize;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, enc, over, Er};
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{agg_of, build_arr, ragg, typed};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{arr_len, build, elem, fld_tys, set_tag, szal};
use ctmir::sem_eff_xt::{x_arr_len, x_elem, x_fld_tys, x_layout, x_offs_of, x_szal, x_tag_of, x_var_offs, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xv::x_agg_of;
use vstd::prelude::*;

verus! {

/// The fields have the types of variant `k` of `t`.
#[verifier::loop_isolation(false)]
fn all_typed(c: &Dump, t: Ty, k: usize, vs: &Vec<SV>) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|v: Vw, ns: Seq<Node>, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, ns, q, vs@, xs) ==> typed(*c.m, t, k as nat, xs),
{
    hide(cks_ok);
    let ts = match x_fld_tys(c, t, k) { Some(ts) => ts, None => return false };
    if ts.len() != vs.len() { return false; }
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] vs@[j]).ty == ts@[j],
        decreases vs.len() - i,
    {
        if vs[i].ty != ts[i] { return false; }
        i += 1;
    }
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, ns, q, vs@, xs) implies typed(*c.m, t, k as nat, xs) by {
            assert forall|j: int| 0 <= j < xs.len() implies (#[trigger] xs[j]).ty == ts@[j] by { assert(sv_ok(v, ns, q, vs@[j], xs[j])); }
        }
    }
    true
}

/// `n` bytes without a value.
fn unset(n: usize) -> (r: Vec<Ck>)
    ensures forall|ns: Seq<Node>| #[trigger] cks_in(ns, r@), forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, r@, blank(n as nat)),
{
    let mut z: Vec<Ck> = Vec::new();
    z.push(Ck { n, k: CK::Un });
    proof {
        assert(z@ =~= seq![Ck { n, k: CK::Un }]);
        assert forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, z@, blank(n as nat)) by { crate::ef_term::lemma_un(v, ns, q, n); }
    }
    z
}

/// The elements `vs` at the stride `z`: `build_arr`.
#[verifier::loop_isolation(false)]
fn row(a: &mut Arena, z: usize, vs: &Vec<SV>, n: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(y) ==> cks_in(final(a).ns@, y@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs)
            ==> (build_arr(z as nat, xs, n as nat, vs@.len()) matches Ok(bs) && cks_ok(v, final(a).ns@, q, y@, bs)),
{
    hide(cks_ok);
    hide(cks_in);
    let ghost a0 = *a;
    let mut y = unset(n);
    let mut k: usize = 0;
    let mut o: usize = 0;
    proof { assert(0 * z == 0) by (nonlinear_arith); }
    while k < vs.len()
        invariant
            k <= vs@.len(), o == k * z, o <= n, a.wf(), ext(a0, *a), cks_in(a.ns@, y@),
            forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) ==> (build_arr(z as nat, xs, n as nat, k as nat) matches Ok(bs) && bs.len() == n && cks_ok(v, a.ns@, q, y@, bs)),
        decreases vs.len() - k,
    {
        match bytes_of(&vs[k].cs) { Some(m) => if m != z || z > n - o { return None; }, None => return None }
        let ghost a1 = *a;
        proof {
            assert((k + 1) * z == k * z + z) by (nonlinear_arith);
            assert(cks_in(a0.ns@, vs@[k as int].cs@));
            lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), vs@[k as int].cs@, seq![]);
        }
        let w = match overlay(a, &y, o, &vs[k].cs, z) { Some(w) => w, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies
                (build_arr(z as nat, xs, n as nat, (k + 1) as nat) matches Ok(bs) && bs.len() == n && cks_ok(v, a.ns@, q, w@, bs)) by {
                let b0 = build_arr(z as nat, xs, n as nat, k as nat)->Ok_0;
                assert(sv_ok(v, a0.ns@, q, vs@[k as int], xs[k as int]));
                lemma_cks_ext(a0, a1, v, q, vs@[k as int].cs@, xs[k as int].bs);
                assert(cks_ok(v, a1.ns@, q, y@, b0));
                assert(cks_ok(v, a.ns@, q, w@, over(b0, o as nat, xs[k as int].bs)));
            }
        }
        y = w;
        o += z;
        k += 1;
    }
    Some(y)
}

/// **The tag of variant `k`** written into the chunks: `set_tag`.
pub fn tagged(a: &mut Arena, c: &Dump, t: Ty, k: usize, cs: Vec<Ck>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) ==> done(set_tag(*c.m, t, k as nat, bs), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(ctmir::sem_eff_ty::active);
    hide(ctmir::sem_eff_ty::tag_of);
    let ghost a0 = *a;
    let (off, n, x) = match x_tag_of(c, t, k) { Ok(Some(p)) => p, Ok(None) => return Some(cs), Err(_) => return None };
    if n > 8 || x > u64::MAX as u128 { return None; }
    let w = konst(a, x as u64);
    let ghost a1 = *a;
    let ck = int_ck(n, w);
    proof { lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), cs@, seq![]); }
    let r = overlay(a, &cs, off, &ck, n);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if let Some(z) = &r {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies done(set_tag(*c.m, t, k as nat, bs), v, a.ns@, q, z@) by {
                lemma_cks_ext(a0, a1, v, q, cs@, bs);
                let ss = enc(x as nat, n as nat, None);
                assert(val(a1.ns@, q, w) == x);
                assert(cks_ok(v, a1.ns@, q, ck@, ss));
                lemma_enc_bytes(x as u64, n as nat);
                assert(cks_ok(v, a.ns@, q, z@, over(bs, off as nat, ss)));
            }
        }
    }
    r
}

/// Fields of variant `k`, laid out: a tuple and a closure are variant 0 of themselves, without a tag.
fn fields_rv(a: &mut Arena, c: &Dump, ak: &AggregateKind, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@), ak is Tuple || ak is Closure || (ak is Adt && ak->Adt_4 is None),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) ==> done(ragg(*c.m, *ak, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(build);
    hide(set_tag);
    hide(typed);
    hide(agg_of);
    let ghost a0 = *a;
    let (n, l) = match (x_szal(c, dt), x_layout(c, dt)) { (Some((n, _)), Some(l)) => (n, l), _ => return None };
    let adt = matches!(ak, AggregateKind::Adt(..));
    let k = match ak { AggregateKind::Adt(_, k, _, _, _) => *k, _ => 0 };
    let os = match if adt { x_var_offs(l, k) } else { x_offs_of(&l.fields) } { Some(o) => o, None => return None };
    if os.len() != vs.len() || !all_typed(c, dt, k, vs) || !x_agg_of(c, ak, dt) { return None; }
    let z = match built(a, os, vs, n) { Some(z) => z, None => return None };
    let ghost (a1, z1) = (*a, z@);
    let r = if adt { tagged(a, c, dt, k, z) } else { Some(z) };
    proof {
        lemma_ext_trans(a0, a1, *a);
        if let Some(z) = &r {
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies done(ragg(*c.m, *ak, xs, dt), v, a.ns@, q, z@) by {
                let bs = build(os@, xs, n as nat, vs@.len())->Ok_0;
                assert(cks_ok(v, a1.ns@, q, z1, bs));
                assert(typed(*c.m, dt, k as nat, xs));
            }
        }
    }
    r
}

/// **An aggregate.**
pub fn agg_rv(a: &mut Arena, c: &Dump, ak: &AggregateKind, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) ==> done(ragg(*c.m, *ak, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(build_arr);
    hide(ragg);
    match ak {
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => fields_rv(a, c, ak, vs, dt),
        AggregateKind::Adt(_, _, _, _, None) => fields_rv(a, c, ak, vs, dt),
        AggregateKind::Adt(_, _, _, _, Some(i)) => one_of(a, c, ak, *i, vs, dt),
        AggregateKind::Array(_) => array_rv(a, c, ak, vs, dt),
        AggregateKind::RawPtr(_, _) => ptr_rv(a, c, ak, vs, dt),
        _ => None,
    }
}

/// The one field of a union.
fn one_of(a: &mut Arena, c: &Dump, ak: &AggregateKind, i: usize, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@), ak is Adt && ak->Adt_4 == Some(i),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) ==> done(ragg(*c.m, *ak, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    let ghost a0 = *a;
    if vs.len() != 1 || x_layout(c, dt).is_none() { return None; }
    let (n, m) = match (x_szal(c, dt), bytes_of(&vs[0].cs)) { (Some((n, _)), Some(m)) => (n, m), _ => return None };
    if m > n { return None; }
    match x_fld_tys(c, dt, 0) { Some(ts) => if i >= ts.len() || ts[i] != vs[0].ty { return None; }, None => return None }
    let u = unset(n);
    assert(cks_in(a0.ns@, vs@[0].cs@));
    let r = overlay(a, &u, 0, &vs[0].cs, m);
    proof {
        if let Some(z) = &r {
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies done(ragg(*c.m, *ak, xs, dt), v, a.ns@, q, z@) by {
                assert(sv_ok(v, a0.ns@, q, vs@[0], xs[0]));
                assert(cks_ok(v, a0.ns@, q, u@, blank(n as nat)));
                assert(cks_ok(v, a.ns@, q, z@, over(blank(n as nat), 0, xs[0].bs)));
            }
        }
    }
    r
}

/// An array.
#[verifier::loop_isolation(false)]
fn array_rv(a: &mut Arena, c: &Dump, ak: &AggregateKind, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@), ak is Array,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) ==> done(ragg(*c.m, *ak, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(build_arr);
    let ghost a0 = *a;
    if x_layout(c, dt).is_none() { return None; }
    let (n, e, z, q) = match (x_szal(c, dt), x_elem(c, dt), x_arr_len(c, dt)) { (Some((n, _)), Some((e, z)), Some(q)) => (n, e, z, q), _ => return None };
    if q != vs.len() as u64 { return None; }
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] vs@[j]).ty == e,
        decreases vs.len() - i,
    {
        if vs[i].ty != e { return None; }
        i += 1;
    }
    let r = row(a, z, vs, n);
    proof {
        if let Some(y) = &r {
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies done(ragg(*c.m, *ak, xs, dt), v, a.ns@, q, y@) by {
                assert forall|j: int| 0 <= j < xs.len() implies (#[trigger] xs[j]).ty == e by { assert(sv_ok(v, a0.ns@, q, vs@[j], xs[j])); }
            }
        }
    }
    r
}

/// `n` bytes of copies of `bs`.
pub open spec fn times(bs: Seq<AB>, n: nat) -> Seq<AB> { Seq::new(n, |i: int| bs[i % bs.len() as int]) }

/// `[x; k]` of the value `x`: `sem_eff_ev::rval`.
pub open spec fn repeat_of(m: MirCrate, v: EV, k: TyConst, dt: Ty) -> Result<Seq<AB>, Er> {
    match (arr_len(m, dt), elem(m, dt), szal(m, dt)) {
        (Some(c), Some((x, z)), Some((n, _))) => if v.ty == x && v.bs.len() == z && n == c * z && const_usize(m, k.id) == Some(c as u64) && c <= ctmir::sem::USZ { Ok(times(v.bs, n)) } else { Err(Er::Unsup) },
        _ => Err(Er::Unsup),
    }
}

/// One copy more.
proof fn lemma_times(v: Vw, ns: Seq<Node>, q: Rho, ys: Seq<Ck>, cs: Seq<Ck>, bs: Seq<AB>, j: nat)
    requires cks_ok(v, ns, q, ys, times(bs, j * bs.len())), cks_ok(v, ns, q, cs, bs),
    ensures cks_ok(v, ns, q, ys + cs, times(bs, (j + 1) * bs.len())),
{
    let (z, k) = (bs.len() as int, (j * bs.len()) as int);
    assert((j + 1) * z == k + z && 0 <= k) by (nonlinear_arith) requires k == j * z, z >= 0;
    let all = times(bs, (j + 1) * bs.len());
    assert(all.take(k) =~= times(bs, k as nat));
    assert(all.skip(k) =~= bs) by {
        assert forall|i: int| 0 <= i < z implies all.skip(k)[i] == bs[i] by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(k + i, z, j as int, i);
        }
    }
    lemma_cks_cat(v, ns, q, ys, cs, all, k);
}

/// An array of equal elements. A big one is a list as long: at most 2^16 chunks. One without a value is a single chunk.
#[verifier::loop_isolation(false)]
pub fn repeat_rv(a: &Arena, c: &Dump, x: &SV, k: &TyConst, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires a.wf(), cx_ok(*c), cks_in(a.ns@, x.cs@),
    ensures r matches Some(z) ==> cks_in(a.ns@, z@) && forall|v: Vw, q: Rho, e: EV| #[trigger] sv_ok(v, a.ns@, q, *x, e) ==> done(repeat_of(*c.m, e, *k, dt), v, a.ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    let (n, e, z, m) = match (x_szal(c, dt), x_elem(c, dt), x_arr_len(c, dt)) { (Some((n, _)), Some((e, z)), Some(m)) => (n, e, z, m), _ => return None };
    match t_const_usize(c.m, &c.tb, k.id) { Some(w) => if w != m { return None; }, None => return None }
    match bytes_of(&x.cs) { Some(b) => if b != z { return None; }, None => return None }
    let l = x.cs.len();
    proof { assert(m * x.cs@.len() <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires m <= 0xffff_ffff_ffff_ffff, x.cs@.len() == l, l <= 0xffff_ffff_ffff_ffff; }
    proof { assert(m * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires m <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
    if x.ty != e || n as u128 != m as u128 * z as u128 { return None; }
    if x.cs.len() == 1 && matches!(x.cs[0].k, CK::Un) && z > 0 {
        let u = unset(n);
        proof {
            assert forall|v: Vw, q: Rho, e: EV| #[trigger] sv_ok(v, a.ns@, q, *x, e) implies done(repeat_of(*c.m, e, *k, dt), v, a.ns@, q, u@) by {
                assert(e.bs.take(z as int) =~= e.bs);
                assert(e.bs =~= blank(z as nat)) by { reveal_with_fuel(cks_ok, 2); }
                assert(times(e.bs, n as nat) =~= blank(n as nat)) by { assert forall|i: int| 0 <= i < n implies times(e.bs, n as nat)[i] == blank(n as nat)[i] by { vstd::arithmetic::div_mod::lemma_mod_bound(i, z as int); } }
            }
        }
        return Some(u);
    }
    if m > 0x1_0000 || l > 0x1_0000 || m as u128 * l as u128 > 0x1_0000 { return None; }
    let mut y: Vec<Ck> = Vec::new();
    let mut j: u64 = 0;
    proof {
        assert(0 * z == 0) by (nonlinear_arith);
        assert(cks_in(a.ns@, y@)) by { reveal(cks_in); }
        assert forall|v: Vw, q: Rho, e: EV| #[trigger] sv_ok(v, a.ns@, q, *x, e) implies cks_ok(v, a.ns@, q, y@, times(e.bs, (0 * e.bs.len()) as nat)) by { reveal(cks_ok); }
    }
    while j < m
        invariant j <= m, cks_in(a.ns@, y@), forall|v: Vw, q: Rho, e: EV| #[trigger] sv_ok(v, a.ns@, q, *x, e) ==> cks_ok(v, a.ns@, q, y@, times(e.bs, (j * e.bs.len()) as nat)),
        decreases m - j,
    {
        let mut w = copied(&x.cs);
        let ghost y0 = y@;
        y.append(&mut w);
        proof {
            assert(y@ =~= y0 + x.cs@);
            assert(cks_in(a.ns@, y@)) by { reveal(cks_in); }
            assert forall|v: Vw, q: Rho, e: EV| #[trigger] sv_ok(v, a.ns@, q, *x, e) implies cks_ok(v, a.ns@, q, y@, times(e.bs, ((j + 1) * e.bs.len()) as nat)) by { lemma_times(v, a.ns@, q, y0, x.cs@, e.bs, j as nat); }
        }
        j += 1;
    }
    Some(y)
}

/// A raw pointer from an address and its metadata.
fn ptr_rv(a: &mut Arena, c: &Dump, ak: &AggregateKind, vs: &Vec<SV>, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@), ak is RawPtr,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs) ==> done(ragg(*c.m, *ak, xs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    let ghost a0 = *a;
    if vs.len() != 2 || x_layout(c, dt).is_none() { return None; }
    let (n, i, j) = match (x_szal(c, dt), bytes_of(&vs[0].cs), bytes_of(&vs[1].cs)) { (Some((n, _)), Some(i), Some(j)) => (n, i, j), _ => return None };
    if i != 8 || n < 8 || j != n - 8 { return None; }
    let mut z = vs[0].cs.clone();
    let mut y = vs[1].cs.clone();
    let ghost (p, d) = (vs@[0].cs@, vs@[1].cs@);
    assert(z@ =~= p && y@ =~= d);
    z.append(&mut y);
    proof {
        assert(z@ =~= p + d);
        assert(cks_in(a0.ns@, vs@[0].cs@) && cks_in(a0.ns@, vs@[1].cs@));
        assert forall|k: int| 0 <= k < z@.len() implies ck_in(a0.ns@, #[trigger] z@[k]) by { if k < p.len() { assert(z@[k] == p[k]); } else { assert(z@[k] == d[k - p.len()]); } }
        assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies done(ragg(*c.m, *ak, xs, dt), v, a.ns@, q, z@) by {
            assert(sv_ok(v, a0.ns@, q, vs@[0], xs[0]) && sv_ok(v, a0.ns@, q, vs@[1], xs[1]));
            let bs = xs[0].bs + xs[1].bs;
            assert(bs.take(8) =~= xs[0].bs && bs.skip(8) =~= xs[1].bs);
            lemma_cks_cat(v, a0.ns@, q, p, d, bs, 8);
        }
    }
    Some(z)
}

} // verus!
