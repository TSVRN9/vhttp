//! **The check of a certificate, by running code**: leaves, calls, the ends of blocks, instances, and the whole. `x_cert` is `true` only
//! for a certificate that `cert_ok` takes.
use crate::eval_tab::*;
#[cfg(verus_keep_ghost)]
use crate::leak_cp::*;
use crate::leak_ct::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
use crate::sem_eff_okx::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xt::x_tag_at;
use vstd::prelude::*;

use crate::leak_ca::*;
use crate::leak_xa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

use crate::leak_xb::*;
use crate::leak_xc::*;
use crate::leak_cc::*;
#[cfg(verus_keep_ghost)]
use crate::leak_term::item_of;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
use crate::sem_eff_ok::Wit;
#[cfg(verus_keep_ghost)]
use crate::leak_go::{loaded, theorem_secrets};
#[cfg(verus_keep_ghost)]
use crate::leak_ni::*;
#[cfg(verus_keep_ghost)]
use crate::leak_sys::ef;
#[cfg(verus_keep_ghost)]
use crate::sem_eff::EEnv;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{on, rb};
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, inst_idx};
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;


verus! {

/// The fns a list marks.
pub open spec fn marks(v: Seq<bool>) -> Set<nat> { Set::<nat>::range(0, v.len()).filter(|j: nat| on(v, j)) }

pub fn x_marked(v: &Vec<bool>, j: usize) -> (b: bool) ensures b == marks(v@).contains(j as nat) {
    broadcast use {vstd::set_lib::group_set_lib_default, vstd::set::group_set_lemmas};
    proof { <nat as vstd::set_lib::FiniteRange>::range_properties(0, v@.len()); }
    x_on(v, j)
}

// ------------------------------------------------------------------ leaves

pub fn x_nosn(ks: &Vec<Cv>) -> (b: bool) ensures b == nosn(vw(ks@)) {
    for i in 0..ks.len()
        invariant forall|j: int| 0 <= j < i ==> nos(#[trigger] vw(ks@)[j]),
    {
        assert(vw(ks@)[i as int] == ks@[i as int]@);
        if !x_nos(&ks[i]) { return false; }
    }
    true
}

pub fn x_pubn(ks: &Vec<Cv>) -> (b: bool) ensures b == pubn(vw(ks@)) {
    for i in 0..ks.len()
        invariant forall|j: int| 0 <= j < i ==> pubw(#[trigger] vw(ks@)[j]),
    {
        assert(vw(ks@)[i as int] == ks@[i as int]@);
        if !x_pubw(&ks[i]) { return false; }
    }
    true
}

fn x_rpub(c: &Cert, d: &Pd) -> (b: bool) ensures b ==> rpub(*c, *d) {
    if d.reg >= c.regs.len() { return false; }
    let r = &c.regs[d.reg];
    for i in 0..r.cells.len()
        invariant *r == reg_of(*c, d.reg as nat), forall|j: int| 0 <= j < i && #[trigger] reach(*r, *d, j) ==> !(r.cells@[j] is S),
    {
        if (r.rep || d.lo <= i) && matches!(r.cells[i], Cell::S) { return false; }
    }
    true
}

fn x_rsec(c: &Cert, d: &Pd) -> (b: bool) ensures b ==> rsec(*c, *d) {
    if d.reg >= c.regs.len() { return false; }
    let r = &c.regs[d.reg];
    for i in 0..r.cells.len()
        invariant *r == reg_of(*c, d.reg as nat), forall|j: int| 0 <= j < i && #[trigger] reach(*r, *d, j) ==> r.cells@[j] is S,
    {
        if (r.rep || d.lo <= i) && !matches!(r.cells[i], Cell::S) { return false; }
    }
    true
}

fn x_rnum(c: &Cert, d: &Pd) -> (b: bool) ensures b ==> rnum(*c, *d) { d.reg < c.regs.len() && x_nok(&c.regs[d.reg].cells) }

pub open spec fn oon(r: Option<u64>) -> Option<nat> { match r { Some(n) => Some(n as nat), None => None } }

/// `kval`; the outer `None`: too large to say.
fn x_kval(l: &Cv) -> (r: Option<Option<u64>>)
    ensures r matches Some(k) ==> kval(l@) == oon(k),
{
    let mut i = l.len();
    let mut v: Option<u64> = Some(0);
    proof { assert(l@.skip(l@.len() as int).len() == 0); }
    while i > 0
        invariant i <= l@.len(), kval(l@.skip(i as int)) == oon(v),
        decreases i,
    {
        i -= 1;
        proof { assert(l@.skip(i as int).drop_first() =~= l@.skip(i + 1)); assert(l@.skip(i as int)[0] == l@[i as int]); }
        v = match (&l[i], v) {
            (Cell::K(x), Some(r)) => { if r >= 0x80_0000_0000_0000 { return None; } Some(*x as u64 + 256 * r) },
            _ => None,
        };
    }
    proof { assert(l@.skip(0) =~= l@); }
    Some(v)
}

fn x_asys(c: &Cert, hot: bool, ks: &Vec<Cv>) -> (b: bool) ensures b ==> asys(*c, hot, vw(ks@)) {
    if ks.len() != 7 || !x_nosn(ks) { return false; }
    let nr = match x_kval(&ks[0]) { Some(k) => k, None => { return false; } };
    let mut ds: Vec<Pd> = Vec::new();
    for i in 0..7
        invariant ks@.len() == 7, ds@.len() == i, forall|j: int| 0 <= j < i ==> aptr(#[trigger] vw(ks@)[j]) == Some(ds@[j]),
    {
        assert(vw(ks@)[i as int] == ks@[i as int]@);
        match x_aptr(&ks[i]) { Some(d) => { ds.push(d); }, None => { return false; } }
    }
    assert(vw(ks@)[0] == ks@[0]@ && aptr(vw(ks@)[1]) == Some(ds@[1]) && aptr(vw(ks@)[2]) == Some(ds@[2]));
    if matches!(nr, Some(0) | Some(318)) {
        let d = if matches!(nr, Some(0)) { &ds[2] } else { &ds[1] };
        return x_rnum(c, d) && (!hot || x_rsec(c, d));
    }
    if hot && nr.is_none() { return false; }
    for i in 1..7
        invariant ds@.len() == 7, forall|j: int| 0 <= j < 7 ==> aptr(#[trigger] vw(ks@)[j]) == Some(ds@[j]), forall|j: int| 1 <= j < i ==> rpub(*c, aptr(#[trigger] vw(ks@)[j])->Some_0) && rnum(*c, aptr(vw(ks@)[j])->Some_0),
    {
        if !x_rpub(c, &ds[i]) || !x_rnum(c, &ds[i]) { return false; }
    }
    true
}

fn x_newp(g: usize) -> (v: Cv) ensures v@ == newp(g) { x_pw(x_at0(g)) }

fn x_heapr(c: &Cert, g: usize) -> (b: bool) ensures b ==> heapr(*c, g) { g < c.regs.len() && c.regs[g].rep && x_nok(&c.regs[g].cells) }

fn when(b: bool, v: Cv) -> (r: Option<Cv>) ensures r == (if b { Some(v) } else { None }) { if b { Some(v) } else { None } }

fn x_aleaf0(c: &Cert, hot: bool, l: &Leaf, ks: &Vec<Cv>, n: usize, g: usize) -> (o: Option<Cv>)
    requires ks@.len() == nargs_of(*l),
    ensures o matches Some(v) ==> aleaf0(*c, hot, *l, vw(ks@), n as nat, g) == Some(v@),
{
    let p = x_nosn(ks);
    let ghost k = vw(ks@);
    match l {
        Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz => Some(x_num(n, p)),
        Leaf::Known => Some(x_num(n, true)),
        Leaf::ExactDiv | Leaf::Exit => when(p, x_num(n, true)),
        Leaf::Cmp => {
            assert(k[0] == ks@[0]@ && k[1] == ks@[1]@);
            let (d, _) = x_aptrs(&ks[0])?;
            let (e, _) = x_aptrs(&ks[1])?;
            when(p && x_rpub(c, &d) && x_rpub(c, &e), x_num(n, true))
        },
        Leaf::Alloc | Leaf::AllocZ => when(p && x_heapr(c, g), x_newp(g)),
        Leaf::Dealloc => when(p, x_num(n, true)),
        Leaf::Realloc => { assert(k[0] == ks@[0]@); let (d, _) = x_aptrs(&ks[0])?; when(p && x_heapr(c, g) && d.reg == g, x_newp(g)) },
        Leaf::Syscall => when(n == 8 && x_asys(c, hot, ks), x_num(n, true)),
        _ => None,
    }
}

fn x_aleaf1(cx: &Cx, c: &Cert, l: &Leaf, t: Ty, ks: &Vec<Cv>, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx), ks@.len() == nargs_of(*l), l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq,
    ensures o matches Some(v) ==> aleaf1(*c, *cx.m, *l, t, vw(ks@), n as nat) == Some(v@),
{
    let ghost k = vw(ks@);
    assert(k[0] == ks@[0]@ && k[1] == ks@[1]@);
    let p = x_nosn(ks);
    let (d, _) = x_aptrs(&ks[0])?;
    let (z, _) = x_szal(cx, t)?;
    match l {
        Leaf::PtrDist => when(p, x_num(n, true)),
        Leaf::ArithOffset => { let r = x_in(c, &d)?; when(p && n == 8, x_pw(x_smear(r, &d, 1))) },
        Leaf::WriteBytes => when(p && x_rnum(c, &d), x_num(n, true)),
        _ => {
            let (e, _) = x_aptrs(&ks[1])?;
            match l {
                Leaf::Swap => { let x = x_rd(cx, c, &d, t)?; let y = x_rd(cx, c, &e, t)?; when(x_wr(c, &d, &y) && x_wr(c, &e, &x), x_num(n, true)) },
                Leaf::Copy => when(p && x_mv(c, &d, &e, z, None), x_num(n, true)),
                Leaf::RawEq => when(x_rpub(c, &d) && x_rpub(c, &e), x_num(n, true)),
                _ => None,
            }
        },
    }
}

fn x_aleaf(cx: &Cx, c: &Cert, hot: bool, l: &Leaf, t: Option<Ty>, ks: &Vec<Cv>, n: usize, g: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> aleaf(*c, *cx.m, hot, *l, t, vw(ks@), n as nat, g) == Some(v@),
{
    if matches!(l, Leaf::Nop | Leaf::Inhabited) { return Some(x_num(n, true)); }
    if ks.len() != x_nargs(l) { return None; }
    match l {
        Leaf::SizeOf | Leaf::AlignOf => { assert(vw(ks@)[0] == ks@[0]@); when(x_aptrs(&ks[0]).is_some(), x_num(n, true)) },
        Leaf::Swap | Leaf::WriteBytes | Leaf::Copy | Leaf::PtrDist | Leaf::ArithOffset | Leaf::RawEq => match t { Some(t) => x_aleaf1(cx, c, l, t, ks, n), None => None },
        _ => x_aleaf0(c, hot, l, ks, n, g),
    }
}

// ------------------------------------------------------------------ calls

/// The arguments of a `spread_arg`, from `at` on, as one tuple.
fn x_spread(cx: &Cx, t: Ty, ks: &Vec<Cv>, at: usize) -> (r: Option<Cv>)
    requires cx_ok(*cx), at <= ks@.len(),
    ensures r matches Some(v) ==> (szal(*cx.m, t) matches Some((n, _)) && (layout(*cx.m, t) matches Some(y) && (offs_of(y.fields) matches Some(os) && {
        let rest = vw(ks@).subrange(at as int, ks@.len() as int);
        os.len() == rest.len() && mended(abuild(Seq::new(rest.len(), |i: int| off_at(os, i as nat)), rest, n, rest.len())) == Some(v@)
    }))),
{
    let (n, _) = x_szal(cx, t)?;
    let y = t_layout(cx.m, cx.tb, t)?;
    let os = x_offs_of(&y.fields)?;
    if os.len() != ks.len() - at { return None; }
    let mut rest: Vec<Cv> = Vec::new();
    for i in at..ks.len()
        invariant at <= i <= ks@.len(), rest@.len() == i - at, forall|j: int| 0 <= j < i - at ==> (#[trigger] rest@[j])@ == ks@[at + j]@,
    {
        rest.push(x_same(&ks[i]));
    }
    assert(vw(rest@) =~= vw(ks@).subrange(at as int, ks@.len() as int));
    let o = x_offs(os, rest.len())?;
    let v = x_build(&o, &rest, n)?;
    Some(x_mend(&v))
}

fn x_aparam(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, i: usize, p: &Cv) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> i + 1 < b.locals@.len() && aparam(*c, *cx.m, *b, ls@, i as int, p@),
{
    if i >= b.locals.len() || i + 1 >= b.locals.len() || i + 1 >= ls.len() || ls[i + 1] >= c.regs.len() { return false; }
    let t = b.locals[i + 1].ty;
    let r = &c.regs[ls[i + 1]];
    if r.rep && r.cells.len() == 0 { return false; }
    let n = match x_szal(cx, t) { Some((n, _)) => n, None => { return false; } };
    if n != p.len() { return false; }
    let v = match x_tc(cx, t, p, cx.tf) { Some(v) => v, None => { return false; } };
    x_cto(&v, &x_cut(r, 0, n)) && (!t_is_mut_ref(cx.m, cx.tb, t) || x_nos(p))
}

/// The first `n` parameters.
fn x_apars(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, ks: &Vec<Cv>, n: usize) -> (r: bool)
    requires cx_ok(*cx), n <= ks@.len(),
    ensures r ==> forall|i: int| 0 <= i < n ==> aparam(*c, *cx.m, *b, ls@, i, #[trigger] vw(ks@)[i]),
{
    for i in 0..n
        invariant cx_ok(*cx), n <= ks@.len(), forall|j: int| 0 <= j < i ==> aparam(*c, *cx.m, *b, ls@, j, #[trigger] vw(ks@)[j]),
    {
        if !x_aparam(cx, c, b, ls, i, &ks[i]) { return false; }
        assert(vw(ks@)[i as int] == ks@[i as int]@);
    }
    true
}

pub fn x_aenter(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, ks: &Vec<Cv>) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> aenter(*c, *cx.m, *b, ls@, vw(ks@)),
{
    if b.arg_count >= b.locals.len() { return false; }
    match b.spread_arg {
        None => ks.len() == b.arg_count && x_apars(cx, c, b, ls, ks, ks.len()),
        Some(l) => {
            if l == 0 || l >= b.locals.len() || l - 1 > ks.len() || l != b.arg_count { return false; }
            let k = match x_spread(cx, b.locals[l].ty, ks, l - 1) { Some(k) => k, None => { return false; } };
            if !x_apars(cx, c, b, ls, ks, l - 1) || !x_aparam(cx, c, b, ls, l - 1, &k) { return false; }
            let ghost ps = vw(ks@).take(l - 1).push(k@);
            assert(aparams(*cx.m, *b, vw(ks@)) == Some(ps));
            assert forall|i: int| 0 <= i < ps.len() implies aparam(*c, *cx.m, *b, ls@, i, #[trigger] ps[i]) by { if i < l - 1 { assert(ps[i] == vw(ks@)[i]); } }
            true
        },
    }
}

pub fn x_aret(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> aret(*c, *cx.m, marks(dc@), *q) == Some(v@),
{
    if q.j >= cx.m.insts.len() { return None; }
    let b = match &cx.m.insts[q.j].body { Some(b) => b, None => { return None; } };
    if q.ls.len() == 0 || b.locals.len() == 0 { return None; }
    let v = x_rd(cx, c, &x_at0(q.ls[0]), b.locals[0].ty)?;
    if x_marked(dc, q.j) && x_prim(cx, b.locals[0].ty).is_some() { Some(x_fill(Cell::N, v.len())) } else { Some(v) }
}

fn x_acall(cx: &Cx, c: &Cert, dc: &Vec<bool>, hot: bool, q: usize, j: usize, ks: &Vec<Cv>, to: Option<&Pd>) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> acall(*c, *cx.m, marks(dc@), hot, q, j as nat, vw(ks@), match to { Some(d) => Some(*d), None => None }),
{
    if q >= c.qs.len() || j >= cx.m.insts.len() { return false; }
    let (g, x) = (&c.qs[q], &cx.m.insts[j]);
    if g.j != j || hot && !g.hot || x_leaf_of(x).is_some() { return false; }
    let b = match &x.body { Some(b) => b, None => { return false; } };
    if !x_aenter(cx, c, b, &g.ls, ks) { return false; }
    match to { Some(d) => match x_aret(cx, c, dc, g) { Some(v) => x_wr(c, d, &v), None => false }, None => true }
}

fn x_aind(cx: &Cx, c: &Cert, hot: bool, ks: &Vec<Cv>, to: Option<(&Pd, Ty)>) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> aind(*c, *cx.m, hot, vw(ks@), match to { Some((d, t)) => Some((*d, t)), None => None }),
{
    if hot || !x_pubn(ks) { return false; }
    match to {
        Some((d, t)) => match x_szal(cx, t) { Some((n, _)) => match x_tc(cx, t, &x_fill(Cell::W, n), cx.tf) { Some(v) => x_wr(c, d, &v), None => false }, None => true },
        None => true,
    }
}

fn x_atys(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, xs: &Vec<Operand>) -> (r: Option<Vec<Ty>>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> atys(*c, *cx.m, *b, ls@, xs@) == Some(v@),
{
    let mut v: Vec<Ty> = Vec::with_capacity(xs.len());
    for i in 0..xs.len()
        invariant cx_ok(*cx), v@.len() == i, forall|j: int| 0 <= j < i ==> aty(*c, *cx.m, *b, ls@, #[trigger] xs@[j]) == Some(v@[j]),
    {
        let t = x_aty(cx, c, b, ls, &xs[i])?;
        v.push(t);
    }
    assert(atys(*c, *cx.m, *b, ls@, xs@)->Some_0 =~= v@);
    Some(v)
}

fn x_aflat(cx: &Cx, x: &Inst, ts: &Vec<Ty>, ks: Vec<Cv>) -> (r: Option<Vec<Cv>>)
    requires cx_ok(*cx),
    ensures r matches Some(us) ==> aflat(*cx.m, *x, ts@, vw(ks@)) == Some(vw(us@)),
{
    if !x_rust_call(x) { return Some(ks); }
    if ts.len() == 0 || ks.len() != ts.len() { return None; }
    let t = ts[ts.len() - 1];
    let l = t_layout(cx.m, cx.tb, t)?;
    let os = x_offs_of(&l.fields)?;
    let us = match t_rigid(cx.m, cx.tb, t) { Some(RigidTy::Tuple(us)) => us, _ => { return None; } };
    let ghost k0 = vw(ks@);
    let mut out = ks;
    let k = match out.pop() { Some(k) => k, None => { return None; } };
    let ghost f = |i: int| csub(k@, off_at(os@, i as nat)->Some_0, szal(*cx.m, us@[i])->Some_0.0);
    proof { assert(k0.last() == k@); assert(vw(out@) =~= k0.drop_last() + Seq::new(0, f)); }
    for i in 0..us.len()
        invariant
            cx_ok(*cx), vw(out@) == k0.drop_last() + Seq::new(i as nat, f), f == (|i: int| csub(k@, off_at(os@, i as nat)->Some_0, szal(*cx.m, us@[i])->Some_0.0)),
            forall|j: int| 0 <= j < i ==> afield(*cx.m, os@, k@, j, #[trigger] us@[j]),
    {
        let o = x_off_at(os, i)?;
        let (z, _) = x_szal(cx, us[i])?;
        if o > k.len() || z > k.len() - o { return None; }
        let v = x_csub(&k, o, z);
        if !x_wf(&v) { return None; }
        let ghost o0 = out@;
        out.push(v);
        proof { assert(f(i as int) == v@); assert(vw(out@) =~= vw(o0).push(v@)); assert(vw(out@) =~= k0.drop_last() + Seq::new((i + 1) as nat, f)); }
    }
    Some(out)
}

fn x_aitem(cx: &Cx, c: &Cert, dc: &Vec<bool>, hot: bool, s: &Site, f: Ty, ts: &Vec<Ty>, ks: Vec<Cv>, d: &Pd, t: Ty, back: bool) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> aitem(*c, *cx.m, marks(dc@), hot, *s, f, ts@, vw(ks@), *d, t, back),
{
    let row = match ix_calls(cx.m, cx.tb, f) { Some(k) => &cx.m.calls[k], None => { return false; } };
    let id = match row.resolved { Some(i) => i, None => { return false; } };
    let j = match t_inst_idx(cx.m, cx.tb, id) { Some(j) => j, None => { return false; } };
    let x = &cx.m.insts[j];
    assert(item_of(*cx.m, f) == Some((j as nat, row.args)));
    let us = match x_aflat(cx, x, ts, ks) { Some(us) => us, None => { return false; } };
    if matches!(x.kind, InstanceKind::Virtual { .. }) {
        if us.len() == 0 { return false; }
        assert(vw(us@)[0] == us@[0]@);
        return us[0].len() == 16 && x_aind(cx, c, hot, &us, Some((d, t)));
    }
    if x_panics(x) && !back { return true; }
    match x_leaf_of(x) {
        Some(l) => match x_szal(cx, t) {
            Some((n, _)) => match x_aleaf(cx, c, hot, &l, x_ty_arg(&row.args), &us, n, s.reg) { Some(k) => x_wr(c, d, &k), None => false },
            None => false,
        },
        None => x_acall(cx, c, dc, hot, s.q, j, &us, Some(d)),
    }
}

// ------------------------------------------------------------------ the ends of blocks

fn x_one(k: Cv) -> (v: Vec<Cv>) ensures vw(v@) == seq![k@] { let mut v: Vec<Cv> = Vec::new(); v.push(k); assert(vw(v@) =~= seq![k@]); v }

fn x_adrop(cx: &Cx, c: &Cert, dc: &Vec<bool>, hot: bool, s: &Site, a: &Xa) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> adrop(*c, *cx.m, marks(dc@), hot, *s, av(*a)),
{
    if matches!(t_rigid(cx.m, cx.tb, a.ty), Some(RigidTy::Dynamic(_, _))) { return x_aind(cx, c, hot, &x_one(x_pw(a.d)), None); }
    match t_drop_row(cx.m, cx.tb, a.ty) {
        Some(d) => d.empty || match t_inst_idx(cx.m, cx.tb, d.glue) { Some(j) => x_acall(cx, c, dc, hot, s.q, j, &x_one(x_apw(a)), None), None => true },
        None => true,
    }
}

fn x_acallt(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi, b: &Body, s: &Site, func: &Operand, args: &Vec<Operand>, dest: &Place, back: bool) -> (r: Option<bool>)
    requires cx_ok(*cx),
    ensures r == Some(true) ==> (aop(*c, *cx.m, *b, q.ls@, *func) matches Some(kf) && (aty(*c, *cx.m, *b, q.ls@, *func) matches Some(f) && (aops(*c, *cx.m, *b, q.ls@, args@) matches Some(ks) && (atys(*c, *cx.m, *b, q.ls@, args@) matches Some(ts) && (aplace(*c, *cx.m, *b, q.ls@, *dest) matches Some(a) && (match rigid(*cx.m, f) {
        Some(RigidTy::FnDef(_, _)) => aitem(*c, *cx.m, marks(dc@), q.hot, *s, f, ts, ks, a.d, a.ty, back),
        Some(RigidTy::FnPtr(_)) => pubw(kf) && aind(*c, *cx.m, q.hot, ks, Some((a.d, a.ty))),
        _ => false,
    })))))),
{
    let kf = x_aop(cx, c, b, &q.ls, func)?;
    let f = x_aty(cx, c, b, &q.ls, func)?;
    let ks = x_aops(cx, c, b, &q.ls, args)?;
    let ts = x_atys(cx, c, b, &q.ls, args)?;
    let a = x_aplace(cx, c, b, &q.ls, dest)?;
    match t_rigid(cx.m, cx.tb, f) {
        Some(RigidTy::FnDef(_, _)) => Some(x_aitem(cx, c, dc, q.hot, s, f, &ts, ks, &a.d, a.ty, back)),
        Some(RigidTy::FnPtr(_)) => Some(x_pubw(&kf) && x_aind(cx, c, q.hot, &ks, Some((&a.d, a.ty)))),
        _ => None,
    }
}

fn x_aterm(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi, b: &Body, s: &Site, t: &TerminatorKind) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> aterm(*c, *cx.m, marks(dc@), *q, *b, *s, *t),
{
    match t {
        TerminatorKind::SwitchInt { discr, .. } => x_apub(cx, c, b, &q.ls, discr),
        TerminatorKind::Assert { cond, .. } => x_apub(cx, c, b, &q.ls, cond),
        TerminatorKind::Return => x_aret(cx, c, dc, q).is_some(),
        TerminatorKind::Drop { place, .. } => match x_aplace(cx, c, b, &q.ls, place) { Some(a) => x_adrop(cx, c, dc, q.hot, s, &a), None => false },
        TerminatorKind::Call { func, args, destination, target, .. } => matches!(x_acallt(cx, c, dc, q, b, s, func, args, destination, target.is_some()), Some(true)),
        _ => true,
    }
}

fn x_ablock(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi, b: &Body, s: &Site, k: &BasicBlock) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> ablock(*c, *cx.m, marks(dc@), *q, *b, *s, *k),
{
    for i in 0..k.statements.len()
        invariant cx_ok(*cx), forall|j: int| 0 <= j < i ==> astmt(*c, *cx.m, *b, q.ls@, (#[trigger] k.statements@[j]).kind),
    {
        if !x_astmt(cx, c, b, &q.ls, &k.statements[i].kind) { return false; }
    }
    x_aterm(cx, c, dc, q, b, s, &k.terminator.kind)
}

// ------------------------------------------------------------------ the check

/// Block `h` follows the rules, if a run can reach it.
#[verifier::opaque]
pub open spec fn blk_ok(c: Cert, m: MirCrate, w: Wit, dc: Set<nat>, q: Qi, b: Body, h: nat) -> bool {
    h < b.blocks@.len() && h < q.at@.len() && (rb(w, q.j as nat, h) ==> ablock(c, m, dc, q, b, q.at@[h as int], b.blocks@[h as int]))
}

fn x_blk(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi, b: &Body, k: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> blk_ok(*c, *cx.m, *cx.w, marks(dc@), *q, *b, k as nat),
{
    hide(ablock);
    reveal(blk_ok);
    k < b.blocks.len() && k < q.at.len() && (!x_rb(cx.w, q.j, k) || x_ablock(cx, c, dc, q, b, &q.at[k], &b.blocks[k]))
}

/// The first block that breaks a rule.
fn x_blocks(cx: &Cx, c: &Cert, dc: &Vec<bool>, q: &Qi, b: &Body) -> (r: Option<usize>)
    requires cx_ok(*cx),
    ensures r is None ==> forall|h: nat| h < b.blocks@.len() ==> #[trigger] blk_ok(*c, *cx.m, *cx.w, marks(dc@), *q, *b, h),
{
    for k in 0..b.blocks.len()
        invariant cx_ok(*cx), forall|h: nat| h < k ==> #[trigger] blk_ok(*c, *cx.m, *cx.w, marks(dc@), *q, *b, h),
    {
        if !x_blk(cx, c, dc, q, b, k) { return Some(k); }
    }
    None
}

proof fn lemma_blks(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, q: Qi, b: Body)
    requires
        q.j < m.insts@.len(),
        m.insts@[q.j as int].body == Some(b),
        ls_ok(c, m, b, q.ls@),
        src.contains(q.j as nat) ==> q.hot,
        q.at@.len() == b.blocks@.len(),
        forall|h: nat| h < b.blocks@.len() ==> #[trigger] blk_ok(c, m, w, dc, q, b, h),
    ensures
        qi_ok(c, m, w, src, dc, q),
{
    hide(ablock);
    assert forall|k: int| 0 <= k < b.blocks@.len() && rb(w, q.j as nat, k as nat) implies ablock(c, m, dc, q, b, q.at@[k], #[trigger] b.blocks@[k]) by { assert(blk_ok(c, m, w, dc, q, b, k as nat)); reveal(blk_ok); }
}

/// An instance; `Err` names the first block that breaks a rule.
pub fn x_qi(cx: &Cx, c: &Cert, src: &Vec<bool>, dc: &Vec<bool>, q: &Qi) -> (r: Result<(), Option<usize>>)
    requires cx_ok(*cx),
    ensures r is Ok ==> qi_ok(*c, *cx.m, *cx.w, marks(src@), marks(dc@), *q),
{
    hide(qi_ok);
    if q.j >= cx.m.insts.len() { return Err(None); }
    let b = match &cx.m.insts[q.j].body { Some(b) => b, None => { return Err(None); } };
    if !x_ls_ok(cx, c, b, &q.ls) || x_marked(src, q.j) && !q.hot || q.at.len() != b.blocks.len() { return Err(None); }
    match x_blocks(cx, c, dc, q, b) { Some(k) => Err(Some(k)), None => { proof { lemma_blks(*c, *cx.m, *cx.w, marks(src@), marks(dc@), *q, *b); } Ok(()) } }
}

fn x_wq(cx: &Cx, c: &Cert, dc: &Vec<bool>, j: usize) -> (r: bool)
    requires j < cx.m.insts@.len(),
    ensures r ==> wq_ok(*c, *cx.m, marks(dc@), j as nat),
{
    if j >= c.wq.len() || c.wq[j] >= c.qs.len() || x_marked(dc, j) || x_leaf_of(&cx.m.insts[j]).is_some() { return false; }
    let q = &c.qs[c.wq[j]];
    if q.j != j || q.hot { return false; }
    for x in 0..q.ls.len()
        invariant forall|y: int| 0 <= y < x ==> #[trigger] q.ls@[y] == 0,
    {
        if q.ls[x] != 0 { return false; }
    }
    true
}

/// What is wrong with a certificate.
pub enum Bad {
    /// The witness is not closed; a region; the start; `insts[j]`, which may be called through a pointer; block `k` of an instance, or the instance itself.
    Open, Regs, Start, Fp(usize), At(usize, Option<usize>),
}

fn x_given(cx: &Cx, b: &Body) -> (r: Vec<Cv>)
    requires cx_ok(*cx),
    ensures b.arg_count < b.locals@.len() ==> vw(r@) == given(*cx.m, *b),
{
    let mut ks: Vec<Cv> = Vec::new();
    if b.arg_count >= b.locals.len() { return ks; }
    for k in 0..b.arg_count
        invariant cx_ok(*cx), b.arg_count < b.locals@.len(), ks@.len() == k, forall|j: int| 0 <= j < k ==> (#[trigger] ks@[j])@ == given(*cx.m, *b)[j],
    {
        ks.push(x_fill(Cell::W, match x_szal(cx, b.locals[k + 1].ty) { Some((n, _)) => n, None => 0 }));
    }
    assert(vw(ks@) =~= given(*cx.m, *b));
    ks
}

/// **The check of a certificate** for the program from `insts[i]` as instance `q0`: `Ok` only for one that `cert_ok` takes.
pub fn x_cert(cx: &Cx, c: &Cert, src: &Vec<bool>, dc: &Vec<bool>, i: usize, q0: usize) -> (r: Result<(), Bad>)
    requires cx_ok(*cx),
    ensures r is Ok ==> cert_ok(*c, *cx.m, *cx.w, marks(src@), marks(dc@), i as nat, q0 as nat),
{
    if !x_regs_ok(c) { return Err(Bad::Regs); }
    if q0 >= c.qs.len() || c.qs[q0].j != i || i >= cx.m.insts.len() { return Err(Bad::Start); }
    if let Some(b) = &cx.m.insts[i].body {
        let ks = x_given(cx, b);
        if b.arg_count >= b.locals.len() { return Err(Bad::Start); }
        if !x_aenter(cx, c, b, &c.qs[q0].ls, &ks) { return Err(Bad::Start); }
    }
    for a in 0..cx.w.fp.len()
        invariant cx_ok(*cx), forall|h: usize| h < a && #[trigger] on(cx.w.fp@, h as nat) ==> (inst_idx(*cx.m, h) matches Some(j) ==> wq_ok(*c, *cx.m, marks(dc@), j)),
    {
        if cx.w.fp[a] { if let Some(j) = t_inst_idx(cx.m, cx.tb, a) { if !x_wq(cx, c, dc, j) { return Err(Bad::Fp(j)); } } }
    }
    for q in 0..c.qs.len()
        invariant cx_ok(*cx), forall|h: int| 0 <= h < q ==> qi_ok(*c, *cx.m, *cx.w, marks(src@), marks(dc@), #[trigger] c.qs@[h]),
    {
        if let Err(k) = x_qi(cx, c, src, dc, &c.qs[q]) { return Err(Bad::At(q, k)); }
    }
    Ok(())
}

/// **Two runs of `insts[i]`, from what it is given, whose environments differ only in what the fns `src` read, show the same**, up to what a
/// fn of `dc` returns.
pub open spec fn keeps_secrets(m: MirCrate, src: Set<nat>, dc: Set<nat>, i: nat) -> bool {
    forall|e: EEnv, f: EEnv, z: Given, n: nat| #[trigger] loaded(m, e, i, z) && #[trigger] ef(prog_fed(src, m, e, i, z, n), e, f)
        ==> quiet2(prog_fed(src, m, e, i, z, n), prog_sh(dc, m, e, i, z, n), prog_sh(dc, m, f, i, z, n), prog_out(m, e, i, z, n), prog_out(m, f, i, z, n))
}

/// **The check of a program for secrets.**
pub fn x_secrets(cx: &Cx, c: &Cert, src: &Vec<bool>, dc: &Vec<bool>, i: usize, q0: usize) -> (r: Result<(), Bad>)
    requires cx_ok(*cx),
    ensures r is Ok ==> keeps_secrets(*cx.m, marks(src@), marks(dc@), i as nat),
{
    if !x_on(&cx.w.s, i) || !x_closed(cx) { return Err(Bad::Open); }
    x_cert(cx, c, src, dc, i, q0)?;
    proof {
        let (m, s, d, i) = (*cx.m, marks(src@), marks(dc@), i as nat);
        assert forall|e: EEnv, f: EEnv, z: Given, n: nat| #[trigger] loaded(m, e, i, z) && #[trigger] ef(prog_fed(s, m, e, i, z, n), e, f)
            implies quiet2(prog_fed(s, m, e, i, z, n), prog_sh(d, m, e, i, z, n), prog_sh(d, m, f, i, z, n), prog_out(m, e, i, z, n), prog_out(m, f, i, z, n)) by { theorem_secrets(*c, m, *cx.w, s, d, e, f, i, z, q0 as nat, n); }
    }
    Ok(())
}

} // verus!
