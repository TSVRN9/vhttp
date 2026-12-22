//! The executable twin of `sem_eff`, part eight: frames, statements, calls, terminators, steps and runs (`sem_eff_run`).
//!
//! `x_prog_run` is `prog_run`: an answer other than `XOut::Gave` is the spec's.
use crate::eval_tab::*;
use crate::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_idx, is_mut_ref, layout, offs_of, rigid, tfuel};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xb::*;
use crate::sem_eff_xe::*;
use crate::sem_eff_xl::*;
use crate::sem_eff_xm::*;
use crate::sem_eff_xs::*;
use crate::sem_eff_xt::*;
use crate::sem_eff_xv::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::apart;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ parameters

pub open spec fn vargs(s: Seq<Vec<XB>>) -> Seq<Seq<AB>> { Seq::new(s.len(), |i: int| vbs(s[i]@)) }

fn x_offs_ok(os: &Vec<MachineSize>) -> (r: bool)
    ensures r == (forall|k: nat| k < os@.len() ==> (#[trigger] off_at(os@, k)) is Some),
{
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), forall|j: nat| j < k ==> (#[trigger] off_at(os@, j)) is Some,
        decreases os.len() - k,
    {
        if x_off_at(os, k).is_none() { return false; }
        k += 1;
    }
    true
}

/// `params`.
fn x_params(c: &Cx, b: &Body, vs: Vec<XEV>) -> (r: X<Vec<XEV>>)
    requires cx_ok(*c),
    ensures r_evs(r, params(*c.m, *b, vevs(vs@))),
{
    let l = match b.spread_arg { Some(l) => l, None => return Ok(vs) };
    let n = vs.len();
    if l < 1 || l >= b.locals.len() || l != b.arg_count { return unsup(); }
    if l - 1 > n { return ub(Uk::Abi); }
    let t = b.locals[l].ty;
    let (z, y) = match (x_szal(c, t), x_layout(c, t)) { (Some((z, _)), Some(y)) => (z, y), _ => return unsup() };
    let os = match x_offs_of(&y.fields) { Some(os) => os, None => return unsup() };
    if os.len() != n - (l - 1) { return ub(Uk::Abi); }
    let bs = match x_build(os, &vs, l - 1, z) { Ok(bs) => bs, Err(Halt::Gave) => return Err(Halt::Gave), Err(h) => return if x_offs_ok(os) { ub(Uk::Abi) } else { Err(h) } };
    let mut ps = vs;
    let ghost p0 = ps@;
    ps.truncate(l - 1);
    ps.push(XEV { ty: t, bs });
    proof { assert(vevs(ps@) =~= vevs(p0).take(l - 1).push(EV { ty: t, bs: vbs(bs@) })); }
    Ok(ps)
}

proof fn lemma_param_err(m: MirCrate, b: Body, vs: Seq<EV>, k: nat, n: nat)
    requires k <= n <= vs.len(), n < b.locals@.len(), param_bytes(m, b, vs, k) is Err,
    ensures param_bytes(m, b, vs, n) == param_bytes(m, b, vs, k),
    decreases n - k,
{
    if k < n { lemma_param_err(m, b, vs, k, (n - 1) as nat); }
}

pub open spec fn r_args(r: X<Vec<Vec<XB>>>, s: Result<Seq<Seq<AB>>, Er>) -> bool { match r { Ok(v) => s == Ok::<Seq<Seq<AB>>, Er>(vargs(v@)), Err(h) => herr(h, s) } }

/// `param_bytes`.
#[verifier::loop_isolation(false)]
fn x_param_bytes(c: &Cx, b: &Body, vs: &Vec<XEV>) -> (r: X<Vec<Vec<XB>>>)
    requires cx_ok(*c), vs@.len() < b.locals@.len(),
    ensures r_args(r, param_bytes(*c.m, *b, vevs(vs@), vs@.len())),
{
    hide(tnorm);
    let ghost s = vevs(vs@);
    let mut out: Vec<Vec<XB>> = Vec::with_capacity(vs.len());
    proof { assert(vargs(out@) =~= seq![]); }
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), param_bytes(*c.m, *b, s, k as nat) == Ok::<Seq<Seq<AB>>, Er>(vargs(out@)),
        decreases vs.len() - k,
    {
        proof { assert(s[k as int] == vev(vs@[k as int])); }
        let t = b.locals[k + 1].ty;
        if let Some((z, _)) = x_szal(c, t) {
            if z != vs[k].bs.len() { proof { lemma_param_err(*c.m, *b, s, (k + 1) as nat, s.len()); } return ub(Uk::Abi); }
        }
        match x_tnorm(c, t, &vs[k].bs) {
            Ok(x) => { let ghost o0 = out@; out.push(x); proof { assert(vargs(out@) =~= vargs(o0).push(vbs(x@))); } },
            Err(h) => { proof { if h is E { lemma_param_err(*c.m, *b, s, (k + 1) as nat, s.len()); } } return Err(h); },
        }
        k += 1;
    }
    Ok(out)
}

pub open spec fn vrange(o: Option<(u64, u64)>) -> Option<(nat, nat)> { match o { Some((a, n)) => Some((a as nat, n as nat)), None => None } }

fn x_mut_range(c: &Cx, mem: &XMem, v: &XEV) -> (r: X<Option<(u64, u64)>>)
    requires st_ok(*c, *mem),
    ensures r matches Ok(o) ==> vrange(o) == mut_range(*c.m, mem.g@, vev(*v)), r matches Err(h) ==> h is Gave,
{
    let q = match x_rigid(c, v.ty) { Some(RigidTy::Ref(_, q, Mutability::Mut)) => *q, _ => return Ok(None) };
    match x_split(&v.bs) {
        Ok((p, d)) => match x_dsz(c, mem, q, &d, c.fuel) { Ok((n, _)) => Ok(Some((p.addr, n))), Err(Halt::E(_)) => Ok(None), Err(Halt::Gave) => Err(Halt::Gave) },
        Err(Halt::E(_)) => Ok(None),
        Err(Halt::Gave) => Err(Halt::Gave),
    }
}

pub open spec fn rng_apart(x: Option<(nat, nat)>, y: Option<(nat, nat)>) -> bool { match (x, y) { (Some((a, n)), Some((c, k))) => n == 0 || k == 0 || apart(a, n, c, k), _ => true } }

/// `args_apart`.
#[verifier::loop_isolation(false)]
fn x_args_apart(c: &Cx, mem: &XMem, vs: &Vec<XEV>) -> (r: X<bool>)
    requires st_ok(*c, *mem),
    ensures r matches Ok(b) ==> b == args_apart(*c.m, mem.g@, vevs(vs@)), r matches Err(h) ==> h is Gave,
{
    hide(mut_range);
    let ghost s = vevs(vs@);
    let ghost f = |i: int| mut_range(*c.m, mem.g@, s[i]);
    let mut rs: Vec<Option<(u64, u64)>> = Vec::with_capacity(vs.len());
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), rs@.len() == i, forall|j: int| 0 <= j < i ==> vrange(#[trigger] rs@[j]) == mut_range(*c.m, mem.g@, s[j]),
        decreases vs.len() - i,
    {
        proof { assert(s[i as int] == vev(vs@[i as int])); }
        rs.push(x_mut_range(c, mem, &vs[i])?);
        i += 1;
    }
    let mut i: usize = 0;
    while i < rs.len()
        invariant i <= rs@.len(), forall|p: int, q: int| 0 <= p < i && 0 <= q < rs@.len() && p != q ==> rng_apart(vrange(#[trigger] rs@[p]), vrange(#[trigger] rs@[q])),
        decreases rs.len() - i,
    {
        let mut j: usize = 0;
        while j < rs.len()
            invariant i < rs@.len(), j <= rs@.len(), forall|q: int| 0 <= q < j && q != i ==> rng_apart(vrange(rs@[i as int]), vrange(#[trigger] rs@[q])),
            decreases rs.len() - j,
        {
            if i != j {
                if let (Some((a, n)), Some((d, k))) = (rs[i], rs[j]) {
                    if !(n == 0 || k == 0 || a as u128 + n as u128 <= d as u128 || d as u128 + k as u128 <= a as u128) {
                        proof {
                            assert(!rng_apart(vrange(rs@[i as int]), vrange(rs@[j as int])));
                            assert(!rng_apart(mut_range(*c.m, mem.g@, s[i as int]), mut_range(*c.m, mem.g@, s[j as int])));
                            assert(!args_apart(*c.m, mem.g@, s));
                        }
                        return Ok(false);
                    }
                }
            }
            j += 1;
        }
        i += 1;
    }
    proof {
        assert forall|p: int, q: int| 0 <= p < s.len() && 0 <= q < s.len() && p != q implies rng_apart(mut_range(*c.m, mem.g@, #[trigger] s[p]), mut_range(*c.m, mem.g@, #[trigger] s[q])) by {
            assert(rng_apart(vrange(rs@[p]), vrange(rs@[q])));
        };
        assert(args_apart(*c.m, mem.g@, s));
    }
    Ok(true)
}

/// `muts_of`.
fn x_muts_of(c: &Cx, b: &Body, ps: &Vec<XEV>) -> (r: Vec<Option<XPV>>)
    requires cx_ok(*c), ps@.len() < b.locals@.len(),
    ensures vmuts(r@) == muts_of(*c.m, *b, vevs(ps@)),
{
    let mut out: Vec<Option<XPV>> = Vec::with_capacity(ps.len());
    let ghost s = muts_of(*c.m, *b, vevs(ps@));
    let mut i: usize = 0;
    while i < ps.len()
        invariant i <= ps@.len() < b.locals@.len(), cx_ok(*c), s == muts_of(*c.m, *b, vevs(ps@)), out@.len() == i, forall|j: int| 0 <= j < i ==> vopv(#[trigger] out@[j]) == s[j],
        decreases ps.len() - i,
    {
        proof { assert(vevs(ps@)[i as int] == vev(ps@[i as int])); }
        // a pointer of neither 8 nor 16 bytes is an error like any other
        out.push(if t_is_mut_ref(c.m, &c.tb, b.locals[i + 1].ty) { x_split_some(&ps[i].bs) } else { None });
        i += 1;
    }
    proof { assert(vmuts(out@) =~= s); }
    out
}

fn x_split_some(bs: &Vec<XB>) -> (r: Option<XPV>)
    ensures vopv(r) == match split_ptr(vbs(bs@)) { Ok((p, _)) => Some(p), Err(_) => None },
{
    if bs.len() == 8 { x_dec_pv_all(bs) } else if bs.len() == 16 { match (x_dec_pv(bs, 0), x_dec_pv(bs, 8)) { (Some(p), Some(_)) => Some(p), _ => None } } else { None }
}

/// `muts_ok`.
fn x_muts_ok(c: &Cx, mem: &XMem, ps: &Vec<Option<XPV>>) -> (r: X<bool>)
    requires st_ok(*c, *mem),
    ensures r matches Ok(b) ==> b == muts_ok(*c.m, mem.g@, vmuts(ps@)), r matches Err(h) ==> h is Gave,
{
    hide(gd_ok);
    let ghost s = vmuts(ps@);
    let mut i: usize = 0;
    while i < ps.len()
        invariant i <= ps@.len(), st_ok(*c, *mem), s == vmuts(ps@), forall|j: int| 0 <= j < i ==> ((#[trigger] s[j]) matches Some(p) ==> gd_ok(*c.m, mem.g@, p)),
        decreases ps.len() - i,
    {
        proof { assert(s[i as int] == vopv(ps@[i as int])); }
        if let Some(p) = &ps[i] { if !x_gd_ok(c, mem, p)? { return Ok(false); } }
        i += 1;
    }
    Ok(true)
}

/// `args_cover`.
#[verifier::loop_isolation(false)]
fn x_args_cover(c: &Cx, mem: &XMem, b: &Body, ps: &Vec<XEV>) -> (r: X<bool>)
    requires st_ok(*c, *mem), ps@.len() < b.locals@.len(),
    ensures r matches Ok(x) ==> x == args_cover(*c.m, mem.g@, *b, vevs(ps@)), r matches Err(h) ==> h is Gave,
{
    hide(covers);
    hide(split_ptr);
    let ghost s = vevs(ps@);
    let mut i: usize = 0;
    while i < ps.len()
        invariant i <= ps@.len(), forall|j: int| 0 <= j < i && is_mut_ref(*c.m, #[trigger] b.locals@[j + 1].ty) ==> (split_ptr(s[j].bs) matches Ok((p, d))
            ==> covers(*c.m, mem.g@, pointee(*c.m, b.locals@[j + 1].ty)->Some_0, p, d)),
        decreases ps.len() - i,
    {
        proof { assert(s[i as int] == vev(ps@[i as int])); }
        let t = b.locals[i + 1].ty;
        if t_is_mut_ref(c.m, &c.tb, t) {
            match x_split(&ps[i].bs) {
                Ok((p, d)) => match x_pointee(c, t) {
                    Some(q) => if !x_covers(c, mem, q, &p, &d)? { proof { assert(is_mut_ref(*c.m, b.locals@[i + 1].ty)); } return Ok(false); },
                    None => return Err(Halt::Gave),
                },
                Err(Halt::Gave) => return Err(Halt::Gave),
                Err(Halt::E(_)) => {},
            }
        }
        i += 1;
    }
    Ok(true)
}

// ------------------------------------------------------------------ frames

proof fn lemma_locals_err(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, k: nat, n: nat)
    requires k <= n <= b.locals@.len(), new_locals(m, e, mem, b, args, k) is Err,
    ensures new_locals(m, e, mem, b, args, n) == new_locals(m, e, mem, b, args, k),
    decreases n - k,
{
    if k < n { lemma_locals_err(m, e, mem, b, args, k, (n - 1) as nat); }
}

/// `new_locals`, of all locals.
#[verifier::loop_isolation(false)]
fn x_new_locals(c: &Cx, mem: &mut XMem, b: &Body, args: &Vec<Vec<XB>>) -> (r: X<Vec<u32>>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), match r {
        Ok(ls) => new_locals(*c.m, ev(c.env), old(mem).g@, *b, vargs(args@), b.locals@.len()) == Ok::<(Mem, Seq<nat>), Er>((final(mem).g@, vlocs(ls@))),
        Err(h) => herr(h, new_locals(*c.m, ev(c.env), old(mem).g@, *b, vargs(args@), b.locals@.len())),
    },
{
    hide(new_obj);
    let ghost (m, e, g, a) = (*c.m, ev(c.env), mem.g@, vargs(args@));
    let nl = b.locals.len();
    let mut ls: Vec<u32> = Vec::with_capacity(nl);
    proof { assert(vlocs(ls@) =~= seq![]); }
    let mut k: usize = 0;
    while k < nl
        invariant k <= nl, st_ok(*c, *mem), new_locals(m, e, g, *b, a, k as nat) == Ok::<(Mem, Seq<nat>), Er>((mem.g@, vlocs(ls@))),
        decreases nl - k,
    {
        let ghost nx = new_locals(m, e, g, *b, a, (k + 1) as nat);
        let (z, al) = match x_szal(c, b.locals[k].ty) { Some(x) => x, None => { proof { lemma_locals_err(m, e, g, *b, a, (k + 1) as nat, nl as nat); } return unsup(); } };
        let bs = if k >= 1 && k - 1 < args.len() { proof { assert(a[k - 1] == vbs(args@[k - 1]@)); } let q = &args[k - 1]; let s = x_sub(q, 0, q.len()); proof { assert(vbs(s@) =~= vbs(q@)); } s } else { x_blank(z) };
        proof { assert(vbs(bs@) == init_bytes(a, k as nat, z as nat)); }
        if bs.len() != z { proof { lemma_locals_err(m, e, g, *b, a, (k + 1) as nat, nl as nat); } return ub(Uk::Abi); }
        let ghost g1 = mem.g@;
        match x_new(mem, c.env.base, z, al, OKind::Stack, bs) {
            Ok((id, _)) => {
                proof { reveal(new_obj); }
                let ghost l0 = ls@;
                ls.push(id);
                proof { assert(vlocs(ls@) =~= vlocs(l0).push(id as nat)); }
            },
            Err(h) => { proof { if h is E { lemma_locals_err(m, e, g, *b, a, (k + 1) as nat, nl as nat); } } return Err(h); },
        }
        k += 1;
    }
    Ok(ls)
}

pub open spec fn r_fr(r: X<XFr>, mem: XMem, s: Result<(Mem, EFr), Er>) -> bool { match r { Ok(f) => s == Ok::<(Mem, EFr), Er>((mem.g@, vfr(f))), Err(h) => herr(h, s) } }

/// `enter`.
pub fn x_enter(c: &Cx, mem: &mut XMem, j: usize, b: &Body, vs: Vec<XEV>, dest: Option<XPl>, next: Option<usize>) -> (r: X<XFr>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), r_fr(r, *final(mem), enter(*c.m, ev(c.env), old(mem).g@, j as nat, *b, vevs(vs@), vopl(dest), onat(next))),
{
    hide(params);
    hide(args_apart);
    hide(muts_ok);
    hide(args_cover);
    hide(param_bytes);
    hide(new_locals);
    let ps = x_params(c, b, vs)?;
    if ps.len() != b.arg_count || b.arg_count >= b.locals.len() { return ub(Uk::Abi); }
    if c.env.strict && !x_args_apart(c, mem, &ps)? { return ub(Uk::Alias); }
    let muts = x_muts_of(c, b, &ps);
    if c.env.strict && !x_muts_ok(c, mem, &muts)? { return ub(Uk::Inactive); }
    if c.env.strict && !x_args_cover(c, mem, b, &ps)? { return ub(Uk::Pointer); }
    let args = x_param_bytes(c, b, &ps)?;
    let locs = x_new_locals(c, mem, b, &args)?;
    Ok(XFr { inst: j, bb: 0, locs, muts, dest, next })
}

// ------------------------------------------------------------------ statements

/// `live`.
fn x_live(c: &Cx, b: &Body, mem: &mut XMem, fr: &mut XFr, x: usize) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), match r {
        Ok(_) => live(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), x as nat) == Ok::<(Mem, EFr), Er>((final(mem).g@, vfr(*final(fr)))),
        Err(h) => herr(h, live(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), x as nat)),
    },
{
    if x >= fr.locs.len() || x >= b.locals.len() { return unsup(); }
    let (z, al) = match x_szal(c, b.locals[x].ty) { Some(x) => x, None => return unsup() };
    x_kill(mem, fr.locs[x] as usize);
    let (id, _) = x_new(mem, c.env.base, z, al, OKind::Stack, x_blank(z))?;
    let ghost l0 = fr.locs@;
    fr.locs.set(x, id);
    proof { assert(vlocs(fr.locs@) =~= vlocs(l0).update(x as int, id as nat)); }
    Ok(())
}

fn x_assign(c: &Cx, b: &Body, mem: &mut XMem, fr: &XFr, p: &Place, rv: &Rvalue) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), assign(*c.m, ev(c.env), *b, old(mem).g@, vfr(*fr), *p, *rv)),
{
    hide(place);
    hide(rval);
    hide(set);
    let pl = x_place(c, b, mem, fr, p)?;
    let bs = x_rval(c, b, mem, fr, rv, pl.ty)?;
    x_set(c, mem, &pl, &bs)
}

fn x_set_discr(c: &Cx, b: &Body, mem: &mut XMem, fr: &XFr, p: &Place, k: usize) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), set_discr(*c.m, ev(c.env), *b, old(mem).g@, vfr(*fr), *p, k as nat)),
{
    hide(place);
    hide(set);
    hide(set_tag);
    let pl = x_place(c, b, mem, fr, p)?;
    let (n, al) = match x_szal(c, pl.ty) { Some(x) => x, None => return unsup() };
    let mut bs = x_load(c.env.strict, mem, &pl.p, n as u64, al)?;
    let ghost b0 = vbs(bs@);
    proof { assert(b0.subrange(0, n as int) =~= b0); }
    x_set_tag(c, pl.ty, k, &mut bs, 0, n)?;
    proof { let y = set_tag(*c.m, pl.ty, k as nat, b0)->Ok_0; assert(over(b0, 0, y) =~= y); }
    x_set(c, mem, &pl, &bs)
}

fn x_copy_no(c: &Cx, b: &Body, mem: &mut XMem, fr: &XFr, x: &CopyNonOverlapping) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), copy_no(*c.m, ev(c.env), *b, old(mem).g@, vfr(*fr), *x)),
{
    hide(oper);
    hide(copy_mem);
    let s = x_oper(c, b, mem, fr, &x.src)?;
    let d = x_oper(c, b, mem, fr, &x.dst)?;
    let n = x_oper(c, b, mem, fr, &x.count)?;
    let p = x_ptr_arg(&s)?;
    let q = x_ptr_arg(&d)?;
    let k = x_num_arg(&n)?;
    match x_pointee(c, s.ty) { Some(t) => x_copy_mem(c, mem, t, &p, &q, k, true), None => unsup() }
}

/// `stmt`.
pub fn x_stmt(c: &Cx, b: &Body, mem: &mut XMem, fr: &mut XFr, s: &StatementKind) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), match r {
        Ok(_) => stmt(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), *s) == Ok::<(Mem, EFr), Er>((final(mem).g@, vfr(*final(fr)))),
        Err(h) => herr(h, stmt(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), *s)),
    },
{
    hide(assign);
    hide(set_discr);
    hide(live);
    hide(oper);
    hide(copy_no);
    match s {
        StatementKind::Assign(p, rv) => x_assign(c, b, mem, fr, p, rv),
        StatementKind::SetDiscriminant { place, variant_index } => x_set_discr(c, b, mem, fr, place, *variant_index),
        StatementKind::StorageLive(x) => x_live(c, b, mem, fr, *x),
        StatementKind::StorageDead(x) => if *x < fr.locs.len() { x_kill(mem, fr.locs[*x] as usize); Ok(()) } else { unsup() },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => {
            let v = x_oper(c, b, mem, fr, x)?;
            match x_int_val(&v.bs) { Ok(1) => Ok(()), Err(Halt::Gave) => Err(Halt::Gave), _ => ub(Uk::Unreachable) }
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => x_copy_no(c, b, mem, fr, x),
        StatementKind::FakeRead(_, _) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_)
        | StatementKind::ConstEvalCounter | StatementKind::Nop => Ok(()),
        _ => unsup(),
    }
}

proof fn lemma_stmts_err(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, k: nat, n: nat)
    requires k <= n <= ss.len(), stmts(m, e, b, mem, fr, ss, k) is Err,
    ensures stmts(m, e, b, mem, fr, ss, n) == stmts(m, e, b, mem, fr, ss, k),
    decreases n - k,
{
    if k < n { lemma_stmts_err(m, e, b, mem, fr, ss, k, (n - 1) as nat); }
}

/// `stmts`, of all of them.
#[verifier::loop_isolation(false)]
pub fn x_stmts(c: &Cx, b: &Body, mem: &mut XMem, fr: &mut XFr, ss: &Vec<Statement>) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), match r {
        Ok(_) => stmts(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), ss@, ss@.len()) == Ok::<(Mem, EFr), Er>((final(mem).g@, vfr(*final(fr)))),
        Err(h) => herr(h, stmts(*c.m, ev(c.env), *b, old(mem).g@, vfr(*old(fr)), ss@, ss@.len())),
    },
{
    hide(stmt);
    let ghost (m, e, g, f) = (*c.m, ev(c.env), mem.g@, vfr(*fr));
    let mut k: usize = 0;
    while k < ss.len()
        invariant k <= ss@.len(), st_ok(*c, *mem), stmts(m, e, *b, g, f, ss@, k as nat) == Ok::<(Mem, EFr), Er>((mem.g@, vfr(*fr))),
        decreases ss.len() - k,
    {
        if let Err(h) = x_stmt(c, b, mem, fr, &ss[k].kind) {
            proof { if h is E { lemma_stmts_err(m, e, *b, g, f, ss@, (k + 1) as nat, ss@.len()); } }
            return Err(h);
        }
        k += 1;
    }
    Ok(())
}

// ------------------------------------------------------------------ callees

fn x_starts(s: &[u8], p: &[u8]) -> (r: bool)
    ensures r == starts(s@, p@),
{
    if p.len() > s.len() { return false; }
    let mut i: usize = 0;
    while i < p.len()
        invariant i <= p@.len() <= s@.len(), forall|j: int| 0 <= j < i ==> s@[j] == p@[j],
        decreases p.len() - i,
    {
        if s[i] != p[i] { proof { assert(s@.take(p@.len() as int)[i as int] != p@[i as int]); } return false; }
        i += 1;
    }
    proof { assert(s@.take(p@.len() as int) =~= p@); }
    true
}

fn x_panics_core(p: &[u8]) -> (r: bool)
    ensures r == (starts(p@, b"::panicking::"@) || p@ == b"::option::unwrap_failed"@ || p@ == b"::option::expect_failed"@
        || p@ == b"::result::unwrap_failed"@ || p@ == b"::slice::index::slice_index_fail"@ || p@ == b"::str::slice_error_fail"@
        || p@ == b"::cell::panic_already_borrowed"@ || p@ == b"::cell::panic_already_mutably_borrowed"@
        || p@ == b"::slice::copy_from_slice_impl::len_mismatch_fail"@),
{
    x_starts(p, b"::panicking::") || bytes_eq(p, b"::option::unwrap_failed") || bytes_eq(p, b"::option::expect_failed") || bytes_eq(p, b"::result::unwrap_failed")
        || bytes_eq(p, b"::slice::index::slice_index_fail") || bytes_eq(p, b"::str::slice_error_fail") || bytes_eq(p, b"::cell::panic_already_borrowed")
        || bytes_eq(p, b"::cell::panic_already_mutably_borrowed") || bytes_eq(p, b"::slice::copy_from_slice_impl::len_mismatch_fail")
}

pub fn x_panics(x: &Inst) -> (r: bool)
    ensures r == panics(*x),
{
    let (k, p) = (x.krate.as_slice(), x.path.as_slice());
    (bytes_eq(k, b"core") && x_panics_core(p))
        || (bytes_eq(k, b"alloc") && (bytes_eq(p, b"::raw_vec::handle_error") || bytes_eq(p, b"::raw_vec::capacity_overflow") || bytes_eq(p, b"::alloc::handle_alloc_error")))
        || (bytes_eq(k, b"std") && (x_starts(p, b"::panicking::") || bytes_eq(p, b"::process::abort")))
}

fn x_rust_call(x: &Inst) -> (r: bool)
    ensures r == rust_call(*x),
{
    match &x.fn_sig { Some(s) => match &s.abi { Json::Str(a) => bytes_eq(a.as_slice(), b"RustCall"), _ => false }, None => false }
}

/// `untuple`, its values after those of `out`.
#[verifier::loop_isolation(false)]
fn x_untuple(c: &Cx, v: &XEV, out: &mut Vec<XEV>) -> (r: X<()>)
    requires cx_ok(*c),
    ensures match r {
        Ok(_) => untuple(*c.m, vev(*v)) matches Ok(s) && vevs(final(out)@) == vevs(old(out)@) + s,
        Err(h) => herr(h, untuple(*c.m, vev(*v))),
    },
{
    let (ts, l) = match (x_rigid(c, v.ty), x_layout(c, v.ty)) { (Some(RigidTy::Tuple(ts)), Some(l)) => (ts, l), _ => return unsup() };
    let os = match x_offs_of(&l.fields) { Some(os) => os, None => return unsup() };
    if os.len() != ts.len() { return unsup(); }
    let ghost o0 = out@;
    let ghost f = |k: int| EV { ty: ts@[k], bs: part(vbs(v.bs@), off_at(os@, k as nat)->Some_0, szal(*c.m, ts@[k])->Some_0.0) };
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), out@.len() == o0.len() + k, forall|j: int| 0 <= j < o0.len() ==> out@[j] == o0[j],
            forall|j: int| 0 <= j < k ==> szal(*c.m, #[trigger] ts@[j]) is Some && off_at(os@, j as nat) is Some,
            forall|j: int| 0 <= j < k ==> vev(#[trigger] out@[o0.len() + j]) == f(j),
        decreases ts.len() - k,
    {
        let (z, o) = match (x_szal(c, ts[k]), x_off_at(os, k)) { (Some((z, _)), Some(o)) => (z, o), _ => { proof { let t = ts@[k as int]; } return unsup(); } };
        if o as u128 + z as u128 > usize::MAX as u128 { return Err(Halt::Gave); }
        out.push(XEV { ty: ts[k], bs: x_part(&v.bs, o, z) });
        k += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < out@.len() implies vevs(out@)[i] == #[trigger] (vevs(o0) + Seq::new(ts@.len(), f))[i] by {
            if i >= o0.len() { let j = i - o0.len(); assert(vev(out@[o0.len() + j]) == f(j)); }
        };
        assert(vevs(out@) =~= vevs(o0) + Seq::new(ts@.len(), f));
        assert(Seq::new(ts@.len(), f) =~= untuple(*c.m, vev(*v))->Ok_0);
    }
    Ok(())
}

pub struct XTgt<'a> { pub j: usize, pub vs: Vec<XEV>, pub g: Option<&'a GenericArgs> }

pub open spec fn vga(g: Option<&GenericArgs>) -> Option<GenericArgs> { match g { Some(g) => Some(*g), None => None } }

pub open spec fn vtgt(t: XTgt) -> Tgt { Tgt { j: t.j as nat, vs: vevs(t.vs@), g: vga(t.g) } }

/// `fun_at`.
fn x_fun_at(c: &Cx, p: &XPV) -> (r: X<usize>)
    requires cx_ok(*c),
    ensures match r { Ok(j) => fun_at(*c.m, ev(c.env), vpv(*p)) == Ok::<nat, Er>(j as nat) && j < c.m.insts@.len(), Err(h) => herr(h, fun_at(*c.m, ev(c.env), vpv(*p))) },
{
    match &p.prov {
        Some(XProv::Fun(i)) => match x_func(*i) {
            Some(a) => if p.addr != a { ub(Uk::Pointer) } else { match t_inst_idx(c.m, &c.tb, *i) { Some(j) => Ok(j), None => unsup() } },
            None => Err(Halt::Gave),
        },
        _ => ub(Uk::Pointer),
    }
}

/// `devirt`, the arguments changed in place.
fn x_devirt(c: &Cx, mem: &XMem, idx: usize, vs: &mut Vec<XEV>) -> (r: X<usize>)
    requires st_ok(*c, *mem),
    ensures match r {
        Ok(j) => devirt(*c.m, ev(c.env), mem.g@, idx as nat, vevs(old(vs)@)) == Ok::<(nat, Seq<EV>), Er>((j as nat, vevs(final(vs)@))),
        Err(h) => herr(h, devirt(*c.m, ev(c.env), mem.g@, idx as nat, vevs(old(vs)@))),
    },
{
    hide(vt_word);
    hide(fun_at);
    if vs.len() == 0 { return unsup(); }
    let ghost s0 = vs@;
    proof { assert(vevs(s0)[0] == vev(s0[0])); }
    let (_, d) = x_split(&vs[0].bs)?;
    let vt = match d { Some(d) => d, None => return unsup() };
    let f = x_vt_word(mem, &vt, idx)?;
    let j = x_fun_at(c, &f)?;
    let v = XEV { ty: vs[0].ty, bs: x_part(&vs[0].bs, 0, 8) };
    vs.set(0, v);
    proof { assert(vevs(vs@) =~= vevs(s0).update(0, vev(v))); }
    Ok(j)
}

pub open spec fn r_tgt(r: X<XTgt>, s: Result<Tgt, Er>) -> bool { match r { Ok(t) => s == Ok::<Tgt, Er>(vtgt(t)), Err(h) => herr(h, s) } }

fn x_target_fn<'a>(c: &Cx<'a>, mem: &XMem, func: &XEV, vs: Vec<XEV>) -> (r: X<XTgt<'a>>)
    requires st_ok(*c, *mem), rigid(*c.m, func.ty) is Some, rigid(*c.m, func.ty)->Some_0 is FnDef,
    ensures r_tgt(r, target_of(*c.m, ev(c.env), mem.g@, vev(*func), vevs(vs@))),
{
    hide(devirt);
    hide(untuple);
    let k = match x_call_ix(c, func.ty) { Some(k) => k, None => return unsup() };
    let id = match c.m.calls[k].resolved { Some(id) => id, None => return unsup() };
    let j = match t_inst_idx(c.m, &c.tb, id) { Some(j) => j, None => return unsup() };
    let x = &c.m.insts[j];
    let g = Some(&c.m.calls[k].args);
    let ghost s0 = vevs(vs@);
    let mut vs = vs;
    if x_rust_call(x) {
        let ghost v0 = vs@;
        match vs.pop() {
            Some(v) => {
                proof { assert(vevs(v0).last() == vev(v)); assert(vevs(vs@) =~= vevs(v0).drop_last()); }
                x_untuple(c, &v, &mut vs)?;
            },
            None => return unsup(),
        }
    }
    match &x.kind {
        InstanceKind::Virtual { idx } => { let i = x_devirt(c, mem, *idx, &mut vs)?; Ok(XTgt { j: i, vs, g }) },
        _ => Ok(XTgt { j, vs, g }),
    }
}

/// `target_of`.
pub fn x_target_of<'a>(c: &Cx<'a>, mem: &XMem, func: &XEV, vs: Vec<XEV>) -> (r: X<XTgt<'a>>)
    requires st_ok(*c, *mem),
    ensures r_tgt(r, target_of(*c.m, ev(c.env), mem.g@, vev(*func), vevs(vs@))),
{
    match x_rigid(c, func.ty) {
        Some(RigidTy::FnDef(_, _)) => x_target_fn(c, mem, func, vs),
        Some(RigidTy::FnPtr(_)) => match x_dec_pv_all(&func.bs) {
            Some(p) => {
                if x_call_ix(c, func.ty).is_some() { return unsup(); }
                let j = x_fun_at(c, &p)?;
                if x_rust_call(&c.m.insts[j]) {
                    let mut ws: Vec<XEV> = Vec::new();
                    let bs: Vec<XB> = Vec::new();
                    ws.push(XEV { ty: func.ty, bs });
                    let mut vs = vs;
                    let ghost v0 = vs@;
                    ws.append(&mut vs);
                    proof { assert(vbs(bs@) =~= seq![]); assert(vevs(ws@) =~= seq![EV { ty: func.ty, bs: seq![] }] + vevs(v0)); }
                    Ok(XTgt { j, vs: ws, g: None })
                } else { Ok(XTgt { j, vs, g: None }) }
            },
            None => ub(Uk::Invalid),
        },
        _ => unsup(),
    }
}

// ------------------------------------------------------------------ configurations

/// A configuration; `last` is the instance and block of the last step, for reports.
pub struct XCfg { pub mem: XMem, pub stk: Vec<XFr>, pub io: Vec<(XCall, XRet)>, pub last: (usize, usize) }

pub open spec fn vstk(s: Seq<XFr>) -> Seq<EFr> { Seq::new(s.len(), |i: int| vfr(s[i])) }

pub open spec fn vcfg(c: XCfg) -> Cfg { Cfg { mem: c.mem.g@, stk: vstk(c.stk@), io: vio(c.io@) } }

/// How a step ends the run, other than by `EOut::Stop`.
pub enum XEnd { Ret(Vec<XB>), Exit }

pub type XS = X<Option<XEnd>>;

/// What a step's mirror claims: `Ok(None)` is a new configuration.
pub open spec fn r_st(r: XS, x: XCfg, c0: Cfg, s: St) -> bool {
    match r {
        Ok(None) => s == St::Go(vcfg(x)),
        Ok(Some(XEnd::Ret(bs))) => s == St::Halt(EOut::Ret(vbs(bs@), x.mem.g@, vio(x.io@))),
        Ok(Some(XEnd::Exit)) => s == St::Halt(EOut::Exit(vio(x.io@))),
        Err(Halt::E(e)) => s == stop(c0, e),
        Err(Halt::Gave) => true,
    }
}

/// `x` is `c0` without its last frame, its memory aside.
pub open spec fn popped(c: Cx, x: XCfg, c0: Cfg) -> bool { st_ok(c, x.mem) && c0.stk.len() == x.stk@.len() + 1 && c0.stk.drop_last() == vstk(x.stk@) && c0.io == vio(x.io@) }

proof fn lemma_push(s: Seq<XFr>, f: XFr, stk: Seq<EFr>, g: EFr)
    requires stk.len() == s.len() + 1, stk.drop_last() == vstk(s), g == vfr(f),
    ensures vstk(s.push(f)) == stk.update(stk.len() - 1, g),
{
    assert forall|i: int| 0 <= i < s.len() implies stk[i] == vfr(s[i]) by { assert(stk.drop_last()[i] == vstk(s)[i]); };
    assert(vstk(s.push(f)) =~= stk.update(stk.len() - 1, g));
}

/// `at`.
fn x_at(c: &Cx, x: &mut XCfg, fr: XFr, k: usize, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0),
    ensures r matches Ok(None), st_ok(*c, final(x).mem), r_st(r, *final(x), c0, at(c0, old(x).mem.g@, vfr(fr), k as nat)),
{
    let mut fr = fr;
    fr.bb = k;
    proof { lemma_push(x.stk@, fr, c0.stk, vfr(fr)); }
    x.stk.push(fr);
    Ok(None)
}

fn x_call_leaf(c: &Cx, x: &mut XCfg, fr: XFr, l: &Leaf, t: XTgt, dest: Option<XPl>, next: Option<usize>, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0), t.j < c.m.insts@.len(), !(panics(c.m.insts@[t.j as int]) && next is None), leaf_of(c.m.insts@[t.j as int]) == Some(*l),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), c0, call(*c.m, ev(c.env), c0, old(x).mem.g@, vfr(fr), vtgt(t), vopl(dest), onat(next))),
{
    hide(cx_ok);
    hide(mem_ok);
    hide(log_ok);
    hide(at);
    hide(leaf);
    hide(set);
    hide(enter);
    hide(leaf_of);
    hide(panics);
    let rt = match &dest { Some(d) => d.ty, None => 0 };
    let bs = match x_leaf(c, &mut x.mem, &mut x.io, l, t.g, &t.vs, rt)? { XL::Exit => return Ok(Some(XEnd::Exit)), XL::Val(bs) => bs };
    let d = match &dest { Some(d) => d, None => return unsup() };
    let k = match next { Some(k) => k, None => return ub(Uk::Unreachable) };
    x_set(c, &mut x.mem, d, &bs)?;
    x_at(c, x, fr, k, Ghost(Cfg { io: vio(x.io@), ..c0 }))
}

/// `call`.
fn x_call(c: &Cx, x: &mut XCfg, fr: XFr, t: XTgt, dest: Option<XPl>, next: Option<usize>, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), c0, call(*c.m, ev(c.env), c0, old(x).mem.g@, vfr(fr), vtgt(t), vopl(dest), onat(next))),
{
    hide(leaf);
    hide(enter);
    hide(leaf_of);
    hide(panics);
    if t.j >= c.m.insts.len() { return unsup(); }
    let y = &c.m.insts[t.j];
    if next.is_none() && x_panics(y) { return Err(Halt::E(Er::Panic)); }
    if let Some(l) = x_leaf_of(y) { return x_call_leaf(c, x, fr, &l, t, dest, next, Ghost(c0)); }
    match (&y.kind, &y.body) {
        (InstanceKind::Item | InstanceKind::Shim, Some(b)) => {
            let f1 = x_enter(c, &mut x.mem, t.j, b, t.vs, dest, next)?;
            proof {
                lemma_push(x.stk@, fr, c0.stk, vfr(fr));
                assert(vstk(x.stk@.push(fr).push(f1)) =~= vstk(x.stk@.push(fr)).push(vfr(f1)));
            }
            x.stk.push(fr);
            x.stk.push(f1);
            Ok(None)
        },
        _ => unsup(),
    }
}

/// `kill_all`, of all of them.
fn x_kill_all(mem: &mut XMem, ids: &Vec<u32>)
    requires mem_ok(*old(mem)),
    ensures mem_ok(*final(mem)), final(mem).strict == old(mem).strict, final(mem).g@.log == old(mem).g@.log, final(mem).g@ == kill_all(old(mem).g@, vlocs(ids@), ids@.len()),
{
    let ghost g = mem.g@;
    let mut k: usize = 0;
    while k < ids.len()
        invariant k <= ids@.len(), mem_ok(*mem), mem.strict == old(mem).strict, mem.g@.log == g.log, mem.g@ == kill_all(g, vlocs(ids@), k as nat),
        decreases ids.len() - k,
    {
        x_kill(mem, ids[k] as usize);
        k += 1;
    }
}

/// `ret`.
fn x_ret(c: &Cx, x: &mut XCfg, b: &Body, fr: XFr, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), c0, ret(*c.m, ev(c.env), c0, *b, old(x).mem.g@, vfr(fr))),
{
    hide(get);
    hide(set);
    hide(muts_ok);
    hide(kill_all);
    let p0 = x_loc_pl(b, &x.mem, &fr, 0)?;
    let v = x_get(c, &x.mem, &p0)?;
    x_kill_all(&mut x.mem, &fr.locs);
    if c.env.strict && !x_muts_ok(c, &x.mem, &fr.muts)? { return ub(Uk::Inactive); }
    if x.stk.len() == 0 { return Ok(Some(XEnd::Ret(v.bs))); }
    if let Some(d) = &fr.dest {
        if d.ty != b.locals[0].ty { return ub(Uk::Abi); }
        x_set(c, &mut x.mem, d, &v.bs)?;
    }
    let k = match fr.next { Some(k) => k, None => return ub(Uk::Unreachable) };
    let ghost s0 = x.stk@;
    match x.stk.pop() {
        Some(mut f) => {
            let ghost f0 = f;
            f.bb = k;
            proof {
                let s = c0.stk.drop_last();
                assert(s == vstk(s0));
                assert(s.last() == vfr(f0));
                assert(vstk(s0.drop_last().push(f)) =~= s.update(s.len() - 1, vfr(f)));
            }
            x.stk.push(f);
            Ok(None)
        },
        None => Err(Halt::Gave),
    }
}

fn one(v: XEV) -> (r: Vec<XEV>)
    ensures vevs(r@) == seq![vev(v)],
{
    let mut vs = Vec::new();
    vs.push(v);
    proof { assert(vevs(vs@) =~= seq![vev(v)]); }
    vs
}

/// `drop`.
fn x_drop(c: &Cx, x: &mut XCfg, fr: XFr, pl: XPl, k: usize, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), c0, crate::sem_eff_run::drop(*c.m, ev(c.env), c0, old(x).mem.g@, vfr(fr), vpl(pl), k as nat)),
{
    hide(call);
    hide(at);
    hide(fun_at);
    hide(vt_word);
    if matches!(x_rigid(c, pl.ty), Some(RigidTy::Dynamic(_, _))) {
        let vt = match &pl.meta { Some(vt) => vt, None => return unsup() };
        let f = x_vt_word(&x.mem, vt, 0)?;
        if f.addr == 0 { return x_at(c, x, fr, k, Ghost(c0)); }
        let j = x_fun_at(c, &f)?;
        return x_call(c, x, fr, XTgt { j, vs: one(XEV { ty: pl.ty, bs: x_enc_pv(&pl.p) }), g: None }, None, Some(k), Ghost(c0));
    }
    match t_drop_row(c.m, &c.tb, pl.ty) {
        Some(d) => if d.empty { x_at(c, x, fr, k, Ghost(c0)) } else {
            match t_inst_idx(c.m, &c.tb, d.glue) {
                Some(j) => x_call(c, x, fr, XTgt { j, vs: one(XEV { ty: pl.ty, bs: x_enc_pair(&pl.p, &pl.meta) }), g: None }, None, Some(k), Ghost(c0)),
                None => unsup(),
            }
        },
        None => unsup(),
    }
}

// ------------------------------------------------------------------ terminators

#[verifier::loop_isolation(false)]
fn x_pick_bb(t: &SwitchTargets, v: u128) -> (r: usize)
    ensures r as nat == crate::sem_eff_run::pick(*t, v),
{
    broadcast use lemma_find_spec;
    let mut k: usize = 0;
    while k < t.branches.len()
        invariant k <= t.branches@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] t.branches@[j]).0 != v,
        decreases t.branches.len() - k,
    {
        if t.branches[k].0 == v { return t.branches[k].1; }
        k += 1;
    }
    t.otherwise
}

/// What `term` evaluates for a call: the callee and the place of the result.
pub open spec fn callee(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dst: Place) -> Result<(Tgt, Pl), Er> {
    match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dst)) {
        (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) { Ok(g) => Ok((g, d)), Err(r) => Err(r) },
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        (_, _, Err(r)) => Err(r),
    }
}

fn x_callee<'a>(c: &Cx<'a>, b: &Body, mem: &XMem, fr: &XFr, func: &Operand, args: &Vec<Operand>, dst: &Place) -> (r: X<(XTgt<'a>, XPl)>)
    requires st_ok(*c, *mem),
    ensures ({ let s = callee(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *func, args@, *dst); match r { Ok((g, d)) => s == Ok::<(Tgt, Pl), Er>((vtgt(g), vpl(d))), Err(h) => herr(h, s) } }),
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    let f = x_oper(c, b, mem, fr, func)?;
    let vs = x_opers(c, b, mem, fr, args)?;
    let d = x_place(c, b, mem, fr, dst)?;
    Ok((x_target_of(c, mem, &f, vs)?, d))
}

/// The integer in an operand.
pub open spec fn cond_of(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand) -> Result<u128, Er> {
    match oper(m, e, b, mem, fr, x) { Ok(v) => int_val(v.bs), Err(r) => Err(r) }
}

fn x_cond(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, x: &Operand) -> (r: X<u128>)
    requires st_ok(*c, *mem),
    ensures ({ let s = cond_of(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *x); match r { Ok(v) => s == Ok::<u128, Er>(v), Err(h) => herr(h, s) } }),
{
    hide(oper);
    let v = x_oper(c, b, mem, fr, x)?;
    x_int_val(&v.bs)
}

/// `term`.
pub fn x_term(c: &Cx, x: &mut XCfg, b: &Body, fr: XFr, t: &TerminatorKind, Ghost(c0): Ghost<Cfg>) -> (r: XS)
    requires popped(*c, *old(x), c0),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), c0, term(*c.m, ev(c.env), c0, *b, old(x).mem.g@, vfr(fr), *t)),
{
    hide(cx_ok);
    hide(mem_ok);
    hide(log_ok);
    hide(vstk);
    hide(vio);
    hide(vfr);
    hide(at);
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(ret);
    hide(crate::sem_eff_run::drop);
    hide(call);
    match t {
        TerminatorKind::Goto { target } => x_at(c, x, fr, *target, Ghost(c0)),
        TerminatorKind::SwitchInt { discr, targets } => {
            let n = x_cond(c, b, &x.mem, &fr, discr)?;
            x_at(c, x, fr, x_pick_bb(targets, n), Ghost(c0))
        },
        TerminatorKind::Return => x_ret(c, x, b, fr, Ghost(c0)),
        TerminatorKind::Unreachable => ub(Uk::Unreachable),
        TerminatorKind::Drop { place, target, .. } => { let pl = x_place(c, b, &x.mem, &fr, place)?; x_drop(c, x, fr, pl, *target, Ghost(c0)) },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            let (g, d) = x_callee(c, b, &x.mem, &fr, func, args, destination)?;
            x_call(c, x, fr, g, Some(d), *target, Ghost(c0))
        },
        TerminatorKind::Assert { cond, expected, target, .. } => {
            let n = x_cond(c, b, &x.mem, &fr, cond)?;
            if (n != 0) == *expected { x_at(c, x, fr, *target, Ghost(c0)) } else { Err(Halt::E(Er::Panic)) }
        },
        TerminatorKind::Abort => Err(Halt::E(Er::Panic)),
        TerminatorKind::Resume | TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => unsup(),
    }
}

// ------------------------------------------------------------------ steps and runs

/// **One step.** After an error the configuration is spent.
pub fn x_step(c: &Cx, x: &mut XCfg) -> (r: XS)
    requires st_ok(*c, old(x).mem),
    ensures r is Ok ==> st_ok(*c, final(x).mem), r_st(r, *final(x), vcfg(*old(x)), step(*c.m, ev(c.env), vcfg(*old(x)))),
{
    hide(stmts);
    hide(term);
    let ghost c0 = vcfg(*x);
    let ghost s0 = x.stk@;
    let mut fr = match x.stk.pop() { Some(f) => f, None => return unsup() };
    proof { assert(c0.stk.last() == vfr(fr)); assert(c0.stk.drop_last() =~= vstk(x.stk@)); }
    x.last = (fr.inst, fr.bb);
    if fr.inst >= c.m.insts.len() { return unsup(); }
    let b = match &c.m.insts[fr.inst].body { Some(b) => b, None => return unsup() };
    if fr.bb >= b.blocks.len() { return unsup(); }
    let k = &b.blocks[fr.bb];
    x_stmts(c, b, &mut x.mem, &mut fr, &k.statements)?;
    x_term(c, x, b, fr, &k.terminator.kind, Ghost(c0))
}

/// How a run ends. `Gave`: a number past the twin's types, or something it does not compute; nothing is known then.
pub enum XOut { Ret(Vec<XB>), Exit, Stop(Er), Fuel, Gave }

pub open spec fn r_out(r: XOut, x: XCfg, s: EOut) -> bool {
    match r {
        XOut::Ret(bs) => s == EOut::Ret(vbs(bs@), x.mem.g@, vio(x.io@)),
        XOut::Exit => s == EOut::Exit(vio(x.io@)),
        XOut::Stop(e) => s matches EOut::Stop(f, _) && f == e,
        XOut::Fuel => s == EOut::Fuel(vio(x.io@)),
        XOut::Gave => true,
    }
}

/// `run`.
#[verifier::loop_isolation(false)]
pub fn x_run(c: &Cx, x: &mut XCfg, n: u64) -> (r: XOut)
    requires st_ok(*c, old(x).mem),
    ensures r_out(r, *final(x), run(*c.m, ev(c.env), vcfg(*old(x)), n as nat)),
{
    hide(step);
    let ghost c0 = vcfg(*x);
    let mut k: u64 = n;
    while k > 0
        invariant k <= n, st_ok(*c, x.mem), run(*c.m, ev(c.env), vcfg(*x), k as nat) == run(*c.m, ev(c.env), c0, n as nat),
        decreases k,
    {
        match x_step(c, x) {
            Ok(None) => {},
            Ok(Some(XEnd::Ret(bs))) => return XOut::Ret(bs),
            Ok(Some(XEnd::Exit)) => return XOut::Exit,
            Err(Halt::E(e)) => return XOut::Stop(e),
            Err(Halt::Gave) => return XOut::Gave,
        }
        k -= 1;
    }
    XOut::Fuel
}

/// `prog_run`, with the last configuration.
pub fn x_prog_run(c: &Cx, i: usize, n: u64) -> (r: (XOut, Option<XCfg>))
    requires cx_ok(*c),
    ensures match r { (o, Some(x)) => r_out(o, x, prog_run(*c.m, ev(c.env), i as nat, n as nat)), (o, None) => o is Gave || (o matches XOut::Stop(e) && prog_run(*c.m, ev(c.env), i as nat, n as nat) == EOut::Stop(e, seq![])) },
{
    hide(run);
    hide(enter);
    hide(glob_mem);
    if i >= c.m.insts.len() { return (XOut::Stop(Er::Unsup), None); }
    let y = &c.m.insts[i];
    let b = match (&y.kind, &y.body) { (InstanceKind::Item | InstanceKind::Shim, Some(b)) => b, _ => return (XOut::Stop(Er::Unsup), None) };
    let mut mem = match x_glob_mem(c) { Some(mem) => mem, None => return (XOut::Gave, None) };
    let vs: Vec<XEV> = Vec::new();
    proof { assert(vevs(vs@) =~= seq![]); }
    let f = match x_enter(c, &mut mem, i, b, vs, None, None) { Ok(f) => f, Err(Halt::E(e)) => return (XOut::Stop(e), None), Err(Halt::Gave) => return (XOut::Gave, None) };
    let mut stk = Vec::new();
    stk.push(f);
    let io: Vec<(XCall, XRet)> = Vec::new();
    let mut x = XCfg { mem, stk, io, last: (i, 0) };
    proof { assert(vstk(x.stk@) =~= seq![vfr(f)]); assert(vio(x.io@) =~= seq![]); }
    let o = x_run(c, &mut x, n);
    (o, Some(x))
}

} // verus!
