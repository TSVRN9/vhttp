//! The executable twin of `sem_eff`, part four: the dump's allocations, places and operands (`sem_eff_ev`).
#[cfg(verus_keep_ghost)]
use crate::eval_tab::*;
use crate::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, find, layout, offs_of, rigid, tfuel};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xb::*;
use crate::sem_eff_xm::*;
use crate::sem_eff_xt::*;
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// What every evaluation needs: a good context, a good memory, one strictness.
pub open spec fn st_ok(c: Cx, mem: XMem) -> bool { cx_ok(c) && mem_ok(mem) && log_ok(mem.g@.log) && mem.strict == c.env.strict }

// ------------------------------------------------------------------ places and frames

pub struct XPl { pub p: XPV, pub meta: Option<XPV>, pub ty: Ty, pub var: Option<usize>, pub bad: bool }

pub open spec fn vpl(x: XPl) -> Pl { Pl { p: vpv(x.p), meta: vopv(x.meta), ty: x.ty, var: onat(x.var), bad: x.bad } }

pub open spec fn vopl(o: Option<XPl>) -> Option<Pl> { match o { Some(p) => Some(vpl(p)), None => None } }

pub struct XFr { pub inst: usize, pub bb: usize, pub locs: Vec<u32>, pub muts: Vec<Option<XPV>>, pub dest: Option<XPl>, pub next: Option<usize> }

pub open spec fn vlocs(s: Seq<u32>) -> Seq<nat> { Seq::new(s.len(), |i: int| s[i] as nat) }

pub open spec fn vmuts(s: Seq<Option<XPV>>) -> Seq<Option<PV>> { Seq::new(s.len(), |i: int| vopv(s[i])) }

pub open spec fn vfr(f: XFr) -> EFr {
    EFr { inst: f.inst as nat, bb: f.bb as nat, locs: vlocs(f.locs@), muts: vmuts(f.muts@), dest: vopl(f.dest), next: onat(f.next) }
}

/// What a place mirror claims.
pub open spec fn r_pl(r: X<XPl>, s: Result<Pl, Er>) -> bool { match r { Ok(p) => s == Ok::<Pl, Er>(vpl(p)), Err(h) => herr(h, s) } }

pub open spec fn r_ev(r: X<XEV>, s: Result<EV, Er>) -> bool { match r { Ok(v) => s == Ok::<EV, Er>(vev(v)), Err(h) => herr(h, s) } }

pub open spec fn r_bs(r: X<Vec<XB>>, s: Result<Seq<AB>, Er>) -> bool { match r { Ok(v) => s == Ok::<Seq<AB>, Er>(vbs(v@)), Err(h) => herr(h, s) } }

pub open spec fn r_mem(r: X<()>, mem: XMem, s: Result<Mem, Er>) -> bool { match r { Ok(_) => s == Ok::<Mem, Er>(mem.g@), Err(h) => herr(h, s) } }

// ------------------------------------------------------------------ global memory

pub fn x_alloc_row(c: &Cx, id: AllocId) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures onat(r) == alloc_row(*c.m, id), r matches Some(i) ==> i < c.m.allocs@.len(),
{
    broadcast use lemma_find_spec;
    reveal(tab_allocs);
    let r = if id < c.tb.allocs.len() { c.tb.allocs[id] } else { None };
    proof { if (id as int) >= c.tb.allocs@.len() { lemma_find(c.m.allocs@, |r: AllocRow| r.id == id, c.m.allocs@.len()); } }
    r
}

pub fn x_glob(c: &Cx, k: usize) -> (r: u64)
    ensures r as nat == (ev(c.env).glob)(k as nat),
{
    if k < c.env.globs.len() { c.env.globs[k] } else { 0 }
}

pub fn x_func(i: usize) -> (r: Option<u64>)
    ensures r matches Some(a) ==> a as nat == fun_addr(i),
{
    if i < 0x1000_0000 { Some(0x1_0000 + 16 * i as u64) } else { None }
}

pub fn x_glob_pv(c: &Cx, k: usize) -> (r: X<XPV>)
    requires cx_ok(*c), k < c.m.allocs@.len(),
    ensures r matches Ok(p) ==> vpv(p) == glob_pv(*c.m, ev(c.env), k as nat), r matches Err(h) ==> h is Gave,
{
    if k >= 0xffff_ffff { return Err(Halt::Gave); }
    let fz = match &c.m.allocs[k].alloc { GlobalAlloc::Memory(a) => !matches!(a.mutability, Mutability::Mut), _ => false };
    Ok(XPV { addr: x_glob(c, k), prov: Some(XProv::Obj { id: k as u32, since: if fz { 1 } else { 0 }, gd: None }) })
}

pub fn x_fn_alloc(j: &Json) -> (r: Option<InstanceDef>)
    ensures r == fn_alloc(*j),
{
    match x_jget(j, b"def") { Some(Json::Num(false, d)) => if *d <= usize::MAX as u128 { Some(*d as usize) } else { None }, _ => None }
}

/// `alloc_pv`.
pub fn x_alloc_pv(c: &Cx, id: AllocId) -> (r: X<Option<XPV>>)
    requires cx_ok(*c),
    ensures r matches Ok(p) ==> vopv(p) == alloc_pv(*c.m, ev(c.env), id), r matches Err(h) ==> h is Gave,
{
    let k = match x_alloc_row(c, id) { Some(k) => k, None => return Ok(None) };
    match &c.m.allocs[k].alloc {
        GlobalAlloc::Memory(_) => Ok(Some(x_glob_pv(c, k)?)),
        GlobalAlloc::Function(j) => match x_fn_alloc(j) {
            Some(i) => match x_func(i) { Some(a) => Ok(Some(XPV { addr: a, prov: Some(XProv::Fun(i)) })), None => Err(Halt::Gave) },
            None => Ok(None),
        },
        GlobalAlloc::VTable(_, _) => if k < c.m.allocs.len() - 1 && matches!(c.m.allocs[k + 1].alloc, GlobalAlloc::Memory(_)) { Ok(Some(x_glob_pv(c, k + 1)?)) } else { Ok(None) },
        _ => Ok(None),
    }
}

proof fn lemma_le_none(a: Allocation, off: nat, n: nat, j: nat)
    requires j < n, crate::sem::byte_at(a, off + j) is None,
    ensures crate::sem::le(a, off, n) is None,
    decreases j,
{
    if j > 0 { lemma_le_none(a, off + 1, (n - 1) as nat, (j - 1) as nat); }
}

/// `le(a, off, 8)`.
fn x_le8(a: &Allocation, off: usize) -> (r: Option<u64>)
    requires off + 8 <= a.bytes@.len(),
    ensures onat64(r) == crate::sem::le(*a, off as nat, 8),
{
    let _ = a.bytes.len();
    let mut j: usize = 8;
    let mut v: u64 = 0;
    let ghost mut p: nat = 1;
    while j > 0
        invariant j <= 8, off + 8 <= a.bytes@.len() <= usize::MAX, crate::sem::le(*a, (off + j) as nat, (8 - j) as nat) == Some(v as nat),
            p == (if j == 8 { 1nat } else if j == 7 { 0x100 } else if j == 6 { 0x1_0000 } else if j == 5 { 0x100_0000 } else if j == 4 { 0x1_0000_0000 }
                else if j == 3 { 0x100_0000_0000 } else if j == 2 { 0x1_0000_0000_0000 } else if j == 1 { 0x100_0000_0000_0000 } else { 0x1_0000_0000_0000_0000 }), v < p,
        decreases j,
    {
        match a.bytes[off + j - 1] {
            Some(x) => { v = v * 256 + x as u64; proof { p = p * 256; } },
            None => { proof { lemma_le_none(*a, off as nat, 8, (j - 1) as nat); } return None; },
        }
        j -= 1;
    }
    Some(v)
}

fn x_prov_ok(a: &Allocation) -> (r: bool)
    ensures r == prov_ok(*a),
{
    let ps = &a.provenance.ptrs;
    let mut i: usize = 1;
    while i < ps.len()
        invariant 1 <= i, i <= ps@.len() || ps@.len() == 0, ps == a.provenance.ptrs, forall|j: int, k: int| 0 <= j < k < i && k < ps@.len() ==> (#[trigger] ps@[j]).0 + 8 <= (#[trigger] ps@[k]).0,
        decreases ps.len() - i,
    {
        if ps[i].0 < 8 || ps[i - 1].0 > ps[i].0 - 8 { proof { assert(!(ps@[i - 1].0 + 8 <= ps@[i as int].0)); } return false; }
        i += 1;
    }
    true
}

/// `alloc_bytes`.
pub fn x_alloc_bytes(c: &Cx, a: &Allocation) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, alloc_bytes(*c.m, ev(c.env), *a)),
{
    let ghost (m, e) = (*c.m, ev(c.env));
    if !x_prov_ok(a) { return unsup(); }
    let n = a.bytes.len();
    let ps = &a.provenance.ptrs;
    let mut out: Vec<XB> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while out.len() < n
        invariant out@.len() <= n, n == a.bytes@.len(), cx_ok(*c), m == *c.m, e == ev(c.env), ps == a.provenance.ptrs, prov_ok(*a), k <= ps@.len(),
            k < ps@.len() ==> ps@[k as int].0 >= out@.len(), k > 0 ==> ps@[k - 1].0 + 8 <= out@.len(),
            forall|i: nat| i < out@.len() ==> #[trigger] abyte(m, e, *a, i) == Some(vbs(out@)[i as int]),
        decreases n - out.len(),
    {
        let i = out.len();
        let ghost o0 = out@;
        if k < ps.len() && ps[k].0 == i {
            let (o, id) = ps[k];
            proof {
                assert forall|j: nat| i <= j < i + 8 implies #[trigger] prov_row(*a, j) == Some(k as nat) by {
                    lemma_find(ps@, |r: (usize, AllocId)| r.0 <= j && j < r.0 + 8, k as nat);
                };
            }
            let q = x_alloc_pv(c, id)?;
            if n - i < 8 {
                proof { lemma_le_none(*a, o as nat, 8, (n - i) as nat); assert(abyte(m, e, *a, i as nat) is None); }
                return unsup();
            }
            match (q, x_le8(a, o)) {
                (Some(p), Some(off)) => {
                    let mut b = x_enc(p.addr as u128 + off as u128, 8, &p.prov);
                    proof {
                        broadcast use lemma_enc;
                        assert(vbs(b@) == enc_pv(PV { addr: vpv(p).addr + off as nat, prov: vpv(p).prov }));
                        assert(vbs(b@).len() == 8);
                    }
                    let ghost b0 = b@;
                    out.append(&mut b);
                    proof {
                        assert forall|j: nat| j < out@.len() implies #[trigger] abyte(m, e, *a, j) == Some(vbs(out@)[j as int]) by {
                            if j < i { assert(abyte(m, e, *a, j) == Some(vbs(o0)[j as int])); } else { assert(prov_row(*a, j) == Some(k as nat)); assert(out@[j as int] == b0[j - i]); assert(vbs(b0)[j - i] == vb(b0[j - i])); }
                        };
                        if k + 1 < ps@.len() { assert(ps@[k as int].0 + 8 <= ps@[k + 1].0); }
                    }
                    k += 1;
                },
                _ => { proof { assert(abyte(m, e, *a, i as nat) is None); } return unsup(); },
            }
        } else {
            proof {
                let p = |r: (usize, AllocId)| r.0 <= i as nat && (i as nat) < r.0 + 8;
                assert forall|l: int| 0 <= l < ps@.len() implies !p(#[trigger] ps@[l]) by {
                    if l < k - 1 { assert(ps@[l].0 + 8 <= ps@[k - 1].0); } else if l > k { assert(ps@[k as int].0 + 8 <= ps@[l].0); }
                };
                lemma_find(ps@, p, ps@.len());
                assert(prov_row(*a, i as nat) is None);
            }
            out.push(match a.bytes[i] { Some(x) => XB::By(x, None), None => XB::Un });
            proof {
                assert forall|j: nat| j < out@.len() implies #[trigger] abyte(m, e, *a, j) == Some(vbs(out@)[j as int]) by {
                    if j < i { assert(abyte(m, e, *a, j) == Some(vbs(o0)[j as int])); }
                };
            }
        }
    }
    proof { assert(vbs(out@) =~= Seq::new(a.bytes@.len(), |i: int| abyte(m, e, *a, i as nat)->Some_0)); }
    Ok(out)
}

/// `glob_mem`: an allocation past the address space, or a number of them past `u32`, gives nothing.
pub fn x_glob_mem(c: &Cx) -> (r: Option<XMem>)
    requires cx_ok(*c),
    ensures r matches Some(mem) ==> st_ok(*c, mem) && mem.g@ == glob_mem(*c.m, ev(c.env)),
{
    let ghost (m, e) = (*c.m, ev(c.env));
    let mut mem = x_empty(c.env.strict);
    let mut k: usize = 0;
    while k < c.m.allocs.len()
        invariant k <= c.m.allocs@.len(), st_ok(*c, mem), m == *c.m, e == ev(c.env), mem.g@.log == Seq::<Wr>::empty(), mem.g@.maps == Seq::<(nat, nat)>::empty(), mem.g@.objs.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] mem.g@.objs[j] == glob_obj(m, e, j as nat),
        decreases c.m.allocs.len() - k,
    {
        let bs = match &c.m.allocs[k].alloc {
            GlobalAlloc::Memory(a) => match x_alloc_bytes(c, a) { Ok(bs) => Some((bs, a.align, matches!(a.mutability, Mutability::Mut))), Err(Halt::Gave) => return None, Err(Halt::E(_)) => None },
            _ => None,
        };
        match bs {
            Some((bs, al, wr)) => {
                let a = x_glob(c, k);
                if a as u128 + bs.len() as u128 > 0xffff_ffff_ffff_ffff { return None; }
                if x_add(&mut mem, a, al, OKind::Global, wr, bs).is_err() { return None; }
            },
            None => if x_add_dead(&mut mem, Ghost(glob_obj(m, e, k as nat))).is_err() { return None; },
        }
        k += 1;
    }
    proof { assert(mem.g@.objs =~= glob_mem(m, e).objs); }
    Some(mem)
}

// ------------------------------------------------------------------ typed access

/// The strict check of the enums a pointer was projected through.
pub fn x_inactive(c: &Cx, mem: &XMem, p: &XPV) -> (r: X<()>)
    requires st_ok(*c, *mem),
    ensures match r { Ok(_) => !(c.env.strict && !gd_ok(*c.m, mem.g@, vpv(*p))), Err(h) => h is Gave || (h == Halt::E(Er::Ub(Uk::Inactive)) && c.env.strict && !gd_ok(*c.m, mem.g@, vpv(*p))) },
{
    if c.env.strict { if !x_gd_ok(c, mem, p)? { return ub(Uk::Inactive); } }
    Ok(())
}

/// `stripped`.
fn x_stripped(bs: &Vec<XB>, off: usize, x: &Vec<XB>) -> (r: bool)
    requires off + x@.len() <= bs@.len(),
    ensures r == stripped(vbs(bs@).subrange(off as int, off + x@.len()), vbs(x@)),
{
    let ghost u = vbs(bs@).subrange(off as int, off + x@.len());
    let (mut i, z) = (0, bs.len());
    while i < x.len()
        invariant
            0 <= i <= x@.len(), off + x@.len() <= z, z == bs@.len(), u == vbs(bs@).subrange(off as int, off + x@.len()),
            forall|k: int| 0 <= k < i ==> !loses(#[trigger] u[k], vbs(x@)[k]),
        decreases x@.len() - i,
    {
        proof { assert(u[i as int] == vb(bs@[off + i])); assert(vbs(x@)[i as int] == vb(x@[i as int])); }
        if let (XB::By(_, Some(_)), XB::By(_, None)) = (&bs[off + i], &x[i]) { return true; }
        i += 1;
    }
    false
}

/// `as_nums`, with the bytes' own numbers.
fn x_as_nums(bs: &Vec<XB>, off: usize, x: &Vec<XB>) -> (r: Vec<XB>)
    requires off + x@.len() <= bs@.len(),
    ensures
        r@.len() == x@.len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] vb(r@[i]) == if loses(vb(bs@[off + i]), vb(x@[i])) { AB::By(vb(bs@[off + i])->By_0, None) } else { vb(bs@[off + i]) },
{
    let mut r: Vec<XB> = Vec::new();
    let (mut i, z) = (0, bs.len());
    while i < x.len()
        invariant
            0 <= i <= x@.len(), off + x@.len() <= z, z == bs@.len(), r@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] vb(r@[k]) == if loses(vb(bs@[off + k]), vb(x@[k])) { AB::By(vb(bs@[off + k])->By_0, None) } else { vb(bs@[off + k]) },
        decreases x@.len() - i,
    {
        let b = match (&bs[off + i], &x[i]) { (XB::By(v, Some(_)), XB::By(_, None)) => XB::By(*v, None), (b, _) => cp_b(b) };
        r.push(b);
        i += 1;
    }
    r
}

/// `get`.
pub fn x_get(c: &Cx, mem: &XMem, pl: &XPl) -> (r: X<XEV>)
    requires st_ok(*c, *mem),
    ensures r_ev(r, get(*c.m, ev(c.env), mem.g@, vpl(*pl))),
{
    let (n, al) = match x_szal(c, pl.ty) { Some(x) => x, None => return unsup() };
    if pl.bad { return ub(Uk::Align); }
    x_inactive(c, mem, &pl.p)?;
    let (id, off) = x_loc(c.env.strict, mem, &pl.p, n as u64, al)?;
    let bs = if n == 0 {
        let e: Vec<XB> = Vec::new();
        proof { assert(vbs(e@) =~= seq![]); }
        x_tnorm(c, pl.ty, &e)?
    } else {
        match &mem.objs[id as usize] { Some(o) => {
            let x = x_tnorm_at(c, pl.ty, &o.bytes, off, n)?;
            if c.env.num { if x_stripped(&o.bytes, off, &x) {
                let u = x_as_nums(&o.bytes, off, &x);
                proof {
                    let b = mem.g@.objs[id as int].bytes;
                    assert(vbs(u@) =~= as_nums(vbs(o.bytes@).subrange(off as int, off + n), vbs(x@), own_nums(mem.g@, vpv(pl.p))));
                }
                let y = x_tnorm(c, pl.ty, &u)?;
                if x_stripped(&u, 0, &y) { return ub(Uk::Invalid); }
                proof { assert(vbs(u@).subrange(0, n as int) =~= vbs(u@)); }
                return Ok(XEV { ty: pl.ty, bs: y });
            } }
            x
        }, None => return Err(Halt::Gave) }
    };
    Ok(XEV { ty: pl.ty, bs })
}

/// `set`.
pub fn x_set(c: &Cx, mem: &mut XMem, pl: &XPl, bs: &Vec<XB>) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), final(mem).objs@.len() == old(mem).objs@.len(), r_mem(r, *final(mem), set(*c.m, ev(c.env), old(mem).g@, vpl(*pl), vbs(bs@))),
{
    let (n, al) = match x_szal(c, pl.ty) { Some(x) => x, None => return unsup() };
    if bs.len() != n || pl.meta.is_some() { return unsup(); }
    x_inactive(c, mem, &pl.p)?;
    x_store(c.env.strict, mem, &pl.p, bs, al)?;
    x_inactive(c, mem, &pl.p)
}

// ------------------------------------------------------------------ places

pub fn x_loc_pl(b: &Body, mem: &XMem, fr: &XFr, x: usize) -> (r: X<XPl>)
    requires mem_ok(*mem),
    ensures r_pl(r, loc_pl(*b, mem.g@, vfr(*fr), x as nat)),
{
    if x < b.locals.len() && x < fr.locs.len() && (fr.locs[x] as usize) < mem.adr.len() {
        let id = fr.locs[x];
        Ok(XPl { p: x_obj_pv(mem.adr[id as usize], id), meta: None, ty: b.locals[x].ty, var: None, bad: false })
    } else { unsup() }
}

pub fn x_split(bs: &Vec<XB>) -> (r: X<(XPV, Option<XPV>)>)
    ensures match r { Ok((p, d)) => split_ptr(vbs(bs@)) == Ok::<(PV, Option<PV>), Er>((vpv(p), vopv(d))), Err(h) => herr(h, split_ptr(vbs(bs@))) },
{
    if bs.len() == 8 {
        match x_dec_pv_all(bs) { Some(p) => Ok((p, None)), None => ub(Uk::Invalid) }
    } else if bs.len() == 16 {
        match (x_dec_pv(bs, 0), x_dec_pv(bs, 8)) { (Some(p), Some(d)) => Ok((p, Some(d))), _ => ub(Uk::Invalid) }
    } else { unsup() }
}

/// `round`, when it is below `2^64`.
pub fn x_round(n: u64, al: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k as nat == round(n as nat, al as nat),
{
    if al == 0 { return Some(n); }
    let q = (n as u128 + al as u128 - 1) / al as u128;
    proof {
        let x = n + al - 1;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, al as int);
        assert(al * q == q * al) by (nonlinear_arith);
    }
    let k = q * al as u128;
    if k <= 0xffff_ffff_ffff_ffff { Some(k as u64) } else { None }
}

pub fn x_vt_word(mem: &XMem, vt: &XPV, i: usize) -> (r: X<XPV>)
    requires mem_ok(*mem),
    ensures match r { Ok(p) => vt_word(mem.g@, vpv(*vt), i as nat) == Ok::<PV, Er>(vpv(p)), Err(h) => herr(h, vt_word(mem.g@, vpv(*vt), i as nat)) },
{
    if i as u128 > 0x1000_0000 || vt.addr as u128 + 8 * i as u128 > 0xffff_ffff_ffff_ffff { return Err(Halt::Gave); }
    let p = XPV { addr: vt.addr + 8 * i as u64, prov: cp_op(&vt.prov) };
    let bs = x_load(false, mem, &p, 8, 8)?;
    match x_dec_pv_all(&bs) { Some(p) => Ok(p), None => ub(Uk::Invalid) }
}

pub open spec fn r_nn(r: X<(u64, u64)>, s: Result<(nat, nat), Er>) -> bool { match r { Ok((n, al)) => s == Ok::<(nat, nat), Er>((n as nat, al as nat)), Err(h) => herr(h, s) } }

/// `dsz`.
pub fn x_dsz(c: &Cx, mem: &XMem, t: Ty, meta: &Option<XPV>, fuel: usize) -> (r: X<(u64, u64)>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r_nn(r, dsz(*c.m, mem.g@, t, vopv(*meta), fuel as nat)),
    decreases fuel,
{
    let d = match meta { Some(d) => d, None => return match x_szal(c, t) { Some((n, al)) => Ok((n as u64, al)), None => unsup() } };
    let (r, l) = match (x_rigid(c, t), x_layout(c, t)) { (Some(r), Some(l)) => (r, l), _ => return unsup() };
    if fuel == 0 || l.abi_align == 0 { return unsup(); }
    match r {
        RigidTy::Dynamic(_, _) => {
            let n = x_vt_word(mem, d, 1)?;
            let al = x_vt_word(mem, d, 2)?;
            Ok((n.addr, al.addr))
        },
        RigidTy::Slice(_) | RigidTy::Str => match x_stride(c, t) {
            Some(z) => {
                proof { assert(d.addr * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires d.addr <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
                let n = d.addr as u128 * z as u128;
                if n > 0xffff_ffff_ffff_ffff { return Err(Halt::Gave); }
                Ok((n as u64, l.abi_align))
            },
            None => unsup(),
        },
        RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match (x_fld_tys(c, t, 0), x_offs_of(&l.fields)) {
            (Some(ts), Some(os)) => {
                let k = ts.len();
                if k == 0 || os.len() != k { return unsup(); }
                let (n, al) = x_dsz(c, mem, ts[k - 1], meta, fuel - 1)?;
                let o = match x_off_at(os, k - 1) { Some(o) => o, None => return unsup() };
                let a = if al > l.abi_align { al } else { l.abi_align };
                let b = match x_round(o as u64, al) { Some(b) => b, None => return Err(Halt::Gave) };
                if n > 0xffff_ffff_ffff_ffff - b { return Err(Halt::Gave); }
                match x_round(b + n, a) { Some(s) => Ok((s, a)), None => Err(Halt::Gave) }
            },
            _ => unsup(),
        },
        _ => unsup(),
    }
}

fn x_fld_is(c: &Cx, pl: &XPl, i: usize, ft: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == fld_is(*c.m, vpl(*pl), i as nat, ft),
{
    match x_fld_tys(c, pl.ty, match pl.var { Some(k) => k, None => 0 }) { Some(ts) => i < ts.len() && ts[i] == ft, None => false }
}

fn x_one_var(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == one_var(*c.m, t),
{
    match x_rigid(c, t) {
        Some(RigidTy::Adt(_, _)) => match x_row(c, t) { Some(a) => matches!(a.kind, AdtKind::Struct), None => false },
        Some(_) => true,
        None => false,
    }
}

pub fn x_is_union(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == is_union(*c.m, t),
{
    match x_rigid(c, t) { Some(RigidTy::Adt(_, _)) => match x_row(c, t) { Some(a) => matches!(a.kind, AdtKind::Union), None => false }, _ => false }
}

fn x_thin_ok(c: &Cx, pl: &XPl) -> (r: bool)
    requires cx_ok(*c),
    ensures r == thin_ok(*c.m, vpl(*pl)),
{
    pl.meta.is_some() || x_szal(c, pl.ty).is_some()
}

pub fn x_absent(l: &LayoutShape, k: usize) -> (r: bool)
    ensures r == absent(*l, k as nat),
{
    match &l.variants { VariantsShape::Single { index } => *index != k, VariantsShape::Empty => true, _ => false }
}

/// `fld_pl`.
pub fn x_fld_pl(c: &Cx, mem: &XMem, pl: XPl, i: usize, ft: Ty) -> (r: X<XPl>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r_pl(r, fld_pl(*c.m, mem.g@, vpl(pl), i as nat, ft)),
{
    let l = match x_layout(c, pl.ty) { Some(l) => l, None => return unsup() };
    let o = match pl.var {
        Some(k) => match x_var_offs(l, k) { Some(os) => x_off_at(os, i), None => None },
        None => match &l.fields {
            FieldsShape::Union(_) => if x_is_union(c, pl.ty) { Some(0) } else { None },
            FieldsShape::Arbitrary { .. } => if !x_one_var(c, pl.ty) || !matches!(l.variants, VariantsShape::Single { .. }) { None } else { match x_var_offs(l, 0) { Some(os) => x_off_at(os, i), None => None } },
            _ => None,
        },
    };
    let (o, fl) = match (o, x_layout(c, ft)) {
        (Some(o), Some(fl)) => (o, fl),
        _ => return match pl.var { Some(k) => if x_absent(l, k) { ub(Uk::Invalid) } else { unsup() }, None => unsup() },
    };
    if !x_fld_is(c, &pl, i, ft) || !x_thin_ok(c, &pl) || fl.abi_align > l.abi_align { return unsup(); }
    let uns = x_unsz(fl);
    let al = if uns { x_dsz(c, mem, ft, &pl.meta, c.fuel)?.1 } else { 1 };
    let d = match x_round(o as u64, al) { Some(d) => d, None => return Err(Halt::Gave) };
    let base = match pl.var { Some(k) => x_guard(mem, &pl.p, pl.ty, k), None => pl.p };
    let p = x_shift(mem, &base, d as i128)?;
    Ok(XPl { p, meta: if uns { pl.meta } else { None }, ty: ft, var: None, bad: pl.bad })
}

pub fn x_pl_len(c: &Cx, pl: &XPl) -> (r: X<u64>)
    requires cx_ok(*c),
    ensures match r { Ok(n) => pl_len(*c.m, vpl(*pl)) == Ok::<nat, Er>(n as nat), Err(h) => herr(h, pl_len(*c.m, vpl(*pl))) },
{
    match &pl.meta { Some(d) => Ok(d.addr), None => match x_arr_len(c, pl.ty) { Some(n) => Ok(n), None => unsup() } }
}

/// `n * z` as a displacement.
fn x_disp(n: u64, z: usize) -> (r: Option<i128>)
    ensures r matches Some(d) ==> d == n * z,
{
    proof { assert(n * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires n <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
    let d = n as u128 * z as u128;
    if d <= 0xffff_ffff_ffff_ffff { Some(d as i128) } else { None }
}

pub fn x_elem_pl(c: &Cx, mem: &XMem, pl: &XPl, i: u64) -> (r: X<XPl>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r_pl(r, elem_pl(*c.m, mem.g@, vpl(*pl), i as nat)),
{
    let n = x_pl_len(c, pl)?;
    let (e, z) = match x_elem(c, pl.ty) { Some(x) => x, None => return unsup() };
    if !x_thin_ok(c, pl) { return unsup(); }
    if i >= n { return ub(Uk::Index); }
    let d = match x_disp(i, z) { Some(d) => d, None => return Err(Halt::Gave) };
    let p = x_shift(mem, &pl.p, d)?;
    Ok(XPl { p, meta: None, ty: e, var: None, bad: pl.bad })
}

pub fn x_pl_active(c: &Cx, mem: &XMem, pl: &XPl) -> (r: X<usize>)
    requires st_ok(*c, *mem),
    ensures match r { Ok(k) => pl_active(*c.m, ev(c.env), mem.g@, vpl(*pl)) == Ok::<nat, Er>(k as nat), Err(h) => herr(h, pl_active(*c.m, ev(c.env), mem.g@, vpl(*pl))) },
{
    let (n, al) = match x_szal(c, pl.ty) { Some(x) => x, None => return unsup() };
    x_inactive(c, mem, &pl.p)?;
    let (id, off) = x_loc(c.env.strict, mem, &pl.p, n as u64, al)?;
    if n == 0 {
        let e: Vec<XB> = Vec::new();
        proof { assert(vbs(e@) =~= seq![]); assert(vbs(e@).subrange(0, 0) =~= seq![]); }
        return x_active(c, pl.ty, &e, 0, 0);
    }
    match &mem.objs[id as usize] { Some(o) => x_active(c, pl.ty, &o.bytes, off, n), None => Err(Halt::Gave) }
}

/// The `usize` in local `x`.
fn x_index(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, x: usize) -> (r: X<u128>)
    requires st_ok(*c, *mem),
    ensures ({
        let s = match loc_pl(*b, mem.g@, vfr(*fr), x as nat) {
            Ok(ip) => if prim(*c.m, ip.ty) == Some(CTy::Usize) { match get(*c.m, ev(c.env), mem.g@, ip) { Ok(v) => int_val(v.bs), Err(r) => Err(r) } } else { Err(Er::Unsup) },
            Err(r) => Err(r),
        };
        match r { Ok(i) => s == Ok::<u128, Er>(i), Err(h) => herr(h, s) }
    }),
{
    let ip = x_loc_pl(b, mem, fr, x)?;
    if !matches!(x_prim(c, ip.ty), Some(CTy::Usize)) { return unsup(); }
    let v = x_get(c, mem, &ip)?;
    x_int_val(&v.bs)
}

fn x_subslice(c: &Cx, mem: &XMem, pl: XPl, from: u64, to: u64, from_end: bool) -> (r: X<XPl>)
    requires st_ok(*c, *mem),
    ensures forall|b: Body, fr: EFr| r_pl(r, #[trigger] proj(*c.m, ev(c.env), b, mem.g@, fr, vpl(pl), ProjectionElem::Subslice { from, to, from_end })),
{
    let (n, z) = match (&pl.meta, x_elem(c, pl.ty)) { (Some(d), Some((_, z))) => (d.addr, z), _ => return unsup() };
    if from_end && to > n { return ub(Uk::Index); }
    let hi = if from_end { n - to } else { to };
    if !(from <= hi && hi <= n) { return ub(Uk::Index); }
    let d = match x_disp(from, z) { Some(d) => d, None => return Err(Halt::Gave) };
    let p = x_shift(mem, &pl.p, d)?;
    Ok(XPl { p, meta: Some(x_word(hi - from)), ty: pl.ty, var: pl.var, bad: pl.bad })
}

/// `covers`.
pub fn x_covers(c: &Cx, mem: &XMem, q: Ty, p: &XPV, meta: &Option<XPV>) -> (r: X<bool>)
    requires st_ok(*c, *mem),
    ensures r matches Ok(b) ==> b == covers(*c.m, mem.g@, q, vpv(*p), vopv(*meta)), r matches Err(h) ==> h is Gave,
{
    match x_dsz(c, mem, q, meta, c.fuel) { Ok((n, _)) => Ok(n == 0 || x_target(mem, p, n).is_some()), Err(Halt::Gave) => Err(Halt::Gave), Err(Halt::E(_)) => Ok(false) }
}

/// `ty_level`.
fn x_level(c: &Cx, q: Ty, p: &XPV) -> (r: bool)
    requires cx_ok(*c),
    ensures r == ty_level(*c.m, q, vpv(*p)),
{
    match x_al_of(c, q) { Some(al) => p.addr % al == 0, None => true }
}

/// `proj`.
pub fn x_proj(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, pl: XPl, pe: &ProjectionElem) -> (r: X<XPl>)
    requires st_ok(*c, *mem),
    ensures r_pl(r, proj(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), vpl(pl), *pe)),
{
    match pe {
        ProjectionElem::Deref => match x_pointee(c, pl.ty) {
            Some(q) => {
                let v = x_get(c, mem, &pl)?;
                let (p, meta) = x_split(&v.bs)?;
                if c.env.strict && !x_covers(c, mem, q, &p, &meta)? { return ub(Uk::Pointer); }
                let bad = !x_level(c, q, &p);
                Ok(XPl { p, meta, ty: q, var: None, bad })
            },
            None => unsup(),
        },
        ProjectionElem::Field(i, ft) => x_fld_pl(c, mem, pl, *i, *ft),
        ProjectionElem::Index(x) => {
            let i = x_index(c, b, mem, fr, *x)?;
            if i > 0xffff_ffff_ffff_ffff { return Err(Halt::Gave); }
            x_elem_pl(c, mem, &pl, i as u64)
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            let n = x_pl_len(c, &pl)?;
            if n < *min_length || (*from_end && !(1 <= *offset && *offset <= n)) { return ub(Uk::Index); }
            x_elem_pl(c, mem, &pl, if *from_end { n - *offset } else { *offset })
        },
        ProjectionElem::Subslice { from, to, from_end } => x_subslice(c, mem, pl, *from, *to, *from_end),
        ProjectionElem::Downcast(k) => {
            if !x_is_enum(c, pl.ty) || pl.var.is_some() { return unsup(); }
            if c.env.strict && x_pl_active(c, mem, &pl)? != *k { return ub(Uk::Inactive); }
            Ok(XPl { p: pl.p, meta: pl.meta, ty: pl.ty, var: Some(*k), bad: pl.bad })
        },
        ProjectionElem::OpaqueCast(_) | ProjectionElem::Unknown(_) => unsup(),
    }
}

proof fn lemma_projs_err(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, k: nat, n: nat)
    requires k <= n <= ps.len(), projs(m, e, b, mem, fr, base, ps, k) is Err,
    ensures projs(m, e, b, mem, fr, base, ps, n) == projs(m, e, b, mem, fr, base, ps, k),
    decreases n - k,
{
    if k < n { lemma_projs_err(m, e, b, mem, fr, base, ps, k, (n - 1) as nat); }
}

/// `place`.
pub fn x_place(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, p: &Place) -> (r: X<XPl>)
    requires st_ok(*c, *mem),
    ensures r_pl(r, place(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *p)),
{
    hide(proj);
    hide(gd_ok);
    let mut pl = x_loc_pl(b, mem, fr, p.local)?;
    let ps = &p.projection;
    let ghost base = vpl(pl);
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), ps == p.projection, st_ok(*c, *mem), projs(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), base, ps@, k as nat) == Ok::<Pl, Er>(vpl(pl)),
            loc_pl(*b, mem.g@, vfr(*fr), p.local as nat) == Ok::<Pl, Er>(base),
        decreases ps.len() - k,
    {
        pl = match x_proj(c, b, mem, fr, pl, &ps[k]) {
            Ok(q) => match x_inactive(c, mem, &q.p) {
                Ok(_) => q,
                Err(h) => {
                    proof { if h is E { lemma_projs_err(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), base, ps@, (k + 1) as nat, ps@.len()); } }
                    return Err(h);
                },
            },
            Err(h) => {
                proof { if h is E { lemma_projs_err(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), base, ps@, (k + 1) as nat, ps@.len()); } }
                return Err(h);
            },
        };
        k += 1;
    }
    if pl.var.is_none() { Ok(pl) } else { unsup() }
}

// ------------------------------------------------------------------ operands

pub fn x_const_ev(c: &Cx, k: &ConstOperand) -> (r: X<XEV>)
    requires cx_ok(*c),
    ensures r_ev(r, const_ev(*c.m, ev(c.env), *k)),
{
    let t = k.const_.ty;
    match &k.const_.kind {
        ConstantKind::Allocated(a) => {
            let bs = x_alloc_bytes(c, a)?;
            let x = x_tnorm(c, t, &bs)?;
            Ok(XEV { ty: t, bs: x })
        },
        ConstantKind::ZeroSized => match x_szal(c, t) {
            Some((n, _)) => if n == 0 { let bs: Vec<XB> = Vec::new(); proof { assert(vbs(bs@) =~= seq![]); } Ok(XEV { ty: t, bs }) } else { unsup() },
            None => unsup(),
        },
        _ => unsup(),
    }
}

pub fn x_ub_checks(j: &Json) -> (r: bool)
    ensures r == ub_checks(*j),
{
    match j { Json::Str(s) => bytes_eq(s.as_slice(), b"UbChecks"), _ => false }
}

fn x_rt_check(c: &Cx, j: &Json) -> (r: X<XEV>)
    requires cx_ok(*c),
    ensures forall|e: EEnv, b: Body, mem: Mem, fr: EFr| r_ev(r, #[trigger] oper(*c.m, e, b, mem, fr, Operand::RuntimeChecks(*j))),
{
    match c.bool_ty { Some(t) => if x_ub_checks(j) { Ok(XEV { ty: t, bs: x_enc(0, 1, &None) }) } else { unsup() }, None => unsup() }
}

/// `oper`.
pub fn x_oper(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, x: &Operand) -> (r: X<XEV>)
    requires st_ok(*c, *mem),
    ensures r_ev(r, oper(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *x)),
{
    hide(get);
    hide(place);
    hide(const_ev);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { let pl = x_place(c, b, mem, fr, p)?; x_get(c, mem, &pl) },
        Operand::Constant(k) => x_const_ev(c, k),
        Operand::RuntimeChecks(j) => x_rt_check(c, j),
        _ => unsup(),
    }
}

proof fn lemma_opers_err(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, k: nat, n: nat)
    requires k <= n <= xs.len(), opers(m, e, b, mem, fr, xs, k) is Err,
    ensures opers(m, e, b, mem, fr, xs, n) == opers(m, e, b, mem, fr, xs, k),
    decreases n - k,
{
    if k < n { lemma_opers_err(m, e, b, mem, fr, xs, k, (n - 1) as nat); }
}

pub open spec fn r_evs(r: X<Vec<XEV>>, s: Result<Seq<EV>, Er>) -> bool { match r { Ok(v) => s == Ok::<Seq<EV>, Er>(vevs(v@)), Err(h) => herr(h, s) } }

pub fn x_opers(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, xs: &Vec<Operand>) -> (r: X<Vec<XEV>>)
    requires st_ok(*c, *mem),
    ensures r_evs(r, opers(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), xs@, xs@.len())),
{
    hide(oper);
    let mut vs: Vec<XEV> = Vec::with_capacity(xs.len());
    proof { assert(vevs(vs@) =~= seq![]); }
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), st_ok(*c, *mem), opers(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), xs@, k as nat) == Ok::<Seq<EV>, Er>(vevs(vs@)),
        decreases xs.len() - k,
    {
        match x_oper(c, b, mem, fr, &xs[k]) {
            Ok(v) => { let ghost v0 = vs@; vs.push(v); proof { assert(vevs(vs@) =~= vevs(v0).push(vev(v))); } },
            Err(h) => {
                proof { if h is E { lemma_opers_err(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), xs@, (k + 1) as nat, xs@.len()); } }
                return Err(h);
            },
        }
        k += 1;
    }
    Ok(vs)
}

} // verus!
