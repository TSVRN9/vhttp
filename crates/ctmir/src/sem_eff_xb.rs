//! The executable twin of `sem_eff`, part one: outcomes, bytes, provenance and pointers. Each exec value has a view
//! (`vb`, `vbs`, `vpv`) and each function returns the view its spec function gives. The other parts: `sem_eff_xm` (memory
//! and the environment), `sem_eff_xt` (layouts, `norm`), `sem_eff_xe` (places, operands, rvalues), `sem_eff_xl` (leaves),
//! `sem_eff_xs` (system calls), `sem_eff_xr` (calls, steps, runs).
//!
//! An `Err(Halt::E(e))` is the spec's `Err(e)`. `Halt::Gave` claims nothing: a number past the machine types.
#![allow(unused_variables)] // some are read by proofs only
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

pub enum Halt { E(Er), Gave }

pub type X<T> = Result<T, Halt>;

/// What an exec error claims about the spec's result.
pub open spec fn herr<S>(h: Halt, s: Result<S, Er>) -> bool { h matches Halt::E(e) ==> s == Err::<S, Er>(e) }

pub fn ub<T>(k: Uk) -> (r: X<T>)
    ensures r == Err::<T, Halt>(Halt::E(Er::Ub(k))),
{
    Err(Halt::E(Er::Ub(k)))
}

pub fn unsup<T>() -> (r: X<T>)
    ensures r == Err::<T, Halt>(Halt::E(Er::Unsup)),
{
    Err(Halt::E(Er::Unsup))
}

// ------------------------------------------------------------------ provenance

pub struct XGd { pub off: u64, pub ty: usize, pub k: usize }

/// `Prov`, in 16 bytes: `since` is 0 for none, else the time plus one; no `gd` is the empty list.
pub enum XProv { Obj { id: u32, since: u32, gd: Option<Box<Vec<XGd>>> }, Fun(usize) }

pub enum XB { Un, By(u8, Option<XProv>) }

pub struct XPV { pub addr: u64, pub prov: Option<XProv> }

pub open spec fn vgd1(g: XGd) -> Gd { Gd { off: g.off as nat, ty: g.ty, k: g.k as nat } }

pub open spec fn vgds(s: Seq<XGd>) -> Seq<Gd> { Seq::new(s.len(), |i: int| vgd1(s[i])) }

pub open spec fn vgd(o: Option<Box<Vec<XGd>>>) -> Seq<Gd> { match o { Some(v) => vgds(v@), None => seq![] } }

pub open spec fn vsince(s: u32) -> Option<nat> { if s == 0 { None } else { Some((s - 1) as nat) } }

pub open spec fn vprov(p: XProv) -> Prov {
    match p { XProv::Obj { id, since, gd } => Prov::Obj { id: id as nat, since: vsince(since), gd: vgd(gd) }, XProv::Fun(i) => Prov::Fun(i) }
}

pub open spec fn vop(o: Option<XProv>) -> Option<Prov> { match o { Some(p) => Some(vprov(p)), None => None } }

pub open spec fn vb(b: XB) -> AB { match b { XB::Un => AB::Un, XB::By(x, p) => AB::By(x, vop(p)) } }

pub open spec fn vbs(s: Seq<XB>) -> Seq<AB> { Seq::new(s.len(), |i: int| vb(s[i])) }

pub open spec fn vpv(p: XPV) -> PV { PV { addr: p.addr as nat, prov: vop(p.prov) } }

pub open spec fn vopv(o: Option<XPV>) -> Option<PV> { match o { Some(p) => Some(vpv(p)), None => None } }

pub fn cp_gds(v: &Vec<XGd>) -> (r: Vec<XGd>)
    ensures vgds(r@) == vgds(v@), r@.len() == v@.len(),
{
    let mut r: Vec<XGd> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> vgd1(#[trigger] r@[j]) == vgd1(v@[j]),
        decreases v.len() - i,
    {
        r.push(XGd { off: v[i].off, ty: v[i].ty, k: v[i].k });
        i += 1;
    }
    assert(vgds(r@) =~= vgds(v@));
    r
}

pub fn cp_gd(o: &Option<Box<Vec<XGd>>>) -> (r: Option<Box<Vec<XGd>>>)
    ensures vgd(r) == vgd(*o),
{
    match o { Some(v) => Some(Box::new(cp_gds(v))), None => None }
}

pub fn cp_prov(p: &XProv) -> (r: XProv)
    ensures vprov(r) == vprov(*p),
{
    match p { XProv::Obj { id, since, gd } => XProv::Obj { id: *id, since: *since, gd: cp_gd(gd) }, XProv::Fun(i) => XProv::Fun(*i) }
}

pub fn cp_op(p: &Option<XProv>) -> (r: Option<XProv>)
    ensures vop(r) == vop(*p),
{
    match p { Some(p) => Some(cp_prov(p)), None => None }
}

pub fn cp_b(b: &XB) -> (r: XB)
    ensures vb(r) == vb(*b),
{
    match b { XB::Un => XB::Un, XB::By(x, p) => XB::By(*x, cp_op(p)) }
}

pub fn cp_pv(p: &XPV) -> (r: XPV)
    ensures vpv(r) == vpv(*p),
{
    XPV { addr: p.addr, prov: cp_op(&p.prov) }
}

pub fn cp_opv(p: &Option<XPV>) -> (r: Option<XPV>)
    ensures vopv(r) == vopv(*p),
{
    match p { Some(p) => Some(cp_pv(p)), None => None }
}

fn eq_gds(a: &Vec<XGd>, b: &Vec<XGd>) -> (r: bool)
    ensures r == (vgds(a@) == vgds(b@)),
{
    if a.len() != b.len() { assert(vgds(a@).len() != vgds(b@).len()); return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> vgd1(#[trigger] a@[j]) == vgd1(b@[j]),
        decreases a.len() - i,
    {
        if !(a[i].off == b[i].off && a[i].ty == b[i].ty && a[i].k == b[i].k) { assert(vgds(a@)[i as int] != vgds(b@)[i as int]); return false; }
        i += 1;
    }
    assert(vgds(a@) =~= vgds(b@));
    true
}

fn eq_gd(a: &Option<Box<Vec<XGd>>>, b: &Option<Box<Vec<XGd>>>) -> (r: bool)
    ensures r == (vgd(*a) == vgd(*b)),
{
    match (a, b) {
        (None, None) => true,
        (Some(x), None) => { let r = x.len() == 0; proof { assert(vgds(x@).len() == x@.len()); if r { assert(vgds(x@) =~= seq![]); } } r },
        (None, Some(x)) => { let r = x.len() == 0; proof { assert(vgds(x@).len() == x@.len()); if r { assert(vgds(x@) =~= seq![]); } } r },
        (Some(x), Some(y)) => eq_gds(x, y),
    }
}

pub fn eq_op(a: &Option<XProv>, b: &Option<XProv>) -> (r: bool)
    ensures r == (vop(*a) == vop(*b)),
{
    match (a, b) {
        (None, None) => true,
        (Some(XProv::Obj { id: i, since: s, gd: g }), Some(XProv::Obj { id: j, since: t, gd: h })) => *i == *j && *s == *t && eq_gd(g, h),
        (Some(XProv::Fun(i)), Some(XProv::Fun(j))) => *i == *j,
        _ => false,
    }
}

// ------------------------------------------------------------------ encoding

/// `x` split off the front of an encoding.
proof fn lemma_enc_len(v: nat, n: nat, p: Option<Prov>)
    ensures enc(v, n, p).len() == n,
    decreases n,
{
    if n > 0 { lemma_enc_len(v / 256, (n - 1) as nat, p); }
}

pub broadcast proof fn lemma_enc(v: nat, n: nat, p: Option<Prov>)
    ensures (#[trigger] enc(v, n, p)).len() == n,
{
    lemma_enc_len(v, n, p);
}

pub fn x_enc(v: u128, n: usize, p: &Option<XProv>) -> (r: Vec<XB>)
    ensures vbs(r@) == enc(v as nat, n as nat, vop(*p)),
{
    let mut r: Vec<XB> = Vec::with_capacity(n);
    let mut w = v;
    let mut i: usize = 0;
    let ghost pv = vop(*p);
    proof { assert(vbs(r@) + enc(v as nat, n as nat, pv) =~= enc(v as nat, n as nat, pv)); }
    while i < n
        invariant i <= n, pv == vop(*p), vbs(r@) + enc(w as nat, (n - i) as nat, pv) == enc(v as nat, n as nat, pv),
        decreases n - i,
    {
        let ghost r0 = r@;
        r.push(XB::By((w % 256) as u8, cp_op(p)));
        proof {
            let h = seq![AB::By((w as nat % 256) as u8, pv)];
            assert(vbs(r@) =~= vbs(r0) + h);
            let t = enc(w as nat / 256, (n - i - 1) as nat, pv);
            assert(vbs(r0) + (h + t) =~= (vbs(r0) + h) + t);
        }
        w = w / 256;
        i += 1;
    }
    proof { assert(vbs(r@) + enc(w as nat, 0, pv) =~= vbs(r@)); }
    r
}

/// `src[off..off + n]`, over what `dst` holds from `at`.
pub fn x_move(dst: &mut Vec<XB>, at: usize, src: &Vec<XB>, off: usize, n: usize)
    requires at + n <= old(dst)@.len(), off + n <= src@.len(),
    ensures vbs(final(dst)@) == over(vbs(old(dst)@), at as nat, vbs(src@).subrange(off as int, off + n)), final(dst)@.len() == old(dst)@.len(),
{
    let ghost d0 = vbs(dst@);
    let ghost s = vbs(src@).subrange(off as int, off + n);
    let (dl, sl) = (dst.len(), src.len());
    let mut i: usize = 0;
    while i < n
        invariant i <= n, dl == dst@.len(), sl == src@.len(), at + n <= dst@.len(), off + n <= src@.len(), dst@.len() == d0.len(), s == vbs(src@).subrange(off as int, off + n),
            forall|j: int| 0 <= j < d0.len() ==> vb(#[trigger] dst@[j]) == if at <= j < at + i { s[j - at] } else { d0[j] },
        decreases n - i,
    {
        dst.set(at + i, cp_b(&src[off + i]));
        i += 1;
    }
    proof { assert(vbs(dst@) =~= over(d0, at as nat, s)); }
}

pub fn x_over(dst: &mut Vec<XB>, at: usize, src: &Vec<XB>)
    requires at + src@.len() <= old(dst)@.len(),
    ensures vbs(final(dst)@) == over(vbs(old(dst)@), at as nat, vbs(src@)), final(dst)@.len() == old(dst)@.len(),
{
    x_move(dst, at, src, 0, src.len());
    proof { assert(vbs(src@).subrange(0, src@.len() as int) =~= vbs(src@)); }
}

pub fn x_blank(n: usize) -> (r: Vec<XB>)
    ensures vbs(r@) == blank(n as nat), r@.len() == n,
{
    let mut r: Vec<XB> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] r@[j]) == AB::Un,
        decreases n - i,
    {
        r.push(XB::Un);
        i += 1;
    }
    proof { assert(vbs(r@) =~= blank(n as nat)); }
    r
}

/// `n` bytes `x` without provenance.
pub fn x_fill(n: usize, x: u8) -> (r: Vec<XB>)
    ensures vbs(r@) == Seq::new(n as nat, |_i: int| AB::By(x, None)), r@.len() == n,
{
    let mut r: Vec<XB> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] r@[j]) == AB::By(x, None),
        decreases n - i,
    {
        r.push(XB::By(x, None));
        i += 1;
    }
    proof { assert(vbs(r@) =~= Seq::new(n as nat, |_i: int| AB::By(x, None))); }
    r
}

pub fn x_sub(bs: &Vec<XB>, off: usize, n: usize) -> (r: Vec<XB>)
    requires off + n <= bs@.len(),
    ensures vbs(r@) == vbs(bs@).subrange(off as int, off + n), r@.len() == n,
{
    let mut r: Vec<XB> = Vec::with_capacity(n);
    let bl = bs.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, bl == bs@.len(), off + n <= bs@.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] r@[j]) == vb(bs@[off + j]),
        decreases n - i,
    {
        r.push(cp_b(&bs[off + i]));
        i += 1;
    }
    proof { assert(vbs(r@) =~= vbs(bs@).subrange(off as int, off + n)); }
    r
}

/// `part`.
pub fn x_part(bs: &Vec<XB>, off: usize, n: usize) -> (r: Vec<XB>)
    requires off + n <= usize::MAX,
    ensures vbs(r@) == part(vbs(bs@), off as nat, n as nat), r@.len() == n,
{
    if off + n <= bs.len() { x_sub(bs, off, n) } else { x_blank(n) }
}

/// The two strings one after the other.
pub fn x_cat(a: Vec<XB>, b: Vec<XB>) -> (r: Vec<XB>)
    ensures vbs(r@) == vbs(a@) + vbs(b@), r@.len() == a@.len() + b@.len(),
{
    let ghost (a0, b0) = (a@, b@);
    let (mut a, mut b) = (a, b);
    a.append(&mut b);
    proof { assert(vbs(a@) =~= vbs(a0) + vbs(b0)); }
    a
}

// ------------------------------------------------------------------ decoding

pub proof fn lemma_dec_bound(s: Seq<AB>)
    ensures dec(s) matches Some(v) ==> v < pow2(8 * s.len()),
    decreases s.len(),
{
    lemma2_to64();
    if s.len() > 0 {
        lemma_dec_bound(s.drop_first());
        let k = (s.len() - 1) as nat;
        lemma_pow2_adds(8, 8 * k);
        assert(8 + 8 * k == 8 * s.len());
    }
}

/// The value of up to 16 bytes at `off`.
pub fn x_dec(bs: &Vec<XB>, off: usize, n: usize) -> (r: Option<u128>)
    requires off + n <= bs@.len(), n <= 16,
    ensures match r { Some(v) => dec(vbs(bs@).subrange(off as int, off + n)) == Some(v as nat), None => dec(vbs(bs@).subrange(off as int, off + n)) is None },
{
    let ghost s = vbs(bs@);
    let bl = bs.len();
    let mut i: usize = n;
    let mut v: u128 = 0;
    while i > 0
        invariant i <= n, bl == bs@.len(), n <= 16, off + n <= bs@.len(), s == vbs(bs@), dec(s.subrange(off + i, off + n)) == Some(v as nat),
        decreases i,
    {
        let ghost t = s.subrange(off + i - 1, off + n);
        proof {
            assert(t.drop_first() =~= s.subrange(off + i, off + n));
            lemma_dec_bound(t.drop_first());
            lemma_dec_bound(t);
            lemma_pow2_strictly_increases_or_eq((8 * (n - i)) as nat, 120);
            lemma2_to64_rest();
            lemma_pow2_adds(60, 60);
            assert(t[0] == vb(bs@[off + i - 1]));
        }
        match &bs[off + i - 1] {
            XB::By(x, _) => { v = v * 256 + *x as u128; },
            XB::Un => {
                proof { lemma_dec_none(s.subrange(off as int, off + n), i - 1); }
                return None;
            },
        }
        i -= 1;
    }
    Some(v)
}

proof fn lemma_pow2_strictly_increases_or_eq(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
{
    if a < b { lemma_pow2_strictly_increases(a, b); }
}

/// An uninitialised byte leaves no value.
pub proof fn lemma_dec_none(s: Seq<AB>, i: int)
    requires 0 <= i < s.len(), s[i] is Un,
    ensures dec(s) is None,
    decreases s.len(),
{
    if i > 0 { lemma_dec_none(s.drop_first(), i - 1); }
}

/// All bytes initialised: there is a value.
pub proof fn lemma_dec_some(s: Seq<AB>)
    ensures (dec(s) is Some) == (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) is By),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_first();
        lemma_dec_some(t);
        if forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) is By {
            assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]) is By by { assert(t[i] == s[i + 1]); };
        } else {
            let i = choose|i: int| 0 <= i < s.len() && !((#[trigger] s[i]) is By);
            lemma_dec_none(s, i);
        }
    }
}

/// `prov_of` the `n` bytes at `off`.
pub fn x_prov_of(bs: &Vec<XB>, off: usize, n: usize) -> (r: Option<XProv>)
    requires off + n <= bs@.len(),
    ensures vop(r) == prov_of(vbs(bs@).subrange(off as int, off + n)),
{
    let ghost s = vbs(bs@).subrange(off as int, off + n);
    if n == 0 { return None; }
    match &bs[off] {
        XB::Un => { proof { assert(s[0] is Un); } None },
        XB::By(_, None) => {
            proof { assert(s[0] == vb(bs@[off as int])); }
            None
        },
        XB::By(_, p) => {
            proof { assert(s[0] == vb(bs@[off as int])); }
            let bl = bs.len();
            let mut i: usize = 1;
            while i < n
                invariant 1 <= i <= n, bl == bs@.len(), off + n <= bs@.len(), s == vbs(bs@).subrange(off as int, off + n), s[0] is By, s[0]->By_1 == vop(*p),
                    forall|j: int| 0 <= j < i ==> (#[trigger] s[j]) is By && s[j]->By_1 == vop(*p),
                decreases n - i,
            {
                let ok = match &bs[off + i] { XB::By(_, q) => eq_op(p, q), XB::Un => false };
                proof { assert(s[i as int] == vb(bs@[off + i])); }
                if !ok { return None; }
                i += 1;
            }
            cp_op(p)
        },
    }
}

/// `dec_pv` of the 8 bytes at `off`.
pub fn x_dec_pv(bs: &Vec<XB>, off: usize) -> (r: Option<XPV>)
    requires off + 8 <= bs@.len(),
    ensures vopv(r) == dec_pv(vbs(bs@).subrange(off as int, off + 8)),
{
    let v = x_dec(bs, off, 8)?;
    proof { lemma_dec_bound(vbs(bs@).subrange(off as int, off + 8)); lemma2_to64(); }
    Some(XPV { addr: v as u64, prov: x_prov_of(bs, off, 8) })
}

/// `dec_pv` of all of `bs`.
pub fn x_dec_pv_all(bs: &Vec<XB>) -> (r: Option<XPV>)
    ensures vopv(r) == dec_pv(vbs(bs@)),
{
    if bs.len() != 8 { return None; }
    proof { assert(vbs(bs@).subrange(0, 8) =~= vbs(bs@)); }
    x_dec_pv(bs, 0)
}

pub fn x_enc_pv(p: &XPV) -> (r: Vec<XB>)
    ensures vbs(r@) == enc_pv(vpv(*p)), r@.len() == 8,
{
    broadcast use lemma_enc;
    let r = x_enc(p.addr as u128, 8, &p.prov);
    proof { assert(vbs(r@).len() == 8); }
    r
}

/// `enc_pv` of a pointer and its metadata.
pub fn x_enc_pair(p: &XPV, d: &Option<XPV>) -> (r: Vec<XB>)
    ensures vbs(r@) == match vopv(*d) { Some(d) => enc_pv(vpv(*p)) + enc_pv(d), None => enc_pv(vpv(*p)) }, r@.len() == if d is Some { 16int } else { 8 },
{
    let a = x_enc_pv(p);
    match d { Some(d) => { let b = x_enc_pv(d); x_cat(a, b) }, None => a }
}

pub fn x_word(n: u64) -> (r: XPV)
    ensures vpv(r) == word(n as nat),
{
    XPV { addr: n, prov: None }
}

pub fn x_obj_pv(addr: u64, id: u32) -> (r: XPV)
    ensures vpv(r) == obj_pv(addr as nat, id as nat),
{
    XPV { addr, prov: Some(XProv::Obj { id, since: 0, gd: None }) }
}

pub fn x_since(p: &XPV) -> (r: u32)
    ensures vsince(r) == since_of(vpv(*p)),
{
    match &p.prov { Some(XProv::Obj { since, .. }) => *since, _ => 0 }
}

/// Whether two byte strings are the same, provenance included.
pub fn x_eq(a: &Vec<XB>, b: &Vec<XB>) -> (r: bool)
    ensures r == (vbs(a@) == vbs(b@)),
{
    if a.len() != b.len() { assert(vbs(a@).len() != vbs(b@).len()); return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> vb(#[trigger] a@[j]) == vb(b@[j]),
        decreases a.len() - i,
    {
        let e = match (&a[i], &b[i]) { (XB::Un, XB::Un) => true, (XB::By(x, p), XB::By(y, q)) => *x == *y && eq_op(p, q), _ => false };
        if !e { assert(vbs(a@)[i as int] != vbs(b@)[i as int]); return false; }
        i += 1;
    }
    assert(vbs(a@) =~= vbs(b@));
    true
}

} // verus!
