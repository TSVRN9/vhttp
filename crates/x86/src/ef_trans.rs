//! Casts that make a value of its bytes at another type: `Transmute`, which is a typed copy (`ctmir::sem_eff_ty::tnorm`), and a function as a pointer.
//!
//! A typed copy takes the provenance from the bytes of an integer, and what is left is MIR's address, a number that the machine does not have. So a word that may be a pointer keeps its
//! meaning only where the new type surely keeps a pointer (`sem_eff_whole8::x_keeps`); as a number only whether it is 0 is known (`CK::Nil`), and elsewhere nothing (`CK::Any`). A function's address is not in the
//! file if only ghost code asks for it, so nothing is claimed of that either.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::ef_load::lemma_read_rep;
#[cfg(verus_keep_ghost)]
use crate::ef_take::copies;
use crate::ef_rv::bytes_of;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, ptr_rep};
use crate::tv_term::*;
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::Call;
#[cfg(verus_keep_ghost)]
use ctmir::sem::tfuel;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, enc_pv, prov_of, Er, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{lemma_dec, lemma_enc};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_bare8::{bare, none8};
use ctmir::sem_eff_bare8::x_bare;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{has_prov, reified};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::{kept, kept1, lemma_norm_kept, read1};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{szal, tnorm};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_whole8::{came, keeps, lemma_keeps, lemma_lone, one8, ptr8, same8};
use ctmir::sem_eff_whole8::x_keeps;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx};
use ctmir::sem_eff_xv::x_call_ix;
use vstd::prelude::*;

verus! {

/// `y` is what a typed copy at `t` makes of `bs`.
pub open spec fn normed(m: MirCrate, t: Ty, g: nat, bs: Seq<AB>, y: Seq<AB>) -> bool {
    kept(bs, y) && (forall|off: nat| #[trigger] keeps(m, t, off, true, g) && ptr8(bs, off) ==> same8(bs, y, off))
        && forall|off: nat| #[trigger] bare(m, t, off, g) ==> none8(y, off)
}

/// What the copy leaves of the chunk `c` at byte `o`. A word whose bytes might belong to two pointers would become MIR's numbers: the type `s` that the value has must exclude it.
pub open spec fn left_as(m: MirCrate, s: Ty, t: Ty, g: nat, o: nat, c: Ck, d: Ck) -> bool {
    d.n == c.n && (d.k is Any || d.k is Nil && c.k is Word && d.k->Nil_0 == c.k->Word_0 && c.n == 8 && keeps(m, s, o, false, g) && bare(m, t, o, g) || d.k == c.k && ((c.k is Word || c.k is Own) ==> keeps(m, t, o, true, g)) && (c.k is Word ==> keeps(m, s, o, false, g)))
}

/// What is asked of the bytes `bs` of a value of type `s`.
pub open spec fn lone(m: MirCrate, s: Ty, g: nat, bs: Seq<AB>) -> bool { forall|off: nat| #[trigger] keeps(m, s, off, false, g) ==> one8(bs, off) }

proof fn lemma_one(v: Vw, ns: Seq<Node>, q: Rho, m: MirCrate, s: Ty, t: Ty, g: nat, bs: Seq<AB>, y: Seq<AB>, o: nat, c: Ck, d: Ck)
    requires normed(m, t, g, bs, y), o + c.n <= bs.len(), ck_ok(v, ns, q, c, bs.subrange(o as int, (o + c.n) as int)), left_as(m, s, t, g, o, c, d), lone(m, s, g, bs),
    ensures ck_ok(v, ns, q, d, y.subrange(o as int, (o + c.n) as int)),
{
    hide(ptr_rep);
    hide(val);
    hide(keeps);
    hide(bare);
    let n = c.n as int;
    let (b, z) = (bs.subrange(o as int, o + n), y.subrange(o as int, o + n));
    assert forall|i: int| 0 <= i < n implies kept1(b[i], #[trigger] z[i]) by { assert(kept1(bs[o + i], y[o + i])); }
    match d.k {
        CK::Any => {},
        CK::Nil(w) => {
            assert(forall|i: int| 0 <= i < n ==> kept1(b[i], #[trigger] z[i]));
            if let CK::Word(_) = c.k {
                assert(one8(bs, o));
                assert(none8(y, o));
                assert forall|i: int| 0 <= i < 8 implies !has_prov(#[trigger] z[i]) by { assert(z[i] == y[o + i]); }
                assert(one_prov(b)) by { assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && b[i] is By && b[j] is By implies (#[trigger] b[i])->By_1 == (#[trigger] b[j])->By_1 by { assert(b[i] == bs[o + i] && b[j] == bs[o + j]); } }
                lemma_nil(v, b, z, val(ns, q, w));
            } else { lemma_nil_kept(b, z, val(ns, q, w)); }
        },
        CK::Un => { assert forall|i: int| 0 <= i < n implies #[trigger] z[i] is Un by { assert(b[i] is Un); } },
        CK::Int(w) => { assert forall|i: int| 0 <= i < n implies #[trigger] z[i] is Un || z[i] == AB::By(byte_of(val(ns, q, w), i), None) by { assert(b[i] is Un || b[i] == AB::By(byte_of(val(ns, q, w), i), None)); } },
        CK::Word(w) => {
            let rd = |i: int| byte_of(val(ns, q, w), i);
            let k = Seq::new(8, |i: int| rd(i));
            lemma_dec(b);
            assert forall|i: int| 0 <= i < 8 implies read1(b[i], k[i], #[trigger] z[i]) by {
                assert(kept1(b[i], z[i]));
                assert(one8(bs, o));
                assert(b[i] == bs[o + i] && b[0] == bs[o as int]);
                if b[i] is By && b[i]->By_1 is Some && !(ptr8(bs, o)) {
                    assert forall|j: int| 0 <= j < 8 implies (#[trigger] b[j]) is By && b[j]->By_1 == b[0]->By_1 by { assert(b[j] == bs[o + j]); }
                    assert(false);
                }
                if ptr8(bs, o) { assert(same8(bs, y, o)); assert(y[o + i] is Un || y[o + i] == bs[o + i]); }
            }
            lemma_read_rep(v.kn, v.mem, v.l, b, 0, rd, k, z);
        },
        CK::Own { ob, off } => {
            lemma_dec(z);
            if dec_pv(z) is Some {
                assert(ptr8(bs, o));
                assert(same8(bs, y, o));
                assert(z =~= b) by { assert forall|i: int| 0 <= i < 8 implies z[i] == b[i] by { assert(z[i] is By); assert(y[o + i] is Un || y[o + i] == bs[o + i]); } }
            }
        },
    }
}

/// The chunks `ds` are `cs`, those of the value from byte `o` on, after the copy.
pub open spec fn moved(m: MirCrate, s: Ty, t: Ty, g: nat, cs: Seq<Ck>, ds: Seq<Ck>, o: nat) -> bool {
    forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>, y: Seq<AB>| #![trigger cks_ok(v, ns, q, cs, bs.skip(o as int)), normed(m, t, g, bs, y)]
        o <= bs.len() && cks_ok(v, ns, q, cs, bs.skip(o as int)) && normed(m, t, g, bs, y) && lone(m, s, g, bs) ==> cks_ok(v, ns, q, ds, y.skip(o as int))
}

proof fn lemma_moved(m: MirCrate, s: Ty, t: Ty, g: nat, cs: Seq<Ck>, d: Ck, ds: Seq<Ck>, o: nat)
    requires cs.len() > 0, moved(m, s, t, g, cs.drop_first(), ds, (o + cs[0].n) as nat), left_as(m, s, t, g, o, cs[0], d),
    ensures moved(m, s, t, g, cs, seq![d] + ds, o),
{
    hide(normed);
    hide(lone);
    hide(ck_ok);
    hide(keeps);
    let (c, n, e) = (cs[0], cs[0].n as int, seq![d] + ds);
    assert(e.drop_first() =~= ds);
    assert forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>, y: Seq<AB>| #![trigger cks_ok(v, ns, q, cs, bs.skip(o as int)), normed(m, t, g, bs, y)]
        o <= bs.len() && cks_ok(v, ns, q, cs, bs.skip(o as int)) && normed(m, t, g, bs, y) && lone(m, s, g, bs) implies cks_ok(v, ns, q, e, y.skip(o as int)) by {
        assert(y.len() == bs.len()) by { reveal(normed); }
        assert(bs.skip(o as int).take(n) =~= bs.subrange(o as int, o + n));
        assert(y.skip(o as int).take(n) =~= y.subrange(o as int, o + n));
        assert(bs.skip(o as int).skip(n) =~= bs.skip(o + n));
        assert(y.skip(o as int).skip(n) =~= y.skip(o + n));
        lemma_one(v, ns, q, m, s, t, g, bs, y, o, c, d);
        assert(cks_ok(v, ns, q, cs.drop_first(), bs.skip((o + cs[0].n) as nat as int)));
        assert(cks_ok(v, ns, q, ds, y.skip(o + n)));
    }
}

/// The chunks from `from` on, at byte `o`, after a typed copy at `t`.
fn retype(c: &Cx, s: Ty, t: Ty, cs: &Vec<Ck>, from: usize, o: usize) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c), from <= cs@.len(),
    ensures r matches Some(ds) ==> moved(*c.m, s, t, c.fuel as nat, cs@.skip(from as int), ds@, o as nat) && forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, ds@),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() {
        let r: Vec<Ck> = Vec::new();
        assert(cf =~= seq![] && r@ =~= seq![]);
        assert(moved(*c.m, s, t, c.fuel as nat, cf, r@, o as nat));
        return Some(r);
    }
    let x = cs[from];
    let k = match x.k { CK::Word(w) => if x_keeps(c, t, o, true, c.fuel) && x_keeps(c, s, o, false, c.fuel) { x.k } else if x.n == 8 && x_keeps(c, s, o, false, c.fuel) && x_bare(c, t, o, c.fuel) { CK::Nil(w) } else { CK::Any }, CK::Own { .. } => if x_keeps(c, t, o, true, c.fuel) { x.k } else { CK::Any }, _ => x.k };
    if x.n > usize::MAX - o { return None; }
    let mut ds = retype(c, s, t, cs, from + 1, o + x.n)?;
    let d = Ck { n: x.n, k };
    let ghost l = ds@;
    ds.insert(0, d);
    proof {
        assert(ds@ =~= seq![d] + l);
        assert(cf[0] == x && cf.drop_first() =~= cs@.skip(from + 1));
        lemma_moved(*c.m, s, t, c.fuel as nat, cf, d, l, o as nat);
        assert forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) implies cks_in(ns, ds@) by {
            assert forall|i: int| 0 <= i < ds@.len() implies ck_in(ns, #[trigger] ds@[i]) by { if i > 0 { assert(ds@[i] == l[i - 1]); } else { assert(ck_in(ns, cs@[from as int])); } }
        }
    }
    Some(ds)
}

/// **`Transmute`** of a value of type `s`, one that was read, to `t`.
pub fn trans(c: &Cx, s: Ty, t: Ty, cs: &Vec<Ck>) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c), copies(*c.m, t),
    ensures
        r matches Some(ds) ==> (forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, ds@)) && forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #[trigger] cks_ok(v, ns, q, cs@, x.bs) && x.ty == s && came(*c.m, x)
            ==> match tnorm(*c.m, t, x.bs) { Ok(y) => cks_ok(v, ns, q, ds@, y), Err(e) => e is Ub },
{
    let (n, _) = x_szal(c, t)?;
    match bytes_of(cs) { Some(k) => if k != n { return None; }, None => return None }
    let ds = retype(c, s, t, cs, 0, 0)?;
    proof {
        let g = c.fuel as nat;
        assert(cs@.skip(0) =~= cs@);
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #[trigger] cks_ok(v, ns, q, cs@, x.bs) && x.ty == s && came(*c.m, x) implies match tnorm(*c.m, t, x.bs) { Ok(y) => cks_ok(v, ns, q, ds@, y), Err(e) => e is Ub } by {
            reveal(copies);
            let bs = x.bs;
            assert(bs.len() == n);
            ctmir::sem_eff_noenv::lemma_norm(*c.m, t, bs);
            ctmir::sem_eff_agree_n::lemma_norm_len(*c.m, t, bs, tfuel(*c.m));
            if let Ok(y) = tnorm(*c.m, t, bs) {
                lemma_norm_kept(*c.m, t, bs, tfuel(*c.m));
                assert forall|off: nat| #[trigger] keeps(*c.m, t, off, true, g) && ptr8(bs, off) implies same8(bs, y, off) by { lemma_keeps(*c.m, t, bs, off, tfuel(*c.m), true, g); }
                assert forall|off: nat| #[trigger] bare(*c.m, t, off, g) implies none8(y, off) by { ctmir::sem_eff_bare8::lemma_bare(*c.m, t, bs, off, tfuel(*c.m), g); }
                assert(normed(*c.m, t, g, bs, y));
                let u = choose|u: Seq<AB>| #[trigger] tnorm(*c.m, x.ty, u) == Ok::<Seq<AB>, Er>(x.bs);
                assert forall|off: nat| #[trigger] keeps(*c.m, s, off, false, g) implies one8(bs, off) by { lemma_lone(*c.m, s, u, off, tfuel(*c.m), g); }
                assert(lone(*c.m, s, g, bs));
                assert(bs.skip(0) =~= bs && y.skip(0) =~= y);
                assert(cks_ok(v, ns, q, cs@.skip(0), bs.skip(0 as int)));
                assert(moved(*c.m, s, t, g, cs@.skip(0), ds@, 0));
                assert(cks_ok(v, ns, q, ds@, y.skip(0nat as int)));
            } else { assert(!(tnorm(*c.m, t, bs) matches Err(r) && r is Unsup)); }
        }
    }
    Some(ds)
}

/// **A function or closure as a pointer**: eight bytes of which nothing is claimed.
pub fn fn_ptr(c: &Cx, t: Ty) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c),
    ensures r matches Some(z) ==> reified(*c.m, t) is Some && (forall|ns: Seq<Node>| #[trigger] cks_in(ns, z@)) && forall|v: Vw, ns: Seq<Node>, q: Rho, p: PV| #[trigger] cks_ok(v, ns, q, z@, enc_pv(p)),
{
    let k = x_call_ix(c, t)?;
    if c.m.calls[k].resolved.is_none() { return None; }
    let z = vec![Ck { n: 8, k: CK::Any }];
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, p: PV| #[trigger] cks_ok(v, ns, q, z@, enc_pv(p)) by {
            lemma_enc(p.addr, 8, p.prov);
            assert(z@.drop_first() =~= seq![]);
            assert(cks_ok(v, ns, q, z@.drop_first(), enc_pv(p).skip(8)));
        }
    }
    Some(z)
}

} // verus!
