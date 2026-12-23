//! Typed reads from a private object (docs/x86/bytes.md §2): `ctmir::sem_eff_ev::get` over its chunks.
//!
//! A read may take the provenance of a pointer's bytes and leave a number, `EEnv::num`. For a word that the machine has (`CK::Word`) the number is that word, if the
//! checker chose it so (`shows_own`). A pointer to a private object has no number: it is read only where the type surely keeps it (`sem_eff_whole8::x_keeps`).
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::ef_load::lemma_read_rep;
use crate::ef_place::load_own;
use crate::ef_state::Ob;
#[cfg(verus_keep_ghost)]
use crate::ef_state::obs_ok;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, ptr_rep};
use crate::tv_term::*;
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, load, EEnv, Mem, Pl, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::lemma_dec;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, has_prov};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::{read1, thm_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_noptr::{no_prov, noptr, thm_noptr};
use ctmir::sem_eff_noptr::x_noptr;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_whole8::{keeps, ptr8, same8, thm_keeps};
use ctmir::sem_eff_whole8::x_keeps;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx};
use vstd::prelude::*;

verus! {

/// `y` is what a read at type `t` leaves of `bs`, with the numbers `h`.
pub open spec fn reads(m: MirCrate, t: Ty, g: nat, np: bool, bs: Seq<AB>, h: Seq<u8>, y: Seq<AB>) -> bool {
    &&& y.len() == bs.len() && forall|i: int| 0 <= i < bs.len() ==> read1(bs[i], h[i], #[trigger] y[i])
    &&& np ==> no_prov(y)
    &&& forall|off: nat| #[trigger] keeps(m, t, off, g) && ptr8(bs, off) ==> same8(bs, y, off)
}

/// One chunk after the read, from byte `o` on.
proof fn lemma_one(v: Vw, ns: Seq<Node>, q: Rho, m: MirCrate, t: Ty, g: nat, np: bool, bs: Seq<AB>, h: Seq<u8>, y: Seq<AB>, o: nat, c: Ck, d: Ck)
    requires
        reads(m, t, g, np, bs, h, y), o + c.n <= bs.len(), ck_ok(v, ns, q, c, bs.subrange(o as int, (o + c.n) as int)), word_told(ns, q, c, |i: int| h[i], o as int), d.n == c.n,
        match c.k { CK::Un => d.k is Un, CK::Int(_) => d.k == c.k, CK::Word(w) => d.k == if np { CK::Int(w) } else { c.k }, CK::Own { .. } => d.k == c.k && keeps(m, t, o, g) },
    ensures ck_ok(v, ns, q, d, y.subrange(o as int, (o + c.n) as int)),
{
    hide(ptr_rep);
    hide(val);
    hide(keeps);
    let n = c.n as int;
    let (b, z) = (bs.subrange(o as int, o + n), y.subrange(o as int, o + n));
    assert forall|i: int| 0 <= i < n implies read1(b[i], h[o + i], #[trigger] z[i]) by { assert(read1(bs[o + i], h[o + i], y[o + i])); }
    match c.k {
        CK::Un => { assert forall|i: int| 0 <= i < n implies #[trigger] z[i] is Un by { assert(b[i] is Un); } },
        CK::Int(w) => { assert forall|i: int| 0 <= i < n implies #[trigger] z[i] is Un || z[i] == AB::By(byte_of(val(ns, q, w), i), None) by { assert(b[i] is Un || b[i] == AB::By(byte_of(val(ns, q, w), i), None)); } },
        CK::Word(w) => {
            let rd = |i: int| byte_of(val(ns, q, w), i);
            let k = Seq::new(8, |i: int| h[o + i]);
            assert forall|i: int| 0 <= i < 8 implies #[trigger] k[i] == rd(i) by { assert((|i: int| h[i])(o + i) == byte_of(val(ns, q, w), i)); }
            lemma_read_rep(v.kn, v.mem, v.l, b, 0, rd, k, z);
            if np {
                assert forall|i: int| 0 <= i < n implies #[trigger] z[i] is Un || z[i] == AB::By(byte_of(val(ns, q, w), i), None) by {
                    assert(!has_prov(y[o + i]));
                    assert(byte_rep(v.kn, v.mem, v.l, z, 0, i, rd));
                }
            }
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

/// The chunks `ds` are `cs`, those of the value from byte `o` on, after the read.
pub open spec fn retyped(m: MirCrate, t: Ty, g: nat, np: bool, cs: Seq<Ck>, ds: Seq<Ck>, o: nat) -> bool {
    forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>, h: Seq<u8>, y: Seq<AB>| #![trigger cks_ok(v, ns, q, cs, bs.skip(o as int)), reads(m, t, g, np, bs, h, y)]
        o <= bs.len() && cks_ok(v, ns, q, cs, bs.skip(o as int)) && tells(ns, q, cs, |i: int| h[i], o as int) && reads(m, t, g, np, bs, h, y)
            ==> cks_ok(v, ns, q, ds, y.skip(o as int))
}

proof fn lemma_retyped(m: MirCrate, t: Ty, g: nat, np: bool, cs: Seq<Ck>, d: Ck, ds: Seq<Ck>, o: nat)
    requires
        cs.len() > 0, d.n == cs[0].n, retyped(m, t, g, np, cs.drop_first(), ds, (o + cs[0].n) as nat),
        match cs[0].k { CK::Un => d.k is Un, CK::Int(_) => d.k == cs[0].k, CK::Word(w) => d.k == if np { CK::Int(w) } else { cs[0].k }, CK::Own { .. } => d.k == cs[0].k && keeps(m, t, o, g) },
    ensures retyped(m, t, g, np, cs, seq![d] + ds, o),
{
    hide(reads);
    hide(ck_ok);
    hide(word_told);
    hide(keeps);
    let (c, n, e) = (cs[0], cs[0].n as int, seq![d] + ds);
    assert(e.drop_first() =~= ds);
    assert forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>, h: Seq<u8>, y: Seq<AB>| #![trigger cks_ok(v, ns, q, cs, bs.skip(o as int)), reads(m, t, g, np, bs, h, y)]
        o <= bs.len() && cks_ok(v, ns, q, cs, bs.skip(o as int)) && tells(ns, q, cs, |i: int| h[i], o as int) && reads(m, t, g, np, bs, h, y)
            implies cks_ok(v, ns, q, e, y.skip(o as int)) by {
        assert(y.len() == bs.len()) by { reveal(reads); }
        assert(bs.skip(o as int).take(n) =~= bs.subrange(o as int, o + n));
        assert(y.skip(o as int).take(n) =~= y.subrange(o as int, o + n));
        assert(bs.skip(o as int).skip(n) =~= bs.skip(o + n));
        assert(y.skip(o as int).skip(n) =~= y.skip(o + n));
        lemma_one(v, ns, q, m, t, g, np, bs, h, y, o, c, d);
        assert(cks_ok(v, ns, q, cs.drop_first(), bs.skip((o + cs[0].n) as nat as int)));
        assert(cks_ok(v, ns, q, ds, y.skip(o + n)));
    }
}

/// The chunks from `from` on, at byte `o`, after a read at type `t`. `np`: the type holds no pointer. Refused: a pointer to a private object where the type may take its provenance.
fn retype(c: &Cx, t: Ty, np: bool, cs: &Vec<Ck>, from: usize, o: usize) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c), from <= cs@.len(),
    ensures r matches Some(ds) ==> retyped(*c.m, t, c.fuel as nat, np, cs@.skip(from as int), ds@, o as nat) && forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, ds@),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() {
        let r: Vec<Ck> = Vec::new();
        assert(cf =~= seq![] && r@ =~= seq![]);
        assert(retyped(*c.m, t, c.fuel as nat, np, cf, r@, o as nat));
        return Some(r);
    }
    let x = cs[from];
    let k = match x.k { CK::Word(w) => if np { CK::Int(w) } else { x.k }, CK::Own { .. } => if x_keeps(c, t, o, c.fuel) { x.k } else { return None }, _ => x.k };
    if x.n > usize::MAX - o { return None; }
    let mut ds = retype(c, t, np, cs, from + 1, o + x.n)?;
    let d = Ck { n: x.n, k };
    let ghost l = ds@;
    ds.insert(0, d);
    proof {
        assert(ds@ =~= seq![d] + l);
        assert(cf[0] == x && cf.drop_first() =~= cs@.skip(from + 1));
        lemma_retyped(*c.m, t, c.fuel as nat, np, cf, d, l, o as nat);
        assert forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) implies cks_in(ns, ds@) by {
            assert forall|i: int| 0 <= i < ds@.len() implies ck_in(ns, #[trigger] ds@[i]) by { if i > 0 { assert(ds@[i] == l[i - 1]); } else { assert(ck_in(ns, cs@[from as int])); } }
        }
    }
    Some(ds)
}

/// The numbers `f` for a read of `n` bytes at `p`, `off` bytes into a private object with the chunks `cs`, are the bytes of the words there.
pub open spec fn shows_own(f: spec_fn(Mem, PV) -> Seq<u8>, mem: Mem, p: PV, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, off: nat) -> bool { f(mem, p) == word_nums(ns, q, cs).skip(off as int) }

/// **`sem_eff_ev::get` at `off` (a term) in private object `ob`**, of type `t`: the chunks of the value.
pub fn read_own(a: &mut Arena, c: &Cx, obs: &Vec<Ob>, ob: usize, off: usize, t: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), old(a).has(off), cx_ok(*c), forall|i: int| 0 <= i < obs@.len() ==> cks_in(old(a).ns@, (#[trigger] obs@[i]).cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> ob < obs@.len() && cks_in(final(a).ns@, x@) && forall|v: Vw, q: Rho, e: EEnv, p: Pl|
            #![trigger pk_ok(v, old(a).ns@, q, PK::Own { ob, off }, p.p), get(*c.m, e, v.mem, p)]
            pk_ok(v, old(a).ns@, q, PK::Own { ob, off }, p.p) && obs_ok(v, old(a).ns@, q, obs@) && p.ty == t && get(*c.m, e, v.mem, p) is Ok
                && (e.num matches Some(f) && shows_own(f, v.mem, p.p, old(a).ns@, q, obs@[ob as int].cs@, val(old(a).ns@, q, off) as nat))
                ==> cks_ok(v, final(a).ns@, q, x@, get(*c.m, e, v.mem, p)->Ok_0.bs),
{
    let (n, _) = x_szal(c, t)?;
    if ob >= obs.len() { return None; }
    if n == 0 {
        let r: Vec<Ck> = Vec::new();
        proof {
            assert forall|v: Vw, q: Rho, e: EEnv, p: Pl| #![trigger pk_ok(v, a.ns@, q, PK::Own { ob, off }, p.p), get(*c.m, e, v.mem, p)]
                p.ty == t && get(*c.m, e, v.mem, p) is Ok && e.num is Some implies cks_ok(v, a.ns@, q, r@, get(*c.m, e, v.mem, p)->Ok_0.bs) by { thm_get(*c.m, e, v.mem, p); }
        }
        return Some(r);
    }
    let np = x_noptr(c, t, c.fuel);
    let ghost a0 = *a;
    let cs = load_own(a, obs, ob, off, n)?;
    let ds = retype(c, t, np, &cs, 0, 0)?;
    proof {
        assert(cs@.skip(0) =~= cs@);
        assert forall|v: Vw, q: Rho, e: EEnv, p: Pl| #![trigger pk_ok(v, a0.ns@, q, PK::Own { ob, off }, p.p), get(*c.m, e, v.mem, p)]
            pk_ok(v, a0.ns@, q, PK::Own { ob, off }, p.p) && obs_ok(v, a0.ns@, q, obs@) && p.ty == t && get(*c.m, e, v.mem, p) is Ok
                && (e.num matches Some(f) && shows_own(f, v.mem, p.p, a0.ns@, q, obs@[ob as int].cs@, val(a0.ns@, q, off) as nat))
                implies cks_ok(v, a.ns@, q, ds@, get(*c.m, e, v.mem, p)->Ok_0.bs) by {
            lemma_read_own(v, q, *c.m, e, p, a0.ns@, a.ns@, obs@, ob, off, np, c.fuel as nat, n, cs@, ds@);
        }
    }
    Some(ds)
}

/// `read_own` for one state.
proof fn lemma_read_own(v: Vw, q: Rho, m: MirCrate, e: EEnv, p: Pl, n0: Seq<Node>, ns: Seq<Node>, obs: Seq<Ob>, ob: usize, off: usize, np: bool, g: nat, n: usize, cs: Seq<Ck>, ds: Seq<Ck>)
    requires
        pk_ok(v, n0, q, PK::Own { ob, off }, p.p), obs_ok(v, n0, q, obs), get(m, e, v.mem, p) is Ok, ob < obs.len(), obs[ob as int].live,
        e.num matches Some(f) && shows_own(f, v.mem, p.p, n0, q, obs[ob as int].cs@, val(n0, q, off) as nat),
        szal(m, p.ty) matches Some((z, _)) && z == n && n > 0, np ==> noptr(m, p.ty, g), retyped(m, p.ty, g, np, cs, ds, 0),
        load(false, v.mem, p.p, n as nat, szal(m, p.ty)->Some_0.1) matches Ok(bs) ==> cks_ok(v, ns, q, cs, bs),
        forall|h: spec_fn(int) -> u8, o: int| #[trigger] tells(n0, q, obs[ob as int].cs@, h, o) ==> tells(ns, q, cs, h, o + val(n0, q, off)),
    ensures cks_ok(v, ns, q, ds, get(m, e, v.mem, p)->Ok_0.bs),
{
    hide(tells);
    hide(keeps);
    hide(noptr);
    hide(get);
    hide(ck_ok);
    hide(szal);
    let (_, al) = szal(m, p.ty)->Some_0;
    let bs = load(e.strict, v.mem, p.p, n as nat, al)->Ok_0;
    let (y, h, c0, d) = (get(m, e, v.mem, p)->Ok_0.bs, (e.num->Some_0)(v.mem, p.p), obs[ob as int].cs@, val(n0, q, off) as int);
    thm_get(m, e, v.mem, p);
    assert(load(false, v.mem, p.p, n as nat, al) == Ok::<Seq<AB>, ctmir::sem_eff::Er>(bs));
    if np { thm_noptr(m, e, v.mem, p, g); }
    assert forall|i: nat| #[trigger] keeps(m, p.ty, i, g) && ptr8(bs, i) implies same8(bs, y, i) by { thm_keeps(m, e, v.mem, p, i, g); }
    assert(reads(m, p.ty, g, np, bs, h, y));
    let w = word_nums(n0, q, c0);
    let f0 = |i: int| if i < 0 { 0u8 } else { w[i] };
    let f1 = |i: int| h[i];
    assert(tells(ns, q, cs, f1, 0)) by {
        let id = v.ob[ob as int];
        assert(d + n <= v.mem.objs[id as int].bytes.len());
        lemma_words8(v, n0, q, c0, v.mem.objs[id as int].bytes);
        lemma_word_nums(n0, q, c0, f0, 0);
        assert(tells(ns, q, cs, f0, 0 + d));
        lemma_shown_nums(ns, q, cs, w, h, f0, f1, d, bs.len() as int, v, bs);
    }
    assert(bs.skip(0) =~= bs && y.skip(0) =~= y);
}

/// A word has 8 bytes, and there are as many numbers as bytes.
proof fn lemma_words8(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs),
    ensures forall|i: int| 0 <= i < cs.len() ==> ((#[trigger] cs[i]).k is Word ==> cs[i].n == 8), word_nums(ns, q, cs).len() == bs.len(),
    decreases cs.len(),
{
    hide(bytes_rep);
    if cs.len() > 0 {
        lemma_words8(v, ns, q, cs.drop_first(), bs.skip(cs[0].n as int));
        assert forall|i: int| 0 <= i < cs.len() implies ((#[trigger] cs[i]).k is Word ==> cs[i].n == 8) by { if i > 0 { assert(cs[i] == cs.drop_first()[i - 1]); } }
    }
}

/// The numbers of the object are those of the read.
proof fn lemma_shown_nums(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, w: Seq<u8>, h: Seq<u8>, f0: spec_fn(int) -> u8, f1: spec_fn(int) -> u8, d: int, n: int, v: Vw, bs: Seq<AB>)
    requires tells(ns, q, cs, f0, d), 0 <= d, d + n <= w.len(), h == w.skip(d), bs.len() == n, cks_ok(v, ns, q, cs, bs), f0 == (|i: int| if i < 0 { 0u8 } else { w[i] }), f1 == (|i: int| h[i]),
    ensures tells(ns, q, cs, f1, 0),
{
    lemma_shown_at(ns, q, cs, w, h, f0, f1, d, 0, v, bs);
}

proof fn lemma_shown_at(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, w: Seq<u8>, h: Seq<u8>, f0: spec_fn(int) -> u8, f1: spec_fn(int) -> u8, d: int, k: int, v: Vw, bs: Seq<AB>)
    requires tells(ns, q, cs, f0, d + k), 0 <= d, 0 <= k, d + k + bs.len() <= w.len(), h == w.skip(d), cks_ok(v, ns, q, cs, bs), f0 == (|i: int| if i < 0 { 0u8 } else { w[i] }), f1 == (|i: int| h[i]),
    ensures tells(ns, q, cs, f1, k),
    decreases cs.len(),
{
    hide(bytes_rep);
    if cs.len() > 0 {
        if let CK::Word(t) = cs[0].k { assert forall|i: int| 0 <= i < 8 implies f1(k + i) == #[trigger] byte_of(val(ns, q, t), i) by { assert(f0(d + k + i) == byte_of(val(ns, q, t), i)); assert(h[k + i] == w[d + k + i]); } }
        lemma_shown_at(ns, q, cs.drop_first(), w, h, f0, f1, d, k + cs[0].n, v, bs.skip(cs[0].n as int));
    }
}

} // verus!
