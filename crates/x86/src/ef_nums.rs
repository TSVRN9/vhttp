//! **Words that are numbers** (docs/x86/bytes.md §2, stage E3). A typed copy leaves no provenance where the type has a number (`ctmir::sem_eff_bare8`): the length in a `Vec`, or
//! in a pointer to a slice. So a word read there is an integer, though the type has pointers elsewhere and the read as a whole gives words.
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, ptr_rep};
use crate::tv_term::*;
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_bare8::{bare, lemma_came_bare, none8};
use ctmir::sem_eff_bare8::x_bare;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_whole8::came;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx;
use vstd::prelude::*;

verus! {

/// `ds` describes the bytes from `o` on wherever `cs` does, for a value that a typed copy made at `t`.
pub open spec fn as_nums_from(m: MirCrate, t: Ty, cs: Seq<Ck>, ds: Seq<Ck>, o: nat) -> bool {
    forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #![trigger cks_ok(v, ns, q, cs, x.bs.skip(o as int)), came(m, x)]
        o <= x.bs.len() && x.ty == t && came(m, x) && cks_ok(v, ns, q, cs, x.bs.skip(o as int)) ==> cks_ok(v, ns, q, ds, x.bs.skip(o as int))
}

/// A word without provenance is a number.
proof fn lemma_word_int(v: Vw, ns: Seq<Node>, q: Rho, w: usize, bs: Seq<AB>)
    requires ck_ok(v, ns, q, Ck { n: 8, k: CK::Word(w) }, bs), none8(bs, 0),
    ensures ck_ok(v, ns, q, Ck { n: 8, k: CK::Int(w) }, bs),
{
    hide(ptr_rep);
    hide(val);
    let rd = |i: int| byte_of(val(ns, q, w), i);
    assert forall|i: int| 0 <= i < 8 implies #[trigger] bs[i] is Un || bs[i] == AB::By(byte_of(val(ns, q, w), i), None) by {
        assert(!has_prov(bs[i]));
        assert(byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd));
    }
}

proof fn lemma_nums(m: MirCrate, t: Ty, g: nat, cs: Seq<Ck>, d: Ck, ds: Seq<Ck>, o: nat)
    requires
        cs.len() > 0, as_nums_from(m, t, cs.drop_first(), ds, (o + cs[0].n) as nat),
        d == cs[0] || (cs[0].k matches CK::Word(w) && cs[0].n == 8 && d == (Ck { n: 8, k: CK::Int(w) }) && bare(m, t, o, g)),
    ensures as_nums_from(m, t, cs, seq![d] + ds, o),
{
    hide(ck_ok);
    hide(bare);
    hide(came);
    let (n, e) = (cs[0].n as int, seq![d] + ds);
    assert(e.drop_first() =~= ds);
    assert forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #![trigger cks_ok(v, ns, q, cs, x.bs.skip(o as int)), came(m, x)]
        o <= x.bs.len() && x.ty == t && came(m, x) && cks_ok(v, ns, q, cs, x.bs.skip(o as int)) implies cks_ok(v, ns, q, e, x.bs.skip(o as int)) by {
        let b = x.bs.skip(o as int);
        assert(b.skip(n) =~= x.bs.skip(o + n));
        assert(cks_ok(v, ns, q, cs.drop_first(), x.bs.skip((o + cs[0].n) as nat as int)));
        assert(ck_ok(v, ns, q, cs[0], b.take(n)));
        if d != cs[0] {
            lemma_came_bare(m, x, o, g);
            assert(none8(b.take(8), 0)) by { assert forall|i: int| 0 <= i < 8 && i < b.take(8).len() implies !has_prov(#[trigger] b.take(8)[i]) by { assert(b.take(8)[i] == x.bs[o + i]); } }
            lemma_word_int(v, ns, q, cs[0].k->Word_0, b.take(8));
        }
        assert(ck_ok(v, ns, q, d, b.take(n)));
    }
}

fn nums_from(c: &Cx, t: Ty, cs: &Vec<Ck>, from: usize, o: usize) -> (r: Vec<Ck>)
    requires cx_ok(*c), from <= cs@.len(),
    ensures as_nums_from(*c.m, t, cs@.skip(from as int), r@, o as nat), forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, r@),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() || cs[from].n > usize::MAX - o { return rest(cs, from); }
    let x = cs[from];
    let d = match x.k { CK::Word(w) => if x.n == 8 && x_bare(c, t, o, c.fuel) { Ck { n: 8, k: CK::Int(w) } } else { x }, _ => x };
    let mut ds = nums_from(c, t, cs, from + 1, o + x.n);
    let ghost l = ds@;
    ds.insert(0, d);
    proof {
        assert(ds@ =~= seq![d] + l);
        assert(cf[0] == x && cf.drop_first() =~= cs@.skip(from + 1));
        lemma_nums(*c.m, t, c.fuel as nat, cf, d, l, o as nat);
        assert forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) implies cks_in(ns, ds@) by {
            assert forall|i: int| 0 <= i < ds@.len() implies ck_in(ns, #[trigger] ds@[i]) by { if i > 0 { assert(ds@[i] == l[i - 1]); } else { assert(ck_in(ns, cs@[from as int])); } }
        }
    }
    ds
}

/// The chunks from `from` on.
fn rest(cs: &Vec<Ck>, from: usize) -> (r: Vec<Ck>)
    requires from <= cs@.len(),
    ensures r@ == cs@.skip(from as int), forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, r@),
{
    let mut r: Vec<Ck> = Vec::new();
    let mut i = from;
    while i < cs.len()
        invariant from <= i <= cs@.len(), r@ == cs@.subrange(from as int, i as int),
        decreases cs@.len() - i,
    {
        r.push(cs[i]);
        i += 1;
        proof { assert(r@ =~= cs@.subrange(from as int, i as int)); }
    }
    proof {
        assert(r@ =~= cs@.skip(from as int));
        assert forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) implies cks_in(ns, r@) by { assert forall|i: int| 0 <= i < r@.len() implies ck_in(ns, #[trigger] r@[i]) by { assert(ck_in(ns, cs@[from + i])); } }
    }
    r
}

/// **The words of a value of type `t` that are numbers, as numbers.**
pub fn nums(c: &Cx, t: Ty, cs: &Vec<Ck>) -> (r: Vec<Ck>)
    requires cx_ok(*c),
    ensures
        forall|ns: Seq<Node>| #[trigger] cks_in(ns, cs@) ==> cks_in(ns, r@),
        forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #[trigger] cks_ok(v, ns, q, cs@, x.bs) && x.ty == t && came(*c.m, x) ==> cks_ok(v, ns, q, r@, x.bs),
{
    let r = nums_from(c, t, cs, 0, 0);
    proof {
        assert(cs@.skip(0) =~= cs@);
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, x: EV| #[trigger] cks_ok(v, ns, q, cs@, x.bs) && x.ty == t && came(*c.m, x) implies cks_ok(v, ns, q, r@, x.bs) by {
            assert(x.bs.skip(0) =~= x.bs);
            assert(cks_ok(v, ns, q, cs@.skip(0), x.bs.skip(0nat as int)));
        }
    }
    r
}

} // verus!
