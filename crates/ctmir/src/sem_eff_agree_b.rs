//! Bytes, for the proof of `sem_eff_agree`: encoding round trips, and parts of overlaid byte strings.
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
use vstd::prelude::*;

verus! {

/// `256^n`.
pub open spec fn cap(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * cap((n - 1) as nat) }
}

pub proof fn lemma_cap()
    ensures cap(1) == 256, cap(2) == 0x1_0000, cap(4) == 0x1_0000_0000, cap(8) == 0x1_0000_0000_0000_0000, cap(16) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(cap, 17);
}

pub proof fn lemma_enc(v: nat, n: nat, p: Option<Prov>)
    ensures
        enc(v, n, p).len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] enc(v, n, p)[i]) is By && enc(v, n, p)[i]->By_1 == p,
        v < cap(n) ==> dec(enc(v, n, p)) == Some(v),
    decreases n,
{
    if n > 0 {
        let r = enc(v / 256, (n - 1) as nat, p);
        lemma_enc(v / 256, (n - 1) as nat, p);
        let e = enc(v, n, p);
        assert(e =~= seq![AB::By((v % 256) as u8, p)] + r);
        assert(e.drop_first() =~= r);
        assert forall|i: int| 0 <= i < n implies (#[trigger] e[i]) is By && e[i]->By_1 == p by {
            if i > 0 { assert(e[i] == r[i - 1]); }
        }
    }
}

/// `dec` has a value exactly on initialised bytes, below `cap`.
pub proof fn lemma_dec(bs: Seq<AB>)
    ensures
        dec(bs) is Some <==> forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is By,
        dec(bs) matches Some(v) ==> v < cap(bs.len()),
    decreases bs.len(),
{
    if bs.len() > 0 {
        let r = bs.drop_first();
        lemma_dec(r);
        assert forall|i: int| 0 <= i < r.len() implies r[i] == bs[i + 1] by {}
        if dec(bs) is Some {
            assert forall|i: int| 0 <= i < bs.len() implies (#[trigger] bs[i]) is By by { if i > 0 { assert(r[i - 1] is By); } }
        } else if forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is By {
            assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]) is By by { assert(bs[i + 1] is By); }
        }
    }
}

/// `dec` reads the values only.
pub proof fn lemma_dec_eq(a: Seq<AB>, c: Seq<AB>)
    requires a.len() == c.len(), forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) is By ==> c[i] is By && c[i]->By_0 == a[i]->By_0),
    ensures dec(a) is Some ==> dec(c) == dec(a),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_first().len() implies ((#[trigger] a.drop_first()[i]) is By ==> c.drop_first()[i] is By && c.drop_first()[i]->By_0 == a.drop_first()[i]->By_0) by {
            assert(a.drop_first()[i] == a[i + 1]);
        }
        lemma_dec_eq(a.drop_first(), c.drop_first());
        assert(a[0] is By ==> c[0] is By);
    }
}

pub proof fn lemma_enc_pv(p: PV)
    requires p.addr < cap(8),
    ensures enc_pv(p).len() == 8, dec_pv(enc_pv(p)) == Some(p),
{
    let e = enc(p.addr, 8, p.prov);
    lemma_enc(p.addr, 8, p.prov);
    assert(e[0] is By);
    assert(prov_of(e) == p.prov);
}

/// `split_ptr` of a pointer's words.
pub proof fn lemma_split(p: PV, d: Option<PV>)
    requires p.addr < cap(8), d matches Some(c) ==> c.addr < cap(8),
    ensures
        ({
            let e = match d { Some(c) => enc_pv(p) + enc_pv(c), None => enc_pv(p) };
            crate::sem_eff_ev::split_ptr(e) == Ok::<(PV, Option<PV>), Er>((p, d)) && e.len() == (if d is Some { 16nat } else { 8 })
        }),
{
    lemma_enc_pv(p);
    if d is Some {
        let c = d->Some_0;
        lemma_enc_pv(c);
        let e = enc_pv(p) + enc_pv(c);
        assert(part(e, 0, 8) =~= enc_pv(p));
        assert(part(e, 8, 8) =~= enc_pv(c));
    }
}

/// A pointer decodes only from initialised bytes.
pub proof fn lemma_split_by(bs: Seq<AB>)
    requires crate::sem_eff_ev::split_ptr(bs) is Ok,
    ensures forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is By, bs.len() == 8 || bs.len() == 16,
{
    if bs.len() == 8 { lemma_dec(bs); } else {
        let (a, c) = (part(bs, 0, 8), part(bs, 8, 8));
        lemma_dec(a);
        lemma_dec(c);
        assert forall|i: int| 0 <= i < bs.len() implies (#[trigger] bs[i]) is By by { if i < 8 { assert(a[i] is By); } else { assert(c[i - 8] is By); } }
    }
}

pub proof fn lemma_part(bs: Seq<AB>, a: nat, n: nat, b: nat, k: nat)
    requires a + n <= bs.len(), b + k <= n,
    ensures part(part(bs, a, n), b, k) == part(bs, a + b, k), part(bs, a, n).len() == n,
{
    assert(part(part(bs, a, n), b, k) =~= part(bs, a + b, k));
}

pub proof fn lemma_part_all(bs: Seq<AB>)
    ensures part(bs, 0, bs.len()) == bs,
{
    assert(part(bs, 0, bs.len()) =~= bs);
}

/// A part of an overlaid string: inside the overlay, or off it.
pub proof fn lemma_over(d: Seq<AB>, o: nat, s: Seq<AB>, a: nat, n: nat)
    requires o + s.len() <= d.len(), a + n <= d.len(),
    ensures
        over(d, o, s).len() == d.len(),
        o <= a && a + n <= o + s.len() ==> part(over(d, o, s), a, n) == part(s, (a - o) as nat, n),
        off_range(a, n, o, s.len()) ==> part(over(d, o, s), a, n) == part(d, a, n),
{
    let x = over(d, o, s);
    if o <= a && a + n <= o + s.len() { assert(part(x, a, n) =~= part(s, (a - o) as nat, n)); }
    if off_range(a, n, o, s.len()) { assert(part(x, a, n) =~= part(d, a, n)); }
}

pub proof fn lemma_yes(n: nat, o: nat, k: nat)
    requires o + k <= n,
    ensures wpart(yes(n), o, k) == yes(k), all(yes(n)), yes(n).len() == n,
{
    assert(wpart(yes(n), o, k) =~= yes(k));
}

} // verus!
