//! CH2 against CH1's extension list as bytes (RFC 8446 §4.1.2): a machine beside the extension-list machine that
//! collects the wire bytes of every entry `ch2_kept` keeps. CH1's run keeps them; CH2's run compares against them.
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::ext::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::server::*;
use vstd::prelude::*;

verus! {

/// The wire bytes of a list of extensions, in order.
pub open spec fn exts_raw(x: Seq<SpecExt>) -> Seq<u8>
    decreases x.len(),
{
    if x.len() == 0 { seq![] } else { exts_raw(x.drop_last()) + spec_ext_bytes(x.last().ty, x.last().data) }
}

/// Every extension's data fits its 16-bit length.
pub open spec fn exts_fit(x: Seq<SpecExt>) -> bool {
    forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i].data.len() <= 0xffff
}

/// The entry cursor, `d` (ghost) where the current entry starts, whether the current entry is one CH2 repeats, the
/// bytes of the repeated entries so far, the current entry's bytes, and the first transport parameters' data.
pub struct RwS { pub e: Ec, pub d: nat, pub keep: bool, pub acc: Seq<u8>, pub cur: Seq<u8>, pub tp: Option<Seq<u8>> }

pub open spec fn rw_init() -> RwS { RwS { e: ec_init(), d: 0, keep: false, acc: seq![], cur: seq![], tp: None } }

/// The first type byte waits in the cursor; the second decides the entry and appends both.
pub open spec fn rw_step(s: RwS, b: u8) -> RwS {
    let e2 = ec_step(s.e, b, 2);
    let cur = s.cur.push(b);
    if s.e.hv.k == 0 {
        RwS { e: e2, cur, ..s }
    } else if s.e.hv.k == 1 {
        let keep = !ch2_may_change(e2.hv.n as u16);
        RwS { e: e2, keep, acc: if keep { s.acc.push(s.e.hv.n as u8).push(b) } else { s.acc }, cur, ..s }
    } else {
        let acc = if s.keep { s.acc.push(b) } else { s.acc };
        if ec_done(e2, 2) {
            let tp = if e2.hv.n as u16 == EXT_QUIC_TRANSPORT_PARAMETERS && s.tp is None { Some(cur.skip(4)) } else { s.tp };
            RwS { e: ec_init(), d: s.d + e2.hv.k, acc, cur: seq![], tp, ..s }
        } else {
            RwS { e: e2, acc, cur, ..s }
        }
    }
}

pub open spec fn rw_run(s: RwS, q: Seq<u8>) -> RwS
    decreases q.len(),
{
    if q.len() == 0 { s } else { rw_step(rw_run(s, q.drop_last()), q.last()) }
}

#[verifier::opaque]
pub open spec fn rw_inv(s: RwS, q: Seq<u8>) -> bool {
    let r = q.skip(s.d as int);
    let x = rfc_ext_list(q.take(s.d as int))->Some_0;
    &&& s.d <= q.len()
    &&& rfc_ext_list(q.take(s.d as int)) is Some
    &&& ec_inv(s.e, r, 2)
    &&& ec_open(s.e, 2)
    &&& s.cur == r
    &&& s.tp == spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS)
    &&& s.e.hv.k < 2 ==> s.acc == exts_raw(ch2_kept(x))
    &&& s.e.hv.k >= 2 ==> s.keep == !ch2_may_change(s.e.hv.n as u16)
        && s.acc == exts_raw(ch2_kept(x)) + (if s.keep { r } else { Seq::<u8>::empty() })
}

proof fn lemma_rw_step_h0(s: RwS, p: Seq<u8>, b: u8)
    requires rw_inv(s, p), s.e.hv.k == 0,
    ensures rw_inv(rw_step(s, b), p.push(b)),
{
    reveal(rw_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
}

proof fn lemma_rw_step_h1(s: RwS, p: Seq<u8>, b: u8)
    requires rw_inv(s, p), s.e.hv.k == 1,
    ensures rw_inv(rw_step(s, b), p.push(b)),
{
    reveal(rw_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    let x = rfc_ext_list(p.take(s.d as int))->Some_0;
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
    assert(r.len() == 1);
    assert(s.e.hv.n == r[0] as nat);
    assert(r.push(b) =~= seq![s.e.hv.n as u8, b]);
    assert(s.acc.push(s.e.hv.n as u8).push(b) =~= exts_raw(ch2_kept(x)) + r.push(b));
}

proof fn lemma_rw_step_more(s: RwS, p: Seq<u8>, b: u8)
    requires rw_inv(s, p), s.e.hv.k >= 2, !ec_done(ec_step(s.e, b, 2), 2),
    ensures rw_inv(rw_step(s, b), p.push(b)),
{
    reveal(rw_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    let x = rfc_ext_list(p.take(s.d as int))->Some_0;
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
    assert((exts_raw(ch2_kept(x)) + r).push(b) =~= exts_raw(ch2_kept(x)) + r.push(b));
}

/// A complete entry is its type, then a vector that is all of the rest.
proof fn lemma_rw_entry_vec(e2: Ec, r2: Seq<u8>)
    requires ec_inv(e2, r2, 2), ec_done(e2, 2),
    ensures
        r2.len() >= 4, e2.hv.n == be(r2, 2), e2.hv.n <= 0xffff,
        rfc_vec(r2.skip(2), 0, 0xffff) == Some((ec_content(e2, r2, 2), Seq::<u8>::empty())),
{
    let v = r2.skip(2);
    assert(v.subrange(2, v.len() as int) =~= ec_content(e2, r2, 2));
    assert(v.skip(v.len() as int) =~= Seq::<u8>::empty());
}

/// A type then a vector that is all of the rest are one extension's encoding.
proof fn lemma_rw_ext_bytes(r: Seq<u8>, data: Seq<u8>)
    requires r.len() >= 2, rfc_vec(r.skip(2), 0, 0xffff) == Some((data, Seq::<u8>::empty())),
    ensures spec_be_bytes(be(r, 2), 2) + spec_vec_bytes(0xffff, data) == r,
{
    hide(rfc_vec);
    hide(spec_vec_bytes);
    hide(spec_be_bytes);
    hide(be);
    lemma_be_canonical(r, 2);
    lemma_vec_canonical(r.skip(2), 0, 0xffff, data, Seq::<u8>::empty());
    assert(spec_vec_bytes(0xffff, data) + Seq::<u8>::empty() =~= spec_vec_bytes(0xffff, data));
    assert(r.take(2) + r.skip(2) =~= r);
}

/// A complete entry's bytes are its canonical encoding.
proof fn lemma_rw_entry(e2: Ec, r2: Seq<u8>)
    requires ec_inv(e2, r2, 2), ec_done(e2, 2),
    ensures spec_ext_bytes(e2.hv.n as u16, ec_content(e2, r2, 2)) == r2,
{
    hide(ec_inv);
    hide(ec_done);
    hide(ec_content);
    hide(rfc_vec);
    hide(spec_vec_bytes);
    hide(spec_be_bytes);
    hide(be);
    lemma_rw_entry_vec(e2, r2);
    lemma_rw_ext_bytes(r2, ec_content(e2, r2, 2));
}

proof fn lemma_rw_step_done(s: RwS, p: Seq<u8>, b: u8)
    requires rw_inv(s, p), s.e.hv.k >= 2, ec_done(ec_step(s.e, b, 2), 2),
    ensures rw_inv(rw_step(s, b), p.push(b)),
{
    reveal(rw_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    let e2 = ec_step(s.e, b, 2);
    let r2 = r.push(b);
    let x = rfc_ext_list(p.take(s.d as int))->Some_0;
    lemma_ec_step(s.e, r, b, 2);
    lemma_extl_done_list(p, s.d, e2, b);
    lemma_rw_entry(e2, r2);
    let ent = SpecExt { ty: e2.hv.n as u16, data: ec_content(e2, r2, 2) };
    assert(ec_content(e2, r2, 2) =~= r2.skip(4));
    lemma_find_push(x, ent, EXT_QUIC_TRANSPORT_PARAMETERS);
    let x2 = x.push(ent);
    assert(x2.drop_last() =~= x);
    assert(x2.last() == ent);
    assert(e2.hv.n == s.e.hv.n);
    let s2 = rw_step(s, b);
    assert(s2.d == q.len());
    assert(s2.tp == spec_find(x2, EXT_QUIC_TRANSPORT_PARAMETERS));
    if s.keep {
        let k = ch2_kept(x);
        assert(ch2_kept(x2) == k.push(ent));
        assert(k.push(ent).drop_last() =~= k);
        assert(exts_raw(k.push(ent)) == exts_raw(k) + r2);
        assert((exts_raw(k) + r).push(b) =~= exts_raw(k) + r2);
        assert(s2.acc == exts_raw(ch2_kept(x2)));
    } else {
        assert(ch2_kept(x2) == ch2_kept(x));
        assert(exts_raw(ch2_kept(x)) + Seq::<u8>::empty() =~= exts_raw(ch2_kept(x)));
        assert(s2.acc == exts_raw(ch2_kept(x2)));
    }
}

proof fn lemma_rw_step(s: RwS, p: Seq<u8>, b: u8)
    requires rw_inv(s, p),
    ensures rw_inv(rw_step(s, b), p.push(b)),
{
    if s.e.hv.k == 0 { lemma_rw_step_h0(s, p, b); }
    else if s.e.hv.k == 1 { lemma_rw_step_h1(s, p, b); }
    else if ec_done(ec_step(s.e, b, 2), 2) { lemma_rw_step_done(s, p, b); }
    else { lemma_rw_step_more(s, p, b); }
}

pub proof fn lemma_rw_inv(q: Seq<u8>)
    ensures rw_inv(rw_run(rw_init(), q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        reveal(rw_inv);
        assert(q.take(0) =~= Seq::<u8>::empty());
        assert(q.skip(0) =~= q);
    } else {
        lemma_rw_inv(q.drop_last());
        lemma_rw_step(rw_run(rw_init(), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// At a parsed list's end the machine is between entries and holds the kept entries' bytes.
pub proof fn lemma_rw_end(s: RwS, c: Seq<u8>)
    requires rw_inv(s, c), rfc_ext_list(c) is Some,
    ensures
        s.e.hv.k == 0, s.acc == exts_raw(ch2_kept(rfc_ext_list(c)->Some_0)),
        s.tp == spec_find(rfc_ext_list(c)->Some_0, EXT_QUIC_TRANSPORT_PARAMETERS),
{
    reveal(rw_inv);
    let r = c.skip(s.d as int);
    assert(c.take(s.d as int) + r =~= c);
    lemma_extl_append(c.take(s.d as int), r);
    if r.len() >= 2 {
        theorem_vc(s.e.lv, r.skip(2), 0, 0xffff);
    }
    assert(r.len() == 0);
    let x = rfc_ext_list(c.take(s.d as int))->Some_0;
    assert(x + Seq::<SpecExt>::empty() =~= x);
}

/// A parsed list's data fit their lengths.
pub proof fn lemma_ext_list_fit(b: Seq<u8>)
    ensures rfc_ext_list(b) matches Some(x) ==> exts_fit(x),
    decreases b.len(),
{
    if let Some(x) = rfc_ext_list(b) {
        if b.len() > 0 {
            let (data, rest) = rfc_vec(b.skip(2), 0, 0xffff)->Some_0;
            lemma_ext_list_fit(rest);
            let tl = rfc_ext_list(rest)->Some_0;
            assert(x == seq![SpecExt { ty: be(b, 2) as u16, data }] + tl);
            assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i].data.len() <= 0xffff by {
                if i > 0 { assert(x[i] == tl[i - 1]); }
            }
        }
    }
}

proof fn lemma_fit_drop(x: Seq<SpecExt>)
    requires exts_fit(x), x.len() > 0,
    ensures exts_fit(x.drop_last()), x.last().data.len() <= 0xffff,
{
    assert forall|i: int| 0 <= i < x.drop_last().len() implies #[trigger] x.drop_last()[i].data.len() <= 0xffff by {
        assert(x.drop_last()[i] == x[i]);
    }
    assert(x.last() == x[x.len() - 1]);
}

pub proof fn lemma_kept_fit(x: Seq<SpecExt>)
    requires exts_fit(x),
    ensures exts_fit(ch2_kept(x)),
    decreases x.len(),
{
    if x.len() > 0 {
        let p = x.drop_last();
        lemma_fit_drop(x);
        lemma_kept_fit(p);
        let k = ch2_kept(p);
        if !ch2_may_change(x.last().ty) {
            assert forall|i: int| 0 <= i < k.push(x.last()).len() implies #[trigger] k.push(x.last())[i].data.len() <= 0xffff by {
                if i < k.len() { assert(k.push(x.last())[i] == k[i]); }
            }
        }
    }
}

/// One extension's encoding parses back to it.
proof fn lemma_ext_one(ty: u16, data: Seq<u8>)
    requires data.len() <= 0xffff,
    ensures rfc_ext_list(spec_ext_bytes(ty, data)) == Some(seq![SpecExt { ty, data }]),
{
    let v = spec_vec_bytes(0xffff, data);
    let b = spec_ext_bytes(ty, data);
    lemma_be_roundtrip(ty as nat, 2, v);
    lemma_vec_roundtrip(data, Seq::<u8>::empty(), 0, 0xffff);
    assert(v + Seq::<u8>::empty() =~= v);
    assert(b.skip(2) =~= v);
    assert(rfc_ext_list(Seq::<u8>::empty()) == Some(Seq::<SpecExt>::empty()));
    assert(seq![SpecExt { ty, data }] + Seq::<SpecExt>::empty() =~= seq![SpecExt { ty, data }]);
}

/// The bytes of fitting extensions parse back to them.
pub proof fn lemma_exts_raw_parse(l: Seq<SpecExt>)
    requires exts_fit(l),
    ensures rfc_ext_list(exts_raw(l)) == Some(l),
    decreases l.len(),
{
    if l.len() == 0 {
        assert(rfc_ext_list(Seq::<u8>::empty()) == Some(Seq::<SpecExt>::empty()));
    } else {
        let p = l.drop_last();
        let e = l.last();
        lemma_fit_drop(l);
        lemma_exts_raw_parse(p);
        lemma_ext_one(e.ty, e.data);
        lemma_extl_append(exts_raw(p), spec_ext_bytes(e.ty, e.data));
        assert(p + seq![SpecExt { ty: e.ty, data: e.data }] =~= l);
    }
}

/// Equal kept bytes are equal kept lists.
pub proof fn lemma_raw_eq(x1: Seq<SpecExt>, x2: Seq<SpecExt>)
    requires exts_fit(x1), exts_fit(x2),
    ensures (exts_raw(ch2_kept(x1)) == exts_raw(ch2_kept(x2))) == (ch2_kept(x1) == ch2_kept(x2)),
{
    lemma_kept_fit(x1);
    lemma_kept_fit(x2);
    lemma_exts_raw_parse(ch2_kept(x1));
    lemma_exts_raw_parse(ch2_kept(x2));
}

/// A type CH2 must repeat is found in the kept list as in the whole list.
pub proof fn lemma_find_kept(x: Seq<SpecExt>, t: u16)
    requires !ch2_may_change(t),
    ensures spec_find(ch2_kept(x), t) == spec_find(x, t),
    decreases x.len(),
{
    if x.len() > 0 {
        let p = x.drop_last();
        lemma_find_kept(p, t);
        lemma_find_push(p, x.last(), t);
        assert(p.push(x.last()) =~= x);
        if !ch2_may_change(x.last().ty) {
            lemma_find_push(ch2_kept(p), x.last(), t);
        }
    }
}

} // verus!
