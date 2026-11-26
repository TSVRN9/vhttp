//! `decode_e9` is functional up to views (Task 16, FD-6; review I5): two records one dump object decodes to agree on
//! every field, a `Vec` up to its view (vstd's `Vec` has no extensional equality, so view equality is the strongest
//! statement there is; a byte string decodes exactly, `decode_str` being `j == Json::Str(x)`).
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::json::*;
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::schema::*;
use vstd::prelude::*;

verus! {

pub open spec fn ov<T>(x: Option<Vec<T>>) -> Option<Seq<T>> { match x { Some(v) => Some(v@), None => None } }

pub open spec fn mono_view(x: MonoRow) -> (usize, bool, Option<Seq<usize>>, Option<Seq<usize>>, Seq<usize>, Seq<usize>) {
    (x.inst, x.entry, ov(x.uses), ov(x.mentions), x.raw@, x.statics@)
}

pub open spec fn static_view(x: StaticRow) -> (usize, Vec<u8>, bool, Seq<usize>) { (x.def, x.path, x.tls, x.raw@) }

pub open spec fn cfg_view(x: CfgRec) -> (Vec<u8>, Option<Vec<u8>>, Option<Seq<Expn>>) { (x.kind, x.pred, ov(x.expn)) }

pub open spec fn ocv(x: Option<Vec<CfgRec>>) -> Option<Seq<(Vec<u8>, Option<Vec<u8>>, Option<Seq<Expn>>)>> {
    match x { Some(v) => Some(v@.map_values(|c: CfgRec| cfg_view(c))), None => None }
}

pub open spec fn mark_view(x: Mark) -> (usize, Vec<u8>, Vec<u8>, Option<usize>, Vec<u8>, Option<Seq<Expn>>, Option<Seq<Vec<u8>>>,
    Option<Seq<(Vec<u8>, Option<Vec<u8>>, Option<Seq<Expn>>)>>)
{
    (x.def, x.hash, x.path, x.parent, x.kind, ov(x.expn), ov(x.attrs), ocv(x.cfgs))
}

/// E9's record up to the views of its `Vec`s.
pub open spec fn e9_view(x: E9Rec) -> (bool, Seq<(usize, bool, Option<Seq<usize>>, Option<Seq<usize>>, Seq<usize>, Seq<usize>)>,
    Seq<(usize, Vec<u8>, bool, Seq<usize>)>, Seq<AsmRow>, Seq<ReifyRow>,
    Seq<(usize, Vec<u8>, Vec<u8>, Option<usize>, Vec<u8>, Option<Seq<Expn>>, Option<Seq<Vec<u8>>>,
        Option<Seq<(Vec<u8>, Option<Vec<u8>>, Option<Seq<Expn>>)>>)>)
{
    (x.share_generics, x.mono@.map_values(|r: MonoRow| mono_view(r)), x.statics@.map_values(|r: StaticRow| static_view(r)),
        x.asm@, x.reifies@, x.marks@.map_values(|r: Mark| mark_view(r)))
}

proof fn lemma_ids(j: Json, a: Seq<usize>, b: Seq<usize>)
    requires decode_ids(j, a), decode_ids(j, b),
    ensures a == b,
{
    assert(a =~= b);
}

proof fn lemma_opt_ids(j: Json, a: Option<Vec<usize>>, b: Option<Vec<usize>>)
    requires decode_opt_ids(j, a), decode_opt_ids(j, b),
    ensures ov(a) == ov(b),
{
    if a is Some && b is Some { lemma_ids(j, a->Some_0@, b->Some_0@); }
}

proof fn lemma_mono(j: Json, a: MonoRow, b: MonoRow)
    requires decode_mono_row(j, a), decode_mono_row(j, b),
    ensures mono_view(a) == mono_view(b),
{
    lemma_opt_ids(fld(j, 2), a.uses, b.uses);
    lemma_opt_ids(fld(j, 3), a.mentions, b.mentions);
    lemma_ids(fld(j, 4), a.raw@, b.raw@);
    lemma_ids(fld(j, 5), a.statics@, b.statics@);
}

proof fn lemma_static(j: Json, a: StaticRow, b: StaticRow)
    requires decode_static_row(j, a), decode_static_row(j, b),
    ensures static_view(a) == static_view(b),
{
    lemma_ids(fld(j, 3), a.raw@, b.raw@);
}

proof fn lemma_expns(j: Json, a: Seq<Expn>, b: Seq<Expn>)
    requires decode_expns(j, a), decode_expns(j, b),
    ensures a == b,
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        let (x, y, e) = (a[i], b[i], items(j)[i]);
        assert(decode_expn(e, x) && decode_expn(e, y));
        assert(x.mac == y.mac && x.krate == y.krate);
    }
    assert(a =~= b);
}

proof fn lemma_mark(j: Json, a: Mark, b: Mark)
    requires decode_mark(j, a), decode_mark(j, b),
    ensures mark_view(a) == mark_view(b),
{
    if a.expn is Some && b.expn is Some { lemma_expns(fld(j, 5), a.expn->Some_0@, b.expn->Some_0@); }
    if a.attrs is Some && b.attrs is Some { assert(a.attrs->Some_0@ =~= b.attrs->Some_0@); }
    if a.cfgs is Some && b.cfgs is Some {
        let (u, v, o) = (a.cfgs->Some_0@, b.cfgs->Some_0@, fld(j, 7));
        assert forall|i: int| 0 <= i < u.len() implies cfg_view(u[i]) == cfg_view(v[i]) by {
            let e = items(o)[i];
            assert(decode_cfg(e, u[i]) && decode_cfg(e, v[i]));
            if u[i].expn is Some && v[i].expn is Some { lemma_expns(fld(e, 2), u[i].expn->Some_0@, v[i].expn->Some_0@); }
        }
        assert(u.map_values(|c: CfgRec| cfg_view(c)) =~= v.map_values(|c: CfgRec| cfg_view(c)));
    }
}

/// **`decode_e9` is functional up to views.**
pub proof fn lemma_decode_e9_func(j: Json, a: E9Rec, b: E9Rec)
    requires decode_e9(j, a), decode_e9(j, b),
    ensures e9_view(a) == e9_view(b),
{
    let o = fld(j, 11);
    assert forall|i: int| 0 <= i < a.mono@.len() implies mono_view(a.mono@[i]) == mono_view(b.mono@[i]) by {
        lemma_mono(items(fld(o, 1))[i], a.mono@[i], b.mono@[i]);
    }
    assert(a.mono@.map_values(|r: MonoRow| mono_view(r)) =~= b.mono@.map_values(|r: MonoRow| mono_view(r)));
    assert forall|i: int| 0 <= i < a.statics@.len() implies static_view(a.statics@[i]) == static_view(b.statics@[i]) by {
        lemma_static(items(fld(o, 2))[i], a.statics@[i], b.statics@[i]);
    }
    assert(a.statics@.map_values(|r: StaticRow| static_view(r)) =~= b.statics@.map_values(|r: StaticRow| static_view(r)));
    assert(a.asm@ =~= b.asm@);
    assert(a.reifies@ =~= b.reifies@);
    assert forall|i: int| 0 <= i < a.marks@.len() implies mark_view(a.marks@[i]) == mark_view(b.marks@[i]) by {
        lemma_mark(items(fld(o, 5))[i], a.marks@[i], b.marks@[i]);
    }
    assert(a.marks@.map_values(|r: Mark| mark_view(r)) =~= b.marks@.map_values(|r: Mark| mark_view(r)));
}

} // verus!
