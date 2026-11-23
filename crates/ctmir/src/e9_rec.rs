//! E9's record in a dump (Task 16, FD-6): the dump's `mono`, `reifies` and `marks` tables
//! (tools/ct-driver/src/dump.rs), mirrored as written, with the decode spec (`decode_e9`, serde's conventions as in
//! `schema`) and its verified decoders. The dumper decides nothing here; `e9` gives the tables their meaning.
#[allow(unused_imports)]
use crate::json::*;
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::schema::*;
use crate::schema::{dec_list, dec_opt_usize, dec_str, dec_usize, dec_bool, into_members, is_null, is_obj, key_is, take, take_fld};
use vstd::prelude::*;

verus! {

/// One `MonoItem::Fn` of rustc's collection: the instance; whether something outside MIR calls it (the entry fn, an
/// extern indicator); the fns its codegen uses and its MIR mentions (`items_of_instance`; `None` on a normalization
/// error); the fns its vtables and its constants' pointers reach, with no locality filter (`raw`); the statics it
/// uses.
#[derive(Debug, PartialEq, Eq)]
pub struct MonoRow {
    pub inst: InstanceDef,
    pub entry: bool,
    pub uses: Option<Vec<InstanceDef>>,
    pub mentions: Option<Vec<InstanceDef>>,
    pub raw: Vec<InstanceDef>,
    pub statics: Vec<DefId>,
}

/// A `ReifyFnPointer`/`ClosureFnPointer` operand type and the instance it reifies to.
#[derive(Debug, PartialEq, Eq)]
pub struct ReifyRow { pub fn_ty: Ty, pub inst: Option<InstanceDef> }

/// One link of a def's expansion chain: the `ExpnKind` (Debug), the macro's def path and crate (`None` for an
/// expansion without a macro def, e.g. a registered tool attribute).
#[derive(Debug, PartialEq, Eq)]
pub struct Expn { pub kind: Vec<u8>, pub mac: Option<Vec<u8>>, pub krate: Option<Vec<u8>> }

/// One def: its `DefPathHash` (hex), path, parent, `DefKind` (Debug), expansion chain from `expn_that_defined`
/// (innermost first) and tool attributes. `expn` and `attrs` are `None` for a def of another crate.
#[derive(Debug, PartialEq, Eq)]
pub struct Mark {
    pub def: DefId,
    pub hash: Vec<u8>,
    pub path: Vec<u8>,
    pub parent: Option<DefId>,
    pub kind: Vec<u8>,
    pub expn: Option<Vec<Expn>>,
    pub attrs: Option<Vec<Vec<u8>>>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct E9Rec { pub mono: Vec<MonoRow>, pub reifies: Vec<ReifyRow>, pub marks: Vec<Mark> }

// ------------------------------------------------------------------ the decode spec

pub open spec fn decode_ids(j: Json, xs: Seq<usize>) -> bool { decode_list(j, xs, |j: Json, x: usize| decode_usize(j, x)) }

pub open spec fn decode_opt_ids(j: Json, x: Option<Vec<usize>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_ids(j, v@) }
}

pub open spec fn decode_opt_str(j: Json, x: Option<Vec<u8>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_str(j, v) }
}

pub open spec fn decode_opt_strs(j: Json, x: Option<Vec<Vec<u8>>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_strs(j, v@) }
}

pub open spec fn decode_mono_row(j: Json, x: MonoRow) -> bool {
    obj(j, 6)
    && key(j, 0) == b"inst"@ && decode_usize(fld(j, 0), x.inst)
    && key(j, 1) == b"entry"@ && decode_bool(fld(j, 1), x.entry)
    && key(j, 2) == b"uses"@ && decode_opt_ids(fld(j, 2), x.uses)
    && key(j, 3) == b"mentions"@ && decode_opt_ids(fld(j, 3), x.mentions)
    && key(j, 4) == b"raw"@ && decode_ids(fld(j, 4), x.raw@)
    && key(j, 5) == b"statics"@ && decode_ids(fld(j, 5), x.statics@)
}

pub open spec fn decode_reify_row(j: Json, x: ReifyRow) -> bool {
    obj(j, 2)
    && key(j, 0) == b"fn_ty"@ && decode_usize(fld(j, 0), x.fn_ty)
    && key(j, 1) == b"inst"@ && decode_opt_usize(fld(j, 1), x.inst)
}

pub open spec fn decode_expn(j: Json, x: Expn) -> bool {
    obj(j, 3)
    && key(j, 0) == b"kind"@ && decode_str(fld(j, 0), x.kind)
    && key(j, 1) == b"mac"@ && decode_opt_str(fld(j, 1), x.mac)
    && key(j, 2) == b"krate"@ && decode_opt_str(fld(j, 2), x.krate)
}

pub open spec fn decode_expns(j: Json, xs: Seq<Expn>) -> bool { decode_list(j, xs, |j: Json, x: Expn| decode_expn(j, x)) }

pub open spec fn decode_opt_expns(j: Json, x: Option<Vec<Expn>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_expns(j, v@) }
}

pub open spec fn decode_mark(j: Json, x: Mark) -> bool {
    obj(j, 7)
    && key(j, 0) == b"def"@ && decode_usize(fld(j, 0), x.def)
    && key(j, 1) == b"hash"@ && decode_str(fld(j, 1), x.hash)
    && key(j, 2) == b"path"@ && decode_str(fld(j, 2), x.path)
    && key(j, 3) == b"parent"@ && decode_opt_usize(fld(j, 3), x.parent)
    && key(j, 4) == b"kind"@ && decode_str(fld(j, 4), x.kind)
    && key(j, 5) == b"expn"@ && decode_opt_expns(fld(j, 5), x.expn)
    && key(j, 6) == b"attrs"@ && decode_opt_strs(fld(j, 6), x.attrs)
}

pub open spec fn decode_monos(j: Json, xs: Seq<MonoRow>) -> bool { decode_list(j, xs, |j: Json, x: MonoRow| decode_mono_row(j, x)) }
pub open spec fn decode_reifies(j: Json, xs: Seq<ReifyRow>) -> bool { decode_list(j, xs, |j: Json, x: ReifyRow| decode_reify_row(j, x)) }
pub open spec fn decode_marks(j: Json, xs: Seq<Mark>) -> bool { decode_list(j, xs, |j: Json, x: Mark| decode_mark(j, x)) }

/// E9's record of the dump object `j` (whose other tables `schema::decode_crate` reads).
pub open spec fn decode_e9(j: Json, x: E9Rec) -> bool {
    obj(j, 14)
    && key(j, 11) == b"mono"@ && decode_monos(fld(j, 11), x.mono@)
    && key(j, 12) == b"reifies"@ && decode_reifies(fld(j, 12), x.reifies@)
    && key(j, 13) == b"marks"@ && decode_marks(fld(j, 13), x.marks@)
}

// ------------------------------------------------------------------ the decoders

fn dec_opt_ids(j: Json) -> (r: Option<Option<Vec<usize>>>)
    ensures match r { Some(x) => decode_opt_ids(j, x), None => forall|x: Option<Vec<usize>>| !decode_opt_ids(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_ids(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Vec<usize>>| !decode_opt_ids(j, x) by { if x is Some { assert(!decode_ids(j, x->Some_0@)); } }
            None
        },
    }
}

fn dec_opt_str(j: Json) -> (r: Option<Option<Vec<u8>>>)
    ensures match r { Some(x) => decode_opt_str(j, x), None => forall|x: Option<Vec<u8>>| !decode_opt_str(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_str(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Vec<u8>>| !decode_opt_str(j, x) by { if x is Some { assert(!decode_str(j, x->Some_0)); } }
            None
        },
    }
}

fn dec_opt_strs(j: Json) -> (r: Option<Option<Vec<Vec<u8>>>>)
    ensures match r { Some(x) => decode_opt_strs(j, x), None => forall|x: Option<Vec<Vec<u8>>>| !decode_opt_strs(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_strs(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Vec<Vec<u8>>>| !decode_opt_strs(j, x) by { if x is Some { assert(!decode_strs(j, x->Some_0@)); } }
            None
        },
    }
}

fn dec_opt_expns(j: Json) -> (r: Option<Option<Vec<Expn>>>)
    ensures match r { Some(x) => decode_opt_expns(j, x), None => forall|x: Option<Vec<Expn>>| !decode_opt_expns(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_expns(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Vec<Expn>>| !decode_opt_expns(j, x) by { if x is Some { assert(!decode_expns(j, x->Some_0@)); } }
            None
        },
    }
}

fn dec_mono_row(j: Json) -> (r: Option<MonoRow>)
    ensures match r { Some(x) => decode_mono_row(j, x), None => forall|x: MonoRow| !decode_mono_row(j, x) },
{
    if !(is_obj(&j, 6) && key_is(&j, 0, b"inst") && key_is(&j, 1, b"entry") && key_is(&j, 2, b"uses")
        && key_is(&j, 3, b"mentions") && key_is(&j, 4, b"raw") && key_is(&j, 5, b"statics")) { return None; }
    let mut f = into_members(j);
    let inst = dec_usize(take_fld(&mut f, 0))?;
    let entry = dec_bool(take_fld(&mut f, 1))?;
    let uses = dec_opt_ids(take_fld(&mut f, 2))?;
    let mentions = dec_opt_ids(take_fld(&mut f, 3))?;
    let raw = dec_ids(take_fld(&mut f, 4))?;
    let statics = dec_ids(take_fld(&mut f, 5))?;
    Some(MonoRow { inst, entry, uses, mentions, raw, statics })
}

fn dec_reify_row(j: Json) -> (r: Option<ReifyRow>)
    ensures match r { Some(x) => decode_reify_row(j, x), None => forall|x: ReifyRow| !decode_reify_row(j, x) },
{
    if !(is_obj(&j, 2) && key_is(&j, 0, b"fn_ty") && key_is(&j, 1, b"inst")) { return None; }
    let mut f = into_members(j);
    let fn_ty = dec_usize(take_fld(&mut f, 0))?;
    let inst = dec_opt_usize(take_fld(&mut f, 1))?;
    Some(ReifyRow { fn_ty, inst })
}

fn dec_expn(j: Json) -> (r: Option<Expn>)
    ensures match r { Some(x) => decode_expn(j, x), None => forall|x: Expn| !decode_expn(j, x) },
{
    if !(is_obj(&j, 3) && key_is(&j, 0, b"kind") && key_is(&j, 1, b"mac") && key_is(&j, 2, b"krate")) { return None; }
    let mut f = into_members(j);
    let kind = dec_str(take_fld(&mut f, 0))?;
    let mac = dec_opt_str(take_fld(&mut f, 1))?;
    let krate = dec_opt_str(take_fld(&mut f, 2))?;
    Some(Expn { kind, mac, krate })
}

fn dec_mark(j: Json) -> (r: Option<Mark>)
    ensures match r { Some(x) => decode_mark(j, x), None => forall|x: Mark| !decode_mark(j, x) },
{
    if !(is_obj(&j, 7) && key_is(&j, 0, b"def") && key_is(&j, 1, b"hash") && key_is(&j, 2, b"path")
        && key_is(&j, 3, b"parent") && key_is(&j, 4, b"kind") && key_is(&j, 5, b"expn") && key_is(&j, 6, b"attrs")) {
        return None;
    }
    let mut f = into_members(j);
    let def = dec_usize(take_fld(&mut f, 0))?;
    let hash = dec_str(take_fld(&mut f, 1))?;
    let path = dec_str(take_fld(&mut f, 2))?;
    let parent = dec_opt_usize(take_fld(&mut f, 3))?;
    let kind = dec_str(take_fld(&mut f, 4))?;
    let expn = dec_opt_expns(take_fld(&mut f, 5))?;
    let attrs = dec_opt_strs(take_fld(&mut f, 6))?;
    Some(Mark { def, hash, path, parent, kind, expn, attrs })
}

} // verus!

dec_list!(dec_ids, usize, decode_ids, decode_usize, dec_usize);
dec_list!(dec_expns, Expn, decode_expns, decode_expn, dec_expn);
dec_list!(dec_monos, MonoRow, decode_monos, decode_mono_row, dec_mono_row);
dec_list!(dec_reifies, ReifyRow, decode_reifies, decode_reify_row, dec_reify_row);
dec_list!(dec_marks, Mark, decode_marks, decode_mark, dec_mark);

verus! {

/// Decodes E9's three tables, as `schema::decode_parts` hands them back from the dump object `j`.
pub fn dec_e9(Ghost(j): Ghost<Json>, a: Json, b: Json, c: Json) -> (r: Option<E9Rec>)
    requires obj(j, 14), key(j, 11) == b"mono"@, key(j, 12) == b"reifies"@, key(j, 13) == b"marks"@,
        a == fld(j, 11), b == fld(j, 12), c == fld(j, 13),
    ensures match r { Some(x) => decode_e9(j, x), None => forall|x: E9Rec| !decode_e9(j, x) },
{
    let mono = match dec_monos(a) {
        Some(v) => v,
        None => { assert forall|x: E9Rec| !decode_e9(j, x) by {} return None; },
    };
    let reifies = match dec_reifies(b) {
        Some(v) => v,
        None => { assert forall|x: E9Rec| !decode_e9(j, x) by {} return None; },
    };
    let marks = match dec_marks(c) {
        Some(v) => v,
        None => { assert forall|x: E9Rec| !decode_e9(j, x) by {} return None; },
    };
    Some(E9Rec { mono, reifies, marks })
}

} // verus!
