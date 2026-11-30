//! E9's record in a dump (Task 16, FD-6): the dump's `mono`, `statics`, `asm`, `reifies`, `marks`, `lex`, `crates`, `expns` and `macros` tables
//! (tools/ct-driver/src/dump.rs), mirrored as written, with the decode spec (`decode_e9`, serde's conventions as in
//! `schema`) and its verified decoders. The dumper decides nothing here; `e9` gives the tables their meaning.
#[allow(unused_imports)]
use crate::json::*;
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::schema::*;
use crate::schema::{dec_list, dec_opt_str, dec_opt_usize, dec_str, dec_usize, dec_bool, into_members, is_null, is_obj, key_is, take, take_fld};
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

/// A source position: a source file's name (as the source map prints it) and a byte offset in its text.
#[derive(Debug, PartialEq, Eq)]
pub struct Site { pub file: Vec<u8>, pub off: usize }

/// A cfg record of an HIR owner: `kind` `trace` (a `#[cfg]` that held: `pred` its predicate, `expn` its span's
/// expansion chain), `attr_trace` (a `#[cfg_attr]`: rustc keeps no predicate or span) or `macro` (an expansion of a
/// macro whose definition is named `cfg` or `cfg_select`: `pred` the invocation's source text, `expn` the chain of the
/// code it produced, `site` the invocation's position).
#[derive(Debug, PartialEq, Eq)]
pub struct CfgRec { pub kind: Vec<u8>, pub pred: Option<Vec<u8>>, pub expn: Option<Vec<Expn>>, pub site: Option<Site> }

/// A source lex row: an identifier token (`ident`, `r#` kept) named `cfg`, `cfg_attr`, `cfg_select`, or starting with
/// `verus_keep_ghost`/`verus_verify`, at `file`/`off`; the next token's text (`next`, not whitespace or a comment); the
/// inner text of the delimited group that starts there or after a `!` there (`group`).
#[derive(Debug, PartialEq, Eq)]
pub struct LexRow { pub file: Vec<u8>, pub off: usize, pub ident: Vec<u8>, pub next: Vec<u8>, pub group: Option<Vec<u8>>, pub mac: Option<Vec<u8>> }

/// A local expansion (rustc's hygiene table, every one): its `ExpnKind` (Debug), its macro def's path and crate (`None`
/// without a macro def), its parent's index and its call site.
#[derive(Debug, PartialEq, Eq)]
pub struct ExpnRow {
    pub id: usize, pub kind: Vec<u8>, pub mac: Option<Vec<u8>>, pub krate: Option<Vec<u8>>, pub mhash: Option<Vec<u8>>, pub parent: Option<usize>,
    pub site: Option<Site>,
}

/// A macro def of another crate that some local expansion used: how metadata loads it (`MacroDef` or `ProcMacro`),
/// whether it is `#[rustc_builtin_macro]`, and a `MacroDef`'s body text (lexed into `lex` as `macro <krate> <path>`).
#[derive(Debug, PartialEq, Eq)]
pub struct MacroRow { pub hash: Vec<u8>, pub krate: Vec<u8>, pub path: Vec<u8>, pub loaded: Vec<u8>, pub builtin: bool, pub body: Option<Vec<u8>> }

/// A crate of the compilation: its name and its root source file's name.
#[derive(Debug, PartialEq, Eq)]
pub struct CrateRow { pub name: Vec<u8>, pub src: Vec<u8> }

/// One def: its `DefPathHash` (hex), path, parent, `DefKind` (Debug), expansion chain from `expn_that_defined`
/// (innermost first), tool attributes and cfg records (empty unless the def is an HIR owner); for a local impl, its
/// self type's ADT. `expn`, `attrs` and `cfgs` are `None` for a def of another crate.
#[derive(Debug, PartialEq, Eq)]
pub struct Mark {
    pub def: DefId,
    pub hash: Vec<u8>,
    pub path: Vec<u8>,
    pub parent: Option<DefId>,
    pub kind: Vec<u8>,
    pub expn: Option<Vec<Expn>>,
    pub attrs: Option<Vec<Vec<u8>>>,
    pub cfgs: Option<Vec<CfgRec>>,
    pub self_adt: Option<DefId>,
}

/// A codegenned static: its path, whether it is thread-local, and the fns its initializer's pointers reach.
#[derive(Debug, PartialEq, Eq)]
pub struct StaticRow { pub def: DefId, pub path: Vec<u8>, pub tls: bool, pub raw: Vec<InstanceDef> }

/// A codegenned global asm item.
#[derive(Debug, PartialEq, Eq)]
pub struct AsmRow { pub def: DefId, pub path: Vec<u8> }

/// The dump's `e9` object: rustc's `share_generics` setting and the tables.
#[derive(Debug, PartialEq, Eq)]
pub struct E9Rec {
    pub share_generics: bool,
    pub mono: Vec<MonoRow>,
    pub statics: Vec<StaticRow>,
    pub asm: Vec<AsmRow>,
    pub reifies: Vec<ReifyRow>,
    pub marks: Vec<Mark>,
    pub lex: Vec<LexRow>,
    pub crates: Vec<CrateRow>,
    pub expns: Vec<ExpnRow>,
    pub macros: Vec<MacroRow>,
    pub args: Vec<Vec<u8>>,
}

// ------------------------------------------------------------------ the decode spec

pub open spec fn decode_ids(j: Json, xs: Seq<usize>) -> bool { decode_list(j, xs, |j: Json, x: usize| decode_usize(j, x)) }

pub open spec fn decode_opt_ids(j: Json, x: Option<Vec<usize>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_ids(j, v@) }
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

pub open spec fn decode_site(j: Json, x: Site) -> bool {
    obj(j, 2) && key(j, 0) == b"file"@ && decode_str(fld(j, 0), x.file) && key(j, 1) == b"off"@ && decode_usize(fld(j, 1), x.off)
}

pub open spec fn decode_opt_site(j: Json, x: Option<Site>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_site(j, v) }
}

pub open spec fn decode_cfg(j: Json, x: CfgRec) -> bool {
    obj(j, 4)
    && key(j, 0) == b"kind"@ && decode_str(fld(j, 0), x.kind)
    && key(j, 1) == b"pred"@ && decode_opt_str(fld(j, 1), x.pred)
    && key(j, 2) == b"expn"@ && decode_opt_expns(fld(j, 2), x.expn)
    && key(j, 3) == b"site"@ && decode_opt_site(fld(j, 3), x.site)
}

pub open spec fn decode_lex_row(j: Json, x: LexRow) -> bool {
    obj(j, 6)
    && key(j, 0) == b"file"@ && decode_str(fld(j, 0), x.file)
    && key(j, 1) == b"off"@ && decode_usize(fld(j, 1), x.off)
    && key(j, 2) == b"ident"@ && decode_str(fld(j, 2), x.ident)
    && key(j, 3) == b"next"@ && decode_str(fld(j, 3), x.next)
    && key(j, 4) == b"group"@ && decode_opt_str(fld(j, 4), x.group)
    && key(j, 5) == b"mac"@ && decode_opt_str(fld(j, 5), x.mac)
}

pub open spec fn decode_crate_row(j: Json, x: CrateRow) -> bool {
    obj(j, 2) && key(j, 0) == b"name"@ && decode_str(fld(j, 0), x.name) && key(j, 1) == b"src"@ && decode_str(fld(j, 1), x.src)
}

pub open spec fn decode_expn_row(j: Json, x: ExpnRow) -> bool {
    obj(j, 7)
    && key(j, 0) == b"id"@ && decode_usize(fld(j, 0), x.id)
    && key(j, 1) == b"kind"@ && decode_str(fld(j, 1), x.kind)
    && key(j, 2) == b"mac"@ && decode_opt_str(fld(j, 2), x.mac)
    && key(j, 3) == b"krate"@ && decode_opt_str(fld(j, 3), x.krate)
    && key(j, 4) == b"mhash"@ && decode_opt_str(fld(j, 4), x.mhash)
    && key(j, 5) == b"parent"@ && decode_opt_usize(fld(j, 5), x.parent)
    && key(j, 6) == b"site"@ && decode_opt_site(fld(j, 6), x.site)
}

pub open spec fn decode_macro_row(j: Json, x: MacroRow) -> bool {
    obj(j, 6)
    && key(j, 0) == b"hash"@ && decode_str(fld(j, 0), x.hash)
    && key(j, 1) == b"krate"@ && decode_str(fld(j, 1), x.krate)
    && key(j, 2) == b"path"@ && decode_str(fld(j, 2), x.path)
    && key(j, 3) == b"loaded"@ && decode_str(fld(j, 3), x.loaded)
    && key(j, 4) == b"builtin"@ && decode_bool(fld(j, 4), x.builtin)
    && key(j, 5) == b"body"@ && decode_opt_str(fld(j, 5), x.body)
}

pub open spec fn decode_expn_rows(j: Json, xs: Seq<ExpnRow>) -> bool { decode_list(j, xs, |j: Json, x: ExpnRow| decode_expn_row(j, x)) }
pub open spec fn decode_macro_rows(j: Json, xs: Seq<MacroRow>) -> bool { decode_list(j, xs, |j: Json, x: MacroRow| decode_macro_row(j, x)) }

pub open spec fn decode_lex_rows(j: Json, xs: Seq<LexRow>) -> bool { decode_list(j, xs, |j: Json, x: LexRow| decode_lex_row(j, x)) }
pub open spec fn decode_crate_rows(j: Json, xs: Seq<CrateRow>) -> bool { decode_list(j, xs, |j: Json, x: CrateRow| decode_crate_row(j, x)) }

pub open spec fn decode_cfgs(j: Json, xs: Seq<CfgRec>) -> bool { decode_list(j, xs, |j: Json, x: CfgRec| decode_cfg(j, x)) }

pub open spec fn decode_opt_cfgs(j: Json, x: Option<Vec<CfgRec>>) -> bool {
    match x { None => j == Json::Null, Some(v) => decode_cfgs(j, v@) }
}

pub open spec fn decode_mark(j: Json, x: Mark) -> bool {
    obj(j, 9)
    && key(j, 0) == b"def"@ && decode_usize(fld(j, 0), x.def)
    && key(j, 1) == b"hash"@ && decode_str(fld(j, 1), x.hash)
    && key(j, 2) == b"path"@ && decode_str(fld(j, 2), x.path)
    && key(j, 3) == b"parent"@ && decode_opt_usize(fld(j, 3), x.parent)
    && key(j, 4) == b"kind"@ && decode_str(fld(j, 4), x.kind)
    && key(j, 5) == b"expn"@ && decode_opt_expns(fld(j, 5), x.expn)
    && key(j, 6) == b"attrs"@ && decode_opt_strs(fld(j, 6), x.attrs)
    && key(j, 7) == b"cfgs"@ && decode_opt_cfgs(fld(j, 7), x.cfgs)
    && key(j, 8) == b"self_adt"@ && decode_opt_usize(fld(j, 8), x.self_adt)
}

pub open spec fn decode_monos(j: Json, xs: Seq<MonoRow>) -> bool { decode_list(j, xs, |j: Json, x: MonoRow| decode_mono_row(j, x)) }
pub open spec fn decode_reifies(j: Json, xs: Seq<ReifyRow>) -> bool { decode_list(j, xs, |j: Json, x: ReifyRow| decode_reify_row(j, x)) }
pub open spec fn decode_marks(j: Json, xs: Seq<Mark>) -> bool { decode_list(j, xs, |j: Json, x: Mark| decode_mark(j, x)) }

pub open spec fn decode_static_row(j: Json, x: StaticRow) -> bool {
    obj(j, 4)
    && key(j, 0) == b"def"@ && decode_usize(fld(j, 0), x.def)
    && key(j, 1) == b"path"@ && decode_str(fld(j, 1), x.path)
    && key(j, 2) == b"tls"@ && decode_bool(fld(j, 2), x.tls)
    && key(j, 3) == b"raw"@ && decode_ids(fld(j, 3), x.raw@)
}

pub open spec fn decode_asm_row(j: Json, x: AsmRow) -> bool {
    obj(j, 2)
    && key(j, 0) == b"def"@ && decode_usize(fld(j, 0), x.def)
    && key(j, 1) == b"path"@ && decode_str(fld(j, 1), x.path)
}

pub open spec fn decode_static_rows(j: Json, xs: Seq<StaticRow>) -> bool { decode_list(j, xs, |j: Json, x: StaticRow| decode_static_row(j, x)) }
pub open spec fn decode_asm_rows(j: Json, xs: Seq<AsmRow>) -> bool { decode_list(j, xs, |j: Json, x: AsmRow| decode_asm_row(j, x)) }

/// The `e9` object.
pub open spec fn decode_e9_obj(j: Json, x: E9Rec) -> bool {
    obj(j, 11)
    && key(j, 0) == b"share_generics"@ && decode_bool(fld(j, 0), x.share_generics)
    && key(j, 1) == b"mono"@ && decode_monos(fld(j, 1), x.mono@)
    && key(j, 2) == b"statics"@ && decode_static_rows(fld(j, 2), x.statics@)
    && key(j, 3) == b"asm"@ && decode_asm_rows(fld(j, 3), x.asm@)
    && key(j, 4) == b"reifies"@ && decode_reifies(fld(j, 4), x.reifies@)
    && key(j, 5) == b"marks"@ && decode_marks(fld(j, 5), x.marks@)
    && key(j, 6) == b"lex"@ && decode_lex_rows(fld(j, 6), x.lex@)
    && key(j, 7) == b"crates"@ && decode_crate_rows(fld(j, 7), x.crates@)
    && key(j, 8) == b"expns"@ && decode_expn_rows(fld(j, 8), x.expns@)
    && key(j, 9) == b"macros"@ && decode_macro_rows(fld(j, 9), x.macros@)
    && key(j, 10) == b"args"@ && decode_strs(fld(j, 10), x.args@)
}

/// E9's record of the dump object `j` (whose other tables `schema::decode_crate` reads).
pub open spec fn decode_e9(j: Json, x: E9Rec) -> bool {
    obj(j, 12) && key(j, 11) == b"e9"@ && decode_e9_obj(fld(j, 11), x)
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

fn dec_site(j: Json) -> (r: Option<Site>)
    ensures match r { Some(x) => decode_site(j, x), None => forall|x: Site| !decode_site(j, x) },
{
    if !(is_obj(&j, 2) && key_is(&j, 0, b"file") && key_is(&j, 1, b"off")) { return None; }
    let mut f = into_members(j);
    let file = dec_str(take_fld(&mut f, 0))?;
    let off = dec_usize(take_fld(&mut f, 1))?;
    Some(Site { file, off })
}

fn dec_opt_site(j: Json) -> (r: Option<Option<Site>>)
    ensures match r { Some(x) => decode_opt_site(j, x), None => forall|x: Option<Site>| !decode_opt_site(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_site(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Site>| !decode_opt_site(j, x) by { if x is Some { assert(!decode_site(j, x->Some_0)); } }
            None
        },
    }
}

fn dec_cfg(j: Json) -> (r: Option<CfgRec>)
    ensures match r { Some(x) => decode_cfg(j, x), None => forall|x: CfgRec| !decode_cfg(j, x) },
{
    if !(is_obj(&j, 4) && key_is(&j, 0, b"kind") && key_is(&j, 1, b"pred") && key_is(&j, 2, b"expn") && key_is(&j, 3, b"site")) {
        return None;
    }
    let mut f = into_members(j);
    let kind = dec_str(take_fld(&mut f, 0))?;
    let pred = dec_opt_str(take_fld(&mut f, 1))?;
    let expn = dec_opt_expns(take_fld(&mut f, 2))?;
    let site = dec_opt_site(take_fld(&mut f, 3))?;
    Some(CfgRec { kind, pred, expn, site })
}

fn dec_lex_row(j: Json) -> (r: Option<LexRow>)
    ensures match r { Some(x) => decode_lex_row(j, x), None => forall|x: LexRow| !decode_lex_row(j, x) },
{
    if !(is_obj(&j, 6) && key_is(&j, 0, b"file") && key_is(&j, 1, b"off") && key_is(&j, 2, b"ident") && key_is(&j, 3, b"next")
        && key_is(&j, 4, b"group") && key_is(&j, 5, b"mac")) { return None; }
    let mut f = into_members(j);
    let file = dec_str(take_fld(&mut f, 0))?;
    let off = dec_usize(take_fld(&mut f, 1))?;
    let ident = dec_str(take_fld(&mut f, 2))?;
    let next = dec_str(take_fld(&mut f, 3))?;
    let group = dec_opt_str(take_fld(&mut f, 4))?;
    let mac = dec_opt_str(take_fld(&mut f, 5))?;
    Some(LexRow { file, off, ident, next, group, mac })
}

fn dec_expn_row(j: Json) -> (r: Option<ExpnRow>)
    ensures match r { Some(x) => decode_expn_row(j, x), None => forall|x: ExpnRow| !decode_expn_row(j, x) },
{
    if !(is_obj(&j, 7) && key_is(&j, 0, b"id") && key_is(&j, 1, b"kind") && key_is(&j, 2, b"mac") && key_is(&j, 3, b"krate")
        && key_is(&j, 4, b"mhash") && key_is(&j, 5, b"parent") && key_is(&j, 6, b"site")) { return None; }
    let mut f = into_members(j);
    let id = dec_usize(take_fld(&mut f, 0))?;
    let kind = dec_str(take_fld(&mut f, 1))?;
    let mac = dec_opt_str(take_fld(&mut f, 2))?;
    let krate = dec_opt_str(take_fld(&mut f, 3))?;
    let mhash = dec_opt_str(take_fld(&mut f, 4))?;
    let parent = dec_opt_usize(take_fld(&mut f, 5))?;
    let site = dec_opt_site(take_fld(&mut f, 6))?;
    Some(ExpnRow { id, kind, mac, krate, mhash, parent, site })
}

fn dec_macro_row(j: Json) -> (r: Option<MacroRow>)
    ensures match r { Some(x) => decode_macro_row(j, x), None => forall|x: MacroRow| !decode_macro_row(j, x) },
{
    if !(is_obj(&j, 6) && key_is(&j, 0, b"hash") && key_is(&j, 1, b"krate") && key_is(&j, 2, b"path") && key_is(&j, 3, b"loaded")
        && key_is(&j, 4, b"builtin") && key_is(&j, 5, b"body")) { return None; }
    let mut f = into_members(j);
    let hash = dec_str(take_fld(&mut f, 0))?;
    let krate = dec_str(take_fld(&mut f, 1))?;
    let path = dec_str(take_fld(&mut f, 2))?;
    let loaded = dec_str(take_fld(&mut f, 3))?;
    let builtin = dec_bool(take_fld(&mut f, 4))?;
    let body = dec_opt_str(take_fld(&mut f, 5))?;
    Some(MacroRow { hash, krate, path, loaded, builtin, body })
}

fn dec_crate_row(j: Json) -> (r: Option<CrateRow>)
    ensures match r { Some(x) => decode_crate_row(j, x), None => forall|x: CrateRow| !decode_crate_row(j, x) },
{
    if !(is_obj(&j, 2) && key_is(&j, 0, b"name") && key_is(&j, 1, b"src")) { return None; }
    let mut f = into_members(j);
    let name = dec_str(take_fld(&mut f, 0))?;
    let src = dec_str(take_fld(&mut f, 1))?;
    Some(CrateRow { name, src })
}

fn dec_opt_cfgs(j: Json) -> (r: Option<Option<Vec<CfgRec>>>)
    ensures match r { Some(x) => decode_opt_cfgs(j, x), None => forall|x: Option<Vec<CfgRec>>| !decode_opt_cfgs(j, x) },
{
    if is_null(&j) { return Some(None); }
    match dec_cfgs(j) {
        Some(v) => Some(Some(v)),
        None => {
            assert forall|x: Option<Vec<CfgRec>>| !decode_opt_cfgs(j, x) by { if x is Some { assert(!decode_cfgs(j, x->Some_0@)); } }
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

fn dec_static_row(j: Json) -> (r: Option<StaticRow>)
    ensures match r { Some(x) => decode_static_row(j, x), None => forall|x: StaticRow| !decode_static_row(j, x) },
{
    if !(is_obj(&j, 4) && key_is(&j, 0, b"def") && key_is(&j, 1, b"path") && key_is(&j, 2, b"tls") && key_is(&j, 3, b"raw")) {
        return None;
    }
    let mut f = into_members(j);
    let def = dec_usize(take_fld(&mut f, 0))?;
    let path = dec_str(take_fld(&mut f, 1))?;
    let tls = dec_bool(take_fld(&mut f, 2))?;
    let raw = dec_ids(take_fld(&mut f, 3))?;
    Some(StaticRow { def, path, tls, raw })
}

fn dec_asm_row(j: Json) -> (r: Option<AsmRow>)
    ensures match r { Some(x) => decode_asm_row(j, x), None => forall|x: AsmRow| !decode_asm_row(j, x) },
{
    if !(is_obj(&j, 2) && key_is(&j, 0, b"def") && key_is(&j, 1, b"path")) { return None; }
    let mut f = into_members(j);
    let def = dec_usize(take_fld(&mut f, 0))?;
    let path = dec_str(take_fld(&mut f, 1))?;
    Some(AsmRow { def, path })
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
    if !(is_obj(&j, 9) && key_is(&j, 0, b"def") && key_is(&j, 1, b"hash") && key_is(&j, 2, b"path")
        && key_is(&j, 3, b"parent") && key_is(&j, 4, b"kind") && key_is(&j, 5, b"expn") && key_is(&j, 6, b"attrs")
        && key_is(&j, 7, b"cfgs") && key_is(&j, 8, b"self_adt")) {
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
    let cfgs = dec_opt_cfgs(take_fld(&mut f, 7))?;
    let self_adt = dec_opt_usize(take_fld(&mut f, 8))?;
    Some(Mark { def, hash, path, parent, kind, expn, attrs, cfgs, self_adt })
}

} // verus!

dec_list!(dec_ids, usize, decode_ids, decode_usize, dec_usize);
dec_list!(dec_expns, Expn, decode_expns, decode_expn, dec_expn);
dec_list!(dec_cfgs, CfgRec, decode_cfgs, decode_cfg, dec_cfg);
dec_list!(dec_monos, MonoRow, decode_monos, decode_mono_row, dec_mono_row);
dec_list!(dec_reifies, ReifyRow, decode_reifies, decode_reify_row, dec_reify_row);
dec_list!(dec_static_rows, StaticRow, decode_static_rows, decode_static_row, dec_static_row);
dec_list!(dec_asm_rows, AsmRow, decode_asm_rows, decode_asm_row, dec_asm_row);
dec_list!(dec_marks, Mark, decode_marks, decode_mark, dec_mark);
dec_list!(dec_lex_rows, LexRow, decode_lex_rows, decode_lex_row, dec_lex_row);
dec_list!(dec_crate_rows, CrateRow, decode_crate_rows, decode_crate_row, dec_crate_row);
dec_list!(dec_expn_rows, ExpnRow, decode_expn_rows, decode_expn_row, dec_expn_row);
dec_list!(dec_macro_rows, MacroRow, decode_macro_rows, decode_macro_row, dec_macro_row);

verus! {

/// Decodes E9's record, the `e9` member `schema::decode_parts` hands back from the dump object `j`.
pub fn dec_e9(Ghost(j): Ghost<Json>, o: Json) -> (r: Option<E9Rec>)
    requires obj(j, 12), key(j, 11) == b"e9"@, o == fld(j, 11),
    ensures match r { Some(x) => decode_e9(j, x), None => forall|x: E9Rec| !decode_e9(j, x) },
{
    if !(is_obj(&o, 11) && key_is(&o, 0, b"share_generics") && key_is(&o, 1, b"mono") && key_is(&o, 2, b"statics")
        && key_is(&o, 3, b"asm") && key_is(&o, 4, b"reifies") && key_is(&o, 5, b"marks") && key_is(&o, 6, b"lex")
        && key_is(&o, 7, b"crates") && key_is(&o, 8, b"expns") && key_is(&o, 9, b"macros") && key_is(&o, 10, b"args")) { return None; }
    let mut f = into_members(o);
    let share_generics = match dec_bool(take_fld(&mut f, 0)) { Some(v) => v, None => { return None; } };
    let mono = match dec_monos(take_fld(&mut f, 1)) { Some(v) => v, None => { return None; } };
    let statics = match dec_static_rows(take_fld(&mut f, 2)) { Some(v) => v, None => { return None; } };
    let asm = match dec_asm_rows(take_fld(&mut f, 3)) { Some(v) => v, None => { return None; } };
    let reifies = match dec_reifies(take_fld(&mut f, 4)) { Some(v) => v, None => { return None; } };
    let marks = match dec_marks(take_fld(&mut f, 5)) { Some(v) => v, None => { return None; } };
    let lex = match dec_lex_rows(take_fld(&mut f, 6)) { Some(v) => v, None => { return None; } };
    let crates = match dec_crate_rows(take_fld(&mut f, 7)) { Some(v) => v, None => { return None; } };
    let expns = match dec_expn_rows(take_fld(&mut f, 8)) { Some(v) => v, None => { return None; } };
    let macros = match dec_macro_rows(take_fld(&mut f, 9)) { Some(v) => v, None => { return None; } };
    let args = match crate::schema::dec_strs(take_fld(&mut f, 10)) { Some(v) => v, None => { return None; } };
    Some(E9Rec { share_generics, mono, statics, asm, reifies, marks, lex, crates, expns, macros, args })
}

} // verus!
