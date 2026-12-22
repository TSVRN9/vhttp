//! ct-dump (TRUSTED, unverified, decision-free): the driver writes `$CT_OUT/mir-<crate>.json`, the spec's §Dump
//! object: rustc_public values and query answers, each `serde_json::to_string`'d, plus the tables that say what an
//! integer id denotes. Bodies: the closure from every monomorphic local fn item and every `MonoItem::Fn` of rustc's
//! own collection (`mono`) over every resolved callee, reified fn, used or mentioned item and drop glue, in any crate.
//! E9's record (Task 16, FD-6), the object `e9`: `share_generics`; `mono` (each codegenned instance; whether it is called from outside MIR, the entry fn
//! or an extern indicator; the items its codegen uses and its MIR mentions, the collector's own `items_of_instance`
//! answer; and `raw`, what its vtables, constants' pointers, thread-local refs and inline-asm symbols reach with no
//! locality filter, raw.rs), `statics` (each codegenned static, thread-local or not, with what its initializer reaches),
//! `asm` (each global asm item), `reifies` (each `ReifyFnPointer`/`ClosureFnPointer` operand type with the instance it reifies to) and `marks`
//! (each dumped instance's def and its ancestors: path, parent, `DefKind`, the `expn_that_defined` chain, the tool
//! attributes, cfg records, an impl's self-type ADT), `lex` (the crate's own source files' `cfg`-family and Verus-cfg
//! identifiers, with the next token and the group that follows; also every other crate's `macro_rules` body some local
//! expansion used), `crates` (each crate's name and root source file), `expns` (every local expansion, from rustc's
//! hygiene table: its size is read from the printed table, `debug_hygiene_data`, which the dump rests on: TRUSTED.md,
//! the dump's row) and `macros` (each other crate's macro def those expansions used: loaded as a `MacroDef` or a proc
//! macro, builtin or not, a `MacroDef`'s body text); ctmir decides what any of it means. Value conditions are only "already visited?", `null` for `None`/`Err`, the spec's selections,
//! structural matches past rustc_public visitor gaps, and the query preconditions noted inline. `dangling` re-reads
//! the output; the file gets its final name only if no id dangles.

use crate::ct_key;
use rustc_public::mir::alloc::{AllocId, GlobalAlloc};
use rustc_public::mir::mono::{Instance, InstanceKind};
use rustc_public::mir::visit::Location;
use rustc_hir::LangItem;
use rustc_public::mir::{AggregateKind, AssertMessage, BinOp, Body, MirVisitor, ProjectionElem, Rvalue, TerminatorKind, VarDebugInfo};
use rustc_public::mir::VarDebugInfoContents;
use rustc_public::ty::{AdtDef, AdtKind, Allocation, ConstantKind, GenericArgs, MirConst, Pattern, RigidTy, Span, Ty};
use rustc_public::ty::{ClosureKind, TyConst, TyConstId, TyConstKind, TyKind};
use rustc_public::visitor::{Visitable, Visitor};
use rustc_public::{CrateDef, CrateDefType, ItemKind};
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;
use std::path::Path;
use rustc_middle::mono::{CollectionMode, MonoItem};
use rustc_middle::mir::interpret::CTFE_ALLOC_SALT;
use rustc_middle::ty::{EarlyBinder, TyCtxt, TypingEnv};
use rustc_public::mir::{CastKind, PointerCoercion, StatementKind};
use rustc_public::rustc_internal::{internal, stable};
use rustc_public::CrateItem;

macro_rules! js { ($e:expr) => { serde_json::to_string(&$e).expect("serde_json::to_string") }; }

/// The output tables (rows as JSON text), the visited sets and the work lists.
#[derive(Default)]
struct Dump {
    insts: Vec<String>, inst_defs: Vec<rustc_public::DefId>, calls: Vec<String>, drops: Vec<String>, tys: Vec<String>, adts: Vec<String>,
    consts: Vec<String>, layouts: Vec<String>, allocs: Vec<String>, spans: Vec<String>, reifies: Vec<String>,
    order: Vec<Instance>, seen_reify: HashSet<Ty>,
    seen_inst: HashSet<Instance>, seen_call: HashSet<Ty>, seen_drop: HashSet<Ty>, seen_ty: HashSet<Ty>,
    seen_const: HashSet<TyConstId>, seen_alloc: HashSet<AllocId>, seen_span: HashSet<Span>, seen_lay: HashSet<Ty>,
    adt_fields: HashMap<Ty, Vec<Ty>>,
    /// `CT_LAYOUTS=all`, the tables of `ctmir::sem_eff` (docs/x86/mir.md §4): `layouts` also has each local's, constant's and
    /// intrinsic's type argument's type and what it holds, `calls` each reified type, `allocs` the vtable of each unsizing and
    /// each static's initial value, `insts` each function an allocation points to, and a constructor has its body.
    all: bool,
    /// `CT_LAYOUTS=all`: the reified types with the instance each becomes, in the order met.
    fn_ptrs: Vec<(Ty, Option<Instance>)>,
    inst_work: Vec<Instance>, ty_work: Vec<Ty>, alloc_work: Vec<AllocId>, lay_work: Vec<Ty>,
}

/// Dumps crate `krate` to `out/mir-<file>.json` (`file` is `krate`, or `<krate>-bin` for a bin). On a dangling id it
/// fails, leaving only `mir-<file>.json.tmp`.
pub fn dump(tcx: TyCtxt<'_>, krate: &str, file: &str, out: &Path, args: &[String]) -> Result<(), String> {
    let mut d = Dump { all: std::env::var("CT_LAYOUTS").is_ok_and(|v| v == "all"), ..Dump::default() };
    // rustc's codegen set (the query codegen reads next in this invocation), in its CGU order, each instance once.
    let (mut mono, mut statics, mut asms) = (Vec::new(), Vec::new(), Vec::new());
    let mut seen_mono = HashSet::new();
    for cgu in tcx.collect_and_partition_mono_items(()).codegen_units {
        for (item, _) in cgu.items() {
            if !seen_mono.insert(*item) {
                continue;
            }
            match item {
                MonoItem::Fn(i) => mono.push(*i),
                MonoItem::Static(def) => statics.push(*def),
                MonoItem::GlobalAsm(id) => asms.push(id.owner_id.to_def_id()),
            }
        }
    }
    let entry = tcx.entry_fn(()).map(|(e, _)| e);
    let mut monos = Vec::new();
    for i in mono {
        let s: Instance = stable(i);
        d.inst(s);
        // called from outside MIR: the crate's entry fn (rustc's C `main` shim calls it) or an extern indicator
        // (`#[no_mangle]`, `#[export_name]`, ..)
        let item = matches!(i.def, rustc_middle::ty::InstanceKind::Item(_));
        let ext = item && (entry == Some(i.def_id()) || tcx.codegen_fn_attrs(i.def_id()).contains_extern_indicator());
        // the collector's own edges: what codegen of `i` uses, then what its MIR mentions (fns, and the statics
        // used; `Err` is a normalization error)
        let (fns, ments, statics) = match tcx.items_of_instance((i, CollectionMode::UsedItems)) {
            Ok((used, mentioned)) => {
                let mut st = Vec::new();
                let mut fns = |items: &[rustc_span::Spanned<MonoItem<'_>>], st: &mut Vec<rustc_public::DefId>| {
                    let mut f = Vec::new();
                    for u in items {
                        match u.node {
                            MonoItem::Fn(c) => {
                                let c: Instance = stable(c);
                                d.inst(c);
                                f.push(c.def);
                            }
                            MonoItem::Static(def) => st.push(stable(def)),
                            MonoItem::GlobalAsm(_) => {}
                        }
                    }
                    f
                };
                let u = fns(used, &mut st);
                let mt = fns(mentioned, &mut st);
                (Some(u), Some(mt), st)
            }
            Err(_) => (None, None, Vec::new()),
        };
        // what a vtable or a constant's pointers reach, unfiltered (raw.rs)
        let raw: Vec<_> = crate::raw::raw_edges(tcx, i).into_iter().map(|c| {
            let c: Instance = stable(c);
            d.inst(c);
            c.def
        }).collect();
        let row = format!(r#"{{"inst":{},"entry":{},"uses":{},"mentions":{},"raw":{},"statics":{}}}"#,
            js!(s.def), js!(ext), js!(fns), js!(ments), js!(raw), js!(statics));
        monos.push(row);
    }
    // each codegenned static: what its initializer's pointers reach, unfiltered (raw.rs); each global asm item
    let mut srows = Vec::new();
    for def in statics {
        let raw: Vec<_> = crate::raw::static_edges(tcx, def).into_iter().map(|c| {
            let c: Instance = stable(c);
            d.inst(c);
            c.def
        }).collect();
        let sdef: rustc_public::DefId = stable(def);
        srows.push(format!(r#"{{"def":{},"path":{},"tls":{},"raw":{}}}"#,
            js!(sdef), js!(sdef.name()), js!(tcx.is_thread_local_static(def)), js!(raw)));
    }
    let arows: Vec<String> = asms.into_iter().map(|def| {
        let sdef: rustc_public::DefId = stable(def);
        format!(r#"{{"def":{},"path":{}}}"#, js!(sdef), js!(sdef.name()))
    }).collect();
    let mut items = Vec::new();
    for item in rustc_public::all_local_items() {
        if item.kind() != ItemKind::Fn {
            continue;
        }
        let inst = Instance::try_from(item).ok();
        inst.into_iter().for_each(|i| d.inst(i));
        let attrs: Vec<String> = item.all_tool_attrs().iter().map(|a| a.as_str().to_string()).collect();
        let (def, name, inst) = (js!(item.def_id()), js!(item.name()), js!(inst.map(|i| i.def)));
        items.push(format!(r#"{{"def":{def},"name":{name},"inst":{inst},"attrs":{}}}"#, js!(attrs)));
    }
    d.run(tcx)?;
    d.reified_calls();
    // each instance's def path in its defining crate (no re-exports) and its parent's `DefKind` (raw), after `krate`: the first `,"kind":` of a row is
    // its key (a JSON string value escapes its quotes)
    for (row, def) in d.insts.iter_mut().zip(d.inst_defs.iter()) {
        let did = internal(tcx, *def);
        let path = tcx.def_path(did).to_string_no_crate_verbose();
        let parent_kind = tcx.opt_parent(did).map(|p| format!("{:?}", tcx.def_kind(p)));
        *row = row.replacen(r#","kind":"#, &format!(r#","path":{},"parent_kind":{},"kind":"#, js!(path), js!(parent_kind)), 1);
    }
    d.layouts();
    if d.all {
        syms(tcx, &d.order, file, out)?;
    }
    // every local item (generic ones too: another crate's dump may instantiate them) and every dumped instance's def
    let defs: Vec<rustc_public::DefId> = rustc_public::all_local_items().iter().map(|i| i.def_id())
        .chain(d.order.iter().map(|i| i.def.def_id())).collect();
    let marks = marks(tcx, &defs);
    let (mut lex, crates) = (lex(tcx), crates(tcx));
    // each `-Zcrate-attr` value is lexed like a source file (`crate-attr <k>`, k its argument's index): the attribute
    // is injected from no file
    for (k, a) in args.iter().enumerate() {
        let v = a.strip_prefix("-Zcrate-attr=")
            .or_else(|| (a == "-Z").then(|| args.get(k + 1).and_then(|n| n.strip_prefix("crate-attr="))).flatten());
        if let Some(v) = v {
            lex_text(v, &js!(format!("crate-attr {k}")), None, &mut lex);
        }
    }
    let (expns, macros) = expansions(tcx, &mut lex)?;
    let mut text = format!(r#"{{"crate":{}"#, js!(krate));
    let tables = [
        ("items", &items), ("insts", &d.insts), ("calls", &d.calls), ("drops", &d.drops), ("tys", &d.tys),
        ("adts", &d.adts), ("consts", &d.consts), ("layouts", &d.layouts), ("allocs", &d.allocs), ("spans", &d.spans),
    ];
    for (name, rows) in tables {
        text += &format!(r#","{name}":[{}]"#, rows.join(","));
    }
    // E9's record, one object (rustc's `share_generics` setting: E9's edges assume a generic is codegenned where used)
    text += &format!(r#","e9":{{"share_generics":{}"#, js!(tcx.sess.opts.share_generics()));
    for (name, rows) in [("mono", &monos), ("statics", &srows), ("asm", &arows), ("reifies", &d.reifies), ("marks", &marks),
        ("lex", &lex), ("crates", &crates), ("expns", &expns), ("macros", &macros)] {
        text += &format!(r#","{name}":[{}]"#, rows.join(","));
    }
    // the compiler invocation's arguments, as rustc received them (the driver's own additions included)
    text += &format!(r#","args":{}"#, js!(args));
    text += "}}";
    let (file, tmp) = (out.join(format!("mir-{file}.json")), out.join(format!("mir-{file}.json.tmp")));
    std::fs::write(&tmp, &text).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let v: Value = serde_json::from_str(&text).map_err(|e| format!("{}: re-read: {e}", tmp.display()))?;
    let bad = dangling(&v);
    if !bad.is_empty() {
        let first: Vec<&str> = bad.iter().take(10).map(|s| s.as_str()).collect();
        return Err(format!("{}: {} dangling ids, first: {}", tmp.display(), bad.len(), first.join(", ")));
    }
    // never over another dump: a hard link fails if `file` exists (two compilations of one crate name and type)
    std::fs::hard_link(&tmp, &file).map_err(|e| format!("{}: {e} (a second dump of this crate?)", file.display()))?;
    std::fs::remove_file(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))
}

/// `CT_LAYOUTS=all`: `out/syms-<file>.txt`, a line `<id> <symbol>` for each name the machine code of a row of `insts` can have in the
/// executable (LLVM may add a suffix `.llvm.<n>`): a generic's names the crate that instantiated it, any of the build's.
/// A hint for who pairs the two; no claim rests on it.
fn syms(tcx: TyCtxt<'_>, order: &[Instance], file: &str, out: &Path) -> Result<(), String> {
    let mut text = String::new();
    // an intrinsic and a virtual dispatch have no symbol
    for i in order.iter().filter(|i| matches!(i.kind, InstanceKind::Item | InstanceKind::Shim)) {
        let (id, inst) = (js!(i.def), internal(tcx, *i));
        let krates = std::iter::once(rustc_span::def_id::LOCAL_CRATE).chain(tcx.crates(()).iter().copied());
        let mut names: Vec<String> = krates.map(|c| rustc_symbol_mangling::symbol_name_for_instance_in_crate(tcx, inst, c)).collect();
        names.push(i.mangled_name()); // `no_mangle`, `export_name`
        names.sort();
        names.dedup();
        names.iter().for_each(|n| text += &format!("{id} {n}\n"));
    }
    let f = out.join(format!("syms-{file}.txt"));
    std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
}

/// One `marks` row per def in `defs` and per ancestor of one (`opt_parent` up to the crate root), first seen first: its
/// `DefPathHash` (the def's identity across compilations), path (rustc_public's, crate-qualified), parent, `DefKind`, the expansions from
/// `expn_that_defined` up to the root (innermost first; `mac`/`krate` null for an expansion without a macro def, e.g.
/// a registered tool attribute), its tool attributes (rustc_public's `all_tool_attrs`, as `items[].attrs`) and its cfg
/// records (`cfgs`); the three are null for a def of another crate (that crate's own dump has them). A local impl's row
/// also names its self type's ADT (`self_adt`, null for another self type), which then gets a row (and its ancestors).
fn marks(tcx: TyCtxt<'_>, defs: &[rustc_public::DefId]) -> Vec<String> {
    let (mut rows, mut seen) = (Vec::new(), HashSet::new());
    let mut work: Vec<rustc_span::def_id::DefId> = defs.iter().rev().map(|d| internal(tcx, *d)).collect();
    while let Some(d) = work.pop() {
        let mut cur = Some(d);
        while let Some(did) = cur {
            if !seen.insert(did) {
                break;
            }
            let parent = tcx.opt_parent(did);
            // `expn_that_defined` is in another crate's metadata only for some def kinds (rustc_metadata's
            // `should_encode_expn_that_defined`), and a missing entry is an ICE: read it for local defs only.
            let expn = did.as_local().map(|_| links(tcx, tcx.expn_that_defined(did)));
            let cfgs = did.as_local().map(|l| cfgs(tcx, l));
            let sdef: rustc_public::DefId = stable(did);
            // likewise attributes: some foreign def kinds have no `attributes` entry (an ICE), so local defs only
            let attrs: Option<Vec<String>> = did.as_local()
                .map(|_| CrateItem(sdef).all_tool_attrs().iter().map(|a| a.as_str().to_string()).collect());
            let (a, b) = tcx.def_path_hash(did).0.split();
            let (def, hash, path) = (js!(sdef), js!(format!("{:016x}{:016x}", a.as_u64(), b.as_u64())), js!(sdef.name()));
            let (par, kind) = (js!(parent.map(|p| stable::<_>(p))), js!(format!("{:?}", tcx.def_kind(did))));
            let adt = match (did.is_local(), tcx.def_kind(did)) {
                (true, rustc_hir::def::DefKind::Impl { .. }) => match tcx.type_of(did).instantiate_identity().skip_normalization().kind() {
                    rustc_middle::ty::TyKind::Adt(a, _) => Some(a.did()),
                    _ => None,
                },
                _ => None,
            };
            work.extend(adt);
            rows.push(format!(r#"{{"def":{def},"hash":{hash},"path":{path},"parent":{par},"kind":{kind},"expn":{},"attrs":{},"cfgs":{},"self_adt":{}}}"#,
                expn.unwrap_or_else(|| "null".into()), js!(attrs), cfgs.map(|c| format!("[{}]", c.join(","))).unwrap_or_else(|| "null".into()),
                js!(adt.map(|a| stable::<_>(a)))));
            cur = parent;
        }
    }
    rows
}

/// An expansion chain from `e` up to the root, innermost first, as `marks[].expn` holds it.
fn links(tcx: TyCtxt<'_>, mut e: rustc_span::ExpnId) -> String {
    let mut v = Vec::new();
    while e != rustc_span::ExpnId::root() {
        if let Some(l) = e.as_local() { MAX_SEEN.fetch_max(l.as_u32(), std::sync::atomic::Ordering::SeqCst); }
        let x = e.expn_data();
        let (mac, mk) = match x.macro_def_id {
            Some(m) => (Some(tcx.def_path_str(m)), Some(tcx.crate_name(m.krate).to_string())),
            None => (None, None),
        };
        v.push(format!(r#"{{"kind":{},"mac":{},"krate":{}}}"#, js!(format!("{:?}", x.kind)), js!(mac), js!(mk)));
        e = x.parent;
    }
    format!("[{}]", v.join(","))
}

/// A `cfg` predicate as written (`name`, `name = "value"`, `all(..)`, `any(..)`, `not(..)`, `true`/`false`).
fn pred(e: &rustc_ast::attr::data_structures::CfgEntry) -> String {
    use rustc_ast::attr::data_structures::CfgEntry as C;
    match e {
        C::All(v, _) => format!("all({})", v.iter().map(pred).collect::<Vec<_>>().join(", ")),
        C::Any(v, _) => format!("any({})", v.iter().map(pred).collect::<Vec<_>>().join(", ")),
        C::Not(x, _) => format!("not({})", pred(x)),
        C::Bool(b, _) => format!("{b}"),
        C::NameValue { name, value: Some(v), .. } => format!("{name} = \"{v}\""),
        C::NameValue { name, value: None, .. } => format!("{name}"),
        C::Version(v, _) => format!("version({v:?})"),
    }
}

/// The cfg records of an HIR owner (empty for a local def that is not one, whose owner is an ancestor): every
/// `#[cfg]` that held (`CfgTrace`: its predicate and its span's expansion chain), every `#[cfg_attr]` (`CfgAttrTrace`:
/// rustc keeps neither its predicate nor a span), and every expansion in its bodies of a macro whose definition is named
/// `cfg` or `cfg_select` (whatever name the invocation used: the invocation's source text, its call site's file and
/// byte offset, and the expansion chain of the code it produced).
fn cfgs(tcx: TyCtxt<'_>, l: rustc_span::def_id::LocalDefId) -> Vec<String> {
    use rustc_hir::attrs::AttributeKind;
    let hid = tcx.local_def_id_to_hir_id(l);
    if hid.local_id != rustc_hir::ItemLocalId::ZERO {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (_, attrs) in tcx.hir_attr_map(hid.owner).map.iter() {
        for a in attrs.iter() {
            match a {
                rustc_hir::Attribute::Parsed(AttributeKind::CfgTrace(es)) => {
                    for (e, sp) in es.iter() {
                        out.push(format!(r#"{{"kind":"trace","pred":{},"expn":{},"site":null}}"#, js!(pred(e)), links(tcx, sp.ctxt().outer_expn())));
                    }
                }
                rustc_hir::Attribute::Parsed(AttributeKind::CfgAttrTrace) => {
                    out.push(r#"{"kind":"attr_trace","pred":null,"expn":null,"site":null}"#.to_string());
                }
                _ => {}
            }
        }
    }
    for n in tcx.hir_owner_nodes(hid.owner).nodes.iter() {
        if let rustc_hir::Node::Expr(e) = n.node {
            let d = e.span.ctxt().outer_expn_data();
            let named = d.macro_def_id.map(|m| tcx.item_name(m));
            if named.is_some_and(|n| n.as_str() == "cfg" || n.as_str() == "cfg_select") {
                let sm = tcx.sess.source_map();
                let text = sm.span_to_snippet(d.call_site).ok();
                let at = sm.lookup_byte_offset(d.call_site.lo());
                let site = format!(r#"{{"file":{},"off":{}}}"#, js!(at.sf.name.prefer_local_unconditionally().to_string()), at.pos.0);
                out.push(format!(r#"{{"kind":"macro","pred":{},"expn":{},"site":{site}}}"#, js!(text), links(tcx, e.span.ctxt().outer_expn())));
            }
        }
    }
    out
}

/// E9's source lex: every source file of this crate in the source map (each one rustc read for it), lexed by
/// `rustc_lexer` on the normalized text the source map holds (so offsets are the source map's). One row per identifier
/// token (`r#` kept) whose name, without `r#`, starts with `cfg`, `verus_keep_ghost` or `verus_verify`: its file, byte offset, the text of the next token that is not whitespace or a comment (`""` at the end),
/// and the inner text of the delimited group that starts there, or after a `!` there (null if none); and one row per
/// `#[$`/`#![$` (an attribute whose meta starts with a macro variable). `mac` is the macro def's hash for a macro body's
/// rows, null for a source file's.
fn lex(tcx: TyCtxt<'_>) -> Vec<String> {
    let mut rows = Vec::new();
    for sf in tcx.sess.source_map().files().iter() {
        let Some(src) = sf.src.as_ref().filter(|_| sf.cnum == rustc_span::def_id::LOCAL_CRATE) else { continue };
        lex_text(src, &js!(sf.name.prefer_local_unconditionally().to_string()), None, &mut rows);
    }
    rows
}

/// The lex rows of one text (`file` its JSON-quoted name), as `lex` describes them.
fn lex_text(src: &str, file: &str, mac: Option<&str>, rows: &mut Vec<String>) {
    use rustc_lexer::TokenKind as K;
    let mut toks = Vec::new();
    let mut at = 0usize;
    for t in rustc_lexer::tokenize(src, rustc_lexer::FrontmatterAllowed::Yes) {
        let len = t.len as usize;
        if !matches!(t.kind, K::Whitespace | K::LineComment { .. } | K::BlockComment { .. }) {
            toks.push((t.kind, at, at + len));
        }
        at += len;
    }
    let text = |k: usize| toks.get(k).map(|&(_, a, b)| &src[a..b]).unwrap_or("");
    let open = |k: usize| matches!(toks.get(k), Some((K::OpenParen | K::OpenBrace | K::OpenBracket, _, _)));
    // the inner text of the group opened at token `k`
    let group = |k: usize| {
        let mut depth = 0i64;
        for (q, &(kind, _, _)) in toks.iter().enumerate().skip(k) {
            depth += match kind { K::OpenParen | K::OpenBrace | K::OpenBracket => 1, K::CloseParen | K::CloseBrace | K::CloseBracket => -1, _ => 0 };
            if depth == 0 {
                return Some(&src[toks[k].2..toks[q].1]);
            }
        }
        None
    };
    let mac = js!(mac);
    for (k, &(kind, a, b)) in toks.iter().enumerate() {
        // an attribute whose meta starts with a macro variable, `#[$..` or `#![$..`: the row's ident is `#[$`, its next
        // the token after `$`, its group the attribute's bracket group
        if kind == K::Pound {
            let o = if matches!(toks.get(k + 1), Some((K::Bang, _, _))) { k + 2 } else { k + 1 };
            if matches!(toks.get(o), Some((K::OpenBracket, _, _))) && matches!(toks.get(o + 1), Some((K::Dollar, _, _))) {
                rows.push(format!(r##"{{"file":{file},"off":{a},"ident":"#[$","next":{},"group":{},"mac":{mac}}}"##,
                    js!(text(o + 2)), js!(group(o))));
            }
            continue;
        }
        if !matches!(kind, K::Ident | K::RawIdent) {
            continue;
        }
        let id = &src[a..b];
        let bare = id.strip_prefix("r#").unwrap_or(id);
        let named = bare.starts_with("cfg") || bare.starts_with("verus_keep_ghost") || bare.starts_with("verus_verify");
        if !named {
            continue;
        }
        let g = if open(k + 1) { group(k + 1) } else if text(k + 1) == "!" && open(k + 2) { group(k + 2) } else { None };
        rows.push(format!(r#"{{"file":{file},"off":{a},"ident":{},"next":{},"group":{},"mac":{mac}}}"#, js!(id), js!(text(k + 1)), js!(g)));
    }
}

/// A def's `DefPathHash`, hex (as `marks[].hash`).
fn hash_of(tcx: TyCtxt<'_>, d: rustc_span::def_id::DefId) -> String {
    let (a, b) = tcx.def_path_hash(d).0.split();
    format!("{:016x}{:016x}", a.as_u64(), b.as_u64())
}

/// The largest local expansion index any `links` chain or cfg record named (checked against the table's size).
static MAX_SEEN: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// The number of local expansions: rustc_span keeps them in a private table with no count, so it is read from
/// `debug_hygiene_data(false)`, which prints one `crate0::{{expn<i>}}: ..` line per local expansion (the dump rests on
/// rustc's printed hygiene table here: TRUSTED.md, the dump's row). Fails unless the printed indices are exactly
/// `0..n`.
fn expn_count() -> Result<u32, String> {
    let text = rustc_span::hygiene::debug_hygiene_data(false);
    let mut ids = Vec::new();
    for line in text.lines() {
        if let Some(r) = line.strip_prefix("crate0::{{expn") {
            let n = r.split("}}").next().unwrap_or("");
            ids.push(n.parse::<u32>().map_err(|e| format!("hygiene table: bad index {n:?}: {e}"))?);
        }
    }
    ids.sort_unstable();
    if ids.iter().enumerate().any(|(k, &i)| i as usize != k) {
        return Err(format!("hygiene table: local expansion indices are not 0..{} without gaps", ids.len()));
    }
    Ok(ids.len() as u32)
}

/// E9's expansion table (every local expansion of this compilation, whether or not any HIR node's span still carries
/// it: an expansion whose whole output a false `#[cfg]` removed is here too): kind, its macro def's crate and path,
/// parent, call site; then one row per macro def of another crate among them: whether metadata loads it as a
/// `MacroDef` (`macro_rules`/`macro`) or a proc macro, whether it is `#[rustc_builtin_macro]`, and a `MacroDef`'s
/// body text (as `rustc_ast_pretty` prints its tokens), which is lexed into `lex` under the file name
/// `macro <krate> <path>` (the hash is the join key, in `mac`; a report line never prints it). Fails if a chain or cfg record named an expansion past the table.
fn expansions(tcx: TyCtxt<'_>, lex: &mut Vec<String>) -> Result<(Vec<String>, Vec<String>), String> {
    let n = expn_count()?;
    let seen = MAX_SEEN.load(std::sync::atomic::Ordering::SeqCst);
    if seen >= n {
        return Err(format!("hygiene table: an expansion index {seen} past the table's {n}"));
    }
    let sm = tcx.sess.source_map();
    let (mut rows, mut defs) = (Vec::new(), Vec::new());
    for i in 0..n {
        let d = rustc_span::hygiene::LocalExpnId::from_u32(i).expn_data();
        let (mac, mk, mh) = match d.macro_def_id {
            Some(m) => (Some(tcx.def_path_str(m)), Some(tcx.crate_name(m.krate).to_string()), Some(hash_of(tcx, m))),
            None => (None, None, None),
        };
        if let Some(m) = d.macro_def_id.filter(|m| !m.is_local()) {
            if !defs.contains(&m) { defs.push(m); }
        }
        let site = if d.call_site.is_dummy() { "null".to_string() } else {
            let at = sm.lookup_byte_offset(d.call_site.lo());
            format!(r#"{{"file":{},"off":{}}}"#, js!(at.sf.name.prefer_local_unconditionally().to_string()), at.pos.0)
        };
        rows.push(format!(r#"{{"id":{i},"kind":{},"mac":{},"krate":{},"mhash":{},"parent":{},"site":{site}}}"#,
            js!(format!("{:?}", d.kind)), js!(mac), js!(mk), js!(mh), js!(d.parent.as_local().map(|p| p.as_u32()))));
    }
    let mut macros = Vec::new();
    for m in defs {
        let (path, krate, hash) = (tcx.def_path_str(m), tcx.crate_name(m.krate).to_string(), hash_of(tcx, m));
        let loaded = rustc_metadata::creader::CStore::from_tcx(tcx).load_macro_untracked(tcx, m);
        let (kind, builtin, body) = match loaded {
            rustc_metadata::creader::LoadedMacro::MacroDef { def, attrs, .. } => {
                let builtin = attrs.iter().any(|a| matches!(a, rustc_hir::Attribute::Parsed(rustc_hir::attrs::AttributeKind::RustcBuiltinMacro { .. })));
                ("MacroDef", builtin, Some(rustc_ast_pretty::pprust::tts_to_string(&def.body.tokens)))
            }
            rustc_metadata::creader::LoadedMacro::ProcMacro(_) => ("ProcMacro", false, None),
        };
        if let Some(b) = &body {
            lex_text(b, &js!(format!("macro {krate} {path}")), Some(&hash), lex);
        }
        macros.push(format!(r#"{{"hash":{},"krate":{},"path":{},"loaded":{},"builtin":{},"body":{}}}"#, js!(hash), js!(krate), js!(path), js!(kind), js!(builtin), js!(body)));
    }
    Ok((rows, macros))
}

/// Each crate of this compilation (this one, then every upstream one): its name and its root source file's name.
fn crates(tcx: TyCtxt<'_>) -> Vec<String> {
    let sm = tcx.sess.source_map();
    std::iter::once(rustc_span::def_id::LOCAL_CRATE).chain(tcx.crates(()).iter().copied()).map(|c| {
        let src = sm.span_to_filename(tcx.def_span(c.as_def_id())).prefer_local_unconditionally().to_string();
        format!(r#"{{"name":{},"src":{}}}"#, js!(tcx.crate_name(c).to_string()), js!(src))
    }).collect()
}

impl Dump {
    fn run(&mut self, tcx: TyCtxt<'_>) -> Result<(), String> {
        loop {
            if let Some(i) = self.inst_work.pop() {
                self.instance(tcx, i)?;
            } else if let Some(a) = self.alloc_work.pop() {
                self.global(tcx, a);
            } else if let Some(t) = self.ty_work.pop() {
                self.ty(t);
            } else {
                return Ok(());
            }
        }
    }

    fn inst(&mut self, i: Instance) {
        if self.seen_inst.insert(i) {
            self.inst_work.push(i);
            self.order.push(i);
        }
    }

    fn alloc(&mut self, a: &Allocation) {
        a.provenance.ptrs.iter().for_each(|(_, p)| self.alloc_id(p.0));
    }

    fn alloc_id(&mut self, a: AllocId) {
        if self.seen_alloc.insert(a) {
            self.alloc_work.push(a);
        }
    }

    fn span(&mut self, s: Span) {
        if self.seen_span.insert(s) {
            let (id, file, line) = (js!(s), js!(s.get_filename()), js!(s.get_lines().start_line));
            self.spans.push(format!(r#"{{"id":{id},"file":{file},"line":{line}}}"#));
        }
    }

    fn instance(&mut self, tcx: TyCtxt<'_>, i: Instance) -> Result<(), String> {
        // a virtual dispatch has no MIR of its own, and rustc_public's query for it ICEs
        let body = if matches!(i.kind, InstanceKind::Virtual { .. }) { None } else { i.body() };
        let body = if self.all && body.is_none() { ctor(tcx, i) } else { body };
        if self.all {
            body.iter().flat_map(|b| b.locals()).for_each(|l| self.lay(l.ty));
        }
        let sig = i.ty().kind().fn_sig().map(|s| s.skip_binder());
        let _ = sig.visit(self);
        if let Some(b) = &body {
            self.body(tcx, b)?;
        }
        let (id, def, name, key) = (js!(i.def), js!(i.def.def_id()), js!(i.name()), js!(ct_key(&i)));
        let (krate, kind, body, sig) = (js!(i.def.krate().name), js!(i.kind), js!(body), js!(sig));
        let row = format!(r#"{{"id":{id},"def":{def},"name":{name},"key":{key},"krate":{krate},"kind":{kind},"#);
        self.insts.push(format!(r#"{row}"body":{body},"fn_sig":{sig}}}"#));
        self.inst_defs.push(i.def.def_id());
        Ok(())
    }

    /// Every id in `b`, and a `calls`/`drops` row per `FnDef`-typed callee and dropped type, over all blocks.
    fn body(&mut self, tcx: TyCtxt<'_>, b: &Body) -> Result<(), String> {
        self.visit_body(b);
        for l in b.locals() {
            self.span(l.span); // `super_local_decl` passes it only as a `Location`
        }
        for blk in &b.blocks {
            for st in &blk.statements {
                // a fn item or closure reified to a fn pointer: the instance it becomes (`resolve_for_fn_ptr`, or the
                // `FnOnce` instance rustc's collector takes for a closure)
                let StatementKind::Assign(_, Rvalue::Cast(CastKind::PointerCoercion(pc), op, to)) = &st.kind else { continue };
                if self.all && matches!(pc, PointerCoercion::Unsize) {
                    let t = op.ty(b.locals()).map_err(|e| format!("unsized operand type: {e}"))?;
                    self.vtable(tcx, t, *to);
                }
                if !matches!(pc, PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_)) {
                    continue;
                }
                let t = op.ty(b.locals()).map_err(|e| format!("reified operand type: {e}"))?;
                let _ = Visitor::visit_ty(self, &t);
                if !self.seen_reify.insert(t) {
                    continue;
                }
                let r = match t.kind().rigid() {
                    Some(RigidTy::FnDef(def, args)) => Instance::resolve_for_fn_ptr(*def, args).ok(),
                    Some(RigidTy::Closure(def, args)) => Instance::resolve_closure(*def, args, ClosureKind::FnOnce).ok(),
                    _ => None,
                };
                r.into_iter().for_each(|r| self.inst(r));
                self.reifies.push(format!(r#"{{"fn_ty":{},"inst":{}}}"#, js!(t), js!(r.map(|r| r.def))));
                if self.all {
                    self.fn_ptrs.push((t, r));
                }
            }
            match &blk.terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    let t = func.ty(b.locals()).map_err(|e| format!("callee type: {e}"))?;
                    let kind = t.kind();
                    let Some((def, args)) = kind.fn_def() else { continue };
                    let _ = Visitor::visit_ty(self, &t);
                    if !self.seen_call.insert(t) {
                        continue;
                    }
                    let r = Instance::resolve(def, args).ok();
                    r.into_iter().for_each(|r| self.inst(r));
                    if self.all && r.is_some_and(|r| r.kind == InstanceKind::Intrinsic) {
                        args.0.iter().filter_map(|a| a.ty()).for_each(|t| self.lay(*t)); // `size_of_val::<T>`, ..
                    }
                    self.calls.push(call_row(t, &js!(def), &def.name(), args, r));
                }
                TerminatorKind::Drop { place, .. } => {
                    let t = place.ty(b.locals()).map_err(|e| format!("dropped place type: {e}"))?;
                    let _ = Visitor::visit_ty(self, &t);
                    if !self.seen_drop.insert(t) {
                        continue;
                    }
                    let g = Instance::resolve_drop_in_place(t);
                    self.inst(g);
                    let row = format!(r#"{{"ty":{},"glue":{},"empty":{}}}"#, js!(t), js!(g.def), js!(g.is_empty_shim()));
                    self.drops.push(row);
                }
                TerminatorKind::Assert { msg, .. } if self.all => {
                    if let Some(d) = assert_fn(msg).and_then(|l| tcx.lang_items().get(l)) {
                        self.inst(stable(rustc_middle::ty::Instance::mono(tcx, d)));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The vtable row of an unsizing cast from `s` to `t` (raw.rs `vtable_pair`): the symbolic allocation a constant of these types has.
    fn vtable(&mut self, tcx: TyCtxt<'_>, s: Ty, t: Ty) {
        let Some((s, t)) = crate::raw::vtable_pair(tcx, internal(tcx, s), internal(tcx, t)) else { return };
        let rustc_middle::ty::TyKind::Dynamic(preds, ..) = *t.kind() else { return };
        self.alloc_id(stable(tcx.reserve_and_set_vtable_alloc(s, preds, CTFE_ALLOC_SALT)));
    }

    /// `calls`, after `run`: a row for each reified type no call named. A called and reified type keeps its call's row.
    fn reified_calls(&mut self) {
        for (t, r) in std::mem::take(&mut self.fn_ptrs) {
            if !self.seen_call.insert(t) {
                continue;
            }
            let row = match t.kind().rigid() {
                Some(RigidTy::FnDef(def, args)) => call_row(t, &js!(def), &def.name(), args, r),
                Some(RigidTy::Closure(def, args)) => call_row(t, &js!(def), &def.name(), args, r),
                _ => continue,
            };
            self.calls.push(row);
        }
    }

    fn ty(&mut self, t: Ty) {
        let kind = t.kind();
        let _ = t.super_visit(self);
        match &kind {
            TyKind::RigidTy(RigidTy::Adt(def, args)) => self.adt(t, *def, args),
            TyKind::RigidTy(RigidTy::Pat(_, p)) => self.pat(p), // `Visitable for RigidTy` skips the pattern
            _ => {}
        }
        self.tys.push(format!(r#"{{"id":{},"kind":{}}}"#, js!(t), js!(kind)));
    }

    fn adt(&mut self, t: Ty, def: AdtDef, args: &GenericArgs) {
        let kind = def.kind();
        let mut vs = Vec::new();
        for v in def.variants_iter() {
            let fields: Vec<Ty> = v.fields().iter().map(|f| f.ty_with_args(args)).collect();
            let _ = fields.visit(self);
            self.adt_fields.entry(t).or_default().extend(&fields);
            // `discriminant_for_variant` asserts `is_enum`: a struct or union has no discriminant.
            let discr = (kind == AdtKind::Enum).then(|| def.discriminant_for_variant(v.idx()).val);
            vs.push(format!(r#"{{"discr":{},"fields":{}}}"#, js!(discr), js!(fields)));
        }
        let (ty, name, kind, is_box) = (js!(t), js!(def.name()), js!(kind), js!(def.is_box()));
        self.adts.push(format!(r#"{{"ty":{ty},"name":{name},"kind":{kind},"is_box":{is_box},"variants":[{}]}}"#, vs.join(",")));
    }

    fn pat(&mut self, p: &Pattern) {
        match p {
            Pattern::Range { start, end, .. } => { let _ = (Visitor::visit_const(self, start), Visitor::visit_const(self, end)); }
            Pattern::Or(ps) => ps.iter().for_each(|p| self.pat(p)),
            Pattern::NotNull => {}
        }
    }

    fn lay(&mut self, t: Ty) {
        if self.seen_lay.insert(t) {
            self.lay_work.push(t);
        }
    }

    /// The types of a closure's captures: its last generic argument, a tuple.
    fn upvars(&mut self, t: Ty) -> Vec<Ty> {
        let kind = t.kind();
        let Some(RigidTy::Closure(_, args)) = kind.rigid() else { return vec![] };
        let last = args.0.last().and_then(|a| a.ty().copied());
        last.into_iter().flat_map(|t| match t.kind().rigid() { Some(RigidTy::Tuple(ts)) => ts.clone(), _ => vec![] }).collect()
    }

    /// `layouts`, after `run` (`adt_fields` complete): each allocated constant's type, then the types a value holds.
    /// Not `FnPtr` or `Dynamic`: they hold no value and sit under a binder, where `layout` ICEs on escaping bound vars.
    fn layouts(&mut self) {
        while let Some(t) = self.lay_work.pop() {
            let shape = t.layout().ok().map(|l| l.shape());
            self.layouts.push(format!(r#"{{"ty":{},"shape":{}}}"#, js!(t), js!(shape)));
            let held = match t.kind().rigid() {
                Some(RigidTy::Adt(..)) => self.adt_fields.get(&t).cloned().unwrap_or_default(),
                Some(RigidTy::Tuple(ts)) => ts.clone(),
                Some(RigidTy::Array(e, _) | RigidTy::Slice(e) | RigidTy::Pat(e, _)) => vec![*e],
                Some(RigidTy::Ref(_, e, _) | RigidTy::RawPtr(e, _)) => vec![*e],
                Some(RigidTy::Closure(..)) if self.all => self.upvars(t),
                _ => vec![],
            };
            held.into_iter().for_each(|k| self.lay(k));
        }
    }

    /// The row of `a`. Under `CT_LAYOUTS=all` a vtable is `VTable(type, trait object type)`, by type id, and its memory is the next
    /// row; a static that is neither thread-local nor foreign is its initial value (`Mut`: `static mut`, or interior mutability).
    fn global(&mut self, tcx: TyCtxt<'_>, a: AllocId) {
        use rustc_middle::mir::interpret::GlobalAlloc as G;
        let mut g = GlobalAlloc::from(a);
        if self.all {
            match tcx.global_alloc(internal(tcx, a)) {
                G::VTable(t, preds) => {
                    let (c, d): (Ty, Ty) = (stable(t), stable(rustc_middle::ty::Ty::new_dynamic(tcx, preds, tcx.lifetimes.re_erased)));
                    let _ = (Visitor::visit_ty(self, &c), Visitor::visit_ty(self, &d));
                    self.allocs.push(format!(r#"{{"id":{},"alloc":{{"VTable":[{},{}]}}}}"#, js!(a), js!(c), js!(d)));
                    // trait object types that differ in auto traits have one vtable: its second row is a copy with its own id
                    let mem = tcx.vtable_allocation((t, preds.principal().map(|p| tcx.instantiate_bound_regions_with_erased(p))));
                    let id: AllocId = stable(mem);
                    let id = if self.seen_alloc.insert(id) { id } else { stable(tcx.reserve_and_set_memory_alloc(tcx.global_alloc(mem).unwrap_memory())) };
                    return self.global(tcx, id);
                }
                G::Static(def) if !tcx.is_thread_local_static(def) && !tcx.is_foreign_item(def) => {
                    if let Ok(m) = tcx.eval_static_initializer(def) {
                        g = GlobalAlloc::Memory(stable(m));
                    }
                }
                G::Function { instance } => self.inst(stable(instance)),
                _ => {}
            }
        }
        match &g {
            GlobalAlloc::Memory(m) => self.alloc(m),
            GlobalAlloc::VTable(t, tr) => {
                let _ = Visitor::visit_ty(self, t);
                let _ = tr.as_ref().map(|b| b.value.generic_args.visit(self));
            }
            GlobalAlloc::TypeId { ty } => { let _ = Visitor::visit_ty(self, ty); }
            GlobalAlloc::Function(_) | GlobalAlloc::Static(_) => {}
        }
        self.allocs.push(format!(r#"{{"id":{},"alloc":{}}}"#, js!(a), js!(g)));
    }
}

/// The function that the code of a failed `Assert` calls (rustc's `AssertKind::panic_function`); of coroutines, none.
fn assert_fn(m: &AssertMessage) -> Option<LangItem> {
    Some(match m {
        AssertMessage::BoundsCheck { .. } => LangItem::PanicBoundsCheck,
        AssertMessage::Overflow(op, _, _) => match op {
            BinOp::Add => LangItem::PanicAddOverflow,
            BinOp::Sub => LangItem::PanicSubOverflow,
            BinOp::Mul => LangItem::PanicMulOverflow,
            BinOp::Div => LangItem::PanicDivOverflow,
            BinOp::Rem => LangItem::PanicRemOverflow,
            BinOp::Shl => LangItem::PanicShlOverflow,
            BinOp::Shr => LangItem::PanicShrOverflow,
            _ => return None,
        },
        AssertMessage::OverflowNeg(_) => LangItem::PanicNegOverflow,
        AssertMessage::DivisionByZero(_) => LangItem::PanicDivZero,
        AssertMessage::RemainderByZero(_) => LangItem::PanicRemZero,
        AssertMessage::MisalignedPointerDereference { .. } => LangItem::PanicMisalignedPointerDereference,
        AssertMessage::NullPointerDereference => LangItem::PanicNullPointerDereference,
        _ => return None,
    })
}

/// A `calls` row.
fn call_row(t: Ty, def: &str, name: &str, args: &GenericArgs, r: Option<Instance>) -> String {
    let (fn_ty, name, args, r) = (js!(t), js!(name), js!(args), js!(r.map(|r| r.def)));
    format!(r#"{{"fn_ty":{fn_ty},"def":{def},"def_name":{name},"args":{args},"resolved":{r}}}"#)
}

/// The body of a tuple struct's or variant's constructor as a function (rustc's shim, `build_adt_ctor`): `instance_mir` has it
/// for any crate, `Instance::body` only says whether optimized MIR exists.
fn ctor(tcx: TyCtxt<'_>, i: Instance) -> Option<Body> {
    let i = internal(tcx, i);
    let fun = rustc_hir::def::CtorKind::Fn;
    if !matches!(i.def, rustc_middle::ty::InstanceKind::Item(d) if matches!(tcx.def_kind(d), rustc_hir::def::DefKind::Ctor(_, k) if k == fun)) {
        return None;
    }
    let body = EarlyBinder::bind(tcx, tcx.instance_mir(i.def).clone());
    Some(stable(&i.instantiate_mir_and_normalize_erasing_regions(tcx, TypingEnv::fully_monomorphized(), body)))
}

/// The type-level walk: records each Ty and TyConst once; `run` expands a Ty's kind later.
impl Visitor for Dump {
    type Break = ();
    fn visit_ty(&mut self, t: &Ty) -> ControlFlow<()> {
        if self.seen_ty.insert(*t) {
            self.ty_work.push(*t);
        }
        ControlFlow::Continue(())
    }
    fn visit_const(&mut self, c: &TyConst) -> ControlFlow<()> {
        if self.seen_const.insert(c.id) {
            if let TyConstKind::Value(t, a) = c.kind() {
                self.alloc(a); // `Visitable for Allocation` is a no-op
                self.lay(*t);
            }
            let row = format!(r#"{{"id":{},"usize":{}}}"#, js!(c.id), js!(c.eval_target_usize().ok()));
            self.consts.push(row);
        }
        c.super_visit(self)
    }
}

/// The body walk, plus the ids rustc_public's `MirVisitor` passes over.
impl MirVisitor for Dump {
    fn visit_ty(&mut self, t: &Ty, _: Location) {
        let _ = Visitor::visit_ty(self, t);
    }
    fn visit_ty_const(&mut self, c: &TyConst, _: Location) {
        let _ = Visitor::visit_const(self, c);
    }
    fn visit_span(&mut self, s: &Span) {
        self.span(*s);
    }
    fn visit_args(&mut self, a: &GenericArgs, _: Location) {
        let _ = a.visit(self);
    }
    fn visit_mir_const(&mut self, c: &MirConst, _: Location) {
        if let ConstantKind::Allocated(a) = c.kind() {
            self.alloc(a);
            self.lay(c.ty());
        } else if self.all {
            self.lay(c.ty());
        }
        let _ = c.visit(self); // the kind's TyConst and args, and the type
    }
    fn visit_rvalue(&mut self, r: &Rvalue, l: Location) {
        if let Rvalue::Aggregate(k, _) = r {
            match k {
                AggregateKind::Array(t) | AggregateKind::RawPtr(t, _) => MirVisitor::visit_ty(self, t, l),
                AggregateKind::Adt(_, _, a, ..) | AggregateKind::Closure(_, a) => self.visit_args(a, l),
                AggregateKind::Coroutine(_, a) | AggregateKind::CoroutineClosure(_, a) => self.visit_args(a, l),
                AggregateKind::Tuple => {}
            }
        }
        self.super_rvalue(r, l)
    }
    fn visit_var_debug_info(&mut self, v: &VarDebugInfo) {
        for p in v.composite.iter().flat_map(|c| &c.projection) {
            if let ProjectionElem::Field(_, t) | ProjectionElem::OpaqueCast(t) = p {
                let _ = Visitor::visit_ty(self, t);
            }
        }
        if let VarDebugInfoContents::Const(c) = &v.value {
            self.span(c.span); // `super_var_debug_info` skips the `ConstOperand`'s span
        }
        self.super_var_debug_info(v)
    }
}

/// The ids a dump references but does not define, as `"<table> <id>"`. The reference positions are read off
/// rustc_public's type definitions (`mir/body.rs`, `ty.rs`, `mir/alloc.rs`) and the spec's records, not off the walk
/// above, so a gap in the walk shows up here:
/// - Ty: the keys `ty`, `fn_ty` and the lists `fields`, `inputs_and_output`; the variants `Slice`, `OpaqueCast`,
///   `Type`, `ZSTValue`, `Array` (a number), each element of `Tuple`, and payload index 0 of `Array`, `RawPtr`,
///   `Pat`, `Value`, `VTable`, `Reborrow`, 1 of `Ref`, `Field`, `VTable` (a number under `CT_LAYOUTS=all`), 2 of `Cast`;
/// - TyConstId: the `id` of the `{kind, id}` TyConst at payload index 1 of `Array` and `Repeat`, under the variants
///   `Const` (`GenericArgKind`, `TermKind`) and `Ty` (`ConstantKind`), and under `Pattern::Range`'s `start`, `end`;
/// - AllocId: the second element of each `ptrs` pair (`ProvenanceMap`);
/// - Span: the key `span`; InstanceDef: the keys `inst`, `resolved`, `glue` and the lists `uses`, `mentions`, `raw`.
///
/// A non-number at a Ty position (`Ref`'s `BorrowKind`, `FieldsShape::Array`'s object), or a TyConst position not
/// holding an object with a numeric `id` (`WrappingRange`'s `start`), is not a reference.
pub fn dangling(d: &Value) -> Vec<String> {
    let mut r: [BTreeSet<u64>; 5] = Default::default();
    refs(d, &mut r);
    let mut bad = Vec::new();
    for (k, table) in ["tys", "consts", "allocs", "spans", "insts"].iter().enumerate() {
        let def: BTreeSet<u64> = d[table].as_array().into_iter().flatten().filter_map(|e| e["id"].as_u64()).collect();
        bad.extend(r[k].difference(&def).map(|id| format!("{table} {id}")));
    }
    bad
}

const TY: usize = 0;
const CONST: usize = 1;
const ALLOC: usize = 2;
const SPAN: usize = 3;
const INST: usize = 4;

fn refs(v: &Value, r: &mut [BTreeSet<u64>; 5]) {
    let at = |v: &Value, i: usize| v.get(i).and_then(Value::as_u64);
    let cid = |c: Option<&Value>| c.filter(|c| c.is_object()).and_then(|c| c.get("id")).and_then(Value::as_u64);
    let list = |x: &Value| x.as_array().into_iter().flatten().filter_map(Value::as_u64).collect::<Vec<_>>();
    match v {
        Value::Array(a) => a.iter().for_each(|x| refs(x, r)),
        Value::Object(o) => {
            for (k, x) in o {
                let found: Vec<(usize, Option<u64>)> = match k.as_str() {
                    "ty" | "fn_ty" | "Slice" | "OpaqueCast" | "Type" | "ZSTValue" => vec![(TY, x.as_u64())],
                    "fields" | "inputs_and_output" | "Tuple" => list(x).into_iter().map(|id| (TY, Some(id))).collect(),
                    "Array" => vec![(TY, x.as_u64()), (TY, at(x, 0)), (CONST, cid(x.get(1)))],
                    "RawPtr" | "Pat" | "Value" | "Reborrow" => vec![(TY, at(x, 0))],
                    "VTable" => vec![(TY, at(x, 0)), (TY, at(x, 1))],
                    "Ref" | "Field" => vec![(TY, at(x, 1))],
                    "Cast" => vec![(TY, at(x, 2))],
                    "Repeat" => vec![(CONST, cid(x.get(1)))],
                    "Const" | "Ty" | "start" | "end" => vec![(CONST, cid(Some(x)))],
                    "ptrs" => x.as_array().into_iter().flatten().map(|p| (ALLOC, at(p, 1))).collect(),
                    "span" => vec![(SPAN, x.as_u64())],
                    "inst" | "resolved" | "glue" => vec![(INST, x.as_u64())],
                    "uses" | "mentions" | "raw" => list(x).into_iter().map(|id| (INST, Some(id))).collect(),
                    _ => vec![],
                };
                for (table, id) in found {
                    r[table].extend(id);
                }
                refs(x, r);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::dangling;
    use serde_json::{json, Value};

    /// A tiny dump in the spec's shape: a body assigning an `Aggregate` of `Adt` kind, whose args name Ty 7, and an
    /// allocation whose provenance points at an allocation that points at 31. Ty 5 is `[u8; c0]`, Ty 8 a `u8` pattern
    /// type over `c1..=c2`.
    fn dump(adt_arg: u64, inner_ptr: u64) -> Value {
        let mem = |bytes: Value, ptrs: Value| json!({"bytes": bytes, "provenance": {"ptrs": ptrs}, "align": 8, "mutability": "Not"});
        let c = |id: u64, v: u64| json!({"kind": {"Value": [7, mem(json!([v]), json!([]))]}, "id": id});
        let place = json!({"local": 1, "projection": [{"Field": [0, 4]}]});
        let adt = json!({"Adt": [12, 0, [{"Type": adt_arg}, {"Lifetime": {"kind": "ReErased"}}], null, null]});
        let drop = json!({"Drop": {"place": {"local": 1, "projection": []}, "target": 1, "unwind": "Continue"}});
        let body = json!({
            "blocks": [{"statements": [{"kind": {"Assign": [place, {"Aggregate": [adt, []]}]}, "span": 50}],
                        "terminator": {"kind": drop, "span": 51}}],
            "locals": [{"ty": 3, "span": 50, "mutability": "Mut"}, {"ty": 4, "span": 51, "mutability": "Not"}],
            "arg_count": 0, "var_debug_info": [], "spread_arg": null, "span": 50});
        let sig = json!({"inputs_and_output": [3], "c_variadic": false, "safety": "Safe", "abi": "Rust"});
        let range = json!({"start": 0, "end": 255});
        let scalar = json!({"Initialized": {"value": {"Int": {"length": "I8", "signed": false}}, "valid_range": range}});
        let shape = json!({"fields": "Primitive", "variants": {"Single": {"index": 0}}, "abi": {"Scalar": scalar},
                           "abi_align": 1, "size": {"num_bits": 8}});
        json!({"crate": "kc",
            "items": [{"def": 0, "name": "kc::f", "inst": 9, "attrs": ["#[ct::secret(a)]"]}],
            "insts": [{"id": 9, "def": 0, "name": "kc::f", "key": "kc::f", "krate": "kc", "path": "::f", "parent_kind": "Mod", "kind": "Item", "body": body,
                       "fn_sig": sig},
                      {"id": 10, "def": 5, "name": "drop_in_place", "key": "drop_in_place", "krate": "core", "path": "::ptr::drop_in_place", "parent_kind": "Mod", "kind": "Shim",
                       "body": null, "fn_sig": null}],
            "calls": [],
            "drops": [{"ty": 4, "glue": 10, "empty": true}],
            "tys": [{"id": 3, "kind": {"RigidTy": {"Tuple": []}}},
                    {"id": 4, "kind": {"RigidTy": {"Ref": [{"kind": "ReErased"}, 5, "Not"]}}},
                    {"id": 5, "kind": {"RigidTy": {"Array": [6, c(0, 2)]}}},
                    {"id": 6, "kind": {"RigidTy": {"Uint": "U8"}}},
                    {"id": 7, "kind": {"RigidTy": {"Uint": "Usize"}}},
                    {"id": 8, "kind": {"RigidTy": {"Pat": [6, {"Range": {"start": c(1, 1), "end": c(2, 9), "include_end": true}}]}}}],
            "adts": [],
            "consts": [{"id": 0, "usize": 2}, {"id": 1, "usize": 1}, {"id": 2, "usize": 9}],
            "layouts": [{"ty": 6, "shape": shape}],
            "allocs": [{"id": 30, "alloc": {"Memory": mem(json!([1, null]), json!([[0, inner_ptr]]))}},
                       {"id": 31, "alloc": {"Memory": mem(json!([1, null]), json!([[0, 30]]))}}],
            "spans": [{"id": 50, "file": "kc.rs", "line": 1}, {"id": 51, "file": "kc.rs", "line": 2}]})
    }

    fn rows<'a>(d: &'a mut Value, table: &str) -> &'a mut Vec<Value> {
        d[table].as_array_mut().unwrap()
    }

    #[test]
    fn closed_dump_has_no_dangling_id() {
        assert_eq!(dangling(&dump(7, 31)), Vec::<String>::new());
    }

    #[test]
    fn dangling_ty_in_aggregate_args_and_alloc_in_nested_provenance() {
        assert_eq!(dangling(&dump(9, 32)), ["tys 9", "allocs 32"]);
    }

    #[test]
    fn each_table_is_checked() {
        let mut d = dump(7, 31);
        rows(&mut d, "spans").pop();
        rows(&mut d, "insts").pop();
        rows(&mut d, "tys").remove(2); // Ty 5, named only by Ty 4's `Ref`
        assert_eq!(dangling(&d), ["tys 5", "spans 51", "insts 10"]);
        let mut d = dump(7, 31);
        rows(&mut d, "tys").remove(3); // Ty 6, named by an `Array`, a `Pat` and a layout
        assert_eq!(dangling(&d), ["tys 6"]);
    }

    #[test]
    fn dangling_ty_const_in_array_length_and_pattern_range() {
        let mut d = dump(7, 31);
        rows(&mut d, "consts").remove(0); // the `Array` length
        rows(&mut d, "consts").pop(); // the `Range` end
        assert_eq!(dangling(&d), ["consts 0", "consts 2"]);
    }

    #[test]
    fn non_references_at_reference_positions() {
        let d = json!({"tys": [], "consts": [], "x": [{"Ref": [{"kind": "ReErased"}, "Shared", {"local": 0}]},
                                                     {"fields": {"Arbitrary": {"offsets": [0, 8]}}},
                                                     {"Array": {"stride": 8, "count": 2}},
                                                     {"valid_range": {"start": 0, "end": 255}}]});
        assert_eq!(dangling(&d), Vec::<String>::new());
    }
}
