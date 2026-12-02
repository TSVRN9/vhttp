//! **E9** (Task 16, FD-6; design §6.5, §7.4; spikes S10, S9b), the statement: every instance the shipped build
//! codegens, of a workspace crate other than the adapter `os`, is code Verus verified. Stated over one E9 run's dumps
//! `ds` (one per crate compilation; `ds[x]` holds the MIR crate and E9's record, `e9_rec`):
//! - **Workspace** (`in_ws`): the crates the run's dumps are of, `os` excepted.
//! - **Judged by the defining crate** (`def_row`): a def's expansion chain and attributes are read in the dump of the
//!   crate that defines it (its `marks` row with a chain, found by `DefPathHash`); rustc's metadata does not carry
//!   `expn_that_defined` for another crate's fns.
//! - **Inside `verus!`** (`in_verus`): the def's innermost defining expansion that has a macro def (links without one,
//!   the registered tool attributes, are skipped) is `verus!` from `verus_builtin_macros`, or core's `Clone` derive
//!   directly inside `verus!` (Verus verifies that one), whose impl's self type is inside `verus!` with no escape on it
//!   (`self_ok`). Any other derive, or a `macro_rules!` fn, inside `verus!` fails it.
//! - **No escape** (`chain_ok`): every Verus attribute (`#[verifier..`, `#[verus..`, outer or inner) on the def or an
//!   enclosing def is on the allow-list `exec_benign` (or `ghost_benign` on a ghost def);
//!   `exec_allows_no_decreases_clause` only on `shell::run`; every cfg record is `cfg_ok`.
//! - **Same cfgs as Verus's run** (`lex_ok`, `e9_lex`): the defining crate's source names no Verus cfg and every cfg
//!   predicate in it names only keys the two runs agree on; for `feature`, each dump's feature values equal those of
//!   every Verus-configuration compile of its crate, and none is the dev-only `test-support` (`e9_feat`, in `ws_ok`).
//! - **Ghost stubs** (`stub`): Verus's Erase mode compiles ghost code as stubs: (A) a `#[verus::internal(spec..)]` /
//!   `(proof..)` fn inside `verus!`; (B) verus!'s private stubs (`#[allow(unused_imports)] fn name() {
//!   unimplemented!() }`); (C) a closure under `verus!` whose body is `panic_body`; (R) the `FnOnce` instance a (C)
//!   closure reifies to. A body in the dump must be `panic_body` for (A) and (B) too. Stubs are not roots, and no
//!   non-stub reaches one (`stub_edges_ok`), except a (C) closure reified as `Ghost/Tracked::assume_new_fallback`'s
//!   argument and nowhere else in the body (`allowed`).
//! - **Edges** (`edge`): rustc's own collector edges of a codegenned instance (`items_of_instance`: used and
//!   mentioned fns), what its vtables, constants', statics' and thread-locals' pointers and inline-asm `sym` operands
//!   reach unfiltered (`raw`, statics' rows), the fn items its calls resolve to (`call_target`), and reifications.
//! - **Roots** (`e9_root`, `e9_static`): every non-stub `MonoItem::Fn` and every `MonoItem::Static` of the dump; every
//!   instance a walk through non-stubs reaches from it is `local_ok`. A root called from outside MIR (the entry fn, an
//!   extern indicator) is a non-stub (`e9_entry`; a stub one leaves E9 incomplete).
//! - **Complete** (`e9_complete`): every mono row and static of every dump passes and no dump has global asm; the
//!   run's dumps are exactly the manifest's members and every instance's crate is a member or a listed external, and no
//!   external's source is under a member's directory (`ws_ok`); a dump compiled with `share_generics` is refused.
//! The report lines and their claims: `line9_ok`; the run's statement: `e9_report_sound`.
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::json::*;
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::e9_lex::{args_ok, expns_ok, lex_ok, lexed_at, pred_ok};
#[cfg(verus_keep_ghost)]
use crate::policy::starts;
#[cfg(verus_keep_ghost)]
use crate::rel::trim_spec;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, find, inst_idx, place_ty, rigid};
#[cfg(verus_keep_ghost)]
use crate::text::no_nl;
use vstd::prelude::*;

verus! {

/// One dump of an E9 run: the MIR crate and E9's record.
pub struct Dump9 { pub m: MirCrate, pub e: E9Rec }

// ------------------------------------------------------------------ the workspace and the defining rows

/// `k` is a crate of the run, not the adapter `os` (premise 3).
pub open spec fn in_ws(ds: Seq<Dump9>, k: Seq<u8>) -> bool {
    k != b"os"@ && exists|y: int| 0 <= y < ds.len() && (#[trigger] ds[y]).m.crate_name@ == k
}

pub open spec fn mark_at(e: E9Rec, d: DefId) -> Option<Mark> {
    match find(e.marks@, |r: Mark| r.def == d) { Some(k) => Some(e.marks@[k as int]), None => None }
}

/// A row of hash `h` with an expansion chain.
pub open spec fn local_p(h: Seq<u8>) -> spec_fn(Mark) -> bool { |r: Mark| r.hash@ == h && r.expn is Some }

/// The first dump at or after `y` of crate `k` that defines the def of hash `h` (a row with an expansion chain), and
/// that row.
pub open spec fn local_in(ds: Seq<Dump9>, k: Seq<u8>, h: Seq<u8>, y: nat) -> Option<(nat, Mark)>
    decreases ds.len() - y,
{
    if y >= ds.len() { None } else if ds[y as int].m.crate_name@ == k {
        match find(ds[y as int].e.marks@, local_p(h)) {
            Some(q) => Some((y, ds[y as int].e.marks@[q as int])),
            None => local_in(ds, k, h, y + 1),
        }
    } else { local_in(ds, k, h, y + 1) }
}

/// The defining dump and row of instance `insts[j]` of dump `x`.
pub open spec fn def_row(ds: Seq<Dump9>, x: nat, j: nat) -> Option<(nat, Mark)> {
    let i = ds[x as int].m.insts@[j as int];
    match mark_at(ds[x as int].e, i.def) { Some(r) => local_in(ds, i.krate@, r.hash@, 0), None => None }
}

// ------------------------------------------------------------------ inside verus!, no escape

/// The index of the first link at or after `q` that has a macro def.
pub open spec fn mac_at(es: Seq<Expn>, q: nat) -> Option<nat>
    decreases es.len() - q,
{
    if q >= es.len() { None } else if es[q as int].mac is Some { Some(q) } else { mac_at(es, q + 1) }
}

pub open spec fn link_is(l: Expn, kind: Seq<u8>, krate: Seq<u8>) -> bool {
    l.kind@ == kind && match l.krate { Some(k) => k@ == krate, None => false }
}

pub open spec fn verus_link(l: Expn) -> bool { link_is(l, b"Macro(Bang, \"verus\")"@, b"verus_builtin_macros"@) }

/// The links from `q` on (tool links skipped) start with `verus!`.
pub open spec fn verus_at(es: Seq<Expn>, q: nat) -> bool {
    match mac_at(es, q) { Some(a) => verus_link(es[a as int]), None => false }
}

/// A link without a macro def (a registered tool attribute on the derived type) that may sit between a `Clone` derive
/// and `verus!`: the argument-free benign attributes of `benign` (a `verus::internal(..)` link carries no argument, so
/// it is refused), and the `ct::` labels.
pub open spec fn link_ok(l: Expn) -> bool {
    let k = l.kind@;
    k == b"Macro(Attr, \"verifier::inline\")"@ || k == b"Macro(Attr, \"verifier::opaque\")"@
        || k == b"Macro(Attr, \"verifier::spinoff_prover\")"@ || k == b"Macro(Attr, \"verifier::when_used_as_spec\")"@
        || k == b"Macro(Attr, \"ct::secret\")"@ || k == b"Macro(Attr, \"ct::public\")"@
}

/// From link `q` on, `verus!` is the first link with a macro def, and every link skipped before it is `link_ok`.
pub open spec fn verus_after(es: Seq<Expn>, q: nat) -> bool {
    match mac_at(es, q) {
        Some(c) => verus_link(es[c as int]) && forall|y: int| q <= y < c ==> link_ok(#[trigger] es[y]),
        None => false,
    }
}

/// Inside `verus!`: the innermost link with a macro def is `verus!`; or (controller ruling "E9 derives": Verus
/// verifies a `derive(Clone)` expanded inside `verus!`, not the other derives) it is core's `Clone` derive, whose
/// parent is core's `derive` attribute, whose parent is `verus!` with only `link_ok` links between (the derived type's
/// attributes are not the impl's ancestors' attributes, so an escape on the type shows only here).
pub open spec fn in_verus(r: Mark) -> bool {
    match r.expn {
        Some(es) => match mac_at(es@, 0) {
            Some(a) => verus_link(es@[a as int])
                || (link_is(es@[a as int], b"Macro(Derive, \"Clone\")"@, b"core"@) && match mac_at(es@, a + 1) {
                    Some(b) => link_is(es@[b as int], b"Macro(Attr, \"derive\")"@, b"core"@) && verus_after(es@, b + 1),
                    None => false,
                }),
            None => false,
        },
        None => false,
    }
}

/// A Verus attribute, in any spelling, outer or inner (`t` trimmed, as `attribute_to_string` prints it): the
/// `verifier`/`verus` tools and the `verus_verify` attribute macro.
pub open spec fn vattr(t: Seq<u8>) -> bool {
    starts(t, b"#[verifier"@) || starts(t, b"#![verifier"@) || starts(t, b"#[verus"@) || starts(t, b"#![verus"@)
}

/// An identifier byte (`[A-Za-z0-9_]`).
pub open spec fn ident_byte(c: u8) -> bool { (48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95 }

/// `#[verifier::when_used_as_spec(<ident>)]`.
pub open spec fn when_used(t: Seq<u8>) -> bool {
    let p = b"#[verifier::when_used_as_spec("@;
    starts(t, p) && t.len() >= p.len() + 3 && t[t.len() - 2] == 41u8 && t[t.len() - 1] == 93u8
        && forall|q: int| p.len() <= q < t.len() - 2 ==> ident_byte(#[trigger] t[q])
}

/// The Verus attributes E9 accepts on a def that runs (review round 2, I-2: an attribute whose effect is only on ghost
/// code, or which Verus does not check, is refused there):
/// - `verifier::spinoff_prover`: the fn's proof runs in its own Z3 process;
/// - `verus::internal(verus_macro)`: the item came through `verus!`.
/// Everything else is refused on it: the external-body / external-fn / external family in every spelling (the
/// `verifier::` path, the `verus::internal(..)` form, Verus's verify-off directives), the no-decreases-clause allowance
/// off `shell::run`, any mode or directive not listed, and the ghost-only ones below. `verifier::when_used_as_spec(f)` is among those: spec code
/// calling the exec fn means spec fn `f`, and Verus does not check the pair (a probe: `when_used_as_spec(spec_f)` on an
/// exec fn returning 7, `spec_f` 0, proves `exec_f(3) == 0`).
pub open spec fn exec_benign(t: Seq<u8>) -> bool {
    t == b"#[verifier::spinoff_prover]"@ || t == b"#[verus::internal(verus_macro)]"@
}

/// The Verus attributes E9 accepts on a ghost def (one with a mode, `has_mode`: a stub, which no walk enters), besides
/// `exec_benign`: `verifier::inline`, `verifier::opaque` (a spec fn's unfolding), `when_used_as_spec(f)`,
/// `verus::internal(open)`, `(closed)` (a spec fn's body visibility), `(spec)`, `(spec(checked))`, `(proof)` (the
/// mode), `(get_field_many_variants)` (an enum field accessor).
pub open spec fn ghost_benign(t: Seq<u8>) -> bool {
    t == b"#[verifier::inline]"@ || t == b"#[verifier::opaque]"@ || when_used(t)
        || t == b"#[verus::internal(open)]"@ || t == b"#[verus::internal(closed)]"@ || t == b"#[verus::internal(spec)]"@
        || t == b"#[verus::internal(spec(checked))]"@ || t == b"#[verus::internal(proof)]"@
        || t == b"#[verus::internal(get_field_many_variants)]"@
}

pub open spec fn nodecr(t: Seq<u8>) -> bool { t == b"#[verifier::exec_allows_no_decreases_clause]"@ }

/// Every Verus attribute of the def at `path` is `exec_benign`, or `ghost_benign` on a ghost def, or it is
/// `exec_allows_no_decreases_clause` on `shell::run`.
pub open spec fn attrs_ok(a: Seq<Vec<u8>>, path: Seq<u8>, ghost: bool) -> bool {
    forall|q: int| 0 <= q < a.len() && vattr(trim_spec((#[trigger] a[q])@)) ==>
        exec_benign(trim_spec(a[q]@)) || (ghost && ghost_benign(trim_spec(a[q]@)))
            || (nodecr(trim_spec(a[q]@)) && path == b"shell::run"@)
}

/// A cfg record E9 accepts: a `#[cfg]` that held, whose predicate is `pred_ok` (`e9_lex`'s allow-list; a predicate
/// naming Verus's own cfgs other than exactly `verus_keep_ghost` is refused, whoever wrote it: span data does not tell `verus!`'s records from user tokens it
/// passes through, and on the real tree all of them sit on ghost stubs, which no walk enters); or a `cfg!`/`cfg_select!`
/// expansion at a lexed `cfg !` (whose predicate `lex_ok` reads); or a `#[cfg_attr]` record (rustc keeps it whether the
/// predicate held or not, with neither predicate nor span): every `cfg_attr` the compile meets is in a text `lex_ok`
/// reads (the crate's source, another crate's `macro_rules` body) or comes from `verus!` (Verus), since `expns_ok`
/// refuses every other macro, so its predicate is judged there.
pub open spec fn cfg_ok(e: E9Rec, c: CfgRec) -> bool {
    if c.kind@ == b"trace"@ { match c.pred { Some(p) => pred_ok(p@), None => false } }
    else if c.kind@ == b"macro"@ { match c.site { Some(s) => lexed_at(e, s), None => false } }
    else { c.kind@ == b"attr_trace"@ }
}

pub open spec fn cfgs_ok(e: E9Rec, r: Mark) -> bool {
    match r.cfgs { Some(cs) => forall|q: int| 0 <= q < cs@.len() ==> cfg_ok(e, #[trigger] cs@[q]), None => false }
}

/// The def `d` and every enclosing def (its `marks` parents, in the same dump) have rows with attributes, all
/// `attrs_ok`, and cfg records, all `cfg_ok`; at most `fuel` of them.
pub open spec fn chain_ok(e: E9Rec, d: DefId, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        match mark_at(e, d) {
            Some(r) => r.attrs matches Some(a) && attrs_ok(a@, r.path@, has_mode(r)) && cfgs_ok(e, r)
                && match r.parent { Some(p) => chain_ok(e, p, (fuel - 1) as nat), None => true },
            None => false,
        }
    }
}

/// `insts[j]` of dump `x` is not of the workspace, or its def is inside `verus!`, is not a ghost fn (a ghost mode is
/// accepted only on a stub, which no walk enters), and has no escape on it or an enclosing def.
pub open spec fn marked(ds: Seq<Dump9>, x: nat, j: nat) -> bool {
    !in_ws(ds, ds[x as int].m.insts@[j as int].krate@) || match def_row(ds, x, j) {
        Some((y, r)) => in_verus(r) && !has_mode(r) && chain_ok(ds[y as int].e, r.def, ds[y as int].e.marks@.len() + 1)
            && dump_src_ok(ds[y as int]) && (derived(r) ==> self_ok(ds[y as int].e, r)),
        None => false,
    }
}

/// The defining dump's crate compiles the same as in Verus's run (`e9_lex`): its source lex and every one of its
/// expansions and its compiler arguments pass.
pub open spec fn dump_src_ok(d: Dump9) -> bool { lex_ok(d.e) && expns_ok(d.e, d.m.crate_name@) && args_ok(d.e) }

/// The def's innermost link with a macro def is not `verus!` (inside `verus!`, it is core's `Clone` derive).
pub open spec fn derived(r: Mark) -> bool {
    match r.expn { Some(es) => match mac_at(es@, 0) { Some(a) => !verus_link(es@[a as int]), None => false }, None => false }
}

/// A type inside `verus!`: its innermost link with a macro def is `verus!`, or core's `derive` attribute (which
/// re-emits the type it sits on) with `verus!` next past `link_ok` links.
pub open spec fn adt_in_verus(r: Mark) -> bool {
    match r.expn {
        Some(es) => match mac_at(es@, 0) {
            Some(a) => verus_link(es@[a as int]) || (link_is(es@[a as int], b"Macro(Attr, \"derive\")"@, b"core"@) && verus_after(es@, a + 1)),
            None => false,
        },
        None => false,
    }
}

/// A derived impl item's impl (its parent) names a self-type ADT whose row is inside `verus!` and has no escape on it or
/// an enclosing def (review round 2, C-1: an escape written on the type after the derive is on no link of the impl's
/// chain, and the type is no ancestor of the impl).
pub open spec fn self_ok(e: E9Rec, r: Mark) -> bool {
    match r.parent {
        Some(p) => match mark_at(e, p) {
            Some(ir) => match ir.self_adt {
                Some(a) => match mark_at(e, a) {
                    Some(ar) => adt_in_verus(ar) && chain_ok(e, a, e.marks@.len() + 1),
                    None => false,
                },
                None => false,
            },
            None => false,
        },
        None => false,
    }
}

// ------------------------------------------------------------------ ghost stubs

pub open spec fn calls_to(m: MirCrate, f: Operand) -> Option<nat> {
    match callee_of(m, f) { Some((j, _)) => Some(j), None => None }
}

/// The body's entry block ends in a call of `core::panicking::panic` that does not return, and every other block
/// ends in a `Drop` or `Resume` (the unwind path dropping the arguments): the body of `panic!()` /
/// `unimplemented!()`, which Erase mode gives a ghost fn.
pub open spec fn panic_body(m: MirCrate, k: nat) -> bool {
    match m.insts@[k as int].body {
        Some(b) => b.blocks@.len() >= 1 && b.blocks@[0].terminator.kind is Call
            && b.blocks@[0].terminator.kind->Call_target is None
            && (match calls_to(m, b.blocks@[0].terminator.kind->Call_func) {
                Some(t) => m.insts@[t as int].key@ == b"core::panicking::panic"@,
                None => false,
            })
            && forall|q: int| 1 <= q < b.blocks@.len() ==>
                (#[trigger] b.blocks@[q]).terminator.kind is Drop || b.blocks@[q].terminator.kind is Resume,
        None => false,
    }
}

/// A body in the dump has the `panic_body` shape (one of another crate's non-generic fns has no body here).
pub open spec fn panic_if_body(m: MirCrate, k: nat) -> bool { m.insts@[k as int].body is Some ==> panic_body(m, k) }

/// A ghost mode: `verus::internal(spec..)` (`spec`, `spec(checked)`) or `verus::internal(proof..)`.
pub open spec fn ghost_mode(t: Seq<u8>) -> bool {
    starts(t, b"#[verus::internal(spec"@) || starts(t, b"#[verus::internal(proof"@)
}

pub open spec fn has_mode(r: Mark) -> bool {
    match r.attrs { Some(v) => exists|q: int| 0 <= q < v@.len() && ghost_mode(trim_spec((#[trigger] v@[q])@)), None => false }
}

/// A terminator that calls only one of Verus's builtins (`verus_builtin`: `is_variant`, `get_variant_field`, ...), or
/// that calls nothing.
pub open spec fn builtin_term(m: MirCrate, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, .. } => match call_target(m, b, func) {
            Some(a) => m.insts@[a as int].krate@ == b"verus_builtin"@,
            None => false,
        },
        TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } | TerminatorKind::Return | TerminatorKind::Drop { .. }
            | TerminatorKind::Resume | TerminatorKind::Assert { .. } | TerminatorKind::Unreachable => true,
        _ => false,
    }
}

/// The body starts with a call and calls only Verus's builtins: what Erase mode keeps of a spec fn it does not stub
/// (an enum's `arrow_*` field accessors).
pub open spec fn builtin_body(m: MirCrate, k: nat) -> bool {
    match m.insts@[k as int].body {
        Some(b) => b.blocks@.len() >= 1 && b.blocks@[0].terminator.kind is Call
            && forall|q: int| 0 <= q < b.blocks@.len() ==> builtin_term(m, b, (#[trigger] b.blocks@[q]).terminator.kind),
        None => false,
    }
}

/// (A) a ghost (`spec`/`proof`) fn inside `verus!` (Erase mode keeps the pub ones, with a `panic!()` body or, for a
/// spec fn it does not stub, a body calling only Verus's builtins). A ghost mode on any other fn is refused (`marked`).
pub open spec fn stub_a(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    (panic_if_body(ds[x as int].m, k) || builtin_body(ds[x as int].m, k))
        && match def_row(ds, x, k) { Some((_, r)) => in_verus(r) && has_mode(r), None => false }
}

/// `fn()`: no inputs, unit output.
pub open spec fn unit_sig(m: MirCrate, k: nat) -> bool {
    match m.insts@[k as int].fn_sig {
        Some(s) => s.inputs_and_output@.len() == 1
            && match rigid(m, s.inputs_and_output@[0]) { Some(RigidTy::Tuple(ts)) => ts@.len() == 0, _ => false },
        None => false,
    }
}

/// (B) verus!'s private stub `#[allow(unused_imports)] fn name() { unimplemented!() }`: its signature, attributes
/// and, when its body is in the dump, that body's shape (another crate's non-generic stub has no body here: then the
/// over-classification is fail-closed: reached, it is `StubReached`; unreached, it is not run).
pub open spec fn stub_b(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    let m = ds[x as int].m;
    m.insts@[k as int].kind is Item && unit_sig(m, k) && panic_if_body(m, k)
        && match def_row(ds, x, k) {
            Some((_, r)) => in_verus(r)
                && match r.attrs { Some(v) => v@.len() == 1 && trim_spec(v@[0]@) == b"#[allow(unused_imports)]"@, None => false },
            None => false,
        }
}

/// (C) a ghost closure: a closure under `verus!` whose body is one block calling `core::panicking::panic`.
pub open spec fn stub_c(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    let m = ds[x as int].m;
    m.insts@[k as int].kind is Item && panic_body(m, k)
        && match def_row(ds, x, k) { Some((_, r)) => r.kind@ == b"Closure"@ && in_verus(r), None => false }
}

/// `t` is the type of a closure some instance of which is (C).
pub open spec fn ghost_closure_ty(ds: Seq<Dump9>, x: nat, t: Ty) -> bool {
    let m = ds[x as int].m;
    match rigid(m, t) {
        Some(RigidTy::Closure(cd, _)) => exists|c: int| 0 <= c < m.insts@.len() && (#[trigger] m.insts@[c]).def == cd && stub_c(ds, x, c as nat),
        _ => false,
    }
}

/// (R) the instance a (C) closure's type reifies to (its `FnOnce` shim).
pub open spec fn stub_r(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    let (m, e) = (ds[x as int].m, ds[x as int].e);
    exists|y: int| 0 <= y < e.reifies@.len() && (#[trigger] e.reifies@[y]).inst == Some(m.insts@[k as int].id)
        && ghost_closure_ty(ds, x, e.reifies@[y].fn_ty)
}

pub open spec fn stub(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    stub_a(ds, x, k) || stub_b(ds, x, k) || stub_c(ds, x, k) || stub_r(ds, x, k)
}

// ------------------------------------------------------------------ edges

pub open spec fn mono_row(e: E9Rec, id: InstanceDef) -> Option<MonoRow> {
    match find(e.mono@, |r: MonoRow| r.inst == id) { Some(q) => Some(e.mono@[q as int]), None => None }
}

pub open spec fn static_row(e: E9Rec, d: DefId) -> Option<StaticRow> {
    match find(e.statics@, |r: StaticRow| r.def == d) { Some(q) => Some(e.statics@[q as int]), None => None }
}

/// Static `d`'s initializer reaches `insts[k]`.
pub open spec fn static_reach(m: MirCrate, e: E9Rec, d: DefId, k: nat) -> bool {
    match static_row(e, d) { Some(s) => in_ids(m, s.raw@, k), None => false }
}

/// Some static of `ss` reaches `insts[k]` through its initializer.
pub open spec fn via_statics(m: MirCrate, e: E9Rec, ss: Seq<DefId>, k: nat) -> bool {
    exists|y: int| 0 <= y < ss.len() && #[trigger] static_reach(m, e, ss[y], k)
}

/// Some id of `us` is `insts[k]`'s.
pub open spec fn in_ids(m: MirCrate, us: Seq<usize>, k: nat) -> bool {
    exists|y: int| 0 <= y < us.len() && inst_idx(m, #[trigger] us[y]) == Some(k)
}

/// rustc's collector: codegen of `insts[j]` uses, or its MIR mentions, `insts[k]`; or a vtable, a constant's pointer,
/// a thread-local ref or an inline-asm `sym` of `insts[j]` reaches it (`raw`, unfiltered); or the initializer of a
/// static it uses does.
pub open spec fn edge_u(ds: Seq<Dump9>, x: nat, j: nat, k: nat) -> bool {
    let (m, e) = (ds[x as int].m, ds[x as int].e);
    match mono_row(e, m.insts@[j as int].id) {
        Some(r) => (match r.uses { Some(us) => in_ids(m, us@, k), None => false })
            || (match r.mentions { Some(ms) => in_ids(m, ms@, k), None => false })
            || in_ids(m, r.raw@, k) || via_statics(m, e, r.statics@, k),
        None => false,
    }
}

/// The instance the `calls` row of fn item type `t` resolves to.
pub open spec fn ty_target(m: MirCrate, t: Ty) -> Option<nat> {
    match find(m.calls@, |r: Call| r.fn_ty == t) {
        Some(q) => match m.calls@[q as int].resolved { Some(id) => inst_idx(m, id), None => None },
        None => None,
    }
}

/// What a call's callee resolves to: a constant fn item, or a fn item read from a place (a `FnPtrShim` calls `*_1`).
pub open spec fn call_target(m: MirCrate, b: Body, f: Operand) -> Option<nat> {
    match f {
        Operand::Constant(c) => ty_target(m, c.const_.ty),
        Operand::Copy(p) | Operand::Move(p) => match place_ty(m, b, p) {
            Some(t) => if rigid(m, t) matches Some(RigidTy::FnDef(_, _)) { ty_target(m, t) } else { None },
            None => None,
        },
        _ => None,
    }
}

/// A `Call` terminator of `insts[j]`'s body resolves to `insts[k]`.
pub open spec fn edge_c(m: MirCrate, j: nat, k: nat) -> bool {
    match m.insts@[j as int].body {
        Some(b) => exists|bi: int| 0 <= bi < b.blocks@.len()
            && (#[trigger] b.blocks@[bi]).terminator.kind is Call && call_target(m, b, b.blocks@[bi].terminator.kind->Call_func) == Some(k),
        None => false,
    }
}

/// The operand of a `ReifyFnPointer` or `ClosureFnPointer` cast statement.
pub open spec fn reify_cast(s: Statement) -> Option<Operand> {
    match s.kind {
        StatementKind::Assign(_, Rvalue::Cast(CastKind::PointerCoercion(pc), op, _)) =>
            if pc is ReifyFnPointer || pc is ClosureFnPointer { Some(op) } else { None },
        _ => None,
    }
}

pub open spec fn reify_to(m: MirCrate, e: E9Rec, t: Ty) -> Option<nat> {
    match find(e.reifies@, |r: ReifyRow| r.fn_ty == t) {
        Some(q) => match e.reifies@[q as int].inst { Some(id) => inst_idx(m, id), None => None },
        None => None,
    }
}

/// The instance statement `s` reifies a constant to.
pub open spec fn reify_at(m: MirCrate, e: E9Rec, s: Statement) -> Option<nat> {
    match reify_cast(s) { Some(Operand::Constant(c)) => reify_to(m, e, c.const_.ty), _ => None }
}

/// A reification in `insts[j]`'s body gives `insts[k]`.
pub open spec fn edge_r(ds: Seq<Dump9>, x: nat, j: nat, k: nat) -> bool {
    let (m, e) = (ds[x as int].m, ds[x as int].e);
    match m.insts@[j as int].body {
        Some(b) => exists|bi: int, si: int| 0 <= bi < b.blocks@.len() && 0 <= si < b.blocks@[bi].statements@.len()
            && #[trigger] reify_at(m, e, b.blocks@[bi].statements@[si]) == Some(k),
        None => false,
    }
}

/// `insts[j]` may run `insts[k]`. Every way rustc's collector (rustc_monomorphize/src/collector.rs) reaches an
/// instance from a codegenned one is an edge, whether `insts[k]` is codegenned in this crate or another:
/// - direct calls, drop glue, reified fns and closures, vtable methods, pointers in constants and statics, of an
///   instance codegenned here: `edge_u`'s `uses`/`mentions` (`items_of_instance`, the collector's own answer);
/// - the same reached in another crate, which the collector filters out (`should_codegen_locally`): a call of a fn item
///   resolves by `call_target` (`edge_c`; `resolved` makes an unresolved one a failure), a reification by `reifies`
///   (`edge_r`), a vtable, a constant's or a static's pointer, a thread-local ref or an inline-asm `sym` by `raw` and
///   the statics' rows (`edge_u`). Drop glue and shims are always codegenned here; a generic instance is codegenned here
///   (a dump records rustc's `share_generics`, and E9 refuses one where it is set);
/// - a call through a fn pointer or `dyn` runs an instance some reification, vtable or constant above produced.
pub open spec fn edge(ds: Seq<Dump9>, x: nat, j: nat, k: nat) -> bool {
    edge_u(ds, x, j, k) || edge_c(ds[x as int].m, j, k) || edge_r(ds, x, j, k)
}

// ------------------------------------------------------------------ the allowed stub mention

pub open spec fn ends(k: Seq<u8>, s: Seq<u8>) -> bool { s.len() <= k.len() && k.subrange(k.len() - s.len(), k.len() as int) == s }

/// `Ghost`/`Tracked`'s `assume_new_fallback` (the key's path is the re-export the crate sees: `vstd::prelude`,
/// `vest_lib::prelude`, ...; the crate is checked separately).
pub open spec fn anf_key(k: Seq<u8>) -> bool {
    ends(k, b"::Ghost::assume_new_fallback"@) || ends(k, b"::Tracked::assume_new_fallback"@)
}

/// The body of `insts[a]` is in the dump and calls only constants (it cannot call the fn pointer it is given).
pub open spec fn calls_no_ptr(m: MirCrate, a: nat) -> bool {
    match m.insts@[a as int].body {
        Some(b) => forall|q: int| 0 <= q < b.blocks@.len() && (#[trigger] b.blocks@[q]).terminator.kind is Call
            ==> b.blocks@[q].terminator.kind->Call_func is Constant,
        None => false,
    }
}

/// `t` is `assume_new_fallback(move x)` (verus_builtin's, whose body calls no fn pointer).
pub open spec fn anf_call(m: MirCrate, t: TerminatorKind, l: Local) -> bool {
    t is Call && match calls_to(m, t->Call_func) {
        Some(a) => anf_key(m.insts@[a as int].key@) && m.insts@[a as int].krate@ == b"verus_builtin"@ && calls_no_ptr(m, a)
            && t->Call_args@.len() == 1
            && match t->Call_args@[0] { Operand::Move(p) => p.local == l && p.projection@.len() == 0, _ => false },
        None => false,
    }
}

/// Statement `si` of block `bi` is `x = const <t> as fn() (ClosureFnPointer)`, the block's last, and the block ends
/// in `assume_new_fallback(move x)`.
pub open spec fn anf_site(m: MirCrate, b: Body, bi: int, si: int, t: Ty) -> bool {
    let blk = b.blocks@[bi];
    si == blk.statements@.len() - 1 && match blk.statements@[si].kind {
        StatementKind::Assign(p, Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)), Operand::Constant(c), _)) =>
            c.const_.ty == t && p.projection@.len() == 0 && anf_call(m, blk.terminator.kind, p.local),
        _ => false,
    }
}

/// A constant of type `t` or `&t`.
pub open spec fn t_op(m: MirCrate, o: Operand, t: Ty) -> bool {
    match o {
        Operand::Constant(c) => c.const_.ty == t || match rigid(m, c.const_.ty) { Some(RigidTy::Ref(_, u, _)) => u == t, _ => false },
        _ => false,
    }
}

pub open spec fn rv_ops(rv: Rvalue) -> Seq<Operand> {
    match rv {
        Rvalue::Aggregate(_, os) => os@,
        Rvalue::BinaryOp(_, a, b) => seq![a, b],
        Rvalue::Cast(_, a, _) => seq![a],
        Rvalue::CheckedBinaryOp(_, a, b) => seq![a, b],
        Rvalue::Repeat(a, _) => seq![a],
        Rvalue::UnaryOp(_, a) => seq![a],
        Rvalue::Use(a, _) => seq![a],
        _ => seq![],
    }
}

pub open spec fn term_ops(t: TerminatorKind) -> Seq<Operand> {
    match t {
        TerminatorKind::SwitchInt { discr, .. } => seq![discr],
        TerminatorKind::Call { func, args, .. } => seq![func] + args@,
        TerminatorKind::Assert { cond, .. } => seq![cond],
        _ => seq![],
    }
}

/// Statement `si` of block `bi` mentions the closure type `t` (def `cd`) only in an `anf_site`.
pub open spec fn stmt_t_ok(m: MirCrate, b: Body, bi: int, si: int, t: Ty, cd: DefId) -> bool {
    match b.blocks@[bi].statements@[si].kind {
        StatementKind::Assign(_, rv) => !(rv is Unknown)
            && !(match rv { Rvalue::Aggregate(AggregateKind::Closure(d, _), _) => d == cd, _ => false })
            && forall|q: int| 0 <= q < rv_ops(rv).len() && t_op(m, #[trigger] rv_ops(rv)[q], t) ==> anf_site(m, b, bi, si, t),
        StatementKind::Unknown(_) => false,
        _ => true,
    }
}

pub open spec fn term_t_ok(m: MirCrate, k: TerminatorKind, t: Ty) -> bool {
    !(k is InlineAsm) && !(k is Unknown) && forall|q: int| 0 <= q < term_ops(k).len() ==> !t_op(m, #[trigger] term_ops(k)[q], t)
}

/// Body `b` mentions the closure type `t` only as `anf_site`s: no local of type `t`, no closure aggregate of def `cd`,
/// no other constant of type `t` or `&t`, and nothing it cannot read (`Unknown`, inline asm).
pub open spec fn only_anf(m: MirCrate, b: Body, t: Ty, cd: DefId) -> bool {
    &&& forall|l: int| 0 <= l < b.locals@.len() ==> (#[trigger] b.locals@[l]).ty != t
    &&& forall|bi: int, si: int| 0 <= bi < b.blocks@.len() && 0 <= si < b.blocks@[bi].statements@.len() ==> #[trigger] stmt_t_ok(m, b, bi, si, t, cd)
    &&& forall|bi: int| 0 <= bi < b.blocks@.len() ==> term_t_ok(m, (#[trigger] b.blocks@[bi]).terminator.kind, t)
}

/// Reify row `y` gives `insts[k]` for a (C) closure type that body `b` mentions only as `anf_site`s.
pub open spec fn allowed_row(ds: Seq<Dump9>, x: nat, b: Body, k: nat, y: int) -> bool {
    let (m, e) = (ds[x as int].m, ds[x as int].e);
    let t = e.reifies@[y].fn_ty;
    e.reifies@[y].inst == Some(m.insts@[k as int].id) && ghost_closure_ty(ds, x, t)
        && match rigid(m, t) { Some(RigidTy::Closure(cd, _)) => only_anf(m, b, t, cd), _ => false }
}

/// The one allowed stub mention: `insts[k]` is (R) for a (C) closure type that `insts[j]`'s body mentions only as
/// `assume_new_fallback`'s argument.
pub open spec fn allowed(ds: Seq<Dump9>, x: nat, j: nat, k: nat) -> bool {
    let (m, e) = (ds[x as int].m, ds[x as int].e);
    match m.insts@[j as int].body {
        Some(b) => exists|y: int| 0 <= y < e.reifies@.len() && #[trigger] allowed_row(ds, x, b, k, y),
        None => false,
    }
}

// ------------------------------------------------------------------ one instance, roots

/// rustc's collector answered for `insts[j]` (if it is codegenned here), and every static it uses has a row.
pub open spec fn mono_ok(e: E9Rec, id: InstanceDef) -> bool {
    mono_row(e, id) matches Some(r) ==> r.uses is Some && r.mentions is Some
        && forall|y: int| 0 <= y < r.statics@.len() ==> static_row(e, #[trigger] r.statics@[y]) is Some
}

/// A call's callee: a fn item (constant or read from a place) resolves (`call_target`); a constant fn pointer reaches
/// its targets through `raw`; a fn pointer read from a place reaches what some reification, vtable or constant gave.
pub open spec fn func_ok(m: MirCrate, b: Body, f: Operand) -> bool {
    match f {
        Operand::Constant(_) => fndef_const(m, f) ==> call_target(m, b, f) is Some,
        Operand::Copy(p) | Operand::Move(p) => match place_ty(m, b, p) {
            Some(t) => rigid(m, t) matches Some(RigidTy::FnPtr(_))
                || (rigid(m, t) matches Some(RigidTy::FnDef(_, _)) && call_target(m, b, f) is Some),
            None => false,
        },
        _ => false,
    }
}

/// A constant of a `FnDef` type (a constant fn pointer's targets are `raw` edges).
pub open spec fn fndef_const(m: MirCrate, f: Operand) -> bool {
    match f { Operand::Constant(c) => rigid(m, c.const_.ty) matches Some(RigidTy::FnDef(_, _)), _ => false }
}

/// No terminator of `insts[j]`'s body is one the mirror does not know (a `TailCall`, ...), every call's callee is
/// `func_ok`, and every reification resolves (an edge is never lost).
pub open spec fn resolved(m: MirCrate, e: E9Rec, j: nat) -> bool {
    m.insts@[j as int].body is Some ==> {
        let b = m.insts@[j as int].body->Some_0;
        &&& forall|bi: int| 0 <= bi < b.blocks@.len() ==> !((#[trigger] b.blocks@[bi]).terminator.kind is Unknown)
            && (b.blocks@[bi].terminator.kind is Call ==> func_ok(m, b, b.blocks@[bi].terminator.kind->Call_func))
        &&& forall|bi: int, si: int| 0 <= bi < b.blocks@.len() && 0 <= si < b.blocks@[bi].statements@.len()
            && #[trigger] reify_cast(b.blocks@[bi].statements@[si]) is Some ==> reify_at(m, e, b.blocks@[bi].statements@[si]) is Some
    }
}

/// Every stub `insts[j]` reaches is an allowed mention.
pub open spec fn stub_edges_ok(ds: Seq<Dump9>, x: nat, j: nat) -> bool {
    forall|k: nat| k < ds[x as int].m.insts@.len() && #[trigger] edge(ds, x, j, k) && stub(ds, x, k) ==> allowed(ds, x, j, k)
}

/// What E9 requires of each instance on a root's walk.
pub open spec fn local_ok(ds: Seq<Dump9>, x: nat, j: nat) -> bool {
    &&& marked(ds, x, j)
    &&& mono_ok(ds[x as int].e, ds[x as int].m.insts@[j as int].id)
    &&& resolved(ds[x as int].m, ds[x as int].e, j)
    &&& stub_edges_ok(ds, x, j)
}

/// A walk through non-stub instances of dump `x` along edges.
pub open spec fn walk(ds: Seq<Dump9>, x: nat, p: Seq<nat>) -> bool {
    &&& p.len() >= 1
    &&& forall|q: int| 0 <= q < p.len() ==> (#[trigger] p[q]) < ds[x as int].m.insts@.len() && !stub(ds, x, p[q])
    &&& forall|q: int| 0 <= q < p.len() - 1 ==> edge(ds, x, #[trigger] p[q], p[q + 1])
}

/// Every walk from `insts[k]` reaches only `local_ok` instances.
pub open spec fn walk_ok(ds: Seq<Dump9>, x: nat, k: nat) -> bool {
    forall|p: Seq<nat>| #[trigger] walk(ds, x, p) && p[0] == k ==> local_ok(ds, x, p.last())
}

/// **E9 at root `insts[i]` of dump `x`**: a non-stub codegenned instance, and every instance a walk from it reaches
/// is `local_ok`.
pub open spec fn e9_root(ds: Seq<Dump9>, x: nat, i: nat) -> bool {
    &&& x < ds.len() && i < ds[x as int].m.insts@.len() && !ds[x as int].e.share_generics
    &&& mono_row(ds[x as int].e, ds[x as int].m.insts@[i as int].id) is Some && !stub(ds, x, i)
    &&& walk_ok(ds, x, i)
}

/// `insts[i]` of dump `x` is codegenned, called from outside MIR, and not a stub.
pub open spec fn e9_entry(ds: Seq<Dump9>, x: nat, i: nat) -> bool {
    x < ds.len() && i < ds[x as int].m.insts@.len() && !stub(ds, x, i)
        && match mono_row(ds[x as int].e, ds[x as int].m.insts@[i as int].id) { Some(r) => r.entry, None => false }
}

/// **E9 at static `statics[s]` of dump `x`**: no target of its initializer is a stub, and every walk from one reaches
/// only `local_ok` instances.
pub open spec fn e9_static(ds: Seq<Dump9>, x: nat, s: nat) -> bool {
    &&& x < ds.len() && s < ds[x as int].e.statics@.len() && !ds[x as int].e.share_generics
    &&& forall|k: nat| #[trigger] in_ids(ds[x as int].m, ds[x as int].e.statics@[s as int].raw@, k) ==> !stub(ds, x, k) && walk_ok(ds, x, k)
}

/// Mono row `q` of dump `x` names an instance that is E9 at its root, or a stub nothing outside MIR calls.
pub open spec fn row_ok(ds: Seq<Dump9>, x: nat, q: int) -> bool {
    let r = ds[x as int].e.mono@[q];
    match inst_idx(ds[x as int].m, r.inst) {
        Some(i) => e9_root(ds, x, i) || (stub(ds, x, i) && !r.entry),
        None => false,
    }
}

/// **E9, complete**: every codegenned instance and static of every dump passes, and no dump has global asm.
pub open spec fn e9_complete(ds: Seq<Dump9>) -> bool {
    forall|x: int| 0 <= x < ds.len() ==> {
        &&& forall|q: int| 0 <= q < ds[x].e.mono@.len() ==> #[trigger] row_ok(ds, x as nat, q)
        &&& forall|s: int| 0 <= s < ds[x].e.statics@.len() ==> #[trigger] e9_static(ds, x as nat, s as nat)
        &&& ds[x].e.asm@.len() == 0
    }
}

/// The run's manifest, lines `member <crate>` (a workspace crate; it must have a dump), `external <crate>` (outside
/// E9: the toolchain's crates, vstd, verus_builtin, ...), `member-dir <dir>/` (a member's source directory),
/// `verus-args <crate>` then `\t<arg>` per argument (a record of one Verus-configuration compile, `e9_feat`), blank or
/// `#` lines.
pub open spec fn man_line(l: Seq<u8>) -> bool {
    l.len() == 0 || l[0] == 35u8 || starts(l, b"member "@) || starts(l, b"external "@)
        || (starts(l, b"member-dir "@) && l.last() == 47u8) || starts(l, b"verus-args "@)
}

/// A `member-dir <dir>/` line's directory: where a member's sources live, as the source map names them.
pub open spec fn dir_of(l: Seq<u8>) -> Seq<u8> { l.subrange(11, l.len() as int) }

/// A crate on the external list does not have its root source under a member's directory (review round 2, M-1: a
/// member listed as external would be exempted silently).
/// Every crate of the compilation is a member or an external (review round 3), and an external's root source is an
/// absolute path (the source map names a workspace crate's relative to the workspace: decision-free) not under a
/// member's directory.
/// A crate named `byteq` is the workspace's `crates/byteq` (Task 15 M3): `key_mark` marks
/// `byteq::budget::{tick, mint}` by the crate's name, so E9 pins that name to the member's root source.
pub open spec fn src_ok(ls: Seq<Seq<u8>>, c: CrateRow) -> bool {
    &&& marker_src_ok(c.name@, c.src@)
    &&& is_member(ls, c.name@) || is_external(ls, c.name@)
    &&& is_external(ls, c.name@) ==> c.src@.len() > 0 && c.src@[0] == 47u8
        && forall|q: int| 0 <= q < ls.len() && starts(#[trigger] ls[q], b"member-dir "@) ==> !starts(c.src@, dir_of(ls[q]))
}

/// Closed, so the crate loops' invariants over `src_ok` do not unfold it (e9_pipeline 0.80M -> 1.49M open).
pub closed spec fn marker_src_ok(name: Seq<u8>, src: Seq<u8>) -> bool { name == b"byteq"@ ==> src == b"crates/byteq/src/lib.rs"@ }

pub proof fn lemma_marker_src_ok(name: Seq<u8>, src: Seq<u8>)
    ensures marker_src_ok(name, src) == (name == b"byteq"@ ==> src == b"crates/byteq/src/lib.rs"@),
{
}

pub open spec fn is_member(ls: Seq<Seq<u8>>, k: Seq<u8>) -> bool { ls.contains(b"member "@ + k) }
pub open spec fn is_external(ls: Seq<Seq<u8>>, k: Seq<u8>) -> bool { ls.contains(b"external "@ + k) }

/// The dumps are exactly the members' (every member has one, every dump is a member's), and every instance's crate is
/// a member or an external: so `in_ws` is the member list, and a crate on neither list is a hard error. Each dump's
/// feature values are those of every Verus-configuration compile of its crate, and no dev feature (`e9_feat`).
pub open spec fn ws_ok(ds: Seq<Dump9>, man: Seq<u8>) -> bool {
    let ls = crate::policy::split(man, 10u8);
    &&& forall|q: int| 0 <= q < ls.len() ==> man_line(#[trigger] ls[q])
    &&& forall|x: int| 0 <= x < ds.len() ==> is_member(ls, (#[trigger] ds[x]).m.crate_name@)
    &&& forall|q: int| 0 <= q < ls.len() && starts(#[trigger] ls[q], b"member "@) ==>
        exists|x: int| 0 <= x < ds.len() && b"member "@ + (#[trigger] ds[x]).m.crate_name@ == ls[q]
    &&& forall|x: int, i: int| 0 <= x < ds.len() && 0 <= i < ds[x].m.insts@.len() ==>
        is_member(ls, (#[trigger] ds[x].m.insts@[i]).krate@) || is_external(ls, ds[x].m.insts@[i].krate@)
    &&& forall|x: int, i: int| 0 <= x < ds.len() && 0 <= i < ds[x].e.crates@.len() ==> src_ok(ls, #[trigger] ds[x].e.crates@[i])
    &&& crate::e9_feat::feats_ok(ds, ls)
}

// ------------------------------------------------------------------ the report

/// `e9 `, `e9-entry `, `e9-at ` and ` ok\n`, as bytes.
pub open spec fn p_e9() -> Seq<u8> { seq![101u8, 57u8, 32u8] }
pub open spec fn p_entry() -> Seq<u8> { seq![101u8, 57u8, 45u8, 101u8, 110u8, 116u8, 114u8, 121u8, 32u8] }
pub open spec fn p_at() -> Seq<u8> { seq![101u8, 57u8, 45u8, 97u8, 116u8, 32u8] }
pub open spec fn s_ok() -> Seq<u8> { seq![32u8, 111u8, 107u8, 10u8] }
/// `e9-static `, `e9-asm ` (informational lines only).
pub open spec fn p_static() -> Seq<u8> { seq![101u8, 57u8, 45u8, 115u8, 116u8, 97u8, 116u8, 105u8, 99u8, 32u8] }
pub open spec fn p_asm() -> Seq<u8> { seq![101u8, 57u8, 45u8, 97u8, 115u8, 109u8, 32u8] }
/// `e9-lex ` (informational lines only: a lex row that is not `lex_row_ok`).
pub open spec fn p_lex() -> Seq<u8> { seq![101u8, 57u8, 45u8, 108u8, 101u8, 120u8, 32u8] }
/// `e9-macro ` (informational lines only: another crate's macro whose expansions E9 refuses).
pub open spec fn p_macro() -> Seq<u8> { seq![101u8, 57u8, 45u8, 109u8, 97u8, 99u8, 114u8, 111u8, 32u8] }

pub open spec fn ends_ok(l: Seq<u8>) -> bool { l.len() >= 4 && l.subrange(l.len() - 4, l.len() as int) == s_ok() }

pub open spec fn root_line(name: Seq<u8>) -> Seq<u8> { p_e9() + name + s_ok() }

pub open spec fn entry_line(name: Seq<u8>) -> Seq<u8> { p_entry() + name + s_ok() }

/// One E9 report line: a text without `\n`, then `\n`. An `e9 <name> ok` line claims `e9_root` of an instance named
/// `<name>`; an `e9-entry <name> ok` line claims `e9_entry`. Every other line (`e9 <name> <Why>`, `e9-at <name>
/// <Why>`, `e9-entry <name> Stub`, `e9-static <path> <Why>`, `e9-asm <path> Refused`, `e9-lex <file>:<offset> <ident>
/// Refused`, `e9-macro <krate> <path> Refused`) is informational.
#[verifier::opaque]
pub open spec fn line9_ok(ds: Seq<Dump9>, l: Seq<u8>) -> bool {
    &&& l.len() > 0 && l.last() == 10u8 && no_nl(l.drop_last())
    &&& starts(l, p_e9()) && ends_ok(l) ==> exists|x: nat, i: nat| #![trigger e9_root(ds, x, i)]
        e9_root(ds, x, i) && l == root_line(ds[x as int].m.insts@[i as int].name@)
    &&& starts(l, p_entry()) && ends_ok(l) ==> exists|x: nat, i: nat| #![trigger e9_entry(ds, x, i)]
        e9_entry(ds, x, i) && l == entry_line(ds[x as int].m.insts@[i as int].name@)
}

/// Each dump is `print(js[x])`, which decodes to MIR crate `ds[x].m` (`decode_crate`) and E9 record `ds[x].e`
/// (`decode_e9`).
pub open spec fn decodes(dumps: Seq<Seq<u8>>, js: Seq<Json>, ds: Seq<Dump9>) -> bool {
    js.len() == dumps.len() && ds.len() == dumps.len()
        && forall|x: int| 0 <= x < dumps.len() ==> #[trigger] print(js[x]) == dumps[x] && decode_crate(js[x], ds[x].m) && decode_e9(js[x], ds[x].e)
}

/// What the report claims of the run's dumps `ds`: they are the manifest's members' (`ws_ok`); the report is lines,
/// each `line9_ok` over all of them; and when `all` is true E9 holds for every codegenned instance and static of every
/// dump (`e9_complete`).
pub open spec fn e9_holds(ds: Seq<Dump9>, man: Seq<u8>, out: Seq<u8>, all: bool) -> bool {
    ws_ok(ds, man) && (all ==> e9_complete(ds))
        && exists|lines: Seq<Seq<u8>>| out == lines.flatten() && forall|k: int| 0 <= k < lines.len() ==> line9_ok(ds, #[trigger] lines[k])
}

/// **The E9 report is sound.** Each dump is `print(j)` of exactly one JSON value `j` (up to views), and a decoding of
/// the dumps exists for which the report's claims hold (`e9_holds`); and they hold for **every** decoding of the dumps
/// (`decodes`: every JSON value printing each dump, every MIR crate and E9 record it decodes to), since decoding is
/// functional up to E9's views (`e9_view`) and E9's spec agrees on equal views (`e9_cong_run::lemma_e9_congruent`).
pub open spec fn e9_report_sound(dumps: Seq<Seq<u8>>, man: Seq<u8>, out: Seq<u8>, all: bool) -> bool {
    &&& exists|js: Seq<Json>, ds: Seq<Dump9>, lines: Seq<Seq<u8>>|
        js.len() == dumps.len() && ds.len() == dumps.len()
        && (forall|x: int| 0 <= x < dumps.len() ==> #[trigger] print(js[x]) == dumps[x]
            && (forall|j2: Json| #[trigger] print(j2) == dumps[x] ==> jeq(j2, js[x]))
            && decode_crate(js[x], ds[x].m) && decode_e9(js[x], ds[x].e))
        && ws_ok(ds, man) && (all ==> e9_complete(ds))
        && out == lines.flatten() && forall|k: int| 0 <= k < lines.len() ==> line9_ok(ds, #[trigger] lines[k])
    &&& forall|js: Seq<Json>, ds: Seq<Dump9>| #[trigger] decodes(dumps, js, ds) ==> e9_holds(ds, man, out, all)
}

} // verus!
