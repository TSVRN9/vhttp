//! E9's source lex (Task 16, FD-6; review round 2, C-2 and I-1): what the dumper's lex of a member crate's own source
//! files (`E9Rec::lex`) must show for the shipped build and Verus's run of that crate to agree on every `cfg`.
//!
//! - No identifier names Verus's own cfgs (`verus_keep_ghost*`, `verus_verify*`) anywhere in a member's source:
//!   Verus's run sets them, the shipped build does not (tokens `verus!` generates are not in a source file). The one
//!   exception is exactly `verus_keep_ghost`, also a `key_ok` key: the shipped build is Verus's Erase-mode compile,
//!   which sets it as Verus's run does, so its value is equal in both (crypto's
//!   `#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]` needs it: the feature cannot go in rustflags, where
//!   it collides with Verus's own compile). `verus_keep_ghost_body` and every other such name stay refused.
//! - Every `cfg(..)`, `cfg!(..)` and `cfg_attr(..)` predicate in a member's source names only keys whose value is the
//!   same in both runs (`key_ok`): `test` (neither run is a test build), `verus_keep_ghost` (above),
//!   `target_*` (one host target;
//!   `target_feature` is not, since `-C target-feature`/`target-cpu` flags may differ), `ct_negative`, a `--cfg` that
//!   only the CT negative control passes (scripts/ct-check.sh's fixture build), never the shipped build or Verus's run,
//!   and `feature`: not equal by construction, but `e9_feat::feats_ok`, a conjunct of
//!   `ws_ok`, checks that each member's shipped compile passes exactly the feature values of every one of its
//!   Verus-configuration compiles, and no dev-only feature.
//!   Everything else is refused: `debug_assertions` (Verus runs a dev profile, the shipped build is `--release`),
//!   every other `--cfg` key, a macro variable (`cfg!($p)`), and any text the allow-list grammar does not
//!   read (`pred_ok`). `cfg_select!` is refused (no member uses it; its arms are not a single predicate).
//! - A `cfg!`/`cfg_select!` expansion in a body (found by the macro's definition, whatever name invoked it) sits at a
//!   lexed `cfg !` (`lexed_at`), so an alias (`use core::cfg as kfg`) or a macro written elsewhere cannot hide one.
//! The cfg attribute itself cannot be renamed (rustc: "`kfg` is imported here, but it is a function-like macro").
#[allow(unused_imports)]
use crate::e9_rec::*;
#[cfg(verus_keep_ghost)]
use crate::e9::ends;
#[cfg(verus_keep_ghost)]
use crate::e9_view::site_v;
#[cfg(verus_keep_ghost)]
use crate::policy::starts;
use vstd::prelude::*;

verus! {

pub open spec fn strip_r(t: Seq<u8>) -> Seq<u8> { if starts(t, b"r#"@) { t.subrange(2, t.len() as int) } else { t } }

pub open spec fn id_byte(c: u8) -> bool { (48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95 }

pub open spec fn id_start(c: u8) -> bool { (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95 }

/// Whitespace, `(`, `)`, `,`, `=`.
pub open spec fn sep_byte(c: u8) -> bool { c == 32 || c == 9 || c == 10 || c == 13 || c == 40 || c == 41 || c == 44 || c == 61 }

/// A cfg key whose value is the same in the shipped build and in Verus's run (see the module doc), or a combinator.
pub open spec fn key_ok(k: Seq<u8>) -> bool {
    k == b"all"@ || k == b"any"@ || k == b"not"@ || k == b"test"@ || k == b"ct_negative"@ || k == b"verus_keep_ghost"@
        || k == b"feature"@ || target_key(k)
}

/// rustc's builtin target cfg names whose value the target fixes (rustc_session's `default_configuration`):
/// `target_feature` is not one (`-C target-feature`/`target-cpu` may differ), nor `target_has_reliable_*`.
pub open spec fn target_key(k: Seq<u8>) -> bool {
    k == b"target_abi"@ || k == b"target_arch"@ || k == b"target_endian"@ || k == b"target_env"@ || k == b"target_family"@
        || k == b"target_has_atomic"@ || k == b"target_has_atomic_equal_alignment"@ || k == b"target_has_atomic_load_store"@
        || k == b"target_os"@ || k == b"target_pointer_width"@ || k == b"target_thread_local"@ || k == b"target_vendor"@
}

/// The predicate text from byte `i` on, in state `st` (0 between tokens, 1 in an identifier that began at `a`, 2 in a
/// string literal): identifiers are `key_ok`, strings hold no `\`, and nothing else but `sep_byte`s occurs.
pub open spec fn pf(s: Seq<u8>, i: nat, a: nat, st: u8) -> bool
    decreases s.len() - i,
{
    if i >= s.len() {
        st == 0 || (st == 1 && a <= s.len() && key_ok(s.subrange(a as int, s.len() as int)))
    } else {
        let c = s[i as int];
        if st == 2 {
            if c == 34 { pf(s, i + 1, 0, 0) } else if c == 92 { false } else { pf(s, i + 1, 0, 2) }
        } else if st == 1 && id_byte(c) {
            pf(s, i + 1, a, 1)
        } else if st == 1 && !(a <= i && key_ok(s.subrange(a as int, i as int))) {
            false
        } else if sep_byte(c) {
            pf(s, i + 1, 0, 0)
        } else if c == 34 {
            pf(s, i + 1, 0, 2)
        } else if id_start(c) {
            pf(s, i + 1, i, 1)
        } else {
            false
        }
    }
}

pub open spec fn pred_ok(s: Seq<u8>) -> bool { pf(s, 0, 0, 0) }

/// The end of `cfg_attr`'s predicate: the first `,` at bracket depth 0 outside a string, from byte `i` on.
pub open spec fn fa(s: Seq<u8>, i: nat, d: nat, instr: bool) -> nat
    decreases s.len() - i,
{
    if i >= s.len() { s.len() } else {
        let c = s[i as int];
        if instr { fa(s, i + 1, d, c != 34) }
        else if c == 34 { fa(s, i + 1, d, true) }
        else if c == 40 || c == 91 || c == 123 { fa(s, i + 1, d + 1, false) }
        else if c == 41 || c == 93 || c == 125 { fa(s, i + 1, if d > 0 { (d - 1) as nat } else { 0 }, false) }
        else if c == 44 && d == 0 { i }
        else { fa(s, i + 1, d, false) }
    }
}

pub open spec fn is_cfg_name(id: Seq<u8>) -> bool { id == b"cfg"@ || id == b"cfg_attr"@ || id == b"cfg_select"@ }

/// One lex row E9 accepts (see the module doc). A cfg-family identifier followed by a macro variable (`#[cfg $p]`,
/// `#[cfg_attr $p]`, with `$p:tt = (..)`) is refused (review round 4, C4-1): the predicate comes from the invocation as a
/// group no `cfg (` row reads. `(` is the only delimiter that takes effect after `cfg`/`cfg_attr`: rustc 1.98.1 rejects
/// `#[cfg[test]]`, `#[cfg{test}]` ("wrong meta list delimiters"), `#[cfg_attr[test, inline]]`, `#[cfg_attr{..}]`
/// ("wrong `cfg_attr` delimiters"), and `macro_rules! m { ($p:tt) => { #[cfg $p] pub fn f() {} }; } m!([test]);`
/// likewise (probe: `rustc --edition 2021 c.rs`, kept in the Task 16 report), so a `cfg` before `[` or `{` (an index
/// `cfg[i]`, as tls's) is no predicate; `cfg!`/`cfg_select!` are read through their `!` whatever the delimiter.
pub open spec fn lex_row_ok(l: LexRow) -> bool {
    let id = strip_r(l.ident@);
    if l.ident@ == b"#[$"@ {
        pass_through(l)
    } else if (starts(id, b"verus_keep_ghost"@) && id != b"verus_keep_ghost"@) || starts(id, b"verus_verify"@) {
        false
    } else if is_cfg_name(id) && l.next@ == b"$"@ {
        false
    } else if is_cfg_name(id) && (l.next@ == b"("@ || l.next@ == b"!"@) {
        match l.group {
            Some(g) => if id == b"cfg"@ { pred_ok(g@) }
                else if id == b"cfg_attr"@ { fa(g@, 0, 0, false) <= g@.len() && pred_ok(g@.subrange(0, fa(g@, 0, 0, false) as int)) }
                else { false },
            None => false,
        }
    } else {
        true
    }
}

/// An attribute whose meta starts with a macro variable is exactly `#[$x]` / `#![$x]` (or a matcher's `#[$x:spec]`), a
/// whole-meta pass-through, whose
/// tokens come from the invocation, where every `cfg (` predicate is lexed): `#[$m($p)]` with `m = cfg` would build a
/// cfg predicate no text holds.
pub open spec fn pass_through(l: LexRow) -> bool {
    match l.group {
        Some(g) => l.next@.len() > 0 && id_start(l.next@[0]) && g@.len() >= l.next@.len() + 1
            && g@.subrange(0, (l.next@.len() + 1) as int) == seq![36u8] + l.next@ && frag_tail(g@.subrange((l.next@.len() + 1) as int, g@.len() as int)),
        None => false,
    }
}

/// What may follow `$x` in such a group: nothing, or a matcher's fragment specifier `:spec` (`$(#[$a:meta])*` on the
/// pattern side, which builds no attribute).
pub open spec fn frag_tail(r: Seq<u8>) -> bool {
    r.len() == 0 || (r.len() >= 2 && r[0] == 58u8 && forall|i: int| 1 <= i < r.len() ==> id_byte(#[trigger] r[i]))
}

/// Every lex row of the dump is `lex_row_ok`.
pub open spec fn lex_ok(e: E9Rec) -> bool { forall|i: int| 0 <= i < e.lex@.len() ==> lex_row_ok(#[trigger] e.lex@[i]) }

/// Position `s` holds a lexed `cfg !` or `cfg_select !`.
pub open spec fn lexed_at(e: E9Rec, s: Site) -> bool {
    exists|i: int| 0 <= i < e.lex@.len() && (#[trigger] e.lex@[i]).file@ == s.file@ && e.lex@[i].off == s.off
        && (strip_r(e.lex@[i].ident@) == b"cfg"@ || strip_r(e.lex@[i].ident@) == b"cfg_select"@) && e.lex@[i].next@ == b"!"@
}

// ------------------------------------------------------------------ the expansions (controller ruling, round 4)

/// The rustc builtin macros E9 accepts (by the last segment of the def path rustc prints): ones whose output depends only
/// on their input tokens and the source (derives, `format_args`, `assert`, `panic`, `concat`, `stringify`, the
/// position macros; `file!()` gives the path rustc was handed for the file, workspace-relative for a member, so it is
/// equal in both runs when both compile from the workspace root, as cargo does), and `cfg`/`cfg_select` (whose
/// expansions `cfg_site_ok` ties to a lexed `cfg !`). Refused: every
/// other builtin, among them `env!`, `option_env!`, `include!`/`include_str!`/`include_bytes!` (inputs outside the
/// lexed text) and the cfg-family attribute macros `cfg_accessible`, `cfg_eval`. Every compile-time cfg form other than
/// `cfg`, `cfg_attr` and `cfg_select` is such a builtin macro (`cfg_trace`/`cfg_attr_trace` are rustc's own markers,
/// not writable in member code), so its use is an expansion row this list refuses; `cfg`/`cfg_attr` predicates are
/// read where written (`lex_row_ok`), `cfg!`/`cfg_select!` expansions must sit at a lexed `cfg !` (`cfg_site_ok`), and
/// `pass_through` closes the one route that builds an attribute from macro variables.
pub open spec fn builtin_ok(p: Seq<u8>) -> bool {
    ends(p, b"::assert"@) || ends(p, b"::cfg"@) || ends(p, b"::cfg_select"@) || ends(p, b"::derive"@)
        || ends(p, b"::Clone"@) || ends(p, b"::Copy"@) || ends(p, b"::PartialEq"@) || ends(p, b"::Eq"@)
        || ends(p, b"::PartialOrd"@) || ends(p, b"::Ord"@) || ends(p, b"::Hash"@) || ends(p, b"::Default"@)
        || ends(p, b"::Debug"@) || ends(p, b"::format_args"@) || ends(p, b"::format_args_nl"@)
        || ends(p, b"::unreachable"@) || ends(p, b"::panic"@) || ends(p, b"::concat"@) || ends(p, b"::stringify"@)
        || ends(p, b"::line"@) || ends(p, b"::column"@) || ends(p, b"::file"@) || ends(p, b"::module_path"@)
        || ends(p, b"::compile_error"@)
}

/// Another crate's macro of `DefPathHash` `h` some expansion used is a `MacroDef` (not builtin) with its body in the
/// dump (whose text the dumper lexed into `lex`, `lex_ok` judging it like a source file), or a `builtin_ok` builtin.
pub open spec fn macro_ok(e: E9Rec, h: Seq<u8>) -> bool {
    exists|q: int| 0 <= q < e.macros@.len() && (#[trigger] e.macros@[q]).hash@ == h
        && ((e.macros@[q].builtin && builtin_ok(e.macros@[q].path@))
            || (!e.macros@[q].builtin && e.macros@[q].loaded@ == b"MacroDef"@ && e.macros@[q].body is Some))
}

/// An expansion of core's `cfg!`/`cfg_select!` (review round 3, C3-1).
pub open spec fn core_cfg(x: ExpnRow) -> bool {
    match (x.krate, x.mac) { (Some(k), Some(p)) => k@ == b"core"@ && (ends(p@, b"::cfg"@) || ends(p@, b"::cfg_select"@)), _ => false }
}

/// The expansion's call site is a `verus!` invocation's: a `cfg!` that `verus!` wrote (it carries the invocation's span,
/// and its parent is the crate root, the proc macro's output being expanded at the root's level).
pub open spec fn verus_gen(e: E9Rec, x: ExpnRow) -> bool {
    x.site is Some && exists|j: int| 0 <= j < e.expns@.len() && site_v((#[trigger] e.expns@[j]).site) == site_v(x.site)
        && match e.expns@[j].krate { Some(k) => k@ == b"verus_builtin_macros"@, None => false }
}

/// Crate-wide, every `cfg!`/`cfg_select!` expansion sits at a lexed `cfg !` (an alias `kfg!`, or `$m!($p)` with
/// `m = cfg`, does not), unless `verus!` wrote it.
pub open spec fn cfg_site_ok(e: E9Rec, x: ExpnRow) -> bool {
    core_cfg(x) ==> (verus_gen(e, x) || match x.site { Some(s) => lexed_at(e, s), None => false })
}

/// A local expansion of crate `name`'s compilation E9 accepts: one without a macro def (a compiler pass, a desugaring,
/// a registered tool attribute), of a macro of `name` itself (its source is lexed) or of `verus_builtin_macros`
/// (Verus), or `macro_ok` (joined by `DefPathHash`); and `cfg_site_ok`. Any other macro (a proc macro, bang, attribute
/// or derive, of another crate) is refused: what it writes into the crate is in no text E9 reads.
pub open spec fn expn_ok(e: E9Rec, name: Seq<u8>, x: ExpnRow) -> bool {
    cfg_site_ok(e, x) && match x.mac {
        None => true,
        Some(p) => match x.krate {
            Some(k) => k@ == name || k@ == b"verus_builtin_macros"@ || match x.mhash { Some(h) => macro_ok(e, h@), None => false },
            None => false,
        },
    }
}

/// Every local expansion of the dump is `expn_ok`. The table is every expansion of the compilation, wherever it came
/// from (a nested expansion, one whose whole output a false cfg removed).
pub open spec fn expns_ok(e: E9Rec, name: Seq<u8>) -> bool { forall|i: int| 0 <= i < e.expns@.len() ==> expn_ok(e, name, #[trigger] e.expns@[i]) }

// ------------------------------------------------------------------ the compiler's arguments (review round 3, I3-1)

/// A `--cfg` argument's value at position `i`: `--cfg <v>` or `--cfg=<v>`.
pub open spec fn cfg_arg(a: Seq<Seq<u8>>, i: int) -> Option<Seq<u8>> {
    if a[i] == b"--cfg"@ && i + 1 < a.len() { Some(a[i + 1]) }
    else if starts(a[i], b"--cfg="@) { Some(a[i].subrange(6, a[i].len() as int)) }
    else { None }
}

/// The key of a `--cfg` value: up to its first `=`.
pub open spec fn key_from(v: Seq<u8>, i: nat) -> Seq<u8>
    decreases v.len() - i,
{
    if i >= v.len() { v } else if v[i as int] == 61u8 { v.subrange(0, i as int) } else { key_from(v, i + 1) }
}

/// The compile is no test build, reads no `@file` of further arguments (rustc expands it after the dumper records the
/// arguments: review round 4, I4-1), sets no allow-listed key by `--cfg` (`key_ok` claims those keys equal in both runs
/// by construction: one set by hand would differ; `verus_keep_ghost` excepted, which the Erase-mode compile sets as
/// Verus's run does, and `feature`, which cargo sets and `e9_feat::feats_ok` compares with Verus's runs), and, when the crate's lex names `verus_keep_ghost`, does set it (so that premise is checked).
pub open spec fn args_ok(e: E9Rec) -> bool {
    let a = e.args@.map_values(|x: Vec<u8>| x@);
    &&& forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) != b"--test"@ && !starts(a[i], b"@"@)
    &&& forall|i: int| 0 <= i < a.len() ==> match #[trigger] cfg_arg(a, i) {
        Some(v) => !(key_ok(key_from(v, 0)) && key_from(v, 0) != b"verus_keep_ghost"@ && key_from(v, 0) != b"feature"@),
        None => true,
    }
    &&& (exists|i: int| 0 <= i < e.lex@.len() && strip_r((#[trigger] e.lex@[i]).ident@) == b"verus_keep_ghost"@) ==>
        exists|i: int| 0 <= i < a.len() && #[trigger] cfg_arg(a, i) == Some(b"verus_keep_ghost"@)
}

// ------------------------------------------------------------------ the checks

fn x_ends(p: &Vec<u8>, t: &[u8]) -> (r: bool)
    ensures r == ends(p@, t@),
{
    if t.len() > p.len() { return false; }
    let o = p.len() - t.len();
    let mut q: usize = 0;
    while q < t.len()
        invariant q <= t@.len(), o + t@.len() == p@.len(), p@.len() == p.len(), t@.len() == t.len(), forall|z: int| 0 <= z < q ==> p@[o + z] == t@[z],
        decreases t.len() - q,
    {
        if p[o + q] != t[q] {
            proof { assert(p@.subrange(o as int, p@.len() as int)[q as int] != t@[q as int]); }
            return false;
        }
        q += 1;
    }
    proof { assert(p@.subrange(o as int, p@.len() as int) =~= t@); }
    true
}

fn x_builtin_ok(p: &Vec<u8>) -> (r: bool)
    ensures r == builtin_ok(p@),
{
    x_ends(p, b"::assert") || x_ends(p, b"::cfg") || x_ends(p, b"::cfg_select") || x_ends(p, b"::derive")
        || x_ends(p, b"::Clone") || x_ends(p, b"::Copy") || x_ends(p, b"::PartialEq") || x_ends(p, b"::Eq")
        || x_ends(p, b"::PartialOrd") || x_ends(p, b"::Ord") || x_ends(p, b"::Hash") || x_ends(p, b"::Default")
        || x_ends(p, b"::Debug") || x_ends(p, b"::format_args") || x_ends(p, b"::format_args_nl")
        || x_ends(p, b"::unreachable") || x_ends(p, b"::panic") || x_ends(p, b"::concat") || x_ends(p, b"::stringify")
        || x_ends(p, b"::line") || x_ends(p, b"::column") || x_ends(p, b"::file") || x_ends(p, b"::module_path")
        || x_ends(p, b"::compile_error")
}

pub fn x_builtin_ok_pub(p: &Vec<u8>) -> (r: bool)
    ensures r == builtin_ok(p@),
{
    x_builtin_ok(p)
}

fn x_macro_ok(e: &E9Rec, h: &Vec<u8>) -> (r: bool)
    ensures r ==> macro_ok(*e, h@),
{
    let mut q: usize = 0;
    while q < e.macros.len()
        invariant q <= e.macros@.len(),
        decreases e.macros.len() - q,
    {
        let m = &e.macros[q];
        if crate::json::bytes_eq(m.hash.as_slice(), h.as_slice())
            && ((m.builtin && x_builtin_ok(&m.path))
                || (!m.builtin && crate::json::bytes_eq(m.loaded.as_slice(), b"MacroDef") && m.body.is_some())) {
            proof { assert(e.macros@[q as int] == *m); }
            return true;
        }
        q += 1;
    }
    false
}

fn x_site_eq(a: &Option<Site>, b: &Option<Site>) -> (r: bool)
    ensures r == (site_v(*a) == site_v(*b)),
{
    match (a, b) {
        (Some(x), Some(y)) => crate::json::bytes_eq(x.file.as_slice(), y.file.as_slice()) && x.off == y.off,
        (None, None) => true,
        _ => false,
    }
}

pub fn x_cfg_site_ok(e: &E9Rec, x: &ExpnRow) -> (r: bool)
    ensures r ==> cfg_site_ok(*e, *x),
{
    let core = match (&x.krate, &x.mac) {
        (Some(k), Some(p)) => crate::json::bytes_eq(k.as_slice(), b"core") && (x_ends(p, b"::cfg") || x_ends(p, b"::cfg_select")),
        _ => false,
    };
    if !core { return true; }
    if x.site.is_some() {
        let mut j: usize = 0;
        while j < e.expns.len()
            invariant j <= e.expns@.len(), x.site is Some,
            decreases e.expns.len() - j,
        {
            if let Some(k) = &e.expns[j].krate {
                if crate::json::bytes_eq(k.as_slice(), b"verus_builtin_macros") && x_site_eq(&e.expns[j].site, &x.site) {
                    proof {
                        assert(site_v(e.expns@[j as int].site) == site_v(x.site));
                        assert(match e.expns@[j as int].krate { Some(k) => k@ == b"verus_builtin_macros"@, None => false });
                        let jj = j as int;
                        assert(x.site is Some);
                        assert(0 <= jj < e.expns@.len() && site_v(e.expns@[jj].site) == site_v(x.site)
                            && match e.expns@[jj].krate { Some(k) => k@ == b"verus_builtin_macros"@, None => false });
                        assert(verus_gen(*e, *x));
                    }
                    return true;
                }
            }
            j += 1;
        }
    }
    match &x.site { Some(s) => x_lexed_at(e, s), None => false }
}

pub fn x_expn_ok(e: &E9Rec, name: &Vec<u8>, x: &ExpnRow) -> (r: bool)
    ensures r ==> expn_ok(*e, name@, *x),
{
    x_cfg_site_ok(e, x) && match &x.mac {
        None => true,
        Some(_) => match &x.krate {
            Some(k) => crate::json::bytes_eq(k.as_slice(), name.as_slice()) || crate::json::bytes_eq(k.as_slice(), b"verus_builtin_macros")
                || match &x.mhash { Some(h) => x_macro_ok(e, h), None => false },
            None => false,
        },
    }
}

fn x_key_from(v: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == key_from(v@, 0),
{
    let mut i: usize = 0;
    while i < v.len() && v[i] != 61u8
        invariant i <= v@.len(), key_from(v@, 0) == key_from(v@, i as nat),
        decreases v.len() - i,
    {
        i += 1;
    }
    if i < v.len() { x_sub(v, 0, i) } else { let mut r: Vec<u8> = Vec::new(); crate::text::put(&mut r, v.as_slice()); proof { assert(r@ =~= v@); } r }
}

pub fn x_key_from_pub(v: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == key_from(v@, 0),
{
    x_key_from(v)
}

/// `args_ok`.
pub fn x_args_ok(e: &E9Rec) -> (r: bool)
    ensures r ==> args_ok(*e),
{
    let ghost a = e.args@.map_values(|x: Vec<u8>| x@);
    let n = e.args.len();
    let mut set = false;
    let mut i: usize = 0;
    while i < n
        invariant n == e.args@.len(), a == e.args@.map_values(|x: Vec<u8>| x@), i <= n,
            forall|z: int| 0 <= z < i ==> (#[trigger] a[z]) != b"--test"@ && !starts(a[z], b"@"@),
            forall|z: int| 0 <= z < i ==> match #[trigger] cfg_arg(a, z) {
                Some(v) => !(key_ok(key_from(v, 0)) && key_from(v, 0) != b"verus_keep_ghost"@ && key_from(v, 0) != b"feature"@),
                None => true,
            },
            set ==> exists|z: int| 0 <= z < a.len() && #[trigger] cfg_arg(a, z) == Some(b"verus_keep_ghost"@),
        decreases n - i,
    {
        proof { assert(a[i as int] == e.args@[i as int]@); }
        let s = &e.args[i];
        if crate::json::bytes_eq(s.as_slice(), b"--test") || crate::policy::starts_pub(s, b"@") { return false; }
        let v: Option<Vec<u8>> = if crate::json::bytes_eq(s.as_slice(), b"--cfg") && i + 1 < n {
            proof { assert(a[i + 1] == e.args@[i + 1]@); }
            let mut w: Vec<u8> = Vec::new(); crate::text::put(&mut w, e.args[i + 1].as_slice()); proof { assert(w@ =~= a[i + 1]); } Some(w)
        } else if crate::policy::starts_pub(s, b"--cfg=") { Some(x_sub(s, 6, s.len())) } else { None };
        proof { assert(match v { Some(w) => cfg_arg(a, i as int) == Some(w@), None => cfg_arg(a, i as int) is None }); }
        if let Some(w) = &v {
            let k = x_key_from(w);
            if x_key_ok(&k) && !crate::json::bytes_eq(k.as_slice(), b"verus_keep_ghost") && !crate::json::bytes_eq(k.as_slice(), b"feature") { return false; }
            if crate::json::bytes_eq(w.as_slice(), b"verus_keep_ghost") {
                proof { assert(cfg_arg(a, i as int) == Some(b"verus_keep_ghost"@)); }
                set = true;
            }
        }
        i += 1;
    }
    if set { return true; }
    let mut q: usize = 0;
    while q < e.lex.len()
        invariant q <= e.lex@.len(), forall|z: int| 0 <= z < q ==> strip_r((#[trigger] e.lex@[z]).ident@) != b"verus_keep_ghost"@,
        decreases e.lex.len() - q,
    {
        let id = x_strip_r(&e.lex[q].ident);
        if crate::json::bytes_eq(id.as_slice(), b"verus_keep_ghost") { return false; }
        q += 1;
    }
    true
}

/// `expns_ok`, or the first expansion that is not `expn_ok`'s index.
pub fn x_expns_ok(e: &E9Rec, name: &Vec<u8>) -> (r: Result<(), usize>)
    ensures r is Ok ==> expns_ok(*e, name@), r matches Err(q) ==> q < e.expns@.len(),
{
    let mut q: usize = 0;
    while q < e.expns.len()
        invariant q <= e.expns@.len(), forall|i: int| 0 <= i < q ==> expn_ok(*e, name@, #[trigger] e.expns@[i]),
        decreases e.expns.len() - q,
    {
        if !x_expn_ok(e, name, &e.expns[q]) { return Err(q); }
        q += 1;
    }
    Ok(())
}

fn x_strip_r(t: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == strip_r(t@),
{
    if crate::policy::starts_pub(t, b"r#") {
        let mut r: Vec<u8> = Vec::new();
        let mut q: usize = 2;
        while q < t.len()
            invariant 2 <= q <= t@.len(), r@ == t@.subrange(2, q as int),
            decreases t.len() - q,
        {
            r.push(t[q]);
            q += 1;
            proof { assert(r@ =~= t@.subrange(2, q as int)); }
        }
        r
    } else {
        let mut r: Vec<u8> = Vec::new();
        crate::text::put(&mut r, t.as_slice());
        proof { assert(r@ =~= t@); }
        r
    }
}

fn x_sub(s: &Vec<u8>, a: usize, b: usize) -> (r: Vec<u8>)
    requires a <= b <= s@.len(),
    ensures r@ == s@.subrange(a as int, b as int),
{
    let mut r: Vec<u8> = Vec::new();
    let mut q = a;
    while q < b
        invariant a <= q <= b, b <= s@.len(), r@ == s@.subrange(a as int, q as int),
        decreases b - q,
    {
        r.push(s[q]);
        q += 1;
        proof { assert(r@ =~= s@.subrange(a as int, q as int)); }
    }
    r
}

pub fn x_sub_pub(s: &Vec<u8>, a: usize, b: usize) -> (r: Vec<u8>)
    requires a <= b <= s@.len(),
    ensures r@ == s@.subrange(a as int, b as int),
{
    x_sub(s, a, b)
}

fn x_target_key(k: &Vec<u8>) -> (r: bool)
    ensures r == target_key(k@),
{
    let s = k.as_slice();
    crate::json::bytes_eq(s, b"target_abi") || crate::json::bytes_eq(s, b"target_arch") || crate::json::bytes_eq(s, b"target_endian")
        || crate::json::bytes_eq(s, b"target_env") || crate::json::bytes_eq(s, b"target_family")
        || crate::json::bytes_eq(s, b"target_has_atomic") || crate::json::bytes_eq(s, b"target_has_atomic_equal_alignment")
        || crate::json::bytes_eq(s, b"target_has_atomic_load_store") || crate::json::bytes_eq(s, b"target_os")
        || crate::json::bytes_eq(s, b"target_pointer_width") || crate::json::bytes_eq(s, b"target_thread_local")
        || crate::json::bytes_eq(s, b"target_vendor")
}

fn x_key_ok(k: &Vec<u8>) -> (r: bool)
    ensures r == key_ok(k@),
{
    let s = k.as_slice();
    crate::json::bytes_eq(s, b"all") || crate::json::bytes_eq(s, b"any") || crate::json::bytes_eq(s, b"not")
        || crate::json::bytes_eq(s, b"test") || crate::json::bytes_eq(s, b"ct_negative") || crate::json::bytes_eq(s, b"verus_keep_ghost")
        || crate::json::bytes_eq(s, b"feature") || x_target_key(k)
}

pub fn x_pred_ok(s: &Vec<u8>) -> (r: bool)
    ensures r == pred_ok(s@),
{
    let (mut i, mut a, mut st): (usize, usize, u8) = (0, 0, 0);
    while i < s.len()
        invariant i <= s@.len(), a <= i, st <= 2, pred_ok(s@) == pf(s@, i as nat, a as nat, st),
        decreases s.len() - i,
    {
        let c = s[i];
        if st == 2 {
            if c == 34 { st = 0; a = 0; } else if c == 92 { return false; } else { a = 0; }
        } else if st == 1 && ((48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95) {
        } else {
            if st == 1 && !x_key_ok(&x_sub(s, a, i)) { return false; }
            if c == 32 || c == 9 || c == 10 || c == 13 || c == 40 || c == 41 || c == 44 || c == 61 { st = 0; a = 0; }
            else if c == 34 { st = 2; a = 0; }
            else if (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95 { st = 1; a = i; }
            else { return false; }
        }
        i += 1;
    }
    if st == 1 { x_key_ok(&x_sub(s, a, s.len())) } else { st == 0 }
}

fn x_fa(s: &Vec<u8>) -> (r: usize)
    ensures r == fa(s@, 0, 0, false), r <= s@.len(),
{
    let (mut i, mut d, mut instr): (usize, usize, bool) = (0, 0, false);
    proof { lemma_fa_le(s@, 0, 0, false); }
    while i < s.len()
        invariant i <= s@.len(), d <= i, fa(s@, 0, 0, false) == fa(s@, i as nat, d as nat, instr),
        decreases s.len() - i,
    {
        proof { lemma_fa_le(s@, i as nat, d as nat, instr); }
        let c = s[i];
        if instr { instr = c != 34; }
        else if c == 34 { instr = true; }
        else if c == 40 || c == 91 || c == 123 { d = d + 1; }
        else if c == 41 || c == 93 || c == 125 { if d > 0 { d = d - 1; } }
        else if c == 44 && d == 0 { return i; }
        i += 1;
    }
    s.len()
}

proof fn lemma_fa_le(s: Seq<u8>, i: nat, d: nat, instr: bool)
    ensures fa(s, i, d, instr) <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() {
        let c = s[i as int];
        lemma_fa_le(s, i + 1, d, c != 34);
        lemma_fa_le(s, i + 1, d, true);
        lemma_fa_le(s, i + 1, d + 1, false);
        lemma_fa_le(s, i + 1, if d > 0 { (d - 1) as nat } else { 0 }, false);
        lemma_fa_le(s, i + 1, d, false);
    }
}

fn x_frag_tail(g: &Vec<u8>, a: usize) -> (r: bool)
    requires a <= g@.len(),
    ensures r == frag_tail(g@.subrange(a as int, g@.len() as int)),
{
    let ghost t = g@.subrange(a as int, g@.len() as int);
    if a == g.len() { return true; }
    if g.len() - a < 2 || g[a] != 58u8 { return false; }
    let mut i = a + 1;
    while i < g.len()
        invariant a + 1 <= i <= g@.len(), t == g@.subrange(a as int, g@.len() as int), forall|z: int| 1 <= z < i - a ==> id_byte(#[trigger] t[z]),
        decreases g.len() - i,
    {
        let c = g[i];
        if !((48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95) {
            proof { assert(t[i - a] == c); }
            return false;
        }
        i += 1;
    }
    true
}

fn x_pass_through(l: &LexRow) -> (r: bool)
    ensures r == pass_through(*l),
{
    match &l.group {
        Some(g) => {
            let n = &l.next;
            if n.len() == 0 || !((65 <= n[0] && n[0] <= 90) || (97 <= n[0] && n[0] <= 122) || n[0] == 95) { return false; }
            if g.len() == 0 || g.len() - 1 < n.len() { return false; }
            let h = x_sub(g, 0, n.len() + 1);
            let mut p: Vec<u8> = Vec::new();
            p.push(36u8);
            crate::text::put(&mut p, n.as_slice());
            proof { assert(p@ =~= seq![36u8] + n@); }
            if !crate::json::bytes_eq(h.as_slice(), p.as_slice()) { return false; }
            x_frag_tail(g, n.len() + 1)
        },
        None => false,
    }
}

pub fn x_lex_row_ok(l: &LexRow) -> (r: bool)
    ensures r == lex_row_ok(*l),
{
    if crate::json::bytes_eq(l.ident.as_slice(), b"#[$") { return x_pass_through(l); }
    let id = x_strip_r(&l.ident);
    if (crate::policy::starts_pub(&id, b"verus_keep_ghost") && !crate::json::bytes_eq(id.as_slice(), b"verus_keep_ghost"))
        || crate::policy::starts_pub(&id, b"verus_verify") { return false; }
    let s = id.as_slice();
    let cfg = crate::json::bytes_eq(s, b"cfg");
    let attr = crate::json::bytes_eq(s, b"cfg_attr");
    let named = cfg || attr || crate::json::bytes_eq(s, b"cfg_select");
    if named && crate::json::bytes_eq(l.next.as_slice(), b"$") { return false; }
    if !(named && (crate::json::bytes_eq(l.next.as_slice(), b"(") || crate::json::bytes_eq(l.next.as_slice(), b"!"))) { return true; }
    match &l.group {
        Some(g) => if cfg { x_pred_ok(g) } else if attr { let k = x_fa(g); x_pred_ok(&x_sub(g, 0, k)) } else { false },
        None => false,
    }
}

/// The index of the first lex row that is not `lex_row_ok`, or `None` when `lex_ok`.
pub fn x_lex_bad(e: &E9Rec, from: usize) -> (r: Option<usize>)
    requires from <= e.lex@.len(), forall|i: int| 0 <= i < from ==> lex_row_ok(#[trigger] e.lex@[i]),
    ensures match r { Some(q) => from <= q < e.lex@.len() && !lex_row_ok(e.lex@[q as int]), None => lex_ok(*e) },
{
    let mut q = from;
    while q < e.lex.len()
        invariant from <= q <= e.lex@.len(), forall|i: int| 0 <= i < q ==> lex_row_ok(#[trigger] e.lex@[i]),
        decreases e.lex.len() - q,
    {
        if !x_lex_row_ok(&e.lex[q]) { return Some(q); }
        q += 1;
    }
    None
}

pub fn x_lexed_at(e: &E9Rec, s: &Site) -> (r: bool)
    ensures r ==> lexed_at(*e, *s),
{
    let mut q: usize = 0;
    while q < e.lex.len()
        invariant q <= e.lex@.len(),
        decreases e.lex.len() - q,
    {
        let l = &e.lex[q];
        if crate::json::bytes_eq(l.file.as_slice(), s.file.as_slice()) && l.off == s.off && crate::json::bytes_eq(l.next.as_slice(), b"!") {
            let id = x_strip_r(&l.ident);
            if crate::json::bytes_eq(id.as_slice(), b"cfg") || crate::json::bytes_eq(id.as_slice(), b"cfg_select") {
                proof { assert(e.lex@[q as int] == *l); }
                return true;
            }
        }
        q += 1;
    }
    false
}

} // verus!
