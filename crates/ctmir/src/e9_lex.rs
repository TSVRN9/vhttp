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
//!   same in both runs by construction (`key_ok`): `test` (neither run is a test build), `verus_keep_ghost` (above),
//!   `target_*` (one host target;
//!   `target_feature` is not, since `-C target-feature`/`target-cpu` flags may differ), and `ct_negative`, a `--cfg` that
//!   only the CT negative control passes (scripts/ct-check.sh's fixture build), never the shipped build or Verus's run.
//!   Everything else is refused: `debug_assertions` (Verus runs a dev profile, the shipped build is `--release`),
//!   `feature`, every other `--cfg` key, a macro variable (`cfg!($p)`), and any text the allow-list grammar does not
//!   read (`pred_ok`). `cfg_select!` is refused (no member uses it; its arms are not a single predicate).
//! - A `cfg!`/`cfg_select!` expansion in a body (found by the macro's definition, whatever name invoked it) sits at a
//!   lexed `cfg !` (`lexed_at`), so an alias (`use core::cfg as kfg`) or a macro written elsewhere cannot hide one.
//! The cfg attribute itself cannot be renamed (rustc: "`kfg` is imported here, but it is a function-like macro").
#[allow(unused_imports)]
use crate::e9_rec::*;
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
        || (starts(k, b"target_"@) && k != b"target_feature"@)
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

/// One lex row E9 accepts (see the module doc).
pub open spec fn lex_row_ok(l: LexRow) -> bool {
    let id = strip_r(l.ident@);
    if (starts(id, b"verus_keep_ghost"@) && id != b"verus_keep_ghost"@) || starts(id, b"verus_verify"@) {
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

/// Every lex row of the dump is `lex_row_ok`.
pub open spec fn lex_ok(e: E9Rec) -> bool { forall|i: int| 0 <= i < e.lex@.len() ==> lex_row_ok(#[trigger] e.lex@[i]) }

/// Position `s` holds a lexed `cfg !` or `cfg_select !`.
pub open spec fn lexed_at(e: E9Rec, s: Site) -> bool {
    exists|i: int| 0 <= i < e.lex@.len() && (#[trigger] e.lex@[i]).file@ == s.file@ && e.lex@[i].off == s.off
        && (strip_r(e.lex@[i].ident@) == b"cfg"@ || strip_r(e.lex@[i].ident@) == b"cfg_select"@) && e.lex@[i].next@ == b"!"@
}

// ------------------------------------------------------------------ the expansions (controller ruling, round 4)

/// Another crate's macro `k::p` some expansion used is a `MacroDef` with its body in the dump (whose text the dumper
/// lexed into `lex`, `lex_ok` judging it like a source file), or a rustc builtin.
pub open spec fn macro_ok(e: E9Rec, k: Seq<u8>, p: Seq<u8>) -> bool {
    exists|q: int| 0 <= q < e.macros@.len() && (#[trigger] e.macros@[q]).krate@ == k && e.macros@[q].path@ == p
        && (e.macros@[q].builtin || (e.macros@[q].loaded@ == b"MacroDef"@ && e.macros@[q].body is Some))
}

/// A local expansion of crate `name`'s compilation E9 accepts: one without a macro def (a compiler pass, a desugaring,
/// a registered tool attribute), of a macro of `name` itself (its source is lexed) or of `verus_builtin_macros`
/// (Verus), or `macro_ok`. Any other macro (a proc macro, bang, attribute or derive, of another crate) is refused:
/// what it writes into the crate is in no text E9 reads.
pub open spec fn expn_ok(e: E9Rec, name: Seq<u8>, x: ExpnRow) -> bool {
    match x.mac {
        None => true,
        Some(p) => match x.krate {
            Some(k) => k@ == name || k@ == b"verus_builtin_macros"@ || macro_ok(e, k@, p@),
            None => false,
        },
    }
}

/// Every local expansion of the dump is `expn_ok`. The table is every expansion of the compilation, wherever it came
/// from (a nested expansion, one whose whole output a false cfg removed).
pub open spec fn expns_ok(e: E9Rec, name: Seq<u8>) -> bool { forall|i: int| 0 <= i < e.expns@.len() ==> expn_ok(e, name, #[trigger] e.expns@[i]) }

// ------------------------------------------------------------------ the checks

fn x_macro_ok(e: &E9Rec, k: &Vec<u8>, p: &Vec<u8>) -> (r: bool)
    ensures r ==> macro_ok(*e, k@, p@),
{
    let mut q: usize = 0;
    while q < e.macros.len()
        invariant q <= e.macros@.len(),
        decreases e.macros.len() - q,
    {
        let m = &e.macros[q];
        if crate::json::bytes_eq(m.krate.as_slice(), k.as_slice()) && crate::json::bytes_eq(m.path.as_slice(), p.as_slice())
            && (m.builtin || (crate::json::bytes_eq(m.loaded.as_slice(), b"MacroDef") && m.body.is_some())) {
            proof { assert(e.macros@[q as int] == *m); }
            return true;
        }
        q += 1;
    }
    false
}

pub fn x_expn_ok(e: &E9Rec, name: &Vec<u8>, x: &ExpnRow) -> (r: bool)
    ensures r ==> expn_ok(*e, name@, *x),
{
    match &x.mac {
        None => true,
        Some(p) => match &x.krate {
            Some(k) => crate::json::bytes_eq(k.as_slice(), name.as_slice()) || crate::json::bytes_eq(k.as_slice(), b"verus_builtin_macros")
                || x_macro_ok(e, k, p),
            None => false,
        },
    }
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

fn x_key_ok(k: &Vec<u8>) -> (r: bool)
    ensures r == key_ok(k@),
{
    let s = k.as_slice();
    crate::json::bytes_eq(s, b"all") || crate::json::bytes_eq(s, b"any") || crate::json::bytes_eq(s, b"not")
        || crate::json::bytes_eq(s, b"test") || crate::json::bytes_eq(s, b"ct_negative") || crate::json::bytes_eq(s, b"verus_keep_ghost")
        || (crate::policy::starts_pub(k, b"target_") && !crate::json::bytes_eq(s, b"target_feature"))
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

pub fn x_lex_row_ok(l: &LexRow) -> (r: bool)
    ensures r == lex_row_ok(*l),
{
    let id = x_strip_r(&l.ident);
    if (crate::policy::starts_pub(&id, b"verus_keep_ghost") && !crate::json::bytes_eq(id.as_slice(), b"verus_keep_ghost"))
        || crate::policy::starts_pub(&id, b"verus_verify") { return false; }
    let s = id.as_slice();
    let cfg = crate::json::bytes_eq(s, b"cfg");
    let attr = crate::json::bytes_eq(s, b"cfg_attr");
    let named = cfg || attr || crate::json::bytes_eq(s, b"cfg_select");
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
