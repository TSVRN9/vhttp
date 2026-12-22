//! The unverified adapter crates/os against the crates it depends on, shell and loader (C9). Verus checks a callee's `requires`
//! where verified code calls it and a trait's contract where verified code implements it. crates/os is plain Rust, so there
//! a `requires` is met by nobody and a trait's `ensures` is assumed. Neither may arise: no identifier of crates/os/src/ is
//! the name of a fn with a `requires`, and no `impl` there names a trait that owes anything. Names decide, not types: a
//! std method that shares the name of such a fn is refused too. shell and loader may import nothing under another name. Not read:
//! the fns of a type shell re-exports from a third crate (`pub use tls::config::ServerConfig`; carryover ct-front-os-forward).
use crate::bytes::*;
use crate::code::*;
use crate::lex::*;
use vstd::prelude::*;

verus! {

pub open spec fn in_adapter(name: Seq<u8>) -> bool { begins(name, b"crates/os/src/"@) && ends_in(name, b".rs"@) }

/// The workspace crates crates/os depends on (`[dependencies]` of its Cargo.toml, held by scripts/deps-gate.sh).
pub open spec fn in_dep(name: Seq<u8>) -> bool {
    (begins(name, b"crates/shell/src/"@) || begins(name, b"crates/loader/src/"@)) && ends_in(name, b".rs"@)
}

/// The header ends at `i` or can hold no `requires` past it: the `;`, the body's `{` (not one after `<` or `,`, which may open a
/// const argument), or the `ensures` or `decreases` that Verus's grammar puts after every `requires`.
pub open spec fn past(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    punct(s, ts, i, 59) || word(s, ts, i, b"ensures"@) || word(s, ts, i, b"decreases"@)
        || punct(s, ts, i, 123) && !punct(s, ts, i - 1, 60) && !punct(s, ts, i - 1, 44)
}

/// A `requires` comes at or after `i` before the header is `past` it, outside every `(..)` and `[..]` (`d` open).
pub open spec fn needs(s: Seq<u8>, ts: Seq<Tok>, i: int, d: nat) -> bool
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) { false }
    else if word(s, ts, i, b"requires"@) { true }
    else if punct(s, ts, i, 40) || punct(s, ts, i, 91) { needs(s, ts, i + 1, d + 1) }
    else if punct(s, ts, i, 41) || punct(s, ts, i, 93) { needs(s, ts, i + 1, if d == 0 { 0 } else { (d - 1) as nat }) }
    else if d == 0 && past(s, ts, i) { false }
    else { needs(s, ts, i + 1, d) }
}

/// A word that gives a trait's implementor something to prove.
pub open spec fn duty(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    word(s, ts, i, b"requires"@) || word(s, ts, i, b"ensures"@) || word(s, ts, i, b"default_ensures"@) || word(s, ts, i, b"returns"@)
        || word(s, ts, i, b"spec"@) || word(s, ts, i, b"proof"@)
}

/// Such a word comes at or after `i` before the `}` that closes the trait (`d` braces open).
pub open spec fn owes(s: Seq<u8>, ts: Seq<Tok>, i: int, d: nat) -> bool
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) { false }
    else if duty(s, ts, i) { true }
    else if punct(s, ts, i, 123) { owes(s, ts, i + 1, d + 1) }
    else if punct(s, ts, i, 125) { if d <= 1 { false } else { owes(s, ts, i + 1, (d - 1) as nat) } }
    else { owes(s, ts, i + 1, d) }
}

/// `w` is named at or after `i` before the next `{` or `;`.
pub open spec fn header_names(s: Seq<u8>, ts: Seq<Tok>, i: int, w: Seq<u8>) -> bool
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) || punct(s, ts, i, 123) || punct(s, ts, i, 59) { false }
    else { word(s, ts, i, w) || header_names(s, ts, i + 1, w) }
}

/// Token `i` opens an `impl` whose header names `w`, or gives `w` another name (`w as ..`).
pub open spec fn impl_at(s: Seq<u8>, ts: Seq<Tok>, i: int, w: Seq<u8>) -> bool {
    word(s, ts, i, b"impl"@) && header_names(s, ts, i + 1, w) || word(s, ts, i, w) && word(s, ts, i + 1, b"as"@)
}

/// Token `k` of `b` declares a fn with a `requires` that `a` names, or a trait with a duty that `a` implements.
pub open spec fn unmet(a: Seq<u8>, ta: Seq<Tok>, b: Seq<u8>, tb: Seq<Tok>, k: int) -> bool {
    ||| word(b, tb, k, b"fn"@) && needs(b, tb, k + 2, 0) && exists|i: int| #[trigger] word(a, ta, i, text(b, tb, k + 1))
    ||| word(b, tb, k, b"trait"@) && owes(b, tb, k + 2, 0) && exists|i: int| #[trigger] impl_at(a, ta, i, text(b, tb, k + 1))
}

/// An `as` comes at or after `i` before the `;`.
pub open spec fn renames(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) || punct(s, ts, i, 59) { false } else { word(s, ts, i, b"as"@) || renames(s, ts, i + 1) }
}

/// What can give a fn or a trait a contract under a name or in a form `unmet` does not read: `use f as g`, `#[verus_spec(..)]`, an
/// `atomically` block, a fn written by a macro.
pub open spec fn hidden(s: Seq<u8>, ts: Seq<Tok>, k: int) -> bool {
    word(s, ts, k, b"verus_spec"@) || word(s, ts, k, b"atomically"@) || word(s, ts, k, b"macro_rules"@) || word(s, ts, k, b"macro"@)
        || word(s, ts, k, b"use"@) && renames(s, ts, k + 1)
}

/// The adapter file `a` leaves nothing of the file `b` unchecked.
pub open spec fn met(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& toks(a) is Some && toks(b) is Some
    &&& forall|k: int| !#[trigger] unmet(a, toks(a)->0, b, toks(b)->0, k)
    &&& forall|k: int| !#[trigger] hidden(b, toks(b)->0, k)
}

/// `met` of every file of the adapter against every file it can call into.
pub open spec fn adapter_ok(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 2 <= i < names.len() && 2 <= j < names.len() && in_adapter(names[i]) && in_dep(names[j])
        ==> #[trigger] met(files[i], files[j])
}

pub fn x_in_adapter(n: &[u8]) -> (r: bool)
    ensures r == in_adapter(n@),
{
    x_starts(n, b"crates/os/src/") && x_ends(n, b".rs")
}

pub fn x_in_dep(n: &[u8]) -> (r: bool)
    ensures r == in_dep(n@),
{
    (x_starts(n, b"crates/shell/src/") || x_starts(n, b"crates/loader/src/")) && x_ends(n, b".rs")
}

fn x_past(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), 0 < i,
    ensures r == past(s@, ts@, i as int),
{
    x_punct(s, ts, i, 0, 59) || x_word(s, ts, i, 0, b"ensures") || x_word(s, ts, i, 0, b"decreases")
        || x_punct(s, ts, i, 0, 123) && !x_punct(s, ts, i - 1, 0, 60) && !x_punct(s, ts, i - 1, 0, 44)
}

fn x_needs(s: &[u8], ts: &Vec<Tok>, k: usize) -> (r: bool)
    requires in_file(s@, ts@), k < ts@.len(),
    ensures r == needs(s@, ts@, k + 2, 0),
{
    if ts.len() - k <= 2 { return false; }
    let mut i = k + 2;
    let mut d: usize = 0;
    while i < ts.len()
        invariant in_file(s@, ts@), k + 2 <= i <= ts@.len(), d <= i, needs(s@, ts@, i as int, d as nat) == needs(s@, ts@, k + 2, 0),
        decreases ts.len() - i,
    {
        if x_word(s, ts, i, 0, b"requires") { return true; }
        if x_punct(s, ts, i, 0, 40) || x_punct(s, ts, i, 0, 91) {
            d += 1;
        } else if x_punct(s, ts, i, 0, 41) || x_punct(s, ts, i, 0, 93) {
            if d > 0 { d -= 1; }
        } else if d == 0 && x_past(s, ts, i) {
            return false;
        }
        i += 1;
    }
    false
}

fn x_duty(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == duty(s@, ts@, i as int),
{
    x_word(s, ts, i, 0, b"requires") || x_word(s, ts, i, 0, b"ensures") || x_word(s, ts, i, 0, b"default_ensures")
        || x_word(s, ts, i, 0, b"returns") || x_word(s, ts, i, 0, b"spec") || x_word(s, ts, i, 0, b"proof")
}

fn x_owes(s: &[u8], ts: &Vec<Tok>, k: usize) -> (r: bool)
    requires in_file(s@, ts@), k < ts@.len(),
    ensures r == owes(s@, ts@, k + 2, 0),
{
    if ts.len() - k <= 2 { return false; }
    let mut i = k + 2;
    let mut d: usize = 0;
    while i < ts.len()
        invariant in_file(s@, ts@), k + 2 <= i <= ts@.len(), d <= i, owes(s@, ts@, i as int, d as nat) == owes(s@, ts@, k + 2, 0),
        decreases ts.len() - i,
    {
        if x_duty(s, ts, i) { return true; }
        if x_punct(s, ts, i, 0, 123) {
            d += 1;
        } else if x_punct(s, ts, i, 0, 125) {
            if d <= 1 { return false; }
            d -= 1;
        }
        i += 1;
    }
    false
}

fn x_header_names(s: &[u8], ts: &Vec<Tok>, k: usize, w: &[u8]) -> (r: bool)
    requires in_file(s@, ts@), k < ts@.len(),
    ensures r == header_names(s@, ts@, k + 1, w@),
{
    let _n = ts.len();
    let mut i = k + 1;
    while i < ts.len()
        invariant in_file(s@, ts@), k + 1 <= i <= ts@.len(), header_names(s@, ts@, i as int, w@) == header_names(s@, ts@, k + 1, w@),
        decreases ts.len() - i,
    {
        if x_punct(s, ts, i, 0, 123) || x_punct(s, ts, i, 0, 59) { return false; }
        if x_word(s, ts, i, 0, w) { return true; }
        i += 1;
    }
    false
}

/// The first token of `a` that is the identifier `w`.
fn x_names(a: &[u8], ta: &Vec<Tok>, w: &[u8]) -> (r: Option<usize>)
    requires in_file(a@, ta@),
    ensures r is Some == (exists|i: int| #[trigger] word(a@, ta@, i, w@)), r matches Some(i) ==> i < ta@.len(),
{
    let mut i: usize = 0;
    while i < ta.len()
        invariant i <= ta@.len(), in_file(a@, ta@), forall|j: int| 0 <= j < i ==> !#[trigger] word(a@, ta@, j, w@),
        decreases ta.len() - i,
    {
        if x_word(a, ta, i, 0, w) {
            proof { assert(word(a@, ta@, i as int, w@)); }
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first token of `a` that implements or renames the trait `w`.
fn x_impls(a: &[u8], ta: &Vec<Tok>, w: &[u8]) -> (r: Option<usize>)
    requires in_file(a@, ta@),
    ensures r is Some == (exists|i: int| #[trigger] impl_at(a@, ta@, i, w@)), r matches Some(i) ==> i < ta@.len(),
{
    let mut i: usize = 0;
    while i < ta.len()
        invariant i <= ta@.len(), in_file(a@, ta@), forall|j: int| 0 <= j < i ==> !#[trigger] impl_at(a@, ta@, j, w@),
        decreases ta.len() - i,
    {
        if x_word(a, ta, i, 0, b"impl") && x_header_names(a, ta, i, w) || x_word(a, ta, i, 0, w) && x_word(a, ta, i, 1, b"as") {
            proof { assert(impl_at(a@, ta@, i as int, w@)); }
            return Some(i);
        }
        i += 1;
    }
    None
}

fn x_renames(s: &[u8], ts: &Vec<Tok>, k: usize) -> (r: bool)
    requires in_file(s@, ts@), k < ts@.len(),
    ensures r == renames(s@, ts@, k + 1),
{
    let _n = ts.len();
    let mut i = k + 1;
    while i < ts.len()
        invariant in_file(s@, ts@), k + 1 <= i <= ts@.len(), renames(s@, ts@, i as int) == renames(s@, ts@, k + 1),
        decreases ts.len() - i,
    {
        if x_punct(s, ts, i, 0, 59) { return false; }
        if x_word(s, ts, i, 0, b"as") { return true; }
        i += 1;
    }
    false
}

/// The first such place.
pub fn x_hidden(s: &[u8], ts: &Vec<Tok>) -> (r: Option<usize>)
    requires in_file(s@, ts@),
    ensures r is None == (forall|k: int| !#[trigger] hidden(s@, ts@, k)), r matches Some(k) ==> k < ts@.len(),
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), in_file(s@, ts@), forall|j: int| 0 <= j < k ==> !#[trigger] hidden(s@, ts@, j),
        decreases ts.len() - k,
    {
        if x_word(s, ts, k, 0, b"verus_spec") || x_word(s, ts, k, 0, b"atomically") || x_word(s, ts, k, 0, b"macro_rules")
            || x_word(s, ts, k, 0, b"macro") || x_word(s, ts, k, 0, b"use") && x_renames(s, ts, k) {
            proof { assert(hidden(s@, ts@, k as int)); }
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The first unmet declaration of `b`, and where `a` names it.
pub fn x_unmet(a: &[u8], ta: &Vec<Tok>, b: &[u8], tb: &Vec<Tok>) -> (r: Option<(usize, usize)>)
    requires in_file(a@, ta@), in_file(b@, tb@),
    ensures
        r is None == (forall|k: int| !#[trigger] unmet(a@, ta@, b@, tb@, k)),
        r matches Some((i, k)) ==> i < ta@.len() && k < tb@.len(),
{
    let mut k: usize = 0;
    while k < tb.len()
        invariant k <= tb@.len(), in_file(a@, ta@), in_file(b@, tb@), forall|j: int| 0 <= j < k ==> !#[trigger] unmet(a@, ta@, b@, tb@, j),
        decreases tb.len() - k,
    {
        let (f, t) = (x_word(b, tb, k, 0, b"fn"), x_word(b, tb, k, 0, b"trait"));
        if f && x_needs(b, tb, k) || t && x_owes(b, tb, k) {
            let mut w: Vec<u8> = Vec::new();
            push_text(&mut w, b, tb, k, 1);
            proof {
                assert(w@ =~= text(b@, tb@, k + 1));
                if f && t { assert(b"fn"@.len() != b"trait"@.len()); }
            }
            let at = if f { x_names(a, ta, w.as_slice()) } else { x_impls(a, ta, w.as_slice()) };
            if let Some(i) = at {
                proof { assert(unmet(a@, ta@, b@, tb@, k as int)); }
                return Some((i, k));
            }
        }
        proof { assert(!unmet(a@, ta@, b@, tb@, k as int)); }
        k += 1;
    }
    None
}

} // verus!
