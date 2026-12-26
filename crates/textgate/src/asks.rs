//! The places that ask the allocator for memory outside byteq (row mem-ask-sites, docs/rca/2026-12-25-a-push-that-grows.md).
//! byteq's constructors count what they ask on the Budget; std's do not, and Verus cannot see them. So each use of one in the
//! src/ of a shipped crate has a line in tools/textgate-pins.txt, and there are at most `MAX_ASKS` of them.
//!
//! It reads tokens and knows no types. It counts too much: ghost code, `#[cfg(test)]` items, a `clone` that copies, and a push on a
//! `CapVec` (or a ghost `Seq`) whose name is also a bare `Vec`'s elsewhere in the file. It misses a push on a bare `Vec` whose
//! declaration in the file names no `Vec` (`let mut v = c.into_vec();`) or stands in another file, a derived `Clone`, and std's
//! constructors under another name (`use .. as`, a type alias, `Default::default()`). `ctmir::asks` reads the compiled MIR and misses
//! none of these; this rule needs no build.
use crate::bytes::*;
use crate::code::*;
use crate::lex::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Lower this in the commit that takes a line out. It never goes up: a new buffer is made by `byteq::room` (`copy_in`, `box_in` beside `room`) or `CapVec::with_slots_b`.
pub const MAX_ASKS: usize = 565;

/// A crate whose src/ is held to the rule: every one but byteq, which has the constructors, and the checkers, which no server runs.
pub open spec fn asking(name: Seq<u8>) -> bool {
    !begins(name, b"crates/byteq/"@) && !begins(name, b"crates/textgate/"@) && !begins(name, b"crates/ctcore/"@)
        && !begins(name, b"crates/ctmir/"@)
}

pub open spec fn path_at(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool { punct(s, ts, i, 58) && punct(s, ts, i + 1, 58) }

/// The name of a fn of std or vstd that makes a buffer, or may make one grow.
pub open spec fn std_name(w: Seq<u8>) -> bool {
    w == b"with_capacity"@ || w == b"slice_to_vec"@ || w == b"to_vec"@ || w == b"reserve"@ || w == b"reserve_exact"@ || w == b"extend_from_slice"@ || w == b"append"@ || w == b"resize"@ || w == b"collect"@ || w == b"clone"@ || w == b"into_boxed_slice"@ || w == b"to_owned"@ || w == b"to_string"@
}

/// Such a name at `i`, other than where a `fn` of that name is declared.
pub open spec fn ask_name(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    0 <= i < ts.len() && ts[i].kind is Ident && std_name(text(s, ts, i)) && !word(s, ts, i - 1, b"fn"@)
}

/// `new(0)` at `i`: an empty `CapVec`, which asks for nothing.
pub open spec fn new_zero(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    word(s, ts, i, b"new"@) && punct(s, ts, i + 1, 40) && text(s, ts, i + 2) == b"0"@ && punct(s, ts, i + 3, 41)
}

/// `Box::..`, or `Vec::..` other than `Vec::new`, for which std makes no buffer; or `CapVec::new(..)`, which reports nothing.
pub open spec fn ask_path(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    path_at(s, ts, i + 1) && {
        ||| word(s, ts, i, b"Box"@)
        ||| word(s, ts, i, b"Vec"@) && !word(s, ts, i + 3, b"new"@)
        ||| word(s, ts, i, b"CapVec"@) && (punct(s, ts, i + 3, 60) || word(s, ts, i + 3, b"new"@) && !new_zero(s, ts, i + 3))
    }
}

/// `W: Vec`, `W: &Vec`, `W: &mut Vec`, `W = Vec` or `W = vec!` at `j`, `w` the text of `W`.
pub open spec fn vec_decl(s: Seq<u8>, ts: Seq<Tok>, j: int, w: Seq<u8>) -> bool {
    word(s, ts, j, w) && {
        ||| punct(s, ts, j + 1, 61) && (word(s, ts, j + 2, b"Vec"@) || word(s, ts, j + 2, b"vec"@))
        ||| punct(s, ts, j + 1, 58) && word(s, ts, j + 2, b"Vec"@)
        ||| punct(s, ts, j + 1, 58) && punct(s, ts, j + 2, 38) && (word(s, ts, j + 3, b"Vec"@)
            || word(s, ts, j + 3, b"mut"@) && word(s, ts, j + 4, b"Vec"@))
    }
}

/// The file declares a bare `Vec` of the name `w`.
pub open spec fn vec_name(s: Seq<u8>, ts: Seq<Tok>, w: Seq<u8>) -> bool { exists|j: int| #[trigger] vec_decl(s, ts, j, w) }

/// `W.push(` or `W.insert(`, `W` a name the file declares a bare `Vec`: it may grow.
pub open spec fn ask_push(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    (word(s, ts, i, b"push"@) || word(s, ts, i, b"insert"@)) && punct(s, ts, i - 1, 46) && punct(s, ts, i + 1, 40) && 2 <= i
        && ts[i - 2].kind is Ident && vec_name(s, ts, text(s, ts, i - 2))
}

/// Token `i` asks the allocator, or may.
pub open spec fn ask_at(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    word(s, ts, i, b"vec"@) && punct(s, ts, i + 1, 33) || ask_name(s, ts, i) || ask_path(s, ts, i) || ask_push(s, ts, i)
}

/// How many of the tokens `0..n` do.
pub open spec fn asks_to(s: Seq<u8>, ts: Seq<Tok>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { asks_to(s, ts, n - 1) + if ask_at(s, ts, n - 1) { 1nat } else { 0 } }
}

/// How many of a file's tokens do (none when it does not lex, which `gate::file_ok` refuses).
pub open spec fn asks(s: Seq<u8>) -> nat { match toks(s) { Some(ts) => asks_to(s, ts, ts.len() as int), None => 0 } }

pub fn x_asking(name: &[u8]) -> (r: bool)
    ensures r == asking(name@),
{
    !x_starts(name, b"crates/byteq/") && !x_starts(name, b"crates/textgate/") && !x_starts(name, b"crates/ctcore/")
        && !x_starts(name, b"crates/ctmir/")
}

fn x_std_name(s: &[u8], lo: usize, hi: usize) -> (r: bool)
    requires lo <= hi <= s@.len(),
    ensures r == std_name(s@.subrange(lo as int, hi as int)),
{
    x_sub_is(s, lo, hi, b"with_capacity") || x_sub_is(s, lo, hi, b"slice_to_vec") || x_sub_is(s, lo, hi, b"to_vec") || x_sub_is(s, lo, hi, b"reserve") || x_sub_is(s, lo, hi, b"reserve_exact") || x_sub_is(s, lo, hi, b"extend_from_slice") || x_sub_is(s, lo, hi, b"append") || x_sub_is(s, lo, hi, b"resize") || x_sub_is(s, lo, hi, b"collect") || x_sub_is(s, lo, hi, b"clone") || x_sub_is(s, lo, hi, b"into_boxed_slice") || x_sub_is(s, lo, hi, b"to_owned") || x_sub_is(s, lo, hi, b"to_string")
}

fn x_ask_name(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures r == ask_name(s@, ts@, i as int),
{
    let t = ts[i];
    match t.kind { Kind::Ident => x_std_name(s, t.lo, t.hi) && !(i > 0 && x_word(s, ts, i - 1, 0, b"fn")), _ => false }
}

fn x_new_zero(s: &[u8], ts: &Vec<Tok>, i: usize, d: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(), d <= 3,
    ensures r == new_zero(s@, ts@, i + d),
{
    proof { assert(b"0"@.len() == 1); }
    if ts.len() - i <= d + 2 { return false; }
    let t = ts[i + d + 2];
    x_word(s, ts, i, d, b"new") && x_punct(s, ts, i, d + 1, 40) && x_sub_is(s, t.lo, t.hi, b"0") && x_punct(s, ts, i, d + 3, 41)
}

fn x_ask_path(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures r == ask_path(s@, ts@, i as int),
{
    x_punct(s, ts, i, 1, 58) && x_punct(s, ts, i, 2, 58) && (x_word(s, ts, i, 0, b"Box")
        || x_word(s, ts, i, 0, b"Vec") && !x_word(s, ts, i, 3, b"new")
        || x_word(s, ts, i, 0, b"CapVec") && (x_punct(s, ts, i, 3, 60) || x_word(s, ts, i, 3, b"new") && !x_new_zero(s, ts, i, 3)))
}

fn x_vec_decl(s: &[u8], ts: &Vec<Tok>, j: usize, w: &[u8]) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == vec_decl(s@, ts@, j as int, w@),
{
    (x_punct(s, ts, j, 1, 61) && (x_word(s, ts, j, 2, b"Vec") || x_word(s, ts, j, 2, b"vec"))
        || x_punct(s, ts, j, 1, 58) && (x_word(s, ts, j, 2, b"Vec") || x_punct(s, ts, j, 2, 38) && (x_word(s, ts, j, 3, b"Vec")
            || x_word(s, ts, j, 3, b"mut") && x_word(s, ts, j, 4, b"Vec")))) && x_word(s, ts, j, 0, w)
}

fn x_vec_name(s: &[u8], ts: &Vec<Tok>, w: &[u8]) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == vec_name(s@, ts@, w@),
{
    let mut j: usize = 0;
    while j < ts.len()
        invariant j <= ts@.len(), in_file(s@, ts@), forall|k: int| 0 <= k < j ==> !#[trigger] vec_decl(s@, ts@, k, w@),
        decreases ts.len() - j,
    {
        if x_vec_decl(s, ts, j, w) {
            proof { assert(vec_decl(s@, ts@, j as int, w@)); }
            return true;
        }
        j += 1;
    }
    false
}

fn x_ask_push(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures r == ask_push(s@, ts@, i as int),
{
    if i < 2 || !(x_word(s, ts, i, 0, b"push") || x_word(s, ts, i, 0, b"insert")) || !x_punct(s, ts, i - 1, 0, 46) || !x_punct(s, ts, i, 1, 40) {
        return false;
    }
    let t = ts[i - 2];
    match t.kind { Kind::Ident => x_vec_name(s, ts, slice_subrange(s, t.lo, t.hi)), _ => false }
}

pub fn x_ask_at(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures r == ask_at(s@, ts@, i as int),
{
    x_word(s, ts, i, 0, b"vec") && x_punct(s, ts, i, 1, 33) || x_ask_name(s, ts, i) || x_ask_path(s, ts, i) || x_ask_push(s, ts, i)
}

/// `asks` of a file whose tokens are `ts`.
pub fn x_asks(s: &[u8], ts: &Vec<Tok>) -> (r: usize)
    requires in_file(s@, ts@),
    ensures r == asks_to(s@, ts@, ts@.len() as int), r <= ts@.len(),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < ts.len()
        invariant n <= i <= ts@.len(), in_file(s@, ts@), n == asks_to(s@, ts@, i as int),
        decreases ts.len() - i,
    {
        if x_ask_at(s, ts, i) { n += 1; }
        i += 1;
    }
    n
}

} // verus!
