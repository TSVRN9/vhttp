//! Token reads shared by the checks, and the escape check: no tracked `.rs` file under crates/ uses a Verus escape hatch.
use crate::bytes::*;
use crate::lex::*;
use vstd::prelude::*;

verus! {

/// Token `i`'s text, empty outside the file.
pub open spec fn text(s: Seq<u8>, ts: Seq<Tok>, i: int) -> Seq<u8> {
    if 0 <= i < ts.len() { s.subrange(ts[i].lo as int, ts[i].hi as int) } else { seq![] }
}

/// Token `i` is the identifier or keyword `w`.
pub open spec fn word(s: Seq<u8>, ts: Seq<Tok>, i: int, w: Seq<u8>) -> bool {
    0 <= i < ts.len() && ts[i].kind is Ident && text(s, ts, i) == w
}

/// Token `i` is the character `c`.
pub open spec fn punct(s: Seq<u8>, ts: Seq<Tok>, i: int, c: u8) -> bool {
    0 <= i < ts.len() && ts[i].kind is Punct && s[ts[i].lo as int] == c
}

/// A name that takes a claim on trust: `assume`, `admit`, `axiom`, `assume_specification`, and every name that begins
/// `external` (`external_body`, `external_type_specification`, `verifier::external_fn_specification`, ..). No fn kind is
/// exempt, so an `external_body` on a `spec(checked) fn` is refused as on any other.
pub open spec fn escape_name(w: Seq<u8>) -> bool {
    w == b"assume"@ || w == b"admit"@ || w == b"axiom"@ || w == b"assume_specification"@ || begins(w, b"external"@)
}

pub open spec fn escape(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    0 <= i < ts.len() && ts[i].kind is Ident && escape_name(text(s, ts, i))
}

pub open spec fn escapes(s: Seq<u8>, ts: Seq<Tok>) -> bool { exists|i: int| #[trigger] escape(s, ts, i) }

/// `word` of token `i + d`, which may pass `usize::MAX`.
pub fn x_word(s: &[u8], ts: &Vec<Tok>, i: usize, d: usize, w: &[u8]) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == word(s@, ts@, i + d, w@),
{
    if i >= ts.len() || d >= ts.len() - i { return false; }
    let t = ts[i + d];
    match t.kind { Kind::Ident => x_sub_is(s, t.lo, t.hi, w), _ => false }
}

/// `punct` of token `i + d`.
pub fn x_punct(s: &[u8], ts: &Vec<Tok>, i: usize, d: usize, c: u8) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == punct(s@, ts@, i + d, c),
{
    if i >= ts.len() || d >= ts.len() - i { return false; }
    let t = ts[i + d];
    match t.kind { Kind::Punct => s[t.lo] == c, _ => false }
}

/// Appends token `i + d`'s text.
pub fn push_text(out: &mut Vec<u8>, s: &[u8], ts: &Vec<Tok>, i: usize, d: usize)
    requires in_file(s@, ts@),
    ensures final(out)@ == old(out)@ + text(s@, ts@, i + d),
{
    if i < ts.len() && d < ts.len() - i {
        let t = ts[i + d];
        push_sub(out, s, t.lo, t.hi);
    } else {
        proof { assert(out@ =~= old(out)@ + text(s@, ts@, i + d)); }
    }
}

fn x_escape(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == escape(s@, ts@, i as int),
{
    if i >= ts.len() { return false; }
    let t = ts[i];
    let ext = t.hi - t.lo >= 8 && x_at(s, t.lo, b"external");
    proof {
        let w = text(s@, ts@, i as int);
        assert(w.len() == t.hi - t.lo);
        if w.len() >= 8 { assert(w.subrange(0, 8) =~= s@.subrange(t.lo as int, t.lo + 8)); }
        assert(b"external"@.len() == 8);
        assert(ext == begins(w, b"external"@));
    }
    match t.kind {
        Kind::Ident => ext || x_sub_is(s, t.lo, t.hi, b"assume") || x_sub_is(s, t.lo, t.hi, b"admit")
            || x_sub_is(s, t.lo, t.hi, b"axiom") || x_sub_is(s, t.lo, t.hi, b"assume_specification"),
        _ => false,
    }
}

/// The first escape's token, if any.
pub fn x_escapes(s: &[u8], ts: &Vec<Tok>) -> (r: Option<usize>)
    requires in_file(s@, ts@),
    ensures r is Some == escapes(s@, ts@), r matches Some(i) ==> i < ts@.len(),
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant i <= ts@.len(), in_file(s@, ts@), forall|j: int| 0 <= j < i ==> !#[trigger] escape(s@, ts@, j),
        decreases ts.len() - i,
    {
        if x_escape(s, ts, i) { return Some(i); }
        i += 1;
    }
    None
}

} // verus!
