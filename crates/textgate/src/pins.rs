//! What tools/textgate-pins.txt must hold, byte for byte: one line per module declaration, conditional or remapped item and
//! source-splicing macro of every crate's src/, one per use of `Debug` in the crates that hold secrets (C17), and one per place that
//! asks the allocator in a shipped crate other than byteq (asks.rs).
//! A change to any of them fails until the pin's own diff shows it.
use crate::asks::*;
use crate::bytes::*;
use crate::code::*;
use crate::lex::*;
use vstd::prelude::*;

verus! {

/// The index past the `]` that closes the bracket opened before `i`, `d` deep, or the end of the file.
pub open spec fn close(s: Seq<u8>, ts: Seq<Tok>, i: int, d: nat) -> int
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) { i }
    else if punct(s, ts, i, 93) { if d <= 1 { i + 1 } else { close(s, ts, i + 1, (d - 1) as nat) } }
    else if punct(s, ts, i, 91) { close(s, ts, i + 1, d + 1) }
    else { close(s, ts, i + 1, d) }
}

/// `cfg(` or `cfg_attr(` at `i`.
pub open spec fn cfg_at(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    (word(s, ts, i, b"cfg"@) || word(s, ts, i, b"cfg_attr"@)) && punct(s, ts, i + 1, 40)
}

/// The attribute whose `[` is at `a` and which ends at `e` tests a configuration or remaps a module's file.
pub open spec fn conditional(s: Seq<u8>, ts: Seq<Tok>, a: int, e: int) -> bool {
    word(s, ts, a + 1, b"path"@) || exists|k: int| a < k < e && #[trigger] cfg_at(s, ts, k)
}

/// `[cfg(verus_keep_ghost)]`: on in every Verus run, so it hides nothing from the proofs.
pub open spec fn ghost_cfg(s: Seq<u8>, ts: Seq<Tok>, a: int) -> bool {
    word(s, ts, a + 1, b"cfg"@) && punct(s, ts, a + 2, 40) && word(s, ts, a + 3, b"verus_keep_ghost"@)
        && punct(s, ts, a + 4, 41) && punct(s, ts, a + 5, 93)
}

/// Tokens `i..e`, each after a space.
pub open spec fn joined_toks(s: Seq<u8>, ts: Seq<Tok>, i: int, e: int) -> Seq<u8>
    decreases e - i,
{
    if e <= i { seq![] } else { joined_toks(s, ts, i, e - 1) + b" "@ + text(s, ts, e - 1) }
}

/// `mod FILE [pub |pub(..) ]NAME ;` (or `{`) for a `mod` at `i`.
pub open spec fn mod_line(name: Seq<u8>, s: Seq<u8>, ts: Seq<Tok>, i: int) -> Seq<u8> {
    let vis = if word(s, ts, i - 1, b"pub"@) { b" pub "@ } else if punct(s, ts, i - 1, 41) { b" pub(..) "@ } else { b" "@ };
    b"mod "@ + name + vis + text(s, ts, i + 1) + b" "@ + text(s, ts, i + 2) + b"\n"@
}

/// `attr FILE # [ .. ]` for a conditional attribute whose `[` is at `a`; the ghost-only `#[cfg(verus_keep_ghost)]` has none.
pub open spec fn attr_line(name: Seq<u8>, s: Seq<u8>, ts: Seq<Tok>, i: int, a: int) -> Seq<u8> {
    let e = close(s, ts, a + 1, 1);
    if conditional(s, ts, a, e) && !(a == i + 1 && ghost_cfg(s, ts, a)) { b"attr "@ + name + joined_toks(s, ts, i, e) + b"\n"@ }
    else { seq![] }
}

/// A macro that reads the configuration, splices a file in, or can hide an item; or another name for `verus!` (`x as verus`).
pub open spec fn macro_name(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    word(s, ts, i, b"cfg"@) || word(s, ts, i, b"cfg_select"@) || word(s, ts, i, b"include"@) || word(s, ts, i, b"macro_rules"@)
}

/// The group that opens at `i` may drop or rewrite what it holds: any `(..)` or `[..]` (an argument list, an attribute), and
/// a macro call's or `macro_rules!` definition's `{..}`, except that of `verus! {..}`, which keeps its items.
pub open spec fn lossy(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    ||| punct(s, ts, i, 40) || punct(s, ts, i, 91)
    ||| punct(s, ts, i, 123) && punct(s, ts, i - 1, 33) && !(word(s, ts, i - 2, b"verus"@) && !punct(s, ts, i - 3, 58))
    ||| punct(s, ts, i, 123) && punct(s, ts, i - 2, 33) && 0 < i && ts[i - 1].kind is Ident
}

pub open spec fn opens(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    punct(s, ts, i, 40) || punct(s, ts, i, 91) || punct(s, ts, i, 123)
}

pub open spec fn closes(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    punct(s, ts, i, 41) || punct(s, ts, i, 93) || punct(s, ts, i, 125)
}

/// How many groups are open before token `n`, counted from the outermost lossy one (0 outside any).
pub open spec fn lost(s: Seq<u8>, ts: Seq<Tok>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else {
        let d = lost(s, ts, n - 1);
        if d == 0 { if lossy(s, ts, n - 1) { 1 } else { 0 } }
        else if opens(s, ts, n - 1) { d + 1 }
        else if closes(s, ts, n - 1) { (d - 1) as nat }
        else { d }
    }
}

pub open spec fn lost_mod(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool { word(s, ts, i, b"mod"@) && lost(s, ts, i) > 0 }

/// Some `mod` stands where it need not declare a module (`stringify!(pub mod a;)`), so its pin line would say nothing.
pub open spec fn hides_mod(s: Seq<u8>, ts: Seq<Tok>) -> bool { exists|i: int| #[trigger] lost_mod(s, ts, i) }

/// The first `struct`, `enum`, `union` or `for` at or after `i`: what a `Debug` there is for.
pub open spec fn target(s: Seq<u8>, ts: Seq<Tok>, i: int) -> int
    decreases ts.len() - i,
{
    if !(0 <= i < ts.len()) || word(s, ts, i, b"struct"@) || word(s, ts, i, b"enum"@) || word(s, ts, i, b"union"@)
        || word(s, ts, i, b"for"@) { i }
    else { target(s, ts, i + 1) }
}

/// The crates whose types can hold secrets.
pub open spec fn secret_crate(name: Seq<u8>) -> bool {
    begins(name, b"crates/crypto/"@) || begins(name, b"crates/tls/"@) || begins(name, b"crates/quic/"@)
        || begins(name, b"crates/quictls/"@)
}

/// The attribute at `i` is `#[cfg_attr(feature = "test-support", ..`: off in every shipped build.
pub open spec fn test_only(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    word(s, ts, i + 2, b"cfg_attr"@) && punct(s, ts, i + 3, 40) && word(s, ts, i + 4, b"feature"@) && punct(s, ts, i + 5, 61)
        && text(s, ts, i + 6) == b"\"test-support\""@ && punct(s, ts, i + 7, 44)
}

/// An attribute at `i` that names `Debug` in a shipped build.
pub open spec fn debug_attr(s: Seq<u8>, ts: Seq<Tok>, i: int) -> bool {
    punct(s, ts, i, 35) && punct(s, ts, i + 1, 91) && !test_only(s, ts, i)
        && exists|k: int| i + 1 < k < close(s, ts, i + 2, 1) && #[trigger] word(s, ts, k, b"Debug"@)
}

/// C17: some type of the file derives `Debug` in a shipped build.
pub open spec fn derives_debug(s: Seq<u8>, ts: Seq<Tok>) -> bool { exists|i: int| #[trigger] debug_attr(s, ts, i) }

/// Token `i`'s line, if it has one.
pub open spec fn line_at(name: Seq<u8>, s: Seq<u8>, ts: Seq<Tok>, i: int) -> Seq<u8> {
    if word(s, ts, i, b"mod"@) { mod_line(name, s, ts, i) }
    else if punct(s, ts, i, 35) && punct(s, ts, i + 1, 91) { attr_line(name, s, ts, i, i + 1) }
    else if punct(s, ts, i, 35) && punct(s, ts, i + 1, 33) && punct(s, ts, i + 2, 91) { attr_line(name, s, ts, i, i + 2) }
    else if macro_name(s, ts, i) && punct(s, ts, i + 1, 33) && !punct(s, ts, i + 2, 61)
        || word(s, ts, i - 1, b"as"@) && word(s, ts, i, b"verus"@) {
        b"macro "@ + name + b" "@ + text(s, ts, i) + b"\n"@
    }
    else if word(s, ts, i, b"Debug"@) && secret_crate(name) {
        let t = target(s, ts, i);
        b"debug "@ + name + b" "@ + text(s, ts, t) + b" "@ + text(s, ts, t + 1) + b"\n"@
    }
    else if asking(name) && ask_at(s, ts, i) { b"ask "@ + name + b" "@ + text(s, ts, i) + b"\n"@ }
    else { seq![] }
}

/// The lines of tokens `0..n`.
pub open spec fn lines_to(name: Seq<u8>, s: Seq<u8>, ts: Seq<Tok>, n: int) -> Seq<u8>
    decreases n,
{
    if n <= 0 { seq![] } else { lines_to(name, s, ts, n - 1) + line_at(name, s, ts, n - 1) }
}

/// A file's lines (none when it does not lex, which `gate::file_ok` refuses).
pub open spec fn render(name: Seq<u8>, s: Seq<u8>) -> Seq<u8> {
    match toks(s) { Some(ts) => lines_to(name, s, ts, ts.len() as int), None => seq![] }
}

fn x_close(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: usize)
    requires in_file(s@, ts@), 1 <= i <= ts@.len(),
    ensures r == close(s@, ts@, i as int, 1), i <= r <= ts@.len(),
{
    let mut j = i;
    let mut d: usize = 1;
    let _n = ts.len();
    while j < ts.len()
        invariant
            in_file(s@, ts@), 1 <= i <= j <= ts@.len() == _n, 1 <= d <= j - i + 1,
            close(s@, ts@, j as int, d as nat) == close(s@, ts@, i as int, 1),
        decreases ts.len() - j,
    {
        if x_punct(s, ts, j, 0, 93) {
            if d <= 1 { return j + 1; }
            d -= 1;
        } else if x_punct(s, ts, j, 0, 91) {
            d += 1;
        }
        j += 1;
    }
    j
}

fn x_test_only(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == test_only(s@, ts@, i as int),
{
    let _n = ts.len();
    if !(x_word(s, ts, i, 2, b"cfg_attr") && x_punct(s, ts, i, 3, 40) && x_word(s, ts, i, 4, b"feature") && x_punct(s, ts, i, 5, 61)
        && x_punct(s, ts, i, 7, 44)) { return false; }
    let t = ts[i + 6];
    x_sub_is(s, t.lo, t.hi, b"\"test-support\"")
}

fn x_debug_attr(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@),
    ensures r == debug_attr(s@, ts@, i as int),
{
    let _n = ts.len();
    if !(x_punct(s, ts, i, 0, 35) && x_punct(s, ts, i, 1, 91)) || x_test_only(s, ts, i) { return false; }
    let e = x_close(s, ts, i + 2);
    let mut k = i + 2;
    while k < e
        invariant
            in_file(s@, ts@), i + 1 < k, e <= ts@.len(), e == close(s@, ts@, i + 2, 1), punct(s@, ts@, i as int, 35),
            punct(s@, ts@, i + 1, 91), !test_only(s@, ts@, i as int),
            forall|j: int| i + 1 < j < k ==> !#[trigger] word(s@, ts@, j, b"Debug"@),
        decreases e - k,
    {
        if x_word(s, ts, k, 0, b"Debug") {
            proof { assert(word(s@, ts@, k as int, b"Debug"@)); }
            return true;
        }
        k += 1;
    }
    false
}

/// The first such attribute, if any.
pub fn x_derives_debug(s: &[u8], ts: &Vec<Tok>) -> (r: Option<usize>)
    requires in_file(s@, ts@),
    ensures r is Some == derives_debug(s@, ts@), r matches Some(i) ==> i < ts@.len(),
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant i <= ts@.len(), in_file(s@, ts@), forall|j: int| 0 <= j < i ==> !#[trigger] debug_attr(s@, ts@, j),
        decreases ts.len() - i,
    {
        if x_debug_attr(s, ts, i) { return Some(i); }
        i += 1;
    }
    None
}

fn x_lossy(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures r == lossy(s@, ts@, i as int),
{
    if x_punct(s, ts, i, 0, 40) || x_punct(s, ts, i, 0, 91) { return true; }
    if !x_punct(s, ts, i, 0, 123) || i == 0 { return false; }
    if x_punct(s, ts, i - 1, 0, 33) {
        return !(i >= 2 && x_word(s, ts, i - 2, 0, b"verus") && !(i >= 3 && x_punct(s, ts, i - 3, 0, 58)));
    }
    i >= 2 && x_punct(s, ts, i - 2, 0, 33) && match ts[i - 1].kind { Kind::Ident => true, _ => false }
}

/// The first such `mod`, if any.
pub fn x_hides_mod(s: &[u8], ts: &Vec<Tok>) -> (r: Option<usize>)
    requires in_file(s@, ts@),
    ensures r is Some == hides_mod(s@, ts@), r matches Some(i) ==> i < ts@.len(),
{
    let mut i: usize = 0;
    let mut d: usize = 0;
    while i < ts.len()
        invariant
            i <= ts@.len(), in_file(s@, ts@), d <= i, d == lost(s@, ts@, i as int),
            forall|j: int| 0 <= j < i ==> !#[trigger] lost_mod(s@, ts@, j),
        decreases ts.len() - i,
    {
        if d == 0 {
            if x_lossy(s, ts, i) { d = 1; }
        } else {
            if x_word(s, ts, i, 0, b"mod") {
                proof { assert(lost_mod(s@, ts@, i as int)); }
                return Some(i);
            }
            if x_punct(s, ts, i, 0, 40) || x_punct(s, ts, i, 0, 91) || x_punct(s, ts, i, 0, 123) { d += 1; }
            else if x_punct(s, ts, i, 0, 41) || x_punct(s, ts, i, 0, 93) || x_punct(s, ts, i, 0, 125) { d -= 1; }
        }
        i += 1;
    }
    None
}

fn x_conditional(s: &[u8], ts: &Vec<Tok>, a: usize, e: usize) -> (r: bool)
    requires in_file(s@, ts@), a < ts@.len(), e <= ts@.len(),
    ensures r == conditional(s@, ts@, a as int, e as int),
{
    if x_word(s, ts, a, 1, b"path") { return true; }
    let _n = ts.len();
    let mut k = a + 1;
    while k < e
        invariant in_file(s@, ts@), a < k, e <= ts@.len(), forall|j: int| a < j < k ==> !#[trigger] cfg_at(s@, ts@, j),
        decreases e - k,
    {
        if (x_word(s, ts, k, 0, b"cfg") || x_word(s, ts, k, 0, b"cfg_attr")) && x_punct(s, ts, k, 1, 40) {
            proof { assert(cfg_at(s@, ts@, k as int)); }
            return true;
        }
        k += 1;
    }
    false
}

fn x_ghost_cfg(s: &[u8], ts: &Vec<Tok>, a: usize) -> (r: bool)
    requires in_file(s@, ts@), a < ts@.len(),
    ensures r == ghost_cfg(s@, ts@, a as int),
{
    x_word(s, ts, a, 1, b"cfg") && x_punct(s, ts, a, 2, 40) && x_word(s, ts, a, 3, b"verus_keep_ghost")
        && x_punct(s, ts, a, 4, 41) && x_punct(s, ts, a, 5, 93)
}

fn push_joined(out: &mut Vec<u8>, s: &[u8], ts: &Vec<Tok>, i: usize, e: usize)
    requires in_file(s@, ts@), i <= e,
    ensures final(out)@ == old(out)@ + joined_toks(s@, ts@, i as int, e as int),
{
    let mut j = i;
    proof { assert(out@ =~= old(out)@ + joined_toks(s@, ts@, i as int, i as int)); }
    while j < e
        invariant in_file(s@, ts@), i <= j <= e, out@ == old(out)@ + joined_toks(s@, ts@, i as int, j as int),
        decreases e - j,
    {
        push_all(out, b" ");
        push_text(out, s, ts, j, 0);
        j += 1;
        proof { assert(out@ =~= old(out)@ + joined_toks(s@, ts@, i as int, j as int)); }
    }
}

fn push_mod(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures final(out)@ == old(out)@ + mod_line(name@, s@, ts@, i as int),
{
    push_all(out, b"mod ");
    push_all(out, name);
    if i > 0 && x_word(s, ts, i - 1, 0, b"pub") { push_all(out, b" pub ") }
    else if i > 0 && x_punct(s, ts, i - 1, 0, 41) { push_all(out, b" pub(..) ") }
    else { push_all(out, b" ") }
    push_text(out, s, ts, i, 1);
    push_all(out, b" ");
    push_text(out, s, ts, i, 2);
    push_all(out, b"\n");
    proof { assert(out@ =~= old(out)@ + mod_line(name@, s@, ts@, i as int)); }
}

fn push_attr(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize, a: usize)
    requires in_file(s@, ts@), i < a < ts@.len(),
    ensures final(out)@ == old(out)@ + attr_line(name@, s@, ts@, i as int, a as int),
{
    let _n = ts.len();
    let e = x_close(s, ts, a + 1);
    if x_conditional(s, ts, a, e) && !(a == i + 1 && x_ghost_cfg(s, ts, a)) {
        push_all(out, b"attr ");
        push_all(out, name);
        push_joined(out, s, ts, i, e);
        push_all(out, b"\n");
    }
    proof { assert(out@ =~= old(out)@ + attr_line(name@, s@, ts@, i as int, a as int)); }
}

fn x_target(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: usize)
    requires in_file(s@, ts@), i <= ts@.len(),
    ensures r == target(s@, ts@, i as int), i <= r <= ts@.len(),
{
    let mut j = i;
    while j < ts.len()
        invariant in_file(s@, ts@), i <= j <= ts@.len(), target(s@, ts@, j as int) == target(s@, ts@, i as int),
        decreases ts.len() - j,
    {
        if x_word(s, ts, j, 0, b"struct") || x_word(s, ts, j, 0, b"enum") || x_word(s, ts, j, 0, b"union") || x_word(s, ts, j, 0, b"for") {
            return j;
        }
        j += 1;
    }
    j
}

pub fn x_secret_crate(name: &[u8]) -> (r: bool)
    ensures r == secret_crate(name@),
{
    x_starts(name, b"crates/crypto/") || x_starts(name, b"crates/tls/") || x_starts(name, b"crates/quic/")
        || x_starts(name, b"crates/quictls/")
}

fn push_debug(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures ({
        let t = target(s@, ts@, i as int);
        final(out)@ == old(out)@ + (b"debug "@ + name@ + b" "@ + text(s@, ts@, t) + b" "@ + text(s@, ts@, t + 1) + b"\n"@)
    }),
{
    let t = x_target(s, ts, i);
    push_all(out, b"debug ");
    push_all(out, name);
    push_all(out, b" ");
    push_text(out, s, ts, t, 0);
    push_all(out, b" ");
    push_text(out, s, ts, t, 1);
    push_all(out, b"\n");
    proof {
        let t = t as int;
        assert(out@ =~= old(out)@ + (b"debug "@ + name@ + b" "@ + text(s@, ts@, t) + b" "@ + text(s@, ts@, t + 1) + b"\n"@));
    }
}

fn push_macro(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize)
    requires in_file(s@, ts@),
    ensures final(out)@ == old(out)@ + (b"macro "@ + name@ + b" "@ + text(s@, ts@, i as int) + b"\n"@),
{
    push_all(out, b"macro ");
    push_all(out, name);
    push_all(out, b" ");
    push_text(out, s, ts, i, 0);
    push_all(out, b"\n");
    proof { assert(out@ =~= old(out)@ + (b"macro "@ + name@ + b" "@ + text(s@, ts@, i as int) + b"\n"@)); }
}

fn push_ask(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize)
    requires in_file(s@, ts@),
    ensures final(out)@ == old(out)@ + (b"ask "@ + name@ + b" "@ + text(s@, ts@, i as int) + b"\n"@),
{
    push_all(out, b"ask ");
    push_all(out, name);
    push_all(out, b" ");
    push_text(out, s, ts, i, 0);
    push_all(out, b"\n");
    proof { assert(out@ =~= old(out)@ + (b"ask "@ + name@ + b" "@ + text(s@, ts@, i as int) + b"\n"@)); }
}

fn x_macro(s: &[u8], ts: &Vec<Tok>, i: usize) -> (r: bool)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures
        r == (macro_name(s@, ts@, i as int) && punct(s@, ts@, i + 1, 33) && !punct(s@, ts@, i + 2, 61)
            || word(s@, ts@, i - 1, b"as"@) && word(s@, ts@, i as int, b"verus"@)),
{
    i > 0 && x_word(s, ts, i - 1, 0, b"as") && x_word(s, ts, i, 0, b"verus") || (x_word(s, ts, i, 0, b"cfg") || x_word(s, ts, i, 0, b"cfg_select") || x_word(s, ts, i, 0, b"include") || x_word(s, ts, i, 0, b"macro_rules"))
        && x_punct(s, ts, i, 1, 33) && !x_punct(s, ts, i, 2, 61)
}

fn push_line(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>, i: usize)
    requires in_file(s@, ts@), i < ts@.len(),
    ensures final(out)@ == old(out)@ + line_at(name@, s@, ts@, i as int),
{
    let _n = ts.len();
    if x_word(s, ts, i, 0, b"mod") {
        push_mod(out, name, s, ts, i);
    } else if x_punct(s, ts, i, 0, 35) && x_punct(s, ts, i, 1, 91) {
        push_attr(out, name, s, ts, i, i + 1);
    } else if x_punct(s, ts, i, 0, 35) && x_punct(s, ts, i, 1, 33) && x_punct(s, ts, i, 2, 91) {
        push_attr(out, name, s, ts, i, i + 2);
    } else if x_macro(s, ts, i) {
        push_macro(out, name, s, ts, i);
    } else if x_word(s, ts, i, 0, b"Debug") && x_secret_crate(name) {
        push_debug(out, name, s, ts, i);
    } else if x_asking(name) && x_ask_at(s, ts, i) {
        push_ask(out, name, s, ts, i);
    } else {
        proof { assert(out@ =~= old(out)@ + line_at(name@, s@, ts@, i as int)); }
    }
}

/// Appends the lines of a file whose tokens are `ts`.
pub fn push_lines(out: &mut Vec<u8>, name: &[u8], s: &[u8], ts: &Vec<Tok>)
    requires in_file(s@, ts@),
    ensures final(out)@ == old(out)@ + lines_to(name@, s@, ts@, ts@.len() as int),
{
    let mut i: usize = 0;
    proof { assert(out@ =~= old(out)@ + lines_to(name@, s@, ts@, 0)); }
    while i < ts.len()
        invariant in_file(s@, ts@), i <= ts@.len(), out@ == old(out)@ + lines_to(name@, s@, ts@, i as int),
        decreases ts.len() - i,
    {
        push_line(out, name, s, ts, i);
        i += 1;
        proof { assert(out@ =~= old(out)@ + lines_to(name@, s@, ts@, i as int)); }
    }
}

} // verus!
