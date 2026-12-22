//! Rust's tokens as far as the gates need them: comments and whitespace dropped, literals kept whole, a number cut at `.`
//! and at an exponent's sign, every other ASCII character a token of its own. Fails closed: `None` on an unterminated
//! comment or literal and on any other byte outside one (a non-ASCII identifier, a control character).
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Kind { Ident, Life, Lit, Punct }

/// `s[lo..hi]`; a raw identifier `r#x` is the `Ident` `x`.
#[derive(Clone, Copy)]
pub struct Tok { pub kind: Kind, pub lo: usize, pub hi: usize }

/// What starts at a position, and where it ends.
pub enum Step { Skip(int), Tok(Kind, int, int), Bad }

pub open spec fn ident_start(b: u8) -> bool { 65 <= b <= 90 || 97 <= b <= 122 || b == 95 }

pub open spec fn word_byte(b: u8) -> bool { ident_start(b) || 48 <= b <= 57 }

pub open spec fn space(b: u8) -> bool { b == 32 || 9 <= b <= 13 }

/// `s[i]` is `b`.
pub open spec fn byte_is(s: Seq<u8>, i: int, b: u8) -> bool { 0 <= i < s.len() && s[i] == b }

/// The end of the identifier bytes from `i`.
pub open spec fn ident_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && word_byte(s[i]) { ident_end(s, i + 1) } else { i }
}

/// The end of the run of `#` from `i`.
pub open spec fn hash_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if byte_is(s, i, 35) { hash_end(s, i + 1) } else { i }
}

/// The newline that ends the line `i` is on, or the end of the file.
pub open spec fn line_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && s[i] != 10 { line_end(s, i + 1) } else { i }
}

/// Past the `*/` that closes the `d`-th enclosing `/*` (block comments nest).
pub open spec fn block_end(s: Seq<u8>, i: int, d: nat) -> Option<int>
    decreases s.len() - i,
{
    if i >= s.len() { None }
    else if byte_is(s, i, 47) && byte_is(s, i + 1, 42) { block_end(s, i + 2, d + 1) }
    else if byte_is(s, i, 42) && byte_is(s, i + 1, 47) { if d <= 1 { Some(i + 2) } else { block_end(s, i + 2, (d - 1) as nat) } }
    else { block_end(s, i + 1, d) }
}

/// Past the closing quote `q`; a backslash takes the next byte with it. A character literal holds no newline.
pub open spec fn quote_end(s: Seq<u8>, i: int, q: u8) -> Option<int>
    decreases s.len() - i,
{
    if !(0 <= i < s.len()) { None }
    else if s[i] == q { Some(i + 1) }
    else if s[i] == 92 && i + 2 <= s.len() { quote_end(s, i + 2, q) }
    else if s[i] == 10 && q == 39 { None }
    else { quote_end(s, i + 1, q) }
}

/// Past the `"` and `h` hashes that close a raw string.
pub open spec fn raw_end(s: Seq<u8>, i: int, h: int) -> Option<int>
    decreases s.len() - i,
{
    if !(0 <= i < s.len()) { None }
    else if s[i] == 34 && hash_end(s, i + 1) >= i + 1 + h { Some(i + 1 + h) }
    else { raw_end(s, i + 1, h) }
}

/// A quoted literal that ends at `e`. rustc reads an identifier there as the literal's suffix (`""r#""#` is `""r`, `#`,
/// then a string that opens at the last `"`), so an identifier byte right after the closing quote is refused.
pub open spec fn lit(s: Seq<u8>, lo: int, e: Option<int>) -> Step {
    match e {
        Some(j) => if 0 <= j < s.len() && word_byte(s[j]) { Step::Bad } else { Step::Tok(Kind::Lit, lo, j) },
        None => Step::Bad,
    }
}

/// At an identifier: a literal's prefix (`r" r#" br" cr" b" c" b'`), a raw identifier, or the identifier itself.
pub open spec fn word_step(s: Seq<u8>, i: int) -> Step {
    let e = ident_end(s, i);
    let w = s.subrange(i, e);
    let h = hash_end(s, e);
    if (w == b"r"@ || w == b"br"@ || w == b"cr"@) && byte_is(s, h, 34) { lit(s, i, raw_end(s, h + 1, h - e)) }
    else if w == b"r"@ && h == e + 1 && h < s.len() && ident_start(s[h]) { Step::Tok(Kind::Ident, h, ident_end(s, h)) }
    else if (w == b"b"@ || w == b"c"@) && byte_is(s, e, 34) { lit(s, i, quote_end(s, e + 1, 34)) }
    else if w == b"b"@ && byte_is(s, e, 39) { lit(s, i, quote_end(s, e + 1, 39)) }
    else { Step::Tok(Kind::Ident, i, e) }
}

/// What starts at `i`.
pub open spec fn lex_step(s: Seq<u8>, i: int) -> Step {
    let c = s[i];
    if space(c) { Step::Skip(i + 1) }
    else if c == 47 && byte_is(s, i + 1, 47) { Step::Skip(line_end(s, i + 2)) }
    else if c == 47 && byte_is(s, i + 1, 42) { match block_end(s, i + 2, 1) { Some(j) => Step::Skip(j), None => Step::Bad } }
    else if c == 34 { lit(s, i, quote_end(s, i + 1, 34)) }
    else if c == 39 {
        // `'a` is a lifetime unless a quote follows it at once
        if i + 1 < s.len() && ident_start(s[i + 1]) && !byte_is(s, i + 2, 39) { Step::Tok(Kind::Life, i, ident_end(s, i + 1)) }
        else { lit(s, i, quote_end(s, i + 1, 39)) }
    }
    else if ident_start(c) { word_step(s, i) }
    else if word_byte(c) { Step::Tok(Kind::Lit, i, ident_end(s, i)) }
    else if 33 <= c <= 126 { Step::Tok(Kind::Punct, i, i + 1) }
    else { Step::Bad }
}

/// `acc`, then the tokens from `i` on.
pub open spec fn lex(s: Seq<u8>, i: int, acc: Seq<Tok>) -> Option<Seq<Tok>>
    decreases s.len() - i,
{
    if !(0 <= i < s.len()) { Some(acc) } else {
        match lex_step(s, i) {
            Step::Skip(j) => if i < j <= s.len() { lex(s, j, acc) } else { None },
            Step::Tok(kind, lo, j) => if i < j <= s.len() { lex(s, j, acc.push(Tok { kind, lo: lo as usize, hi: j as usize })) } else { None },
            Step::Bad => None,
        }
    }
}

/// The file opens with `#!` and the next byte is not `[`. rustc drops such a first line as a shebang (`#!/*` opens no
/// comment), so the file is refused; `#![..]` is an attribute.
pub open spec fn shebang(s: Seq<u8>) -> bool { byte_is(s, 0, 35) && byte_is(s, 1, 33) && !byte_is(s, 2, 91) }

pub open spec fn toks(s: Seq<u8>) -> Option<Seq<Tok>> { if shebang(s) { None } else { lex(s, 0, seq![]) } }

/// The two texts rustc and a plain scan read differently are refused: code between a `#!/*` first line and a later `// */`
/// (one block comment to a scan), and code between `""r#""` and `""#` (one raw string to a scan).
pub proof fn witness_lex_refuses()
    ensures
        // #!/*, newline, assume(x), newline, // */
        toks(seq![35u8, 33, 47, 42, 10, 97, 115, 115, 117, 109, 101, 40, 120, 41, 10, 47, 47, 32, 42, 47]) is None,
        // ""r#""assume(x)""#
        toks(seq![34u8, 34, 114, 35, 34, 34, 97, 115, 115, 117, 109, 101, 40, 120, 41, 34, 34, 35]) is None,
{
    let s = seq![34u8, 34, 114, 35, 34, 34, 97, 115, 115, 117, 109, 101, 40, 120, 41, 34, 34, 35];
    reveal_with_fuel(quote_end, 2);
    assert(quote_end(s, 1, 34) == Some(2int));
    assert(lex_step(s, 0) is Bad);
}

pub open spec fn in_file(s: Seq<u8>, ts: Seq<Tok>) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k]).lo < ts[k].hi <= s.len()
}

pub enum XStep { Skip(usize), Tok(Kind, usize, usize), Bad }

/// `x` is the step `p` at `i`, and inside the file.
pub open spec fn same(s: Seq<u8>, i: int, x: XStep, p: Step) -> bool {
    match x {
        XStep::Skip(j) => p == Step::Skip(j as int) && i < j <= s.len(),
        XStep::Tok(k, lo, j) => p == Step::Tok(k, lo as int, j as int) && i <= lo < j <= s.len(),
        XStep::Bad => p is Bad,
    }
}

/// `x` is the end `p` past `i`.
pub open spec fn same_end(s: Seq<u8>, i: int, x: Option<usize>, p: Option<int>) -> bool {
    match x { Some(j) => p == Some(j as int) && i < j <= s.len(), None => p is None }
}

fn x_ident_start(b: u8) -> (r: bool) ensures r == ident_start(b) { 65 <= b && b <= 90 || 97 <= b && b <= 122 || b == 95 }

fn x_ident_byte(b: u8) -> (r: bool) ensures r == word_byte(b) { x_ident_start(b) || 48 <= b && b <= 57 }

/// `byte_is` of `i + d`, which may pass `usize::MAX`.
fn x_is(s: &[u8], i: usize, d: usize, b: u8) -> (r: bool)
    ensures r == byte_is(s@, i + d, b),
{
    i < s.len() && d < s.len() - i && s[i + d] == b
}

fn x_ident_end(s: &[u8], i: usize) -> (r: usize)
    requires i <= s@.len(),
    ensures r == ident_end(s@, i as int), i <= r <= s@.len(), i < s@.len() && word_byte(s@[i as int]) ==> i < r,
{
    let mut j = i;
    while j < s.len() && x_ident_byte(s[j])
        invariant i <= j <= s@.len(), ident_end(s@, j as int) == ident_end(s@, i as int),
        ensures i <= j <= s@.len(), ident_end(s@, i as int) == j, !(j < s@.len() && word_byte(s@[j as int])),
        decreases s.len() - j,
    {
        j += 1;
    }
    j
}

fn x_hash_end(s: &[u8], i: usize) -> (r: usize)
    requires i <= s@.len(),
    ensures r == hash_end(s@, i as int), i <= r <= s@.len(),
{
    let mut j = i;
    while x_is(s, j, 0, 35)
        invariant i <= j <= s@.len(), hash_end(s@, j as int) == hash_end(s@, i as int),
        ensures i <= j <= s@.len(), hash_end(s@, i as int) == j,
        decreases s.len() - j,
    {
        j += 1;
    }
    j
}

fn x_line_end(s: &[u8], i: usize) -> (r: usize)
    requires i <= s@.len(),
    ensures r == line_end(s@, i as int), i <= r <= s@.len(),
{
    let mut j = i;
    while j < s.len() && s[j] != 10
        invariant i <= j <= s@.len(), line_end(s@, j as int) == line_end(s@, i as int),
        ensures i <= j <= s@.len(), line_end(s@, i as int) == j,
        decreases s.len() - j,
    {
        j += 1;
    }
    j
}

fn x_block_end(s: &[u8], i: usize) -> (r: Option<usize>)
    requires i <= s@.len(),
    ensures same_end(s@, i as int, r, block_end(s@, i as int, 1)),
{
    let mut j = i;
    let mut d: usize = 1;
    while j < s.len()
        invariant i <= j <= s@.len(), 1 <= d <= j - i + 1, block_end(s@, j as int, d as nat) == block_end(s@, i as int, 1),
        decreases s.len() - j,
    {
        if s[j] == 47 && x_is(s, j, 1, 42) {
            d += 1;
            j += 2;
        } else if s[j] == 42 && x_is(s, j, 1, 47) {
            if d <= 1 { return Some(j + 2); }
            d -= 1;
            j += 2;
        } else {
            j += 1;
        }
    }
    None
}

fn x_quote_end(s: &[u8], i: usize, q: u8) -> (r: Option<usize>)
    requires i <= s@.len(),
    ensures same_end(s@, i as int, r, quote_end(s@, i as int, q)),
{
    let mut j = i;
    while j < s.len()
        invariant i <= j <= s@.len(), quote_end(s@, j as int, q) == quote_end(s@, i as int, q),
        decreases s.len() - j,
    {
        if s[j] == q { return Some(j + 1); }
        if s[j] == 92 {
            if s.len() - j < 2 {
                proof { assert(quote_end(s@, j + 1, q) is None); }
                return None;
            }
            j += 2;
        } else {
            if s[j] == 10 && q == 39 { return None; }
            j += 1;
        }
    }
    None
}

fn x_raw_end(s: &[u8], i: usize, h: usize) -> (r: Option<usize>)
    requires i <= s@.len(),
    ensures same_end(s@, i as int, r, raw_end(s@, i as int, h as int)),
{
    let mut j = i;
    while j < s.len()
        invariant i <= j <= s@.len(), raw_end(s@, j as int, h as int) == raw_end(s@, i as int, h as int),
        decreases s.len() - j,
    {
        if s[j] == 34 && x_hash_end(s, j + 1) - (j + 1) >= h { return Some(j + 1 + h); }
        j += 1;
    }
    None
}

fn x_lit(s: &[u8], lo: usize, e: Option<usize>, Ghost(p): Ghost<Option<int>>) -> (r: XStep)
    requires same_end(s@, lo as int, e, p),
    ensures same(s@, lo as int, r, lit(s@, lo as int, p)),
{
    match e {
        Some(j) => if j < s.len() && x_ident_byte(s[j]) { XStep::Bad } else { XStep::Tok(Kind::Lit, lo, j) },
        None => XStep::Bad,
    }
}

fn x_word_step(s: &[u8], i: usize) -> (r: XStep)
    requires i < s@.len(), ident_start(s@[i as int]),
    ensures same(s@, i as int, r, word_step(s@, i as int)),
{
    let _n = s.len();
    let e = x_ident_end(s, i);
    let h = x_hash_end(s, e);
    let (r, b) = (crate::bytes::x_sub_is(s, i, e, b"r"), crate::bytes::x_sub_is(s, i, e, b"b"));
    if (r || crate::bytes::x_sub_is(s, i, e, b"br") || crate::bytes::x_sub_is(s, i, e, b"cr")) && x_is(s, h, 0, 34) {
        return x_lit(s, i, x_raw_end(s, h + 1, h - e), Ghost(raw_end(s@, h + 1, h - e)));
    }
    if r && h < s.len() && h - e == 1 && x_ident_start(s[h]) { return XStep::Tok(Kind::Ident, h, x_ident_end(s, h)); }
    if (b || crate::bytes::x_sub_is(s, i, e, b"c")) && x_is(s, e, 0, 34) { return x_lit(s, i, x_quote_end(s, e + 1, 34), Ghost(quote_end(s@, e + 1, 34))); }
    if b && x_is(s, e, 0, 39) { return x_lit(s, i, x_quote_end(s, e + 1, 39), Ghost(quote_end(s@, e + 1, 39))); }
    XStep::Tok(Kind::Ident, i, e)
}

fn x_step(s: &[u8], i: usize) -> (r: XStep)
    requires i < s@.len(),
    ensures same(s@, i as int, r, lex_step(s@, i as int)),
{
    let c = s[i];
    if c == 32 || 9 <= c && c <= 13 { return XStep::Skip(i + 1); }
    if c == 47 && x_is(s, i, 1, 47) { return XStep::Skip(x_line_end(s, i + 2)); }
    if c == 47 && x_is(s, i, 1, 42) {
        return match x_block_end(s, i + 2) { Some(j) => XStep::Skip(j), None => XStep::Bad };
    }
    if c == 34 { return x_lit(s, i, x_quote_end(s, i + 1, 34), Ghost(quote_end(s@, i + 1, 34))); }
    if c == 39 {
        if i + 1 < s.len() && x_ident_start(s[i + 1]) && !x_is(s, i, 2, 39) {
            return XStep::Tok(Kind::Life, i, x_ident_end(s, i + 1));
        }
        return x_lit(s, i, x_quote_end(s, i + 1, 39), Ghost(quote_end(s@, i + 1, 39)));
    }
    if x_ident_start(c) { return x_word_step(s, i); }
    if x_ident_byte(c) { return XStep::Tok(Kind::Lit, i, x_ident_end(s, i)); }
    if 33 <= c && c <= 126 { return XStep::Tok(Kind::Punct, i, i + 1); }
    XStep::Bad
}

/// The tokens of `s`, or the byte offset where lexing stopped.
pub fn x_lex(s: &[u8]) -> (r: (Option<Vec<Tok>>, usize))
    ensures
        r.0 is Some == toks(s@) is Some,
        r.0 matches Some(ts) ==> toks(s@) == Some(ts@) && in_file(s@, ts@),
{
    if x_is(s, 0, 0, 35) && x_is(s, 0, 1, 33) && !x_is(s, 0, 2, 91) { return (None, 0); }
    let mut ts: Vec<Tok> = Vec::new();
    let mut i: usize = 0;
    proof { assert(ts@ =~= seq![]); }
    while i < s.len()
        invariant i <= s@.len(), lex(s@, i as int, ts@) == toks(s@), in_file(s@, ts@),
        decreases s.len() - i,
    {
        match x_step(s, i) {
            XStep::Skip(j) => { i = j; },
            XStep::Tok(kind, lo, hi) => { ts.push(Tok { kind, lo, hi }); i = hi; },
            XStep::Bad => { return (None, i); },
        }
    }
    (Some(ts), i)
}

} // verus!
