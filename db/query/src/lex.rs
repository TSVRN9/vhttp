//! The lexical rules, as a function from text to tokens (`lex`), and the lexer that computes it.
//!
//! Text is bytes. Spaces and `-- comments` separate tokens. Words are letters, digits, `_` and any byte from 128 up,
//! starting with no digit; ASCII letters are folded to lower case (PostgreSQL's rule), and a word in `kw` is a keyword.
//! `"name"` is an identifier taken as it is, `'text'` a string; the quote is doubled inside. Numbers are decimal and at
//! most 2^64 - 1. `$n` is a parameter.
use crate::ast::*;
use vstd::prelude::*;

verus! {

/// The keyword that a lower-case word is, if any. All are reserved: quote one to use it as a name.
pub open spec fn kw(w: Seq<u8>) -> Option<K> {
    if w == b"all"@ {
        Some(K::All)
    } else if w == b"and"@ {
        Some(K::And)
    } else if w == b"add"@ {
        Some(K::AddColumn)
    } else if w == b"alter"@ {
        Some(K::Alter)
    } else if w == b"as"@ {
        Some(K::As)
    } else if w == b"asc"@ {
        Some(K::Asc)
    } else if w == b"avg"@ {
        Some(K::Avg)
    } else if w == b"begin"@ {
        Some(K::Begin)
    } else if w == b"between"@ {
        Some(K::Between)
    } else if w == b"bigint"@ {
        Some(K::Integer)
    } else if w == b"bool"@ {
        Some(K::Boolean)
    } else if w == b"boolean"@ {
        Some(K::Boolean)
    } else if w == b"by"@ {
        Some(K::By)
    } else if w == b"case"@ {
        Some(K::Case)
    } else if w == b"column"@ {
        Some(K::Column)
    } else if w == b"commit"@ {
        Some(K::Commit)
    } else if w == b"count"@ {
        Some(K::Count)
    } else if w == b"create"@ {
        Some(K::Create)
    } else if w == b"check"@ {
        Some(K::Check)
    } else if w == b"cross"@ {
        Some(K::Cross)
    } else if w == b"default"@ {
        Some(K::Default)
    } else if w == b"delete"@ {
        Some(K::Delete)
    } else if w == b"desc"@ {
        Some(K::Desc)
    } else if w == b"distinct"@ {
        Some(K::Distinct)
    } else if w == b"drop"@ {
        Some(K::Drop)
    } else if w == b"else"@ {
        Some(K::Else)
    } else if w == b"end"@ {
        Some(K::End)
    } else if w == b"exists"@ {
        Some(K::Exists)
    } else if w == b"false"@ {
        Some(K::False)
    } else if w == b"foreign"@ {
        Some(K::Foreign)
    } else if w == b"from"@ {
        Some(K::From)
    } else if w == b"group"@ {
        Some(K::Group)
    } else if w == b"having"@ {
        Some(K::Having)
    } else if w == b"in"@ {
        Some(K::In)
    } else if w == b"index"@ {
        Some(K::Index)
    } else if w == b"inner"@ {
        Some(K::Inner)
    } else if w == b"insert"@ {
        Some(K::Insert)
    } else if w == b"int"@ {
        Some(K::Integer)
    } else if w == b"integer"@ {
        Some(K::Integer)
    } else if w == b"into"@ {
        Some(K::Into)
    } else if w == b"is"@ {
        Some(K::Is)
    } else if w == b"join"@ {
        Some(K::Join)
    } else if w == b"key"@ {
        Some(K::Key)
    } else if w == b"left"@ {
        Some(K::Left)
    } else if w == b"returning"@ {
        Some(K::Returning)
    } else if w == b"right"@ {
        Some(K::Right)
    } else if w == b"full"@ {
        Some(K::Full)
    } else if w == b"like"@ {
        Some(K::Like)
    } else if w == b"limit"@ {
        Some(K::Limit)
    } else if w == b"max"@ {
        Some(K::Max)
    } else if w == b"min"@ {
        Some(K::Min)
    } else if w == b"not"@ {
        Some(K::Not)
    } else if w == b"null"@ {
        Some(K::Null)
    } else if w == b"offset"@ {
        Some(K::Offset)
    } else if w == b"on"@ {
        Some(K::On)
    } else if w == b"or"@ {
        Some(K::Or)
    } else if w == b"order"@ {
        Some(K::Order)
    } else if w == b"outer"@ {
        Some(K::Outer)
    } else if w == b"primary"@ {
        Some(K::Primary)
    } else if w == b"references"@ {
        Some(K::References)
    } else if w == b"rollback"@ {
        Some(K::Rollback)
    } else if w == b"select"@ {
        Some(K::Select)
    } else if w == b"set"@ {
        Some(K::Set)
    } else if w == b"sum"@ {
        Some(K::Sum)
    } else if w == b"table"@ {
        Some(K::Table)
    } else if w == b"text"@ {
        Some(K::Text)
    } else if w == b"then"@ {
        Some(K::Then)
    } else if w == b"true"@ {
        Some(K::True)
    } else if w == b"union"@ {
        Some(K::Union)
    } else if w == b"unique"@ {
        Some(K::Unique)
    } else if w == b"update"@ {
        Some(K::Update)
    } else if w == b"values"@ {
        Some(K::Values)
    } else if w == b"when"@ {
        Some(K::When)
    } else if w == b"where"@ {
        Some(K::Where)
    } else {
        None
    }
}

pub open spec fn is_space(c: u8) -> bool {
    c == 32 || 9 <= c <= 13
}

pub open spec fn is_digit(c: u8) -> bool {
    48 <= c <= 57
}

pub open spec fn is_alpha(c: u8) -> bool {
    65 <= c <= 90 || 97 <= c <= 122 || c == 95 || c >= 128
}

pub open spec fn lower(c: u8) -> u8 {
    if 65 <= c <= 90 {
        (c + 32) as u8
    } else {
        c
    }
}

/// Without the rest of the line.
pub open spec fn skip_line(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 || s[0] == 10 {
        s
    } else {
        skip_line(s.skip(1))
    }
}

/// Reads on in a decimal number: its value, and what follows it.
pub open spec fn number(acc: nat, s: Seq<u8>) -> (nat, Seq<u8>)
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s[0]) {
        number(acc * 10 + (s[0] - 48) as nat, s.skip(1))
    } else {
        (acc, s)
    }
}

/// Reads on in a word.
pub open spec fn word(acc: Seq<u8>, s: Seq<u8>) -> (Seq<u8>, Seq<u8>)
    decreases s.len(),
{
    if s.len() > 0 && (is_alpha(s[0]) || is_digit(s[0])) {
        word(acc.push(lower(s[0])), s.skip(1))
    } else {
        (acc, s)
    }
}

/// Reads on, inside the quotes `q`, up to and including the closing one.
pub open spec fn quoted(acc: Seq<u8>, s: Seq<u8>, q: u8) -> Option<(Seq<u8>, Seq<u8>)>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] != q {
        quoted(acc.push(s[0]), s.skip(1), q)
    } else if s.len() > 1 && s[1] == q {
        quoted(acc.push(q), s.skip(2), q)
    } else {
        Some((acc, s.skip(1)))
    }
}

pub open spec fn punct2(a: u8, b: u8) -> Option<K> {
    if a == b'<' && b == b'=' {
        Some(K::Le)
    } else if a == b'>' && b == b'=' {
        Some(K::Ge)
    } else if a == b'<' && b == b'>' || a == b'!' && b == b'=' {
        Some(K::Ne)
    } else if a == b'|' && b == b'|' {
        Some(K::Bars)
    } else {
        None
    }
}

pub open spec fn punct1(a: u8) -> Option<K> {
    if a == b'(' {
        Some(K::LParen)
    } else if a == b')' {
        Some(K::RParen)
    } else if a == b',' {
        Some(K::Comma)
    } else if a == b'.' {
        Some(K::Dot)
    } else if a == b';' {
        Some(K::Semi)
    } else if a == b'*' {
        Some(K::Star)
    } else if a == b'+' {
        Some(K::Plus)
    } else if a == b'-' {
        Some(K::Minus)
    } else if a == b'/' {
        Some(K::Slash)
    } else if a == b'%' {
        Some(K::Percent)
    } else if a == b'=' {
        Some(K::Eq)
    } else if a == b'<' {
        Some(K::Lt)
    } else if a == b'>' {
        Some(K::Gt)
    } else {
        None
    }
}

/// A number that fits and does not run into a word.
pub open spec fn whole_number(s: Seq<u8>) -> Option<(u64, Seq<u8>)> {
    let (n, r) = number(0, s);
    if s.len() == 0 || !is_digit(s[0]) || n > u64::MAX || (r.len() > 0 && is_alpha(r[0])) {
        None
    } else {
        Some((n as u64, r))
    }
}

/// The token at the start of `s`, which is not empty and starts with no space or comment, and what follows it.
pub open spec fn one(s: Seq<u8>) -> Option<(STok, Seq<u8>)> {
    if is_alpha(s[0]) {
        let (w, r) = word(Seq::empty(), s);
        Some((match kw(w) {
            Some(x) => Tok::K(x),
            None => Tok::Id(w),
        }, r))
    } else if is_digit(s[0]) {
        match whole_number(s) {
            Some((n, r)) => Some((Tok::Num(n), r)),
            None => None,
        }
    } else if s[0] == b'$' {
        match whole_number(s.skip(1)) {
            Some((n, r)) => Some((Tok::Param(n), r)),
            None => None,
        }
    } else if s[0] == b'\'' {
        match quoted(Seq::empty(), s.skip(1), b'\'') {
            Some((t, r)) => Some((Tok::Str(t), r)),
            None => None,
        }
    } else if s[0] == b'"' {
        match quoted(Seq::empty(), s.skip(1), b'"') {
            Some((t, r)) => if t.len() > 0 {
                Some((Tok::Id(t), r))
            } else {
                None
            },
            None => None,
        }
    } else if s.len() > 1 && punct2(s[0], s[1]) is Some {
        Some((Tok::K(punct2(s[0], s[1])->0), s.skip(2)))
    } else {
        match punct1(s[0]) {
            Some(x) => Some((Tok::K(x), s.skip(1))),
            None => None,
        }
    }
}

/// The tokens of `s`, after those in `acc`.
pub open spec fn lex_on(acc: Seq<STok>, s: Seq<u8>) -> Option<Seq<STok>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(acc)
    } else if is_space(s[0]) {
        lex_on(acc, s.skip(1))
    } else if s.len() > 1 && s[0] == b'-' && s[1] == b'-' {
        if skip_line(s).len() < s.len() {
            lex_on(acc, skip_line(s))
        } else {
            None
        }
    } else {
        match one(s) {
            Some((t, r)) => if r.len() < s.len() {
                lex_on(acc.push(t), r)
            } else {
                None
            },
            None => None,
        }
    }
}

/// The tokens of a text; `None` when it has a character sequence that is no token.
pub open spec fn lex(s: Seq<u8>) -> Option<Seq<STok>> {
    lex_on(Seq::empty(), s)
}

// ---- code ----

pub fn same(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn kw_exec(s: &[u8]) -> (r: Option<K>)
    ensures
        r == kw(s@),
{
    if same(s, b"all") {
        Some(K::All)
    } else if same(s, b"and") {
        Some(K::And)
    } else if same(s, b"add") {
        Some(K::AddColumn)
    } else if same(s, b"alter") {
        Some(K::Alter)
    } else if same(s, b"as") {
        Some(K::As)
    } else if same(s, b"asc") {
        Some(K::Asc)
    } else if same(s, b"avg") {
        Some(K::Avg)
    } else if same(s, b"begin") {
        Some(K::Begin)
    } else if same(s, b"between") {
        Some(K::Between)
    } else if same(s, b"bigint") {
        Some(K::Integer)
    } else if same(s, b"bool") {
        Some(K::Boolean)
    } else if same(s, b"boolean") {
        Some(K::Boolean)
    } else if same(s, b"by") {
        Some(K::By)
    } else if same(s, b"case") {
        Some(K::Case)
    } else if same(s, b"column") {
        Some(K::Column)
    } else if same(s, b"commit") {
        Some(K::Commit)
    } else if same(s, b"count") {
        Some(K::Count)
    } else if same(s, b"create") {
        Some(K::Create)
    } else if same(s, b"check") {
        Some(K::Check)
    } else if same(s, b"cross") {
        Some(K::Cross)
    } else if same(s, b"default") {
        Some(K::Default)
    } else if same(s, b"delete") {
        Some(K::Delete)
    } else if same(s, b"desc") {
        Some(K::Desc)
    } else if same(s, b"distinct") {
        Some(K::Distinct)
    } else if same(s, b"drop") {
        Some(K::Drop)
    } else if same(s, b"else") {
        Some(K::Else)
    } else if same(s, b"end") {
        Some(K::End)
    } else if same(s, b"exists") {
        Some(K::Exists)
    } else if same(s, b"false") {
        Some(K::False)
    } else if same(s, b"foreign") {
        Some(K::Foreign)
    } else if same(s, b"from") {
        Some(K::From)
    } else if same(s, b"group") {
        Some(K::Group)
    } else if same(s, b"having") {
        Some(K::Having)
    } else if same(s, b"in") {
        Some(K::In)
    } else if same(s, b"index") {
        Some(K::Index)
    } else if same(s, b"inner") {
        Some(K::Inner)
    } else if same(s, b"insert") {
        Some(K::Insert)
    } else if same(s, b"int") {
        Some(K::Integer)
    } else if same(s, b"integer") {
        Some(K::Integer)
    } else if same(s, b"into") {
        Some(K::Into)
    } else if same(s, b"is") {
        Some(K::Is)
    } else if same(s, b"join") {
        Some(K::Join)
    } else if same(s, b"key") {
        Some(K::Key)
    } else if same(s, b"left") {
        Some(K::Left)
    } else if same(s, b"returning") {
        Some(K::Returning)
    } else if same(s, b"right") {
        Some(K::Right)
    } else if same(s, b"full") {
        Some(K::Full)
    } else if same(s, b"like") {
        Some(K::Like)
    } else if same(s, b"limit") {
        Some(K::Limit)
    } else if same(s, b"max") {
        Some(K::Max)
    } else if same(s, b"min") {
        Some(K::Min)
    } else if same(s, b"not") {
        Some(K::Not)
    } else if same(s, b"null") {
        Some(K::Null)
    } else if same(s, b"offset") {
        Some(K::Offset)
    } else if same(s, b"on") {
        Some(K::On)
    } else if same(s, b"or") {
        Some(K::Or)
    } else if same(s, b"order") {
        Some(K::Order)
    } else if same(s, b"outer") {
        Some(K::Outer)
    } else if same(s, b"primary") {
        Some(K::Primary)
    } else if same(s, b"references") {
        Some(K::References)
    } else if same(s, b"rollback") {
        Some(K::Rollback)
    } else if same(s, b"select") {
        Some(K::Select)
    } else if same(s, b"set") {
        Some(K::Set)
    } else if same(s, b"sum") {
        Some(K::Sum)
    } else if same(s, b"table") {
        Some(K::Table)
    } else if same(s, b"text") {
        Some(K::Text)
    } else if same(s, b"then") {
        Some(K::Then)
    } else if same(s, b"true") {
        Some(K::True)
    } else if same(s, b"union") {
        Some(K::Union)
    } else if same(s, b"unique") {
        Some(K::Unique)
    } else if same(s, b"update") {
        Some(K::Update)
    } else if same(s, b"values") {
        Some(K::Values)
    } else if same(s, b"when") {
        Some(K::When)
    } else if same(s, b"where") {
        Some(K::Where)
    } else {
        None
    }
}

broadcast proof fn lemma_skip1(s: Seq<u8>, i: int, n: int)
    requires
        0 <= i,
        0 <= n,
        i + n <= s.len(),
    ensures
        #[trigger] s.skip(i).skip(n) == s.skip(i + n),
{
    assert(s.skip(i).skip(n) =~= s.skip(i + n));
}

fn skip_line_exec(s: &[u8], i: usize) -> (j: usize)
    requires
        i <= s@.len(),
    ensures
        i <= j <= s@.len(),
        s@.skip(j as int) == skip_line(s@.skip(i as int)),
{
    broadcast use lemma_skip1;

    let mut j = i;
    while j < s.len() && s[j] != 10
        invariant
            i <= j <= s@.len(),
            skip_line(s@.skip(j as int)) == skip_line(s@.skip(i as int)),
        decreases s@.len() - j,
    {
        assert(s@.skip(j as int).skip(1) == s@.skip(j + 1));
        j += 1;
    }
    j
}

fn is_digit_exec(c: u8) -> (r: bool)
    ensures
        r == is_digit(c),
{
    48 <= c && c <= 57
}

fn is_alpha_exec(c: u8) -> (r: bool)
    ensures
        r == is_alpha(c),
{
    (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95 || c >= 128
}

proof fn lemma_number_grows(acc: nat, s: Seq<u8>)
    ensures
        number(acc, s).0 >= acc,
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s[0]) {
        lemma_number_grows(acc * 10 + (s[0] - 48) as nat, s.skip(1));
    }
}

fn whole_number_exec(s: &[u8], i: usize) -> (r: Option<(u64, usize)>)
    requires
        i <= s@.len(),
    ensures
        match r {
            Some((n, j)) => i < j <= s@.len() && whole_number(s@.skip(i as int)) == Some((n, s@.skip(j as int))),
            None => whole_number(s@.skip(i as int)) is None,
        },
{
    broadcast use lemma_skip1;

    if i >= s.len() || !is_digit_exec(s[i]) {
        return None;
    }
    let ghost w = s@.skip(i as int);
    let mut n: u64 = 0;
    let mut j = i;
    while j < s.len() && is_digit_exec(s[j])
        invariant
            i <= j <= s@.len(),
            w == s@.skip(i as int),
            number(n as nat, s@.skip(j as int)) == number(0, w),
            j == i ==> j < s@.len() && is_digit(s@[j as int]),
        ensures
            j > i,
            j < s@.len() ==> !is_digit(s@[j as int]),
        decreases s@.len() - j,
    {
        let c = s[j];
        let m: u128 = n as u128 * 10 + (c - 48) as u128;
        proof {
            assert(s@.skip(j as int).skip(1) == s@.skip(j + 1));
            lemma_number_grows(m as nat, s@.skip(j + 1));
        }
        if m > u64::MAX as u128 {
            return None;
        }
        n = m as u64;
        j += 1;
    }
    if j < s.len() && is_alpha_exec(s[j]) {
        return None;
    }
    Some((n, j))
}

fn word_exec(s: &[u8], i: usize) -> (r: (Vec<u8>, usize))
    requires
        i < s@.len(),
        is_alpha(s@[i as int]),
    ensures
        i < r.1 <= s@.len(),
        word(Seq::empty(), s@.skip(i as int)) == (r.0@, s@.skip(r.1 as int)),
{
    broadcast use lemma_skip1;

    let mut out: Vec<u8> = Vec::new();
    let mut j = i;
    while j < s.len() && (is_alpha_exec(s[j]) || is_digit_exec(s[j]))
        invariant
            i <= j <= s@.len(),
            j == i ==> j < s@.len() && is_alpha(s@[j as int]),
            word(out@, s@.skip(j as int)) == word(Seq::empty(), s@.skip(i as int)),
        ensures
            j > i,
            j < s@.len() ==> !is_alpha(s@[j as int]) && !is_digit(s@[j as int]),
        decreases s@.len() - j,
    {
        let c = s[j];
        assert(s@.skip(j as int).skip(1) == s@.skip(j + 1));
        out.push(if 65 <= c && c <= 90 { c + 32 } else { c });
        j += 1;
    }
    (out, j)
}

fn quoted_exec(s: &[u8], i: usize, q: u8) -> (r: Option<(Vec<u8>, usize)>)
    requires
        i <= s@.len(),
    ensures
        match r {
            Some((t, j)) => i < j <= s@.len() && quoted(Seq::empty(), s@.skip(i as int), q) == Some((t@, s@.skip(j as int))),
            None => quoted(Seq::empty(), s@.skip(i as int), q) is None,
        },
{
    broadcast use lemma_skip1;

    let mut out: Vec<u8> = Vec::new();
    let mut j = i;
    while j < s.len()
        invariant
            i <= j <= s@.len(),
            quoted(out@, s@.skip(j as int), q) == quoted(Seq::empty(), s@.skip(i as int), q),
        decreases s@.len() - j,
    {
        let ghost u = s@.skip(j as int);
        let c = s[j];
        assert(u[0] == c);
        assert(u.skip(1) == s@.skip(j + 1));
        if c != q {
            out.push(c);
            j += 1;
        } else if j + 1 < s.len() && s[j + 1] == q {
            assert(u[1] == q);
            assert(u.skip(2) == s@.skip(j + 2));
            out.push(q);
            j += 2;
        } else {
            return Some((out, j + 1));
        }
    }
    None
}

fn punct2_exec(a: u8, b: u8) -> (r: Option<K>)
    ensures
        r == punct2(a, b),
{
    if a == b'<' && b == b'=' {
        Some(K::Le)
    } else if a == b'>' && b == b'=' {
        Some(K::Ge)
    } else if a == b'<' && b == b'>' || a == b'!' && b == b'=' {
        Some(K::Ne)
    } else if a == b'|' && b == b'|' {
        Some(K::Bars)
    } else {
        None
    }
}

fn punct1_exec(a: u8) -> (r: Option<K>)
    ensures
        r == punct1(a),
{
    match a {
        b'(' => Some(K::LParen),
        b')' => Some(K::RParen),
        b',' => Some(K::Comma),
        b'.' => Some(K::Dot),
        b';' => Some(K::Semi),
        b'*' => Some(K::Star),
        b'+' => Some(K::Plus),
        b'-' => Some(K::Minus),
        b'/' => Some(K::Slash),
        b'%' => Some(K::Percent),
        b'=' => Some(K::Eq),
        b'<' => Some(K::Lt),
        b'>' => Some(K::Gt),
        _ => None,
    }
}

fn one_exec(s: &[u8], i: usize) -> (r: Option<(Token, usize)>)
    requires
        i < s@.len(),
    ensures
        match r {
            Some((t, j)) => i < j <= s@.len() && one(s@.skip(i as int)) == Some((t@, s@.skip(j as int))),
            None => one(s@.skip(i as int)) is None,
        },
{
    broadcast use lemma_skip1;

    let c = s[i];
    let ghost u = s@.skip(i as int);
    assert(u[0] == c);
    assert(u.skip(1) == s@.skip(i + 1));
    if is_alpha_exec(c) {
        let (w, j) = word_exec(s, i);
        return match kw_exec(w.as_slice()) {
            Some(x) => Some((Tok::K(x), j)),
            None => Some((Tok::Id(w), j)),
        };
    }
    if is_digit_exec(c) {
        return match whole_number_exec(s, i) {
            Some((n, j)) => Some((Tok::Num(n), j)),
            None => None,
        };
    }
    if c == b'$' {
        return match whole_number_exec(s, i + 1) {
            Some((n, j)) => Some((Tok::Param(n), j)),
            None => None,
        };
    }
    if c == b'\'' {
        return match quoted_exec(s, i + 1, c) {
            Some((t, j)) => Some((Tok::Str(t), j)),
            None => None,
        };
    }
    if c == b'"' {
        return match quoted_exec(s, i + 1, c) {
            Some((t, j)) => if t.len() > 0 {
                Some((Tok::Id(t), j))
            } else {
                None
            },
            None => None,
        };
    }
    if i + 1 < s.len() {
        assert(u[1] == s@[i + 1]);
        if let Some(x) = punct2_exec(c, s[i + 1]) {
            assert(u.skip(2) == s@.skip(i + 2));
            return Some((Tok::K(x), i + 2));
        }
    }
    match punct1_exec(c) {
        Some(x) => Some((Tok::K(x), i + 1)),
        None => None,
    }
}

pub fn lex_exec(s: &[u8]) -> (r: Option<Vec<Token>>)
    ensures
        match r {
            Some(t) => lex(s@) == Some(toks(t@)),
            None => lex(s@) is None,
        },
{
    broadcast use lemma_skip1;

    let mut out: Vec<Token> = Vec::new();
    let mut i = 0;
    assert(s@.skip(0) =~= s@);
    assert(toks(out@) =~= Seq::empty());
    while i < s.len()
        invariant
            i <= s@.len(),
            lex_on(toks(out@), s@.skip(i as int)) == lex(s@),
        decreases s@.len() - i,
    {
        let ghost u = s@.skip(i as int);
        let c = s[i];
        assert(u[0] == c);
        if c == 32 || (9 <= c && c <= 13) {
            assert(u.skip(1) == s@.skip(i + 1));
            i += 1;
            continue;
        }
        if c == b'-' && i + 1 < s.len() && s[i + 1] == b'-' {
            assert(u[1] == s@[i + 1]);
            let j = skip_line_exec(s, i);
            assert(s@.skip(j as int).len() == s@.len() - j);
            if j == i {
                return None;
            }
            i = j;
            continue;
        }
        proof {
            if u.len() > 1 {
                assert(u[1] == s@[i + 1]);
            }
        }
        match one_exec(s, i) {
            Some((t, j)) => {
                let ghost prev = out@;
                out.push(t);
                assert(toks(out@) =~= toks(prev).push(t@));
                i = j;
            },
            None => return None,
        }
    }
    Some(out)
}

} // verus!
