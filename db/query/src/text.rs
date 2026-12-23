//! LIKE, the functions of texts and CAST from and to them, proved equal to those of `sem`.
use crate::lex::same;
#[cfg(verus_only)]
use crate::lex::{is_digit, number};
use crate::sem::*;
use crate::val::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

fn goes_on_exec(b: u8) -> (r: bool)
    ensures
        r == mid_char(b),
{
    0x80 <= b && b <= 0xbf
}

/// `v[j]` is whether `t LIKE` what is left of `p` from `j` on.
spec fn likes(v: Seq<bool>, t: Seq<u8>, p: Seq<u8>) -> bool {
    v.len() == p.len() + 1 && forall|j: int| 0 <= j <= p.len() ==> #[trigger] v[j] == like(t, p.skip(j))
}

/// The line for one byte more of the text, `t[0]`, from the line of `t.skip(1)` and that of the next character on.
fn like_line(Ghost(t): Ghost<Seq<u8>>, c: u8, p: &[u8], next: &Vec<bool>, chr: &Vec<bool>) -> (r: Vec<bool>)
    requires
        t.len() > 0,
        c == t[0],
        likes(next@, t.skip(1), p@),
        likes(chr@, skip_rest(t.skip(1)), p@),
    ensures
        likes(r@, t, p@),
{
    let n = p.len();
    let mut r: Vec<bool> = Vec::with_capacity(next.len());
    let mut k = 0;
    while k < next.len()
        invariant
            k <= next@.len(),
            r@.len() == k,
        decreases next@.len() - k,
    {
        r.push(false);
        k += 1;
    }
    let mut j = n;
    r.set(n, false);
    assert(p@.skip(n as int).len() == 0);
    while j > 0
        invariant
            j <= n,
            n == p@.len(),
            t.len() > 0,
            c == t[0],
            likes(next@, t.skip(1), p@),
            likes(chr@, skip_rest(t.skip(1)), p@),
            r@.len() == n + 1,
            forall|i: int| j <= i <= n ==> #[trigger] r@[i] == like(t, p@.skip(i)),
        decreases j,
    {
        let q = p[j - 1];
        let ghost w = p@.skip(j - 1);
        assert(w[0] == q);
        assert(w.skip(1) =~= p@.skip(j as int));
        let b = if q == 37 {
            r[j] || next[j - 1]
        } else if q == 95 {
            chr[j]
        } else {
            c == q && next[j]
        };
        assert(b == like(t, w));
        r.set(j - 1, b);
        j -= 1;
    }
    r
}

/// The line of the empty text: only `%` matches it.
fn like_last(p: &[u8]) -> (r: Vec<bool>)
    ensures
        likes(r@, Seq::empty(), p@),
{
    let n = p.len();
    let mut stars = n;
    let ghost none = Seq::<u8>::empty();
    assert(p@.skip(n as int).len() == 0);
    while stars > 0 && p[stars - 1] == 37
        invariant
            stars <= n,
            n == p@.len(),
            none == Seq::<u8>::empty(),
            forall|i: int| stars <= i <= n ==> #[trigger] like(none, p@.skip(i)),
        decreases stars,
    {
        assert(p@.skip(stars - 1).skip(1) =~= p@.skip(stars as int));
        assert(p@.skip(stars - 1)[0] == p@[stars - 1]);
        assert(like(none, p@.skip(stars as int)));
        assert(like(none, p@.skip(stars - 1)));
        stars -= 1;
    }
    let mut r: Vec<bool> = Vec::with_capacity(16);
    let mut j = 0;
    proof {
        if stars > 0 {
            lemma_no_star(p@, stars - 1);
        }
    }
    while j < n
        invariant
            j <= n,
            n == p@.len(),
            none == Seq::<u8>::empty(),
            r@.len() == j,
            forall|i: int| stars <= i <= n ==> #[trigger] like(none, p@.skip(i)),
            forall|i: int| 0 <= i < stars ==> !#[trigger] like(none, p@.skip(i)),
            forall|i: int| 0 <= i < j ==> #[trigger] r@[i] == like(none, p@.skip(i)),
        decreases n - j,
    {
        r.push(j >= stars);
        j += 1;
    }
    r.push(true);
    r
}

/// Before a byte that is no `%`, nothing matches the empty text.
proof fn lemma_no_star(p: Seq<u8>, k: int)
    requires
        0 <= k < p.len(),
        p[k] != 37,
    ensures
        forall|i: int| 0 <= i <= k ==> !#[trigger] like(Seq::empty(), p.skip(i)),
    decreases k,
{
    assert(p.skip(k)[0] == p[k]);
    assert forall|i: int| 0 <= i <= k implies !#[trigger] like(Seq::empty(), p.skip(i)) by {
        lemma_no_star_at(p, i, k);
    }
}

proof fn lemma_no_star_at(p: Seq<u8>, i: int, k: int)
    requires
        0 <= i <= k < p.len(),
        p[k] != 37,
    ensures
        !like(Seq::empty(), p.skip(i)),
    decreases k - i,
{
    assert(p.skip(i)[0] == p[i]);
    if i < k {
        assert(p.skip(i).skip(1) =~= p.skip(i + 1));
        lemma_no_star_at(p, i + 1, k);
    }
}

/// From the end of the text to its start, one line of the table of all its ends and all ends of the pattern at a time.
pub fn like_exec(t: &[u8], p: &[u8]) -> (r: bool)
    ensures
        r == like(t@, p@),
{
    let mut i = t.len();
    let mut next = like_last(p);
    let mut chr = like_last(p);
    assert(t@.skip(i as int) =~= Seq::empty());
    while i > 0
        invariant
            i <= t@.len(),
            likes(next@, t@.skip(i as int), p@),
            likes(chr@, skip_rest(t@.skip(i as int)), p@),
        decreases i,
    {
        let c = t[i - 1];
        let ghost w = t@.skip(i - 1);
        assert(w.skip(1) =~= t@.skip(i as int));
        assert(w[0] == c);
        let line = like_line(Ghost(w), c, p, &next, &chr);
        if !goes_on_exec(c) {
            chr = copy_line(&line);
        }
        next = line;
        i -= 1;
    }
    assert(t@.skip(0) =~= t@);
    assert(p@.skip(0) =~= p@);
    next[0]
}

fn copy_line(v: &Vec<bool>) -> (r: Vec<bool>)
    ensures
        r@ == v@,
{
    let mut r: Vec<bool> = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i += 1;
        assert(r@ =~= v@.take(i as int));
    }
    assert(v@.take(i as int) =~= v@);
    r
}

pub fn chars_exec(t: &[u8]) -> (r: usize)
    ensures
        r == chars(t@),
{
    let mut n: usize = 0;
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            n == chars(t@.take(i as int)),
            n <= i,
        decreases t@.len() - i,
    {
        assert(t@.take(i + 1).drop_last() =~= t@.take(i as int));
        if !goes_on_exec(t[i]) {
            n += 1;
        }
        i += 1;
    }
    assert(t@.take(i as int) =~= t@);
    n
}

/// `t` without the spaces at its start, at its end, or both.
pub fn trimmed(t: &[u8], left: bool, right: bool) -> (r: Vec<u8>)
    ensures
        r@ == {
            let s = if right { rtrim(t@) } else { t@ };
            if left { ltrim(s) } else { s }
        },
{
    let mut j = t.len();
    assert(t@.take(j as int) =~= t@);
    while right && j > 0 && t[j - 1] == 32
        invariant
            j <= t@.len(),
            right ==> rtrim(t@.take(j as int)) == rtrim(t@),
            !right ==> j == t@.len(),
        decreases j,
    {
        assert(t@.take(j as int).drop_last() =~= t@.take(j - 1));
        j -= 1;
    }
    let ghost s = t@.take(j as int);
    assert(s == if right { rtrim(t@) } else { t@ });
    let mut i = 0;
    assert(s.skip(0) =~= s);
    while left && i < j && t[i] == 32
        invariant
            i <= j <= t@.len(),
            s == t@.take(j as int),
            left ==> ltrim(s.skip(i as int)) == ltrim(s),
            !left ==> i == 0,
        decreases j - i,
    {
        assert(s.skip(i as int).skip(1) =~= s.skip(i + 1));
        i += 1;
    }
    let r = copy_bytes(slice_subrange(t, i, j));
    assert(r@ =~= s.skip(i as int));
    r
}

pub fn cat_exec(a: &[u8], b: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            Some(v) => text_or_long(a@ + b@) == Ok::<SVal, SqlErr>(Val::Text(v@)),
            None => text_or_long(a@ + b@) == Err::<SVal, SqlErr>(SqlErr::OutOfRange),
        },
{
    if a.len() > MAX_TEXT || b.len() > MAX_TEXT - a.len() {
        return None;
    }
    let mut v: Vec<u8> = Vec::with_capacity(a.len() + b.len());
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    assert(v@ =~= a@ + b@);
    Some(v)
}

/// The digits of `n`, after those that `v` has.
pub fn push_digits(v: &mut Vec<u8>, n: u64)
    ensures
        final(v)@ == old(v)@ + decimal(n as nat),
    decreases n,
{
    if n >= 10 {
        push_digits(v, n / 10);
    }
    v.push((48 + n % 10) as u8);
    assert(v@ =~= old(v)@ + decimal(n as nat));
}

pub fn signed_exec(i: i64) -> (r: Vec<u8>)
    ensures
        r@ == signed(i as int),
{
    let mut v: Vec<u8> = Vec::with_capacity(20);
    if i < 0 {
        v.push(b'-');
        push_digits(&mut v, (-(i as i128)) as u64);
    } else {
        push_digits(&mut v, i as u64);
    }
    assert(v@ =~= signed(i as int));
    v
}

/// More digits do not make a number less.
proof fn lemma_number_grows(acc: nat, s: Seq<u8>)
    ensures
        number(acc, s).0 >= acc,
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s[0]) {
        lemma_number_grows(acc * 10 + (s[0] - 48) as nat, s.skip(1));
    }
}

pub fn read_int_exec(t: &[u8]) -> (r: Result<i64, SqlErr>)
    ensures
        read_int(t@) == match r {
            Ok(i) => Ok::<SVal, SqlErr>(Val::Int(i)),
            Err(e) => Err(e),
        },
{
    let v = trimmed(t, true, true);
    let ghost s = v@;
    let neg = v.len() > 0 && v[0] == b'-';
    let mut i: usize = if neg || (v.len() > 0 && v[0] == b'+') { 1 } else { 0 };
    let ghost d = if i == 1 { s.skip(1) } else { s };
    if i >= v.len() {
        return Err(SqlErr::BadText);
    }
    // stays at this once it is too large
    let top: i128 = 0x1_0000_0000_0000_0000;
    let mut n: i128 = 0;
    assert(s.skip(i as int) =~= d);
    while i < v.len() && v[i] >= 48 && v[i] <= 57
        invariant
            i <= v@.len(),
            s == v@,
            top == 0x1_0000_0000_0000_0000,
            0 <= n <= top,
            n < top ==> number(0, d) == number(n as nat, s.skip(i as int)),
            n == top ==> number(0, d).0 >= top && number(0, d).1 == number(0, s.skip(i as int)).1,
        decreases v@.len() - i,
    {
        let ghost u = s.skip(i as int);
        let ghost n0 = n;
        proof {
            assert(u.skip(1) =~= s.skip(i + 1));
            assert(u[0] == s[i as int]);
        }
        let x = n * 10 + (v[i] - 48) as i128;
        if n < top {
            n = if x < top { x } else { top };
        }
        proof {
            let c = (u[0] - 48) as nat;
            lemma_number_grows((n0 * 10 + c) as nat, u.skip(1));
            lemma_number_rest((n0 * 10 + c) as nat, 0, u.skip(1));
            lemma_number_rest(c, 0, u.skip(1));
        }
        i += 1;
    }
    proof {
        assert(s.skip(i as int).len() == s.len() - i);
        if i < s.len() {
            assert(s.skip(i as int)[0] == s[i as int]);
        }
    }
    if i < v.len() {
        return Err(SqlErr::BadText);
    }
    let x = if neg { -n } else { n };
    if x < i64::MIN as i128 || x > i64::MAX as i128 {
        Err(SqlErr::OutOfRange)
    } else {
        Ok(x as i64)
    }
}

/// What follows a number does not depend on its value.
proof fn lemma_number_rest(a: nat, b: nat, s: Seq<u8>)
    ensures
        number(a, s).1 == number(b, s).1,
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s[0]) {
        lemma_number_rest(a * 10 + (s[0] - 48) as nat, b * 10 + (s[0] - 48) as nat, s.skip(1));
    }
}

pub fn read_bool_exec(t: &[u8]) -> (r: Result<bool, SqlErr>)
    ensures
        read_bool(t@) == match r {
            Ok(b) => Ok::<SVal, SqlErr>(Val::Bool(b)),
            Err(e) => Err(e),
        },
{
    let v = lower_exec(trimmed(t, true, true).as_slice());
    let s = v.as_slice();
    if same(s, b"true") || same(s, b"t") || same(s, b"1") {
        Ok(true)
    } else if same(s, b"false") || same(s, b"f") || same(s, b"0") {
        Ok(false)
    } else {
        Err(SqlErr::BadText)
    }
}

pub fn char_range_exec(t: &[u8], a: i128, b: i128) -> (r: Vec<u8>)
    ensures
        r@ == char_range(t@, a as int, b as int),
{
    let mut out: Vec<u8> = Vec::new();
    let mut n: usize = 0;
    let mut i = 0;
    assert(out@ =~= t@.take(0));
    while i < t.len()
        invariant
            i <= t@.len(),
            n == chars(t@.take(i as int)),
            n <= i,
            out@ == char_range(t@.take(i as int), a as int, b as int),
        decreases t@.len() - i,
    {
        assert(t@.take(i + 1).drop_last() =~= t@.take(i as int));
        if !goes_on_exec(t[i]) {
            n += 1;
        }
        if a <= n as i128 && (n as i128) < b {
            out.push(t[i]);
        }
        i += 1;
    }
    assert(t@.take(i as int) =~= t@);
    out
}

/// `p` stands in `t` at `i`.
fn stands(t: &[u8], i: usize, p: &[u8]) -> (r: bool)
    requires
        i + p@.len() <= t@.len(),
    ensures
        r == (t@.subrange(i as int, i + p@.len()) == p@),
{
    let ghost u = t@.subrange(i as int, i + p@.len());
    let len = t.len();
    let mut j = 0;
    while j < p.len()
        invariant
            len == t@.len(),
            j <= p@.len(),
            i + p@.len() <= t@.len(),
            u == t@.subrange(i as int, i + p@.len()),
            forall|x: int| 0 <= x < j ==> u[x] == #[trigger] p@[x],
        decreases p@.len() - j,
    {
        if t[i + j] != p[j] {
            assert(u[j as int] != p@[j as int]);
            return false;
        }
        j += 1;
    }
    assert(u =~= p@);
    true
}

pub fn replaced_exec(t: &[u8], a: &[u8], b: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            Some(v) => text_or_long(replaced(t@, a@, b@)) == Ok::<SVal, SqlErr>(Val::Text(v@)),
            None => text_or_long(replaced(t@, a@, b@)) == Err::<SVal, SqlErr>(SqlErr::OutOfRange),
        },
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    let ghost all = replaced(t@, a@, b@);
    assert(t@.skip(0) =~= t@);
    assert(out@ + all =~= all);
    if a.len() > 0 {
        while i < t.len() && a.len() <= t.len() - i
            invariant
                i <= t@.len(),
                a@.len() > 0,
                all == replaced(t@, a@, b@),
                all == out@ + replaced(t@.skip(i as int), a@, b@),
                out@.len() <= MAX_TEXT,
            decreases t@.len() - i,
        {
            let ghost u = t@.skip(i as int);
            let ghost o = out@;
            let ghost n = a@.len() as int;
            assert(u.take(n) =~= t@.subrange(i as int, i + n));
            if stands(t, i, a) {
                if b.len() > MAX_TEXT - out.len() {
                    assert(all.len() == o.len() + (b@.len() + replaced(u.skip(n), a@, b@).len()));
                    return None;
                }
                out.extend_from_slice(b);
                i += a.len();
                assert(u.skip(n) =~= t@.skip(i as int));
                assert(out@ =~= o + b@);
                assert(all =~= out@ + replaced(t@.skip(i as int), a@, b@));
            } else {
                if out.len() >= MAX_TEXT {
                    assert(all.len() == o.len() + (1 + replaced(u.skip(1), a@, b@).len()));
                    return None;
                }
                out.push(t[i]);
                i += 1;
                assert(u.skip(1) =~= t@.skip(i as int));
                assert(out@ =~= o + seq![u[0]]);
                assert(all =~= out@ + replaced(t@.skip(i as int), a@, b@));
            }
        }
    }
    assert(replaced(t@.skip(i as int), a@, b@) == t@.skip(i as int));
    let last = slice_subrange(t, i, t.len());
    assert(last@ =~= t@.skip(i as int));
    cat_exec(out.as_slice(), last)
}

pub fn lower_exec(t: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == t@.map_values(|b: u8| lower(b)),
{
    let mut r: Vec<u8> = Vec::with_capacity(t.len());
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == lower(t@[j]),
        decreases t@.len() - i,
    {
        let b = t[i];
        r.push(if 65 <= b && b <= 90 { b + 32 } else { b });
        i += 1;
    }
    assert(r@ =~= t@.map_values(|b: u8| lower(b)));
    r
}

pub fn upper_exec(t: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == t@.map_values(|b: u8| upper(b)),
{
    let mut r: Vec<u8> = Vec::with_capacity(t.len());
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == upper(t@[j]),
        decreases t@.len() - i,
    {
        let b = t[i];
        r.push(if 97 <= b && b <= 122 { b - 32 } else { b });
        i += 1;
    }
    assert(r@ =~= t@.map_values(|b: u8| upper(b)));
    r
}

} // verus!
