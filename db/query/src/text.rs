//! LIKE and the functions of texts, proved equal to `sem::like`, `sem::chars`, `sem::lower` and `sem::upper`.
#[cfg(verus_only)]
use crate::sem::*;
use vstd::prelude::*;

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
