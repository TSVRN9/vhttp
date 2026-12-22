//! The texts `claim` pins: a selftest's steps and their total (`total`, `pinned_total`), and a cost line as
//! `tools/ct-driver/expected-cost.txt` writes its verdict (`verdict_spec`). Each spec fn has its exec fn beside it.
use crate::json::bytes_eq;
use crate::policy::{split_exec, starts_pub, sub, words_exec};
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts, words_from};
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::text::{copy, put};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ numbers

/// `s` holds no space.
pub open spec fn nosp(s: Seq<u8>) -> bool { forall|i: int| 0 <= i < s.len() ==> s[i] != 32u8 }

pub open spec fn digit(c: u8) -> bool { 48 <= c && c <= 57 }

pub open spec fn is_num(s: Seq<u8>) -> bool { s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> digit(#[trigger] s[i]) }

/// The number the digits `s` say.
pub open spec fn num(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (num(s.drop_last()) * 10 + (s.last() - 48)) as nat }
}

pub open spec fn tail(s: Seq<u8>, a: int) -> Seq<u8> { s.subrange(a, s.len() as int) }

pub fn has_space(s: &[u8], a: usize) -> (r: bool)
    requires a <= s@.len(),
    ensures !r ==> nosp(s@.subrange(a as int, s@.len() as int)),
{
    let mut i = a;
    while i < s.len()
        invariant a <= i <= s@.len(), forall|k: int| a <= k < i ==> s@[k] != 32u8,
        decreases s.len() - i,
    {
        if s[i] == 32 { return true; }
        i += 1;
    }
    false
}

fn digit_x(c: u8) -> (r: bool) ensures r == digit(c) { 48 <= c && c <= 57 }

pub fn all_digits(s: &[u8], a: usize) -> (r: bool)
    ensures r ==> a < s@.len() && is_num(tail(s@, a as int)),
{
    if a >= s.len() { return false; }
    let mut i = a;
    while i < s.len()
        invariant a <= i <= s@.len(), forall|k: int| a <= k < i ==> digit(#[trigger] s@[k]),
        decreases s.len() - i,
    {
        if !digit_x(s[i]) { return false; }
        i += 1;
    }
    true
}

/// The number the bytes of `s` from `a` on say; `None` if they are not digits, or past `u64`.
pub fn number(s: &[u8], a: usize) -> (r: Option<u64>)
    ensures r matches Some(n) ==> a < s@.len() && is_num(tail(s@, a as int)) && num(tail(s@, a as int)) == n,
{
    if !all_digits(s, a) { return None; }
    let mut n: u64 = 0;
    let mut i = a;
    proof { assert(s@.subrange(a as int, a as int) =~= Seq::<u8>::empty()); }
    while i < s.len()
        invariant a <= i <= s@.len(), a < s@.len(), is_num(tail(s@, a as int)), n == num(s@.subrange(a as int, i as int)),
        decreases s.len() - i,
    {
        proof {
            assert(digit(tail(s@, a as int)[i - a]));
            assert(s@.subrange(a as int, i + 1).drop_last() =~= s@.subrange(a as int, i as int));
        }
        let m = match n.checked_mul(10) { Some(m) => m, None => { return None; } };
        n = match m.checked_add((s[i] - 48) as u64) { Some(m) => m, None => { return None; } };
        i += 1;
    }
    Some(n)
}

// ------------------------------------------------------------------ the steps

/// The steps of selftest line `pass <path> steps=<n>` or `pass <path> panic` (none), `None` for another line.
pub open spec fn steps_of(l: Seq<u8>) -> Option<nat> {
    let ws = split(l, 32u8);
    if ws.len() != 3 { None } else if ws[2] == b"panic"@ { Some(0) }
    else if starts(ws[2], b"steps="@) && is_num(tail(ws[2], 6)) { Some(num(tail(ws[2], 6))) } else { None }
}

/// The steps of lines `ls` in all, `None` if one is no such line.
pub open spec fn total(ls: Seq<Seq<u8>>) -> Option<nat>
    decreases ls.len(),
{
    if ls.len() == 0 { Some(0) } else {
        match (total(ls.drop_last()), steps_of(ls.last())) { (Some(a), Some(b)) => Some(a + b), _ => None }
    }
}

fn steps_of_x(l: &Vec<u8>) -> (r: Option<u64>)
    ensures r matches Some(n) ==> steps_of(l@) == Some(n as nat),
{
    let ws = split_exec(l.as_slice(), 32u8);
    proof { assert(views(ws@).len() == ws@.len()); }
    if ws.len() != 3 { return None; }
    proof { assert(views(ws@)[2] == ws@[2]@); }
    if bytes_eq(ws[2].as_slice(), b"panic") { return Some(0); }
    if !starts_pub(&ws[2], b"steps=") { return None; }
    number(ws[2].as_slice(), 6)
}

/// `total`; `Err` holds the line it stopped at.
pub fn total_x(ls: &Vec<Vec<u8>>) -> (r: Result<u64, Vec<u8>>)
    ensures r matches Ok(n) ==> total(views(ls@)) == Some(n as nat),
{
    let ghost v = views(ls@);
    let mut n: u64 = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), total(v.subrange(0, k as int)) == Some(n as nat),
        decreases ls.len() - k,
    {
        proof { assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k as int)); assert(v[k as int] == ls@[k as int]@); }
        let s = match steps_of_x(&ls[k]) { Some(s) => s, None => { return Err(copy(&ls[k])); } };
        n = match n.checked_add(s) { Some(m) => m, None => { return Err(copy(&ls[k])); } };
        k += 1;
    }
    proof { assert(v.subrange(0, ls@.len() as int) =~= v); }
    Ok(n)
}

/// `l` is a line `<c> <word>`.
pub open spec fn pin_line(l: Seq<u8>, c: Seq<u8>) -> bool { words_from(l, 0).len() == 2 && words_from(l, 0)[0] == c }

/// `step-budget.txt`'s lines `ls` pin `n` for run `c`: there is a line `<c> <n>`, and every line `<c> <word>` says `n`.
pub open spec fn pinned_total(ls: Seq<Seq<u8>>, c: Seq<u8>, n: nat) -> bool {
    &&& exists|k: int| 0 <= k < ls.len() && pin_line(#[trigger] ls[k], c)
    &&& forall|k: int| 0 <= k < ls.len() && pin_line(#[trigger] ls[k], c) ==> is_num(words_from(ls[k], 0)[1]) && num(words_from(ls[k], 0)[1]) == n
}

pub fn pinned_total_x(ls: &Vec<Vec<u8>>, c: &[u8], n: u64) -> (r: bool)
    ensures r ==> pinned_total(views(ls@), c@, n as nat),
{
    let ghost v = views(ls@);
    let mut found = false;
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@),
            found ==> exists|j: int| 0 <= j < v.len() && pin_line(#[trigger] v[j], c@),
            forall|j: int| 0 <= j < k && pin_line(#[trigger] v[j], c@) ==> is_num(words_from(v[j], 0)[1]) && num(words_from(v[j], 0)[1]) == n,
        decreases ls.len() - k,
    {
        let ws = words_exec(ls[k].as_slice());
        proof {
            assert(v[k as int] == ls@[k as int]@);
            assert(views(ws@).len() == ws@.len());
            assert(forall|z: int| 0 <= z < ws@.len() ==> views(ws@)[z] == ws@[z]@);
        }
        if ws.len() == 2 && bytes_eq(ws[0].as_slice(), c) {
            match number(ws[1].as_slice(), 0) {
                Some(m) => { if m != n { return false; } },
                None => { return false; },
            }
            proof { assert(tail(ws@[1]@, 0) =~= ws@[1]@); assert(pin_line(v[k as int], c@)); }
            found = true;
        }
        k += 1;
    }
    found
}

// ------------------------------------------------------------------ the cost verdicts

/// Where the digits that end at `i` start.
pub open spec fn digits_at(w: Seq<u8>, i: int) -> int
    decreases i,
{
    if 0 < i && digit(w[i - 1]) { digits_at(w, i - 1) } else { i }
}

/// `w` without a trailing `(<digits>)`: an index into the closure's own numbering.
pub open spec fn no_index(w: Seq<u8>) -> Seq<u8> {
    let n = w.len() as int;
    let i = digits_at(w, n - 1);
    if n < 3 || w[n - 1] != 41u8 || i <= 0 || i == n - 1 || w[i - 1] != 40u8 { w } else { w.subrange(0, i - 1) }
}

/// The first byte of `w` at or after `i` that is no digit.
pub open spec fn past_digits(w: Seq<u8>, i: int) -> int
    decreases w.len() - i,
{
    if 0 <= i < w.len() && digit(w[i]) { past_digits(w, i + 1) } else { i }
}

/// Monomial `w`'s atoms after a space: `w` without its coefficient, nothing for a constant.
pub open spec fn atoms(w: Seq<u8>) -> Seq<u8> {
    let i = past_digits(w, 0);
    if i >= w.len() { seq![] } else if i > 0 && w[i] == 42u8 { b" "@ + tail(w, i + 1) } else { b" "@ + w }
}

/// The atoms of the monomials of words `ws` from `k` on, `mono` the words of the current one before `k`. The words `+`
/// part them (a `sat(a - b)` atom holds spaces).
pub open spec fn monos(ws: Seq<Seq<u8>>, k: int, mono: Seq<u8>) -> Seq<u8>
    decreases ws.len() - k,
{
    if k >= ws.len() { atoms(mono) } else if ws[k] == b"+"@ { atoms(mono) + monos(ws, k + 1, seq![]) }
    else { monos(ws, k + 1, (if mono.len() > 0 { mono + b" "@ } else { mono }) + ws[k]) }
}

/// Words `ws` from `k` on, each after a space.
pub open spec fn rest(ws: Seq<Seq<u8>>, k: int) -> Seq<u8>
    decreases ws.len() - k,
{
    if k >= ws.len() { seq![] } else { b" "@ + ws[k] + rest(ws, k + 1) }
}

/// A cost line as `expected-cost.txt` pins it: `bounded <path> deg=<d>` and its non-constant monomials' atoms, without
/// coefficients (the words from the sixth on: `deg=<d> steps <= <mono> + <mono> ..`); `none <path> <Why>` without a first
/// error's text or an index into the closure's own numbering; any other line whole.
pub open spec fn verdict_spec(l: Seq<u8>) -> Seq<u8> {
    let ws = words_from(l, 0);
    if ws.len() < 3 { l }
    else if ws[0] == b"bounded"@ { ws[0] + b" "@ + ws[1] + b" "@ + ws[2] + monos(ws, 5, seq![]) }
    else if ws[0] == b"none"@ {
        ws[0] + b" "@ + ws[1] + b" "@ + no_index(ws[2]) + if ws[2] == b"Unsupported"@ || ws[2] == b"Unresolved"@ { seq![] } else { rest(ws, 3) }
    } else { l }
}

fn no_index_x(w: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == no_index(w@),
{
    let n = w.len();
    if n < 3 || w[n - 1] != 41 { return copy(w); }
    let mut i: usize = n - 1;
    while i > 0 && digit_x(w[i - 1])
        invariant i <= n - 1, n == w@.len(), digits_at(w@, n - 1) == digits_at(w@, i as int),
        decreases i,
    {
        i -= 1;
    }
    if i == 0 || i == n - 1 || w[i - 1] != 40 { return copy(w); }
    sub(w.as_slice(), 0, i - 1)
}

/// Appends `atoms(w)` to `out`.
fn put_atoms(out: &mut Vec<u8>, w: &Vec<u8>)
    ensures final(out)@ == old(out)@ + atoms(w@),
{
    let ghost o = out@;
    let mut i: usize = 0;
    while i < w.len() && digit_x(w[i])
        invariant i <= w@.len(), past_digits(w@, 0) == past_digits(w@, i as int),
        decreases w.len() - i,
    {
        i += 1;
    }
    if i == w.len() { proof { assert(out@ =~= o + atoms(w@)); } return; }
    put(out, b" ");
    if i > 0 && w[i] == 42 {
        let t = sub(w.as_slice(), i + 1, w.len());
        put(out, t.as_slice());
    } else {
        put(out, w.as_slice());
    }
    proof { assert(out@ =~= o + atoms(w@)); }
}

/// Appends `monos(ws, 5, [])` to `out`.
fn put_monos(out: &mut Vec<u8>, ws: &Vec<Vec<u8>>)
    ensures final(out)@ == old(out)@ + monos(views(ws@), 5, seq![]),
{
    let ghost v = views(ws@);
    let ghost goal = out@ + monos(v, 5, seq![]);
    let mut k: usize = 5;
    let mut mono: Vec<u8> = Vec::new();
    proof { assert(mono@ =~= seq![]); }
    while k < ws.len()
        invariant 5 <= k, v == views(ws@), goal == out@ + monos(v, k as int, mono@),
        decreases ws.len() - k,
    {
        proof { assert(v[k as int] == ws@[k as int]@); }
        let ghost (o, m) = (out@, mono@);
        if bytes_eq(ws[k].as_slice(), b"+") {
            put_atoms(out, &mono);
            mono = Vec::new();
            proof { assert(mono@ =~= seq![]); assert(o + (atoms(m) + monos(v, k + 1, seq![])) =~= out@ + monos(v, k + 1, seq![])); }
        } else {
            if mono.len() > 0 { put(&mut mono, b" "); }
            put(&mut mono, ws[k].as_slice());
        }
        k += 1;
    }
    put_atoms(out, &mono);
}

/// Appends `rest(ws, 3)` to `out`.
fn put_rest(out: &mut Vec<u8>, ws: &Vec<Vec<u8>>)
    ensures final(out)@ == old(out)@ + rest(views(ws@), 3),
{
    let ghost v = views(ws@);
    let ghost goal = out@ + rest(v, 3);
    let mut k: usize = 3;
    while k < ws.len()
        invariant 3 <= k, v == views(ws@), goal == out@ + rest(v, k as int),
        decreases ws.len() - k,
    {
        let ghost o = out@;
        put(out, b" ");
        put(out, ws[k].as_slice());
        proof {
            assert(v[k as int] == ws@[k as int]@);
            assert(o + (b" "@ + v[k as int] + rest(v, k + 1)) =~= out@ + rest(v, k + 1));
        }
        k += 1;
    }
    proof { assert(out@ + rest(v, k as int) =~= out@); }
}

pub fn verdict(l: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == verdict_spec(l@),
{
    let ws = words_exec(l.as_slice());
    let ghost v = views(ws@);
    proof { assert(v.len() == ws@.len()); assert(forall|z: int| 0 <= z < ws@.len() ==> v[z] == ws@[z]@); }
    if ws.len() < 3 { return copy(l); }
    let bounded = bytes_eq(ws[0].as_slice(), b"bounded");
    if !bounded && !bytes_eq(ws[0].as_slice(), b"none") { return copy(l); }
    let mut out = copy(&ws[0]);
    put(&mut out, b" ");
    put(&mut out, ws[1].as_slice());
    put(&mut out, b" ");
    if bounded {
        put(&mut out, ws[2].as_slice());
        put_monos(&mut out, &ws);
        return out;
    }
    let w = no_index_x(&ws[2]);
    put(&mut out, w.as_slice());
    if !bytes_eq(ws[2].as_slice(), b"Unsupported") && !bytes_eq(ws[2].as_slice(), b"Unresolved") { put_rest(&mut out, &ws); }
    proof { assert(out@ =~= verdict_spec(l@)); }
    out
}

/// The nonempty lines of `ls`.
pub open spec fn full(ls: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { full(ls.drop_last()) + if ls.last().len() > 0 { seq![ls.last()] } else { Seq::<Seq<u8>>::empty() } }
}

/// The verdicts of the nonempty lines of `ls`.
pub open spec fn texts(ls: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { texts(ls.drop_last()) + if ls.last().len() > 0 { seq![verdict_spec(ls.last())] } else { Seq::<Seq<u8>>::empty() } }
}

pub fn full_x(ls: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == full(views(ls@)),
{
    let ghost v = views(ls@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), views(out@) =~= full(v.subrange(0, k as int)),
        decreases ls.len() - k,
    {
        proof { assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k as int)); assert(v[k as int] == ls@[k as int]@); }
        let ghost o = views(out@);
        if ls[k].len() > 0 { out.push(copy(&ls[k])); proof { assert(views(out@) =~= o + seq![v[k as int]]); } }
        k += 1;
    }
    proof { assert(v.subrange(0, ls@.len() as int) =~= v); }
    out
}

fn less(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        decreases a.len() - i,
    {
        if a[i] != b[i] { return a[i] < b[i]; }
        i += 1;
    }
    a.len() < b.len()
}

/// Inserts `x` into `v`, which is kept sorted bytewise (the pin file's order; the claim is about the lines, not it).
fn insert(v: &mut Vec<Vec<u8>>, x: Vec<u8>)
    ensures views(final(v)@).to_multiset() == views(old(v)@).to_multiset().insert(x@),
{
    let ghost o = v@;
    let ghost xv = x@;
    let mut k: usize = 0;
    while k < v.len() && less(&v[k], &x)
        invariant k <= v@.len(), v@ == o, x@ == xv,
        decreases v.len() - k,
    {
        k += 1;
    }
    v.insert(k, x);
    proof {
        assert(views(v@) =~= views(o).insert(k as int, xv));
        vstd::seq_lib::to_multiset_insert(views(o), k as int, xv);
    }
}

/// Inserts the verdicts of the nonempty lines of `ls` into `got`; `g` is what it holds, in some order.
fn add_texts(got: &mut Vec<Vec<u8>>, ls: &Vec<Vec<u8>>, Ghost(g): Ghost<Seq<Seq<u8>>>)
    requires views(old(got)@).to_multiset() == g.to_multiset(),
    ensures views(final(got)@).to_multiset() == (g + texts(views(ls@))).to_multiset(),
{
    let ghost v = views(ls@);
    let mut k: usize = 0;
    proof { assert(g + texts(v.subrange(0, 0)) =~= g); }
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), views(got@).to_multiset() == (g + texts(v.subrange(0, k as int))).to_multiset(),
        decreases ls.len() - k,
    {
        let ghost a = texts(v.subrange(0, k as int));
        proof { assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k as int)); assert(v[k as int] == ls@[k as int]@); }
        if ls[k].len() > 0 {
            let x = verdict(&ls[k]);
            let ghost xv = x@;
            insert(got, x);
            proof {
                vstd::seq_lib::to_multiset_build(g + a, xv);
                assert((g + a).push(xv) =~= g + texts(v.subrange(0, k + 1)));
            }
        } else {
            proof { assert(g + a =~= g + texts(v.subrange(0, k + 1))); }
        }
        k += 1;
    }
    proof { assert(v.subrange(0, ls@.len() as int) =~= v); }
}

/// The verdicts of three reports' lines, sorted.
pub fn texts_x(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>, c: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures views(r@).to_multiset() == (texts(views(a@)) + texts(views(b@)) + texts(views(c@))).to_multiset(),
{
    let mut got: Vec<Vec<u8>> = Vec::new();
    let ghost e = Seq::<Seq<u8>>::empty();
    proof { assert(views(got@) =~= e); }
    add_texts(&mut got, a, Ghost(e));
    proof { assert(e + texts(views(a@)) =~= texts(views(a@))); }
    add_texts(&mut got, b, Ghost(texts(views(a@))));
    add_texts(&mut got, c, Ghost(texts(views(a@)) + texts(views(b@))));
    got
}

} // verus!
