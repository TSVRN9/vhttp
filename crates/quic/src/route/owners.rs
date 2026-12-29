//! An exact ordered set of nine-word keys, for the shell's index of reset tokens by (address, token, connection): one
//! balanced search tree (AVL) over arrays reserved whole in `new`, a key of 72 bytes and a link word of 4 a slot, at most
//! `cap()` keys, so of height at most 19. Links are slot numbers, freed slots are chained through their links, and nothing
//! is allocated after `new`. A key is put once however often it is put, and `first_under` gives the least last word under
//! the other eight.
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::capvec::{CapVec, Plain};

verus! {

/// Words in a key.
pub const WORDS: usize = 9;

/// Slots; also the link that names none.
pub const CAP: usize = 13056;

/// The radix of a link word: the slots and "none".
pub const RADIX: u32 = 13057;

/// The bytes of a slot's key and of its link, at most (rustc checks both below).
pub const KEY_BYTES: usize = 72;

pub const LINK_BYTES: usize = 4;

/// The bytes of the struct itself, at most.
pub const HEAD_BYTES: usize = 128;

/// The most keys the set holds.
pub open spec fn cap() -> nat {
    CAP as nat
}

/// The shape of the tree: a node holds its two children (a sequence, so that no ghost term makes a box, which textgate
/// would count as a buffer) and its slot.
pub enum Sh {
    Nil,
    Node(Seq<Sh>, int),
}

/// The node of slot `i` over `l` and `r`.
pub closed spec fn node(l: Sh, i: int, r: Sh) -> Sh {
    Sh::Node(seq![l, r], i)
}

/// The set: `keys[i]` and `links[i]` are slot `i`'s; a link word packs the subtree's height and its two children.
pub struct Trie {
    keys: Vec<[u64; 9]>,
    links: Vec<u32>,
    root: usize,
    free: usize,
    top: usize,
    len: usize,
    sh: Ghost<Sh>,
    fl: Ghost<Seq<int>>,
}

// ---- order ----
/// Words compared from the first: negative, zero, positive.
pub closed spec fn lex(a: Seq<u64>, b: Seq<u64>) -> int
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        0
    } else if a[0] < b[0] {
        -1
    } else if a[0] > b[0] {
        1
    } else {
        lex(a.skip(1), b.skip(1))
    }
}

proof fn lemma_lex_eq(a: Seq<u64>, b: Seq<u64>)
    requires
        a.len() == b.len(),
    ensures
        lex(a, b) == 0 <==> a == b,
        lex(a, b) == -lex(b, a),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a =~= b);
    } else {
        lemma_lex_eq(a.skip(1), b.skip(1));
        if a[0] == b[0] {
            if a.skip(1) == b.skip(1) {
                assert(a =~= b) by {
                    assert forall|i: int| 0 < i < a.len() implies a[i] == b[i] by {
                        assert(a[i] == a.skip(1)[i - 1]);
                        assert(b[i] == b.skip(1)[i - 1]);
                    }
                }
            }
        }
    }
}

proof fn lemma_lex_trans(a: Seq<u64>, b: Seq<u64>, c: Seq<u64>)
    requires
        a.len() == b.len(),
        b.len() == c.len(),
        lex(a, b) <= 0,
        lex(b, c) <= 0,
    ensures
        lex(a, c) <= 0,
        lex(a, b) < 0 || lex(b, c) < 0 ==> lex(a, c) < 0,
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_lex_trans(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// The first place where two differ decides.
proof fn lemma_lex_at(a: Seq<u64>, b: Seq<u64>, j: int)
    requires
        a.len() == b.len(),
        0 <= j < a.len(),
        forall|i: int| 0 <= i < j ==> a[i] == b[i],
    ensures
        a[j] < b[j] ==> lex(a, b) < 0,
        a[j] > b[j] ==> lex(a, b) > 0,
    decreases j,
{
    if j > 0 {
        assert(a[0] == b[0]);
        assert forall|i: int| 0 <= i < j - 1 implies a.skip(1)[i] == b.skip(1)[i] by {
            assert(a[i + 1] == b[i + 1]);
        }
        lemma_lex_at(a.skip(1), b.skip(1), j - 1);
    }
}

fn cmp(a: &[u64; 9], b: &[u64; 9], Tracked(bud): Tracked<&mut Budget>) -> (r: i8)
    requires
        old(bud).n() >= 10,
    ensures
        r < 0 <==> lex(a@, b@) < 0,
        r == 0 <==> lex(a@, b@) == 0,
        r == 0 <==> a@ == b@,
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 10 <= final(bud).n() <= old(bud).n(),
{
    proof {
        lemma_lex_eq(a@, b@);
    }
    tick(Tracked(bud), 1);
    let mut j: usize = 0;
    while j < 9
        invariant
            j <= 9,
            a@.len() == 9,
            b@.len() == 9,
            forall|i: int| 0 <= i < j ==> a@[i] == b@[i],
            lex(a@, b@) == 0 <==> a@ == b@,
            bud.asked() == old(bud).asked(),
            bud.n() == old(bud).n() - 1 - j,
            old(bud).n() >= 10,
        decreases 9 - j,
    {
        tick(Tracked(bud), 1);
        if a[j] != b[j] {
            proof {
                lemma_lex_at(a@, b@, j as int);
            }
            return if a[j] < b[j] { -1 } else { 1 };
        }
        j = j + 1;
    }
    assert(a@ =~= b@);
    0
}

// ---- shapes ----
pub closed spec fn ht(s: Sh) -> nat
    decreases s,
{
    match s {
        Sh::Nil => 0,
        Sh::Node(k, _) => if k.len() == 2 {
            1 + if ht(k[0]) >= ht(k[1]) { ht(k[0]) } else { ht(k[1]) }
        } else {
            0
        },
    }
}

/// The slots in key order.
pub closed spec fn ino(s: Sh) -> Seq<int>
    decreases s,
{
    match s {
        Sh::Nil => Seq::empty(),
        Sh::Node(k, i) => if k.len() == 2 {
            ino(k[0]) + seq![i] + ino(k[1])
        } else {
            Seq::empty()
        },
    }
}

pub closed spec fn balanced(s: Sh) -> bool
    decreases s,
{
    match s {
        Sh::Nil => true,
        Sh::Node(k, _) => k.len() == 2 ==> ht(k[0]) <= ht(k[1]) + 1 && ht(k[1]) <= ht(k[0]) + 1 && balanced(k[0]) && balanced(k[1]),
    }
}

/// The link that names a shape's root.
pub closed spec fn rt(s: Sh) -> int {
    match s {
        Sh::Nil => CAP as int,
        Sh::Node(_, i) => i,
    }
}

spec fn w_ht(w: u32) -> int {
    w as int / (RADIX as int * RADIX as int)
}

spec fn w_left(w: u32) -> int {
    (w as int / RADIX as int) % RADIX as int
}

spec fn w_right(w: u32) -> int {
    w as int % RADIX as int
}

/// The links hold the shape.
spec fn rep(s: Sh, lk: Seq<u32>) -> bool
    decreases s,
{
    match s {
        Sh::Nil => true,
        Sh::Node(k, i) => {
            &&& k.len() == 2
            &&& 0 <= i < CAP
            &&& i < lk.len()
            &&& w_ht(lk[i]) == ht(s)
            &&& w_left(lk[i]) == rt(k[0])
            &&& w_right(lk[i]) == rt(k[1])
            &&& rep(k[0], lk)
            &&& rep(k[1], lk)
        },
    }
}

/// No slot twice.
#[verifier::opaque]
spec fn nd(s: Seq<int>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> #[trigger] s[a] != #[trigger] s[b]
}

/// Nothing outside `s` was written.
spec fn framed(a: Seq<u32>, b: Seq<u32>, s: Seq<int>) -> bool {
    &&& a.len() == b.len()
    &&& forall|m: int| 0 <= m < a.len() && !s.contains(m) ==> #[trigger] b[m] == a[m]
}

proof fn lemma_nd_parts(a: Seq<int>, i: int, b: Seq<int>)
    requires
        nd(a + seq![i] + b),
    ensures
        nd(a),
        nd(b),
        !a.contains(i),
        !b.contains(i),
        forall|x: int| a.contains(x) ==> !#[trigger] b.contains(x),
{
    reveal(nd);
    let s = a + seq![i] + b;
    assert forall|x: int, y: int| 0 <= x < y < a.len() implies #[trigger] a[x] != #[trigger] a[y] by {
        assert(s[x] == a[x] && s[y] == a[y]);
    }
    assert forall|x: int, y: int| 0 <= x < y < b.len() implies #[trigger] b[x] != #[trigger] b[y] by {
        assert(s[a.len() + 1 + x] == b[x] && s[a.len() + 1 + y] == b[y]);
    }
    if a.contains(i) {
        let x = choose|x: int| 0 <= x < a.len() && a[x] == i;
        assert(s[x] == i && s[a.len() as int] == i);
    }
    if b.contains(i) {
        let y = choose|y: int| 0 <= y < b.len() && b[y] == i;
        assert(s[a.len() + 1 + y] == i && s[a.len() as int] == i);
    }
    assert forall|x: int| a.contains(x) implies !#[trigger] b.contains(x) by {
        if b.contains(x) {
            let p = choose|p: int| 0 <= p < a.len() && a[p] == x;
            let q = choose|q: int| 0 <= q < b.len() && b[q] == x;
            assert(s[p] == x && s[a.len() + 1 + q] == x);
        }
    }
}

proof fn lemma_has3(a: Seq<int>, i: int, b: Seq<int>)
    ensures
        forall|x: int| #[trigger] (a + seq![i] + b).contains(x) <==> a.contains(x) || x == i || b.contains(x),
{
    let s = a + seq![i] + b;
    assert forall|x: int| #[trigger] s.contains(x) <==> a.contains(x) || x == i || b.contains(x) by {
        if s.contains(x) {
            let p = choose|p: int| 0 <= p < s.len() && s[p] == x;
            if p < a.len() {
                assert(a[p] == x);
            } else if p > a.len() {
                assert(b[p - a.len() - 1] == x);
            }
        }
        if a.contains(x) {
            let p = choose|p: int| 0 <= p < a.len() && a[p] == x;
            assert(s[p] == x);
        }
        if x == i {
            assert(s[a.len() as int] == x);
        }
        if b.contains(x) {
            let p = choose|p: int| 0 <= p < b.len() && b[p] == x;
            assert(s[a.len() + 1 + p] == x);
        }
    }
}

/// A write outside a shape leaves it held.
proof fn lemma_rep_framed(s: Sh, a: Seq<u32>, b: Seq<u32>, w: Seq<int>)
    requires
        rep(s, a),
        framed(a, b, w),
        forall|x: int| #[trigger] ino(s).contains(x) ==> !w.contains(x),
    ensures
        rep(s, b),
    decreases s,
{
    if let Sh::Node(k, i) = s {
        let (l, r) = (k[0], k[1]);
        lemma_has3(ino(l), i, ino(r));
        assert(ino(s).contains(i));
        assert forall|x: int| #[trigger] ino(l).contains(x) implies !w.contains(x) by {
            assert(ino(s).contains(x));
        }
        assert forall|x: int| #[trigger] ino(r).contains(x) implies !w.contains(x) by {
            assert(ino(s).contains(x));
        }
        lemma_rep_framed(l, a, b, w);
        lemma_rep_framed(r, a, b, w);
    }
}

proof fn lemma_pack(h: int, l: int, r: int)
    requires
        0 <= h <= 24,
        0 <= l <= CAP,
        0 <= r <= CAP,
    ensures
        ({
            let w = h * 170485249 + l * 13057 + r;
            &&& 0 <= w <= u32::MAX
            &&& w_ht(w as u32) == h
            &&& w_left(w as u32) == l
            &&& w_right(w as u32) == r
        }),
{
    let w = h * 170485249 + l * 13057 + r;
    assert(RADIX as int * RADIX as int == 170485249) by (compute_only);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w, 170485249, h, l * 13057 + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w, 13057, h * 13057 + l, r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(h * 13057 + l, 13057, h, l);
}

/// The fewest slots of a balanced shape of height `h`.
spec fn fewest(h: nat) -> nat
    decreases h,
{
    if h == 0 {
        0
    } else if h == 1 {
        1
    } else {
        fewest((h - 1) as nat) + fewest((h - 2) as nat) + 1
    }
}

proof fn lemma_fewest_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        fewest(a) <= fewest(b),
    decreases b,
{
    if a < b {
        lemma_fewest_mono(a, (b - 1) as nat);
        assert(fewest((b - 1) as nat) <= fewest(b));
    }
}

proof fn lemma_fewest(s: Sh)
    requires
        balanced(s),
    ensures
        fewest(ht(s)) <= ino(s).len(),
    decreases s,
{
    if let Sh::Node(k, _) = s {
        if k.len() == 2 {
            let (l, r) = (k[0], k[1]);
            lemma_fewest(l);
            lemma_fewest(r);
            let h = ht(s);
            if h >= 2 {
                let lo = (h - 2) as nat;
                lemma_fewest_mono(lo, ht(l));
                lemma_fewest_mono(lo, ht(r));
            }
        }
    }
}

proof fn lemma_low(s: Sh)
    requires
        balanced(s),
        ino(s).len() <= CAP,
    ensures
        ht(s) <= 19,
{
    lemma_fewest(s);
    if ht(s) >= 20 {
        lemma_fewest_mono(20, ht(s));
        assert(fewest(20) == 17710) by (compute_only);
    }
}

// ---- relinking ----
fn height(lk: &Vec<u32>, i: usize, Ghost(s): Ghost<Sh>) -> (r: u32)
    requires
        rep(s, lk@),
        i == rt(s),
    ensures
        r == ht(s),
{
    if i == CAP {
        0
    } else {
        assert(RADIX * RADIX == 170485249) by (compute_only);
        lk[i] / (RADIX * RADIX)
    }
}

fn left(lk: &Vec<u32>, i: usize) -> (r: usize)
    requires
        i < lk@.len(),
    ensures
        r == w_left(lk@[i as int]),
{
    ((lk[i] / RADIX) % RADIX) as usize
}

fn right(lk: &Vec<u32>, i: usize) -> (r: usize)
    requires
        i < lk@.len(),
    ensures
        r == w_right(lk@[i as int]),
{
    (lk[i] % RADIX) as usize
}

/// Writes slot `i` as the node over `l` and `r`.
fn mk(lk: &mut Vec<u32>, li: usize, i: usize, ri: usize, Ghost(l): Ghost<Sh>, Ghost(r): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (t: Ghost<Sh>)
    requires
        rep(l, old(lk)@),
        rep(r, old(lk)@),
        li == rt(l),
        ri == rt(r),
        i < CAP,
        old(lk)@.len() == CAP,
        !ino(l).contains(i as int),
        !ino(r).contains(i as int),
        ht(l) <= 22,
        ht(r) <= 22,
        old(bud).n() >= 1,
    ensures
        t@ == node(l, i as int, r),
        rep(t@, final(lk)@),
        rt(t@) == i,
        ino(t@) == ino(l) + seq![i as int] + ino(r),
        ht(t@) == 1 + if ht(l) >= ht(r) { ht(l) } else { ht(r) },
        framed(old(lk)@, final(lk)@, seq![i as int]),
        final(bud).asked() == old(bud).asked(),
        final(bud).n() == old(bud).n() - 1,
{
    tick(Tracked(bud), 1);
    let hl = height(lk, li, Ghost(l));
    let hr = height(lk, ri, Ghost(r));
    let h = 1 + if hl >= hr { hl } else { hr };
    proof {
        lemma_pack(h as int, li as int, ri as int);
        assert(RADIX * RADIX == 170485249) by (compute_only);
    }
    let w = h * (RADIX * RADIX) + (li as u32) * RADIX + (ri as u32);
    let ghost lk0 = lk@;
    lk.set(i, w);
    proof {
        let one = seq![i as int];
        assert(framed(lk0, lk@, one)) by {
            assert(one[0] == i);
        }
        assert forall|x: int| #[trigger] ino(l).contains(x) implies !one.contains(x) by {}
        assert forall|x: int| #[trigger] ino(r).contains(x) implies !one.contains(x) by {}
        lemma_rep_framed(l, lk0, lk@, one);
        lemma_rep_framed(r, lk0, lk@, one);
    }
    Ghost(node(l, i as int, r))
}

proof fn lemma_framed_more(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, u: Seq<int>, v: Seq<int>, s: Seq<int>)
    requires
        framed(a, b, u),
        framed(b, c, v),
        forall|x: int| #[trigger] u.contains(x) ==> s.contains(x),
        forall|x: int| #[trigger] v.contains(x) ==> s.contains(x),
    ensures
        framed(a, c, s),
{
}

/// What a relinking gives: `t` held, balanced, over the slots `s`, its height one of two.
#[verifier::opaque]
spec fn joined(t: Sh, a: Seq<u32>, b: Seq<u32>, s: Seq<int>, hl: nat, hr: nat) -> bool {
    let m = if hl >= hr { hl } else { hr };
    &&& rep(t, b)
    &&& balanced(t)
    &&& ino(t) == s
    &&& m <= ht(t) <= m + 1
    &&& hl <= hr + 1 && hr <= hl + 1 ==> ht(t) == m + 1
    &&& framed(a, b, s)
}

/// A node's shape, opened once.
proof fn lemma_node(l: Sh, i: int, r: Sh)
    ensures
        ({
            let s = node(l, i, r);
            &&& ht(s) == 1 + if ht(l) >= ht(r) { ht(l) } else { ht(r) }
            &&& ino(s) == ino(l) + seq![i] + ino(r)
            &&& rt(s) == i
            &&& balanced(s) == (ht(l) <= ht(r) + 1 && ht(r) <= ht(l) + 1 && balanced(l) && balanced(r))
        }),
{
}

/// A shape of height one or more is a node, and names a slot.
proof fn lemma_some(s: Sh, lk: Seq<u32>)
    requires
        rep(s, lk),
    ensures
        s is Nil <==> rt(s) == CAP,
        s is Nil <==> ht(s) == 0,
        s is Nil <==> ino(s).len() == 0,
{
}

/// What a held node's links say.
proof fn lemma_open(l: Sh, i: int, r: Sh, lk: Seq<u32>)
    requires
        rep(node(l, i, r), lk),
    ensures
        0 <= i < CAP,
        i < lk.len(),
        w_left(lk[i]) == rt(l),
        w_right(lk[i]) == rt(r),
        rep(l, lk),
        rep(r, lk),
{
}

/// A write to a slot outside a shape leaves it held.
proof fn lemma_other(s: Sh, a: Seq<u32>, b: Seq<u32>, z: int)
    requires
        rep(s, a),
        framed(a, b, seq![z]),
        !ino(s).contains(z),
    ensures
        rep(s, b),
{
    let w = seq![z];
    assert forall|x: int| #[trigger] ino(s).contains(x) implies !w.contains(x) by {
        if w.contains(x) {
            assert(x == z);
        }
    }
    lemma_rep_framed(s, a, b, w);
}

/// `b` over `y`, under `x` and over `a`: the node `x` with the node `y` on its right.
fn lean_r(lk: &mut Vec<u32>, ai: usize, x: usize, bi: usize, y: usize, ci: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (t: Ghost<Sh>)
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        ai == rt(a),
        bi == rt(b),
        ci == rt(c),
        x < CAP,
        y < CAP,
        old(lk)@.len() == CAP,
        ht(a) <= 21,
        ht(b) <= 21,
        ht(c) <= 21,
        nd(ino(a) + seq![x as int] + (ino(b) + seq![y as int] + ino(c))),
        old(bud).n() >= 2,
    ensures
        t@ == node(a, x as int, node(b, y as int, c)),
        rep(t@, final(lk)@),
        ino(t@) == ino(a) + seq![x as int] + (ino(b) + seq![y as int] + ino(c)),
        framed(old(lk)@, final(lk)@, ino(t@)),
        final(bud).asked() == old(bud).asked(),
        final(bud).n() == old(bud).n() - 2,
        balanced(a) && balanced(b) && balanced(c) && ht(a) == ht(c) + 1 && ht(c) <= ht(b) <= ht(c) + 1 ==> balanced(t@) && ht(t@)
            == ht(b) + 2,
{
    let ghost lk0 = lk@;
    let ghost right = ino(b) + seq![y as int] + ino(c);
    proof {
        lemma_nd_parts(ino(a), x as int, right);
        lemma_nd_parts(ino(b), y as int, ino(c));
        lemma_has3(ino(b), y as int, ino(c));
        lemma_has3(ino(a), x as int, right);
        assert(right[ino(b).len() as int] == y);
        assert(right.contains(y as int));
    }
    let ny = mk(lk, bi, y, ci, Ghost(b), Ghost(c), Tracked(bud));
    let ghost lk1 = lk@;
    proof {
        lemma_other(a, lk0, lk1, y as int);
        lemma_node(b, y as int, c);
    }
    let t = mk(lk, ai, x, y, Ghost(a), ny, Tracked(bud));
    proof {
        lemma_node(a, x as int, ny@);
        assert(framed(lk0, lk@, ino(t@))) by {
            assert(ino(t@)[ino(a).len() as int] == x);
            assert(ino(t@)[ino(a).len() + 1 + ino(b).len() as int] == y);
            assert(seq![x as int][0] == x);
            assert(seq![y as int][0] == y);
        }
    }
    t
}

/// The node `y` with the node `x` on its left.
fn lean_l(lk: &mut Vec<u32>, ai: usize, x: usize, bi: usize, y: usize, ci: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (t: Ghost<Sh>)
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        ai == rt(a),
        bi == rt(b),
        ci == rt(c),
        x < CAP,
        y < CAP,
        old(lk)@.len() == CAP,
        ht(a) <= 21,
        ht(b) <= 21,
        ht(c) <= 21,
        nd((ino(a) + seq![x as int] + ino(b)) + seq![y as int] + ino(c)),
        old(bud).n() >= 2,
    ensures
        t@ == node(node(a, x as int, b), y as int, c),
        rep(t@, final(lk)@),
        ino(t@) == (ino(a) + seq![x as int] + ino(b)) + seq![y as int] + ino(c),
        framed(old(lk)@, final(lk)@, ino(t@)),
        final(bud).asked() == old(bud).asked(),
        final(bud).n() == old(bud).n() - 2,
        balanced(a) && balanced(b) && balanced(c) && ht(c) == ht(a) + 1 && ht(a) <= ht(b) <= ht(a) + 1 ==> balanced(t@) && ht(t@)
            == ht(b) + 2,
{
    let ghost lk0 = lk@;
    let ghost left = ino(a) + seq![x as int] + ino(b);
    proof {
        lemma_nd_parts(left, y as int, ino(c));
        lemma_nd_parts(ino(a), x as int, ino(b));
        lemma_has3(ino(a), x as int, ino(b));
        lemma_has3(left, y as int, ino(c));
        assert(left[ino(a).len() as int] == x);
        assert(left.contains(x as int));
    }
    let nx = mk(lk, ai, x, bi, Ghost(a), Ghost(b), Tracked(bud));
    let ghost lk1 = lk@;
    proof {
        lemma_other(c, lk0, lk1, x as int);
        lemma_node(a, x as int, b);
    }
    let t = mk(lk, x, y, ci, nx, Ghost(c), Tracked(bud));
    proof {
        lemma_node(nx@, y as int, c);
        assert(framed(lk0, lk@, ino(t@))) by {
            assert(ino(t@)[ino(a).len() as int] == x);
            assert(ino(t@)[left.len() as int] == y);
            assert(seq![x as int][0] == x);
            assert(seq![y as int][0] == y);
        }
    }
    t
}

/// The node `y` with the node `x` on its left and the node `z` on its right.
#[verifier::spinoff_prover]
fn fork(lk: &mut Vec<u32>, ai: usize, x: usize, bi: usize, y: usize, ci: usize, z: usize, di: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Ghost(d): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (t: Ghost<Sh>)
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        rep(d, old(lk)@),
        ai == rt(a),
        bi == rt(b),
        ci == rt(c),
        di == rt(d),
        x < CAP,
        y < CAP,
        z < CAP,
        old(lk)@.len() == CAP,
        ht(a) <= 20,
        ht(b) <= 20,
        ht(c) <= 20,
        ht(d) <= 20,
        nd((ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d))),
        old(bud).n() >= 3,
    ensures
        t@ == node(node(a, x as int, b), y as int, node(c, z as int, d)),
        rep(t@, final(lk)@),
        ino(t@) == (ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d)),
        framed(old(lk)@, final(lk)@, ino(t@)),
        final(bud).asked() == old(bud).asked(),
        final(bud).n() == old(bud).n() - 3,
        balanced(a) && balanced(b) && balanced(c) && balanced(d) && ht(a) == ht(d) && ht(b) <= ht(a) <= ht(b) + 1 && ht(c) <= ht(a)
            <= ht(c) + 1 ==> balanced(t@) && ht(t@) == ht(a) + 2,
{
    let ghost lk0 = lk@;
    let ghost left = ino(a) + seq![x as int] + ino(b);
    let ghost right = ino(c) + seq![z as int] + ino(d);
    proof {
        lemma_nd_parts(left, y as int, right);
        lemma_nd_parts(ino(a), x as int, ino(b));
        lemma_nd_parts(ino(c), z as int, ino(d));
        lemma_has3(ino(a), x as int, ino(b));
        lemma_has3(ino(c), z as int, ino(d));
        assert(left[ino(a).len() as int] == x);
        assert(left.contains(x as int));
        assert(right[ino(c).len() as int] == z);
        assert(right.contains(z as int));
    }
    let nx = mk(lk, ai, x, bi, Ghost(a), Ghost(b), Tracked(bud));
    let ghost lk1 = lk@;
    proof {
        assert(!right.contains(x as int));
        assert(!ino(c).contains(x as int));
        assert(!ino(d).contains(x as int));
        lemma_other(c, lk0, lk1, x as int);
        lemma_other(d, lk0, lk1, x as int);
        lemma_node(a, x as int, b);
    }
    let nz = mk(lk, ci, z, di, Ghost(c), Ghost(d), Tracked(bud));
    let ghost lk2 = lk@;
    proof {
        assert(left.contains(z as int) ==> !right.contains(z as int));
        assert(!left.contains(z as int));
        lemma_other(nx@, lk1, lk2, z as int);
        lemma_node(c, z as int, d);
    }
    let t = mk(lk, x, y, z, nx, nz, Tracked(bud));
    proof {
        lemma_node(nx@, y as int, nz@);
        assert(framed(lk0, lk@, ino(t@))) by {
            assert(ino(t@)[ino(a).len() as int] == x);
            assert(ino(t@)[left.len() as int] == y);
            assert(ino(t@)[left.len() + 1 + ino(c).len() as int] == z);
            assert(seq![x as int][0] == x);
            assert(seq![y as int][0] == y);
            assert(seq![z as int][0] == z);
        }
    }
    t
}

/// A node's children, read from its links.
fn open(lk: &Vec<u32>, ci: usize, Ghost(s): Ghost<Sh>) -> (res: (usize, usize, Ghost<Sh>, Ghost<Sh>))
    requires
        rep(s, lk@),
        ci == rt(s),
        ht(s) > 0,
    ensures
        ci < CAP,
        res.0 == rt(res.2@),
        res.1 == rt(res.3@),
        s == node(res.2@, ci as int, res.3@),
        rep(res.2@, lk@),
        rep(res.3@, lk@),
        ino(s) == ino(res.2@) + seq![ci as int] + ino(res.3@),
        ht(s) == 1 + if ht(res.2@) >= ht(res.3@) { ht(res.2@) } else { ht(res.3@) },
        balanced(s) ==> balanced(res.2@) && balanced(res.3@) && ht(res.2@) <= ht(res.3@) + 1 && ht(res.3@) <= ht(res.2@) + 1,
{
    proof {
        lemma_some(s, lk@);
    }
    let ghost (a, x, b) = match s {
        Sh::Node(k, x) => (k[0], x, k[1]),
        Sh::Nil => (Sh::Nil, 0int, Sh::Nil),
    };
    proof {
        lemma_node(a, x, b);
        lemma_open(a, x, b, lk@);
        if let Sh::Node(k, _) = s {
            assert(k =~= seq![a, b]);
        }
    }
    (left(lk, ci), right(lk, ci), Ghost(a), Ghost(b))
}

/// The single rotation to the right.
#[verifier::spinoff_prover]
fn rot_rr(lk: &mut Vec<u32>, lli: usize, x: usize, lri: usize, i: usize, ri: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        balanced(a),
        balanced(b),
        balanced(c),
        ht(a) <= 20,
        ht(b) <= 20,
        ht(c) <= 20,
        lli == rt(a),
        lri == rt(b),
        ri == rt(c),
        x < CAP,
        i < CAP,
        ht(a) == ht(c) + 1,
        ht(c) <= ht(b) <= ht(a),
        nd(ino(a) + seq![x as int] + (ino(b) + seq![i as int] + ino(c))),
        old(lk)@.len() == CAP,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, ino(a) + seq![x as int] + (ino(b) + seq![i as int] + ino(c)), (ht(a) + 1) as nat, ht(c)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    reveal(joined);
    let t = lean_r(lk, lli, x, lri, i, ri, Ghost(a), Ghost(b), Ghost(c), Tracked(bud));
    (x, t)
}

/// The single rotation to the left.
#[verifier::spinoff_prover]
fn rot_ll(lk: &mut Vec<u32>, li: usize, i: usize, rli: usize, x: usize, rri: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        balanced(a),
        balanced(b),
        balanced(c),
        ht(a) <= 20,
        ht(b) <= 20,
        ht(c) <= 20,
        li == rt(a),
        rli == rt(b),
        rri == rt(c),
        x < CAP,
        i < CAP,
        ht(c) == ht(a) + 1,
        ht(a) <= ht(b) <= ht(c),
        nd((ino(a) + seq![i as int] + ino(b)) + seq![x as int] + ino(c)),
        old(lk)@.len() == CAP,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, (ino(a) + seq![i as int] + ino(b)) + seq![x as int] + ino(c), ht(a), (ht(c) + 1) as nat),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    reveal(joined);
    let t = lean_l(lk, li, i, rli, x, rri, Ghost(a), Ghost(b), Ghost(c), Tracked(bud));
    (x, t)
}

/// The double rotation to the right.
#[verifier::spinoff_prover]
fn rot_lr(lk: &mut Vec<u32>, ai: usize, x: usize, bi: usize, y: usize, ci: usize, z: usize, di: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Ghost(d): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        rep(d, old(lk)@),
        balanced(a),
        balanced(b),
        balanced(c),
        balanced(d),
        ht(a) <= 20,
        ht(b) <= 20,
        ht(c) <= 20,
        ht(d) <= 20,
        ai == rt(a),
        bi == rt(b),
        ci == rt(c),
        di == rt(d),
        x < CAP,
        y < CAP,
        z < CAP,
        ht(a) == ht(d),
        ht(b) <= ht(a) <= ht(b) + 1,
        ht(c) <= ht(a) <= ht(c) + 1,
        nd((ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d))),
        old(lk)@.len() == CAP,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, (ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d)), (ht(a) + 2) as nat, ht(d)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    reveal(joined);
    let t = fork(lk, ai, x, bi, y, ci, z, di, Ghost(a), Ghost(b), Ghost(c), Ghost(d), Tracked(bud));
    (y, t)
}

/// The double rotation to the left.
#[verifier::spinoff_prover]
fn rot_rl(lk: &mut Vec<u32>, ai: usize, x: usize, bi: usize, y: usize, ci: usize, z: usize, di: usize, Ghost(a): Ghost<Sh>, Ghost(b): Ghost<Sh>, Ghost(c): Ghost<Sh>, Ghost(d): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(a, old(lk)@),
        rep(b, old(lk)@),
        rep(c, old(lk)@),
        rep(d, old(lk)@),
        balanced(a),
        balanced(b),
        balanced(c),
        balanced(d),
        ht(a) <= 20,
        ht(b) <= 20,
        ht(c) <= 20,
        ht(d) <= 20,
        ai == rt(a),
        bi == rt(b),
        ci == rt(c),
        di == rt(d),
        x < CAP,
        y < CAP,
        z < CAP,
        ht(a) == ht(d),
        ht(b) <= ht(a) <= ht(b) + 1,
        ht(c) <= ht(a) <= ht(c) + 1,
        nd((ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d))),
        old(lk)@.len() == CAP,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, (ino(a) + seq![x as int] + ino(b)) + seq![y as int] + (ino(c) + seq![z as int] + ino(d)), ht(a), (ht(d) + 2) as nat),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    reveal(joined);
    let t = fork(lk, ai, x, bi, y, ci, z, di, Ghost(a), Ghost(b), Ghost(c), Ghost(d), Tracked(bud));
    (y, t)
}

/// A double rotation regroups the same slots, from either side.
proof fn lemma_regroup(a: Seq<int>, x: int, b: Seq<int>, y: int, c: Seq<int>, z: int, d: Seq<int>)
    ensures
        (a + seq![x] + (b + seq![y] + c)) + seq![z] + d == (a + seq![x] + b) + seq![y] + (c + seq![z] + d),
        a + seq![x] + ((b + seq![y] + c) + seq![z] + d) == (a + seq![x] + b) + seq![y] + (c + seq![z] + d),
{
    assert((a + seq![x] + (b + seq![y] + c)) + seq![z] + d =~= (a + seq![x] + b) + seq![y] + (c + seq![z] + d));
    assert(a + seq![x] + ((b + seq![y] + c) + seq![z] + d) =~= (a + seq![x] + b) + seq![y] + (c + seq![z] + d));
}

/// The left part two taller: rotate right.
#[verifier::spinoff_prover]
fn rot_r(lk: &mut Vec<u32>, li: usize, i: usize, ri: usize, Ghost(l): Ghost<Sh>, Ghost(r): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(l, old(lk)@),
        rep(r, old(lk)@),
        balanced(l),
        balanced(r),
        li == rt(l),
        ri == rt(r),
        i < CAP,
        old(lk)@.len() == CAP,
        nd(ino(l) + seq![i as int] + ino(r)),
        ht(l) == ht(r) + 2,
        ht(l) <= 21,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, ino(l) + seq![i as int] + ino(r), ht(l), ht(r)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    let ghost s = ino(l) + seq![i as int] + ino(r);
    let (lli, lri, Ghost(ll), Ghost(lr)) = open(lk, li, Ghost(l));
    let hll = height(lk, lli, Ghost(ll));
    let hlr = height(lk, lri, Ghost(lr));
    if hll >= hlr {
        assert(ino(ll) + seq![li as int] + (ino(lr) + seq![i as int] + ino(r)) =~= s);
        rot_rr(lk, lli, li, lri, i, ri, Ghost(ll), Ghost(lr), Ghost(r), Tracked(bud))
    } else {
        let (m1i, m2i, Ghost(m1), Ghost(m2)) = open(lk, lri, Ghost(lr));
        proof {
            lemma_regroup(ino(ll), li as int, ino(m1), lri as int, ino(m2), i as int, ino(r));
        }
        rot_lr(lk, lli, li, m1i, lri, m2i, i, ri, Ghost(ll), Ghost(m1), Ghost(m2), Ghost(r), Tracked(bud))
    }
}

/// The right part two taller: rotate left.
#[verifier::spinoff_prover]
fn rot_l(lk: &mut Vec<u32>, li: usize, i: usize, ri: usize, Ghost(l): Ghost<Sh>, Ghost(r): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(l, old(lk)@),
        rep(r, old(lk)@),
        balanced(l),
        balanced(r),
        li == rt(l),
        ri == rt(r),
        i < CAP,
        old(lk)@.len() == CAP,
        nd(ino(l) + seq![i as int] + ino(r)),
        ht(r) == ht(l) + 2,
        ht(r) <= 21,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, ino(l) + seq![i as int] + ino(r), ht(l), ht(r)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    let ghost s = ino(l) + seq![i as int] + ino(r);
    let (rli, rri, Ghost(rl), Ghost(rr)) = open(lk, ri, Ghost(r));
    let hrl = height(lk, rli, Ghost(rl));
    let hrr = height(lk, rri, Ghost(rr));
    if hrr >= hrl {
        assert((ino(l) + seq![i as int] + ino(rl)) + seq![ri as int] + ino(rr) =~= s);
        rot_ll(lk, li, i, rli, ri, rri, Ghost(l), Ghost(rl), Ghost(rr), Tracked(bud))
    } else {
        let (m1i, m2i, Ghost(m1), Ghost(m2)) = open(lk, rli, Ghost(rl));
        proof {
            lemma_regroup(ino(l), i as int, ino(m1), rli as int, ino(m2), ri as int, ino(rr));
        }
        rot_rl(lk, li, i, m1i, rli, m2i, ri, rri, Ghost(l), Ghost(m1), Ghost(m2), Ghost(rr), Tracked(bud))
    }
}

/// Slot `i` over `l` and `r`, at most two apart in height.
fn join(lk: &mut Vec<u32>, li: usize, i: usize, ri: usize, Ghost(l): Ghost<Sh>, Ghost(r): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>))
    requires
        rep(l, old(lk)@),
        rep(r, old(lk)@),
        balanced(l),
        balanced(r),
        li == rt(l),
        ri == rt(r),
        i < CAP,
        old(lk)@.len() == CAP,
        nd(ino(l) + seq![i as int] + ino(r)),
        ht(l) <= ht(r) + 2,
        ht(r) <= ht(l) + 2,
        ht(l) <= 21,
        ht(r) <= 21,
        old(bud).n() >= 3,
    ensures
        res.0 == rt(res.1@),
        joined(res.1@, old(lk)@, final(lk)@, ino(l) + seq![i as int] + ino(r), ht(l), ht(r)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 3 <= final(bud).n() <= old(bud).n(),
{
    reveal(joined);
    let hl = height(lk, li, Ghost(l));
    let hr = height(lk, ri, Ghost(r));
    if hl > hr + 1 {
        rot_r(lk, li, i, ri, Ghost(l), Ghost(r), Tracked(bud))
    } else if hr > hl + 1 {
        rot_l(lk, li, i, ri, Ghost(l), Ghost(r), Tracked(bud))
    } else {
        proof {
            lemma_nd_parts(ino(l), i as int, ino(r));
        }
        let ghost lk0 = lk@;
        let t = mk(lk, li, i, ri, Ghost(l), Ghost(r), Tracked(bud));
        proof {
            let s = ino(l) + seq![i as int] + ino(r);
            lemma_has3(ino(l), i as int, ino(r));
            assert(s.contains(i as int));
            assert(framed(lk0, lk@, s)) by {
                assert(seq![i as int][0] == i);
            }
        }
        (i, t)
    }
}

// ---- search ----
/// The key of slot `m` is below `k`.
spec fn under(ks: Seq<[u64; 9]>, m: int, k: Seq<u64>) -> bool {
    lex(ks[m]@, k) < 0
}

spec fn over(ks: Seq<[u64; 9]>, m: int, k: Seq<u64>) -> bool {
    lex(k, ks[m]@) < 0
}

/// The keys of `s` rise strictly.
#[verifier::opaque]
spec fn rising(s: Seq<int>, ks: Seq<[u64; 9]>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> lex(ks[#[trigger] s[a]]@, ks[#[trigger] s[b]]@) < 0
}

proof fn lemma_rising_nd(s: Seq<int>, ks: Seq<[u64; 9]>)
    requires
        rising(s, ks),
    ensures
        nd(s),
{
    reveal(nd);
    reveal(rising);
    assert forall|a: int, b: int| 0 <= a < b < s.len() implies #[trigger] s[a] != #[trigger] s[b] by {
        assert(lex(ks[s[a]]@, ks[s[b]]@) < 0);
        lemma_lex_eq(ks[s[a]]@, ks[s[b]]@);
    }
}

proof fn lemma_rising_parts(a: Seq<int>, i: int, b: Seq<int>, ks: Seq<[u64; 9]>)
    requires
        rising(a + seq![i] + b, ks),
    ensures
        rising(a, ks),
        rising(b, ks),
        forall|x: int| 0 <= x < a.len() ==> under(ks, #[trigger] a[x], ks[i]@),
        forall|y: int| 0 <= y < b.len() ==> over(ks, #[trigger] b[y], ks[i]@),
{
    reveal(rising);
    let s = a + seq![i] + b;
    assert forall|x: int, y: int| 0 <= x < y < a.len() implies lex(ks[#[trigger] a[x]]@, ks[#[trigger] a[y]]@) < 0 by {
        assert(s[x] == a[x] && s[y] == a[y]);
    }
    assert forall|x: int, y: int| 0 <= x < y < b.len() implies lex(ks[#[trigger] b[x]]@, ks[#[trigger] b[y]]@) < 0 by {
        assert(s[a.len() + 1 + x] == b[x] && s[a.len() + 1 + y] == b[y]);
    }
    assert forall|x: int| 0 <= x < a.len() implies under(ks, #[trigger] a[x], ks[i]@) by {
        assert(s[x] == a[x] && s[a.len() as int] == i);
    }
    assert forall|y: int| 0 <= y < b.len() implies over(ks, #[trigger] b[y], ks[i]@) by {
        assert(s[a.len() + 1 + y] == b[y] && s[a.len() as int] == i);
    }
}

/// `p` cuts `s` at `k`: below it before, above it from there on.
spec fn cuts(s: Seq<int>, p: int, ks: Seq<[u64; 9]>, k: Seq<u64>) -> bool {
    &&& 0 <= p <= s.len()
    &&& forall|x: int| 0 <= x < p ==> under(ks, #[trigger] s[x], k)
    &&& forall|x: int| p <= x < s.len() ==> over(ks, #[trigger] s[x], k)
}

/// The place of the least key not below `k`.
#[verifier::spinoff_prover]
fn seek(lk: &Vec<u32>, keys: &Vec<[u64; 9]>, cur: usize, k: &[u64; 9], Ghost(s): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (Option<usize>, Ghost<int>))
    requires
        rep(s, lk@),
        cur == rt(s),
        keys@.len() == CAP,
        rising(ino(s), keys@),
        old(bud).n() >= 11 * ht(s),
    ensures
        0 <= res.1@ <= ino(s).len(),
        forall|x: int| 0 <= x < res.1@ ==> under(keys@, #[trigger] ino(s)[x], k@),
        res.0 is None ==> res.1@ == ino(s).len(),
        res.0 matches Some(m) ==> res.1@ < ino(s).len() && ino(s)[res.1@] == m && m < CAP && !under(keys@, m as int, k@),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 11 * ht(s) <= final(bud).n() <= old(bud).n(),
    decreases s,
{
    if cur == CAP {
        return (None, Ghost(0int));
    }
    let ghost (l, i, r) = match s {
        Sh::Node(k, i) => (k[0], i, k[1]),
        Sh::Nil => (Sh::Nil, 0int, Sh::Nil),
    };
    proof {
        lemma_rising_parts(ino(l), i, ino(r), keys@);
    }
    tick(Tracked(bud), 1);
    let c = cmp(&keys[cur], k, Tracked(bud));
    let ghost n = ino(l).len() as int;
    if c < 0 {
        let (m, Ghost(p)) = seek(lk, keys, right(lk, cur), k, Ghost(r), Tracked(bud));
        proof {
            assert forall|x: int| 0 <= x < n + 1 + p implies under(keys@, #[trigger] ino(s)[x], k@) by {
                if x < n {
                    assert(ino(s)[x] == ino(l)[x]);
                    assert(under(keys@, ino(l)[x], keys@[i]@));
                    lemma_lex_trans(keys@[ino(l)[x]]@, keys@[i]@, k@);
                } else if x > n {
                    assert(ino(s)[x] == ino(r)[x - n - 1]);
                } else {
                    assert(ino(s)[x] == i);
                }
            }
            if m is Some {
                assert(ino(s)[n + 1 + p] == ino(r)[p]);
            }
        }
        (m, Ghost(n + 1 + p))
    } else {
        let (m, Ghost(p)) = seek(lk, keys, left(lk, cur), k, Ghost(l), Tracked(bud));
        proof {
            assert forall|x: int| 0 <= x < p implies under(keys@, #[trigger] ino(s)[x], k@) by {
                assert(ino(s)[x] == ino(l)[x]);
            }
            assert(ino(s)[n] == i);
            if m is Some {
                assert(ino(s)[p] == ino(l)[p]);
            }
        }
        match m {
            Some(m) => (Some(m), Ghost(p)),
            None => (Some(cur), Ghost(n)),
        }
    }
}

/// A cut of one side is a cut of the whole.
proof fn lemma_cut_left(a: Seq<int>, i: int, b: Seq<int>, p: int, ks: Seq<[u64; 9]>, k: Seq<u64>)
    requires
        rising(a + seq![i] + b, ks),
        cuts(a, p, ks, k),
        over(ks, i, k),
        k.len() == 9,
    ensures
        cuts(a + seq![i] + b, p, ks, k),
{
    let s = a + seq![i] + b;
    lemma_rising_parts(a, i, b, ks);
    assert forall|x: int| 0 <= x < p implies under(ks, #[trigger] s[x], k) by {
        assert(s[x] == a[x]);
    }
    assert forall|x: int| p <= x < s.len() implies over(ks, #[trigger] s[x], k) by {
        if x < a.len() {
            assert(s[x] == a[x]);
        } else if x > a.len() {
            assert(s[x] == b[x - a.len() - 1]);
            assert(over(ks, b[x - a.len() - 1], ks[i]@));
            lemma_lex_trans(k, ks[i]@, ks[s[x]]@);
        }
    }
}

proof fn lemma_cut_right(a: Seq<int>, i: int, b: Seq<int>, p: int, ks: Seq<[u64; 9]>, k: Seq<u64>)
    requires
        rising(a + seq![i] + b, ks),
        cuts(b, p, ks, k),
        under(ks, i, k),
        k.len() == 9,
    ensures
        cuts(a + seq![i] + b, a.len() + 1 + p, ks, k),
{
    let s = a + seq![i] + b;
    let q = a.len() + 1 + p;
    lemma_rising_parts(a, i, b, ks);
    assert forall|x: int| 0 <= x < q implies under(ks, #[trigger] s[x], k) by {
        if x < a.len() {
            assert(s[x] == a[x]);
            assert(under(ks, a[x], ks[i]@));
            lemma_lex_trans(ks[s[x]]@, ks[i]@, k);
        } else if x > a.len() {
            assert(s[x] == b[x - a.len() - 1]);
        }
    }
    assert forall|x: int| q <= x < s.len() implies over(ks, #[trigger] s[x], k) by {
        assert(s[x] == b[x - a.len() - 1]);
    }
}

/// The frame of a step in one side and the relinking above it.
proof fn lemma_two_steps(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, u: Seq<int>, i: int, o: Seq<int>, s: Seq<int>, left: bool, w: Seq<int>)
    requires
        framed(a, b, u),
        framed(b, c, w),
        w == if left { u + seq![i] + o } else { o + seq![i] + u },
        forall|x: int| #[trigger] w.contains(x) ==> s.contains(x),
    ensures
        framed(a, c, s),
{
    if left {
        lemma_has3(u, i, o);
    } else {
        lemma_has3(o, i, u);
    }
    assert forall|x: int| #[trigger] u.contains(x) implies s.contains(x) by {
        assert(w.contains(x));
    }
    lemma_framed_more(a, b, c, u, w, s);
}

// ---- insertion and removal ----
/// What the recursion into one side of a node asks, and what the key at the node says of the other.
proof fn lemma_ins_pre(l: Sh, i: int, r: Sh, ks: Seq<[u64; 9]>, j: int, left: bool)
    requires
        rising(ino(node(l, i, r)), ks),
        !ino(node(l, i, r)).contains(j),
        forall|x: int| 0 <= x < ino(node(l, i, r)).len() ==> ks[#[trigger] ino(node(l, i, r))[x]]@ != ks[j]@,
    ensures
        left ==> rising(ino(l), ks) && !ino(l).contains(j),
        !left ==> rising(ino(r), ks) && !ino(r).contains(j),
        left ==> forall|x: int| 0 <= x < ino(l).len() ==> ks[#[trigger] ino(l)[x]]@ != ks[j]@,
        !left ==> forall|x: int| 0 <= x < ino(r).len() ==> ks[#[trigger] ino(r)[x]]@ != ks[j]@,
        lex(ks[i]@, ks[j]@) != 0,
        lex(ks[i]@, ks[j]@) > 0 ==> over(ks, i, ks[j]@),
        lex(ks[i]@, ks[j]@) < 0 ==> under(ks, i, ks[j]@),
{
    let s = node(l, i, r);
    lemma_node(l, i, r);
    let n = ino(l).len() as int;
    let k = ks[j]@;
    lemma_rising_parts(ino(l), i, ino(r), ks);
    lemma_has3(ino(l), i, ino(r));
    assert(ino(s)[n] == i);
    lemma_lex_eq(ks[i]@, k);
    assert forall|x: int| 0 <= x < ino(l).len() implies ks[#[trigger] ino(l)[x]]@ != k by {
        assert(ino(s)[x] == ino(l)[x]);
    }
    assert forall|x: int| 0 <= x < ino(r).len() implies ks[#[trigger] ino(r)[x]]@ != k by {
        assert(ino(s)[n + 1 + x] == ino(r)[x]);
    }
}

/// An insertion in one side leaves the other held, and the slots distinct.
proof fn lemma_ins_mid(l: Sh, i: int, r: Sh, x: Sh, ks: Seq<[u64; 9]>, j: int, p: int, left: bool, a: Seq<u32>, b: Seq<u32>)
    requires
        rising(ino(node(l, i, r)), ks),
        !ino(node(l, i, r)).contains(j),
        rep(if left { r } else { l }, a),
        0 <= p <= ino(if left { l } else { r }).len(),
        ino(x) == ino(if left { l } else { r }).insert(p, j),
        framed(a, b, ino(x)),
    ensures
        rep(if left { r } else { l }, b),
        nd(if left { ino(x) + seq![i] + ino(r) } else { ino(l) + seq![i] + ino(x) }),
{
    let o = if left { l } else { r };
    let other = if left { r } else { l };
    lemma_node(l, i, r);
    lemma_rising_nd(ino(node(l, i, r)), ks);
    lemma_nd_parts(ino(l), i, ino(r));
    lemma_has3(ino(l), i, ino(r));
    lemma_ins_side(ino(l), i, ino(r), p, j, left);
    lemma_insert_has(ino(o), p, j);
    assert forall|y: int| #[trigger] ino(other).contains(y) implies !ino(x).contains(y) by {
        assert(ino(node(l, i, r)).contains(y));
    }
    lemma_rep_framed(other, a, b, ino(x));
}

/// An insertion in one side and the relinking above it are an insertion in the whole.
proof fn lemma_ins_post(l: Sh, i: int, r: Sh, x: Sh, t: Sh, ks: Seq<[u64; 9]>, j: int, p: int, left: bool, a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    requires
        rising(ino(node(l, i, r)), ks),
        !ino(node(l, i, r)).contains(j),
        balanced(node(l, i, r)),
        cuts(ino(if left { l } else { r }), p, ks, ks[j]@),
        ino(x) == ino(if left { l } else { r }).insert(p, j),
        ht(if left { l } else { r }) <= ht(x) <= ht(if left { l } else { r }) + 1,
        framed(a, b, ino(x)),
        joined(t, b, c, if left { ino(x) + seq![i] + ino(r) } else { ino(l) + seq![i] + ino(x) }, if left { ht(x) } else { ht(l) }, if left {
            ht(r)
        } else {
            ht(x)
        }),
        left ==> over(ks, i, ks[j]@),
        !left ==> under(ks, i, ks[j]@),
    ensures
        rep(t, c),
        balanced(t),
        ht(node(l, i, r)) <= ht(t) <= ht(node(l, i, r)) + 1,
        cuts(ino(node(l, i, r)), if left { p } else { ino(l).len() + 1 + p }, ks, ks[j]@),
        ino(t) == ino(node(l, i, r)).insert(if left { p } else { ino(l).len() + 1 + p }, j),
        framed(a, c, ino(t)),
{
    reveal(joined);
    let s = node(l, i, r);
    let k = ks[j]@;
    let o = if left { l } else { r };
    let q = if left { p } else { ino(l).len() + 1 + p };
    lemma_node(l, i, r);
    lemma_rising_nd(ino(s), ks);
    lemma_ins_side(ino(l), i, ino(r), p, j, left);
    lemma_insert_has(ino(s), q, j);
    lemma_two_steps(a, b, c, ino(x), i, ino(if left { r } else { l }), ino(s).insert(q, j), left, ino(t));
    if left {
        lemma_cut_left(ino(l), i, ino(r), p, ks, k);
    } else {
        lemma_cut_right(ino(l), i, ino(r), p, ks, k);
    }
}

/// Links slot `j`, whose key no slot of the tree has, into it.
#[verifier::spinoff_prover]
fn ins(lk: &mut Vec<u32>, keys: &Vec<[u64; 9]>, cur: usize, j: usize, Ghost(s): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, Ghost<Sh>, Ghost<int>))
    requires
        rep(s, old(lk)@),
        cur == rt(s),
        balanced(s),
        ht(s) <= 19,
        keys@.len() == CAP,
        old(lk)@.len() == CAP,
        rising(ino(s), keys@),
        j < CAP,
        !ino(s).contains(j as int),
        forall|x: int| 0 <= x < ino(s).len() ==> keys@[#[trigger] ino(s)[x]]@ != keys@[j as int]@,
        old(bud).n() >= 16 * ht(s) + 4,
    ensures
        res.0 == rt(res.1@),
        rep(res.1@, final(lk)@),
        balanced(res.1@),
        ht(s) <= ht(res.1@) <= ht(s) + 1,
        cuts(ino(s), res.2@, keys@, keys@[j as int]@),
        ino(res.1@) == ino(s).insert(res.2@, j as int),
        framed(old(lk)@, final(lk)@, ino(res.1@)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - (16 * ht(s) + 4) <= final(bud).n() <= old(bud).n(),
    decreases s,
{
    let ghost lk0 = lk@;
    let ghost k = keys@[j as int]@;
    proof {
        lemma_some(s, lk@);
    }
    if cur == CAP {
        let t = mk(lk, CAP, j, CAP, Ghost(Sh::Nil), Ghost(Sh::Nil), Tracked(bud));
        proof {
            assert(ino(t@) =~= ino(s).insert(0, j as int));
            assert(framed(lk0, lk@, ino(t@))) by {
                assert(ino(t@)[0] == j);
                assert(seq![j as int][0] == j);
            }
        }
        return (j, t, Ghost(0int));
    }
    let (li, ri, Ghost(l), Ghost(r)) = open(lk, cur, Ghost(s));
    let ghost i = cur as int;
    let ghost n = ino(l).len() as int;
    proof {
        lemma_ins_pre(l, i, r, keys@, j as int, true);
    }
    tick(Tracked(bud), 1);
    let c = cmp(&keys[cur], &keys[j], Tracked(bud));
    assert(c != 0);
    if c > 0 {
        let (a, Ghost(l2), Ghost(p)) = ins(lk, keys, li, j, Ghost(l), Tracked(bud));
        let ghost lk1 = lk@;
        proof {
            lemma_ins_mid(l, i, r, l2, keys@, j as int, p, true, lk0, lk1);
        }
        let (t, Ghost(ts)) = join(lk, a, cur, ri, Ghost(l2), Ghost(r), Tracked(bud));
        proof {
            lemma_ins_post(l, i, r, l2, ts, keys@, j as int, p, true, lk0, lk1, lk@);
        }
        (t, Ghost(ts), Ghost(p))
    } else {
        proof {
            lemma_ins_pre(l, i, r, keys@, j as int, false);
        }
        let (b, Ghost(r2), Ghost(p)) = ins(lk, keys, ri, j, Ghost(r), Tracked(bud));
        let ghost lk1 = lk@;
        proof {
            lemma_ins_mid(l, i, r, r2, keys@, j as int, p, false, lk0, lk1);
        }
        let (t, Ghost(ts)) = join(lk, li, cur, b, Ghost(l), Ghost(r2), Tracked(bud));
        proof {
            lemma_ins_post(l, i, r, r2, ts, keys@, j as int, p, false, lk0, lk1, lk@);
        }
        (t, Ghost(ts), Ghost(n + 1 + p))
    }
}

proof fn lemma_insert_has(s: Seq<int>, p: int, j: int)
    requires
        0 <= p <= s.len(),
    ensures
        forall|x: int| #[trigger] s.insert(p, j).contains(x) <==> x == j || s.contains(x),
{
    let t = s.insert(p, j);
    assert forall|x: int| #[trigger] t.contains(x) <==> x == j || s.contains(x) by {
        if t.contains(x) {
            let q = choose|q: int| 0 <= q < t.len() && t[q] == x;
            if q < p {
                assert(s[q] == x);
            } else if q > p {
                assert(s[q - 1] == x);
            }
        }
        if x == j {
            assert(t[p] == x);
        }
        if s.contains(x) {
            let q = choose|q: int| 0 <= q < s.len() && s[q] == x;
            if q < p {
                assert(t[q] == x);
            } else {
                assert(t[q + 1] == x);
            }
        }
    }
}

/// An insertion in one side is one in the whole, and keeps the slots distinct.
proof fn lemma_ins_side(a: Seq<int>, i: int, b: Seq<int>, p: int, j: int, left: bool)
    requires
        nd(a + seq![i] + b),
        !(a + seq![i] + b).contains(j),
        0 <= p <= (if left { a.len() } else { b.len() }),
    ensures
        left ==> a.insert(p, j) + seq![i] + b == (a + seq![i] + b).insert(p, j) && nd(a.insert(p, j) + seq![i] + b),
        !left ==> a + seq![i] + b.insert(p, j) == (a + seq![i] + b).insert(a.len() + 1 + p, j) && nd(a + seq![i] + b.insert(p, j)),
{
    reveal(nd);
    let s = a + seq![i] + b;
    let q = if left { p } else { a.len() + 1 + p };
    let t = s.insert(q, j);
    assert(nd(t)) by {
        assert forall|x: int, y: int| 0 <= x < y < t.len() implies #[trigger] t[x] != #[trigger] t[y] by {
            let x0 = if x < q { x } else { x - 1 };
            let y0 = if y < q { y } else { y - 1 };
            if x == q {
                assert(t[y] == s[y0]);
                assert(s.contains(s[y0]));
            } else if y == q {
                assert(t[x] == s[x0]);
                assert(s.contains(s[x0]));
            } else {
                assert(t[x] == s[x0] && t[y] == s[y0]);
            }
        }
    }
    if left {
        assert(a.insert(p, j) + seq![i] + b =~= t);
    } else {
        assert(a + seq![i] + b.insert(p, j) =~= t);
    }
}

/// What a removal of the key at `p` gives.
#[verifier::opaque]
spec fn removed(t: Sh, s: Sh, a: Seq<u32>, b: Seq<u32>, p: int) -> bool {
    &&& 0 <= p < ino(s).len()
    &&& rep(t, b)
    &&& balanced(t)
    &&& ht(t) <= ht(s) <= ht(t) + 1
    &&& ino(t) == ino(s).remove(p)
    &&& framed(a, b, ino(s))
}

/// Where the key to take out lies, and what the recursion into its side asks.
proof fn lemma_unlink_pre(l: Sh, i: int, r: Sh, ks: Seq<[u64; 9]>, at: int, k: Seq<u64>)
    requires
        rising(ino(node(l, i, r)), ks),
        0 <= at < ino(node(l, i, r)).len(),
        ks[ino(node(l, i, r))[at]]@ == k,
    ensures
        rising(ino(l), ks),
        rising(ino(r), ks),
        nd(ino(l) + seq![i] + ino(r)),
        nd(ino(r)),
        lex(ks[i]@, k) > 0 ==> at < ino(l).len() && ks[ino(l)[at]]@ == k,
        lex(ks[i]@, k) < 0 ==> at > ino(l).len() && at - ino(l).len() - 1 < ino(r).len() && ks[ino(r)[at - ino(l).len() - 1]]@ == k,
        lex(ks[i]@, k) == 0 ==> at == ino(l).len(),
{
    let s = node(l, i, r);
    lemma_node(l, i, r);
    let n = ino(l).len() as int;
    lemma_rising_parts(ino(l), i, ino(r), ks);
    lemma_rising_nd(ino(s), ks);
    lemma_nd_parts(ino(l), i, ino(r));
    assert(ino(s)[n] == i);
    lemma_lex_eq(ks[i]@, k);
    if at < n {
        assert(ino(s)[at] == ino(l)[at]);
        assert(under(ks, ino(l)[at], ks[i]@));
        lemma_lex_eq(ks[ino(l)[at]]@, ks[i]@);
    } else if at > n {
        assert(ino(s)[at] == ino(r)[at - n - 1]);
        assert(over(ks, ino(r)[at - n - 1], ks[i]@));
        lemma_lex_eq(ks[ino(r)[at - n - 1]]@, ks[i]@);
    }
}

/// A removal in one side leaves the other held; what the relinking asks.
proof fn lemma_unlink_mid(l: Sh, i: int, r: Sh, x: Sh, p: int, left: bool, a: Seq<u32>, b: Seq<u32>)
    requires
        nd(ino(l) + seq![i] + ino(r)),
        rep(if left { r } else { l }, a),
        removed(x, if left { l } else { r }, a, b, p),
    ensures
        a.len() == b.len(),
        rep(if left { r } else { l }, b),
        rep(x, b),
        balanced(x),
        ht(x) <= ht(if left { l } else { r }) <= ht(x) + 1,
        nd(if left { ino(x) + seq![i] + ino(r) } else { ino(l) + seq![i] + ino(x) }),
{
    reveal(removed);
    let o = if left { l } else { r };
    let other = if left { r } else { l };
    lemma_nd_parts(ino(l), i, ino(r));
    assert forall|y: int| #[trigger] ino(other).contains(y) implies !ino(o).contains(y) by {}
    lemma_rep_framed(other, a, b, ino(o));
    lemma_rem_side(ino(l), i, ino(r), p, left);
}

/// A removal in one side and the relinking above it are a removal from the whole.
proof fn lemma_unlinked(l: Sh, i: int, r: Sh, x: Sh, t: Sh, a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, p: int, left: bool)
    requires
        balanced(node(l, i, r)),
        nd(ino(l) + seq![i] + ino(r)),
        removed(x, if left { l } else { r }, a, b, p),
        joined(t, b, c, if left { ino(x) + seq![i] + ino(r) } else { ino(l) + seq![i] + ino(x) }, if left { ht(x) } else { ht(l) }, if left {
            ht(r)
        } else {
            ht(x)
        }),
    ensures
        removed(t, node(l, i, r), a, c, if left { p } else { ino(l).len() + 1 + p }),
{
    reveal(removed);
    reveal(joined);
    let s = node(l, i, r);
    lemma_node(l, i, r);
    lemma_rem_side(ino(l), i, ino(r), p, left);
    let q = if left { p } else { ino(l).len() + 1 + p };
    let o = if left { l } else { r };
    let w = if left { ino(x) + seq![i] + ino(r) } else { ino(l) + seq![i] + ino(x) };
    assert(w == ino(s).remove(q));
    assert forall|y: int| #[trigger] w.contains(y) implies ino(s).contains(y) by {
        lemma_remove_has(ino(s), q, y);
    }
    lemma_has3(ino(l), i, ino(r));
    assert forall|y: int| #[trigger] ino(o).contains(y) implies ino(s).contains(y) by {}
    lemma_framed_more(a, b, c, ino(o), w, ino(s));
}

/// The least of the right side, taken out, can stand over the two.
proof fn lemma_popped(l: Sh, i: int, r: Sh, x: Sh, m: int, a: Seq<u32>, b: Seq<u32>)
    requires
        nd(ino(l) + seq![i] + ino(r)),
        ino(r).len() > 0,
        m == ino(r)[0],
        removed(x, r, a, b, 0),
    ensures
        nd(ino(l) + seq![m] + ino(x)),
{
    reveal(removed);
    lemma_successor(ino(l), i, ino(r), ino(x), m);
}

/// The least of the right side in place of the root.
proof fn lemma_successor(a: Seq<int>, i: int, b: Seq<int>, c: Seq<int>, m: int)
    requires
        nd(a + seq![i] + b),
        b.len() > 0,
        m == b[0],
        c == b.remove(0),
    ensures
        a + seq![m] + c == (a + seq![i] + b).remove(a.len() as int),
        nd(a + seq![m] + c),
{
    assert(a + seq![m] + c =~= (a + seq![i] + b).remove(a.len() as int));
    lemma_nd_remove(a + seq![i] + b, a.len() as int);
}

proof fn lemma_root_replaced(l: Sh, i: int, r: Sh, x: Sh, m: int, t: Sh, a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    requires
        balanced(node(l, i, r)),
        nd(ino(l) + seq![i] + ino(r)),
        ino(r).len() > 0,
        m == ino(r)[0],
        removed(x, r, a, b, 0),
        joined(t, b, c, ino(l) + seq![m] + ino(x), ht(l), ht(x)),
    ensures
        removed(t, node(l, i, r), a, c, ino(l).len() as int),
{
    reveal(removed);
    reveal(joined);
    let s = node(l, i, r);
    lemma_node(l, i, r);
    lemma_successor(ino(l), i, ino(r), ino(x), m);
    let w = ino(l) + seq![m] + ino(x);
    assert forall|y: int| #[trigger] w.contains(y) implies ino(s).contains(y) by {
        lemma_remove_has(ino(s), ino(l).len() as int, y);
    }
    lemma_has3(ino(l), i, ino(r));
    assert forall|y: int| #[trigger] ino(r).contains(y) implies ino(s).contains(y) by {}
    lemma_framed_more(a, b, c, ino(r), w, ino(s));
}

/// Unlinks the least slot.
#[verifier::spinoff_prover]
fn pop(lk: &mut Vec<u32>, cur: usize, Ghost(s): Ghost<Sh>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, usize, Ghost<Sh>))
    requires
        rep(s, old(lk)@),
        cur == rt(s),
        ht(s) > 0,
        balanced(s),
        ht(s) <= 19,
        nd(ino(s)),
        old(lk)@.len() == CAP,
        old(bud).n() >= 4 * ht(s),
    ensures
        res.1 == rt(res.2@),
        res.0 == ino(s)[0],
        res.0 < CAP,
        removed(res.2@, s, old(lk)@, final(lk)@, 0),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 4 * ht(s) <= final(bud).n() <= old(bud).n(),
    decreases s,
{
    let ghost lk0 = lk@;
    let (li, ri, Ghost(l), Ghost(r)) = open(lk, cur, Ghost(s));
    let ghost i = cur as int;
    proof {
        reveal(removed);
        lemma_some(l, lk@);
        lemma_nd_parts(ino(l), i, ino(r));
    }
    tick(Tracked(bud), 1);
    if li == CAP {
        proof {
            assert(ino(s)[0] == i);
            assert(ino(r) =~= ino(s).remove(0));
        }
        return (cur, ri, Ghost(r));
    }
    let (m, a, Ghost(l2)) = pop(lk, li, Ghost(l), Tracked(bud));
    let ghost lk1 = lk@;
    proof {
        lemma_unlink_mid(l, i, r, l2, 0, true, lk0, lk1);
    }
    let (t, Ghost(ts)) = join(lk, a, cur, ri, Ghost(l2), Ghost(r), Tracked(bud));
    proof {
        assert(ino(s)[0] == ino(l)[0]);
        lemma_unlinked(l, i, r, l2, ts, lk0, lk1, lk@, 0, true);
    }
    (m, t, Ghost(ts))
}

proof fn lemma_remove_has(s: Seq<int>, p: int, x: int)
    requires
        0 <= p < s.len(),
        s.remove(p).contains(x),
    ensures
        s.contains(x),
{
    let t = s.remove(p);
    let q = choose|q: int| 0 <= q < t.len() && t[q] == x;
    if q < p {
        assert(s[q] == x);
    } else {
        assert(s[q + 1] == x);
    }
}

/// A removal from one side is one from the whole, and keeps the slots distinct.
proof fn lemma_rem_side(a: Seq<int>, i: int, b: Seq<int>, p: int, left: bool)
    requires
        nd(a + seq![i] + b),
        0 <= p < (if left { a.len() } else { b.len() }),
    ensures
        left ==> a.remove(p) + seq![i] + b == (a + seq![i] + b).remove(p) && nd(a.remove(p) + seq![i] + b),
        !left ==> a + seq![i] + b.remove(p) == (a + seq![i] + b).remove(a.len() + 1 + p) && nd(a + seq![i] + b.remove(p)),
{
    reveal(nd);
    let s = a + seq![i] + b;
    let q = if left { p } else { a.len() + 1 + p };
    lemma_nd_remove(s, q);
    if left {
        assert(a.remove(p) + seq![i] + b =~= s.remove(q));
    } else {
        assert(a + seq![i] + b.remove(p) =~= s.remove(q));
    }
}

proof fn lemma_nd_remove(s: Seq<int>, q: int)
    requires
        nd(s),
        0 <= q < s.len(),
    ensures
        nd(s.remove(q)),
        !s.remove(q).contains(s[q]),
{
    reveal(nd);
    let t = s.remove(q);
    assert forall|x: int, y: int| 0 <= x < y < t.len() implies #[trigger] t[x] != #[trigger] t[y] by {
        let x0 = if x < q { x } else { x + 1 };
        let y0 = if y < q { y } else { y + 1 };
        assert(t[x] == s[x0] && t[y] == s[y0]);
    }
    if t.contains(s[q]) {
        let x = choose|x: int| 0 <= x < t.len() && t[x] == s[q];
        let x0 = if x < q { x } else { x + 1 };
        assert(t[x] == s[x0]);
    }
}

/// Unlinks the slot whose key is `k`, which the tree has.
#[verifier::spinoff_prover]
fn unlink(lk: &mut Vec<u32>, keys: &Vec<[u64; 9]>, cur: usize, k: &[u64; 9], Ghost(s): Ghost<Sh>, Ghost(at): Ghost<int>, Tracked(bud): Tracked<&mut Budget>) -> (res: (usize, usize, Ghost<Sh>))
    requires
        rep(s, old(lk)@),
        cur == rt(s),
        balanced(s),
        ht(s) <= 19,
        keys@.len() == CAP,
        old(lk)@.len() == CAP,
        rising(ino(s), keys@),
        0 <= at < ino(s).len(),
        keys@[ino(s)[at]]@ == k@,
        old(bud).n() >= 18 * ht(s),
    ensures
        res.1 == rt(res.2@),
        res.0 == ino(s)[at],
        res.0 < CAP,
        removed(res.2@, s, old(lk)@, final(lk)@, at),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 18 * ht(s) <= final(bud).n() <= old(bud).n(),
    decreases s,
{
    let ghost lk0 = lk@;
    proof {
        lemma_some(s, lk@);
    }
    let (li, ri, Ghost(l), Ghost(r)) = open(lk, cur, Ghost(s));
    let ghost i = cur as int;
    let ghost n = ino(l).len() as int;
    proof {
        lemma_unlink_pre(l, i, r, keys@, at, k@);
    }
    tick(Tracked(bud), 1);
    let c = cmp(&keys[cur], k, Tracked(bud));
    if c > 0 {
        let (m, a, Ghost(l2)) = unlink(lk, keys, li, k, Ghost(l), Ghost(at), Tracked(bud));
        let ghost lk1 = lk@;
        proof {
            lemma_unlink_mid(l, i, r, l2, at, true, lk0, lk1);
        }
        let (t, Ghost(ts)) = join(lk, a, cur, ri, Ghost(l2), Ghost(r), Tracked(bud));
        proof {
            lemma_unlinked(l, i, r, l2, ts, lk0, lk1, lk@, at, true);
            assert(ino(s)[at] == ino(l)[at]);
        }
        (m, t, Ghost(ts))
    } else if c < 0 {
        let ghost q = at - n - 1;
        let (m, b, Ghost(r2)) = unlink(lk, keys, ri, k, Ghost(r), Ghost(q), Tracked(bud));
        let ghost lk1 = lk@;
        proof {
            lemma_unlink_mid(l, i, r, r2, q, false, lk0, lk1);
        }
        let (t, Ghost(ts)) = join(lk, li, cur, b, Ghost(l), Ghost(r2), Tracked(bud));
        proof {
            lemma_unlinked(l, i, r, r2, ts, lk0, lk1, lk@, q, false);
            assert(ino(s)[at] == ino(r)[q]);
        }
        (m, t, Ghost(ts))
    } else {
        proof {
            lemma_some(l, lk@);
            lemma_some(r, lk@);
            assert(ino(s)[at] == i);
        }
        if li == CAP {
            proof {
                reveal(removed);
                assert(ino(r) =~= ino(s).remove(at));
            }
            (cur, ri, Ghost(r))
        } else if ri == CAP {
            proof {
                reveal(removed);
                assert(ino(l) =~= ino(s).remove(at));
            }
            (cur, li, Ghost(l))
        } else {
            let (m, b, Ghost(r2)) = pop(lk, ri, Ghost(r), Tracked(bud));
            let ghost lk1 = lk@;
            proof {
                lemma_unlink_mid(l, i, r, r2, 0, false, lk0, lk1);
                lemma_popped(l, i, r, r2, m as int, lk0, lk1);
            }
            let (t, Ghost(ts)) = join(lk, li, m, b, Ghost(l), Ghost(r2), Tracked(bud));
            proof {
                lemma_root_replaced(l, i, r, r2, m as int, ts, lk0, lk1, lk@);
            }
            (cur, t, Ghost(ts))
        }
    }
}

// ---- the set ----
/// The free slots, chained through their left links.
spec fn chain(f: Seq<int>, head: int, lk: Seq<u32>) -> bool
    decreases f.len(),
{
    if f.len() == 0 {
        head == CAP
    } else {
        &&& head == f[0]
        &&& 0 <= head < CAP
        &&& chain(f.skip(1), w_left(lk[head]), lk)
    }
}

proof fn lemma_chain_framed(f: Seq<int>, head: int, a: Seq<u32>, b: Seq<u32>, w: Seq<int>)
    requires
        chain(f, head, a),
        a.len() == CAP,
        framed(a, b, w),
        forall|x: int| #[trigger] f.contains(x) ==> !w.contains(x),
    ensures
        chain(f, head, b),
    decreases f.len(),
{
    if f.len() > 0 {
        assert(f.contains(f[0]));
        assert forall|x: int| #[trigger] f.skip(1).contains(x) implies !w.contains(x) by {
            let q = choose|q: int| 0 <= q < f.skip(1).len() && f.skip(1)[q] == x;
            assert(f[q + 1] == x);
            assert(f.contains(f[q + 1]));
        }
        lemma_chain_framed(f.skip(1), w_left(a[head]), a, b, w);
    }
}

/// `k`'s words from `i` on behind `i` words of zero: how a key of `9 - i` words is held.
pub closed spec fn pad(k: Seq<u64>) -> Seq<u64> {
    Seq::new((9 - k.len()) as nat, |j: int| 0u64) + k
}

impl Trie {
    pub closed spec fn wf(&self) -> bool {
        let s = ino(self.sh@);
        &&& self.keys@.len() == CAP
        &&& self.links@.len() == CAP
        &&& rep(self.sh@, self.links@)
        &&& self.root == rt(self.sh@)
        &&& balanced(self.sh@)
        &&& rising(s, self.keys@)
        &&& self.len == s.len()
        &&& self.top <= CAP
        &&& self.len + self.fl@.len() == self.top
        &&& forall|x: int| 0 <= x < s.len() ==> 0 <= #[trigger] s[x] < self.top
        &&& forall|x: int| 0 <= x < self.fl@.len() ==> 0 <= #[trigger] self.fl@[x] < self.top
        &&& chain(self.fl@, self.free as int, self.links@)
        &&& nd(self.fl@)
        &&& forall|x: int| #[trigger] self.fl@.contains(x) ==> !s.contains(x)
    }

    /// The keys held, as nine words each, in order.
    closed spec fn items(&self) -> Seq<Seq<u64>> {
        ino(self.sh@).map_values(|m: int| self.keys@[m]@)
    }

    /// The bytes held, a term per array and the struct itself; rustc checks the sizes below.
    pub closed spec fn mem_len(&self) -> nat {
        (KEY_BYTES * self.keys@.len() + LINK_BYTES * self.links@.len() + HEAD_BYTES) as nat
    }
}

/// The bytes a set holds, whatever it holds.
pub open spec fn mem_owners() -> nat {
    (KEY_BYTES * CAP + LINK_BYTES * CAP + HEAD_BYTES) as nat
}

/// The set holds at most `mem_owners()` bytes, under a million.
pub proof fn lemma_mem(t: Trie, d: nat)
    requires
        ok(t, d),
    ensures
        t.mem_len() == mem_owners(),
        mem_owners() == 992_384,
        mem_owners() <= 1_000_000,
{
}

/// `k` is a key of the set.
pub closed spec fn holds(t: Trie, k: Seq<u64>) -> bool {
    k.len() <= 9 && t.items().contains(pad(k))
}

/// How many keys it holds.
pub closed spec fn cnt(t: Trie, d: nat) -> nat {
    t.len as nat
}

/// A well-formed set of keys of `d` words, within `cap()`.
pub closed spec fn ok(t: Trie, d: nat) -> bool {
    &&& t.wf()
    &&& 1 <= d <= 9
    &&& t.len <= CAP
    &&& forall|x: int, j: int| 0 <= x < t.items().len() && 0 <= j < 9 - d ==> #[trigger] t.items()[x][j] == 0
}

/// What an operation takes, a word of the key.
pub open spec fn c_level() -> nat {
    1300
}

/// The two buffers, their slots zeroed and filled: a tick a slot each.
pub open spec fn c_new() -> nat {
    (4 * CAP + 4) as nat
}

/// Each slot is at most the size `mem_len` charges, as rustc checks at the end of this file.
pub open spec fn sized() -> bool {
    &&& slot_bytes::<[u64; 9]>() <= KEY_BYTES
    &&& slot_bytes::<u32>() <= LINK_BYTES
}

/// An exact buffer of `n` blank slots, its bytes counted.
fn filled<T: Plain>(n: usize, blank: T, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<T>)
    where
        T: Copy + Clone,
    requires
        n <= CAP,
        old(bud).n() >= 2 * n + 2,
    ensures
        r@.len() == n,
        final(bud).asked() == old(bud).asked() + n * slot_bytes::<T>(),
        old(bud).n() - (2 * n + 2) <= final(bud).n() <= old(bud).n(),
{
    let mut v: CapVec<T> = CapVec::with_slots_b(n, Tracked(bud));
    let ghost b1 = *bud;
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n <= CAP,
            v.wf(),
            v.cap() == n,
            v@.len() == j,
            bud.asked() == b1.asked(),
            bud.n() == b1.n() - j,
            b1.n() >= n,
        decreases n - j,
    {
        tick(Tracked(bud), 1);
        v.push(blank);
        j = j + 1;
    }
    v.into_vec()
}

/// The empty set, all its room reserved: nothing is asked of the allocator after this.
pub fn new(Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        old(bud).n() >= c_new(),
    ensures
        final(bud).asked() == old(bud).asked() + CAP * slot_bytes::<[u64; 9]>() + CAP * slot_bytes::<u32>(),
        sized() ==> final(bud).asked() <= old(bud).asked() + (KEY_BYTES + LINK_BYTES) * CAP,
        r.mem_len() == mem_owners(),
        old(bud).n() - final(bud).n() <= c_new(),
        forall|d: nat| 1 <= d <= 9 ==> #[trigger] ok(r, d),
        forall|d: nat| #[trigger] cnt(r, d) == 0,
        forall|k: Seq<u64>| !#[trigger] holds(r, k),
{
    reveal(nd);
    reveal(rising);
    let keys = filled(CAP, [0u64; 9], Tracked(bud));
    let links = filled(CAP, 0u32, Tracked(bud));
    proof {
        if sized() {
            assert(CAP * slot_bytes::<[u64; 9]>() + CAP * slot_bytes::<u32>() <= (KEY_BYTES + LINK_BYTES) * CAP) by (nonlinear_arith)
                requires
                    slot_bytes::<[u64; 9]>() <= KEY_BYTES,
                    slot_bytes::<u32>() <= LINK_BYTES,
            ;
        }
    }
    let r = Trie { keys, links, root: CAP, free: CAP, top: 0, len: 0, sh: Ghost(Sh::Nil), fl: Ghost(Seq::empty()) };
    proof {
        assert(r.items() =~= Seq::<Seq<u64>>::empty());
        assert(ok(r, 9));
        lemma_mem(r, 9);
    }
    r
}

/// `key` with its first `i` words cleared: the nine words that hold `key[i..]`.
fn padded(key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: [u64; 9])
    requires
        i < WORDS,
        old(bud).n() >= 9,
    ensures
        r@ == pad(key@.skip(i as int)),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 9 <= final(bud).n() <= old(bud).n(),
{
    let mut r = *key;
    let mut j: usize = 0;
    while j < i
        invariant
            j <= i < 9,
            r@.len() == 9,
            forall|x: int| 0 <= x < j ==> r@[x] == 0,
            forall|x: int| j <= x < 9 ==> r@[x] == key@[x],
            bud.asked() == old(bud).asked(),
            bud.n() == old(bud).n() - j,
            old(bud).n() >= 9,
        decreases i - j,
    {
        tick(Tracked(bud), 1);
        r[j] = 0;
        j = j + 1;
    }
    assert(r@ =~= pad(key@.skip(i as int)));
    r
}

/// The words of the zeros of a pad and the key's own.
proof fn lemma_pad(a: Seq<u64>, b: Seq<u64>)
    requires
        a.len() == b.len() <= 9,
        pad(a) == pad(b),
    ensures
        a == b,
{
    assert(a =~= pad(a).skip(9 - a.len()));
    assert(b =~= pad(b).skip(9 - b.len()));
}

/// Where the search for `k` stops says whether `k` is held.
proof fn lemma_sought(s: Seq<int>, ks: Seq<[u64; 9]>, p: int, k: Seq<u64>)
    requires
        rising(s, ks),
        0 <= p <= s.len(),
        k.len() == 9,
        forall|x: int| 0 <= x < p ==> under(ks, #[trigger] s[x], k),
        p < s.len() ==> !under(ks, s[p], k),
    ensures
        forall|x: int| 0 <= x < s.len() && ks[#[trigger] s[x]]@ == k ==> x == p,
{
    reveal(rising);
    assert forall|x: int| 0 <= x < s.len() && ks[#[trigger] s[x]]@ == k implies x == p by {
        lemma_lex_eq(ks[s[x]]@, k);
        if x > p {
            assert(lex(ks[s[p]]@, ks[s[x]]@) < 0);
        }
        if x < p {
            assert(under(ks, s[x], k));
        }
    }
}

/// Is `k` held, and where.
fn find(t: &Trie, k: &[u64; 9], Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, Ghost<int>))
    requires
        t.wf(),
        old(bud).n() >= 220,
    ensures
        r.0 == t.items().contains(k@),
        r.0 ==> 0 <= r.1@ < ino(t.sh@).len() && t.keys@[ino(t.sh@)[r.1@]]@ == k@,
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 220 <= final(bud).n() <= old(bud).n(),
        ht(t.sh@) <= 19,
{
    let ghost s = ino(t.sh@);
    proof {
        lemma_low(t.sh@);
    }
    let (m, Ghost(p)) = seek(&t.links, &t.keys, t.root, k, Ghost(t.sh@), Tracked(bud));
    proof {
        lemma_sought(s, t.keys@, p, k@);
        if t.items().contains(k@) {
            let x = choose|x: int| 0 <= x < t.items().len() && t.items()[x] == k@;
            assert(t.keys@[s[x]]@ == k@);
        }
    }
    let found = match m {
        Some(m) => {
            tick(Tracked(bud), 1);
            cmp(&t.keys[m], k, Tracked(bud)) == 0
        },
        None => false,
    };
    proof {
        if found {
            assert(t.items()[p] == k@);
        }
    }
    (found, Ghost(p))
}

/// Takes a slot no key is in, and gives it the key.
fn take_slot(t: &mut Trie, k: &[u64; 9]) -> (j: usize)
    requires
        old(t).wf(),
        old(t).len < CAP,
    ensures
        j < CAP,
        !ino(old(t).sh@).contains(j as int),
        final(t).keys@ == old(t).keys@.update(j as int, *k),
        final(t).links@ == old(t).links@,
        final(t).root == old(t).root,
        final(t).len == old(t).len,
        final(t).sh == old(t).sh,
        j < final(t).top <= CAP,
        old(t).top <= final(t).top,
        final(t).len + final(t).fl@.len() + 1 == final(t).top,
        forall|x: int| 0 <= x < final(t).fl@.len() ==> 0 <= #[trigger] final(t).fl@[x] < final(t).top,
        chain(final(t).fl@, final(t).free as int, final(t).links@),
        nd(final(t).fl@),
        !final(t).fl@.contains(j as int),
        forall|x: int| #[trigger] final(t).fl@.contains(x) ==> !ino(old(t).sh@).contains(x),
{
    reveal(nd);
    let ghost s = ino(t.sh@);
    let ghost f = t.fl@;
    let j = if t.free != CAP {
        let j = t.free;
        proof {
            assert(f.len() > 0);
            assert(f[0] == j);
            assert(f.contains(j as int));
            assert forall|x: int| #[trigger] f.skip(1).contains(x) implies f.contains(x) && x != j by {
                let q = choose|q: int| 0 <= q < f.skip(1).len() && f.skip(1)[q] == x;
                assert(f[q + 1] == x);
            }
            assert forall|x: int, y: int| 0 <= x < y < f.skip(1).len() implies #[trigger] f.skip(1)[x] != #[trigger] f.skip(1)[y] by {
                assert(f.skip(1)[x] == f[x + 1] && f.skip(1)[y] == f[y + 1]);
            }
            assert forall|x: int| 0 <= x < f.skip(1).len() implies 0 <= #[trigger] f.skip(1)[x] < t.top by {
                assert(f.skip(1)[x] == f[x + 1]);
            }
        }
        t.free = left(&t.links, j);
        t.fl = Ghost(f.skip(1));
        j
    } else {
        proof {
            assert(f.len() == 0);
            if s.contains(t.top as int) {
                let q = choose|q: int| 0 <= q < s.len() && s[q] == t.top;
                assert(s[q] < t.top);
            }
        }
        let j = t.top;
        t.top = t.top + 1;
        j
    };
    t.keys.set(j, *k);
    j
}

/// A key that no slot of `s` has, written to a slot outside it, leaves `s` as it was.
proof fn lemma_written(s: Seq<int>, a: Seq<[u64; 9]>, j: int, k: [u64; 9])
    requires
        rising(s, a),
        0 <= j < a.len(),
        !s.contains(j),
        forall|x: int| 0 <= x < s.len() ==> 0 <= #[trigger] s[x] < a.len(),
    ensures
        rising(s, a.update(j, k)),
        forall|x: int| 0 <= x < s.len() ==> #[trigger] a.update(j, k)[s[x]] == a[s[x]],
{
    reveal(rising);
    let b = a.update(j, k);
    assert forall|x: int| 0 <= x < s.len() implies #[trigger] b[s[x]] == a[s[x]] by {
        assert(s.contains(s[x]));
    }
    assert forall|x: int, y: int| 0 <= x < y < s.len() implies lex(b[#[trigger] s[x]]@, b[#[trigger] s[y]]@) < 0 by {
        assert(b[s[x]] == a[s[x]]);
        assert(b[s[y]] == a[s[y]]);
    }
}

/// An insertion at the cut keeps the keys rising, and adds one key.
proof fn lemma_rising_insert(s: Seq<int>, ks: Seq<[u64; 9]>, p: int, j: int)
    requires
        rising(s, ks),
        cuts(s, p, ks, ks[j]@),
    ensures
        rising(s.insert(p, j), ks),
        s.insert(p, j).map_values(|m: int| ks[m]@) == s.map_values(|m: int| ks[m]@).insert(p, ks[j]@),
{
    reveal(rising);
    let t = s.insert(p, j);
    let k = ks[j]@;
    assert forall|x: int, y: int| 0 <= x < y < t.len() implies lex(ks[#[trigger] t[x]]@, ks[#[trigger] t[y]]@) < 0 by {
        let x0 = if x < p { x } else { x - 1 };
        let y0 = if y < p { y } else { y - 1 };
        if x == p {
            assert(t[y] == s[y0]);
            assert(over(ks, s[y0], k));
        } else if y == p {
            assert(t[x] == s[x0]);
            assert(under(ks, s[x0], k));
        } else {
            assert(t[x] == s[x0] && t[y] == s[y0]);
        }
    }
    assert(t.map_values(|m: int| ks[m]@) =~= s.map_values(|m: int| ks[m]@).insert(p, ks[j]@));
}

/// The items with one more, or one less.
proof fn lemma_items_insert(a: Seq<Seq<u64>>, p: int, k: Seq<u64>)
    requires
        0 <= p <= a.len(),
    ensures
        forall|x: Seq<u64>| #[trigger] a.insert(p, k).contains(x) <==> x == k || a.contains(x),
{
    let t = a.insert(p, k);
    assert forall|x: Seq<u64>| #[trigger] t.contains(x) <==> x == k || a.contains(x) by {
        if t.contains(x) {
            let q = choose|q: int| 0 <= q < t.len() && t[q] == x;
            if q < p {
                assert(a[q] == x);
            } else if q > p {
                assert(a[q - 1] == x);
            }
        }
        if x == k {
            assert(t[p] == x);
        }
        if a.contains(x) {
            let q = choose|q: int| 0 <= q < a.len() && a[q] == x;
            if q < p {
                assert(t[q] == x);
            } else {
                assert(t[q + 1] == x);
            }
        }
    }
}

/// Adds the nine words `k`, which are not held.
#[verifier::spinoff_prover]
fn add(t: Trie, k: &[u64; 9], Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        t.wf(),
        t.len < CAP,
        !t.items().contains(k@),
        old(bud).n() >= 308,
    ensures
        r.wf(),
        r.len == t.len + 1,
        exists|p: int| 0 <= p <= t.items().len() && r.items() == #[trigger] t.items().insert(p, k@),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 308 <= final(bud).n() <= old(bud).n(),
{
    let mut t = t;
    let ghost t0 = t;
    let ghost s = ino(t.sh@);
    let ghost sh0 = t.sh@;
    proof {
        lemma_low(sh0);
    }
    let j = take_slot(&mut t, k);
    let ghost f = t.fl@;
    let ghost lk0 = t.links@;
    proof {
        lemma_written(s, t0.keys@, j as int, *k);
        assert forall|x: int| 0 <= x < s.len() implies t.keys@[#[trigger] s[x]]@ != t.keys@[j as int]@ by {
            assert(t.keys@[s[x]] == t0.keys@[s[x]]);
            assert(t0.items()[x] == t0.keys@[s[x]]@);
        }
    }
    let (root, Ghost(sh), Ghost(p)) = ins(&mut t.links, &t.keys, t.root, j, Ghost(sh0), Tracked(bud));
    t.root = root;
    t.sh = Ghost(sh);
    t.len = t.len + 1;
    proof {
        lemma_rising_insert(s, t.keys@, p, j as int);
        lemma_insert_has(s, p, j as int);
        assert(t.items() =~= t0.items().insert(p, k@)) by {
            assert(s.map_values(|m: int| t.keys@[m]@) =~= t0.items()) by {
                assert forall|x: int| 0 <= x < s.len() implies t.keys@[#[trigger] s[x]]@ == t0.keys@[s[x]]@ by {
                    assert(t.keys@[s[x]] == t0.keys@[s[x]]);
                }
            }
        }
        assert forall|x: int| #[trigger] f.contains(x) implies !ino(sh).contains(x) by {}
        lemma_chain_framed(f, t.free as int, lk0, t.links@, ino(sh));
        assert forall|x: int| 0 <= x < ino(sh).len() implies 0 <= #[trigger] ino(sh)[x] < t.top by {
            assert(ino(sh).contains(ino(sh)[x]));
            if ino(sh)[x] != j {
                let q = choose|q: int| 0 <= q < s.len() && s[q] == ino(sh)[x];
                assert(s[q] < t0.top);
            }
        }
    }
    t
}

/// Puts the key `key[i..]` in.
pub fn put(t: Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        i < WORDS,
        ok(t, (WORDS - i) as nat),
        cnt(t, (WORDS - i) as nat) < cap(),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() == old(bud).asked(),
        ok(r, (WORDS - i) as nat),
        cnt(r, (WORDS - i) as nat) > 0,
        cnt(r, (WORDS - i) as nat) == cnt(t, (WORDS - i) as nat) + if holds(t, key@.skip(i as int)) { 0nat } else { 1 },
        forall|x: Seq<u64>| x.len() == WORDS - i ==> #[trigger] holds(r, x) == (x == key@.skip(i as int) || holds(t, x)),
        r.mem_len() == t.mem_len(),
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
{
    let ghost d = (WORDS - i) as nat;
    let ghost t0 = t;
    let ghost own = key@.skip(i as int);
    let k = padded(key, i, Tracked(bud));
    let (found, Ghost(at)) = find(&t, &k, Tracked(bud));
    if found {
        proof {
            assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(t0, x) == (x == own || holds(t0, x)) by {}
            assert(t0.items().len() > 0);
        }
        return t;
    }
    let r = add(t, &k, Tracked(bud));
    proof {
        let p = choose|p: int| 0 <= p <= t0.items().len() && r.items() == #[trigger] t0.items().insert(p, k@);
        lemma_items_insert(t0.items(), p, k@);
        assert forall|x: int, j: int| 0 <= x < r.items().len() && 0 <= j < 9 - d implies #[trigger] r.items()[x][j] == 0 by {
            if x < p {
                assert(r.items()[x] == t0.items()[x]);
            } else if x > p {
                assert(r.items()[x] == t0.items()[x - 1]);
            } else {
                assert(r.items()[x] == k@);
                assert(k@[j] == 0);
            }
        }
        assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(r, x) == (x == own || holds(t0, x)) by {
            if pad(x) == k@ {
                lemma_pad(x, own);
            }
        }
    }
    r
}

/// Chains the slot `m`, which no node is, before the free ones.
fn release(lk: &mut Vec<u32>, m: usize, free: usize, Ghost(sh): Ghost<Sh>, Ghost(f): Ghost<Seq<int>>)
    requires
        rep(sh, old(lk)@),
        chain(f, free as int, old(lk)@),
        old(lk)@.len() == CAP,
        m < CAP,
        free <= CAP,
        !ino(sh).contains(m as int),
        !f.contains(m as int),
    ensures
        final(lk)@.len() == CAP,
        rep(sh, final(lk)@),
        chain(seq![m as int] + f, m as int, final(lk)@),
{
    proof {
        lemma_pack(0, free as int, CAP as int);
        assert(RADIX * RADIX == 170485249) by (compute_only);
    }
    let w = (free as u32) * RADIX + (CAP as u32);
    let ghost lk0 = lk@;
    lk.set(m, w);
    proof {
        let one = seq![m as int];
        assert(framed(lk0, lk@, one)) by {
            assert(one[0] == m);
        }
        lemma_other(sh, lk0, lk@, m as int);
        assert forall|x: int| #[trigger] f.contains(x) implies !one.contains(x) by {
            if one.contains(x) {
                assert(x == m);
            }
        }
        lemma_chain_framed(f, free as int, lk0, lk@, one);
        assert((seq![m as int] + f).skip(1) =~= f);
    }
}

/// The slots after one has moved from the tree to the free ones.
proof fn lemma_freed(s: Seq<int>, at: int, f: Seq<int>, top: int)
    requires
        nd(s),
        nd(f),
        0 <= at < s.len(),
        forall|x: int| 0 <= x < s.len() ==> 0 <= #[trigger] s[x] < top,
        forall|x: int| 0 <= x < f.len() ==> 0 <= #[trigger] f[x] < top,
        forall|x: int| #[trigger] f.contains(x) ==> !s.contains(x),
    ensures
        nd(s.remove(at)),
        !s.remove(at).contains(s[at]),
        !f.contains(s[at]),
        nd(seq![s[at]] + f),
        forall|x: int| 0 <= x < s.remove(at).len() ==> 0 <= #[trigger] s.remove(at)[x] < top,
        forall|x: int| 0 <= x < (seq![s[at]] + f).len() ==> 0 <= #[trigger] (seq![s[at]] + f)[x] < top,
        forall|x: int| #[trigger] (seq![s[at]] + f).contains(x) ==> !s.remove(at).contains(x),
{
    reveal(nd);
    lemma_nd_remove(s, at);
    let m = s[at];
    let g = seq![m] + f;
    let u = s.remove(at);
    assert(s.contains(m));
    assert(!f.contains(m));
    assert forall|x: int| 0 <= x < u.len() implies 0 <= #[trigger] u[x] < top by {
        let q = if x < at { x } else { x + 1 };
        assert(u[x] == s[q]);
    }
    assert forall|x: int| 0 <= x < g.len() implies 0 <= #[trigger] g[x] < top by {
        if x > 0 {
            assert(g[x] == f[x - 1]);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < g.len() implies #[trigger] g[x] != #[trigger] g[y] by {
        assert(g[y] == f[y - 1]);
        if x == 0 {
            assert(f.contains(f[y - 1]));
        } else {
            assert(g[x] == f[x - 1]);
        }
    }
    assert forall|x: int| #[trigger] g.contains(x) implies !u.contains(x) by {
        let q = choose|q: int| 0 <= q < g.len() && g[q] == x;
        if q > 0 {
            assert(g[q] == f[q - 1]);
            assert(f.contains(x));
            if u.contains(x) {
                lemma_remove_has(s, at, x);
            }
        }
    }
}

/// The keys after the one at `at` has left.
proof fn lemma_key_gone(s: Seq<int>, ks: Seq<[u64; 9]>, at: int, k: Seq<u64>)
    requires
        rising(s, ks),
        0 <= at < s.len(),
        ks[s[at]]@ == k,
    ensures
        rising(s.remove(at), ks),
        s.remove(at).map_values(|m: int| ks[m]@) == s.map_values(|m: int| ks[m]@).remove(at),
        !s.remove(at).map_values(|m: int| ks[m]@).contains(k),
{
    reveal(rising);
    let u = s.remove(at);
    assert forall|x: int, y: int| 0 <= x < y < u.len() implies lex(ks[#[trigger] u[x]]@, ks[#[trigger] u[y]]@) < 0 by {
        let x0 = if x < at { x } else { x + 1 };
        let y0 = if y < at { y } else { y + 1 };
        assert(u[x] == s[x0] && u[y] == s[y0]);
    }
    let v = u.map_values(|m: int| ks[m]@);
    assert(v =~= s.map_values(|m: int| ks[m]@).remove(at));
    if v.contains(k) {
        let x = choose|x: int| 0 <= x < v.len() && v[x] == k;
        let x0 = if x < at { x } else { x + 1 };
        assert(u[x] == s[x0]);
        if x0 < at {
            assert(lex(ks[s[x0]]@, ks[s[at]]@) < 0);
        } else {
            assert(lex(ks[s[at]]@, ks[s[x0]]@) < 0);
        }
        lemma_lex_eq(k, k);
    }
}

/// Takes out the nine words `k`, held at place `at`.
#[verifier::spinoff_prover]
fn remove(t: Trie, k: &[u64; 9], Ghost(at): Ghost<int>, Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        t.wf(),
        t.len <= CAP,
        0 <= at < ino(t.sh@).len(),
        t.keys@[ino(t.sh@)[at]]@ == k@,
        old(bud).n() >= 342,
    ensures
        r.wf(),
        r.len + 1 == t.len,
        r.keys@ == t.keys@,
        0 <= at < t.items().len(),
        t.items()[at] == k@,
        r.items() == t.items().remove(at),
        !r.items().contains(k@),
        final(bud).asked() == old(bud).asked(),
        old(bud).n() - 342 <= final(bud).n() <= old(bud).n(),
{
    reveal(removed);
    let mut t = t;
    let ghost s = ino(t.sh@);
    let ghost sh0 = t.sh@;
    let ghost f = t.fl@;
    let ghost lk0 = t.links@;
    proof {
        lemma_low(sh0);
        lemma_rising_nd(s, t.keys@);
        lemma_freed(s, at, f, t.top as int);
        lemma_key_gone(s, t.keys@, at, k@);
        assert(t.items()[at] == k@);
        if f.len() > 0 {
            assert(f.contains(f[0]));
        }
    }
    let (m, root, Ghost(sh)) = unlink(&mut t.links, &t.keys, t.root, k, Ghost(sh0), Ghost(at), Tracked(bud));
    proof {
        assert(s.contains(m as int));
        assert forall|x: int| #[trigger] f.contains(x) implies !s.contains(x) by {}
        lemma_chain_framed(f, t.free as int, lk0, t.links@, s);
    }
    release(&mut t.links, m, t.free, Ghost(sh), Ghost(f));
    t.free = m;
    t.fl = Ghost(seq![m as int] + f);
    t.root = root;
    t.sh = Ghost(sh);
    t.len = t.len - 1;
    t
}

/// Takes the key `key[i..]` out, if it is there.
pub fn del(t: Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        i < WORDS,
        ok(t, (WORDS - i) as nat),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() == old(bud).asked(),
        ok(r, (WORDS - i) as nat),
        cnt(r, (WORDS - i) as nat) + (if holds(t, key@.skip(i as int)) { 1nat } else { 0 }) == cnt(t, (WORDS - i) as nat),
        forall|x: Seq<u64>| x.len() == WORDS - i ==> #[trigger] holds(r, x) == (x != key@.skip(i as int) && holds(t, x)),
        r.mem_len() == t.mem_len(),
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
{
    let ghost d = (WORDS - i) as nat;
    let ghost t0 = t;
    let ghost own = key@.skip(i as int);
    let k = padded(key, i, Tracked(bud));
    let (found, Ghost(at)) = find(&t, &k, Tracked(bud));
    if !found {
        proof {
            assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(t0, x) == (x != own && holds(t0, x)) by {}
        }
        return t;
    }
    let r = remove(t, &k, Ghost(at), Tracked(bud));
    proof {
        let a = t0.items();
        let b = r.items();
        assert forall|x: int, j: int| 0 <= x < b.len() && 0 <= j < 9 - d implies #[trigger] b[x][j] == 0 by {
            let x0 = if x < at { x } else { x + 1 };
            assert(b[x] == a[x0]);
        }
        assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(r, x) == (x != own && holds(t0, x)) by {
            let y = pad(x);
            if b.contains(y) {
                let q = choose|q: int| 0 <= q < b.len() && b[q] == y;
                let q0 = if q < at { q } else { q + 1 };
                assert(a[q0] == y);
            }
            if a.contains(y) && y != k@ {
                let q = choose|q: int| 0 <= q < a.len() && a[q] == y;
                if q < at {
                    assert(b[q] == y);
                } else {
                    assert(b[q - 1] == y);
                }
            }
            if x != own && y == k@ {
                lemma_pad(x, own);
            }
        }
    }
    r
}

/// The least key not below (`p`, 0) has the least last word under `p`, or there is none under `p`.
proof fn lemma_first(s: Seq<int>, ks: Seq<[u64; 9]>, at: int, low: Seq<u64>)
    requires
        rising(s, ks),
        0 <= at <= s.len(),
        low.len() == 9,
        low[8] == 0,
        forall|x: int| 0 <= x < at ==> under(ks, #[trigger] s[x], low),
        at < s.len() ==> !under(ks, s[at], low),
    ensures
        at < s.len() && ks[s[at]]@.take(8) == low.take(8) ==> forall|w: u64, x: int|
            #![trigger low.take(8).push(w), s[x]]
            0 <= x < s.len() && ks[s[x]]@ == low.take(8).push(w) ==> ks[s[at]]@[8] <= w,
        !(at < s.len() && ks[s[at]]@.take(8) == low.take(8)) ==> forall|w: u64, x: int|
            #![trigger low.take(8).push(w), s[x]]
            0 <= x < s.len() ==> ks[s[x]]@ != low.take(8).push(w),
{
    reveal(rising);
    let p = low.take(8);
    assert forall|w: u64, x: int| #![trigger p.push(w), s[x]] 0 <= x < s.len() && ks[s[x]]@ == p.push(w) implies at < s.len() && ks[s[at]]@.take(8) == p
        && ks[s[at]]@[8] <= w by {
        let y = p.push(w);
        assert(ks[s[x]]@ == y);
        // `y` is not below `low`
        assert(lex(y, low) >= 0) by {
            assert forall|i: int| 0 <= i < 8 implies y[i] == low[i] by {}
            lemma_lex_at(y, low, 8);
            lemma_lex_eq(y, low);
            if y[8] == 0 {
                assert(y =~= low);
            }
        }
        if x < at {
            assert(under(ks, s[x], low));
        }
        let m = ks[s[at]]@;
        assert(lex(m, y) <= 0) by {
            if x > at {
                assert(lex(ks[s[at]]@, ks[s[x]]@) < 0);
            } else {
                lemma_lex_eq(m, y);
            }
        }
        assert(y.take(8) =~= p);
        lemma_between(low, m, y);
    }
}

/// A key between (`p`, 0) and (`p`, `w`) starts with `p` and ends at most in `w`.
proof fn lemma_between(low: Seq<u64>, m: Seq<u64>, y: Seq<u64>)
    requires
        low.len() == 9,
        m.len() == 9,
        y.len() == 9,
        low.take(8) == y.take(8),
        lex(m, low) >= 0,
        lex(m, y) <= 0,
    ensures
        m.take(8) == y.take(8),
        m[8] <= y[8],
{
    assert forall|i: int| 0 <= i < 8 implies low[i] == y[i] by {
        assert(low.take(8)[i] == y.take(8)[i]);
        assert(low.take(8)[i] == low[i] && y.take(8)[i] == y[i]);
    }
    assert forall|i: int| 0 <= i < 8 implies m[i] == y[i] by {
        lemma_same_below(low, m, y, i);
    }
    assert(m.take(8) =~= y.take(8));
    lemma_lex_at(m, y, 8);
}

proof fn lemma_same_below(low: Seq<u64>, m: Seq<u64>, y: Seq<u64>, n: int)
    requires
        low.len() == 9,
        m.len() == 9,
        y.len() == 9,
        0 <= n < 8,
        forall|i: int| 0 <= i < 8 ==> low[i] == y[i],
        lex(m, low) >= 0,
        lex(m, y) <= 0,
    ensures
        m[n] == y[n],
    decreases n,
{
    assert forall|i: int| 0 <= i < n implies m[i] == y[i] by {
        lemma_same_below(low, m, y, i);
    }
    lemma_lex_at(m, low, n);
    lemma_lex_at(m, y, n);
}

/// The least last word under `key[i..8]`.
#[verifier::spinoff_prover]
pub fn first_under(t: &Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        i < WORDS,
        ok(*t, (WORDS - i) as nat),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() == old(bud).asked(),
        r is None ==> forall|w: u64| !#[trigger] holds(*t, key@.subrange(i as int, 8).push(w)),
        r matches Some(c) ==> holds(*t, key@.subrange(i as int, 8).push(c)) && forall|w: u64|
            #[trigger] holds(*t, key@.subrange(i as int, 8).push(w)) ==> c <= w,
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
{
    let ghost own = key@.subrange(i as int, 8);
    let ghost s = ino(t.sh@);
    let mut k = padded(key, i, Tracked(bud));
    k[8] = 0;
    let ghost low = k@;
    let ghost p = low.take(8);
    proof {
        lemma_low(t.sh@);
        assert forall|w: u64| #[trigger] pad(own.push(w)) == p.push(w) by {
            assert(pad(own.push(w)) =~= p.push(w));
        }
    }
    let (m, Ghost(at)) = seek(&t.links, &t.keys, t.root, &k, Ghost(t.sh@), Tracked(bud));
    proof {
        lemma_first(s, t.keys@, at, low);
        assert forall|w: u64| #[trigger] holds(*t, own.push(w)) implies exists|x: int|
            0 <= x < s.len() && t.keys@[#[trigger] s[x]]@ == p.push(w) by {
            let x = choose|x: int| 0 <= x < t.items().len() && t.items()[x] == pad(own.push(w));
            assert(t.keys@[s[x]]@ == p.push(w));
        }
    }
    let r = match m {
        Some(m) => {
            let found = &t.keys[m];
            let mut j: usize = 0;
            let mut same = true;
            while j < 8 && same
                invariant
                    j <= 8,
                    found@.len() == 9,
                    k@ == low,
                    low.len() == 9,
                    same ==> forall|x: int| 0 <= x < j ==> found@[x] == low[x],
                    !same ==> found@.take(8) != low.take(8),
                    bud.asked() == old(bud).asked(),
                    old(bud).n() - bud.n() <= 240 + j + if same { 0int } else { 1int },
                    old(bud).n() >= 1300,
                decreases 8 - j, if same { 1int } else { 0int },
            {
                tick(Tracked(bud), 1);
                if found[j] != k[j] {
                    assert(found@.take(8)[j as int] != low.take(8)[j as int]);
                    same = false;
                } else {
                    j = j + 1;
                }
            }
            if same {
                assert(found@.take(8) =~= p);
                Some(found[8])
            } else {
                None
            }
        },
        None => None,
    };
    proof {
        if let Some(c) = r {
            let m = s[at];
            assert(t.keys@[m]@ =~= p.push(c));
            assert(t.items()[at] == pad(own.push(c)));
            assert forall|w: u64| #[trigger] holds(*t, own.push(w)) implies c <= w by {}
        } else {
            assert forall|w: u64| !#[trigger] holds(*t, own.push(w)) by {}
        }
    }
    r
}

} // verus!

const _: () = assert!(core::mem::size_of::<[u64; 9]>() <= KEY_BYTES);
const _: () = assert!(core::mem::size_of::<u32>() <= LINK_BYTES);
const _: () = assert!(core::mem::size_of::<Trie>() <= HEAD_BYTES);
