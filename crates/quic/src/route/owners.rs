//! An exact ordered set of nine-word keys, for the shell's index of reset tokens by (address, token, connection): a trie of
//! `byteq::avl` trees, one level a word, holding at most `cap()` keys, so every tree is of height at most 21 and each
//! operation of constant cost. A key is put once however often it is put, and `first` gives the least last word under the
//! other eight.
use vstd::prelude::*;

use byteq::avl::*;
use byteq::budget::{tick, Budget};

use super::map::*;

verus! {

/// Words in a key.
pub const WORDS: usize = 9;

/// A node: a tree of the next word's nodes. A key's last node has none.
pub struct Trie {
    pub kids: Tree<Trie>,
}

/// The empty set.
pub open spec fn empty() -> Trie {
    Trie { kids: None }
}

/// `k` is a key under `t`.
pub open spec fn holds(t: Trie, k: Seq<u64>) -> bool
    decreases k.len(),
{
    if k.len() == 0 {
        true
    } else {
        match mget(t.kids, k[0]) {
            Some(s) => holds(s, k.skip(1)),
            None => false,
        }
    }
}

/// The keys of `d` words under `t`, counted.
pub open spec fn cnt(t: Trie, d: nat) -> nat
    decreases d, 0nat,
{
    if d == 0 {
        1
    } else {
        tot(seq(t.kids), (d - 1) as nat)
    }
}

pub open spec fn tot(s: Seq<(u64, Trie)>, d: nat) -> nat
    decreases d, s.len() + 1,
{
    if s.len() == 0 {
        0
    } else {
        tot(s.drop_last(), d) + cnt(s.last().1, d)
    }
}

/// A trie of keys of `d` words: every tree well formed, none below the root empty, and no more keys than `cap()`.
pub open spec fn ok(t: Trie, d: nat) -> bool
    decreases d,
{
    if d == 0 {
        t.kids is None
    } else {
        &&& wf(t.kids)
        &&& cnt(t, d) <= cap()
        &&& forall|i: int|
            0 <= i < seq(t.kids).len() ==> ok((#[trigger] seq(t.kids)[i]).1, (d - 1) as nat) && (d > 1 ==> seq(seq(t.kids)[i].1.kids).len() > 0)
    }
}

/// What each node of a level holds.
spec fn kid_ok(x: Trie, d: nat) -> bool {
    ok(x, d) && (d > 0 ==> seq(x.kids).len() > 0)
}

spec fn level_ok(s: Seq<(u64, Trie)>, d: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> kid_ok((#[trigger] s[i]).1, d)
}

proof fn lemma_level(t: Trie, d: nat)
    requires
        d > 0,
        ok(t, d),
    ensures
        level_ok(seq(t.kids), (d - 1) as nat),
{
    let s = seq(t.kids);
    assert forall|i: int| 0 <= i < s.len() implies kid_ok((#[trigger] s[i]).1, (d - 1) as nat) by {
        assert(ok(s[i].1, (d - 1) as nat));
    }
}

proof fn lemma_of_level(t: Trie, d: nat)
    requires
        d > 0,
        wf(t.kids),
        cnt(t, d) <= cap(),
        level_ok(seq(t.kids), (d - 1) as nat),
    ensures
        ok(t, d),
{
    let s = seq(t.kids);
    assert forall|i: int| 0 <= i < s.len() implies ok((#[trigger] s[i]).1, (d - 1) as nat) && (d > 1 ==> seq(s[i].1.kids).len() > 0) by {
        assert(kid_ok(s[i].1, (d - 1) as nat));
    }
}

proof fn lemma_tot_app(x: Seq<(u64, Trie)>, y: Seq<(u64, Trie)>, d: nat)
    ensures
        tot(x + y, d) == tot(x, d) + tot(y, d),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        lemma_tot_app(x, y.drop_last(), d);
    }
}

proof fn lemma_tot_one(k: u64, v: Trie, d: nat)
    ensures
        tot(seq![(k, v)], d) == cnt(v, d),
{
    let s = seq![(k, v)];
    assert(s.drop_last() =~= Seq::<(u64, Trie)>::empty());
    assert(tot(s.drop_last(), d) == 0);
    assert(s.last() == (k, v));
}

/// Nodes that each hold a key: no more of them than keys.
proof fn lemma_level_len(s: Seq<(u64, Trie)>, d: nat)
    requires
        level_ok(s, d),
    ensures
        s.len() <= tot(s, d),
    decreases d, s.len() + 1,
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert(level_ok(p, d)) by {
            assert forall|i: int| 0 <= i < p.len() implies kid_ok((#[trigger] p[i]).1, d) by {
                assert(p[i] == s[i]);
            }
        }
        lemma_level_len(p, d);
        let x = s.last().1;
        assert(kid_ok(s[s.len() - 1].1, d));
        if d > 0 {
            lemma_level(x, d);
            lemma_level_len(seq(x.kids), (d - 1) as nat);
            assert(cnt(x, d) == tot(seq(x.kids), (d - 1) as nat));
        } else {
            assert(cnt(x, d) == 1);
        }
        assert(tot(s, d) == tot(p, d) + cnt(x, d));
    }
}

/// `t`'s level is `lo`, the entry `io` under `k`, and `hi`: its count, and what each part holds.
proof fn lemma_parts(t: Trie, d: nat, lo: Tree<Trie>, io: Option<Trie>, hi: Tree<Trie>, k: u64)
    requires
        d > 0,
        ok(t, d),
        seq(t.kids) == seq(lo) + opt(k, io) + seq(hi),
    ensures
        cnt(t, d) == tot(seq(lo), (d - 1) as nat) + tot(seq(hi), (d - 1) as nat) + (match io {
            Some(x) => cnt(x, (d - 1) as nat),
            None => 0,
        }),
        level_ok(seq(lo), (d - 1) as nat),
        level_ok(seq(hi), (d - 1) as nat),
        io matches Some(x) ==> kid_ok(x, (d - 1) as nat),
        seq(lo).len() <= tot(seq(lo), (d - 1) as nat),
        seq(hi).len() <= tot(seq(hi), (d - 1) as nat),
{
    let e = (d - 1) as nat;
    let (sl, sm, sh) = (seq(lo), opt(k, io), seq(hi));
    let s = seq(t.kids);
    lemma_level(t, d);
    lemma_tot_app(sl + sm, sh, e);
    lemma_tot_app(sl, sm, e);
    match io {
        Some(x) => {
            lemma_tot_one(k, x, e);
            assert(s[sl.len() as int] == (k, x));
            assert(kid_ok(s[sl.len() as int].1, e));
        },
        None => {
            assert(sm =~= Seq::<(u64, Trie)>::empty());
        },
    }
    assert forall|i: int| 0 <= i < sl.len() implies kid_ok((#[trigger] sl[i]).1, e) by {
        assert(sl[i] == s[i]);
    }
    assert forall|i: int| 0 <= i < sh.len() implies kid_ok((#[trigger] sh[i]).1, e) by {
        assert(sh[i] == s[sl.len() + sm.len() + i]);
    }
    lemma_level_len(sl, e);
    lemma_level_len(sh, e);
}

/// The level with `v` put between `lo` and `hi`.
proof fn lemma_put_level(r: Trie, d: nat, lo: Tree<Trie>, v: Trie, hi: Tree<Trie>, k: u64)
    requires
        d > 0,
        wf(r.kids),
        seq(r.kids) == seq(lo) + seq![(k, v)] + seq(hi),
        level_ok(seq(lo), (d - 1) as nat),
        level_ok(seq(hi), (d - 1) as nat),
        kid_ok(v, (d - 1) as nat),
        tot(seq(lo), (d - 1) as nat) + tot(seq(hi), (d - 1) as nat) + cnt(v, (d - 1) as nat) <= cap(),
    ensures
        ok(r, d),
        cnt(r, d) == tot(seq(lo), (d - 1) as nat) + tot(seq(hi), (d - 1) as nat) + cnt(v, (d - 1) as nat),
{
    let e = (d - 1) as nat;
    let (sl, sh, s) = (seq(lo), seq(hi), seq(r.kids));
    lemma_tot_app(sl + seq![(k, v)], sh, e);
    lemma_tot_app(sl, seq![(k, v)], e);
    lemma_tot_one(k, v, e);
    assert forall|i: int| 0 <= i < s.len() implies kid_ok((#[trigger] s[i]).1, e) by {
        if i < sl.len() {
            assert(s[i] == sl[i]);
        } else if i > sl.len() {
            assert(s[i] == sh[i - sl.len() - 1]);
        } else {
            assert(s[i] == (k, v));
        }
    }
    lemma_of_level(r, d);
}

/// The level with `lo` and `hi` joined.
proof fn lemma_join_level(r: Trie, d: nat, lo: Tree<Trie>, hi: Tree<Trie>)
    requires
        d > 0,
        wf(r.kids),
        seq(r.kids) == seq(lo) + seq(hi),
        level_ok(seq(lo), (d - 1) as nat),
        level_ok(seq(hi), (d - 1) as nat),
        tot(seq(lo), (d - 1) as nat) + tot(seq(hi), (d - 1) as nat) <= cap(),
    ensures
        ok(r, d),
        cnt(r, d) == tot(seq(lo), (d - 1) as nat) + tot(seq(hi), (d - 1) as nat),
{
    let e = (d - 1) as nat;
    let (sl, sh, s) = (seq(lo), seq(hi), seq(r.kids));
    lemma_tot_app(sl, sh, e);
    assert forall|i: int| 0 <= i < s.len() implies kid_ok((#[trigger] s[i]).1, e) by {
        if i < sl.len() {
            assert(s[i] == sl[i]);
        } else {
            assert(s[i] == sh[i - sl.len()]);
        }
    }
    lemma_of_level(r, d);
}

/// The empty set of keys of `d` words.
pub proof fn lemma_empty(d: nat)
    requires
        d > 0,
    ensures
        ok(empty(), d),
        cnt(empty(), d) == 0,
        forall|k: Seq<u64>| k.len() == d ==> !#[trigger] holds(empty(), k),
{
    assert(seq(empty().kids) =~= Seq::<(u64, Trie)>::empty());
    assert forall|k: Seq<u64>| k.len() == d implies !#[trigger] holds(empty(), k) by {
        lemma_mget_none::<Trie>(k[0]);
    }
}

/// What a `put` takes, a level.
pub open spec fn c_level() -> nat {
    1300
}

/// Puts the key `key[i..]` under `t`.
#[verifier::spinoff_prover]
pub fn put(t: Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        i < WORDS,
        ok(t, (WORDS - i) as nat),
        cnt(t, (WORDS - i) as nat) < cap(),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() <= old(bud).asked() + (WORDS - i) * node_bytes::<Trie>(),
        ok(r, (WORDS - i) as nat),
        seq(r.kids).len() > 0,
        cnt(r, (WORDS - i) as nat) == cnt(t, (WORDS - i) as nat) + if holds(t, key@.skip(i as int)) { 0nat } else { 1 },
        forall|x: Seq<u64>| x.len() == WORDS - i ==> #[trigger] holds(r, x) == (x == key@.skip(i as int) || holds(t, x)),
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
    decreases WORDS - i,
{
    let ghost d = (WORDS - i) as nat;
    let ghost key_i = key@.skip(i as int);
    let ghost t0 = t;
    let k = key[i];
    let ghost rest = key@.skip(i + 1);
    proof {
        assert(key_i.len() == d && key_i[0] == k);
        assert(key_i.skip(1) =~= rest);
        lemma_level(t0, d);
        lemma_level_len(seq(t0.kids), (d - 1) as nat);
        assert((d - 1) * c_level() + c_level() == d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
        assert((d - 1) * node_bytes::<Trie>() + node_bytes::<Trie>() == d * node_bytes::<Trie>()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
        assert(c_level() <= d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
    }
    tick(Tracked(bud), 1);
    let (lo, io, hi) = m_take_b(t.kids, k, Tracked(bud));
    proof {
        lemma_parts(t0, d, lo, io, hi, k);
    }
    let ghost io0 = io;
    let sub = match io {
        Some(s) => s,
        None => Trie { kids: None },
    };
    let ghost sub0 = sub;
    let v = if i + 1 < WORDS {
        proof {
            if io0 is None {
                lemma_empty((d - 1) as nat);
                assert(sub0 == empty());
            }
        }
        put(sub, key, i + 1, Tracked(bud))
    } else {
        Trie { kids: None }
    };
    proof {
        assert(kid_ok(v, (d - 1) as nat));
        if io0 is None && d > 1 {
            assert(!holds(sub0, rest));
        }
        assert(holds(t0, key_i) == (io0 is Some && holds(sub0, rest)));
        if d == 1 {
            assert(rest.len() == 0);
        }
    }
    let kids = m_put_b(lo, k, v, hi, Tracked(bud));
    let r = Trie { kids };
    proof {
        lemma_put_level(r, d, lo, v, hi, k);
        lemma_put_view(t0.kids, lo, io0, hi, k, r.kids, Some(v));
        assert(seq(r.kids)[seq(lo).len() as int] == (k, v));
        assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(r, x) == (x == key_i || holds(t0, x)) by {
            if x[0] == k {
                assert(x == key_i <==> x.skip(1) =~= rest) by {
                    if x.skip(1) =~= rest {
                        assert(x =~= key_i) by {
                            assert forall|j: int| 0 <= j < d implies x[j] == key_i[j] by {
                                if j > 0 {
                                    assert(x[j] == x.skip(1)[j - 1]);
                                    assert(key_i[j] == rest[j - 1]);
                                }
                            }
                        }
                    }
                }
                if d > 1 {
                    assert(holds(v, x.skip(1)) == (x.skip(1) == rest || holds(sub0, x.skip(1))));
                    if io0 is None {
                        assert(!holds(sub0, x.skip(1)));
                    }
                } else {
                    assert(x.skip(1) =~= rest);
                }
            }
        }
    }
    r
}

/// Takes the key `key[i..]` from under `t`, if it is there.
#[verifier::spinoff_prover]
pub fn del(t: Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Trie)
    requires
        i < WORDS,
        ok(t, (WORDS - i) as nat),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() <= old(bud).asked() + (WORDS - i) * node_bytes::<Trie>(),
        ok(r, (WORDS - i) as nat),
        cnt(r, (WORDS - i) as nat) + (if holds(t, key@.skip(i as int)) { 1nat } else { 0 }) == cnt(t, (WORDS - i) as nat),
        forall|x: Seq<u64>| x.len() == WORDS - i ==> #[trigger] holds(r, x) == (x != key@.skip(i as int) && holds(t, x)),
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
    decreases WORDS - i,
{
    let ghost d = (WORDS - i) as nat;
    let ghost key_i = key@.skip(i as int);
    let ghost t0 = t;
    let k = key[i];
    let ghost rest = key@.skip(i + 1);
    proof {
        assert(key_i.len() == d && key_i[0] == k);
        assert(key_i.skip(1) =~= rest);
        lemma_level(t0, d);
        lemma_level_len(seq(t0.kids), (d - 1) as nat);
        assert((d - 1) * c_level() + c_level() == d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
        assert((d - 1) * node_bytes::<Trie>() + node_bytes::<Trie>() == d * node_bytes::<Trie>()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
        assert(c_level() <= d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
    }
    tick(Tracked(bud), 1);
    let (lo, io, hi) = m_take_b(t.kids, k, Tracked(bud));
    proof {
        lemma_parts(t0, d, lo, io, hi, k);
    }
    let ghost io0 = io;
    let left: Option<Trie> = match io {
        Some(sub) => {
            let ghost sub0 = sub;
            if i + 1 < WORDS {
                let v = del(sub, key, i + 1, Tracked(bud));
                if v.kids.is_some() {
                    proof {
                        lemma_seq_node(v.kids);
                        assert forall|y: Seq<u64>| y.len() == d - 1 implies #[trigger] holds(v, y) == (y != rest && holds(sub0, y)) by {}
                    }
                    Some(v)
                } else {
                    proof {
                        assert(seq(v.kids) =~= Seq::<(u64, Trie)>::empty());
                        assert(v == empty());
                        lemma_empty((d - 1) as nat);
                        assert forall|y: Seq<u64>| y.len() == d - 1 && y != rest implies !#[trigger] holds(sub0, y) by {
                            assert(!holds(empty(), y));
                            assert(holds(v, y) == (y != rest && holds(sub0, y)));
                        }
                    }
                    None
                }
            } else {
                None
            }
        },
        None => None,
    };
    let ghost left0 = left;
    proof {
        assert(holds(t0, key_i) == (io0 is Some && holds(io0->0, rest)));
        if d > 1 {
            assert forall|y: Seq<u64>| y.len() == d - 1 && io0 is Some implies (left0 is Some && holds(left0->0, y)) == (y != rest
                && #[trigger] holds(io0->0, y)) by {}
        }
        if d == 1 {
            assert(rest.len() == 0);
        }
        // what is left under `k`, key by key
        if io0 is Some && d > 1 && left0 is None {
            lemma_empty((d - 1) as nat);
        }
    }
    let ghost lost: nat = if holds(t0, key_i) { 1 } else { 0 };
    proof {
        match left0 {
            Some(v) => {
                assert(cnt(v, (d - 1) as nat) + lost == cnt(io0->0, (d - 1) as nat));
            },
            None => {
                if let Some(s) = io0 {
                    assert(cnt(s, (d - 1) as nat) == lost);
                }
            },
        }
    }
    let r = match left {
        Some(v) => {
            let kids = m_put_b(lo, k, v, hi, Tracked(bud));
            let r = Trie { kids };
            proof {
                lemma_put_level(r, d, lo, v, hi, k);
                lemma_put_view(t0.kids, lo, io0, hi, k, r.kids, Some(v));
            }
            r
        },
        None => {
            let kids = m_join_b(lo, hi, Ghost(k), Tracked(bud));
            let r = Trie { kids };
            proof {
                lemma_join_level(r, d, lo, hi);
                assert(seq(r.kids) =~= seq(lo) + opt(k, None::<Trie>) + seq(hi));
                lemma_put_view(t0.kids, lo, io0, hi, k, r.kids, None);
            }
            r
        },
    };
    proof {
        assert forall|x: Seq<u64>| x.len() == d implies #[trigger] holds(r, x) == (x != key_i && holds(t0, x)) by {
            assert(holds(t0, x) == (mget(t0.kids, x[0]) matches Some(s) && holds(s, x.skip(1))));
            assert(holds(r, x) == (mget(r.kids, x[0]) matches Some(s) && holds(s, x.skip(1))));
            if x[0] == k {
                assert(x == key_i <==> x.skip(1) =~= rest) by {
                    if x.skip(1) =~= rest {
                        assert(x =~= key_i) by {
                            assert forall|j: int| 0 <= j < d implies x[j] == key_i[j] by {
                                if j > 0 {
                                    assert(x[j] == x.skip(1)[j - 1]);
                                    assert(key_i[j] == rest[j - 1]);
                                }
                            }
                        }
                    }
                }
                assert(mget(r.kids, k) == left0);
                assert(mget(t0.kids, k) == io0);
                if d == 1 {
                    assert(x.skip(1) =~= rest);
                    assert(left0 is None);
                } else if io0 is Some {
                    let y = x.skip(1);
                    assert(y.len() == d - 1);
                    assert((left0 is Some && holds(left0->0, y)) == (y != rest && holds(io0->0, y)));
                } else {
                    assert(left0 is None);
                }
            } else {
                assert(mget(r.kids, x[0]) == mget(t0.kids, x[0]));
                assert(x != key_i);
            }
        }
    }
    r
}

/// The least last word under `key[i..8]`.
#[verifier::spinoff_prover]
pub fn first_under(t: &Trie, key: &[u64; 9], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        i < WORDS,
        ok(*t, (WORDS - i) as nat),
        old(bud).n() >= (WORDS - i) * c_level(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is None ==> forall|w: u64| !#[trigger] holds(*t, key@.subrange(i as int, 8).push(w)),
        r matches Some(c) ==> holds(*t, key@.subrange(i as int, 8).push(c)) && forall|w: u64|
            #[trigger] holds(*t, key@.subrange(i as int, 8).push(w)) ==> c <= w,
        old(bud).n() - final(bud).n() <= (WORDS - i) * c_level(),
    decreases WORDS - i,
{
    let ghost d = (WORDS - i) as nat;
    let ghost p = key@.subrange(i as int, 8);
    proof {
        lemma_level(*t, d);
        lemma_level_len(seq(t.kids), (d - 1) as nat);
        assert((d - 1) * c_level() + c_level() == d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
        assert(c_level() <= d * c_level()) by (nonlinear_arith)
            requires
                d >= 1,
        ;
    }
    if i == 8 {
        proof {
            lemma_small_ht(t.kids);
            assert(p.len() == 0);
            assert forall|w: u64| #[trigger] holds(*t, p.push(w)) == (mget(t.kids, w) is Some) by {
                assert(p.push(w).len() == 1 && p.push(w)[0] == w);
                assert(p.push(w).skip(1).len() == 0);
                if let Some(s) = mget(t.kids, w) {
                    assert(holds(s, p.push(w).skip(1)));
                }
            }
            lemma_wf_sorted(t.kids);
            assert((WORDS - i) * c_level() == 1300);
            assert(c_first() == 1);
            assert(c_first() * (ht(t.kids) + 1) <= 22);
        }
        match first_b(&t.kids, Tracked(bud)) {
            Some((w, _)) => {
                proof {
                    lemma_mget_at(t.kids, 0);
                    assert forall|x: u64| #[trigger] holds(*t, p.push(x)) implies w <= x by {
                        lemma_mget_some(t.kids, x);
                        let j = choose|j: int| 0 <= j < seq(t.kids).len() && #[trigger] seq(t.kids)[j] == (x, mget(t.kids, x)->0);
                        if j > 0 {
                            assert(seq(t.kids)[0].0 < seq(t.kids)[j].0);
                        }
                    }
                }
                Some(w)
            },
            None => {
                proof {
                    assert forall|x: u64| !#[trigger] holds(*t, p.push(x)) by {
                        if mget(t.kids, x) is Some {
                            lemma_mget_some(t.kids, x);
                        }
                    }
                }
                None
            },
        }
    } else {
        let k = key[i];
        let ghost q = key@.subrange(i + 1, 8);
        proof {
            assert forall|w: u64| #[trigger] holds(*t, p.push(w)) == (mget(t.kids, k) matches Some(s) && holds(s, q.push(w))) by {
                assert(p.push(w)[0] == k);
                assert(p.push(w).skip(1) =~= q.push(w));
            }
        }
        tick(Tracked(bud), 1);
        match m_get_b(&t.kids, k, Tracked(bud)) {
            Some(s) => {
                proof {
                    lemma_mget_some(t.kids, k);
                }
                first_under(s, key, i + 1, Tracked(bud))
            },
            None => None,
        }
    }
}

} // verus!
