//! What `master::set_aside` reads of the acts: the packets opened, the datagrams sent and the addresses forgotten, in their order
//! (`skel`). Two lists of acts with one `skel` say the same of the client's connection IDs (row mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::credit::{bare, lemma_bare_cat};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::strip::{blank, is_rec, strip};
use crate::theorem::*;
use quic::frame::SpecFrame;

verus! {

pub open spec fn heavy(x: Act) -> bool {
    x is Opened || x is Sent || x is Dropped
}

pub open spec fn skel(a: Seq<Act>) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else if heavy(a.last()) {
        skel(a.drop_last()).push(blank(a.last()))
    } else {
        skel(a.drop_last())
    }
}

/// Loss recovery's records, and where a datagram stands, are not in it.
pub proof fn lemma_skel_strip(a: Seq<Act>)
    ensures
        skel(strip(a)) == skel(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_skel_strip(a.drop_last());
        if !is_rec(a.last()) {
            let s = strip(a.drop_last()).push(blank(a.last()));
            assert(s.drop_last() =~= strip(a.drop_last()));
            assert(s.last() == blank(a.last()));
            assert(blank(blank(a.last())) == blank(a.last()));
            assert(heavy(blank(a.last())) == heavy(a.last()));
        }
    }
}

/// Acts of none of the three kinds add nothing.
pub proof fn lemma_skel_light(a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        forall|i: int| n <= i < a.len() ==> !heavy(#[trigger] a[i]),
    ensures
        skel(a.take(n)) == skel(a),
    decreases a.len(),
{
    if n < a.len() {
        assert(!heavy(a[a.len() - 1]));
        let b = a.drop_last();
        assert forall|i: int| n <= i < b.len() implies !heavy(#[trigger] b[i]) by {
            assert(b[i] == a[i]);
        }
        lemma_skel_light(b, n);
        assert(b.take(n) =~= a.take(n));
    } else {
        assert(a.take(n) =~= a);
    }
}

proof fn lemma_skel_prefix(a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        skel(a.take(m)).is_prefix_of(skel(a)),
    decreases a.len(),
{
    if m < a.len() {
        lemma_skel_prefix(a.drop_last(), m);
        assert(a.drop_last().take(m) =~= a.take(m));
    } else {
        assert(a.take(m) =~= a);
    }
}

/// Where act `i` of the three kinds stands in `skel`.
proof fn lemma_rank(a: Seq<Act>, i: int) -> (r: int)
    requires
        0 <= i < a.len(),
        heavy(a[i]),
    ensures
        r == skel(a.take(i)).len(),
        0 <= r < skel(a).len(),
        skel(a)[r] == blank(a[i]),
        skel(a.take(i + 1)).len() == r + 1,
{
    let u = a.take(i + 1);
    assert(u.drop_last() =~= a.take(i));
    assert(u.last() == a[i]);
    lemma_skel_prefix(a, i + 1);
    let r = skel(a.take(i)).len() as int;
    assert(skel(u)[r] == blank(a[i]));
    r
}

proof fn lemma_unrank(a: Seq<Act>, r: int) -> (i: int)
    requires
        0 <= r < skel(a).len(),
    ensures
        0 <= i < a.len(),
        heavy(a[i]),
        skel(a.take(i)).len() == r,
        skel(a)[r] == blank(a[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if heavy(a.last()) && r == skel(b).len() {
        assert(a.take(a.len() - 1) =~= b);
        a.len() - 1
    } else {
        let i = lemma_unrank(b, r);
        assert(b.take(i) =~= a.take(i));
        assert(b[i] == a[i]);
        i
    }
}

proof fn lemma_rank_mono(a: Seq<Act>, i: int, m: int)
    requires
        0 <= i < m < a.len(),
        heavy(a[i]),
        heavy(a[m]),
    ensures
        skel(a.take(i)).len() < skel(a.take(m)).len(),
{
    let _ = lemma_rank(a, i);
    lemma_skel_prefix(a.take(m), i + 1);
    assert(a.take(m).take(i + 1) =~= a.take(i + 1));
}

/// The frames, without their times, the frames sent and the addresses.
proof fn lemma_folds(h: Seq<Ev>, a: Seq<Act>)
    ensures
        bare(frames_in(h, skel(a))) == bare(frames_in(h, a)),
        frames_out(h, skel(a)) == frames_out(h, a),
        addrs(h, skel(a)) == addrs(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        let (b, x) = (a.drop_last(), a.last());
        lemma_folds(h, b);
        if heavy(x) {
            let s = skel(b).push(blank(x));
            assert(s.drop_last() =~= skel(b));
            assert(s.last() == blank(x));
            assert(s == skel(a));
            match x {
                Act::Opened { at, p, .. } => {
                    let (f, g) = (
                        frs(p.kind, p.pn, time_of(h, s), ev_peer(h[at]), p.frames),
                        frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames),
                    );
                    lemma_bare_cat(frames_in(h, skel(b)), f);
                    lemma_bare_cat(frames_in(h, b), g);
                    assert(bare(f) =~= bare(g));
                },
                _ => {
                    assert(frames_in(h, s) =~= frames_in(h, skel(b)));
                    assert(frames_in(h, a) =~= frames_in(h, b));
                },
            }
            assert(frames_out(h, s) =~= frames_out(h, a));
        } else {
            assert(frames_in(h, a) =~= frames_in(h, b));
            assert(frames_out(h, a) =~= frames_out(h, b));
        }
    }
}

/// Two lists of frames that differ in their times alone give and retire the same.
proof fn lemma_bare_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        bare(frames_in(h, a)) == bare(frames_in(h, b)),
        frames_out(h, a) == frames_out(h, b),
        first_scid(a) == first_scid(b),
    ensures
        forall|s: u64| #[trigger] we_retired(h, a, s) == we_retired(h, b, s),
        forall|s: u64, c: Seq<u8>| #[trigger] is_seq(frames_in(h, a), a, s, c) == is_seq(frames_in(h, b), b, s, c),
        forall|c: Seq<u8>| #[trigger] twice_given(h, a, c) == twice_given(h, b, c),
{
    let (f, g) = (frames_in(h, a), frames_in(h, b));
    assert(f.len() == bare(f).len() && g.len() == bare(g).len());
    assert forall|i: int| 0 <= i < f.len() implies (#[trigger] f[i]).f == g[i].f by {
        assert(bare(f)[i] == bare(g)[i]);
    }
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f == f[i].f by {
        assert(bare(f)[i] == bare(g)[i]);
    }
    assert forall|s: u64| #[trigger] we_retired(h, a, s) == we_retired(h, b, s) by {}
    assert forall|s: u64, c: Seq<u8>| #[trigger] is_seq(f, a, s, c) == is_seq(g, b, s, c) by {}
    assert forall|c: Seq<u8>| #[trigger] twice_given(h, a, c) == twice_given(h, b, c) by {
        if twice_given(h, a, c) {
            let (x, y) = choose|x: u64, y: u64| x != y && #[trigger] is_seq(f, a, x, c) && #[trigger] is_seq(f, a, y, c);
            assert(is_seq(g, b, x, c) && is_seq(g, b, y, c));
        }
        if twice_given(h, b, c) {
            let (x, y) = choose|x: u64, y: u64| x != y && #[trigger] is_seq(g, b, x, c) && #[trigger] is_seq(g, b, y, c);
            assert(is_seq(f, a, x, c) && is_seq(f, a, y, c));
        }
    }
}

/// What went where.
proof fn lemma_sent_in(h: Seq<Ev>, a: Seq<Act>, i: int, c: Seq<u8>, y: Addr) -> (r: int)
    requires
        0 <= i < a.len(),
        sent_with(h, a[i], c, y),
    ensures
        0 <= r < skel(a).len(),
        r == skel(a.take(i)).len(),
        sent_with(h, skel(a)[r], c, y),
{
    lemma_rank(a, i)
}

proof fn lemma_sent_out(h: Seq<Ev>, a: Seq<Act>, r: int, c: Seq<u8>, y: Addr) -> (i: int)
    requires
        0 <= r < skel(a).len(),
        sent_with(h, skel(a)[r], c, y),
    ensures
        0 <= i < a.len(),
        r == skel(a.take(i)).len(),
        sent_with(h, a[i], c, y),
{
    lemma_unrank(a, r)
}

proof fn lemma_last_same(h: Seq<Ev>, a: Seq<Act>, i: int, c: Seq<u8>, y: Addr)
    requires
        0 <= i < a.len(),
        sent_with(h, a[i], c, y),
    ensures
        last_with(h, a, i, c) == last_with(h, skel(a), skel(a.take(i)).len() as int, c),
{
    let s = skel(a);
    let r = lemma_sent_in(h, a, i, c, y);
    if last_with(h, a, i, c) {
        assert forall|m: int, z: Addr| r < m < s.len() implies !#[trigger] sent_with(h, s[m], c, z) by {
            if sent_with(h, s[m], c, z) {
                let k = lemma_sent_out(h, a, m, c, z);
                if k < i {
                    lemma_rank_mono(a, k, i);
                } else if k > i {
                    assert(!sent_with(h, a[k], c, z));
                }
            }
        }
    }
    if last_with(h, s, r, c) {
        assert forall|m: int, z: Addr| i < m < a.len() implies !#[trigger] sent_with(h, a[m], c, z) by {
            if sent_with(h, a[m], c, z) {
                let k = lemma_sent_in(h, a, m, c, z);
                lemma_rank_mono(a, i, m);
                assert(!sent_with(h, s[k], c, z));
            }
        }
    }
}

proof fn lemma_one_id_same(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    ensures
        one_id(h, a, x, y) == one_id(h, skel(a), x, y),
{
    let s = skel(a);
    if one_id(h, a, x, y) {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Opened_p, a[j]->Opened_p] 0 <= i < a.len() && 0 <= j < a.len() && a[i] is Opened && a[j] is Opened
            && ev_peer(h[a[i]->Opened_at]) == x && ev_peer(h[a[j]->Opened_at]) == y && a[i]->Opened_p.dcid == a[j]->Opened_p.dcid;
        let u = lemma_rank(a, i);
        let v = lemma_rank(a, j);
        assert(s[u]->Opened_p == a[i]->Opened_p && s[v]->Opened_p == a[j]->Opened_p);
    }
    if one_id(h, s, x, y) {
        let (u, v) = choose|u: int, v: int| #![trigger s[u]->Opened_p, s[v]->Opened_p] 0 <= u < s.len() && 0 <= v < s.len() && s[u] is Opened && s[v] is Opened
            && ev_peer(h[s[u]->Opened_at]) == x && ev_peer(h[s[v]->Opened_at]) == y && s[u]->Opened_p.dcid == s[v]->Opened_p.dcid;
        let i = lemma_unrank(a, u);
        let j = lemma_unrank(a, v);
        assert(a[i]->Opened_p == s[u]->Opened_p && a[j]->Opened_p == s[v]->Opened_p);
    }
}

/// What `set_aside` and the client's manners are made of.
pub proof fn lemma_skel_says(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0 && a[0] is Opened,
    ensures
        first_scid(skel(a)) == first_scid(a),
        bare(frames_in(h, skel(a))) == bare(frames_in(h, a)),
        addrs(h, skel(a)) == addrs(h, a),
        forall|x: Addr, y: Addr| #[trigger] one_id(h, a, x, y) == one_id(h, skel(a), x, y),
        forall|c: Seq<u8>| #[trigger] twice_given(h, a, c) == twice_given(h, skel(a), c),
        forall|c: Seq<u8>, x: Addr| #[trigger] cid_for(h, a, c, x) == cid_for(h, skel(a), c, x),
        forall|c: Seq<u8>, x: Addr| #[trigger] counts_for(h, a, c, x) == counts_for(h, skel(a), c, x),
        forall|y: Addr| #[trigger] without_id(h, a, y) == without_id(h, skel(a), y),
{
    let s = skel(a);
    assert(s.len() > 0 && first_scid(s) == first_scid(a)) by {
        let r = lemma_rank(a, 0);
        assert(a.take(0).len() == 0);
    }
    lemma_folds(h, a);
    lemma_bare_same(h, a, s);
    assert forall|x: Addr, y: Addr| #[trigger] one_id(h, a, x, y) == one_id(h, s, x, y) by {
        lemma_one_id_same(h, a, x, y);
    }
    lemma_goes_same(h, a);
    lemma_counts_same(h, a);
    assert forall|c: Seq<u8>, x: Addr| #[trigger] cid_for(h, a, c, x) == cid_for(h, s, c, x) by {
        lemma_cid_same(h, a, c, x);
    }
    assert forall|y: Addr| #[trigger] without_id(h, a, y) == without_id(h, s, y) by {
        lemma_without_same(h, a, y);
    }
}

/// Which IDs went where they may be used from.
proof fn lemma_goes_same(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0 && a[0] is Opened,
        first_scid(skel(a)) == first_scid(a),
    ensures
        forall|c: Seq<u8>, x: Addr| #[trigger] id_goes(h, a, c, x) == id_goes(h, skel(a), c, x),
{
    let s = skel(a);
    lemma_folds(h, a);
    lemma_bare_same(h, a, s);
    assert forall|x: Addr, y: Addr| #[trigger] same_id(h, a, x, y) == same_id(h, s, x, y) by {
        lemma_chains_same(h, a, x, y);
    }
    assert forall|c: Seq<u8>, x: Addr| #[trigger] id_goes(h, a, c, x) == id_goes(h, s, c, x) by {
        if id_goes(h, a, c, x) {
            assert forall|n: int, y: Addr| 0 <= n < s.len() && #[trigger] sent_with(h, s[n], c, y) implies y == x || c.len() == 0 || same_id(h, s, x, y)
                || twice_given(h, s, c) by {
                let i = lemma_sent_out(h, a, n, c, y);
                assert(y == x || c.len() == 0 || same_id(h, a, x, y) || twice_given(h, a, c));
            }
        }
        if id_goes(h, s, c, x) {
            assert forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) implies y == x || c.len() == 0 || same_id(h, a, x, y)
                || twice_given(h, a, c) by {
                let r = lemma_sent_in(h, a, n, c, y);
                assert(y == x || c.len() == 0 || same_id(h, s, x, y) || twice_given(h, s, c));
            }
        }
    }
}

proof fn lemma_chains_same(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    ensures
        same_id(h, a, x, y) == same_id(h, skel(a), x, y),
{
    let s = skel(a);
    assert forall|u: Seq<Addr>| #[trigger] id_chain(h, a, u) == id_chain(h, s, u) by {
        assert forall|i: Addr, j: Addr| #[trigger] one_id(h, a, i, j) == one_id(h, s, i, j) by {
            lemma_one_id_same(h, a, i, j);
        }
        if id_chain(h, a, u) {
            assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < u.len() implies one_id(h, s, #[trigger] u[i], #[trigger] u[j]) by {
                assert(one_id(h, a, u[i], u[j]));
            }
        }
        if id_chain(h, s, u) {
            assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < u.len() implies one_id(h, a, #[trigger] u[i], #[trigger] u[j]) by {
                assert(one_id(h, s, u[i], u[j]));
            }
        }
    }
    if same_id(h, a, x, y) {
        let u = choose|u: Seq<Addr>| #[trigger] id_chain(h, a, u) && u[0] == x && u.last() == y;
        assert(id_chain(h, s, u));
    }
    if same_id(h, s, x, y) {
        let u = choose|u: Seq<Addr>| #[trigger] id_chain(h, s, u) && u[0] == x && u.last() == y;
        assert(id_chain(h, a, u));
    }
}

proof fn lemma_cid_same(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr)
    requires
        a.len() > 0 && a[0] is Opened,
        first_scid(skel(a)) == first_scid(a),
    ensures
        cid_for(h, a, c, x) == cid_for(h, skel(a), c, x),
{
    let s = skel(a);
    lemma_folds(h, a);
    lemma_bare_same(h, a, s);
    lemma_goes_same(h, a);
    let (f, g) = (frames_in(h, a), frames_in(h, s));
    assert(f.len() == bare(f).len() && g.len() == bare(g).len());
    assert(id_goes(h, a, c, x) == id_goes(h, s, c, x));
    assert forall|i: int| 0 <= i < f.len() implies (#[trigger] f[i]).f == g[i].f by {
        assert(bare(f)[i] == bare(g)[i]);
    }
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f == f[i].f by {
        assert(bare(f)[i] == bare(g)[i]);
    }
}

proof fn lemma_counts_same(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0 && a[0] is Opened,
        first_scid(skel(a)) == first_scid(a),
    ensures
        forall|c: Seq<u8>, x: Addr| #[trigger] counts_for(h, a, c, x) == counts_for(h, skel(a), c, x),
{
    let s = skel(a);
    lemma_folds(h, a);
    lemma_bare_same(h, a, s);
    assert forall|c: Seq<u8>, x: Addr| #[trigger] counts_for(h, a, c, x) == counts_for(h, s, c, x) by {
        let none_a = forall|n: int, y: Addr| 0 <= n < a.len() ==> !#[trigger] sent_with(h, a[n], c, y);
        let none_s = forall|n: int, y: Addr| 0 <= n < s.len() ==> !#[trigger] sent_with(h, s[n], c, y);
        if none_a {
            assert forall|n: int, y: Addr| 0 <= n < s.len() implies !#[trigger] sent_with(h, s[n], c, y) by {
                if sent_with(h, s[n], c, y) {
                    let i = lemma_sent_out(h, a, n, c, y);
                }
            }
        }
        if none_s {
            assert forall|n: int, y: Addr| 0 <= n < a.len() implies !#[trigger] sent_with(h, a[n], c, y) by {
                if sent_with(h, a[n], c, y) {
                    let r = lemma_sent_in(h, a, n, c, y);
                }
            }
        }
        assert(none_a == none_s);
        let last_a = exists|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) && (y == x || one_id(h, a, x, y));
        let last_s = exists|n: int, y: Addr| 0 <= n < s.len() && #[trigger] sent_with(h, s[n], c, y) && last_with(h, s, n, c) && (y == x || one_id(h, s, x, y));
        if last_a {
            let (n, y) = choose|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) && (y == x || one_id(h, a, x, y));
            let r = lemma_sent_in(h, a, n, c, y);
            lemma_last_same(h, a, n, c, y);
            lemma_one_id_same(h, a, x, y);
            assert(sent_with(h, s[r], c, y));
        }
        if last_s {
            let (r, y) = choose|r: int, y: Addr| 0 <= r < s.len() && #[trigger] sent_with(h, s[r], c, y) && last_with(h, s, r, c) && (y == x || one_id(h, s, x, y));
            let n = lemma_sent_out(h, a, r, c, y);
            lemma_last_same(h, a, n, c, y);
            lemma_one_id_same(h, a, x, y);
            assert(sent_with(h, a[n], c, y));
        }
        assert(last_a == last_s);
    }
}

proof fn lemma_without_same(h: Seq<Ev>, a: Seq<Act>, y: Addr)
    requires
        a.len() > 0 && a[0] is Opened,
        first_scid(skel(a)) == first_scid(a),
    ensures
        without_id(h, a, y) == without_id(h, skel(a), y),
{
    let s = skel(a);
    assert forall|d: Seq<u8>| #[trigger] cid_for(h, a, d, y) == cid_for(h, s, d, y) by {
        lemma_cid_same(h, a, d, y);
    }
    if without_id(h, a, y) {
        assert forall|n: int, d: Seq<u8>| 0 <= n < s.len() && #[trigger] sent_with(h, s[n], d, y) implies !cid_for(h, s, d, y) by {
            let i = lemma_sent_out(h, a, n, d, y);
            assert(sent_with(h, a[i], d, y));
        }
    }
    if without_id(h, s, y) {
        assert forall|n: int, d: Seq<u8>| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], d, y) implies !cid_for(h, a, d, y) by {
            let r = lemma_sent_in(h, a, n, d, y);
            assert(sent_with(h, s[r], d, y));
        }
    }
}

/// `no_id_for`, of acts with one `skel`.
pub proof fn lemma_no_id_skel(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.len() > 0 && a[0] is Opened,
        b.len() > 0 && b[0] is Opened,
        skel(a) == skel(b),
        no_id_for(h, a, x),
    ensures
        no_id_for(h, b, x),
{
    lemma_skel_says(h, a);
    lemma_skel_says(h, b);
    let m = choose|m: Map<Seq<u8>, Addr>| #[trigger] set_aside(h, a, x, m);
    assert forall|c: Seq<u8>| #[trigger] cid_for(h, b, c, x) && counts_for(h, b, c, x) implies c.len() > 0 && m.contains_key(c) && m[c] != x
        && addrs(h, b).contains(m[c]) && without_id(h, b, m[c]) by {
        assert(cid_for(h, a, c, x) && counts_for(h, a, c, x));
    }
    assert(set_aside(h, b, x, m));
}

} // verus!
