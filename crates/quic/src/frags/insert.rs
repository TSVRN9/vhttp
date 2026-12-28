#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use vstd::prelude::*;

verus! {

broadcast use vstd::set_lib::range_set_properties;

// ---- The merged bytes (D3 steps 3-5).

/// The byte at `k` of the merged bytes: that of the chunk of `c` holding `k`, else the frame's.
pub(super) open spec fn src(c: Seq<(nat, Seq<u8>)>, d: Seq<u8>, off: nat, k: nat) -> u8 {
    if pos(c).contains(k) {
        at(c, k)
    } else {
        d[k - off]
    }
}

/// The cursor `ci` at position `q`: every chunk before it ends by `q`, and it does not.
pub(super) open spec fn cur(c: Seq<(nat, Seq<u8>)>, ci: int, q: nat) -> bool {
    &&& 0 <= ci <= c.len()
    &&& forall|j: int| 0 <= j < ci ==> end(#[trigger] c[j]) <= q
    &&& ci < c.len() ==> q < end(c[ci])
}

/// Every chunk of `f` starts at or after `a` and ends by `b`.
pub(super) open spec fn within(f: Seq<(nat, Seq<u8>)>, a: nat, b: nat) -> bool {
    forall|j: int| 0 <= j < f.len() ==> a <= #[trigger] f[j].0 && end(f[j]) <= b
}

/// Every chunk of `f` ends by `a`.
pub(super) open spec fn ends_le(f: Seq<(nat, Seq<u8>)>, a: nat) -> bool {
    forall|j: int| 0 <= j < f.len() ==> end(#[trigger] f[j]) <= a
}

/// Every chunk of `f` starts at or after `a`.
pub(super) open spec fn starts_ge(f: Seq<(nat, Seq<u8>)>, a: nat) -> bool {
    forall|j: int| 0 <= j < f.len() ==> #[trigger] f[j].0 >= a
}

/// Every position of `[a, b)` that `c` does not hold is in the frame's `[s, e)`.
pub(super) open spec fn cov(c: Seq<(nat, Seq<u8>)>, a: nat, b: nat, s: nat, e: nat) -> bool {
    forall|k: nat| a <= k < b && !#[trigger] pos(c).contains(k) ==> s <= k < e
}

/// Every position of `[s, e)` at or past `b` is held by `rest`.
pub(super) open spec fn cov2(rest: Seq<(nat, Seq<u8>)>, b: nat, s: nat, e: nat) -> bool {
    forall|k: nat| s <= k < e && k >= b ==> #[trigger] pos(rest).contains(k)
}

/// The first chunk of `rest`, if it starts at `b`, holds at least `K` bytes.
pub(super) open spec fn front_ok(rest: Seq<(nat, Seq<u8>)>, b: nat) -> bool {
    rest.len() > 0 && rest[0].0 == b ==> rest[0].1.len() >= K
}

/// A kept `Rc` as chunks.
pub(super) open spec fn zs(z: Option<(u64, CapVec<u8>)>) -> Seq<(nat, Seq<u8>)> {
    match z {
        Some(x) => seq![(x.0 as nat, x.1@)],
        None => Seq::empty(),
    }
}

/// The length of the next piece with `rem` merged bytes left: `CAP`, but the last two split evenly if the last would
/// hold fewer than `K`.
pub(super) open spec fn plen(rem: nat) -> nat {
    if rem <= CAP {
        rem
    } else if rem < CAP + K {
        rem / 2
    } else {
        CAP as nat
    }
}

/// The number of pieces of `x` bytes: `ceil(x / CAP)`.
pub(super) open spec fn npc(x: int) -> int {
    (x + CAP - 1) / (CAP as int)
}

/// `n` bytes from position `q` into a fresh `CapVec` of capacity `n` (its `n` zero-filled slots, ruling R8), by exactly
/// `n` pushes: those of the chunk of `cl` holding the position (`ci` the cursor), else `data`'s at `q - off`.
pub(super) fn fill(cl: &CapVec<(u64, CapVec<u8>)>, data: &[u8], off: u64, q: u64, n: u64, ci: usize) -> (r: (
    CapVec<u8>,
    usize,
    Ghost<nat>,
))
    requires
        cl.wf(),
        cwf(cl@),
        ok(mp(cl@)),
        cur(mp(cl@), ci as int, q as nat),
        q + n <= VARINT_MAX,
        n <= CAP,
        forall|k: nat| q <= k < q + n && !#[trigger] pos(mp(cl@)).contains(k) ==> off <= k < off + data@.len(),
    ensures
        r.0.wf(),
        r.0.cap() == r.0@.len(),
        r.0@ == Seq::new(n as nat, |j: int| src(mp(cl@), data@, off as nat, (q + j) as nat)),
        cur(mp(cl@), r.1 as int, (q + n) as nat),
        r.2@ == 2 * n + 1,
{
    let ghost c = mp(cl@);
    let ghost mut work: nat = 1;
    let mut v: CapVec<u8> = CapVec::new(n as usize);
    let mut j: u64 = 0;
    let mut ci = ci;
    proof {
        work = work + n as nat;
        lemma_at_ok(c);
        assert(v@ =~= Seq::new(0, |i: int| src(c, data@, off as nat, (q + i) as nat)));
    }
    while j < n
        invariant
            cl.wf(),
            cwf(cl@),
            ok(c),
            c == mp(cl@),
            j <= n,
            q + n <= VARINT_MAX,
            v.wf(),
            v.cap() == n,
            cur(c, ci as int, (q + j) as nat),
            v@ == Seq::new(j as nat, |i: int| src(c, data@, off as nat, (q + i) as nat)),
            forall|k: nat| q <= k < q + n && !#[trigger] pos(c).contains(k) ==> off <= k < off + data@.len(),
            forall|i: int, k: nat| #[trigger] inf(c, i, k) ==> pos(c).contains(k) && at(c, k) == c[i].1[k - c[i].0],
            work == 1 + n + j,
        decreases n - j,
    {
        let p = q + j;
        let ghost v0 = v@;
        if ci < cl.len() && cl.index(ci).0 <= p {
            proof {
                assert(c[ci as int] == (cl@[ci as int].0 as nat, cl@[ci as int].1@));
                assert(inf(c, ci as int, p as nat));
                assert(end(c[ci as int]) <= VARINT_MAX);
            }
            let b = *cl.index(ci).1.index((p - cl.index(ci).0) as usize);
            v.push(b);
            if p + 1 == cl.index(ci).0 + cl.index(ci).1.len() as u64 {
                proof {
                    if ci + 1 < c.len() {
                        assert(end(c[ci as int]) <= c[ci + 1].0);
                    }
                }
                ci = ci + 1;
            }
        } else {
            proof {
                if pos(c).contains(p as nat) {
                    let i = choose|i: int| inf(c, i, p as nat);
                    if i > ci {
                        assert(end(c[ci as int]) <= c[i].0);
                    }
                    assert(false);
                }
            }
            v.push(data[(p - off) as usize]);
        }
        j = j + 1;
        proof {
            work = work + 1;
            assert(v@ =~= Seq::new(j as nat, |i: int| src(c, data@, off as nat, (q + i) as nat)));
        }
    }
    (v, ci, Ghost(work))
}

/// One piece: `ps` extended by the chunk `(q, v)` stays in order and covers `[s0, q + n)`.
pub(super) proof fn lemma_piece(ps: Seq<(u64, CapVec<u8>)>, q: u64, v: CapVec<u8>, s0: nat)
    requires
        ok(mp(ps)),
        s0 <= q,
        pos(mp(ps)) == Set::range(s0, q as nat),
        ps.len() > 0 ==> end(mp(ps).last()) == q,
        ps.len() == 0 ==> q == s0,
        0 < v@.len() <= CAP,
        q + v@.len() <= VARINT_MAX,
        ps.len() > 0 ==> v@.len() >= K,
    ensures
        ok(mp(ps.push((q, v)))),
        pos(mp(ps.push((q, v)))) == Set::range(s0, (q + v@.len()) as nat),
        end(mp(ps.push((q, v))).last()) == q + v@.len(),
        mp(ps.push((q, v))) == mp(ps).push((q as nat, v@)),
{
    let a = mp(ps);
    let g = mp(ps.push((q, v)));
    assert(g =~= a.push((q as nat, v@)));
    assert(a.push((q as nat, v@)) == a + seq![(q as nat, v@)]);
    if a.len() > 0 {
        assert(a.last() == a[a.len() - 1]);
    }
    lemma_ok_cat(a, seq![(q as nat, v@)]);
    assert(g.drop_last() =~= a);
    assert(g.last() == (q as nat, v@));
    lemma_pos_last(g);
    assert(pos(g.drop_last()) == pos(a));
    assert(Set::range(s0, q as nat) + Set::range(q as nat, (q + v@.len()) as nat) =~= Set::range(
        s0,
        (q + v@.len()) as nat,
    ));
}

/// The pieces' lengths: each in `1..=CAP`, at least `K` when `rem >= K`, leaving 0 or at least `K`, and the count
/// left, `ceil(rem / CAP)`, drops by one.
pub(super) proof fn lemma_plen(rem: nat)
    requires
        rem > 0,
    ensures
        0 < plen(rem) <= CAP,
        plen(rem) <= rem,
        rem >= K ==> plen(rem) >= K,
        rem - plen(rem) == 0 || rem - plen(rem) >= K,
        npc(rem - plen(rem)) + 1 == npc(rem as int),
{
}

/// The pieces `p` cut so far, up to `q`, of the merged bytes of `[s0, me2)`.
#[verifier::opaque]
pub(super) open spec fn pcs(p: Seq<(nat, Seq<u8>)>, s0: nat, q: nat, me2: nat, c: Seq<(nat, Seq<u8>)>, d: Seq<u8>, off: nat) -> bool {
    &&& ok(p)
    &&& pos(p) == Set::range(s0, q)
    &&& p.len() > 0 ==> p[0].0 == s0 && end(p.last()) == q
    &&& p.len() == 0 <==> q == s0
    &&& p.len() > 0 && q < me2 ==> me2 - q >= K
    &&& p.len() > 0 && me2 - s0 >= K ==> p[0].1.len() >= K
    &&& forall|i: int, k: nat| #[trigger] inf(p, i, k) ==> p[i].1[k - p[i].0] == src(c, d, off, k)
    &&& p.len() * K <= (q - s0) + K
    &&& p.len() + npc(me2 - q) == npc(me2 - s0)
}

/// No piece yet.
pub(super) proof fn lemma_pcs_empty(s0: nat, me2: nat, c: Seq<(nat, Seq<u8>)>, d: Seq<u8>, off: nat)
    requires
        s0 < me2,
    ensures
        pcs(Seq::empty(), s0, s0, me2, c, d, off),
{
    reveal(pcs);
    lemma_pos_empty(Seq::<(nat, Seq<u8>)>::empty());
    assert(Set::range(s0, s0) =~= Set::<nat>::empty());
}

/// One more piece `(q, v)` of `plen(me2 - q)` merged bytes.
pub(super) proof fn lemma_pcs_step(
    ps: Seq<(u64, CapVec<u8>)>,
    q: u64,
    v: CapVec<u8>,
    s0: nat,
    me2: nat,
    c: Seq<(nat, Seq<u8>)>,
    d: Seq<u8>,
    off: nat,
)
    requires
        pcs(mp(ps), s0, q as nat, me2, c, d, off),
        s0 <= q < me2 <= VARINT_MAX,
        v@.len() == plen((me2 - q) as nat),
        v@ == Seq::new(v@.len(), |j: int| src(c, d, off, (q + j) as nat)),
    ensures
        pcs(mp(ps.push((q, v))), s0, (q + v@.len()) as nat, me2, c, d, off),
{
    reveal(pcs);
    let p = mp(ps);
    let g = mp(ps.push((q, v)));
    lemma_plen((me2 - q) as nat);
    lemma_piece(ps, q, v, s0);
    assert forall|i: int, k: nat| #[trigger] inf(g, i, k) implies g[i].1[k - g[i].0] == src(c, d, off, k) by {
        if i < p.len() {
            assert(g[i] == p[i]);
            assert(inf(p, i, k));
        } else {
            assert(g[i] == (q as nat, v@));
            assert(v@[k - q] == src(c, d, off, (q + (k - q)) as nat));
        }
    }
    if p.len() > 0 {
        assert(g[0] == p[0]);
    }
}

/// The pieces cut so far against `npc(me2 - s0)`, the exact count `fill_all`'s list is made for: room for one more
/// while bytes are left, all of it used once none are.
pub(super) proof fn lemma_pcs_count(p: Seq<(nat, Seq<u8>)>, s0: nat, q: nat, me2: nat, c: Seq<(nat, Seq<u8>)>, d: Seq<u8>, off: nat)
    requires
        pcs(p, s0, q, me2, c, d, off),
        q <= me2,
    ensures
        q < me2 ==> p.len() < npc(me2 - s0),
        q == me2 ==> p.len() == npc(me2 - s0),
{
    reveal(pcs);
}

/// All pieces cut: what `close_up` needs of them.
pub(super) proof fn lemma_pcs_done(p: Seq<(nat, Seq<u8>)>, s0: nat, me2: nat, c: Seq<(nat, Seq<u8>)>, d: Seq<u8>, off: nat)
    requires
        pcs(p, s0, me2, me2, c, d, off),
        s0 < me2,
    ensures
        ok(p),
        p.len() > 0,
        p[0].0 == s0,
        end(p.last()) == me2,
        p.len() * K <= (me2 - s0) + K,
{
    reveal(pcs);
}

/// D3 step 5: the merged bytes of `[s0, me2)` (`cl`'s where a chunk of it holds them, else the frame's) cut into fresh
/// pieces of `plen` bytes, each a `CapVec` of exactly its capacity, in a list made for exactly their count
/// `npc(me2 - s0)` (design §6.6: each piece a slot write and the counter; the list's slots each written when it is
/// made).
pub(super) fn fill_all(cl: &CapVec<(u64, CapVec<u8>)>, data: &[u8], off: u64, s0: u64, me2: u64, _s: u64, _e: u64) -> (r: (
    CapVec<(u64, CapVec<u8>)>,
    Ghost<nat>,
))
    requires
        cl.wf(),
        cwf(cl@),
        ok(mp(cl@)),
        within(mp(cl@), s0 as nat, me2 as nat),
        cov(mp(cl@), s0 as nat, me2 as nat, _s as nat, _e as nat),
        off <= _s,
        _e == off + data@.len(),
        s0 < me2 <= VARINT_MAX,
        me2 - s0 <= (_e - _s) + 4 * K,
        _e - _s <= isize::MAX,
    ensures
        r.0.wf(),
        cwf(r.0@),
        pcs(mp(r.0@), s0 as nat, me2 as nat, me2 as nat, mp(cl@), data@, off as nat),
        r.0.cap() == r.0@.len(),
        r.1@ == 2 * (me2 - s0) + 3 * r.0@.len() + 1,
{
    let ghost c = mp(cl@);
    let ghost mut work: nat = 1;
    proof {
        assert((me2 - s0 + (CAP - 1)) / (CAP as int) <= usize::MAX);
    }
    let np = ((me2 - s0 + (CAP - 1)) / CAP) as usize;
    let mut ps: CapVec<(u64, CapVec<u8>)> = CapVec::new(np);
    proof {
        work = work + np as nat;
    }
    let mut q = s0;
    let mut ci: usize = 0;
    proof {
        assert(mp(ps@) =~= Seq::<(nat, Seq<u8>)>::empty());
        lemma_pcs_empty(s0 as nat, me2 as nat, c, data@, off as nat);
        if c.len() > 0 {
            assert(s0 <= c[0].0);
        }
    }
    while q < me2
        invariant
            cl.wf(),
            cwf(cl@),
            ps.wf(),
            ps.cap() == np,
            np == npc(me2 - s0),
            cwf(ps@),
            ok(c),
            c == mp(cl@),
            within(c, s0 as nat, me2 as nat),
            cov(c, s0 as nat, me2 as nat, _s as nat, _e as nat),
            off <= _s,
            _e == off + data@.len(),
            s0 <= q <= me2 <= VARINT_MAX,
            pcs(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat),
            cur(c, ci as int, q as nat),
            work == 1 + np + 2 * (q - s0) + 2 * ps@.len(),
        decreases me2 - q,
    {
        let rem = me2 - q;
        let n = if rem <= CAP {
            rem
        } else if rem < CAP + K {
            rem / 2
        } else {
            CAP
        };
        proof {
            lemma_plen(rem as nat);
            assert(n == plen(rem as nat));
        }
        let (v, ci2, Ghost(cf)) = fill(cl, data, off, q, n, ci);
        proof {
            lemma_pcs_count(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat);
            lemma_pcs_step(ps@, q, v, s0 as nat, me2 as nat, c, data@, off as nat);
        }
        let ghost ps0 = ps@;
        ps.push((q, v));
        q = q + n;
        ci = ci2;
        proof {
            work = work + cf + 1;
            assert(ps@ =~= ps0 + seq![ps@.last()]);
            lemma_cwf_cat(ps0, seq![ps@.last()]);
        }
    }
    proof {
        lemma_pcs_count(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat);
    }
    (ps, Ghost(work))
}

/// The number of entries of `t`, counted by a walk over every node.
pub(super) fn size<V>(t: &Tree<V>) -> (r: (usize, Ghost<nat>))
    requires
        seq(*t).len() <= usize::MAX,
    ensures
        r.0 == seq(*t).len(),
        r.1@ == 2 * seq(*t).len() + 1,
    decreases *t,
{
    let ghost mut work: nat = 1;
    match t {
        None => (0, Ghost(work)),
        Some(b) => {
            proof {
                lemma_seq_node(*t);
            }
            let (a, Ghost(ca)) = size(&b.left);
            let (c, Ghost(cc)) = size(&b.right);
            proof {
                work = work + ca + cc;
            }
            (a + 1 + c, Ghost(work))
        },
    }
}

/// The height of the balanced tree `build` makes of `n` entries.
pub(super) open spec fn hb(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        1 + hb(n / 2)
    }
}

pub(super) proof fn lemma_hb_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        hb(a) <= hb(b),
    decreases a,
{
    if a > 0 {
        lemma_hb_mono(a / 2, b / 2);
    }
}

pub(super) proof fn lemma_hb_succ(m: nat)
    ensures
        hb(m + 1) <= hb(m) + 1,
    decreases m,
{
    if m > 0 && (m + 1) / 2 != m / 2 {
        lemma_hb_succ(m / 2);
        assert((m + 1) / 2 == m / 2 + 1);
    }
}

pub(super) proof fn lemma_hb_le(n: nat)
    ensures
        hb(n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_hb_le(n / 2);
    }
}

pub(super) proof fn lemma_hb_pow(n: nat, k: nat)
    requires
        n < pow2(k),
    ensures
        hb(n) <= k,
    decreases k,
{
    if n > 0 {
        if k == 0 {
            lemma2_to64();
        } else {
            lemma_pow2_unfold(k);
            lemma_hb_pow(n / 2, (k - 1) as nat);
        }
    }
}

/// `sorted` holds for a prefix.
pub(super) proof fn lemma_sorted_take<V>(s: Seq<(u64, V)>, n: int)
    requires
        sorted(s),
        0 <= n <= s.len(),
    ensures
        sorted(s.take(n)),
{
    let t = s.take(n);
    assert forall|i: int, j: int| #![trigger t[i], t[j]] 0 <= i < j < t.len() implies t[i].0 < t[j].0 by {
        assert(t[i] == s[i] && t[j] == s[j]);
    }
}

/// The node `build` makes: its parts, ordered and balanced, form a wf tree of height `hb(n)`.
pub(super) proof fn lemma_build_node(o: Seq<(u64, CapVec<u8>)>, n: nat, l: Tree<CapVec<u8>>, k: u64, x: CapVec<u8>, r: Tree<CapVec<u8>>)
    requires
        sorted(o),
        0 < n <= o.len(),
        crate::avl::wf(l),
        crate::avl::wf(r),
        seq(r) == o.skip(o.len() - n / 2),
        o[o.len() - n / 2 - 1] == (k, x),
        seq(l) == o.subrange(o.len() - n, o.len() - n / 2 - 1),
        ht(l) == hb((n - 1 - n / 2) as nat),
        ht(r) == hb(n / 2),
        n <= usize::MAX,
    ensures
        keys_lt(l, k),
        keys_gt(r, k),
        ht(l) <= ht(r) <= ht(l) + 1,
        ht(r) + 1 == hb(n),
        hb(n) <= 65,
        seq(l) + seq![(k, x)] + seq(r) == o.skip(o.len() - n),
{
    let m = o.len() as int;
    let nr = n / 2;
    let nl = (n - 1 - nr) as nat;
    lemma_hb_mono(nl, nr);
    lemma_hb_succ(nl);
    lemma_hb_mono(nr, nl + 1);
    lemma2_to64();
    lemma_hb_pow(n, 64);
    assert forall|i: int| 0 <= i < seq(l).len() implies #[trigger] seq(l)[i].0 < k by {
        assert(seq(l)[i] == o[m - n + i]);
    }
    assert forall|i: int| 0 <= i < seq(r).len() implies #[trigger] seq(r)[i].0 > k by {
        assert(seq(r)[i] == o[m - nr + i]);
    }
    assert(seq(l) + seq![(k, x)] + seq(r) =~= o.skip(m - n));
}

/// The last `n` entries of `v`, in order, as a perfectly balanced tree (height `hb(n)`), built node by node.
pub(super) fn build(v: &mut CapVec<(u64, CapVec<u8>)>, n: usize) -> (r: (Tree<CapVec<u8>>, Ghost<nat>))
    requires
        old(v).wf(),
        n <= old(v)@.len(),
        sorted(old(v)@),
    ensures
        final(v).wf(),
        final(v).cap() == old(v).cap(),
        final(v)@ == old(v)@.take(old(v)@.len() - n),
        seq(r.0) == old(v)@.skip(old(v)@.len() - n),
        crate::avl::wf(r.0),
        ht(r.0) == hb(n as nat),
        r.1@ == 2 * n + 1,
    decreases n,
{
    let ghost o = v@;
    let ghost m = o.len() as int;
    let ghost mut work: nat = 1;
    if n == 0 {
        proof {
            assert(o.take(m) =~= o);
            assert(o.skip(m) =~= Seq::<(u64, CapVec<u8>)>::empty());
        }
        return (None, Ghost(work));
    }
    let nr = n / 2;
    let nl = n - 1 - nr;
    let (r, Ghost(cr)) = build(v, nr);
    proof {
        lemma_sorted_take(o, m - nr);
        assert(v@.len() == m - nr);
    }
    let (k, x) = v.pop().unwrap();
    proof {
        assert((k, x) == o[m - nr - 1]);
        assert(v@ =~= o.take(m - nr - 1));
        lemma_sorted_take(o, m - nr - 1);
    }
    let (l, Ghost(cl)) = build(v, nl);
    proof {
        assert(v@ =~= o.take(m - n));
        assert(o.take(m - nr - 1).skip(m - nr - 1 - nl) =~= o.subrange(m - n, m - nr - 1));
        lemma_build_node(o, n as nat, l, k, x, r);
    }
    let h = height(&r) + 1;
    let t = Some(Box::new(Node { key: k, val: x, h, left: l, right: r }));
    proof {
        assert(seq(t) == seq(l) + seq![(k, x)] + seq(r));
        work = work + cr + cl;
    }
    (t, Ghost(work))
}

/// D3 step 1 over the chunks `f` of `t`: `Lc`, the chunk holding or ending at `s`, if any. Returns whether it exists and
/// `s0`, its start (else `s`).
pub(super) fn find_lc(t: &Tree<CapVec<u8>>, s: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>) -> (r: (bool, u64, Ghost<nat>))
    requires
        crate::avl::wf(*t),
        ok(_f@),
        _f@ == mp(seq(*t)),
    ensures
        r.1 <= s,
        !r.0 ==> r.1 == s,
        r.0 ==> exists|j: int| 0 <= j < _f@.len() && #[trigger] _f@[j].0 == r.1 && end(_f@[j]) >= s,
        forall|j: int|
            0 <= j < _f@.len() && #[trigger] _f@[j].0 < r.1 ==> end(_f@[j]) <= r.1 && (end(_f@[j]) == r.1 ==> r.0),
        forall|j: int| 0 <= j < _f@.len() && #[trigger] _f@[j].0 >= r.1 ==> (r.0 && _f@[j].0 == r.1) || _f@[j].0 > s,
        r.2@ <= ht(*t) + 1,
{
    let ghost _f = _f@;
    let (g, Ghost(c)) = get_le(t, s);
    match g {
        Some((k, v)) => {
            let ghost i = choose|i: int| #[trigger] last_le(seq(*t), s, i, k, *v);
            proof {
                assert(_f[i] == (k as nat, v@));
                assert(end(_f[i]) <= VARINT_MAX);
                assert forall|j: int| 0 <= j < _f.len() implies (j < i ==> end(#[trigger] _f[j]) <= _f[i].0) && (j > i
                    ==> _f[j].0 > s) by {
                    if j > i {
                        assert(_f[j].0 == seq(*t)[j].0);
                    }
                }
            }
            if k + v.len() as u64 >= s {
                (true, k, Ghost(c))
            } else {
                (false, s, Ghost(c))
            }
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < _f.len() implies #[trigger] _f[j].0 > s by {
                    assert(_f[j].0 == seq(*t)[j].0);
                }
            }
            (false, s, Ghost(c))
        },
    }
}

/// `gather`'s result over the chunks: `cl` (merged) then `rest` are `M`'s then `B`'s; `cl` and the frame cover
/// `[s0, me2)`, `rest` the frame's bytes past `me2`, and `rest`'s first chunk may follow the merged bytes.
#[verifier::opaque]
pub(super) open spec fn gat(
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    s: nat,
    e: nat,
    lc: bool,
) -> bool {
    &&& cl + rest == fm + fb
    &&& within(cl, s0, me2)
    &&& starts_ge(rest, me2)
    &&& cov(cl, s0, me2, s, e)
    &&& cov2(rest, me2, s, e)
    &&& front_ok(rest, me2)
    &&& s < me2 <= VARINT_MAX
    &&& s0 + CAP >= s ==> me2 - s0 <= (e - s) + 4 * K
    &&& lc ==> cl.len() > 0 && cl[0] == fm[0]
}

/// What `gather` needs of `M` (`fm`) and `B` (`fb`).
#[verifier::opaque]
pub(super) open spec fn mfacts(
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
) -> bool {
    &&& ok(fm + fb)
    &&& s0 <= s < e <= VARINT_MAX
    &&& forall|j: int| 0 <= j < fm.len() ==> #[trigger] fm[j].0 < e
    &&& starts_ge(fb, e)
    &&& lc ==> fm.len() > 0 && fm[0].0 == s0 && end(fm[0]) >= s
    &&& !lc ==> s0 == s
    &&& forall|j: int| 0 <= j < fm.len() ==> (lc && j == 0) || #[trigger] fm[j].0 > s
}

/// What `gather` itself uses of `mfacts`.
pub(super) proof fn lemma_gather_ok(fm: Seq<(nat, Seq<u8>)>, fb: Seq<(nat, Seq<u8>)>, s0: nat, s: nat, e: nat, lc: bool)
    requires
        mfacts(fm, fb, s0, s, e, lc),
    ensures
        ok(fm),
        ok(fb),
{
    reveal(mfacts);
    lemma_ok_split(fm, fb);
}

/// `Rc` kept as a follower: the merged bytes end at its start.
pub(super) proof fn lemma_gather_kept(
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
)
    requires
        mfacts(fm, fb, s0, s, e, lc),
        fm.len() > 0,
        end(fm.last()) > e,
        fm.last().1.len() >= K,
        !(lc && fm.len() == 1),
    ensures
        gat(fm.drop_last(), seq![fm.last()] + fb, fm, fb, s0, fm.last().0, s, e, lc),
        starts_ge(fb, e),
        fm.last().0 < e,
{
    reveal(mfacts);
    reveal(gat);
    let n = fm.len() as int;
    let f = fm + fb;
    let cl = fm.drop_last();
    let z = fm.last();
    let rest = seq![z] + fb;
    lemma_ok_split(fm, fb);
    assert(z == fm[n - 1]);
    assert(cl + rest =~= fm + fb);
    assert(z.0 > s);
    assert(end(fm[n - 1]) <= VARINT_MAX);
    assert forall|j: int| 0 <= j < cl.len() implies s0 <= #[trigger] cl[j].0 && end(cl[j]) <= z.0 by {
        assert(cl[j] == fm[j]);
        assert(end(fm[j]) <= fm[n - 1].0);
    }
    assert forall|j: int| 0 <= j < rest.len() implies #[trigger] rest[j].0 >= z.0 by {
        if j > 0 {
            assert(rest[j] == fb[j - 1]);
            assert(f[n - 1] == z && f[n + j - 1] == fb[j - 1]);
            assert(end(f[n - 1]) <= f[n + j - 1].0);
        }
    }
    assert forall|k: nat| s0 <= k < z.0 && !#[trigger] pos(cl).contains(k) implies s <= k < e by {
        if k < s {
            assert(cl[0] == fm[0]);
            assert(inf(cl, 0, k));
        }
    }
    assert forall|k: nat| s <= k < e && k >= z.0 implies #[trigger] pos(rest).contains(k) by {
        assert(inf(rest, 0, k));
    }
    if lc {
        assert(cl[0] == fm[0]);
    }
}

/// `Rc` merged (or none): the merged bytes of `M` end at `me`, the larger of `e` and `M`'s last end.
pub(super) proof fn lemma_gather_m(fm: Seq<(nat, Seq<u8>)>, fb: Seq<(nat, Seq<u8>)>, s0: nat, s: nat, e: nat, lc: bool, me: nat)
    requires
        mfacts(fm, fb, s0, s, e, lc),
        me == (if fm.len() > 0 && end(fm.last()) > e { end(fm.last()) } else { e }),
        fm.len() > 0 && end(fm.last()) > e ==> fm.last().1.len() < K || (lc && fm.len() == 1),
    ensures
        within(fm, s0, me),
        cov(fm, s0, me, s, e),
        e <= me <= VARINT_MAX,
        starts_ge(fb, me),
        s0 + CAP >= s ==> me - s0 <= (e - s) + 3 * K,
{
    reveal(mfacts);
    let n = fm.len() as int;
    let f = fm + fb;
    lemma_ok_split(fm, fb);
    if n > 0 {
        assert(fm.last() == fm[n - 1]);
        assert(end(fm[n - 1]) <= VARINT_MAX);
        assert(fm[n - 1].1.len() <= CAP);
    }
    assert forall|j: int| 0 <= j < fm.len() implies s0 <= #[trigger] fm[j].0 && end(fm[j]) <= me by {
        if j < n - 1 {
            assert(end(fm[j]) <= fm[n - 1].0);
        }
    }
    assert forall|k: nat| s0 <= k < me && !#[trigger] pos(fm).contains(k) implies s <= k < e by {
        if k < s {
            assert(inf(fm, 0, k));
        }
        if k >= e {
            assert(inf(fm, n - 1, k));
        }
    }
    assert forall|j: int| 0 <= j < fb.len() implies #[trigger] fb[j].0 >= me by {
        if n > 0 {
            assert(f[n - 1] == fm[n - 1] && f[n + j] == fb[j]);
            assert(end(f[n - 1]) <= f[n + j].0);
        }
    }
}

/// `Rc` merged, `B`'s first chunk not: `rest` is `B`.
pub(super) proof fn lemma_gather_nopop(
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
    me: nat,
)
    requires
        mfacts(fm, fb, s0, s, e, lc),
        within(fm, s0, me),
        cov(fm, s0, me, s, e),
        e <= me <= VARINT_MAX,
        starts_ge(fb, me),
        s0 + CAP >= s ==> me - s0 <= (e - s) + 3 * K,
        front_ok(fb, me),
    ensures
        gat(fm, fb, fm, fb, s0, me, s, e, lc),
{
    reveal(mfacts);
    reveal(gat);
}

/// `B`'s first chunk `w` merged: it starts at `me` and holds fewer than `K` bytes.
pub(super) proof fn lemma_gather_pop(
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    fb2: Seq<(nat, Seq<u8>)>,
    w: (nat, Seq<u8>),
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
    me: nat,
)
    requires
        mfacts(fm, fb, s0, s, e, lc),
        within(fm, s0, me),
        cov(fm, s0, me, s, e),
        e <= me <= VARINT_MAX,
        starts_ge(fb, me),
        s0 + CAP >= s ==> me - s0 <= (e - s) + 3 * K,
        fb == seq![w] + fb2,
        w.0 == me,
        w.1.len() < K,
    ensures
        gat(fm.push(w), fb2, fm, fb, s0, me + w.1.len(), s, e, lc),
        starts_ge(fb2, me + w.1.len()),
{
    reveal(mfacts);
    reveal(gat);
    let n = fm.len() as int;
    let f = fm + fb;
    let cl = fm.push(w);
    let me2 = me + w.1.len();
    lemma_ok_split(fm, fb);
    assert(fb[0] == w);
    assert(f[n] == w);
    assert(end(f[n]) <= VARINT_MAX);
    assert(cl + fb2 =~= fm + fb);
    assert forall|j: int| 0 <= j < cl.len() implies s0 <= #[trigger] cl[j].0 && end(cl[j]) <= me2 by {
        if j < n {
            assert(cl[j] == fm[j]);
        }
    }
    assert forall|j: int| 0 <= j < fb2.len() implies #[trigger] fb2[j].0 >= me2 by {
        assert(f[n + 1 + j] == fb2[j]);
        assert(end(f[n]) <= f[n + 1 + j].0);
    }
    assert forall|k: nat| s0 <= k < me2 && !#[trigger] pos(cl).contains(k) implies s <= k < e by {
        if k < me {
            if pos(fm).contains(k) {
                let i = choose|i: int| inf(fm, i, k);
                assert(cl[i] == fm[i]);
                assert(inf(cl, i, k));
            }
        } else {
            assert(inf(cl, n, k));
        }
    }
    if fb2.len() > 0 && fb2[0].0 == me2 {
        assert(f[n + 1] == fb2[0]);
        assert(fol(f, n + 1));
    }
    if lc {
        assert(cl[0] == fm[0]);
    }
}

/// D3 steps 3-4: `M`'s chunks into `mv` (its last, `Rc`, kept out as `z` if it runs past `e` with at least `K` bytes
/// and is not `Lc`), then `B`'s first chunk into `mv` if it starts where the merged bytes end and holds fewer than
/// `K`. `me2` ends the merged bytes; `rest` is `z` then what is left of `B`.
#[verifier::spinoff_prover]
pub(super) fn gather(m: Tree<CapVec<u8>>, b: Tree<CapVec<u8>>, _s: u64, e: u64, _s0: u64, lc: bool) -> (r: (
    (CapVec<(u64, CapVec<u8>)>, Option<(u64, CapVec<u8>)>),
    Tree<CapVec<u8>>,
    u64,
    Ghost<nat>,
))
    requires
        cwf(seq(m)),
        cwf(seq(b)),
        crate::avl::wf(m),
        crate::avl::wf(b),
        seq(m).len() + seq(b).len() < pow2(63),
        keys_ge(b, e),
        mfacts(mp(seq(m)), mp(seq(b)), _s0 as nat, _s as nat, e as nat, lc),
        // `split_frame`'s bound on the chunks the frame meets: the list below is exact for them.
        seq(m).len() <= e - _s,
        e - _s <= isize::MAX,
    ensures
        r.0.0.wf(),
        cwf(r.0.0@),
        zwf(r.0.1),
        cwf(seq(r.1)),
        gat(mp(r.0.0@), zs(r.0.1) + mp(seq(r.1)), mp(seq(m)), mp(seq(b)), _s0 as nat, r.2 as nat, _s as nat, e as nat, lc),
        crate::avl::wf(r.1),
        ht(r.1) <= ht(b),
        seq(r.1).len() <= seq(b).len(),
        r.0.1 is Some ==> (r.0.1->0).0 == r.2 && keys_gt(r.1, r.2),
        r.0.1 is None ==> keys_ge(r.1, r.2),
        r.0.0.cap() == seq(m).len() + 1,
        seq(m).len() <= r.0.0@.len() + 1,
        5 * seq(m).len() + 4 <= r.3@ <= 5 * seq(m).len() + 7 * (ht(b) + 1) + 4,
{
    let ghost fm = mp(seq(m));
    let ghost fb = mp(seq(b));
    let ghost mut work: nat = 1;
    proof {
        lemma_gather_ok(fm, fb, _s0 as nat, _s as nat, e as nat, lc);
        lemma2_to64_rest();
        assert(c_drain() == 1 && c_pop() == 6);
    }
    let (n, Ghost(c1)) = size(&m);
    // One exact list for the chunks the frame meets (at most `e - s`, `split_frame`) and `B`'s first: no push
    // reallocates, and it is freed when `insert` returns. Its `n + 1` slots are each written when it is made.
    let mut cv: CapVec<(u64, CapVec<u8>)> = CapVec::new(n + 1);
    let Ghost(c2) = drain_cap(m, &mut cv);
    proof {
        work = work + c1 + c2 + (n + 1) as nat;
        assert(cv@ =~= seq(m));
    }
    let mut me = e;
    let mut z: Option<(u64, CapVec<u8>)> = None;
    if cv.len() > 0 {
        let zi = cv.len() - 1;
        proof {
            assert(fm[zi as int] == (cv@[zi as int].0 as nat, cv@[zi as int].1@));
            assert(fm.last() == fm[zi as int]);
            assert(end(fm[zi as int]) <= VARINT_MAX);
        }
        let zk = cv.index(zi).0;
        let zl = cv.index(zi).1.len();
        let ze = zk + zl as u64;
        if ze > e && zl as u64 >= K && !(lc && zi == 0) {
            // Ends the exact list: a pop is a slot move and the counter.
            let ghost cv0 = cv@;
            let mut mv = cv;
            z = mv.pop();
            me = zk;
            proof {
                assert(cv0 =~= mv@ + seq![cv0.last()]);
                lemma_cwf_cat(mv@, seq![cv0.last()]);
                assert(cv0[cv0.len() - 1] == cv0.last());
                lemma_gather_kept(fm, fb, _s0 as nat, _s as nat, e as nat, lc);
                assert(mp(mv@) =~= fm.drop_last());
                assert(zs(z) == seq![fm.last()]);
                assert forall|j: int| 0 <= j < seq(b).len() implies #[trigger] seq(b)[j].0 > zk by {
                    assert(fb[j].0 == seq(b)[j].0);
                }
            }
            return ((mv, z), b, me, Ghost(work));
        } else if ze > e {
            me = ze;
        }
    }
    proof {
        assert(mp(cv@) == fm);
        lemma_gather_m(fm, fb, _s0 as nat, _s as nat, e as nat, lc, me as nat);
        assert forall|j: int| 0 <= j < seq(b).len() implies #[trigger] seq(b)[j].0 >= me by {
            assert(fb[j].0 == seq(b)[j].0);
        }
    }
    let (fl, Ghost(c3)) = front_at(&b, me);
    proof {
        work = work + c3;
    }
    if let Some(wl) = fl {
        if (wl as u64) < K {
            let (b2, wk, wv, Ghost(c4)) = pop_min(b);
            let ghost w = (wk as nat, wv@);
            let ghost cv0 = cv@;
            cv.push((wk, wv));
            let mv = cv;
            proof {
                work = work + c4;
                lemma_cwf_cat(seq![(wk, wv)], seq(b2));
                assert(mv@ =~= cv0 + seq![(wk, wv)]);
                lemma_cwf_cat(cv0, seq![(wk, wv)]);
                lemma_mp_cat(seq![(wk, wv)], seq(b2));
                assert(mp(seq![(wk, wv)]) =~= seq![w]);
                lemma_gather_pop(fm, fb, mp(seq(b2)), w, _s0 as nat, _s as nat, e as nat, lc, me as nat);
                assert(mp(mv@) =~= fm.push(w));
                assert(zs(z) + mp(seq(b2)) =~= mp(seq(b2)));
                assert forall|j: int| 0 <= j < seq(b2).len() implies #[trigger] seq(b2)[j].0 >= me + wl by {
                    assert(mp(seq(b2))[j].0 == seq(b2)[j].0);
                }
            }
            return ((mv, z), b2, me + wl as u64, Ghost(work));
        }
    }
    proof {
        if fb.len() > 0 && fb[0].0 == me {
            assert(fl is Some);
        }
        lemma_gather_nopop(fm, fb, _s0 as nat, _s as nat, e as nat, lc, me as nat);
        assert(zs(z) + fb =~= fb);
    }
    ((cv, z), b, me, Ghost(work))
}

/// Chunks all starting in `[a, b]` all count in `nm`.
pub(super) proof fn lemma_nm_all(g: Seq<(nat, Seq<u8>)>, a: nat, b: nat)
    requires
        forall|j: int| 0 <= j < g.len() ==> #[trigger] inr(g[j], a, b),
    ensures
        nm(g, a, b) == g.len(),
    decreases g.len(),
{
    if g.len() > 0 {
        let h = g.drop_last();
        assert forall|j: int| 0 <= j < h.len() implies #[trigger] inr(h[j], a, b) by {
            assert(h[j] == g[j]);
        }
        lemma_nm_all(h, a, b);
        assert(inr(g[g.len() - 1], a, b));
    }
}

/// `|M| <= e - s`: every chunk of `M` but `Lc` starts in `(s, e)`, and starts strictly increase.
pub(super) proof fn lemma_m_count(fm: Seq<(nat, Seq<u8>)>, s: nat, e: nat, lc: bool)
    requires
        ok(fm),
        s < e,
        forall|j: int| 0 <= j < fm.len() ==> #[trigger] fm[j].0 < e,
        forall|j: int| 0 <= j < fm.len() ==> (lc && j == 0) || #[trigger] fm[j].0 > s,
    ensures
        fm.len() <= e - s,
{
    let k: int = if lc && fm.len() > 0 { 1 } else { 0 };
    let g = fm.subrange(k, fm.len() as int);
    lemma_ok_sub(fm, k, fm.len() as int);
    assert forall|j: int| 0 <= j < g.len() implies #[trigger] inr(g[j], s + 1, (e - 1) as nat) by {
        assert(g[j] == fm[k + j]);
    }
    lemma_nm_all(g, s + 1, (e - 1) as nat);
    lemma_nm_le(g, s + 1, (e - 1) as nat);
}

/// `lemma_mfacts`, `Lc`'s part: it is `M`'s first chunk.
pub(super) proof fn lemma_mfacts_lc(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
)
    requires
        ok(f),
        f == fa + fm + fb,
        s0 <= s < e <= VARINT_MAX,
        !lc ==> s0 == s,
        lc ==> exists|j: int| 0 <= j < f.len() && #[trigger] f[j].0 == s0 && end(f[j]) >= s,
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 < s0 ==> end(f[j]) <= s0 && (end(f[j]) == s0 ==> lc),
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s0 ==> (lc && f[j].0 == s0) || f[j].0 > s,
        forall|j: int| 0 <= j < fa.len() ==> #[trigger] fa[j].0 < s0,
        forall|j: int| 0 <= j < fm.len() ==> s0 <= #[trigger] fm[j].0 < e,
        starts_ge(fb, e),
    ensures
        lc ==> fm.len() > 0 && fm[0].0 == s0 && end(fm[0]) >= s && fm[0].1.len() <= CAP,
{
    let na = fa.len() as int;
    let nm_ = fm.len() as int;
    if lc {
        assert(f =~= fa + (fm + fb));
        lemma_ok_split(fa, fm + fb);
        lemma_ok_split(fm, fb);
        let j0 = choose|j: int| 0 <= j < f.len() && #[trigger] f[j].0 == s0 && end(f[j]) >= s;
        if j0 < na {
            assert(f[j0] == fa[j0]);
        } else if j0 >= na + nm_ {
            assert(f[j0] == fb[j0 - na - nm_]);
        } else if j0 > na {
            assert(f[na] == fm[0]);
            assert(end(f[na]) <= f[j0].0);
        }
        assert(j0 == na);
        assert(f[na] == fm[0]);
        assert(fm[0].1.len() <= CAP);
    }
}

/// `lemma_mfacts`, `A`'s part: its chunks end by `s0`, and one ending there is followed by `Lc`, of at least `K`.
pub(super) proof fn lemma_mfacts_fa(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
)
    requires
        ok(f),
        f == fa + fm + fb,
        s0 <= s < e <= VARINT_MAX,
        !lc ==> s0 == s,
        lc ==> exists|j: int| 0 <= j < f.len() && #[trigger] f[j].0 == s0 && end(f[j]) >= s,
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 < s0 ==> end(f[j]) <= s0 && (end(f[j]) == s0 ==> lc),
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s0 ==> (lc && f[j].0 == s0) || f[j].0 > s,
        forall|j: int| 0 <= j < fa.len() ==> #[trigger] fa[j].0 < s0,
        forall|j: int| 0 <= j < fm.len() ==> s0 <= #[trigger] fm[j].0 < e,
        starts_ge(fb, e),
        lc ==> fm.len() > 0 && fm[0].0 == s0,
    ensures
        ok(fa),
        ends_le(fa, s0),
        fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K,
{
    let na = fa.len() as int;
    assert(f =~= fa + (fm + fb));
    lemma_ok_split(fa, fm + fb);
    assert forall|j: int| 0 <= j < fa.len() implies end(#[trigger] fa[j]) <= s0 by {
        assert(f[j] == fa[j]);
        assert(f[j].0 < s0);
    }
    if na > 0 && end(fa.last()) == s0 {
        assert(fa.last() == f[na - 1]);
        assert(f[na - 1].0 < s0);
        assert(f[na] == fm[0]);
        assert(fol(f, na));
    }
}

/// From `find_lc` and the two splits (`f` is `A`'s, `M`'s and `B`'s chunks): what `gather` needs, and the facts about
/// `A`'s chunks.
pub(super) proof fn lemma_mfacts(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    s0: nat,
    s: nat,
    e: nat,
    lc: bool,
)
    requires
        ok(f),
        f == fa + fm + fb,
        s0 <= s < e <= VARINT_MAX,
        !lc ==> s0 == s,
        lc ==> exists|j: int| 0 <= j < f.len() && #[trigger] f[j].0 == s0 && end(f[j]) >= s,
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 < s0 ==> end(f[j]) <= s0 && (end(f[j]) == s0 ==> lc),
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s0 ==> (lc && f[j].0 == s0) || f[j].0 > s,
        forall|j: int| 0 <= j < fa.len() ==> #[trigger] fa[j].0 < s0,
        forall|j: int| 0 <= j < fm.len() ==> s0 <= #[trigger] fm[j].0 < e,
        starts_ge(fb, e),
    ensures
        mfacts(fm, fb, s0, s, e, lc),
        ok(fa),
        ends_le(fa, s0),
        fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K,
        fm.len() <= e - s,
        s0 + CAP >= s,
        lc ==> fm.len() > 0 && fm[0].0 == s0,
{
    reveal(mfacts);
    let na = fa.len() as int;
    lemma_mfacts_lc(f, fa, fm, fb, s0, s, e, lc);
    lemma_mfacts_fa(f, fa, fm, fb, s0, s, e, lc);
    assert(f =~= fa + (fm + fb));
    lemma_ok_split(fa, fm + fb);
    lemma_ok_split(fm, fb);
    assert forall|j: int| 0 <= j < fm.len() implies (lc && j == 0) || #[trigger] fm[j].0 > s by {
        assert(f[na + j] == fm[j]);
        assert(f[na + j].0 >= s0);
        if j > 0 && lc && fm[j].0 == s0 {
            assert(end(fm[0]) <= fm[j].0);
        }
    }
    lemma_m_count(fm, s, e, lc);
}

/// The merged byte at `k` is `put`'s: where `cl` holds `k` its byte, else the frame's. (One position per call: 9b3
/// Task 10 replaced the forall form, which failed under one Z3 seed once avl moved to byteq.)
pub(super) proof fn lemma_src_at(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
    k: nat,
)
    requires
        ok(f),
        f == fa + cl + rest,
        ends_le(fa, s0),
        starts_ge(rest, me2),
        cov(cl, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        s0 <= k < me2,
    ensures
        src(cl, d, off, k) == put(vw(f), lo, off, d)[k] && put(vw(f), lo, off, d).contains_key(k),
{
    let na = fa.len() as int;
    let nc = cl.len() as int;
    lemma_ok_split(fa + cl, rest);
    lemma_ok_split(fa, cl);
    lemma_at_ok(f);
    lemma_at_ok(cl);
    if pos(cl).contains(k) {
        let j = choose|j: int| inf(cl, j, k);
        assert(f[na + j] == cl[j]);
        assert(inf(f, na + j, k));
    } else {
        if pos(f).contains(k) {
            let i = choose|i: int| inf(f, i, k);
            if i < na {
                assert(f[i] == fa[i]);
            } else if i < na + nc {
                assert(f[i] == cl[i - na]);
                assert(inf(cl, i - na, k));
            } else {
                assert(f[i] == rest[i - na - nc]);
            }
        }
    }
}

/// `lemma_new_view`'s domain half.
pub(super) proof fn lemma_new_dom(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        f == fa + cl + rest,
        ends_le(fa, s0),
        within(cl, s0, me2),
        starts_ge(rest, me2),
        s0 <= (if lo >= off { lo } else { off }),
        cov(cl, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        cov2(rest, me2, (if lo >= off { lo } else { off }), off + d.len()),
        ok(fa + p + rest),
        pos(p) == Set::range(s0, me2),
        forall|i: int, k: nat| #[trigger] inf(p, i, k) ==> p[i].1[k - p[i].0] == src(cl, d, off, k),
    ensures
        pos(fa + p + rest) == put(vw(f), lo, off, d).dom(),
{
    let g = fa + p + rest;
    let pv = put(vw(f), lo, off, d);
    let s: nat = if lo >= off { lo } else { off };
    let e = off + d.len();
    lemma_pos_cat(fa + cl, rest);
    lemma_pos_cat(fa, cl);
    lemma_pos_cat(fa + p, rest);
    lemma_pos_cat(fa, p);
    assert forall|k: nat| #[trigger] pos(g).contains(k) <==> pv.dom().contains(k) by {
        if pos(cl).contains(k) {
            let j = choose|j: int| inf(cl, j, k);
        }
        if s <= k < e && k >= me2 {
            assert(pos(rest).contains(k));
        }
        if s0 <= k < me2 && !pos(cl).contains(k) {
            assert(s <= k < e);
        }
    }
    assert(pos(g) =~= pv.dom());
}

/// `lemma_new_view`'s values half.
pub(super) proof fn lemma_new_vals(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        f == fa + cl + rest,
        ends_le(fa, s0),
        within(cl, s0, me2),
        starts_ge(rest, me2),
        s0 <= (if lo >= off { lo } else { off }),
        cov(cl, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        cov2(rest, me2, (if lo >= off { lo } else { off }), off + d.len()),
        ok(fa + p + rest),
        pos(p) == Set::range(s0, me2),
        forall|i: int, k: nat| #[trigger] inf(p, i, k) ==> p[i].1[k - p[i].0] == src(cl, d, off, k),
    ensures
        forall|k: nat| #[trigger] pos(fa + p + rest).contains(k) ==> vw(fa + p + rest)[k] == put(vw(f), lo, off, d)[k],
{
    let g = fa + p + rest;
    let pv = put(vw(f), lo, off, d);
    let (na, np, nc) = (fa.len() as int, p.len() as int, cl.len() as int);
    lemma_at_ok(f);
    lemma_at_ok(g);
    assert forall|k: nat| #[trigger] pos(g).contains(k) implies vw(g)[k] == pv[k] by {
        let i = choose|i: int| inf(g, i, k);
        if i < na {
            assert(g[i] == fa[i] && f[i] == fa[i]);
            assert(inf(f, i, k));
        } else if i < na + np {
            assert(g[i] == p[i - na]);
            assert(inf(p, i - na, k));
            assert(end(g[i]) <= VARINT_MAX);
            assert(pos(p).contains(k));
            assert(s0 <= k < me2);
            lemma_src_at(f, fa, cl, rest, s0, me2, lo, off, d, k);
            assert(src(cl, d, off, k) == pv[k]);
        } else {
            assert(g[i] == rest[i - na - np] && f[i - np + nc] == rest[i - na - np]);
            assert(inf(f, i - np + nc, k));
        }
    }
}

/// The new chunks `fa`, `p`, `rest` hold `put`'s bytes: `fa` and `rest` keep theirs, and the pieces `p` hold the
/// merged bytes of `[s0, me2)`.
pub(super) proof fn lemma_new_view(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        f == fa + cl + rest,
        ends_le(fa, s0),
        within(cl, s0, me2),
        starts_ge(rest, me2),
        s0 <= (if lo >= off { lo } else { off }),
        cov(cl, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        cov2(rest, me2, (if lo >= off { lo } else { off }), off + d.len()),
        ok(fa + p + rest),
        pos(p) == Set::range(s0, me2),
        forall|i: int, k: nat| #[trigger] inf(p, i, k) ==> p[i].1[k - p[i].0] == src(cl, d, off, k),
    ensures
        vw(fa + p + rest) == put(vw(f), lo, off, d),
{
    lemma_new_dom(f, fa, cl, rest, p, s0, me2, lo, off, d);
    lemma_new_vals(f, fa, cl, rest, p, s0, me2, lo, off, d);
    assert(vw(fa + p + rest) =~= put(vw(f), lo, off, d));
}

/// The new chunks are in order: `A`'s, the pieces from `s0` to `me2`, then `rest`, followers at the seams holding at
/// least `K` bytes.
pub(super) proof fn lemma_new_ok(
    fa: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
)
    requires
        ok(fa),
        ok(p),
        ok(rest),
        ends_le(fa, s0),
        starts_ge(rest, me2),
        p.len() > 0,
        p[0].0 == s0,
        end(p.last()) == me2,
        fa.len() > 0 && end(fa.last()) == s0 ==> p[0].1.len() >= K,
        front_ok(rest, me2),
    ensures
        ok(fa + p + rest),
{
    if fa.len() > 0 {
        assert(fa.last() == fa[fa.len() - 1]);
    }
    lemma_ok_cat(fa, p);
    assert((fa + p).last() == p.last());
    lemma_ok_cat(fa + p, rest);
}

/// `ok` chunks have strictly increasing starts.
pub(super) proof fn lemma_ok_sorted(v: Seq<(u64, CapVec<u8>)>)
    requires
        ok(mp(v)),
    ensures
        sorted(v),
{
    let f = mp(v);
    assert forall|i: int, j: int| #![trigger v[i], v[j]] 0 <= i < j < v.len() implies v[i].0 < v[j].0 by {
        assert(f[i].0 == v[i].0 && f[j].0 == v[j].0);
        assert(end(f[i]) <= f[j].0);
    }
}

/// `open_up`'s result over the chunks: `f` is `A`'s (`fa`), the merged chunks (`cl`), then `rest`; `cl` and the frame
/// `[s, e)` cover `[s0, me2)`, `rest` the frame's positions past `me2`, and the seams admit followers.
#[verifier::opaque]
pub(super) open spec fn opened(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    s: nat,
    e: nat,
) -> bool {
    &&& f == fa + cl + rest
    &&& ends_le(fa, s0)
    &&& fa.len() > 0 && end(fa.last()) == s0 ==> me2 - s0 >= K
    &&& within(cl, s0, me2)
    &&& starts_ge(rest, me2)
    &&& cov(cl, s0, me2, s, e)
    &&& cov2(rest, me2, s, e)
    &&& front_ok(rest, me2)
    &&& s0 <= s < me2 <= VARINT_MAX
    &&& me2 - s0 <= (e - s) + 4 * K
}

/// What `fill_all` needs of `open_up`'s result.
pub(super) proof fn lemma_opened(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    s: nat,
    e: nat,
)
    requires
        ok(f),
        opened(f, fa, cl, rest, s0, me2, s, e),
    ensures
        ok(cl),
        within(cl, s0, me2),
        cov(cl, s0, me2, s, e),
        me2 - s0 <= (e - s) + 4 * K,
        fa.len() + rest.len() <= f.len(),
{
    reveal(opened);
    lemma_ok_split(fa + cl, rest);
    lemma_ok_split(fa, cl);
}

/// `open_up`'s result, from the split (`f` is `fa`, `fm`, `fb`) and `gather`'s.
pub(super) proof fn lemma_open_end(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    fm: Seq<(nat, Seq<u8>)>,
    fb: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    s: nat,
    e: nat,
    lc: bool,
)
    requires
        f == fa + fm + fb,
        ends_le(fa, s0),
        fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K,
        lc ==> fm.len() > 0 && fm[0].0 == s0,
        s0 <= s,
        s0 + CAP >= s,
        gat(cl, rest, fm, fb, s0, me2, s, e, lc),
    ensures
        opened(f, fa, cl, rest, s0, me2, s, e),
        s0 <= s < me2 <= VARINT_MAX,
        me2 - s0 <= (e - s) + 4 * K,
{
    reveal(gat);
    reveal(opened);
    assert(f =~= fa + cl + rest) by {
        assert(fa + cl + rest =~= fa + (cl + rest));
        assert(f =~= fa + (fm + fb));
    }
    if fa.len() > 0 && end(fa.last()) == s0 {
        assert(cl[0] == fm[0]);
        assert(end(cl[0]) <= me2);
    }
}

/// The split trees' keys as facts about their chunks.
pub(super) proof fn lemma_mp_keys(a: Tree<CapVec<u8>>, m: Tree<CapVec<u8>>, b: Tree<CapVec<u8>>, s0: u64, e: u64)
    requires
        keys_lt(a, s0),
        keys_ge(m, s0),
        keys_lt(m, e),
        keys_ge(b, e),
    ensures
        forall|j: int| 0 <= j < mp(seq(a)).len() ==> #[trigger] mp(seq(a))[j].0 < s0,
        forall|j: int| 0 <= j < mp(seq(m)).len() ==> s0 <= #[trigger] mp(seq(m))[j].0 < e,
        starts_ge(mp(seq(b)), e as nat),
{
    let (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
    assert forall|j: int| 0 <= j < fa.len() implies #[trigger] fa[j].0 < s0 by {
        assert(fa[j].0 == seq(a)[j].0);
    }
    assert forall|j: int| 0 <= j < fm.len() implies s0 <= #[trigger] fm[j].0 < e by {
        assert(fm[j].0 == seq(m)[j].0);
    }
    assert forall|j: int| 0 <= j < fb.len() implies #[trigger] fb[j].0 >= e by {
        assert(fb[j].0 == seq(b)[j].0);
    }
}

/// `split_frame`'s result over the chunks, from `find_lc`'s and the two splits'.
pub(super) proof fn lemma_split_frame(
    f: Seq<(nat, Seq<u8>)>,
    t: Tree<CapVec<u8>>,
    a: Tree<CapVec<u8>>,
    rt: Tree<CapVec<u8>>,
    m: Tree<CapVec<u8>>,
    b: Tree<CapVec<u8>>,
    s0: u64,
    s: u64,
    e: u64,
    lc: bool,
)
    requires
        ok(f),
        f == mp(seq(t)),
        s0 <= s < e <= VARINT_MAX,
        !lc ==> s0 == s,
        lc ==> exists|j: int| 0 <= j < f.len() && #[trigger] f[j].0 == s0 && end(f[j]) >= s,
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 < s0 ==> end(f[j]) <= s0 && (end(f[j]) == s0 ==> lc),
        forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s0 ==> (lc && f[j].0 == s0) || f[j].0 > s,
        seq(a) + seq(rt) == seq(t),
        seq(m) + seq(b) == seq(rt),
        keys_lt(a, s0),
        keys_ge(rt, s0),
        keys_lt(m, e),
        keys_ge(b, e),
    ensures
        ({
            let (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
            &&& f == fa + fm + fb
            &&& mfacts(fm, fb, s0 as nat, s as nat, e as nat, lc)
            &&& ends_le(fa, s0 as nat)
            &&& fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K
            &&& lc ==> fm.len() > 0 && fm[0].0 == s0
            &&& fm.len() <= e - s
            &&& s0 + CAP >= s
        }),
{
    let (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
    lemma_mp_cat(seq(a), seq(rt));
    lemma_mp_cat(seq(m), seq(b));
    lemma_keys_app(rt, m, b, s0);
    assert(f =~= fa + fm + fb);
    lemma_mp_keys(a, m, b, s0, e);
    lemma_mfacts(f, fa, fm, fb, s0 as nat, s as nat, e as nat, lc);
}

/// Chunk `j` starts two positions past `s` per chunk since `k`, less one if it is a follower: a chunk that is none leaves
/// a gap before it, and a follower holds `K` bytes, so the next start makes the one up.
proof fn lemma_m_gap(fm: Seq<(nat, Seq<u8>)>, s: nat, k: int, j: int)
    requires
        ok(fm),
        0 <= k <= j < fm.len(),
        fm[k].0 > s,
    ensures
        fm[j].0 + (if fol(fm, j) { 1int } else { 0 }) >= s + 1 + 2 * (j - k),
    decreases j - k,
{
    if k < j {
        lemma_m_gap(fm, s, k, j - 1);
        assert(end(fm[j - 1]) <= fm[j].0);
        assert(fol(fm, j - 1) ==> fm[j - 1].1.len() >= K);
    }
}

/// `2 |M| <= (e - s) + 3`: what pays for freeing `M`'s chunks within `merge`'s bound.
pub(super) proof fn lemma_m_half(fm: Seq<(nat, Seq<u8>)>, fb: Seq<(nat, Seq<u8>)>, s0: nat, s: nat, e: nat, lc: bool)
    requires
        mfacts(fm, fb, s0, s, e, lc),
    ensures
        2 * fm.len() <= (e - s) + 3,
{
    lemma_gather_ok(fm, fb, s0, s, e, lc);
    reveal(mfacts);
    let k: int = if lc { 1 } else { 0 };
    let n = fm.len() as int;
    if n > k {
        assert(fm[k].0 > s);
        lemma_m_gap(fm, s, k, n - 1);
        assert(fm[n - 1].0 < e);
    }
}

/// D3 steps 1-2 on the tree `t` of chunks `f`: find `Lc` (whether it exists, `s0`), then split at `s0` and at `e`
/// into `A`, `M`, `B`.
pub(super) fn split_frame(t: Tree<CapVec<u8>>, s: u64, e: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>) -> (r: (
    (Tree<CapVec<u8>>, Tree<CapVec<u8>>, Tree<CapVec<u8>>),
    (bool, u64),
    Ghost<nat>,
))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        s < e <= VARINT_MAX,
    ensures
        cwf(seq(r.0.0)) && cwf(seq(r.0.1)) && cwf(seq(r.0.2)),
        ({
            let (a, m, b) = (r.0.0, r.0.1, r.0.2);
            let (lc, s0) = (r.1.0, r.1.1);
            let (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
            &&& _f@ == fa + fm + fb
            &&& mfacts(fm, fb, s0 as nat, s as nat, e as nat, lc)
            &&& ends_le(fa, s0 as nat)
            &&& fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K
            &&& lc ==> fm.len() > 0 && fm[0].0 == s0
            &&& fm.len() <= e - s
            &&& s0 <= s
            &&& s0 + CAP >= s
            &&& crate::avl::wf(a) && keys_lt(a, s0) && ht(a) <= ht(t)
            &&& crate::avl::wf(m)
            &&& crate::avl::wf(b) && keys_ge(b, e) && ht(b) <= ht(t)
            &&& seq(a).len() + seq(m).len() + seq(b).len() == _f@.len()
        }),
        r.2@ <= 75 * (ht(t) + 1) + 1,
{
    let ghost _f = _f@;
    let ghost mut work: nat = 1;
    proof {
        lemma2_to64_rest();
    }
    let (lc, s0, Ghost(c0)) = find_lc(&t, s, Ghost(_f));
    let (a, rt, Ghost(c1)) = split(t, s0);
    let (m, b, Ghost(c2)) = split(rt, e);
    proof {
        lemma_split_cost(t, a, rt, c1);
        lemma_split_cost(rt, m, b, c2);
        lemma_split_frame(_f, t, a, rt, m, b, s0, s, e, lc);
        lemma_cwf_cat(seq(a), seq(rt));
        lemma_cwf_cat(seq(m), seq(b));
        assert(c_split6() == 37);
        work = work + c0 + c1 + c2;
    }
    ((a, m, b), (lc, s0), Ghost(work))
}

/// D3 steps 1-4 on the tree `t` of chunks `f`: `split_frame`, then gather `M` (and maybe `B`'s first chunk) into
/// `mv`. Returns `A`, `mv`, the kept `Rc`, what is left of `B`, `s0` and `me2`.
pub(super) fn open_up(t: Tree<CapVec<u8>>, s: u64, e: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>) -> (r: (
    (Tree<CapVec<u8>>, CapVec<(u64, CapVec<u8>)>, Option<(u64, CapVec<u8>)>, Tree<CapVec<u8>>),
    (u64, u64),
    Ghost<nat>,
))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        s < e <= VARINT_MAX,
        e - s <= isize::MAX,
    ensures
        r.0.1.wf() && cwf(r.0.1@) && zwf(r.0.2) && cwf(seq(r.0.0)) && cwf(seq(r.0.3)),
        r.0.1.cap() <= (e - s) + 1,
        r.0.1.cap() <= r.0.1@.len() + 2,
        2 * r.0.1@.len() <= (e - s) + 5,
        ({
            let (a, cl, z, b2) = (r.0.0, mp(r.0.1@), r.0.2, r.0.3);
            let (s0, me2) = (r.1.0 as nat, r.1.1 as nat);
            let (fa, rest) = (mp(seq(a)), zs(z) + mp(seq(b2)));
            &&& opened(_f@, fa, cl, rest, s0, me2, s as nat, e as nat)
            &&& s0 <= s < me2 <= VARINT_MAX
            &&& me2 - s0 <= (e - s) + 4 * K
            &&& crate::avl::wf(a) && keys_lt(a, r.1.0) && ht(a) <= ht(t)
            &&& crate::avl::wf(b2) && ht(b2) <= ht(t)
            &&& z is Some ==> (z->0).0 == r.1.1 && keys_gt(b2, r.1.1)
            &&& z is None ==> keys_ge(b2, r.1.1)
            &&& seq(a).len() + seq(b2).len() <= _f@.len()
        }),
        r.2@ <= 82 * (ht(t) + 1) + 5 * (e - s) + 6,
{
    let ghost _f = _f@;
    let ghost mut work: nat = 1;
    proof {
        lemma2_to64_rest();
    }
    let ((a, m, b), (lc, s0), Ghost(c0)) = split_frame(t, s, e, Ghost(_f));
    let ghost (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
    let ((mv, z), b2, me2, Ghost(c3)) = gather(m, b, s, e, s0, lc);
    proof {
        mv.lemma_wf();
        lemma_m_half(fm, fb, s0 as nat, s as nat, e as nat, lc);
        lemma_open_end(_f, fa, fm, fb, mp(mv@), zs(z) + mp(seq(b2)), s0 as nat, me2 as nat, s as nat, e as nat, lc);
        work = work + c0 + c3;
    }
    ((a, mv, z, b2), (s0, me2), Ghost(work))
}

/// The pieces' starts lie in `[s0, me2)`.
pub(super) proof fn lemma_piece_keys(ps: Seq<(u64, CapVec<u8>)>, s0: nat, me2: nat)
    requires
        ok(mp(ps)),
        ps.len() > 0,
        mp(ps)[0].0 == s0,
        end(mp(ps).last()) == me2,
    ensures
        forall|j: int| 0 <= j < ps.len() ==> s0 <= #[trigger] ps[j].0 < me2,
        s0 < me2,
{
    let p = mp(ps);
    let n = ps.len() as int;
    assert(p.last() == p[n - 1]);
    assert forall|j: int| 0 <= j < ps.len() implies s0 <= #[trigger] ps[j].0 < me2 by {
        assert(p[j].0 == ps[j].0);
        if j > 0 {
            assert(end(p[0]) <= p[j].0);
        }
        if j < n - 1 {
            assert(end(p[j]) <= p[n - 1].0);
        }
    }
}

/// D3 step 6, first half: the pieces as a balanced tree, joined after `A`.
pub(super) fn join_pieces(a: Tree<CapVec<u8>>, ps: CapVec<(u64, CapVec<u8>)>, _s0: u64, _me2: u64, _hh: Ghost<nat>) -> (r: (
    Tree<CapVec<u8>>,
    Ghost<nat>,
))
    requires
        ps.wf(),
        cwf(seq(a)),
        cwf(ps@),
        crate::avl::wf(a),
        ht(a) <= _hh@,
        keys_lt(a, _s0),
        ok(mp(ps@)),
        ps@.len() > 0,
        mp(ps@)[0].0 == _s0,
        end(mp(ps@).last()) == _me2,
        seq(a).len() + ps@.len() + 1 < pow2(63),
        ps.cap() == ps@.len(),
    ensures
        cwf(seq(r.0)),
        crate::avl::wf(r.0),
        mp(seq(r.0)) == mp(seq(a)) + mp(ps@),
        seq(r.0).len() == seq(a).len() + ps@.len(),
        keys_lt(r.0, _me2),
        ht(r.0) <= _hh@ + ps@.len() + 1,
        3 * ps@.len() + 4 <= r.1@ <= 13 * (_hh@ + ps@.len() + 1) + 3 * ps@.len() + 3,
{
    let ghost ps0 = ps@;
    let ghost np = ps@.len();
    let ghost mut work: nat = 1;
    let mut ps = ps;
    proof {
        lemma_ok_sorted(ps0);
        lemma_piece_keys(ps0, _s0 as nat, _me2 as nat);
        lemma_hb_le(np);
        assert(c_join2() == 13);
    }
    let n = ps.len();
    let (pt, Ghost(c5)) = build(&mut ps, n);
    // `ps`, emptied, drops at the end of this fn: its `np` vacant slots visited and its buffer freed (`np + 1`, ruling 13).
    proof {
        assert(ps0.skip(0) =~= ps0);
        assert(seq(pt) == ps0);
        lemma_join2_order(a, pt, _s0);
    }
    let (ap, Ghost(c6)) = join2(a, pt);
    proof {
        work = work + c5 + c6 + np + 1;
        assert(keys_lt(ap, _me2)) by {
            lemma_keys_app(ap, a, pt, _me2);
            assert forall|i: int| 0 <= i < seq(a).len() implies #[trigger] seq(a)[i].0 < _me2 by {}
        }
        lemma_mp_cat(seq(a), seq(pt));
    }
    (ap, Ghost(work))
}

/// D3 step 6: `A` and the pieces (`join_pieces`), the kept `Rc`, then what is left of `B`, joined in order.
pub(super) fn close_up(
    a: Tree<CapVec<u8>>,
    ps: CapVec<(u64, CapVec<u8>)>,
    z: Option<(u64, CapVec<u8>)>,
    b2: Tree<CapVec<u8>>,
    _s0: u64,
    _me2: u64,
    _hh: Ghost<nat>,
) -> (r: (Tree<CapVec<u8>>, Ghost<nat>))
    requires
        ps.wf(),
        cwf(seq(a)),
        cwf(ps@),
        zwf(z),
        cwf(seq(b2)),
        crate::avl::wf(a),
        crate::avl::wf(b2),
        ht(a) <= _hh@,
        ht(b2) <= _hh@,
        keys_lt(a, _s0),
        z is Some ==> (z->0).0 == _me2 && keys_gt(b2, _me2),
        z is None ==> keys_ge(b2, _me2),
        ok(mp(ps@)),
        ps@.len() > 0,
        mp(ps@)[0].0 == _s0,
        end(mp(ps@).last()) == _me2,
        seq(a).len() + ps@.len() + 1 + seq(b2).len() < pow2(63),
        ps.cap() == ps@.len(),
    ensures
        cwf(seq(r.0)),
        crate::avl::wf(r.0),
        mp(seq(r.0)) == mp(seq(a)) + mp(ps@) + (zs(z) + mp(seq(b2))),
        3 * ps@.len() + 6 <= r.1@ <= 26 * (_hh@ + 1) + 29 * ps@.len() + 17,
{
    let ghost ps0 = ps@;
    let ghost mut work: nat = 1;
    let (ap, Ghost(c6)) = join_pieces(a, ps, _s0, _me2, _hh);
    proof {
        work = work + c6;
        assert(c_join() == 6 && c_join2() == 13);
    }
    match z {
        Some((zk, zv)) => {
            let (t2, Ghost(c7)) = join(ap, zk, zv, b2);
            proof {
                work = work + c7;
                lemma_mp_cat(seq(ap) + seq![(zk, zv)], seq(b2));
                lemma_mp_cat(seq(ap), seq![(zk, zv)]);
                assert(mp(seq![(zk, zv)]) =~= zs(z));
                assert(mp(seq(t2)) =~= mp(seq(a)) + mp(ps0) + (zs(z) + mp(seq(b2))));
            }
            (t2, Ghost(work))
        },
        None => {
            proof {
                lemma_join2_order(ap, b2, _me2);
            }
            let (t2, Ghost(c7)) = join2(ap, b2);
            proof {
                work = work + c7;
                lemma_mp_cat(seq(ap), seq(b2));
                assert(zs(z) + mp(seq(b2)) =~= mp(seq(b2)));
                assert(mp(seq(t2)) =~= mp(seq(a)) + mp(ps0) + (zs(z) + mp(seq(b2))));
            }
            (t2, Ghost(work))
        },
    }
}

/// `merge_w`'s result: the chunks `fa`, `p`, `rest` are in order.
pub(super) proof fn lemma_merge_ok(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        opened(f, fa, cl, rest, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        pcs(p, s0, me2, me2, cl, d, off),
    ensures
        ok(fa + p + rest),
{
    reveal(opened);
    reveal(pcs);
    lemma_ok_split(fa + cl, rest);
    lemma_ok_split(fa, cl);
    lemma_new_ok(fa, p, rest, s0, me2);
}

/// `merge_w`'s result holds `put`'s bytes.
pub(super) proof fn lemma_merge_view(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        opened(f, fa, cl, rest, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        pcs(p, s0, me2, me2, cl, d, off),
    ensures
        vw(fa + p + rest) == put(vw(f), lo, off, d),
{
    lemma_merge_ok(f, fa, cl, rest, p, s0, me2, lo, off, d);
    reveal(opened);
    reveal(pcs);
    lemma_ok_split(fa + cl, rest);
    lemma_ok_split(fa, cl);
    lemma_new_view(f, fa, cl, rest, p, s0, me2, lo, off, d);
}

/// `merge_w`'s result: the positions, listed, are as many as the chunks' bytes.
pub(super) proof fn lemma_merge_len(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        opened(f, fa, cl, rest, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        pcs(p, s0, me2, me2, cl, d, off),
    ensures
        pos(fa + p + rest).len() == sum_len(fa + p + rest),
{
    lemma_merge_ok(f, fa, cl, rest, p, s0, me2, lo, off, d);
    lemma_len(fa + p + rest);
}

/// `merge_w`'s result ends where `hi` says.
pub(super) proof fn lemma_merge_hi(
    f: Seq<(nat, Seq<u8>)>,
    fa: Seq<(nat, Seq<u8>)>,
    cl: Seq<(nat, Seq<u8>)>,
    rest: Seq<(nat, Seq<u8>)>,
    p: Seq<(nat, Seq<u8>)>,
    s0: nat,
    me2: nat,
    lo: nat,
    off: nat,
    d: Seq<u8>,
)
    requires
        ok(f),
        opened(f, fa, cl, rest, s0, me2, (if lo >= off { lo } else { off }), off + d.len()),
        pcs(p, s0, me2, me2, cl, d, off),
    ensures
        hi_of(fa + p + rest) == (if rest.len() == 0 { me2 } else { hi_of(f) }),
{
    reveal(opened);
    reveal(pcs);
    lemma_merge_ok(f, fa, cl, rest, p, s0, me2, lo, off, d);
    let g = fa + p + rest;
    lemma_len(g);
    if rest.len() > 0 {
        assert(g.last() == rest.last() && f.last() == rest.last());
    } else {
        assert(g.last() == p.last());
    }
}

/// A frame whose positions are all held changes nothing; one that leaves the count of positions held unchanged holds
/// no new position.
pub(super) proof fn lemma_put_same(m: Map<nat, u8>, lo: nat, off: nat, d: Seq<u8>)
    ensures
        (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + d.len() ==> #[trigger] m.contains_key(k))
            ==> put(m, lo, off, d).dom() == m.dom(),
        put(m, lo, off, d).dom().len() == m.dom().len() ==> put(m, lo, off, d) == m,
{
    let pv = put(m, lo, off, d);
    let s: nat = if lo >= off { lo } else { off };
    if forall|k: nat| s <= k < off + d.len() ==> #[trigger] m.contains_key(k) {
        assert(pv.dom() =~= m.dom());
    }
    if pv.dom().len() == m.dom().len() {
        assert(m.dom().subset_of(pv.dom()));
        if exists|x: nat| pv.dom().contains(x) && !m.dom().contains(x) {
            let x = choose|x: nat| pv.dom().contains(x) && !m.dom().contains(x);
            assert(m.dom().subset_of(pv.dom().remove(x)));
            vstd::set_lib::lemma_len_subset(m.dom(), pv.dom().remove(x));
        }
        assert(pv.dom() =~= m.dom());
        assert(pv =~= m);
    }
}

/// `insert`'s cost from its parts: the walk and the merge.
pub(super) proof fn lemma_ins_cost(h: nat, d: nat, m: nat, cw: nat, cm: nat)
    requires
        m <= d + 1,
        cw <= 2 * (2 * (h + 1) + m + 2),
        cm <= 108 * (h + 1) + 9 * d + 1692,
    ensures
        1 + cw + cm <= c_ins1() * (h + 1) * (d / (K as nat) + 4) + c_ins2() * (d + 4 * K),
        1 + cw <= c_ins1() * (h + 1) * (d / (K as nat) + 4) + c_ins2() * (d + 4 * K),
        1 <= c_ins1() * (h + 1) * (d / (K as nat) + 4) + c_ins2() * (d + 4 * K),
        1 + cw + cm <= 112 * (h + 1) + 11 * d + 1699,
{
    assert((h + 1) * (d / (K as nat) + 4) >= (h + 1) * 4) by (nonlinear_arith);
    assert(c_ins1() * (h + 1) * (d / (K as nat) + 4) == 28 * ((h + 1) * (d / (K as nat) + 4))) by (nonlinear_arith)
        requires
            c_ins1() == 28,
    ;
}

/// D3 steps 5-6 after `open_up`: cut the merged bytes into fresh pieces, then join `A`, the pieces, the kept `Rc` and
/// what is left of `B`. Returns the tree and its pieces' chunks.
pub(super) fn rebuild(
    mv: &CapVec<(u64, CapVec<u8>)>,
    a: Tree<CapVec<u8>>,
    z: Option<(u64, CapVec<u8>)>,
    b2: Tree<CapVec<u8>>,
    data: &[u8],
    lo: u64,
    off: u64,
    s0: u64,
    me2: u64,
    _hh: Ghost<nat>,
    _f: Ghost<Seq<(nat, Seq<u8>)>>,
) -> (r: (Tree<CapVec<u8>>, Ghost<Seq<(nat, Seq<u8>)>>, Ghost<nat>))
    requires
        mv.wf(),
        cwf(mv@),
        cwf(seq(a)),
        zwf(z),
        cwf(seq(b2)),
        ok(_f@),
        opened(
            _f@,
            mp(seq(a)),
            mp(mv@),
            zs(z) + mp(seq(b2)),
            s0 as nat,
            me2 as nat,
            (if lo >= off { lo } else { off }) as nat,
            (off + data@.len()) as nat,
        ),
        off + data@.len() <= VARINT_MAX,
        data@.len() <= isize::MAX,
        s0 <= (if lo >= off { lo } else { off }) < me2 <= VARINT_MAX,
        crate::avl::wf(a),
        keys_lt(a, s0),
        ht(a) <= _hh@,
        crate::avl::wf(b2),
        ht(b2) <= _hh@,
        z is Some ==> (z->0).0 == me2 && keys_gt(b2, me2),
        z is None ==> keys_ge(b2, me2),
        seq(a).len() + seq(b2).len() <= _f@.len() <= VARINT_MAX,
    ensures
        cwf(seq(r.0)),
        ({
            let (fa, p, rest) = (mp(seq(a)), r.1@, zs(z) + mp(seq(b2)));
            &&& crate::avl::wf(r.0)
            &&& mp(seq(r.0)) == fa + p + rest
            &&& ok(fa + p + rest)
            &&& vw(fa + p + rest) == put(vw(_f@), lo as nat, off as nat, data@)
            &&& pos(fa + p + rest).len() == sum_len(fa + p + rest)
            &&& hi_of(fa + p + rest) == (if rest.len() == 0 { me2 as nat } else { hi_of(_f@) })
        }),
        2 * (me2 - s0) + 14 <= r.2@ <= 26 * (_hh@ + 1) + 3 * (me2 - s0) + 140,
{
    let ghost f = _f@;
    let ghost fa = mp(seq(a));
    let ghost cl = mp(mv@);
    let ghost rest = zs(z) + mp(seq(b2));
    let ghost mut work: nat = 1;
    let s = if lo >= off {
        lo
    } else {
        off
    };
    let e = off + data.len() as u64;
    proof {
        lemma2_to64_rest();
        lemma_opened(f, fa, cl, rest, s0 as nat, me2 as nat, s as nat, e as nat);
    }
    let (ps, Ghost(c2)) = fill_all(mv, data, off, s0, me2, s, e);
    let ghost p = mp(ps@);
    proof {
        lemma_pcs_done(p, s0 as nat, me2 as nat, cl, data@, off as nat);
    }
    let (t2, Ghost(c3)) = close_up(a, ps, z, b2, s0, me2, _hh);
    proof {
        lemma_merge_ok(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_view(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_len(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_hi(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        work = work + c2 + c3;
    }
    (t2, Ghost(p), Ghost(work))
}

/// D3 steps 1-6 on the tree `t` of chunks `f` (ending at `hi0`) for a frame `[s, e)`: `open_up`, then `rebuild`.
/// Returns the new tree and the end of its last chunk.
pub(super) fn merge(
    t: Tree<CapVec<u8>>,
    hi0: u64,
    lo: u64,
    off: u64,
    data: &[u8],
    s: u64,
    e: u64,
    _f: Ghost<Seq<(nat, Seq<u8>)>>,
) -> (r: (Tree<CapVec<u8>>, u64, Ghost<nat>))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        hi0 == hi_of(_f@),
        s == (if lo >= off { lo } else { off }),
        e == off + data@.len(),
        data@.len() <= isize::MAX,
        s < e <= VARINT_MAX,
    ensures
        cwf(seq(r.0)),
        crate::avl::wf(r.0),
        ok(mp(seq(r.0))),
        vw(mp(seq(r.0))) == put(vw(_f@), lo as nat, off as nat, data@),
        pos(mp(seq(r.0))).len() == sum_len(mp(seq(r.0))),
        r.1 == hi_of(mp(seq(r.0))),
        r.2@ <= 108 * (ht(t) + 1) + 9 * data@.len() + 1691,
{
    let ghost f = _f@;
    let ghost h = ht(t);
    let ghost mut work: nat = 1;
    let ((a, mv, z, b2), (s0, me2), Ghost(c1)) = open_up(t, s, e, Ghost(f));
    let ghost rest = zs(z) + mp(seq(b2));
    let hi = if z.is_none() && b2.is_none() {
        me2
    } else {
        hi0
    };
    proof {
        assert(rest.len() == 0 <==> z.is_none() && b2.is_none()) by {
            if b2.is_some() {
                lemma_seq_node(b2);
            }
        }
    }
    let (t2, Ghost(_p), Ghost(c2)) = rebuild(&mv, a, z, b2, data, lo, off, s0, me2, Ghost(h), Ghost(f));
    // `mv` (M's drained chunks) drops at the end of this fn: its slots visited and its buffer freed (`cap() + 1`, ruling
    // 13), and each chunk left in it freed. Every node of M was freed, and charged, by `drain_cap`.
    proof {
        work = work + c1 + c2 + mv.cap() + 1 + mv@.len();
    }
    (t2, hi, Ghost(work))
}

impl Frags {
    /// The store's tree, for a teardown slot (`avl::pop_some` frees it). Each key is a chunk's start, a position held.
    pub fn into_tree(self) -> (r: Tree<CapVec<u8>>)
        requires
            self.wf(),
        ensures
            crate::avl::wf(r),
            seq(r).len() == self.nodes(),
            forall|i: int| 0 <= i < seq(r).len() ==> #[trigger] self.view().contains_key(seq(r)[i].0 as nat),
            crate::mem::chunk_bytes(seq(r)) == self.heap_bytes(),
    {
        proof {
            let f = self.fs();
            assert(self.view().dom() =~= pos(f));
            assert forall|i: int| 0 <= i < seq(self.t).len() implies #[trigger] self.view().contains_key(
                seq(self.t)[i].0 as nat,
            ) by {
                assert(f[i] == (seq(self.t)[i].0 as nat, seq(self.t)[i].1@));
                assert(inf(f, i, f[i].0));
                assert(f[i].0 < VARINT_MAX);
            }
        }
        self.t
    }
}

impl Frags {
    /// The store after `merge_w` is wf and holds `pv`, its chunks `g` being in order and holding `pv`'s bytes.
    pub(super) proof fn lemma_merged(&self, g: Seq<(nat, Seq<u8>)>, pv: Map<nat, u8>)
        requires
            crate::avl::wf(self.t),
            cwf(seq(self.t)),
            mp(seq(self.t)) == g,
            ok(g),
            vw(g) == pv,
            pos(g).len() == sum_len(g),
            self.held == pv.dom().len(),
            self.count == runs(pv.dom()),
            self.hi == hi_of(g),
        ensures
            self.wf(),
            self.view() == pv,
    {
    }

    /// D3 steps 1-6 for a frame `[s, e)` adding a position: split out the chunks meeting `[s0, e)`, merge them and the
    /// frame into fresh pieces, and join the pieces back. `nh` and `nc` are `after_insert`'s counts.
    pub(super) fn merge_w(&mut self, _lo: u64, off: u64, data: &[u8], s: u64, e: u64, nh: u64, nc: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            s == (if _lo >= off { _lo } else { off }),
            e == off + data@.len(),
            data@.len() <= isize::MAX,
            s < e <= VARINT_MAX,
            nh == put(old(self).view(), _lo as nat, off as nat, data@).dom().len(),
            nc == runs(put(old(self).view(), _lo as nat, off as nat, data@).dom()),
        ensures
            final(self).wf(),
            final(self).view() == put(old(self).view(), _lo as nat, off as nat, data@),
            final(self).held == nh,
            final(self).count == nc,
            r@ <= 108 * (ht(old(self).t) + 1) + 9 * data@.len() + 1692,
    {
        let ghost f = self.fs();
        let ghost h = ht(self.t);
        let ghost pv = put(self.view(), _lo as nat, off as nat, data@);
        let ghost mut work: nat = 1;
        proof {
            self.lemma_size();
            lemma2_to64_rest();
        }
        let t = self.t.take();
        let (t2, hi, Ghost(c1)) = merge(t, self.hi, _lo, off, data, s, e, Ghost(f));
        self.t = t2;
        self.held = nh;
        self.count = nc;
        self.hi = hi;
        proof {
            self.lemma_merged(mp(seq(t2)), pv);
            work = work + c1;
        }
        Ghost(work)
    }

    /// `insert`, and its cost (D3): the all-held check by the walk, then one split pair, the merge into fresh pieces, and
    /// the joins. The cost is bounded in the spec's form and additively, `112 (h + 1) + 11 d + 1699`.
    pub(super) fn insert_w(&mut self, lo: u64, off: u64, data: &[u8]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            final(self).wf(),
            final(self).view() == put(old(self).view(), lo as nat, off as nat, data@),
            final(self).held_spec() == put(old(self).view(), lo as nat, off as nat, data@).dom().len(),
            final(self).count_spec() == runs(put(old(self).view(), lo as nat, off as nat, data@).dom()),
            (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + data@.len() ==> #[trigger]
                old(self).view().contains_key(k)) ==> *final(self) == *old(self),
            r@ <= c_ins1() * (ht(old(self).t) + 1) * (data@.len() / (K as nat) + 4) + c_ins2() * (data@.len() + 4 * K),
            r@ <= 112 * (ht(old(self).t) + 1) + 11 * data@.len() + 1699,
    {
        let ghost mut work: nat = 1;
        let ghost h = ht(self.t);
        proof {
            lemma_put_same(self.view(), lo as nat, off as nat, data@);
            lemma_ins_cost(h, data@.len(), 0, 0, 0);
        }
        let s = if lo >= off {
            lo
        } else {
            off
        };
        let e = off + data.len() as u64;
        // The frame is a slice in memory, so its length is at most `isize::MAX` on any width: what the chunk list and the
        // pieces below are sized from fits a `usize`.
        vstd::layout::layout_for_val_is_valid::<[u8]>(Tracked(data));
        proof {
            broadcast use {vstd::layout::layout_of_slices, vstd::layout::layout_of_primitives};
            assert(vstd::layout::size_of::<u8>() == 1);
        }
        if s >= e {
            proof {
                assert(put(self.view(), lo as nat, off as nat, data@) =~= self.view());
            }
            return Ghost(work);
        }
        let ((nh, nc), Ghost(cw)) = self.after_insert_w(lo, off, data);
        let ghost ml = self.m_len(lo, off, data@);
        proof {
            self.lemma_m_le(lo, off, data@);
            lemma_ins_cost(h, data@.len(), ml, cw, 0);
            work = work + cw;
        }
        if nh == self.held {
            return Ghost(work);
        }
        let Ghost(cm) = self.merge_w(lo, off, data, s, e, nh, nc);
        proof {
            lemma_ins_cost(h, data@.len(), ml, cw, cm);
            work = work + cm;
        }
        Ghost(work)
    }

    /// Adds each byte of `data` (at `off`) at a position at or past `lo` that is not held: the first writer wins.
    /// The chunks the frame meets are merged with it into fresh pieces of at most `CAP` bytes.
    pub fn insert(&mut self, lo: u64, off: u64, data: &[u8])
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            final(self).wf(),
            final(self).view() == put(old(self).view(), lo as nat, off as nat, data@),
            final(self).held_spec() == put(old(self).view(), lo as nat, off as nat, data@).dom().len(),
            final(self).count_spec() == runs(put(old(self).view(), lo as nat, off as nat, data@).dom()),
            // A frame holding no new position changes nothing: it returns after the walk, copying and allocating
            // nothing.
            (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + data@.len() ==> #[trigger]
                old(self).view().contains_key(k)) ==> *final(self) == *old(self),
    {
        let Ghost(c) = self.insert_w(lo, off, data);
        proof {
            assert(c <= c_ins1() * (ht(old(self).t) + 1) * (data@.len() / (K as nat) + 4) + c_ins2() * (data@.len()
                + 4 * K));
            assert(c <= 112 * (ht(old(self).t) + 1) + 11 * data@.len() + 1699);
        }
    }

    /// `insert` with its cost at the tree's height cap (126), for callers composing it (9b2 Task 10d: the CRYPTO
    /// frame path): `112 · 127 + 11 d + 1699`.
    pub fn insert_c(&mut self, lo: u64, off: u64, data: &[u8]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            final(self).wf(),
            final(self).view() == put(old(self).view(), lo as nat, off as nat, data@),
            final(self).held_spec() == put(old(self).view(), lo as nat, off as nat, data@).dom().len(),
            final(self).count_spec() == runs(put(old(self).view(), lo as nat, off as nat, data@).dom()),
            (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + data@.len() ==> #[trigger]
                old(self).view().contains_key(k)) ==> *final(self) == *old(self),
            r@ <= 11 * data@.len() + 15923,
    {
        proof {
            lemma_ht_le(self.t);
        }
        let Ghost(c) = self.insert_w(lo, off, data);
        Ghost(c)
    }
}

// ---- The budget forms (FD-7 T17, L-QB): twins of the cost carriers above, ticking a `Budget` in place of the `Ghost<nat>`.

/// `fill` on the budget.
pub(super) fn fill_b(cl: &CapVec<(u64, CapVec<u8>)>, data: &[u8], off: u64, q: u64, n: u64, ci: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    CapVec<u8>,
    usize,
))
    requires
        cl.wf(),
        cwf(cl@),
        ok(mp(cl@)),
        cur(mp(cl@), ci as int, q as nat),
        q + n <= VARINT_MAX,
        n <= CAP,
        forall|k: nat| q <= k < q + n && !#[trigger] pos(mp(cl@)).contains(k) ==> off <= k < off + data@.len(),
        old(bud).n() >= 2 * n + 1,
    ensures
        final(bud).asked() == old(bud).asked() + n,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r.0.wf(),
        r.0.cap() == r.0@.len(),
        r.0@ == Seq::new(n as nat, |j: int| src(mp(cl@), data@, off as nat, (q + j) as nat)),
        cur(mp(cl@), r.1 as int, (q + n) as nat),
        old(bud).n() - final(bud).n() == 2 * n + 1,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost c = mp(cl@);
    tick(Tracked(bud), 1);
    if n > 0 {
        tick(Tracked(bud), n);
    }
    let mut v = CapVec::<u8>::new(n as usize);
    proof {
        Budget::ask_slots(bud, *old(bud), n as nat, slot_bytes::<u8>());
    }
    let mut j: u64 = 0;
    let mut ci = ci;
    proof {
        lemma_at_ok(c);
        assert(v@ =~= Seq::new(0, |i: int| src(c, data@, off as nat, (q + i) as nat)));
    }
    while j < n
        invariant
            bud.asked() == old(bud).asked() + n,
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            cl.wf(),
            cwf(cl@),
            ok(c),
            c == mp(cl@),
            j <= n,
            q + n <= VARINT_MAX,
            v.wf(),
            v.cap() == n,
            cur(c, ci as int, (q + j) as nat),
            v@ == Seq::new(j as nat, |i: int| src(c, data@, off as nat, (q + i) as nat)),
            forall|k: nat| q <= k < q + n && !#[trigger] pos(c).contains(k) ==> off <= k < off + data@.len(),
            forall|i: int, k: nat| #[trigger] inf(c, i, k) ==> pos(c).contains(k) && at(c, k) == c[i].1[k - c[i].0],
            old(bud).n() >= 2 * n + 1,
            old(bud).n() - bud.n() == 1 + n + j,
        decreases bud.n(),
    {
        tick(Tracked(bud), 1);
        let p = q + j;
        let ghost v0 = v@;
        if ci < cl.len() && cl.index(ci).0 <= p {
            proof {
                assert(c[ci as int] == (cl@[ci as int].0 as nat, cl@[ci as int].1@));
                assert(inf(c, ci as int, p as nat));
                assert(end(c[ci as int]) <= VARINT_MAX);
            }
            let b = *cl.index(ci).1.index((p - cl.index(ci).0) as usize);
            v.push(b);
            if p + 1 == cl.index(ci).0 + cl.index(ci).1.len() as u64 {
                proof {
                    if ci + 1 < c.len() {
                        assert(end(c[ci as int]) <= c[ci + 1].0);
                    }
                }
                ci = ci + 1;
            }
        } else {
            proof {
                if pos(c).contains(p as nat) {
                    let i = choose|i: int| inf(c, i, p as nat);
                    if i > ci {
                        assert(end(c[ci as int]) <= c[i].0);
                    }
                    assert(false);
                }
            }
            v.push(data[(p - off) as usize]);
        }
        j = j + 1;
        proof {
            assert(v@ =~= Seq::new(j as nat, |i: int| src(c, data@, off as nat, (q + i) as nat)));
        }
    }
    (v, ci)
}

/// `fill_all` on the budget. Its cost reads the number of pieces, which is `npc(me2 - s0)` (`lemma_pcs_count`).
pub(super) fn fill_all_b(cl: &CapVec<(u64, CapVec<u8>)>, data: &[u8], off: u64, s0: u64, me2: u64, _s: u64, _e: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<(u64, CapVec<u8>)>)
    requires
        cl.wf(),
        cwf(cl@),
        ok(mp(cl@)),
        within(mp(cl@), s0 as nat, me2 as nat),
        cov(mp(cl@), s0 as nat, me2 as nat, _s as nat, _e as nat),
        off <= _s,
        _e == off + data@.len(),
        s0 < me2 <= VARINT_MAX,
        me2 - s0 <= (_e - _s) + 4 * K,
        _e - _s <= isize::MAX,
        old(bud).n() >= 2 * (me2 - s0) + 3 * npc(me2 - s0) + 1,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 40 * npc(me2 - s0) + (me2 - s0),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r.wf(),
        cwf(r@),
        pcs(mp(r@), s0 as nat, me2 as nat, me2 as nat, mp(cl@), data@, off as nat),
        r.cap() == r@.len(),
        r@.len() == npc(me2 - s0),
        old(bud).n() - final(bud).n() == 2 * (me2 - s0) + 3 * r@.len() + 1,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost c = mp(cl@);
    tick(Tracked(bud), 1);
    proof {
        assert((me2 - s0 + (CAP - 1)) / (CAP as int) <= usize::MAX);
        assert(CAP == 256);
        assert(npc(me2 - s0) >= 1);
    }
    let np = ((me2 - s0 + (CAP - 1)) / CAP) as usize;
    tick(Tracked(bud), np as u64);
    let mut ps: CapVec<(u64, CapVec<u8>)> = CapVec::new(np);
    proof {
        Budget::ask_slots(bud, *old(bud), np as nat, slot_bytes::<(u64, CapVec<u8>)>());
        crate::api_spec::mem_ask::lemma_run_slots(np as nat);
    }
    let mut q = s0;
    let mut ci: usize = 0;
    proof {
        assert(mp(ps@) =~= Seq::<(nat, Seq<u8>)>::empty());
        lemma_pcs_empty(s0 as nat, me2 as nat, c, data@, off as nat);
        if c.len() > 0 {
            assert(s0 <= c[0].0);
        }
    }
    while q < me2
        invariant
            crate::api_spec::mem_ask::sized() ==> bud.asked() <= old(bud).asked() + 40 * np + (q - s0),
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            cl.wf(),
            cwf(cl@),
            ps.wf(),
            ps.cap() == np,
            np == npc(me2 - s0),
            cwf(ps@),
            ok(c),
            c == mp(cl@),
            within(c, s0 as nat, me2 as nat),
            cov(c, s0 as nat, me2 as nat, _s as nat, _e as nat),
            off <= _s,
            _e == off + data@.len(),
            s0 <= q <= me2 <= VARINT_MAX,
            pcs(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat),
            cur(c, ci as int, q as nat),
            old(bud).n() >= 2 * (me2 - s0) + 3 * np + 1,
            old(bud).n() - bud.n() == 1 + np + 2 * (q - s0) + 2 * ps@.len(),
        decreases bud.n(),
    {
        let rem = me2 - q;
        let n = if rem <= CAP {
            rem
        } else if rem < CAP + K {
            rem / 2
        } else {
            CAP
        };
        proof {
            lemma_plen(rem as nat);
            assert(n == plen(rem as nat));
            lemma_pcs_count(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat);
        }
        tick(Tracked(bud), 1);
        let (v, ci2) = fill_b(cl, data, off, q, n, ci, Tracked(bud));
        proof {
            lemma_pcs_step(ps@, q, v, s0 as nat, me2 as nat, c, data@, off as nat);
        }
        let ghost ps0 = ps@;
        ps.push((q, v));
        q = q + n;
        ci = ci2;
        proof {
            assert(ps@ =~= ps0 + seq![ps@.last()]);
            lemma_cwf_cat(ps0, seq![ps@.last()]);
        }
    }
    proof {
        lemma_pcs_count(mp(ps@), s0 as nat, q as nat, me2 as nat, c, data@, off as nat);
    }
    ps
}

/// `size` on the budget.
pub(super) fn size_b<V>(t: &Tree<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
    requires
        seq(*t).len() <= usize::MAX,
        old(bud).n() >= 2 * seq(*t).len() + 1,
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r == seq(*t).len(),
        old(bud).n() - final(bud).n() == 2 * seq(*t).len() + 1,
    decreases old(bud).n(),
{
    proof {
        lemma_ask_sizes();
    }
    tick(Tracked(bud), 1);
    match t {
        None => 0,
        Some(b) => {
            proof {
                lemma_seq_node(*t);
            }
            let a = size_b(&b.left, Tracked(bud));
            let c = size_b(&b.right, Tracked(bud));
            a + 1 + c
        },
    }
}

/// `build` on the budget.
pub(super) fn build_b(v: &mut CapVec<(u64, CapVec<u8>)>, n: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<CapVec<u8>>)
    requires
        old(v).wf(),
        n <= old(v)@.len(),
        sorted(old(v)@),
        old(bud).n() >= 2 * n + 1,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 64 * n,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(v).wf(),
        final(v).cap() == old(v).cap(),
        final(v)@ == old(v)@.take(old(v)@.len() - n),
        seq(r) == old(v)@.skip(old(v)@.len() - n),
        crate::avl::wf(r),
        ht(r) == hb(n as nat),
        old(bud).n() - final(bud).n() == 2 * n + 1,
    decreases old(bud).n(),
{
    proof {
        lemma_ask_sizes();
    }
    let ghost o = v@;
    let ghost m = o.len() as int;
    tick(Tracked(bud), 1);
    if n == 0 {
        proof {
            assert(o.take(m) =~= o);
            assert(o.skip(m) =~= Seq::<(u64, CapVec<u8>)>::empty());
        }
        return None;
    }
    // The node made below, paid here.
    proof {
        Budget::ask(bud, node_bytes::<CapVec<u8>>());
        lemma_owed_up(*old(bud), *bud, 1, node_bytes::<CapVec<u8>>());
        if crate::api_spec::mem_ask::sized() {
            crate::api_spec::mem_ask::lemma_sized();
        }
    }
    let nr = n / 2;
    let nl = n - 1 - nr;
    let r = build_b(v, nr, Tracked(bud));
    proof {
        lemma_sorted_take(o, m - nr);
        assert(v@.len() == m - nr);
    }
    let (k, x) = v.pop().unwrap();
    proof {
        assert((k, x) == o[m - nr - 1]);
        assert(v@ =~= o.take(m - nr - 1));
        lemma_sorted_take(o, m - nr - 1);
    }
    let l = build_b(v, nl, Tracked(bud));
    proof {
        assert(v@ =~= o.take(m - n));
        assert(o.take(m - nr - 1).skip(m - nr - 1 - nl) =~= o.subrange(m - n, m - nr - 1));
        lemma_build_node(o, n as nat, l, k, x, r);
    }
    let h = height(&r) + 1;
    let t = Some(Box::new(Node { key: k, val: x, h, left: l, right: r }));
    proof {
        assert(seq(t) == seq(l) + seq![(k, x)] + seq(r));
    }
    t
}

/// `find_lc` on the budget.
pub(super) fn find_lc_b(t: &Tree<CapVec<u8>>, s: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>, Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, u64))
    requires
        crate::avl::wf(*t),
        ok(_f@),
        _f@ == mp(seq(*t)),
        old(bud).n() >= ht(*t) + 1,
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r.1 <= s,
        !r.0 ==> r.1 == s,
        r.0 ==> exists|j: int| 0 <= j < _f@.len() && #[trigger] _f@[j].0 == r.1 && end(_f@[j]) >= s,
        forall|j: int|
            0 <= j < _f@.len() && #[trigger] _f@[j].0 < r.1 ==> end(_f@[j]) <= r.1 && (end(_f@[j]) == r.1 ==> r.0),
        forall|j: int| 0 <= j < _f@.len() && #[trigger] _f@[j].0 >= r.1 ==> (r.0 && _f@[j].0 == r.1) || _f@[j].0 > s,
        old(bud).n() - final(bud).n() <= ht(*t) + 1,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost _f = _f@;
    proof {
        assert(c_get() == 1);
    }
    let g = get_le_b(t, s, Tracked(bud));
    match g {
        Some((k, v)) => {
            let ghost i = choose|i: int| #[trigger] last_le(seq(*t), s, i, k, *v);
            proof {
                assert(_f[i] == (k as nat, v@));
                assert(end(_f[i]) <= VARINT_MAX);
                assert forall|j: int| 0 <= j < _f.len() implies (j < i ==> end(#[trigger] _f[j]) <= _f[i].0) && (j > i
                    ==> _f[j].0 > s) by {
                    if j > i {
                        assert(_f[j].0 == seq(*t)[j].0);
                    }
                }
            }
            if k + v.len() as u64 >= s {
                (true, k)
            } else {
                (false, s)
            }
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < _f.len() implies #[trigger] _f[j].0 > s by {
                    assert(_f[j].0 == seq(*t)[j].0);
                }
            }
            (false, s)
        },
    }
}

/// `gather` on the budget.
#[verifier::spinoff_prover]
pub(super) fn gather_b(m: Tree<CapVec<u8>>, b: Tree<CapVec<u8>>, _s: u64, e: u64, _s0: u64, lc: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    (CapVec<(u64, CapVec<u8>)>, Option<(u64, CapVec<u8>)>),
    Tree<CapVec<u8>>,
    u64,
))
    requires
        cwf(seq(m)),
        cwf(seq(b)),
        crate::avl::wf(m),
        crate::avl::wf(b),
        seq(m).len() + seq(b).len() < pow2(63),
        keys_ge(b, e),
        mfacts(mp(seq(m)), mp(seq(b)), _s0 as nat, _s as nat, e as nat, lc),
        seq(m).len() <= e - _s,
        e - _s <= isize::MAX,
        old(bud).n() >= 5 * seq(m).len() + 7 * (ht(b) + 1) + 4,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 40 * (seq(m).len() + 1),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r.0.0.wf(),
        cwf(r.0.0@),
        zwf(r.0.1),
        cwf(seq(r.1)),
        gat(mp(r.0.0@), zs(r.0.1) + mp(seq(r.1)), mp(seq(m)), mp(seq(b)), _s0 as nat, r.2 as nat, _s as nat, e as nat, lc),
        crate::avl::wf(r.1),
        ht(r.1) <= ht(b),
        seq(r.1).len() <= seq(b).len(),
        r.0.1 is Some ==> (r.0.1->0).0 == r.2 && keys_gt(r.1, r.2),
        r.0.1 is None ==> keys_ge(r.1, r.2),
        r.0.0.cap() == seq(m).len() + 1,
        seq(m).len() <= r.0.0@.len() + 1,
        5 * seq(m).len() + 4 <= old(bud).n() - final(bud).n() <= 5 * seq(m).len() + 7 * (ht(b) + 1) + 4,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost fm = mp(seq(m));
    let ghost fb = mp(seq(b));
    tick(Tracked(bud), 1);
    proof {
        lemma_gather_ok(fm, fb, _s0 as nat, _s as nat, e as nat, lc);
        lemma2_to64_rest();
        assert(c_drain() == 1 && c_pop() == 6);
    }
    let n = size_b(&m, Tracked(bud));
    proof {
        assert(n < pow2(63));
        assert(pow2(63) < u64::MAX) by {
            lemma2_to64_rest();
        }
    }
    let ghost b1 = *bud;
    tick(Tracked(bud), n as u64 + 1);
    let mut cv: CapVec<(u64, CapVec<u8>)> = CapVec::new(n + 1);
    proof {
        Budget::ask_slots(bud, b1, (n + 1) as nat, slot_bytes::<(u64, CapVec<u8>)>());
        crate::api_spec::mem_ask::lemma_run_slots((n + 1) as nat);
    }
    drain_cap_b(m, &mut cv, Tracked(bud));
    proof {
        assert(cv@ =~= seq(m));
    }
    let mut me = e;
    let mut z: Option<(u64, CapVec<u8>)> = None;
    if cv.len() > 0 {
        let zi = cv.len() - 1;
        proof {
            assert(fm[zi as int] == (cv@[zi as int].0 as nat, cv@[zi as int].1@));
            assert(fm.last() == fm[zi as int]);
            assert(end(fm[zi as int]) <= VARINT_MAX);
        }
        let zk = cv.index(zi).0;
        let zl = cv.index(zi).1.len();
        let ze = zk + zl as u64;
        if ze > e && zl as u64 >= K && !(lc && zi == 0) {
            let ghost cv0 = cv@;
            let mut mv: CapVec<(u64, CapVec<u8>)> = cv;
            z = mv.pop();
            me = zk;
            proof {
                assert(cv0 =~= mv@ + seq![cv0.last()]);
                lemma_cwf_cat(mv@, seq![cv0.last()]);
                assert(cv0[cv0.len() - 1] == cv0.last());
                lemma_gather_kept(fm, fb, _s0 as nat, _s as nat, e as nat, lc);
                assert(mp(mv@) =~= fm.drop_last());
                assert(zs(z) == seq![fm.last()]);
                assert forall|j: int| 0 <= j < seq(b).len() implies #[trigger] seq(b)[j].0 > zk by {
                    assert(fb[j].0 == seq(b)[j].0);
                }
            }
            return ((mv, z), b, me);
        } else if ze > e {
            me = ze;
        }
    }
    proof {
        assert(mp(cv@) == fm);
        lemma_gather_m(fm, fb, _s0 as nat, _s as nat, e as nat, lc, me as nat);
        assert forall|j: int| 0 <= j < seq(b).len() implies #[trigger] seq(b)[j].0 >= me by {
            assert(fb[j].0 == seq(b)[j].0);
        }
    }
    let fl = front_at_b(&b, me, Tracked(bud));
    if let Some(wl) = fl {
        if (wl as u64) < K {
            let (b2, wk, wv) = pop_min_b(b, Tracked(bud));
            let ghost w = (wk as nat, wv@);
            let ghost cv0 = cv@;
            cv.push((wk, wv));
            let mv = cv;
            proof {
                lemma_cwf_cat(seq![(wk, wv)], seq(b2));
                assert(mv@ =~= cv0 + seq![(wk, wv)]);
                lemma_cwf_cat(cv0, seq![(wk, wv)]);
                lemma_mp_cat(seq![(wk, wv)], seq(b2));
                assert(mp(seq![(wk, wv)]) =~= seq![w]);
                lemma_gather_pop(fm, fb, mp(seq(b2)), w, _s0 as nat, _s as nat, e as nat, lc, me as nat);
                assert(mp(mv@) =~= fm.push(w));
                assert(zs(z) + mp(seq(b2)) =~= mp(seq(b2)));
                assert forall|j: int| 0 <= j < seq(b2).len() implies #[trigger] seq(b2)[j].0 >= me + wl by {
                    assert(mp(seq(b2))[j].0 == seq(b2)[j].0);
                }
            }
            return ((mv, z), b2, me + wl as u64);
        }
    }
    proof {
        if fb.len() > 0 && fb[0].0 == me {
            assert(fl is Some);
        }
        lemma_gather_nopop(fm, fb, _s0 as nat, _s as nat, e as nat, lc, me as nat);
        assert(zs(z) + fb =~= fb);
    }
    ((cv, z), b, me)
}

/// `split_frame` on the budget.
pub(super) fn split_frame_b(t: Tree<CapVec<u8>>, s: u64, e: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    (Tree<CapVec<u8>>, Tree<CapVec<u8>>, Tree<CapVec<u8>>),
    (bool, u64),
))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        s < e <= VARINT_MAX,
        old(bud).n() >= 75 * (ht(t) + 1) + 1,
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(r.0.0)) && cwf(seq(r.0.1)) && cwf(seq(r.0.2)),
        ({
            let (a, m, b) = (r.0.0, r.0.1, r.0.2);
            let (lc, s0) = (r.1.0, r.1.1);
            let (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
            &&& _f@ == fa + fm + fb
            &&& mfacts(fm, fb, s0 as nat, s as nat, e as nat, lc)
            &&& ends_le(fa, s0 as nat)
            &&& fa.len() > 0 && end(fa.last()) == s0 ==> lc && fm.len() > 0 && fm[0].1.len() >= K
            &&& lc ==> fm.len() > 0 && fm[0].0 == s0
            &&& fm.len() <= e - s
            &&& s0 <= s
            &&& s0 + CAP >= s
            &&& crate::avl::wf(a) && keys_lt(a, s0) && ht(a) <= ht(t)
            &&& crate::avl::wf(m)
            &&& crate::avl::wf(b) && keys_ge(b, e) && ht(b) <= ht(t)
            &&& seq(a).len() + seq(m).len() + seq(b).len() == _f@.len()
        }),
        old(bud).n() - final(bud).n() <= 75 * (ht(t) + 1) + 1,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost _f = _f@;
    tick(Tracked(bud), 1);
    proof {
        lemma2_to64_rest();
        assert(c_get() == 1 && c_split6() == 37);
    }
    let (lc, s0) = find_lc_b(&t, s, Ghost(_f), Tracked(bud));
    let (a, rt) = split_b(t, s0, Tracked(bud));
    proof {
        lemma_split_cost(t, a, rt, (c_join() * (ht(a) + ht(rt) + 4 * (ht(t) + 1)) + c_split() * (ht(t) + 1)) as nat);
    }
    let (m, b) = split_b(rt, e, Tracked(bud));
    proof {
        lemma_split_cost(rt, m, b, (c_join() * (ht(m) + ht(b) + 4 * (ht(rt) + 1)) + c_split() * (ht(rt) + 1)) as nat);
        lemma_split_frame(_f, t, a, rt, m, b, s0, s, e, lc);
        lemma_cwf_cat(seq(a), seq(rt));
        lemma_cwf_cat(seq(m), seq(b));
    }
    ((a, m, b), (lc, s0))
}

/// `open_up` on the budget.
pub(super) fn open_up_b(t: Tree<CapVec<u8>>, s: u64, e: u64, _f: Ghost<Seq<(nat, Seq<u8>)>>, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    (Tree<CapVec<u8>>, CapVec<(u64, CapVec<u8>)>, Option<(u64, CapVec<u8>)>, Tree<CapVec<u8>>),
    (u64, u64),
))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        s < e <= VARINT_MAX,
        e - s <= isize::MAX,
        old(bud).n() >= 82 * (ht(t) + 1) + 5 * (e - s) + 6,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 40 * r.0.1.cap(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        r.0.1.wf() && cwf(r.0.1@) && zwf(r.0.2) && cwf(seq(r.0.0)) && cwf(seq(r.0.3)),
        r.0.1.cap() <= (e - s) + 1,
        r.0.1.cap() <= r.0.1@.len() + 2,
        2 * r.0.1@.len() <= (e - s) + 5,
        ({
            let (a, cl, z, b2) = (r.0.0, mp(r.0.1@), r.0.2, r.0.3);
            let (s0, me2) = (r.1.0 as nat, r.1.1 as nat);
            let (fa, rest) = (mp(seq(a)), zs(z) + mp(seq(b2)));
            &&& opened(_f@, fa, cl, rest, s0, me2, s as nat, e as nat)
            &&& s0 <= s < me2 <= VARINT_MAX
            &&& me2 - s0 <= (e - s) + 4 * K
            &&& crate::avl::wf(a) && keys_lt(a, r.1.0) && ht(a) <= ht(t)
            &&& crate::avl::wf(b2) && ht(b2) <= ht(t)
            &&& z is Some ==> (z->0).0 == r.1.1 && keys_gt(b2, r.1.1)
            &&& z is None ==> keys_ge(b2, r.1.1)
            &&& seq(a).len() + seq(b2).len() <= _f@.len()
        }),
        old(bud).n() - final(bud).n() <= 82 * (ht(t) + 1) + 5 * (e - s) + 6,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost _f = _f@;
    tick(Tracked(bud), 1);
    proof {
        lemma2_to64_rest();
    }
    let ((a, m, b), (lc, s0)) = split_frame_b(t, s, e, Ghost(_f), Tracked(bud));
    let ghost (fa, fm, fb) = (mp(seq(a)), mp(seq(m)), mp(seq(b)));
    proof {
        assert(seq(m).len() == fm.len());
    }
    let ((mv, z), b2, me2) = gather_b(m, b, s, e, s0, lc, Tracked(bud));
    proof {
        mv.lemma_wf();
        lemma_m_half(fm, fb, s0 as nat, s as nat, e as nat, lc);
        lemma_open_end(_f, fa, fm, fb, mp(mv@), zs(z) + mp(seq(b2)), s0 as nat, me2 as nat, s as nat, e as nat, lc);
    }
    ((a, mv, z, b2), (s0, me2))
}

/// `join_pieces` on the budget.
pub(super) fn join_pieces_b(a: Tree<CapVec<u8>>, ps: CapVec<(u64, CapVec<u8>)>, _s0: u64, _me2: u64, _hh: Ghost<nat>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<CapVec<u8>>)
    requires
        ps.wf(),
        cwf(seq(a)),
        cwf(ps@),
        crate::avl::wf(a),
        ht(a) <= _hh@,
        keys_lt(a, _s0),
        ok(mp(ps@)),
        ps@.len() > 0,
        mp(ps@)[0].0 == _s0,
        end(mp(ps@).last()) == _me2,
        seq(a).len() + ps@.len() + 1 < pow2(63),
        ps.cap() == ps@.len(),
        old(bud).n() >= 13 * (_hh@ + ps@.len() + 1) + 3 * ps@.len() + 3,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 64 * ps@.len(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(r)),
        crate::avl::wf(r),
        mp(seq(r)) == mp(seq(a)) + mp(ps@),
        seq(r).len() == seq(a).len() + ps@.len(),
        keys_lt(r, _me2),
        ht(r) <= _hh@ + ps@.len() + 1,
        3 * ps@.len() + 4 <= old(bud).n() - final(bud).n() <= 13 * (_hh@ + ps@.len() + 1) + 3 * ps@.len() + 3,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost ps0 = ps@;
    let ghost np = ps@.len();
    tick(Tracked(bud), 1);
    let mut ps = ps;
    proof {
        lemma_ok_sorted(ps0);
        lemma_piece_keys(ps0, _s0 as nat, _me2 as nat);
        lemma_hb_le(np);
        assert(c_join2() == 13);
    }
    let n = ps.len();
    let pt = build_b(&mut ps, n, Tracked(bud));
    // `ps`, emptied, drops at the end of this fn: its `np` vacant slots visited and its buffer freed (`np + 1`, ruling 13).
    proof {
        assert(n < pow2(63));
        assert(pow2(63) < u64::MAX) by {
            lemma2_to64_rest();
        }
    }
    tick(Tracked(bud), n as u64 + 1);
    proof {
        assert(ps0.skip(0) =~= ps0);
        assert(seq(pt) == ps0);
        lemma_join2_order(a, pt, _s0);
    }
    let ap = join2_b(a, pt, Tracked(bud));
    proof {
        assert(keys_lt(ap, _me2)) by {
            lemma_keys_app(ap, a, pt, _me2);
            assert forall|i: int| 0 <= i < seq(a).len() implies #[trigger] seq(a)[i].0 < _me2 by {}
        }
        lemma_mp_cat(seq(a), seq(pt));
    }
    ap
}

/// `close_up` on the budget.
pub(super) fn close_up_b(
    a: Tree<CapVec<u8>>,
    ps: CapVec<(u64, CapVec<u8>)>,
    z: Option<(u64, CapVec<u8>)>,
    b2: Tree<CapVec<u8>>,
    _s0: u64,
    _me2: u64,
    _hh: Ghost<nat>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Tree<CapVec<u8>>)
    requires
        ps.wf(),
        cwf(seq(a)),
        cwf(ps@),
        zwf(z),
        cwf(seq(b2)),
        crate::avl::wf(a),
        crate::avl::wf(b2),
        ht(a) <= _hh@,
        ht(b2) <= _hh@,
        keys_lt(a, _s0),
        z is Some ==> (z->0).0 == _me2 && keys_gt(b2, _me2),
        z is None ==> keys_ge(b2, _me2),
        ok(mp(ps@)),
        ps@.len() > 0,
        mp(ps@)[0].0 == _s0,
        end(mp(ps@).last()) == _me2,
        seq(a).len() + ps@.len() + 1 + seq(b2).len() < pow2(63),
        ps.cap() == ps@.len(),
        old(bud).n() >= 26 * (_hh@ + 1) + 29 * ps@.len() + 17,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 64 * ps@.len() + 64,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(r)),
        crate::avl::wf(r),
        mp(seq(r)) == mp(seq(a)) + mp(ps@) + (zs(z) + mp(seq(b2))),
        3 * ps@.len() + 6 <= old(bud).n() - final(bud).n() <= 26 * (_hh@ + 1) + 29 * ps@.len() + 17,
{
    proof {
        lemma_ask_sizes();
        if crate::api_spec::mem_ask::sized() {
            crate::api_spec::mem_ask::lemma_sized();
        }
    }
    let ghost ps0 = ps@;
    tick(Tracked(bud), 1);
    let ap = join_pieces_b(a, ps, _s0, _me2, _hh, Tracked(bud));
    proof {
        assert(c_join() == 6 && c_join2() == 13);
    }
    match z {
        Some((zk, zv)) => {
            let t2 = join_b(ap, zk, zv, b2, Tracked(bud));
            proof {
                lemma_mp_cat(seq(ap) + seq![(zk, zv)], seq(b2));
                lemma_mp_cat(seq(ap), seq![(zk, zv)]);
                assert(mp(seq![(zk, zv)]) =~= zs(z));
                assert(mp(seq(t2)) =~= mp(seq(a)) + mp(ps0) + (zs(z) + mp(seq(b2))));
            }
            t2
        },
        None => {
            proof {
                lemma_join2_order(ap, b2, _me2);
            }
            let t2 = join2_b(ap, b2, Tracked(bud));
            proof {
                lemma_mp_cat(seq(ap), seq(b2));
                assert(zs(z) + mp(seq(b2)) =~= mp(seq(b2)));
                assert(mp(seq(t2)) =~= mp(seq(a)) + mp(ps0) + (zs(z) + mp(seq(b2))));
            }
            t2
        },
    }
}

/// `rebuild` on the budget.
pub(super) fn rebuild_b(
    mv: &CapVec<(u64, CapVec<u8>)>,
    a: Tree<CapVec<u8>>,
    z: Option<(u64, CapVec<u8>)>,
    b2: Tree<CapVec<u8>>,
    data: &[u8],
    lo: u64,
    off: u64,
    s0: u64,
    me2: u64,
    _hh: Ghost<nat>,
    _f: Ghost<Seq<(nat, Seq<u8>)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Tree<CapVec<u8>>, Ghost<Seq<(nat, Seq<u8>)>>))
    requires
        mv.wf(),
        cwf(mv@),
        cwf(seq(a)),
        zwf(z),
        cwf(seq(b2)),
        ok(_f@),
        opened(
            _f@,
            mp(seq(a)),
            mp(mv@),
            zs(z) + mp(seq(b2)),
            s0 as nat,
            me2 as nat,
            (if lo >= off { lo } else { off }) as nat,
            (off + data@.len()) as nat,
        ),
        off + data@.len() <= VARINT_MAX,
        data@.len() <= isize::MAX,
        s0 <= (if lo >= off { lo } else { off }) < me2 <= VARINT_MAX,
        crate::avl::wf(a),
        keys_lt(a, s0),
        ht(a) <= _hh@,
        crate::avl::wf(b2),
        ht(b2) <= _hh@,
        z is Some ==> (z->0).0 == me2 && keys_gt(b2, me2),
        z is None ==> keys_ge(b2, me2),
        seq(a).len() + seq(b2).len() <= _f@.len() <= VARINT_MAX,
        old(bud).n() >= 26 * (_hh@ + 1) + 3 * (me2 - s0) + 140,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 104 * npc(me2 - s0) + (me2 - s0) + 64,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(r.0)),
        ({
            let (fa, p, rest) = (mp(seq(a)), r.1@, zs(z) + mp(seq(b2)));
            &&& crate::avl::wf(r.0)
            &&& mp(seq(r.0)) == fa + p + rest
            &&& ok(fa + p + rest)
            &&& vw(fa + p + rest) == put(vw(_f@), lo as nat, off as nat, data@)
            &&& pos(fa + p + rest).len() == sum_len(fa + p + rest)
            &&& hi_of(fa + p + rest) == (if rest.len() == 0 { me2 as nat } else { hi_of(_f@) })
        }),
        2 * (me2 - s0) + 14 <= old(bud).n() - final(bud).n() <= 26 * (_hh@ + 1) + 3 * (me2 - s0) + 140,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost f = _f@;
    let ghost fa = mp(seq(a));
    let ghost cl = mp(mv@);
    let ghost rest = zs(z) + mp(seq(b2));
    tick(Tracked(bud), 1);
    let s = if lo >= off {
        lo
    } else {
        off
    };
    let e = off + data.len() as u64;
    proof {
        lemma2_to64_rest();
        lemma_opened(f, fa, cl, rest, s0 as nat, me2 as nat, s as nat, e as nat);
        assert(CAP == 256 && K == 128);
        assert(npc(me2 - s0) * 256 <= (me2 - s0) + 255) by (nonlinear_arith);
    }
    let ps = fill_all_b(mv, data, off, s0, me2, s, e, Tracked(bud));
    let ghost p = mp(ps@);
    proof {
        lemma_pcs_done(p, s0 as nat, me2 as nat, cl, data@, off as nat);
    }
    let t2 = close_up_b(a, ps, z, b2, s0, me2, _hh, Tracked(bud));
    proof {
        lemma_merge_ok(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_view(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_len(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
        lemma_merge_hi(f, fa, cl, rest, p, s0 as nat, me2 as nat, lo as nat, off as nat, data@);
    }
    (t2, Ghost(p))
}

/// `merge` on the budget.
pub(super) fn merge_b(
    t: Tree<CapVec<u8>>,
    hi0: u64,
    lo: u64,
    off: u64,
    data: &[u8],
    s: u64,
    e: u64,
    _f: Ghost<Seq<(nat, Seq<u8>)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Tree<CapVec<u8>>, u64))
    requires
        cwf(seq(t)),
        crate::avl::wf(t),
        ok(_f@),
        _f@ == mp(seq(t)),
        _f@.len() <= VARINT_MAX,
        hi0 == hi_of(_f@),
        s == (if lo >= off { lo } else { off }),
        e == off + data@.len(),
        data@.len() <= isize::MAX,
        s < e <= VARINT_MAX,
        old(bud).n() >= 108 * (ht(t) + 1) + 9 * data@.len() + 1691,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(r.0)),
        crate::avl::wf(r.0),
        ok(mp(seq(r.0))),
        vw(mp(seq(r.0))) == put(vw(_f@), lo as nat, off as nat, data@),
        pos(mp(seq(r.0))).len() == sum_len(mp(seq(r.0))),
        r.1 == hi_of(mp(seq(r.0))),
        old(bud).n() - final(bud).n() <= 108 * (ht(t) + 1) + 9 * data@.len() + 1691,
{
    proof {
        lemma_ask_sizes();
    }
    let ghost f = _f@;
    let ghost h = ht(t);
    tick(Tracked(bud), 1);
    let ((a, mv, z, b2), (s0, me2)) = open_up_b(t, s, e, Ghost(f), Tracked(bud));
    let ghost rest = zs(z) + mp(seq(b2));
    proof {
        assert(npc(me2 - s0) * 256 <= (me2 - s0) + 255) by (nonlinear_arith);
        assert(K == 128);
    }
    let hi = if z.is_none() && b2.is_none() {
        me2
    } else {
        hi0
    };
    proof {
        assert(rest.len() == 0 <==> z.is_none() && b2.is_none()) by {
            if b2.is_some() {
                lemma_seq_node(b2);
            }
        }
    }
    let (t2, Ghost(_p)) = rebuild_b(&mv, a, z, b2, data, lo, off, s0, me2, Ghost(h), Ghost(f), Tracked(bud));
    // `mv` (M's drained chunks) drops at the end of this fn: its slots visited and its buffer freed (`cap() + 1`, ruling
    // 13), and each chunk left in it freed. Every node of M was freed, and charged, by `drain_cap_b`.
    // `cap() <= mv.len() + 2` (`open_up_b`), and the exec side has no `cap()`: charge that bound.
    tick(Tracked(bud), 2 * mv.len() as u64 + 3);
    (t2, hi)
}

impl Frags {
    /// `merge_w` on the budget.
    pub(super) fn merge_w_b(&mut self, _lo: u64, off: u64, data: &[u8], s: u64, e: u64, nh: u64, nc: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            s == (if _lo >= off { _lo } else { off }),
            e == off + data@.len(),
            data@.len() <= isize::MAX,
            s < e <= VARINT_MAX,
            nh == put(old(self).view(), _lo as nat, off as nat, data@).dom().len(),
            nc == runs(put(old(self).view(), _lo as nat, off as nat, data@).dom()),
            old(bud).n() >= 108 * (ht(old(self).t) + 1) + 9 * data@.len() + 1692,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            final(self).view() == put(old(self).view(), _lo as nat, off as nat, data@),
            final(self).held == nh,
            final(self).count == nc,
            old(bud).n() - final(bud).n() <= 108 * (ht(old(self).t) + 1) + 9 * data@.len() + 1692,
    {
        proof {
            lemma_ask_sizes();
        }
        let ghost f = self.fs();
        let ghost h = ht(self.t);
        let ghost pv = put(self.view(), _lo as nat, off as nat, data@);
        tick(Tracked(bud), 1);
        proof {
            self.lemma_size();
            lemma2_to64_rest();
        }
        let t = self.t.take();
        let (t2, hi) = merge_b(t, self.hi, _lo, off, data, s, e, Ghost(f), Tracked(bud));
        self.t = t2;
        self.held = nh;
        self.count = nc;
        self.hi = hi;
        proof {
            self.lemma_merged(mp(seq(t2)), pv);
        }
    }

    /// `insert_w` on the budget. The requires states the additive bound; the ensures keeps both of the old ones.
    pub(super) fn insert_w_b(&mut self, lo: u64, off: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
            old(bud).n() >= 112 * (ht(old(self).t) + 1) + 11 * data@.len() + 1699,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            final(self).view() == put(old(self).view(), lo as nat, off as nat, data@),
            final(self).held_spec() == put(old(self).view(), lo as nat, off as nat, data@).dom().len(),
            final(self).count_spec() == runs(put(old(self).view(), lo as nat, off as nat, data@).dom()),
            (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + data@.len() ==> #[trigger]
                old(self).view().contains_key(k)) ==> *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_ins1() * (ht(old(self).t) + 1) * (data@.len() / (K as nat) + 4) + c_ins2() * (data@.len() + 4 * K),
            old(bud).n() - final(bud).n() <= 112 * (ht(old(self).t) + 1) + 11 * data@.len() + 1699,
    {
        proof {
            lemma_ask_sizes();
        }
        let ghost h = ht(self.t);
        proof {
            lemma_put_same(self.view(), lo as nat, off as nat, data@);
            lemma_ins_cost(h, data@.len(), 0, 0, 0);
        }
        tick(Tracked(bud), 1);
        let s = if lo >= off {
            lo
        } else {
            off
        };
        let e = off + data.len() as u64;
        // The frame is a slice in memory, so its length is at most `isize::MAX` on any width: what the chunk list and the
        // pieces below are sized from fits a `usize`.
        vstd::layout::layout_for_val_is_valid::<[u8]>(Tracked(data));
        proof {
            broadcast use {vstd::layout::layout_of_slices, vstd::layout::layout_of_primitives};
            assert(vstd::layout::size_of::<u8>() == 1);
        }
        if s >= e {
            proof {
                assert(put(self.view(), lo as nat, off as nat, data@) =~= self.view());
            }
            return ;
        }
        let ghost ml = self.m_len(lo, off, data@);
        proof {
            self.lemma_m_le(lo, off, data@);
            lemma_ins_cost(h, data@.len(), ml, 2 * (2 * (h + 1) + ml + 2), 0);
        }
        let (nh, nc) = self.after_insert_w_b(lo, off, data, Tracked(bud));
        if nh == self.held {
            return ;
        }
        proof {
            lemma_ins_cost(h, data@.len(), ml, 2 * (2 * (h + 1) + ml + 2), 108 * (h + 1) + 9 * data@.len() + 1692);
        }
        self.merge_w_b(lo, off, data, s, e, nh, nc, Tracked(bud));
    }

    /// `insert_c` on the budget.
    pub fn insert_c_b(&mut self, lo: u64, off: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
            old(bud).n() >= 11 * data@.len() + 15923,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            final(self).view() == put(old(self).view(), lo as nat, off as nat, data@),
            final(self).held_spec() == put(old(self).view(), lo as nat, off as nat, data@).dom().len(),
            final(self).count_spec() == runs(put(old(self).view(), lo as nat, off as nat, data@).dom()),
            (forall|k: nat| (if lo >= off { lo } else { off }) <= k < off + data@.len() ==> #[trigger]
                old(self).view().contains_key(k)) ==> *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= 11 * data@.len() + 15923,
    {
        proof {
            lemma_ask_sizes();
        }
        proof {
            lemma_ht_le(self.t);
        }
        self.insert_w_b(lo, off, data, Tracked(bud));
    }
}


} // verus!
