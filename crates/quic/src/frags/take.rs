#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use vstd::prelude::*;

verus! {

broadcast use vstd::set_lib::range_set_properties;

/// The length of `t`'s first chunk if it starts at `r`, every key being at least `r`.
pub(super) fn front_at(t: &Tree<CapVec<u8>>, r: u64) -> (res: (Option<usize>, Ghost<nat>))
    requires
        crate::avl::wf(*t),
        keys_ge(*t, r),
    ensures
        res.0 is Some <==> seq(*t).len() > 0 && seq(*t)[0].0 == r,
        res.0 is Some ==> res.0->0 == seq(*t)[0].1@.len(),
        res.0 is None ==> keys_gt(*t, r),
        res.1@ <= ht(*t) + 1,
        2 * res.1@ > ht(*t),
{
    let (g, Ghost(c)) = get_le(t, r);
    match g {
        Some((_k, v)) => {
            proof {
                let i = choose|i: int| #[trigger] last_le(seq(*t), r, i, _k, *v);
                lemma_wf_sorted(*t);
                assert(seq(*t)[0].0 >= r);
                if i > 0 {
                    assert(seq(*t)[0].0 < seq(*t)[i].0);
                }
            }
            (Some(v.len()), Ghost(c))
        },
        None => {
            proof {
                if seq(*t).len() > 0 {
                    assert(seq(*t)[0].0 > r);
                }
            }
            (None, Ghost(c))
        },
    }
}

/// Removing a run `[end, r)` that starts `p` removes one run and `r - end` positions.
pub(super) proof fn lemma_runs_front(p: Set<nat>, q: Set<nat>, st: nat, r: nat)
    requires
        st < r,
        forall|k: nat| #[trigger] p.contains(k) ==> k >= st,
        forall|k: nat| st <= k < r ==> #[trigger] p.contains(k),
        !p.contains(r),
        forall|k: nat| #[trigger] q.contains(k) <==> p.contains(k) && k > r,
    ensures
        runs(q) + 1 == runs(p),
        q.len() + (r - st) == p.len(),
{
    assert(q =~= p.filter(|k: nat| k > r));
    assert forall|x: nat| #[trigger] starts(p).contains(x) <==> starts(q).insert(st).contains(x) by {
        if x > 0 {
            if x > r {
                assert(p.contains((x - 1) as nat) <==> q.contains((x - 1) as nat));
            }
            if st < x < r {
                assert(p.contains((x - 1) as nat));
            }
        }
    }
    assert(starts(p) =~= starts(q).insert(st));
    assert(!starts(q).contains(st));
    assert(p =~= q + Set::range(st, r));
    assert(q.disjoint(Set::range(st, r)));
    vstd::set_lib::lemma_set_disjoint_lens(q, Set::range(st, r));
}

/// Removing `[st, r)` from the front of a run that goes on at `r` keeps the runs and removes `r - st` positions.
pub(super) proof fn lemma_runs_mid(p: Set<nat>, q: Set<nat>, st: nat, r: nat)
    requires
        st < r,
        forall|k: nat| #[trigger] p.contains(k) ==> k >= st,
        forall|k: nat| st <= k < r ==> #[trigger] p.contains(k),
        p.contains(r),
        forall|k: nat| #[trigger] q.contains(k) <==> p.contains(k) && k >= r,
    ensures
        runs(q) == runs(p),
        q.len() + (r - st) == p.len(),
{
    assert(q =~= p.filter(|k: nat| k >= r));
    assert(starts(q).contains(r));
    assert(st > 0 ==> !p.contains((st - 1) as nat));
    assert(starts(p).contains(st));
    assert forall|x: nat| #[trigger] starts(p).contains(x) <==> starts(q).remove(r).insert(st).contains(x) by {
        if x > 0 {
            if x > r {
                assert(p.contains((x - 1) as nat) <==> q.contains((x - 1) as nat));
            }
            if st < x <= r {
                assert(p.contains((x - 1) as nat));
            }
        }
    }
    assert(starts(p) =~= starts(q).remove(r).insert(st));
    assert(!starts(q).remove(r).contains(st));
    assert(p =~= q + Set::range(st, r));
    assert(q.disjoint(Set::range(st, r)));
    vstd::set_lib::lemma_set_disjoint_lens(q, Set::range(st, r));
}

/// The positions and runs left after taking `[st, r)` from the front of `p` (`q`, the positions at or past `r`).
pub(super) proof fn lemma_tf_post(p: Set<nat>, q: Set<nat>, st: nat, r: nat)
    requires
        st <= r,
        forall|k: nat| #[trigger] p.contains(k) ==> k >= st,
        forall|k: nat| st <= k < r ==> #[trigger] p.contains(k),
        forall|k: nat| #[trigger] q.contains(k) <==> p.contains(k) && k >= r,
    ensures
        q.len() + (r - st) == p.len(),
        runs(q) + (if st < r && !p.contains(r) {
            1nat
        } else {
            0
        }) == runs(p),
{
    if st == r {
        assert(q =~= p);
    } else if p.contains(r) {
        lemma_runs_mid(p, q, st, r);
    } else {
        lemma_runs_front(p, q, st, r);
    }
}

/// Taking chunks `[0, i)`, all ending by `r`, the rest starting at or past `r`: the rest hold the positions at or past
/// `r`, with their bytes.
pub(super) proof fn lemma_take_rest(f: Seq<(nat, Seq<u8>)>, i: int, r: nat)
    requires
        ok(f),
        0 <= i <= f.len(),
        forall|j: int| 0 <= j < i ==> end(#[trigger] f[j]) <= r,
        forall|j: int| i <= j < f.len() ==> #[trigger] f[j].0 >= r,
    ensures
        ok(f.skip(i)),
        forall|k: nat| #[trigger] pos(f.skip(i)).contains(k) <==> pos(f).contains(k) && k >= r,
        forall|k: nat| #[trigger] pos(f.skip(i)).contains(k) ==> vw(f.skip(i))[k] == vw(f)[k],
{
    let g = f.skip(i);
    lemma_ok_sub(f, i, f.len() as int);
    assert(g =~= f.subrange(i, f.len() as int));
    lemma_at_ok(f);
    lemma_at_ok(g);
    assert forall|k: nat| #[trigger] pos(g).contains(k) <==> pos(f).contains(k) && k >= r by {
        if pos(g).contains(k) {
            let j = choose|j: int| inf(g, j, k);
            assert(g[j] == f[i + j]);
            assert(inf(f, i + j, k));
        }
        if pos(f).contains(k) && k >= r {
            let j = choose|j: int| inf(f, j, k);
            assert(j < i ==> end(f[j]) <= r);
            assert(g[j - i] == f[j]);
            assert(inf(g, j - i, k));
        }
    }
    assert forall|k: nat| #[trigger] pos(g).contains(k) implies vw(g)[k] == vw(f)[k] by {
        let j = choose|j: int| inf(g, j, k);
        assert(g[j] == f[i + j]);
        assert(inf(f, i + j, k));
    }
}

/// One step of `take_front_w`: the chunk popped at `r` is `f[i]`, which holds the view's bytes there; the rest
/// start at or past its end.
pub(super) proof fn lemma_take_step(f: Seq<(nat, Seq<u8>)>, i: int, t: Tree<CapVec<u8>>, t2: Tree<CapVec<u8>>, k: u64, v: CapVec<u8>)
    requires
        ok(f),
        0 <= i < f.len(),
        mp(seq(t)) == f.skip(i),
        seq![(k, v)] + seq(t2) == seq(t),
    ensures
        f[i] == (k as nat, v@),
        end(f[i]) <= VARINT_MAX,
        i > 0 && end(f[i - 1]) == k ==> v@.len() >= K,
        mp(seq(t2)) == f.skip(i + 1),
        forall|j: int| 0 <= j < seq(t2).len() ==> #[trigger] seq(t2)[j].0 >= end(f[i]),
        forall|j: int| 0 <= j < v@.len() ==> #[trigger] v@[j] == vw(f)[(k + j) as nat],
        forall|j: int| 0 <= j < v@.len() ==> #[trigger] pos(f).contains((k + j) as nat),
{
    let a = mp(seq![(k, v)]);
    lemma_mp_cat(seq![(k, v)], seq(t2));
    assert(a =~= seq![(k as nat, v@)]);
    assert(mp(seq(t)) == a + mp(seq(t2)));
    assert(a.len() == 1);
    assert(f.skip(i).len() == 1 + mp(seq(t2)).len());
    assert(f.skip(i)[0] == f[i]);
    assert forall|j: int| 0 <= j < mp(seq(t2)).len() implies #[trigger] mp(seq(t2))[j] == f.skip(i + 1)[j] by {
        assert(mp(seq(t2))[j] == (a + mp(seq(t2)))[j + 1]);
        assert(f.skip(i)[j + 1] == f[i + 1 + j]);
    }
    assert(mp(seq(t2)) =~= f.skip(i + 1));
    assert forall|j: int| 0 <= j < seq(t2).len() implies #[trigger] seq(t2)[j].0 >= end(f[i]) by {
        assert(mp(seq(t2))[j] == f[i + 1 + j]);
    }
    if i > 0 {
        if end(f[i - 1]) == k {
            assert(fol(f, i));
        }
    }
    lemma_at_ok(f);
    assert forall|j: int| 0 <= j < v@.len() implies #[trigger] v@[j] == vw(f)[(k + j) as nat] by {
        assert(inf(f, i, (k + j) as nat));
    }
    assert forall|j: int| 0 <= j < v@.len() implies #[trigger] pos(f).contains((k + j) as nat) by {
        assert(inf(f, i, (k + j) as nat));
    }
}

/// The bytes `take_front_w` appends: `vv` continues `o1` with the view's bytes from `r0`.
pub(super) proof fn lemma_take_out(o: Seq<u8>, o1: Seq<u8>, vv: Seq<u8>, f: Seq<(nat, Seq<u8>)>, st: nat, r0: nat)
    requires
        st <= r0,
        o1 == o + Seq::new((r0 - st) as nat, |j: int| vw(f)[(st + j) as nat]),
        forall|j: int| 0 <= j < vv.len() ==> #[trigger] vv[j] == vw(f)[(r0 + j) as nat],
    ensures
        o1 + vv == o + Seq::new((r0 + vv.len() - st) as nat, |j: int| vw(f)[(st + j) as nat]),
{
    let n = (r0 - st) as int;
    assert forall|j: int| 0 <= j < (o1 + vv).len() implies #[trigger] (o1 + vv)[j] == (o + Seq::new(
        (r0 + vv.len() - st) as nat,
        |j: int| vw(f)[(st + j) as nat],
    ))[j] by {
        if j >= o.len() + n {
            assert((o1 + vv)[j] == vv[j - o.len() - n]);
        }
    }
    assert(o1 + vv =~= o + Seq::new((r0 + vv.len() - st) as nat, |j: int| vw(f)[(st + j) as nat]));
}

/// After `take_run`: the store is `f.skip(i)`, the bytes `[st, r)` gone, every key left at or past `r`.
pub(super) proof fn lemma_take_end(f: Seq<(nat, Seq<u8>)>, i: int, st: nat, r: u64, t: Tree<CapVec<u8>>)
    requires
        ok(f),
        0 <= i <= f.len(),
        mp(seq(t)) == f.skip(i),
        keys_ge(t, r),
        i == 0 ==> r == st,
        i > 0 ==> r == end(f[i - 1]),
        forall|k: nat| #[trigger] pos(f).contains(k) ==> k >= st,
    ensures
        ok(f.skip(i)),
        forall|k: nat| #[trigger] pos(f.skip(i)).contains(k) <==> pos(f).contains(k) && k >= r,
        forall|k: nat| #[trigger] pos(f.skip(i)).contains(k) ==> vw(f.skip(i))[k] == vw(f)[k],
        pos(f.skip(i)).len() == sum_len(f.skip(i)),
        f.skip(i).len() > 0 ==> f.skip(i).last() == f.last(),
        keys_gt(t, r) ==> !pos(f).contains(r as nat),
        seq(t).len() > 0 && seq(t)[0].0 == r ==> pos(f).contains(r as nat),
{
    assert forall|j: int| 0 <= j < i implies end(#[trigger] f[j]) <= r by {
        if j < i - 1 {
            assert(end(f[j]) <= f[i - 1].0);
        }
    }
    assert(mp(seq(t)).len() == seq(t).len());
    assert(f.skip(i).len() == f.len() - i);
    assert forall|j: int| i <= j < f.len() implies #[trigger] f[j].0 >= r by {
        assert(f.skip(i)[j - i] == f[j]);
        assert(mp(seq(t))[j - i] == f[j]);
        assert(seq(t)[j - i].0 >= r);
    }
    lemma_take_rest(f, i, r as nat);
    lemma_len(f.skip(i));
    if keys_gt(t, r) && pos(f).contains(r as nat) {
        assert(pos(f.skip(i)).contains(r as nat));
        let j = choose|j: int| inf(f.skip(i), j, r as nat);
        assert(f.skip(i)[j] == mp(seq(t))[j]);
        assert(seq(t)[j].0 > r);
    }
    if seq(t).len() > 0 && seq(t)[0].0 == r {
        assert(f.skip(i)[0] == f[i]);
        assert(mp(seq(t))[0] == f[i]);
        assert(inf(f, i, r as nat));
    }
}

/// `take_front_w`'s loop over the tree `t` of chunks `f`: `pop_min` while the next chunk starts where the bytes taken
/// end and fits in what is left of `max`, appending its bytes to `out`. Returns the rest, the end `r` of the bytes taken,
/// and how many chunks were.
pub(super) fn take_run(t: Tree<CapVec<u8>>, st: u64, max: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>) -> (res: (
    Tree<CapVec<u8>>,
    u64,
    Ghost<int>,
    Ghost<nat>,
))
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        crate::avl::wf(t),
        mp(seq(t)) == _f@,
        st <= VARINT_MAX,
        forall|k: nat| #[trigger] pos(_f@).contains(k) ==> k >= st,
        old(out).wf(),
        old(out)@.len() + max <= old(out).cap(),
    ensures
        cwf(seq(res.0)),
        ({
            let (t2, r, i) = (res.0, res.1, res.2@);
            &&& 0 <= i <= _f@.len()
            &&& crate::avl::wf(t2)
            &&& ht(t2) <= ht(t)
            &&& mp(seq(t2)) == _f@.skip(i)
            &&& st <= r <= VARINT_MAX
            &&& r - st <= max
            &&& i == 0 <==> r == st
            &&& i > 0 ==> r == end(_f@[i - 1])
            &&& keys_ge(t2, r)
            &&& seq(t2).len() > 0 && seq(t2)[0].0 == r ==> seq(t2)[0].1@.len() > max - (r - st)
            &&& forall|k: nat| st <= k < r ==> #[trigger] pos(_f@).contains(k)
            &&& final(out).wf()
            &&& final(out).cap() == old(out).cap()
            &&& final(out)@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f@)[(st + j) as nat])
        }),
        4 * res.2@ + (res.1 - st) + 2 <= res.3@ <= 1 + 8 * (ht(t) + 1) + 9 * (res.1 - st),
{
    let ghost _f = _f@;
    let ghost h = ht(t);
    let ghost mut work: nat = 1;
    proof {
        lemma_ht_le(t);
        lemma_at_ok(_f);
        assert forall|j: int| 0 <= j < _f.len() implies #[trigger] _f[j].0 >= st by {
            assert(inf(_f, j, _f[j].0));
        }
        assert(_f.skip(0) =~= _f);
        assert forall|j: int| 0 <= j < seq(t).len() implies #[trigger] seq(t)[j].0 >= st by {
            assert(_f[j].0 == seq(t)[j].0);
        }
    }
    let mut t = t;
    let mut r = st;
    let ghost mut i: int = 0;
    let (fl, Ghost(c)) = front_at(&t, r);
    let mut go = match fl {
        Some(n) => n as u64 <= max,
        None => false,
    };
    proof {
        work = work + c;
        assert(out@ =~= old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f)[(st + j) as nat]));
    }
    while go
        invariant
            ok(_f),
            _f.len() < pow2(63),
            0 <= i <= _f.len(),
            crate::avl::wf(t),
            cwf(seq(t)),
            mp(seq(t)) == _f.skip(i),
            ht(t) <= h <= 126,
            st <= r <= VARINT_MAX,
            r - st <= max,
            i == 0 <==> r == st,
            i > 0 ==> r == end(_f[i - 1]),
            forall|k: nat| #[trigger] pos(_f).contains(k) ==> k >= st,
            forall|k: nat| st <= k < r ==> #[trigger] pos(_f).contains(k),
            out.wf(),
            out.cap() == old(out).cap(),
            old(out)@.len() + max <= out.cap(),
            out@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f)[(st + j) as nat]),
            keys_ge(t, r),
            go ==> seq(t).len() > 0 && seq(t)[0].0 == r && seq(t)[0].1@.len() <= max - (r - st),
            !go ==> (seq(t).len() > 0 && seq(t)[0].0 == r ==> seq(t)[0].1@.len() > max - (r - st)),
            4 * i + (r - st) + 2 <= work <= 1 + (h + 1) + (if i > 0 { 7 * (h + 1) } else { 0 }) + 9 * (r - st),
        decreases seq(t).len(),
    {
        proof {
            assert(seq(t).len() == mp(seq(t)).len());
            assert(seq(t).len() == _f.len() - i);
        }
        let (t2, _k, v, Ghost(cp)) = pop_min(t);
        proof {
            lemma_cwf_cat(seq![(_k, v)], seq(t2));
            assert(seq![(_k, v)][0] == (_k, v));
            lemma_take_step(_f, i, t, t2, _k, v);
            assert(seq(t)[0] == (_k, v));
        }
        let ghost o1 = out@;
        let ghost vv = v@;
        let n = v.len() as u64;
        let Ghost(cw) = out.push_slice(v.as_slice());
        let ghost r0 = r;
        r = r + n;
        proof {
            lemma_take_out(old(out)@, o1, vv, _f, st as nat, r0 as nat);
            assert forall|kk: nat| st <= kk < r implies #[trigger] pos(_f).contains(kk) by {
                if kk >= r0 {
                    assert(pos(_f).contains((_k + (kk - _k)) as nat));
                }
            }
        }
        let (fl, Ghost(c)) = front_at(&t2, r);
        proof {
            assert(c_pop() == 6);
            assert(c_pop() * (ht(t) + 1) == 6 * (ht(t) + 1));
            assert(cp <= 6 * (h + 1));
            assert(c <= h + 1);
            assert(i > 0 ==> n >= K);
            assert(cp + cw + c + 2 <= 7 * (h + 1) + n + 2);
            assert(i > 0 ==> 7 * (h + 1) + n + 2 <= 9 * n);
        }
        t = t2;
        go = match fl {
            Some(m) => m as u64 <= max - (r - st),
            None => false,
        };
        proof {
            // One for the turn, one for `v`, freed at its end.
            work = work + cp + cw + c + 2;
            i = i + 1;
        }
    }
    (t, r, Ghost(i), Ghost(work))
}

/// The piece cut from chunk `i` at `r2`, then the chunks after `i`.
pub(super) open spec fn cut_rest(f: Seq<(nat, Seq<u8>)>, i: int, r2: nat) -> Seq<(nat, Seq<u8>)> {
    seq![(r2, f[i].1.subrange(r2 - f[i].0, f[i].1.len() as int))] + f.skip(i + 1)
}

/// `lemma_cut`'s order facts: the cut piece and the chunks after it are in order and end where `f` does.
pub(super) proof fn lemma_cut_ok(f: Seq<(nat, Seq<u8>)>, i: int, r2: nat)
    requires
        ok(f),
        0 <= i < f.len(),
        f[i].0 < r2 < end(f[i]),
    ensures
        ok(cut_rest(f, i, r2)),
        end(cut_rest(f, i, r2).last()) == end(f.last()),
{
    let x = (r2, f[i].1.subrange(r2 - f[i].0, f[i].1.len() as int));
    let a = seq![x];
    let b = f.skip(i + 1);
    let e = end(f[i]);
    assert(end(x) == e);
    assert(a[0] == x);
    assert(ok(a));
    lemma_ok_sub(f, i + 1, f.len() as int);
    assert(b =~= f.subrange(i + 1, f.len() as int));
    if b.len() > 0 {
        assert(b[0] == f[i + 1]);
        if e == b[0].0 {
            assert(fol(f, i + 1));
        }
    }
    lemma_ok_cat(a, b);
    assert(cut_rest(f, i, r2) == a + b);
    if b.len() > 0 {
        assert((a + b).last() == b.last());
        assert(b.last() == f.last());
    } else {
        assert((a + b).last() == x);
        assert(f.last() == f[i]);
    }
}

/// `lemma_cut`'s positions: those of `f` at or past `r2`.
pub(super) proof fn lemma_cut_pos(f: Seq<(nat, Seq<u8>)>, i: int, r2: nat)
    requires
        ok(f),
        0 <= i < f.len(),
        f[i].0 < r2 < end(f[i]),
    ensures
        forall|k: nat| #[trigger] pos(cut_rest(f, i, r2)).contains(k) <==> pos(f).contains(k) && k >= r2,
{
    let x = (r2, f[i].1.subrange(r2 - f[i].0, f[i].1.len() as int));
    let a = seq![x];
    let b = f.skip(i + 1);
    let e = end(f[i]);
    assert forall|j: int| 0 <= j < i + 1 implies end(#[trigger] f[j]) <= e by {
        if j < i {
            assert(end(f[j]) <= f[i].0);
        }
    }
    assert forall|j: int| i + 1 <= j < f.len() implies #[trigger] f[j].0 >= e by {}
    lemma_take_rest(f, i + 1, e);
    lemma_pos_cat(a, b);
    assert(cut_rest(f, i, r2) == a + b);
    assert(a[0] == x);
    assert forall|k: nat| #[trigger] pos(a).contains(k) <==> r2 <= k < e by {
        if r2 <= k < e {
            assert(inf(a, 0, k));
        }
    }
    assert forall|k: nat| #[trigger] pos(a + b).contains(k) <==> pos(f).contains(k) && k >= r2 by {
        if r2 <= k < e {
            assert(inf(f, i, k));
        }
        if pos(f).contains(k) && k >= r2 && k < e {
            let j = choose|j: int| inf(f, j, k);
            if j < i {
                assert(end(f[j]) <= f[i].0);
            }
            if j > i {
                assert(e <= f[j].0);
            }
        }
    }
}

/// `lemma_cut`'s bytes: those of `f`.
pub(super) proof fn lemma_cut_vw(f: Seq<(nat, Seq<u8>)>, i: int, r2: nat)
    requires
        ok(f),
        0 <= i < f.len(),
        f[i].0 < r2 < end(f[i]),
        ok(cut_rest(f, i, r2)),
    ensures
        forall|k: nat| #[trigger] pos(cut_rest(f, i, r2)).contains(k) ==> vw(cut_rest(f, i, r2))[k] == vw(f)[k],
{
    let x = (r2, f[i].1.subrange(r2 - f[i].0, f[i].1.len() as int));
    let b = f.skip(i + 1);
    let g = cut_rest(f, i, r2);
    let e = end(f[i]);
    assert(g[0] == x);
    lemma_at_ok(f);
    lemma_at_ok(g);
    assert forall|k: nat| #[trigger] pos(g).contains(k) implies vw(g)[k] == vw(f)[k] by {
        let j = choose|j: int| inf(g, j, k);
        if j == 0 {
            assert(inf(f, i, k));
        } else {
            assert(g[j] == b[j - 1]);
            assert(b[j - 1] == f[i + j]);
            assert(inf(f, i + j, k));
        }
    }
}

/// Cutting chunk `i` of `f` at `r2` inside it: the piece from `r2` and the chunks after `i` hold the positions of `f`
/// at or past `r2`, with their bytes, in order, and end where `f` does.
pub(super) proof fn lemma_cut(f: Seq<(nat, Seq<u8>)>, i: int, r2: nat)
    requires
        ok(f),
        0 <= i < f.len(),
        f[i].0 < r2 < end(f[i]),
    ensures
        ok(cut_rest(f, i, r2)),
        forall|k: nat| #[trigger] pos(cut_rest(f, i, r2)).contains(k) <==> pos(f).contains(k) && k >= r2,
        forall|k: nat| #[trigger] pos(cut_rest(f, i, r2)).contains(k) ==> vw(cut_rest(f, i, r2))[k] == vw(f)[k],
        pos(cut_rest(f, i, r2)).len() == sum_len(cut_rest(f, i, r2)),
        end(cut_rest(f, i, r2).last()) == end(f.last()),
{
    lemma_cut_ok(f, i, r2);
    lemma_cut_pos(f, i, r2);
    lemma_cut_vw(f, i, r2);
    lemma_len(cut_rest(f, i, r2));
}

/// `take_front_w`'s cut: `out` gains the cut chunk's first `rem` bytes, which with `[st, r)` are held, and `r + rem`
/// is held too.
pub(super) proof fn lemma_tf_cut(f: Seq<(nat, Seq<u8>)>, i: int, st: nat, r: nat, rem: nat, o: Seq<u8>, o1: Seq<u8>)
    requires
        ok(f),
        0 <= i < f.len(),
        f[i].0 == r,
        st <= r,
        0 < rem < f[i].1.len(),
        forall|k: nat| st <= k < r ==> #[trigger] pos(f).contains(k),
        o1 == o + Seq::new((r - st) as nat, |j: int| vw(f)[(st + j) as nat]),
    ensures
        o1 + f[i].1.subrange(0, rem as int) == o + Seq::new((r + rem - st) as nat, |j: int| vw(f)[(st + j) as nat]),
        forall|k: nat| st <= k < r + rem ==> #[trigger] pos(f).contains(k),
        pos(f).contains(r + rem),
{
    lemma_at_ok(f);
    let vv = f[i].1.subrange(0, rem as int);
    assert forall|j: int| 0 <= j < vv.len() implies #[trigger] vv[j] == vw(f)[(r + j) as nat] by {
        assert(inf(f, i, (r + j) as nat));
    }
    lemma_take_out(o, o1, vv, f, st, r);
    assert forall|k: nat| st <= k < r + rem implies #[trigger] pos(f).contains(k) by {
        if k >= r {
            assert(inf(f, i, k));
        }
    }
    assert(inf(f, i, r + rem));
}

/// Moves the first `rem` bytes of `t`'s first chunk (`f[i]`, which holds more) into `out`; the rest of it goes back
/// under its new start in a fresh piece of exactly its length (its slots zero-filled when made, ruling R8), a run head.
pub(super) fn cut_front(t: Tree<CapVec<u8>>, rem: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>, _i: Ghost<int>) -> (res: (
    Tree<CapVec<u8>>,
    Ghost<nat>,
))
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        0 <= _i@ < _f@.len(),
        crate::avl::wf(t),
        mp(seq(t)) == _f@.skip(_i@),
        0 < rem < _f@[_i@].1.len(),
        old(out).wf(),
        old(out)@.len() + rem <= old(out).cap(),
    ensures
        cwf(seq(res.0)),
        crate::avl::wf(res.0),
        mp(seq(res.0)) == cut_rest(_f@, _i@, (_f@[_i@].0 + rem) as nat),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + _f@[_i@].1.subrange(0, rem as int),
        res.1@ <= 12 * (ht(t) + 1) + 2 * CAP + 3,
{
    let ghost f = _f@;
    let ghost i = _i@;
    let ghost mut work: nat = 1;
    proof {
        assert(seq(t).len() == mp(seq(t)).len());
        assert(seq(t).len() == f.len() - i);
    }
    let (t3, k, v, Ghost(cp)) = pop_min(t);
    proof {
        lemma_take_step(f, i, t, t3, k, v);
        lemma_cwf_cat(seq![(k, v)], seq(t3));
        assert(seq![(k, v)][0] == (k, v));
        assert(c_pop() == 6);
    }
    let n = v.len();
    let ru = rem as usize;
    let Ghost(c3) = out.push_slice(vstd::slice::slice_subrange(v.as_slice(), 0, ru));
    let mut w: CapVec<u8> = CapVec::new(n - ru);
    let Ghost(c4) = w.push_slice(vstd::slice::slice_subrange(v.as_slice(), ru, n));
    let r2 = k + rem;
    proof {
        assert(w@ =~= f[i].1.subrange(rem as int, f[i].1.len() as int));
        assert forall|j: int| 0 <= j < seq(t3).len() implies #[trigger] seq(t3)[j].0 > r2 by {}
        assert(seq::<CapVec<u8>>(None).len() == 0);
    }
    let ghost wv = w@;
    let (t4, Ghost(cj)) = join(None, r2, w, t3);
    proof {
        assert(seq(t4) =~= seq![(r2, w)] + seq(t3)) by {
            assert(seq::<CapVec<u8>>(None) =~= Seq::<(u64, CapVec<u8>)>::empty());
        }
        lemma_mp_cat(seq![(r2, w)], seq(t3));
        assert(mp(seq![(r2, w)]) =~= seq![(r2 as nat, wv)]);
        assert(mp(seq(t4)) =~= cut_rest(f, i, r2 as nat));
        lemma_cwf_cat(seq![(r2, w)], seq(t3));
        assert(c_join() == 6);
        assert(cj <= 6 * (ht(t3) + 1));
        work = work + cp + c3 + 1 + c4 + cj + 1 + (n - ru) as nat;
    }
    (t4, Ghost(work))
}

/// `take_front_w`'s cost in the brief's form, from its parts: `take_run`'s, a lookup, and at most one cut.
pub(super) proof fn lemma_tf_cost(h: nat, max: nat, c: nat, c2: nat, work: nat, d: nat)
    requires
        d <= max,
        c <= 1 + 8 * (h + 1) + 9 * d,
        c2 <= h + 1,
        work <= 1 + c + c2 + 12 * (h + 1) + 2 * CAP + 3,
    ensures
        work <= c_tf1() * (h + 1) * ((max as nat) / (K as nat) + 3) + c_tf2() * (max + CAP),
{
    assert((h + 1) * ((max as nat) / (K as nat) + 3) >= 3 * (h + 1)) by (nonlinear_arith);
    assert(8 * (h + 1) * ((max as nat) / (K as nat) + 3) == 8 * ((h + 1) * ((max as nat) / (K as nat) + 3))) by (nonlinear_arith);
}

/// `take_front_w` on the tree `t` of chunks `f`: the run's chunks that fit whole (`take_run`), then, if the limit falls
/// inside a chunk, its first bytes (`cut_front`). Returns the rest, the end `r` of the bytes taken, and whether `r` is
/// held.
pub(super) fn take_tree(t: Tree<CapVec<u8>>, st: u64, max: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>) -> (res: (
    Tree<CapVec<u8>>,
    u64,
    bool,
    Ghost<nat>,
))
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        crate::avl::wf(t),
        mp(seq(t)) == _f@,
        st <= VARINT_MAX,
        forall|k: nat| #[trigger] pos(_f@).contains(k) ==> k >= st,
        old(out).wf(),
        old(out)@.len() + max <= old(out).cap(),
    ensures
        cwf(seq(res.0)),
        ({
            let (f, g, r) = (_f@, mp(seq(res.0)), res.1 as nat);
            &&& crate::avl::wf(res.0)
            &&& ok(g)
            &&& st <= r <= st + max
            &&& forall|k: nat| st <= k < r ==> #[trigger] pos(f).contains(k)
            &&& res.2 <==> pos(f).contains(r)
            &&& r < st + max ==> !res.2
            &&& forall|k: nat| #[trigger] pos(g).contains(k) <==> pos(f).contains(k) && k >= r
            &&& forall|k: nat| #[trigger] pos(g).contains(k) ==> vw(g)[k] == vw(f)[k]
            &&& pos(g).len() == sum_len(g)
            &&& g.len() > 0 ==> end(g.last()) == end(f.last())
            &&& final(out).wf()
            &&& final(out).cap() == old(out).cap()
            &&& final(out)@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(f)[(st + j) as nat])
        }),
        res.3@ <= c_tf1() * (ht(t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
{
    let ghost f = _f@;
    let ghost h = ht(t);
    let ghost mut work: nat = 1;
    let (t2, r, Ghost(i), Ghost(c)) = take_run(t, st, max, out, Ghost(f));
    proof {
        lemma_take_end(f, i, st as nat, r, t2);
        work = work + c;
    }
    let (fl, Ghost(c2)) = front_at(&t2, r);
    proof {
        work = work + c2;
    }
    let mut t = t2;
    let mut r = r;
    let mut held_at_end = fl.is_some();
    if fl.is_some() && r - st < max {
        let ghost o1 = out@;
        let rem = max - (r - st);
        proof {
            assert(f.skip(i)[0] == f[i]);
            assert(mp(seq(t))[0] == f[i]);
        }
        let (t4, Ghost(c3)) = cut_front(t, rem, out, Ghost(f), Ghost(i));
        proof {
            work = work + c3;
            lemma_cut(f, i, (r + rem) as nat);
            lemma_tf_cut(f, i, st as nat, r as nat, rem as nat, old(out)@, o1);
        }
        t = t4;
        r = r + rem;
        held_at_end = true;
    }
    proof {
        lemma_tf_cost(h, max as nat, c, c2, work, (r - st) as nat);
    }
    (t, r, held_at_end, Ghost(work))
}

impl Frags {
    /// `take_front_w`'s store `b` after taking `[st, r)` from `a`: its chunks `g` hold `a`'s positions at or past `r`.
    pub(super) proof fn lemma_tf_frags(a: Frags, b: Frags, g: Seq<(nat, Seq<u8>)>, st: nat, r: nat)
        requires
            a.wf(),
            crate::avl::wf(b.t),
            cwf(seq(b.t)),
            mp(seq(b.t)) == g,
            ok(g),
            st <= r,
            forall|k: nat| #[trigger] pos(a.fs()).contains(k) ==> k >= st,
            forall|k: nat| st <= k < r ==> #[trigger] pos(a.fs()).contains(k),
            forall|k: nat| #[trigger] pos(g).contains(k) <==> pos(a.fs()).contains(k) && k >= r,
            forall|k: nat| #[trigger] pos(g).contains(k) ==> vw(g)[k] == vw(a.fs())[k],
            pos(g).len() == sum_len(g),
            g.len() > 0 ==> end(g.last()) == end(a.fs().last()),
            b.held == a.held - (r - st),
            b.count == a.count - (if st < r && !pos(a.fs()).contains(r) {
                1nat
            } else {
                0
            }),
            b.hi == (if g.len() == 0 {
                0
            } else {
                a.hi
            }),
        ensures
            b.wf(),
            forall|k: nat| #[trigger] b.view().contains_key(k) <==> a.view().contains_key(k) && k >= r,
            forall|k: nat| #[trigger] b.view().contains_key(k) ==> b.view()[k] == a.view()[k],
    {
        let f = a.fs();
        assert(a.view().dom() =~= pos(f));
        assert(b.view().dom() =~= pos(g));
        lemma_tf_post(pos(f), pos(g), st, r);
        if g.len() > 0 {
            assert(f.len() > 0) by {
                lemma_pos_last(g);
                assert(pos(f).contains((end(g.last()) - 1) as nat));
            }
        }
    }
}

impl Frags {
    /// `take_front`, and its cost: the run's chunks that fit whole, then, if the limit falls inside a chunk, that
    /// chunk's first bytes, its rest put back as a fresh piece.
    pub(super) fn take_front_w(&mut self, st: u64, max: u64, out: &mut CapVec<u8>) -> (r: (u64, Ghost<nat>))
        requires
            old(self).wf(),
            st <= VARINT_MAX,
            forall|k: nat| #[trigger] old(self).view().contains_key(k) ==> k >= st,
            old(out).wf(),
            old(out)@.len() + max <= old(out).cap(),
        ensures
            final(self).wf(),
            st <= r.0 <= st + max,
            forall|k: nat| st <= k < r.0 ==> #[trigger] old(self).view().contains_key(k),
            r.0 < st + max ==> !old(self).view().contains_key(r.0 as nat),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + Seq::new((r.0 - st) as nat, |i: int| old(self).view()[(st + i) as nat]),
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) <==> old(self).view().contains_key(k) && k >= r.0,
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) ==> final(self).view()[k] == old(self).view()[k],
            r.1@ <= c_tf1() * (ht(old(self).t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
    {
        let ghost f = self.fs();
        let ghost a = *self;
        proof {
            self.lemma_size();
            lemma_ht_le(self.t);
            assert(self.view().dom() =~= pos(f));
        }
        let t = self.t.take();
        let (t2, r, held_at_end, Ghost(c)) = take_tree(t, st, max, out, Ghost(f));
        proof {
            lemma_tf_post(pos(f), pos(mp(seq(t2))), st as nat, r as nat);
        }
        self.t = t2;
        self.held = self.held - (r - st);
        if r > st && !held_at_end {
            self.count = self.count - 1;
        }
        if self.t.is_none() {
            self.hi = 0;
        }
        proof {
            Frags::lemma_tf_frags(a, *self, mp(seq(t2)), st as nat, r as nat);
        }
        (r, Ghost(c))
    }

    /// `take_front` with its cost, in the bytes it may take: `take_front_w`'s bound at the tree's height cap (126).
    pub fn take_front_c(&mut self, st: u64, max: u64, out: &mut CapVec<u8>) -> (r: (u64, Ghost<nat>))
        requires
            old(self).wf(),
            st <= VARINT_MAX,
            forall|k: nat| #[trigger] old(self).view().contains_key(k) ==> k >= st,
            old(out).wf(),
            old(out)@.len() + max <= old(out).cap(),
        ensures
            final(self).wf(),
            st <= r.0 <= st + max,
            forall|k: nat| st <= k < r.0 ==> #[trigger] old(self).view().contains_key(k),
            r.0 < st + max ==> !old(self).view().contains_key(r.0 as nat),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + Seq::new((r.0 - st) as nat, |i: int| old(self).view()[(st + i) as nat]),
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) <==> old(self).view().contains_key(k) && k >= r.0,
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) ==> final(self).view()[k] == old(self).view()[k],
            r.1@ <= 18 * max + 5608,
    {
        proof {
            lemma_ht_le(self.t);
        }
        let ghost h = ht(self.t);
        let (r, Ghost(c)) = self.take_front_w(st, max, out);
        proof {
            let q = max / K;
            assert(c_tf1() == 8 && c_tf2() == 10 && K == 128 && CAP == 256);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(max as int, 128);
            assert(q * 128 <= max);
            assert(8 * (h + 1) * (q + 3) <= 1016 * (q + 3)) by (nonlinear_arith)
                requires
                    h + 1 <= 127,
            ;
            assert(c <= 8 * (h + 1) * (q + 3) + 10 * (max + 256));
        }
        (r, Ghost(c))
    }

    /// Appends at most `max` bytes of the run from `st` to `out` and removes them; returns the end of the bytes taken
    /// (`st` itself if no chunk starts there). If the limit falls inside a chunk, the rest of that chunk stays, as a
    /// fresh piece under its new start.
    pub fn take_front(&mut self, st: u64, max: u64, out: &mut CapVec<u8>) -> (r: u64)
        requires
            old(self).wf(),
            st <= VARINT_MAX,
            forall|k: nat| #[trigger] old(self).view().contains_key(k) ==> k >= st,
            old(out).wf(),
            old(out)@.len() + max <= old(out).cap(),
        ensures
            final(self).wf(),
            st <= r <= st + max,
            forall|k: nat| st <= k < r ==> #[trigger] old(self).view().contains_key(k),
            r < st + max ==> !old(self).view().contains_key(r as nat),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + Seq::new((r - st) as nat, |i: int| old(self).view()[(st + i) as nat]),
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) <==> old(self).view().contains_key(k) && k >= r,
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) ==> final(self).view()[k] == old(self).view()[k],
    {
        let (r, Ghost(c)) = self.take_front_w(st, max, out);
        proof {
            assert(c <= c_tf1() * (ht(old(self).t) + 1) * (max / K + 3) + c_tf2() * (max + CAP));
        }
        r
    }
}

// ---- The budget forms (FD-7 T17, L-QB): twins of the cost carriers above, ticking a `Budget` in place of the `Ghost<nat>`.

/// `front_at` on the budget.
pub(super) fn front_at_b(t: &Tree<CapVec<u8>>, r: u64, Tracked(bud): Tracked<&mut Budget>) -> (res: Option<usize>)
    requires
        crate::avl::wf(*t),
        keys_ge(*t, r),
        old(bud).n() >= ht(*t) + 1,
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        res is Some <==> seq(*t).len() > 0 && seq(*t)[0].0 == r,
        res is Some ==> res->0 == seq(*t)[0].1@.len(),
        res is None ==> keys_gt(*t, r),
        old(bud).n() - final(bud).n() <= ht(*t) + 1,
        2 * (old(bud).n() - final(bud).n()) > ht(*t),
{
    proof {
        lemma_ask_sizes();
    }
    proof {
        assert(c_get() == 1);
    }
    let g = get_le_b(t, r, Tracked(bud));
    match g {
        Some((_k, v)) => {
            proof {
                let i = choose|i: int| #[trigger] last_le(seq(*t), r, i, _k, *v);
                lemma_wf_sorted(*t);
                assert(seq(*t)[0].0 >= r);
                if i > 0 {
                    assert(seq(*t)[0].0 < seq(*t)[i].0);
                }
            }
            Some(v.len())
        },
        None => {
            proof {
                if seq(*t).len() > 0 {
                    assert(seq(*t)[0].0 > r);
                }
            }
            None
        },
    }
}

/// `take_run` on the budget. Its cost reads the end it reaches, so the requires states it at `max`, which that end
/// never passes (`r - st <= max`).
pub(super) fn take_run_b(t: Tree<CapVec<u8>>, st: u64, max: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>, Tracked(bud): Tracked<&mut Budget>) -> (res: (
    Tree<CapVec<u8>>,
    u64,
    Ghost<int>,
))
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        crate::avl::wf(t),
        mp(seq(t)) == _f@,
        st <= VARINT_MAX,
        forall|k: nat| #[trigger] pos(_f@).contains(k) ==> k >= st,
        old(out).wf(),
        old(out)@.len() + max <= old(out).cap(),
        old(bud).n() >= 1 + 8 * (ht(t) + 1) + 9 * max,
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(res.0)),
        ({
            let (t2, r, i) = (res.0, res.1, res.2@);
            &&& 0 <= i <= _f@.len()
            &&& crate::avl::wf(t2)
            &&& ht(t2) <= ht(t)
            &&& mp(seq(t2)) == _f@.skip(i)
            &&& st <= r <= VARINT_MAX
            &&& r - st <= max
            &&& i == 0 <==> r == st
            &&& i > 0 ==> r == end(_f@[i - 1])
            &&& keys_ge(t2, r)
            &&& seq(t2).len() > 0 && seq(t2)[0].0 == r ==> seq(t2)[0].1@.len() > max - (r - st)
            &&& forall|k: nat| st <= k < r ==> #[trigger] pos(_f@).contains(k)
            &&& final(out).wf()
            &&& final(out).cap() == old(out).cap()
            &&& final(out)@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f@)[(st + j) as nat])
        }),
        4 * res.2@ + (res.1 - st) + 2 <= old(bud).n() - final(bud).n() <= 1 + 8 * (ht(t) + 1) + 9 * (res.1 - st),
{
    proof {
        lemma_ask_sizes();
    }
    let ghost _f = _f@;
    let ghost h = ht(t);
    tick(Tracked(bud), 1);
    proof {
        lemma_ht_le(t);
        lemma_at_ok(_f);
        assert forall|j: int| 0 <= j < _f.len() implies #[trigger] _f[j].0 >= st by {
            assert(inf(_f, j, _f[j].0));
        }
        assert(_f.skip(0) =~= _f);
        assert forall|j: int| 0 <= j < seq(t).len() implies #[trigger] seq(t)[j].0 >= st by {
            assert(_f[j].0 == seq(t)[j].0);
        }
    }
    let mut t = t;
    let mut r = st;
    let ghost mut i: int = 0;
    let fl = front_at_b(&t, r, Tracked(bud));
    let mut go = match fl {
        Some(n) => n as u64 <= max,
        None => false,
    };
    proof {
        assert(out@ =~= old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f)[(st + j) as nat]));
    }
    while go
        invariant
            bud.asked() <= old(bud).asked(),
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            ok(_f),
            _f.len() < pow2(63),
            0 <= i <= _f.len(),
            crate::avl::wf(t),
            cwf(seq(t)),
            mp(seq(t)) == _f.skip(i),
            ht(t) <= h <= 126,
            st <= r <= VARINT_MAX,
            r - st <= max,
            i == 0 <==> r == st,
            i > 0 ==> r == end(_f[i - 1]),
            forall|k: nat| #[trigger] pos(_f).contains(k) ==> k >= st,
            forall|k: nat| st <= k < r ==> #[trigger] pos(_f).contains(k),
            out.wf(),
            out.cap() == old(out).cap(),
            old(out)@.len() + max <= out.cap(),
            out@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(_f)[(st + j) as nat]),
            keys_ge(t, r),
            go ==> seq(t).len() > 0 && seq(t)[0].0 == r && seq(t)[0].1@.len() <= max - (r - st),
            !go ==> (seq(t).len() > 0 && seq(t)[0].0 == r ==> seq(t)[0].1@.len() > max - (r - st)),
            old(bud).n() >= 1 + 8 * (h + 1) + 9 * max,
            4 * i + (r - st) + 2 <= old(bud).n() - bud.n() <= 1 + (h + 1) + (if i > 0 { 7 * (h + 1) } else { 0 }) + 9 * (r - st),
        decreases bud.n(),
    {
        proof {
            lemma_ask_sizes();
            assert(seq(t).len() == mp(seq(t)).len());
            assert(seq(t).len() == _f.len() - i);
            assert(mp(seq(t))[0] == _f[i]);
            assert(seq(t)[0].1@ == _f[i].1);
            if i > 0 {
                assert(fol(_f, i));
                assert(seq(t)[0].1@.len() >= K);
            }
            assert(seq(t)[0].1@.len() > 0);
            assert(c_pop() == 6);
        }
        // One for the turn, one for `v`, freed at its end.
        tick(Tracked(bud), 2);
        let ghost nb0 = bud.n();
        let (t2, _k, v) = pop_min_b(t, Tracked(bud));
        proof {
            lemma_cwf_cat(seq![(_k, v)], seq(t2));
            assert(seq![(_k, v)][0] == (_k, v));
            lemma_take_step(_f, i, t, t2, _k, v);
            assert(seq(t)[0] == (_k, v));
        }
        let ghost o1 = out@;
        let ghost vv = v@;
        let n = v.len() as u64;
        let ghost nb1 = bud.n();
        let _ = out.push_slice_b(v.as_slice(), Tracked(bud));
        let ghost r0 = r;
        r = r + n;
        proof {
            lemma_take_out(old(out)@, o1, vv, _f, st as nat, r0 as nat);
            assert forall|kk: nat| st <= kk < r implies #[trigger] pos(_f).contains(kk) by {
                if kk >= r0 {
                    assert(pos(_f).contains((_k + (kk - _k)) as nat));
                }
            }
        }
        let fl = front_at_b(&t2, r, Tracked(bud));
        proof {
            assert(i > 0 ==> n >= K);
            assert(i > 0 ==> 7 * (h + 1) + 2 <= 8 * n);
        }
        t = t2;
        go = match fl {
            Some(m) => m as u64 <= max - (r - st),
            None => false,
        };
        proof {
            i = i + 1;
        }
    }
    (t, r, Ghost(i))
}

/// `cut_front` on the budget.
pub(super) fn cut_front_b(t: Tree<CapVec<u8>>, rem: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>, _i: Ghost<int>, Tracked(bud): Tracked<&mut Budget>) -> (res: Tree<CapVec<u8>>)
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        0 <= _i@ < _f@.len(),
        crate::avl::wf(t),
        mp(seq(t)) == _f@.skip(_i@),
        0 < rem < _f@[_i@].1.len(),
        old(out).wf(),
        old(out)@.len() + rem <= old(out).cap(),
        old(bud).n() >= 12 * (ht(t) + 1) + 2 * CAP + 3,
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(res)),
        crate::avl::wf(res),
        mp(seq(res)) == cut_rest(_f@, _i@, (_f@[_i@].0 + rem) as nat),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + _f@[_i@].1.subrange(0, rem as int),
        old(bud).n() - final(bud).n() <= 12 * (ht(t) + 1) + 2 * CAP + 3,
{
    proof {
        lemma_ask_sizes();
        if crate::api_spec::mem_ask::sized() {
            crate::api_spec::mem_ask::lemma_sized();
        }
    }
    let ghost f = _f@;
    let ghost i = _i@;
    tick(Tracked(bud), 1);
    proof {
        assert(seq(t).len() == mp(seq(t)).len());
        assert(seq(t).len() == f.len() - i);
        assert(c_pop() == 6);
        assert(c_join() == 6);
        assert(f[i].1.len() <= CAP);
        assert(CAP == 256);
    }
    let (t3, k, v) = pop_min_b(t, Tracked(bud));
    proof {
        lemma_take_step(f, i, t, t3, k, v);
        lemma_cwf_cat(seq![(k, v)], seq(t3));
        assert(seq![(k, v)][0] == (k, v));
    }
    let n = v.len();
    let ru = rem as usize;
    let _ = out.push_slice_b(vstd::slice::slice_subrange(v.as_slice(), 0, ru), Tracked(bud));
    let mut w: CapVec<u8> = CapVec::with_slots_b(n - ru, Tracked(bud));
    let _ = w.push_slice_b(vstd::slice::slice_subrange(v.as_slice(), ru, n), Tracked(bud));
    let r2 = k + rem;
    proof {
        assert(w@ =~= f[i].1.subrange(rem as int, f[i].1.len() as int));
        assert forall|j: int| 0 <= j < seq(t3).len() implies #[trigger] seq(t3)[j].0 > r2 by {}
        assert(seq::<CapVec<u8>>(None).len() == 0);
        assert(vstd::math::abs(ht(None::<Box<Node<CapVec<u8>>>>) - ht(t3)) + 1 == ht(t3) + 1);
    }
    let ghost wv = w@;
    let t4 = join_b(None, r2, w, t3, Tracked(bud));
    proof {
        assert(seq(t4) =~= seq![(r2, w)] + seq(t3)) by {
            assert(seq::<CapVec<u8>>(None) =~= Seq::<(u64, CapVec<u8>)>::empty());
        }
        lemma_mp_cat(seq![(r2, w)], seq(t3));
        assert(mp(seq![(r2, w)]) =~= seq![(r2 as nat, wv)]);
        assert(mp(seq(t4)) =~= cut_rest(f, i, r2 as nat));
        lemma_cwf_cat(seq![(r2, w)], seq(t3));
    }
    tick(Tracked(bud), 1);
    t4
}

/// `take_tree` on the budget.
pub(super) fn take_tree_b(t: Tree<CapVec<u8>>, st: u64, max: u64, out: &mut CapVec<u8>, _f: Ghost<Seq<(nat, Seq<u8>)>>, Tracked(bud): Tracked<&mut Budget>) -> (res: (
    Tree<CapVec<u8>>,
    u64,
    bool,
))
    requires
        cwf(seq(t)),
        ok(_f@),
        _f@.len() < pow2(63),
        crate::avl::wf(t),
        mp(seq(t)) == _f@,
        st <= VARINT_MAX,
        forall|k: nat| #[trigger] pos(_f@).contains(k) ==> k >= st,
        old(out).wf(),
        old(out)@.len() + max <= old(out).cap(),
        old(bud).n() >= c_tf1() * (ht(t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        cwf(seq(res.0)),
        ({
            let (f, g, r) = (_f@, mp(seq(res.0)), res.1 as nat);
            &&& crate::avl::wf(res.0)
            &&& ok(g)
            &&& st <= r <= st + max
            &&& forall|k: nat| st <= k < r ==> #[trigger] pos(f).contains(k)
            &&& res.2 <==> pos(f).contains(r)
            &&& r < st + max ==> !res.2
            &&& forall|k: nat| #[trigger] pos(g).contains(k) <==> pos(f).contains(k) && k >= r
            &&& forall|k: nat| #[trigger] pos(g).contains(k) ==> vw(g)[k] == vw(f)[k]
            &&& pos(g).len() == sum_len(g)
            &&& g.len() > 0 ==> end(g.last()) == end(f.last())
            &&& final(out).wf()
            &&& final(out).cap() == old(out).cap()
            &&& final(out)@ == old(out)@ + Seq::new((r - st) as nat, |j: int| vw(f)[(st + j) as nat])
        }),
        old(bud).n() - final(bud).n() <= c_tf1() * (ht(t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
{
    proof {
        lemma_ask_sizes();
    }
    let ghost f = _f@;
    let ghost h = ht(t);
    let ghost b0 = bud.n();
    proof {
        lemma_ht_le(t);
        assert(c_tf1() == 8 && c_tf2() == 10 && CAP == 256);
        assert((h + 1) * ((max as nat) / (K as nat) + 3) >= 3 * (h + 1)) by (nonlinear_arith);
        assert(8 * (h + 1) * ((max as nat) / (K as nat) + 3) == 8 * ((h + 1) * ((max as nat) / (K as nat) + 3))) by (nonlinear_arith);
    }
    tick(Tracked(bud), 1);
    let ghost b1 = bud.n();
    let (t2, r, Ghost(i)) = take_run_b(t, st, max, out, Ghost(f), Tracked(bud));
    proof {
        lemma_take_end(f, i, st as nat, r, t2);
    }
    let ghost b2 = bud.n();
    let fl = front_at_b(&t2, r, Tracked(bud));
    let ghost b3 = bud.n();
    let mut t = t2;
    let mut r = r;
    let mut held_at_end = fl.is_some();
    if fl.is_some() && r - st < max {
        let ghost o1 = out@;
        let rem = max - (r - st);
        proof {
            assert(f.skip(i)[0] == f[i]);
            assert(mp(seq(t))[0] == f[i]);
        }
        let t4 = cut_front_b(t, rem, out, Ghost(f), Ghost(i), Tracked(bud));
        proof {
            lemma_cut(f, i, (r + rem) as nat);
            lemma_tf_cut(f, i, st as nat, r as nat, rem as nat, old(out)@, o1);
        }
        t = t4;
        r = r + rem;
        held_at_end = true;
    }
    proof {
        let d = (r - st) as nat;
        lemma_tf_cost(h, max as nat, 1 + 8 * (h + 1) + 9 * d, h + 1, 1 + (1 + 8 * (h + 1) + 9 * d) + (h + 1) + 12 * (h + 1) + 2 * (CAP as nat) + 3, d);
    }
    (t, r, held_at_end)
}

impl Frags {
    /// `take_front_w` on the budget.
    pub(super) fn take_front_w_b(&mut self, st: u64, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            old(self).wf(),
            st <= VARINT_MAX,
            forall|k: nat| #[trigger] old(self).view().contains_key(k) ==> k >= st,
            old(out).wf(),
            old(out)@.len() + max <= old(out).cap(),
            old(bud).n() >= c_tf1() * (ht(old(self).t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            st <= r <= st + max,
            forall|k: nat| st <= k < r ==> #[trigger] old(self).view().contains_key(k),
            r < st + max ==> !old(self).view().contains_key(r as nat),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + Seq::new((r - st) as nat, |i: int| old(self).view()[(st + i) as nat]),
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) <==> old(self).view().contains_key(k) && k >= r,
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) ==> final(self).view()[k] == old(self).view()[k],
            old(bud).n() - final(bud).n() <= c_tf1() * (ht(old(self).t) + 1) * (max / K + 3) + c_tf2() * (max + CAP),
    {
        proof {
            lemma_ask_sizes();
        }
        let ghost f = self.fs();
        let ghost a = *self;
        proof {
            self.lemma_size();
            lemma_ht_le(self.t);
            assert(self.view().dom() =~= pos(f));
        }
        let t = self.t.take();
        let (t2, r, held_at_end) = take_tree_b(t, st, max, out, Ghost(f), Tracked(bud));
        proof {
            lemma_tf_post(pos(f), pos(mp(seq(t2))), st as nat, r as nat);
        }
        self.t = t2;
        self.held = self.held - (r - st);
        if r > st && !held_at_end {
            self.count = self.count - 1;
        }
        if self.t.is_none() {
            self.hi = 0;
        }
        proof {
            Frags::lemma_tf_frags(a, *self, mp(seq(t2)), st as nat, r as nat);
        }
        r
    }

    /// `take_front_c` on the budget.
    pub fn take_front_c_b(&mut self, st: u64, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            old(self).wf(),
            st <= VARINT_MAX,
            forall|k: nat| #[trigger] old(self).view().contains_key(k) ==> k >= st,
            old(out).wf(),
            old(out)@.len() + max <= old(out).cap(),
            old(bud).n() >= 18 * max + 5608,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            st <= r <= st + max,
            forall|k: nat| st <= k < r ==> #[trigger] old(self).view().contains_key(k),
            r < st + max ==> !old(self).view().contains_key(r as nat),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@ == old(out)@ + Seq::new((r - st) as nat, |i: int| old(self).view()[(st + i) as nat]),
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) <==> old(self).view().contains_key(k) && k >= r,
            forall|k: nat| #[trigger]
                final(self).view().contains_key(k) ==> final(self).view()[k] == old(self).view()[k],
            old(bud).n() - final(bud).n() <= 18 * max + 5608,
    {
        proof {
            lemma_ask_sizes();
        }
        proof {
            lemma_ht_le(self.t);
        }
        let ghost h = ht(self.t);
        proof {
            let q = max / K;
            assert(c_tf1() == 8 && c_tf2() == 10 && K == 128 && CAP == 256);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(max as int, 128);
            assert(q * 128 <= max);
            assert(8 * (h + 1) * (q + 3) <= 1016 * (q + 3)) by (nonlinear_arith)
                requires
                    h + 1 <= 127,
            ;
            assert(8 * (h + 1) * (q + 3) + 10 * (max + 256) <= 18 * max + 5608);
        }
        self.take_front_w_b(st, max, out, Tracked(bud))
    }
}


} // verus!
