//! SCT-R10 (quinn's `new_cid` loop, bounded): before a call that turns random bytes into CIDs (N9), every CID range of
//! the pool that the table already holds, that equals the client's DCID, or that repeats an earlier range is redrawn
//! from the pool's spares, at most `DRAW_K` of them; when they run out the pool is `starved` and the unit is deferred.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::costs::x_rt;
#[cfg(verus_keep_ghost)]
use super::costs::lemma_envelope_values;
#[cfg(verus_keep_ghost)]
use super::costs::lemma_route_size;
use crate::io::{Pool, OPEN_LEN, RAND_POOL, SEC_LEN};
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units::{again_of, ahead_of, cids_drawn, clashes, part_fresh};
use byteq::budget::{tick, Budget};
use quic::api::route::RouteApi;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
use quic::route::Route;
#[allow(unused_imports)]
use quic::route::SpecTable;

verus! {

/// One draw's cost: a table lookup per candidate examined.
pub open spec fn x_draw() -> nat {
    n_cands() as nat * x_rt()
}

/// The client's DCID as a key, if any.
pub open spec fn od_view(od: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match od {
        Some(v) => Some(v@),
        None => None,
    }
}

/// Range `j`'s offset (`range_off`).
fn range_at(j: usize) -> (r: usize)
    requires
        j < N_RANGES,
    ensures
        r == range_off(j as int),
        r + 8 <= 3 * quic::conn::RAND_LEN,
{
    quic::conn::RAND_LEN * (j / 4) + 24 * (j % 4)
}

/// Distinct ranges do not overlap, and none reaches the spares.
proof fn lemma_ranges_apart(i: int, j: int)
    requires
        0 <= i < j < N_RANGES,
    ensures
        range_off(i) + 8 <= range_off(j),
        range_off(j) + 8 <= SPARE_OFF,
{
}

/// The 8 bytes of `p` at `x` and of `q` at `y` are equal.
fn same8(p: &Pool, x: usize, q: &Pool, y: usize) -> (r: bool)
    requires
        x + 8 <= OPEN_LEN,
        y + 8 <= OPEN_LEN,
    ensures
        r == (p@.subrange(x as int, x + 8) == q@.subrange(y as int, y + 8)),
{
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            x + 8 <= OPEN_LEN,
            y + 8 <= OPEN_LEN,
            forall|k: int| #![trigger p@[x + k]] 0 <= k < m ==> p@[x + k] == q@[y + k],
        decreases 8 - m,
    {
        if p.open[x + m] != q.open[y + m] {
            proof {
                assert(p@.subrange(x as int, x + 8)[m as int] != q@.subrange(y as int, y + 8)[m as int]);
            }
            return false;
        }
        m += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] p@.subrange(x as int, x + 8)[k] == q@.subrange(y as int, y + 8)[k] by {
            assert(p@[x + k] == q@[y + k]);
        }
        assert(p@.subrange(x as int, x + 8) =~= q@.subrange(y as int, y + 8));
    }
    true
}

/// The 8 bytes at `x` are `od`.
fn is_od(p: &Pool, x: usize, od: &Option<Vec<u8>>) -> (r: bool)
    requires
        x + 8 <= OPEN_LEN,
    ensures
        r == (od_view(*od) == Some(p@.subrange(x as int, x + 8))),
{
    match od {
        None => false,
        Some(v) => {
            if v.len() != 8 {
                proof {
                    assert(v@.len() != p@.subrange(x as int, x + 8).len());
                }
                return false;
            }
            let mut m: usize = 0;
            while m < 8
                invariant
                    m <= 8,
                    x + 8 <= OPEN_LEN,
                    v@.len() == 8,
                    od_view(*od) == Some(v@),
                    forall|k: int| #![trigger v@[k]] 0 <= k < m ==> v@[k] == p@[x + k],
                decreases 8 - m,
            {
                if v[m] != p.open[x + m] {
                    proof {
                        assert(v@[m as int] != p@.subrange(x as int, x + 8)[m as int]);
                        assert(v@ != p@.subrange(x as int, x + 8));
                        assert(od_view(*od) == Some(v@));
                    }
                    return false;
                }
                m += 1;
            }
            proof {
                assert forall|k: int| 0 <= k < 8 implies #[trigger] v@[k] == p@.subrange(x as int, x + 8)[k] by {
                    assert(v@[k] == p@[x + k]);
                }
                assert(v@ =~= p@.subrange(x as int, x + 8));
            }
            true
        },
    }
}

/// Whether the table holds key `k` (8 bytes at `x`): a lookup on a short header carrying it as its DCID
/// (`rfc_header` at `LOCAL_CID_LEN`), which `route_spec` routes to `Existing` exactly when the key is present.
fn in_table<R: RouteApi>(p: &Pool, x: usize, route: &R, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        x + 8 <= OPEN_LEN,
        route.wf(),
        old(b).n() >= x_rt(),
    ensures
        r == (find_key(route.view().cids, p@.subrange(x as int, x + 8)) is Some),
        old(b).n() - final(b).n() <= x_rt(),
        R::capped() ==> final(b).asked() <= old(b).asked(),
{
    let mut h = [0u8; 21];
    h[0] = 0x40;
    let mut m: usize = 0;
    while m < 8
        invariant
            R::capped() ==> b.asked() <= old(b).asked(),
            m <= 8,
            x + 8 <= OPEN_LEN,
            h@.len() == 21,
            h@[0] == 0x40u8,
            forall|k: int| #![trigger h@[1 + k]] 0 <= k < m ==> h@[1 + k] == p@[x + k],
        decreases 8 - m,
    {
        h[1 + m] = p.open[x + m];
        m += 1;
    }
    proof {
        route.lemma_wf();
        lemma_route_size(route.view());
        assert(0x40u8 & 0x80u8 == 0) by (bit_vector);
        assert(0x40u8 & 0x40u8 != 0) by (bit_vector);
        assert forall|k: int| 0 <= k < 8 implies #[trigger] h@.subrange(1, 9)[k] == p@.subrange(x as int, x + 8)[k] by {
            assert(h@[1 + k] == p@[x + k]);
        }
        assert(h@.subrange(1, 9) =~= p@.subrange(x as int, x + 8));
    }
    let hs = h.as_slice();
    let r = route.lookup(hs, Tracked(b));
    proof {
        assert(hs@ == h@);
        assert(quic::header::rfc_header(h@, quic::cid::LOCAL_CID_LEN as nat) == Some(
            quic::header::SpecHeader::Short { dcid: h@.subrange(1, 9), pn_offset: 9 },
        ));
    }
    match r {
        Route::Existing(_) => true,
        _ => false,
    }
}

/// Whether range `j` of `p` is fresh as it stands: new to the table, not `od`, unlike every earlier range.
fn fresh_at<R: RouteApi>(p: &Pool, j: usize, route: &R, od: &Option<Vec<u8>>, Tracked(b): Tracked<
    &mut Budget,
>) -> (r: bool)
    requires
        j < N_RANGES,
        route.wf(),
        old(b).n() >= x_rt(),
    ensures
        r == ({
            &&& find_key(route.view().cids, cand(p@, j as int)) is None
            &&& od_view(*od) != Some(cand(p@, j as int))
            &&& forall|i: int| 0 <= i < j ==> cand(p@, i) != cand(p@, j as int)
        }),
        old(b).n() - final(b).n() <= x_rt(),
        R::capped() ==> final(b).asked() <= old(b).asked(),
{
    let x = range_at(j);
    if in_table(p, x, route, Tracked(b)) {
        return false;
    }
    if is_od(p, x, od) {
        return false;
    }
    let mut i: usize = 0;
    while i < j
        invariant
            R::capped() ==> b.asked() <= old(b).asked(),
            i <= j < N_RANGES,
            x == range_off(j as int),
            find_key(route.view().cids, cand(p@, j as int)) is None,
            od_view(*od) != Some(cand(p@, j as int)),
            old(b).n() - b.n() <= x_rt(),
            forall|k: int| #![trigger cand(p@, k)] 0 <= k < i ==> cand(p@, k) != cand(p@, j as int),
        decreases j - i,
    {
        if same8(p, range_at(i), p, x) {
            proof {
                assert(cand(p@, i as int) == cand(p@, j as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Copies spare `s` over range `j`.
fn put_spare(p: &mut Pool, j: usize, s: usize)
    requires
        j < N_RANGES,
        s < DRAW_K,
    ensures
        cand(final(p)@, j as int) == cand(old(p)@, N_RANGES + s),
        forall|i: int| 0 <= i < RAND_POOL && !(range_off(j as int) <= i < range_off(j as int) + 8) ==> final(p)@[i] == old(
            p,
        )@[i],
{
    let x = range_at(j);
    let y = SPARE_OFF + 8 * s;
    let ghost p0 = p@;
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            x == range_off(j as int),
            x + 8 <= SPARE_OFF,
            y == SPARE_OFF + 8 * s,
            y + 8 <= OPEN_LEN,
            p@.len() == RAND_POOL,
            p0.len() == RAND_POOL,
            forall|k: int| #![trigger p@[x + k]] 0 <= k < m ==> p@[x + k] == p0[y + k],
            forall|i: int| 0 <= i < RAND_POOL && !(x <= i < x + m) ==> p@[i] == p0[i],
        decreases 8 - m,
    {
        let ghost q = p@;
        assert(q[y + m] == p0[y + m] && p.open@[y + m] == q[y + m]);
        p.open[x + m] = p.open[y + m];
        proof {
            assert(p@ =~= q.update(x + m, p0[y + m]));
        }
        m += 1;
    }
    proof {
        assert(cand_off(N_RANGES + s) == y);
        assert forall|k: int| 0 <= k < 8 implies #[trigger] cand(p@, j as int)[k] == cand(p0, N_RANGES + s)[k] by {
            assert(p@[x + k] == p0[y + k]);
        }
        assert(cand(p@, j as int) =~= cand(p0, N_RANGES + s));
    }
}

/// An undrawn pool is drawn.
pub proof fn lemma_drawn_refl(p: Seq<u8>)
    requires
        p.len() == RAND_POOL,
    ensures
        drawn_pool(p, p),
{
    assert forall|j: int| 0 <= j < N_RANGES implies #[trigger] spared(p, j, cand(p, j)) by {
        assert(cand(p, j) == cand(p, j));
    }
    assert forall|j: int, c: int| 0 <= j < c < N_RANGES && #[trigger] cand(p, j) == #[trigger] cand(p, c) implies pool_repeats(p, cand(p, j)) by {
        assert(0 <= j < n_cands() && 0 <= c < n_cands());
    }
}

/// The spares lie past every range, so a pool that keeps every byte outside the ranges keeps its spares.
proof fn lemma_spare_kept(p: Seq<u8>, p0: Seq<u8>, s: int)
    requires
        p.len() == RAND_POOL,
        p0.len() == RAND_POOL,
        0 <= s < DRAW_K,
        forall|i: int| 0 <= i < RAND_POOL && !in_ranges(i) ==> p[i] == p0[i],
    ensures
        cand(p, N_RANGES + s) == cand(p0, N_RANGES + s),
{
    let c2 = N_RANGES + s;
    lemma_ranges_apart(0, N_RANGES - 1);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] cand(p, c2)[k] == cand(p0, c2)[k] by {
        let i = cand_off(c2) + k;
        if in_ranges(i) {
            let jj = choose|jj: int| 0 <= jj < N_RANGES && #[trigger] range_off(jj) <= i < range_off(jj) + 8;
            if jj < N_RANGES - 1 {
                lemma_ranges_apart(jj, N_RANGES - 1);
            }
        }
        assert(p[i] == p0[i]);
    }
    assert(cand(p, c2) =~= cand(p0, c2));
}

/// Every range of `p` is the original's or a spare (`pick`): `p` is drawn from `p0`.
proof fn lemma_drawn(p: Seq<u8>, p0: Seq<u8>, pick: Seq<int>, s: int)
    requires
        p.len() == RAND_POOL,
        p0.len() == RAND_POOL,
        s <= DRAW_K,
        pick.len() == N_RANGES,
        forall|i: int| 0 <= i < RAND_POOL && !in_ranges(i) ==> p[i] == p0[i],
        forall|jj: int|
            0 <= jj < N_RANGES ==> #[trigger] cand(p, jj) == cand(p0, pick[jj]) && (pick[jj] == jj || N_RANGES <= pick[jj]
                < N_RANGES + s),
        forall|x: int, y: int| 0 <= x < N_RANGES && 0 <= y < N_RANGES && x != y ==> pick[x] != pick[y],
    ensures
        drawn_pool(p, p0),
{
    assert forall|jj: int| 0 <= jj < N_RANGES implies #[trigger] spared(p0, jj, cand(p, jj)) by {
        assert(cand(p, jj) == cand(p0, pick[jj]));
    }
    assert forall|j: int, c: int| 0 <= j < c < N_RANGES && #[trigger] cand(p, j) == #[trigger] cand(p, c) implies pool_repeats(p0, cand(p, j)) by {
        let (a, b) = (pick[j], pick[c]);
        assert(a != b);
        assert(cand(p0, a) == cand(p, j) && cand(p0, b) == cand(p, j));
    }
}

/// The pool's candidates that are bad (`starved`'s set).
pub open spec fn bad_set(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>) -> Set<int> {
    vstd::set_lib::set_int_range(0, n_cands()).filter(|c: int| bad_cand(p, t, od, c))
}

/// SCT-R10: redraws `p`'s colliding CID ranges from its spares. `true`: every range is fresh (`fresh_pool`); `false`:
/// the spares ran out, so the pool as drawn is `starved`. Either way `p` is the drawn pool (`drawn_pool`).
/// `draw`'s loop invariant: ranges `0..j` fresh, range `jj` of `p` the original's candidate `pick[jj]` (itself or one of
/// the `s` spares used), and `rej` the `s` bad candidates passed over, none picked.
#[verifier::opaque]
pub open spec fn dinv(
    p: Seq<u8>,
    p0: Seq<u8>,
    t: SpecTable,
    o: Option<Seq<u8>>,
    pick: Seq<int>,
    rej: Set<int>,
    j: int,
    s: int,
) -> bool {
    &&& 0 <= j <= N_RANGES
    &&& 0 <= s <= DRAW_K
    &&& p.len() == RAND_POOL
    &&& p0.len() == RAND_POOL
    &&& forall|i: int| 0 <= i < RAND_POOL && !in_ranges(i) ==> p[i] == p0[i]
    &&& pick.len() == N_RANGES
    &&& forall|jj: int|
        0 <= jj < N_RANGES ==> #[trigger] cand(p, jj) == cand(p0, pick[jj]) && (pick[jj] == jj || N_RANGES <= pick[jj]
            < N_RANGES + s)
    &&& forall|jj: int| j < jj < N_RANGES ==> #[trigger] pick[jj] == jj
    &&& forall|x: int, y: int| 0 <= x < N_RANGES && 0 <= y < N_RANGES && x != y ==> pick[x] != pick[y]
    &&& rej.finite()
    &&& rej.len() == s
    &&& forall|c: int|
        #[trigger] rej.contains(c) ==> 0 <= c < n_cands() && bad_cand(p0, t, o, c) && c < N_RANGES + s && forall|jj: int|
            0 <= jj < N_RANGES ==> pick[jj] != c
    &&& forall|jj: int|
        0 <= jj < j ==> {
            &&& find_key(t.cids, #[trigger] cand(p, jj)) is None
            &&& o != Some(cand(p, jj))
            &&& forall|i: int| 0 <= i < jj ==> cand(p, i) != cand(p, jj)
        }
}

/// Range `j` fresh as it stands.
pub open spec fn fresh_j(p: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>, j: int) -> bool {
    &&& find_key(t.cids, cand(p, j)) is None
    &&& o != Some(cand(p, j))
    &&& forall|i: int| 0 <= i < j ==> cand(p, i) != cand(p, j)
}

proof fn lemma_dinv_init(p0: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>)
    requires
        p0.len() == RAND_POOL,
    ensures
        dinv(p0, p0, t, o, Seq::new(N_RANGES as nat, |j: int| j), Set::empty(), 0, 0),
{
    reveal(dinv);
    let pick = Seq::new(N_RANGES as nat, |j: int| j);
    assert forall|jj: int| 0 <= jj < N_RANGES implies #[trigger] cand(p0, jj) == cand(p0, pick[jj]) && (pick[jj] == jj
        || N_RANGES <= pick[jj] < N_RANGES + 0) by {
        assert(pick[jj] == jj);
    }
    assert forall|x: int, y: int| 0 <= x < N_RANGES && 0 <= y < N_RANGES && x != y implies pick[x] != pick[y] by {
        assert(pick[x] == x && pick[y] == y);
    }
}

/// Every range of `p` is the original's or a spare: `p` is drawn from `p0`.
proof fn lemma_dinv_drawn(p: Seq<u8>, p0: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>, pick: Seq<int>, rej: Set<int>, j: int, s: int)
    requires
        dinv(p, p0, t, o, pick, rej, j, s),
    ensures
        drawn_pool(p, p0),
{
    reveal(dinv);
    assert forall|x: int, y: int| 0 <= x < N_RANGES && 0 <= y < N_RANGES && x != y implies pick[x] != pick[y] by {}
    lemma_drawn(p, p0, pick, s);
}

/// Range `j` fresh: the invariant moves to `j + 1`.
proof fn lemma_dinv_fresh(p: Seq<u8>, p0: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>, pick: Seq<int>, rej: Set<int>, j: int, s: int)
    requires
        dinv(p, p0, t, o, pick, rej, j, s),
        j < N_RANGES,
        fresh_j(p, t, o, j),
    ensures
        dinv(p, p0, t, o, pick, rej, j + 1, s),
{
    reveal(dinv);
    assert forall|jj: int| 0 <= jj < j + 1 implies {
        &&& find_key(t.cids, #[trigger] cand(p, jj)) is None
        &&& o != Some(cand(p, jj))
        &&& forall|i: int| 0 <= i < jj ==> cand(p, i) != cand(p, jj)
    } by {
        if jj == j {
            assert(fresh_j(p, t, o, j));
        }
    }
    assert forall|jj: int| j + 1 < jj < N_RANGES implies #[trigger] pick[jj] == jj by {}
}

/// At the end of the ranges the pool is fresh.
proof fn lemma_dinv_end(p: Seq<u8>, p0: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>, pick: Seq<int>, rej: Set<int>, s: int)
    requires
        dinv(p, p0, t, o, pick, rej, N_RANGES as int, s),
    ensures
        fresh_pool(p, t, o),
        drawn_pool(p, p0),
{
    reveal(dinv);
    lemma_drawn(p, p0, pick, s);
}

/// Range `j` not fresh: the candidate it holds is bad and not yet passed over, so with no spare left the pool is
/// `starved`.
proof fn lemma_dinv_bad(p: Seq<u8>, p0: Seq<u8>, t: SpecTable, o: Option<Seq<u8>>, pick: Seq<int>, rej: Set<int>, j: int, s: int)
    requires
        dinv(p, p0, t, o, pick, rej, j, s),
        j < N_RANGES,
        !fresh_j(p, t, o, j),
    ensures
        bad_cand(p0, t, o, pick[j]),
        !rej.contains(pick[j]),
        s == DRAW_K ==> starved(p0, t, o),
{
    reveal(dinv);
    let c = pick[j];
    assert(cand(p, j) == cand(p0, c));
    if find_key(t.cids, cand(p, j)) is None && o != Some(cand(p, j)) {
        let i = choose|i: int| 0 <= i < j && cand(p, i) == cand(p, j);
        assert(cand(p, i) == cand(p0, pick[i]));
        assert(pick[i] != c);
        assert(cand(p0, pick[i]) == cand(p0, c));
    }
    assert(bad_cand(p0, t, o, c));
    assert(!rej.contains(c));
    if s == DRAW_K {
        let r2 = rej.insert(c);
        assert(r2.len() == DRAW_K + 1);
        let bs = bad_set(p0, t, o);
        assert(r2.subset_of(bs)) by {
            vstd::set_lib::lemma_int_range(0, n_cands());
        }
        vstd::set_lib::lemma_len_subset(r2, bs);
    }
}

/// Range `j` (bad) redrawn from spare `s` (`pa` before, `p` after): the invariant holds with `s + 1` spares used.
proof fn lemma_dinv_spare(
    pa: Seq<u8>,
    p: Seq<u8>,
    p0: Seq<u8>,
    t: SpecTable,
    o: Option<Seq<u8>>,
    pick: Seq<int>,
    rej: Set<int>,
    j: int,
    s: int,
)
    requires
        dinv(pa, p0, t, o, pick, rej, j, s),
        j < N_RANGES,
        s < DRAW_K,
        bad_cand(p0, t, o, pick[j]),
        !rej.contains(pick[j]),
        p.len() == RAND_POOL,
        cand(p, j) == cand(pa, N_RANGES + s),
        forall|i: int| 0 <= i < RAND_POOL && !(range_off(j) <= i < range_off(j) + 8) ==> p[i] == pa[i],
    ensures
        dinv(p, p0, t, o, pick.update(j, N_RANGES + s), rej.insert(pick[j]), j, s + 1),
{
    reveal(dinv);
    let c = pick[j];
    let c2 = N_RANGES + s;
    assert forall|i: int| 0 <= i < RAND_POOL && !in_ranges(i) implies p[i] == p0[i] by {
        if range_off(j) <= i < range_off(j) + 8 {
            assert(in_ranges(i));
        }
    }
    lemma_spare_kept(pa, p0, s);
    assert forall|jj: int| 0 <= jj < N_RANGES && jj != j implies #[trigger] cand(p, jj) == cand(pa, jj) by {
        if jj < j {
            lemma_ranges_apart(jj, j);
        } else {
            lemma_ranges_apart(j, jj);
        }
        assert(cand(p, jj) =~= cand(pa, jj));
    }
    let pk2 = pick.update(j, c2);
    assert forall|jj: int| 0 <= jj < N_RANGES implies (#[trigger] pick[jj] == jj || N_RANGES <= pick[jj] < N_RANGES + s) by {
        assert(cand(pa, jj) == cand(p0, pick[jj]));
    }
    assert forall|jj: int| 0 <= jj < N_RANGES implies #[trigger] cand(p, jj) == cand(p0, pk2[jj]) && (pk2[jj] == jj
        || N_RANGES <= pk2[jj] < N_RANGES + s + 1) by {
        assert(cand(pa, jj) == cand(p0, pick[jj]));
    }
    assert forall|x: int, y: int| 0 <= x < N_RANGES && 0 <= y < N_RANGES && x != y implies pk2[x] != pk2[y] by {
        if x != j && y != j {
            assert(pk2[x] == pick[x] && pk2[y] == pick[y]);
        } else if x == j {
            assert(pick[y] == y || N_RANGES <= pick[y] < N_RANGES + s);
        } else {
            assert(pick[x] == x || N_RANGES <= pick[x] < N_RANGES + s);
        }
    }
    assert forall|cr: int| #[trigger] rej.insert(c).contains(cr) implies 0 <= cr < n_cands() && bad_cand(p0, t, o, cr) && cr
        < N_RANGES + s + 1 && forall|jj: int| 0 <= jj < N_RANGES ==> pk2[jj] != cr by {
        assert forall|jj: int| 0 <= jj < N_RANGES implies pk2[jj] != cr by {
            if jj == j {
                if cr != c {
                    assert(rej.contains(cr));
                } else {
                    assert(pick[j] == j || N_RANGES <= pick[j] < N_RANGES + s);
                }
            } else {
                assert(pk2[jj] == pick[jj]);
                if cr == c {
                    assert(pick[jj] != pick[j]);
                } else {
                    assert(rej.contains(cr));
                }
            }
        }
    }
    assert forall|jj: int| 0 <= jj < j implies {
        &&& find_key(t.cids, #[trigger] cand(p, jj)) is None
        &&& o != Some(cand(p, jj))
        &&& forall|i: int| 0 <= i < jj ==> cand(p, i) != cand(p, jj)
    } by {
        assert(cand(p, jj) == cand(pa, jj));
        assert forall|i: int| 0 <= i < jj implies cand(p, i) != cand(p, jj) by {
            assert(cand(p, i) == cand(pa, i));
        }
    }
}

/// SCT-R10: redraws `p`'s colliding CID ranges from its spares. `true`: every range is fresh (`fresh_pool`); `false`:
/// the spares ran out, so the pool as drawn is `starved`. Either way `p` is the drawn pool (`drawn_pool`).
pub fn draw<R: RouteApi>(p: &mut Pool, route: &R, od: &Option<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (ok:
    bool)
    requires
        route.wf(),
        old(b).n() >= x_draw(),
    ensures
        drawn_pool(final(p)@, old(p)@),
        ok ==> fresh_pool(final(p)@, route.view(), od_view(*od)),
        !ok ==> starved(old(p)@, route.view(), od_view(*od)),
        old(b).n() - final(b).n() <= x_draw(),
        R::capped() ==> final(b).asked() <= old(b).asked(),
{
    let ghost p0 = p@;
    let ghost t = route.view();
    let ghost o = od_view(*od);
    let ghost b0 = b.n();
    let ghost mut pick: Seq<int> = Seq::new(N_RANGES as nat, |j: int| j);
    let ghost mut rej: Set<int> = Set::empty();
    let mut s: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(n_cands() as nat * x_rt() == 24 * x_rt());
        lemma_dinv_init(p0, t, o);
    }
    while j < N_RANGES
        invariant
            R::capped() ==> b.asked() <= old(b).asked(),
            j <= N_RANGES,
            s <= DRAW_K,
            route.wf(),
            route.view() == t,
            o == od_view(*od),
            p0 == old(p)@,
            p@.len() == RAND_POOL,
            dinv(p@, p0, t, o, pick, rej, j as int, s as int),
            b0 == old(b).n(),
            b0 >= x_draw(),
            b0 - b.n() <= (j + s) * x_rt(),
        decreases N_RANGES - j, DRAW_K - s,
    {
        proof {
            assert((j + s) * x_rt() + x_rt() <= x_draw()) by (nonlinear_arith)
                requires
                    j < N_RANGES,
                    s <= DRAW_K,
                    x_draw() == 24 * x_rt(),
            ;
        }
        let f = fresh_at(p, j, route, od, Tracked(b));
        if f {
            proof {
                lemma_dinv_fresh(p@, p0, t, o, pick, rej, j as int, s as int);
                assert((j + s) * x_rt() + x_rt() == (j + 1 + s) * x_rt()) by (nonlinear_arith);
            }
            j += 1;
        } else {
            let ghost c = pick[j as int];
            proof {
                lemma_dinv_bad(p@, p0, t, o, pick, rej, j as int, s as int);
            }
            if s == DRAW_K {
                proof {
                    lemma_dinv_drawn(p@, p0, t, o, pick, rej, j as int, s as int);
                    assert((j + s) * x_rt() + x_rt() <= x_draw()) by (nonlinear_arith)
                        requires
                            j < N_RANGES,
                            s <= DRAW_K,
                            x_draw() == 24 * x_rt(),
                    ;
                }
                return false;
            }
            let ghost pa = p@;
            put_spare(p, j, s);
            proof {
                lemma_dinv_spare(pa, p@, p0, t, o, pick, rej, j as int, s as int);
                rej = rej.insert(c);
                pick = pick.update(j as int, N_RANGES + s);
                assert((j + s) * x_rt() + x_rt() == (j + s + 1) * x_rt()) by (nonlinear_arith);
            }
            s += 1;
        }
    }
    proof {
        lemma_dinv_end(p@, p0, t, o, pick, rej, s as int);
        assert((j + s) * x_rt() <= x_draw()) by (nonlinear_arith)
            requires
                j == N_RANGES,
                s <= DRAW_K,
                x_draw() == 24 * x_rt(),
        ;
    }
    true
}

/// Writes `x` over every CID range of `p`.
pub fn lend(p: &mut Pool, x: &[u8; 8])
    ensures
        rest_kept(final(p)@, old(p)@),
        forall|j: int| 0 <= j < N_RANGES ==> #[trigger] cand(final(p)@, j) == x@,
{
    let ghost p0 = p@;
    let mut j: usize = 0;
    while j < N_RANGES
        invariant
            j <= N_RANGES,
            rest_kept(p@, p0),
            forall|i: int| 0 <= i < j ==> #[trigger] cand(p@, i) == x@,
        decreases N_RANGES - j,
    {
        let ghost pa = p@;
        put_id(p, j, x);
        proof {
            assert forall|i: int| 0 <= i < RAND_POOL && !in_ranges(i) implies p@[i] == p0[i] by {
                if range_off(j as int) <= i < range_off(j as int) + 8 {
                    assert(in_ranges(i));
                }
            }
            assert forall|i: int| 0 <= i < j implies #[trigger] cand(p@, i) == x@ by {
                lemma_ranges_apart(i, j as int);
                assert(cand(p@, i) =~= cand(pa, i));
            }
        }
        j += 1;
    }
}

/// Copies `y` over range `j`.
fn put_id(p: &mut Pool, j: usize, y: &[u8; 8])
    requires
        j < N_RANGES,
    ensures
        cand(final(p)@, j as int) == y@,
        forall|i: int| 0 <= i < RAND_POOL && !(range_off(j as int) <= i < range_off(j as int) + 8) ==> final(p)@[i] == old(p)@[i],
{
    let x = range_at(j);
    let ghost p0 = p@;
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            x == range_off(j as int),
            x + 8 <= OPEN_LEN,
            p@.len() == RAND_POOL,
            p0.len() == RAND_POOL,
            forall|k: int| #![trigger p@[x + k]] 0 <= k < m ==> p@[x + k] == y@[k],
            forall|i: int| 0 <= i < RAND_POOL && !(x <= i < x + m) ==> p@[i] == p0[i],
        decreases 8 - m,
    {
        let ghost q = p@;
        p.open[x + m] = y[m];
        proof {
            assert(p@ =~= q.update(x + m, y@[m as int]));
        }
        m += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] cand(p@, j as int)[k] == y@[k] by {
            assert(p@[x + k] == y@[k]);
        }
        assert(cand(p@, j as int) =~= y@);
    }
}

/// One comparison of two candidates: 8 bytes and the step.
const CAND_CMP: u64 = 16;

/// Candidate `c`'s offset (`cand_off`).
fn cand_at(c: usize) -> (r: usize)
    requires
        c < N_RANGES + DRAW_K,
    ensures
        r == cand_off(c as int),
        r + 8 <= OPEN_LEN,
{
    if c < N_RANGES {
        range_at(c)
    } else {
        SPARE_OFF + 8 * (c - N_RANGES)
    }
}

/// Whether the 8 bytes of `p` at `x` are a candidate of `q`.
fn among(p: &Pool, x: usize, q: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        x + 8 <= OPEN_LEN,
        old(b).n() >= (N_RANGES + DRAW_K) * CAND_CMP,
    ensures
        r == exists|c: int| 0 <= c < n_cands() && p@.subrange(x as int, x + 8) == #[trigger] cand(q@, c),
        old(b).n() - final(b).n() <= (N_RANGES + DRAW_K) * CAND_CMP,
        final(b).asked() <= old(b).asked(),
{
    let mut c: usize = 0;
    while c < N_RANGES + DRAW_K
        invariant
            b.asked() <= old(b).asked(),
            c <= N_RANGES + DRAW_K,
            x + 8 <= OPEN_LEN,
            old(b).n() >= (N_RANGES + DRAW_K) * CAND_CMP,
            old(b).n() - b.n() <= c * CAND_CMP,
            forall|k: int| 0 <= k < c ==> p@.subrange(x as int, x + 8) != #[trigger] cand(q@, k),
        decreases N_RANGES + DRAW_K - c,
    {
        tick(Tracked(b), CAND_CMP);
        if same8(p, x, q, cand_at(c)) {
            proof {
                assert(p@.subrange(x as int, x + 8) == cand(q@, c as int));
            }
            return true;
        }
        c += 1;
    }
    false
}

/// Whether one of the second four ranges of `p` is a candidate of `q` (`clashes`).
pub(crate) fn clash(p: &Pool, q: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(b).n() >= x_clash(),
    ensures
        r == clashes(p@, q@),
        old(b).n() - final(b).n() <= x_clash(),
        final(b).asked() <= old(b).asked(),
{
    let mut j: usize = 4;
    while j < 8
        invariant
            b.asked() <= old(b).asked(),
            4 <= j <= 8,
            old(b).n() >= x_clash(),
            old(b).n() - b.n() <= (j - 4) * 384,
            forall|i: int, c: int| 4 <= i < j && 0 <= c < n_cands() ==> #[trigger] cand(p@, i) != #[trigger] cand(q@, c),
        decreases 8 - j,
    {
        let x = range_at(j);
        assert(cand(p@, j as int) == p@.subrange(x as int, x + 8));
        if among(p, x, q, Tracked(b)) {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether the connection's part of `p`, a pool no draw has looked at, is fresh as it stands (`part_fresh`).
pub(crate) fn part_new<R: RouteApi>(p: &Pool, route: &R, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        route.wf(),
        old(b).n() >= x_spare(),
    ensures
        r == part_fresh(p@, route.view()),
        old(b).n() - final(b).n() <= x_spare(),
        R::capped() ==> final(b).asked() <= old(b).asked(),
{
    proof {
        lemma_envelope_values();
    }
    let none: Option<Vec<u8>> = None;
    let mut j: usize = 0;
    while j < 4
        invariant
            R::capped() ==> b.asked() <= old(b).asked(),
            j <= 4,
            route.wf(),
            none is None,
            x_draw() <= x_spare(),
            old(b).n() >= x_spare(),
            old(b).n() - b.n() <= j * x_rt(),
            forall|k: int| 0 <= k < j ==> find_key(route.view().cids, #[trigger] cand(p@, k)) is None,
            forall|i: int, k: int| 0 <= i < k < j ==> #[trigger] cand(p@, i) != #[trigger] cand(p@, k),
        decreases 4 - j,
    {
        proof {
            assert((j + 1) * x_rt() <= x_draw() && j * x_rt() + x_rt() == (j + 1) * x_rt()) by (nonlinear_arith)
                requires
                    j < 4,
                    x_draw() == n_cands() as nat * x_rt(),
                    n_cands() >= 4,
            ;
        }
        if !fresh_at(p, j, route, &none, Tracked(b)) {
            return false;
        }
        j += 1;
    }
    proof {
        assert(j * x_rt() <= x_draw()) by (nonlinear_arith)
            requires
                j == 4,
                x_draw() == n_cands() as nat * x_rt(),
                n_cands() >= 4,
        ;
    }
    true
}

/// The pool of a slot's second timer unit in one turn (`again_of`): `p`'s second part as the connection's, the rest zero.
pub(crate) fn again(p: &Pool) -> (r: Pool)
    ensures
        r@ == again_of(p@),
{
    let mut r = Pool::zero();
    let mut i: usize = 0;
    while i < quic::conn::RAND_LEN
        invariant
            i <= quic::conn::RAND_LEN,
            2 * quic::conn::RAND_LEN <= OPEN_LEN,
            forall|k: int| 0 <= k < i ==> r.open@[k] == p.open@[quic::conn::RAND_LEN + k],
            forall|k: int| i <= k < OPEN_LEN ==> r.open@[k] == 0u8,
            r.sec@ == byteq::wipe::zeroed(SEC_LEN as nat),
        decreases quic::conn::RAND_LEN - i,
    {
        r.open[i] = p.open[quic::conn::RAND_LEN + i];
        i += 1;
    }
    assert(r@ =~= again_of(p@));
    r
}

/// `again` for the third part (`ahead_of`).
pub(crate) fn ahead(p: &Pool) -> (r: Pool)
    ensures
        r@ == ahead_of(p@),
{
    let mut r = Pool::zero();
    let mut i: usize = 0;
    while i < quic::conn::RAND_LEN
        invariant
            i <= quic::conn::RAND_LEN,
            3 * quic::conn::RAND_LEN <= OPEN_LEN,
            forall|k: int| 0 <= k < i ==> r.open@[k] == p.open@[2 * quic::conn::RAND_LEN + k],
            forall|k: int| i <= k < OPEN_LEN ==> r.open@[k] == 0u8,
            r.sec@ == byteq::wipe::zeroed(SEC_LEN as nat),
        decreases quic::conn::RAND_LEN - i,
    {
        r.open[i] = p.open[2 * quic::conn::RAND_LEN + i];
        i += 1;
    }
    assert(r@ =~= ahead_of(p@));
    r
}

} // verus!
