//! SCT-R10 (quinn's `new_cid` loop, bounded): before a call that turns random bytes into CIDs (N9), every CID range of
//! the pool that the table already holds, that equals the client's DCID, or that repeats an earlier range is redrawn
//! from the pool's spares, at most `DRAW_K` of them; when they run out the pool is `starved` and the unit is deferred.
use vstd::prelude::*;

#[allow(unused_imports)]
use super::costs::*;
use crate::io::RAND_POOL;
#[allow(unused_imports)]
use crate::theorem::*;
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

/// The 8 bytes at `x` and at `y` are equal.
fn same8(p: &[u8; RAND_POOL], x: usize, y: usize, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        x + 8 <= RAND_POOL,
        y + 8 <= RAND_POOL,
        old(b).n() >= 8,
    ensures
        r == (p@.subrange(x as int, x + 8) == p@.subrange(y as int, y + 8)),
        old(b).n() - final(b).n() <= 8,
{
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            x + 8 <= RAND_POOL,
            y + 8 <= RAND_POOL,
            forall|k: int| #![trigger p@[x + k]] 0 <= k < m ==> p@[x + k] == p@[y + k],
            old(b).n() >= 8,
            old(b).n() - b.n() == m,
        decreases 8 - m,
    {
        tick(Tracked(b), 1);
        if p[x + m] != p[y + m] {
            proof {
                assert(p@.subrange(x as int, x + 8)[m as int] != p@.subrange(y as int, y + 8)[m as int]);
            }
            return false;
        }
        m += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] p@.subrange(x as int, x + 8)[k] == p@.subrange(y as int, y + 8)[k] by {
            assert(p@[x + k] == p@[y + k]);
        }
        assert(p@.subrange(x as int, x + 8) =~= p@.subrange(y as int, y + 8));
    }
    true
}

/// The 8 bytes at `x` are `od`.
fn is_od(p: &[u8; RAND_POOL], x: usize, od: &Option<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        x + 8 <= RAND_POOL,
        old(b).n() >= 8,
    ensures
        old(b).n() - final(b).n() <= 8,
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
                    x + 8 <= RAND_POOL,
                    v@.len() == 8,
                    od_view(*od) == Some(v@),
                    forall|k: int| #![trigger v@[k]] 0 <= k < m ==> v@[k] == p@[x + k],
                    old(b).n() >= 8,
                    old(b).n() - b.n() == m,
                decreases 8 - m,
            {
                tick(Tracked(b), 1);
                if v[m] != p[x + m] {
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
fn in_table<R: RouteApi>(p: &[u8; RAND_POOL], x: usize, route: &R, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        x + 8 <= RAND_POOL,
        route.wf(),
        old(b).n() >= x_rt() - ROUTE_STEPS + 8,
    ensures
        r == (find_key(route.view().cids, p@.subrange(x as int, x + 8)) is Some),
        old(b).n() - final(b).n() <= x_rt() - ROUTE_STEPS + 8,
{
    let mut h = [0u8; 21];
    h[0] = 0x40;
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            x + 8 <= RAND_POOL,
            h@.len() == 21,
            h@[0] == 0x40u8,
            forall|k: int| #![trigger h@[1 + k]] 0 <= k < m ==> h@[1 + k] == p@[x + k],
            old(b).n() >= x_rt() - ROUTE_STEPS + 8,
            old(b).n() - b.n() == m,
        decreases 8 - m,
    {
        tick(Tracked(b), 1);
        h[1 + m] = p[x + m];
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
fn fresh_at<R: RouteApi>(p: &[u8; RAND_POOL], j: usize, route: &R, od: &Option<Vec<u8>>, Tracked(b): Tracked<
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
        old(b).n() - final(b).n() + 9 <= x_rt(),
{
    let x = range_at(j);
    if in_table(p, x, route, Tracked(b)) {
        return false;
    }
    if is_od(p, x, od, Tracked(b)) {
        return false;
    }
    let mut i: usize = 0;
    while i < j
        invariant
            i <= j < N_RANGES,
            x == range_off(j as int),
            find_key(route.view().cids, cand(p@, j as int)) is None,
            od_view(*od) != Some(cand(p@, j as int)),
            old(b).n() >= x_rt(),
            old(b).n() - b.n() <= x_rt() - ROUTE_STEPS + 16 + 9 * i,
            forall|k: int| #![trigger cand(p@, k)] 0 <= k < i ==> cand(p@, k) != cand(p@, j as int),
        decreases j - i,
    {
        tick(Tracked(b), 1);
        if same8(p, range_at(i), x, Tracked(b)) {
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
fn put_spare(p: &mut [u8; RAND_POOL], j: usize, s: usize, Tracked(b): Tracked<&mut Budget>)
    requires
        j < N_RANGES,
        s < DRAW_K,
        old(b).n() >= 8,
    ensures
        old(b).n() - final(b).n() <= 8,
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
            y + 8 <= RAND_POOL,
            p@.len() == RAND_POOL,
            p0.len() == RAND_POOL,
            forall|k: int| #![trigger p@[x + k]] 0 <= k < m ==> p@[x + k] == p0[y + k],
            forall|i: int| 0 <= i < RAND_POOL && !(x <= i < x + m) ==> p@[i] == p0[i],
            old(b).n() >= 8,
            old(b).n() - b.n() == m,
        decreases 8 - m,
    {
        tick(Tracked(b), 1);
        p[x + m] = p[y + m];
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
    ensures
        drawn_pool(p, p0),
{
    assert forall|jj: int| 0 <= jj < N_RANGES implies #[trigger] spared(p0, jj, cand(p, jj)) by {
        assert(cand(p, jj) == cand(p0, pick[jj]));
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
pub fn draw<R: RouteApi>(p: &mut [u8; RAND_POOL], route: &R, od: &Option<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (ok:
    bool)
    requires
        route.wf(),
        old(b).n() >= x_draw(),
    ensures
        drawn_pool(final(p)@, old(p)@),
        ok ==> fresh_pool(final(p)@, route.view(), od_view(*od)),
        !ok ==> starved(old(p)@, route.view(), od_view(*od)),
        old(b).n() - final(b).n() <= x_draw(),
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
        tick(Tracked(b), 1);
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
            put_spare(p, j, s, Tracked(b));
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

} // verus!
