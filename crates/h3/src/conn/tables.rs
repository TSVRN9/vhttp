//! The stream tables: avl trees keyed by stream ID, viewed as maps.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use byteq::budget::{tick, Budget};

verus! {

// =============================================================================
// The stream tables: avl trees keyed by stream ID, viewed as maps
// =============================================================================

/// The map view of a table's entries, the later of two entries with one key winning (a search tree has none).
pub open spec fn mview<V>(s: Seq<(u64, V)>) -> Map<u64, V>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        mview(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// A table's map view.
pub open spec fn tv<V>(t: Tree<V>) -> Map<u64, V> {
    mview(seq(t))
}

/// A table: a search tree whose keys are all `r` mod 4 (a stream ID's type bits). So it holds at most `2^62` entries
/// (`lemma_keys_len`), within the `pow2(63)` that avl's `split`, `pop_min` and `join` require.
pub open spec fn tbl<V>(t: Tree<V>, r: u64) -> bool {
    &&& wf(t)
    &&& keys_mod(t, r)
}

/// Every key of `t` is `r` mod 4 (opaque: revealed only by the table's lemmas).
#[verifier::opaque]
pub open spec fn keys_mod<V>(t: Tree<V>, r: u64) -> bool {
    forall|i: int| 0 <= i < seq(t).len() ==> (#[trigger] seq(t)[i]).0 % 4 == r
}

pub proof fn lemma_mview_one<V>(k: u64, v: V)
    ensures
        mview(seq![(k, v)]) == Map::<u64, V>::empty().insert(k, v),
{
    let e = seq![(k, v)];
    assert(e.drop_last() =~= Seq::<(u64, V)>::empty());
    assert(mview(Seq::<(u64, V)>::empty()) == Map::<u64, V>::empty());
    assert(e.last() == (k, v));
}

pub proof fn lemma_mview_app<V>(x: Seq<(u64, V)>, y: Seq<(u64, V)>)
    ensures
        mview(x + y) == mview(x).union_prefer_right(mview(y)),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
        assert(mview(x).union_prefer_right(mview(y)) =~= mview(x));
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_mview_app(x, y.drop_last());
        assert(mview(x + y) =~= mview(x).union_prefer_right(mview(y)));
    }
}

pub proof fn lemma_mview_has<V>(s: Seq<(u64, V)>, k: u64)
    ensures
        mview(s).contains_key(k) <==> exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_mview_has(s.drop_last(), k);
        if exists|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k {
            let i = choose|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k;
            assert(s[i] == s.drop_last()[i]);
        }
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);
            }
        }
    }
}

/// In a sorted sequence, the map view holds each entry under its key.
pub proof fn lemma_mview_at<V>(s: Seq<(u64, V)>, i: int)
    requires
        sorted(s),
        0 <= i < s.len(),
    ensures
        mview(s).contains_key(s[i].0),
        mview(s)[s[i].0] == s[i].1,
    decreases s.len(),
{
    if i < s.len() - 1 {
        let d = s.drop_last();
        assert(d[i] == s[i]);
        assert(s[i].0 < s[s.len() - 1].0);
        assert(sorted(d)) by {
            assert forall|a: int, b: int| 0 <= a < b < d.len() implies #[trigger] d[a].0 < #[trigger] d[b].0 by {
                assert(d[a] == s[a] && d[b] == s[b]);
            }
        }
        lemma_mview_at(d, i);
    }
}

/// A sorted sequence whose keys are all `r` mod 4 has at most `2^62` entries: key `i` is at least `4·i`.
pub proof fn lemma_keys_len<V>(s: Seq<(u64, V)>, r: u64)
    requires
        sorted(s),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 % 4 == r,
    ensures
        s.len() <= pow2(62),
        s.len() < pow2(63),
{
    lemma2_to64();
    lemma2_to64_rest();
    if s.len() > 0 {
        lemma_key_ge(s, r, s.len() - 1);
    }
}

pub proof fn lemma_key_ge<V>(s: Seq<(u64, V)>, r: u64, i: int)
    requires
        sorted(s),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 % 4 == r,
        0 <= i < s.len(),
    ensures
        s[i].0 >= 4 * i,
    decreases i,
{
    if i > 0 {
        lemma_key_ge(s, r, i - 1);
        assert(s[i - 1].0 < s[i].0);
        assert(s[i - 1].0 % 4 == r && s[i].0 % 4 == r);
        lemma_step4(s[i - 1].0 as int, s[i].0 as int, i);
    }
}

/// Two numbers equal mod 4, in order: at least 4 apart.
proof fn lemma_step4(a: int, b: int, i: int)
    requires
        a < b,
        a % 4 == b % 4,
        a >= 4 * (i - 1),
    ensures
        b >= 4 * i,
{
}

/// A table holds fewer than `2^63` entries.
pub proof fn lemma_tbl_len<V>(t: Tree<V>, r: u64)
    requires
        tbl(t, r),
    ensures
        seq(t).len() <= pow2(62),
        seq(t).len() < pow2(63),
{
    reveal(keys_mod);
    lemma_wf_sorted(t);
    lemma_keys_len(seq(t), r);
}

/// A table split at `k`: two tables whose views make up `t`'s, `k` in neither unless at the front of the upper one.
pub proof fn lemma_split_tbl<V>(t: Tree<V>, a: Tree<V>, b: Tree<V>, k: u64, r: u64)
    requires
        tbl(t, r),
        wf(a),
        wf(b),
        seq(a) + seq(b) == seq(t),
        keys_lt(a, k),
        keys_ge(b, k),
    ensures
        tbl(a, r),
        tbl(b, r),
        tv(a).union_prefer_right(tv(b)) == tv(t),
        !tv(a).contains_key(k),
        !tv(t).contains_key(k) ==> keys_gt(b, k),
{
    reveal(keys_mod);
    let (sa, sb) = (seq(a), seq(b));
    assert forall|i: int| 0 <= i < sa.len() implies (#[trigger] sa[i]).0 % 4 == r by {
        assert(seq(t)[i] == sa[i]);
    }
    assert forall|i: int| 0 <= i < sb.len() implies (#[trigger] sb[i]).0 % 4 == r by {
        assert(seq(t)[sa.len() + i] == sb[i]);
    }
    lemma_mview_app(sa, sb);
    lemma_mview_has(sa, k);
    lemma_mview_has(seq(t), k);
    if !tv(t).contains_key(k) {
        assert forall|j: int| 0 <= j < sb.len() implies #[trigger] sb[j].0 > k by {
            assert(seq(t)[sa.len() + j] == sb[j]);
        }
    }
}

/// A sorted sequence's map view has one key per entry.
pub proof fn lemma_mview_len<V>(s: Seq<(u64, V)>)
    requires
        sorted(s),
    ensures
        mview(s).dom().len() == s.len(),
        mview(s).dom().finite(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(mview(s).dom() =~= Set::<u64>::empty());
    }
    if s.len() > 0 {
        let d = s.drop_last();
        assert(sorted(d)) by {
            assert forall|a: int, b: int| 0 <= a < b < d.len() implies #[trigger] d[a].0 < #[trigger] d[b].0 by {
                assert(d[a] == s[a] && d[b] == s[b]);
            }
        }
        lemma_mview_len(d);
        lemma_mview_has(d, s.last().0);
        assert(!mview(d).contains_key(s.last().0)) by {
            if mview(d).contains_key(s.last().0) {
                let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 == s.last().0;
                assert(d[i] == s[i]);
                assert(s[i].0 < s[s.len() - 1].0);
            }
        }
        assert(mview(s).dom() == mview(d).dom().insert(s.last().0));
    }
}

/// A table's map view has one key per entry.
pub proof fn lemma_tv_len<V>(t: Tree<V>)
    requires
        wf(t),
    ensures
        tv(t).dom().len() == seq(t).len(),
        tv(t).dom().finite(),
{
    lemma_wf_sorted(t);
    lemma_mview_len(seq(t));
}

/// `take`'s view: `t`'s first entry `(k, v)` popped from `b` (keys at least `k`), `k` in `t`, splits `t`'s view.
pub proof fn lemma_take<V>(t: Tree<V>, a: Tree<V>, b: Tree<V>, b2: Tree<V>, k: u64, k2: u64, v: V, r: u64)
    requires
        tbl(t, r),
        tv(t).contains_key(k),
        tbl(a, r),
        tbl(b, r),
        keys_lt(a, k),
        keys_ge(b, k),
        tv(a).union_prefer_right(tv(b)) == tv(t),
        !tv(a).contains_key(k),
        wf(b2),
        seq![(k2, v)] + seq(b2) == seq(b),
        keys_gt(b2, k2),
        keys_ge(b, k2),
    ensures
        k2 == k,
        v == tv(t)[k],
        tbl(b2, r),
        keys_gt(b2, k),
        tv(a).union_prefer_right(tv(b2)) == tv(t).remove(k),
{
    reveal(keys_mod);
    let (sb, sb2) = (seq(b), seq(b2));
    lemma_mview_app(seq![(k2, v)], sb2);
    lemma_mview_one(k2, v);
    assert(tv(b).contains_key(k));
    lemma_mview_has(sb, k);
    let i = choose|i: int| 0 <= i < sb.len() && (#[trigger] sb[i]).0 == k;
    assert(sb[0] == (k2, v));
    assert(sb[0].0 >= k);
    assert(sb[i].0 >= k2);
    assert forall|j: int| 0 <= j < sb2.len() implies (#[trigger] sb2[j]).0 % 4 == r by {
        assert(sb[j + 1] == sb2[j]);
    }
    lemma_mview_has(sb2, k);
    assert(!tv(b2).contains_key(k));
    assert(tv(a).union_prefer_right(tv(b2)) =~= tv(t).remove(k));
}

/// `put`'s view: `join(a, k, v, b)` of two tables around `k`, `k` being `r` mod 4.
pub proof fn lemma_put<V>(a: Tree<V>, k: u64, v: V, b: Tree<V>, j: Tree<V>, r: u64)
    requires
        tbl(a, r),
        tbl(b, r),
        keys_lt(a, k),
        keys_gt(b, k),
        k % 4 == r,
        seq(j) == seq(a) + seq![(k, v)] + seq(b),
    ensures
        forall|i: int| 0 <= i < seq(j).len() ==> (#[trigger] seq(j)[i]).0 % 4 == r,
        tv(j) == tv(a).union_prefer_right(tv(b)).insert(k, v),
{
    reveal(keys_mod);
    let (sa, sb, s) = (seq(a), seq(b), seq(j));
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).0 % 4 == r by {
        if i < sa.len() {
            assert(s[i] == sa[i]);
        } else if i > sa.len() {
            assert(s[i] == sb[i - sa.len() - 1]);
        }
    }
    lemma_mview_app(sa + seq![(k, v)], sb);
    lemma_mview_app(sa, seq![(k, v)]);
    lemma_mview_one(k, v);
    lemma_mview_has(sb, k);
    assert(!tv(b).contains_key(k)) by {
        if tv(b).contains_key(k) {
            let i = choose|i: int| 0 <= i < sb.len() && (#[trigger] sb[i]).0 == k;
        }
    }
    assert(tv(j) =~= tv(a).union_prefer_right(tv(b)).insert(k, v));
}

/// `put`'s size precondition: two tables around `k` (`r` mod 4) hold fewer than `2^63` entries with it.
pub proof fn lemma_put_len<V>(a: Tree<V>, k: u64, v: V, b: Tree<V>, r: u64)
    requires
        tbl(a, r),
        tbl(b, r),
        keys_lt(a, k),
        keys_gt(b, k),
        k % 4 == r,
    ensures
        seq(a).len() + seq(b).len() + 1 < pow2(63),
{
    reveal(keys_mod);
    lemma_wf_sorted(a);
    lemma_wf_sorted(b);
    let s = seq(a) + seq![(k, v)] + seq(b);
    lemma_sorted_concat(seq(a), (k, v), seq(b));
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).0 % 4 == r by {
        if i < seq(a).len() {
            assert(s[i] == seq(a)[i]);
        } else if i > seq(a).len() {
            assert(s[i] == seq(b)[i - seq(a).len() - 1]);
        }
    }
    lemma_keys_len(s, r);
}

/// The cost constant of `req_take_w` and `uni_take_w`: `split` (`c_split6()`), `first` and `pop_min`.
#[verifier::inline]
pub open spec fn c_take() -> nat {
    44
}

/// `take`'s split and first-key check: `b`'s first key is `k` exactly when `t` holds `k`.
pub proof fn lemma_take_hit<V>(t: Tree<V>, a: Tree<V>, b: Tree<V>, k: u64, r: u64, hit: bool)
    requires
        tbl(t, r),
        tbl(b, r),
        keys_ge(b, k),
        tv(a).union_prefer_right(tv(b)) == tv(t),
        !tv(a).contains_key(k),
        hit == (seq(b).len() > 0 && seq(b)[0].0 == k),
    ensures
        hit == tv(t).contains_key(k),
        tv(b).contains_key(k) == tv(t).contains_key(k),
{
    lemma_mview_has(seq(b), k);
    lemma_wf_sorted(b);
    if tv(b).contains_key(k) {
        let i = choose|i: int| 0 <= i < seq(b).len() && (#[trigger] seq(b)[i]).0 == k;
        if i > 0 {
            assert(seq(b)[0].0 < seq(b)[i].0);
        }
    }
    if hit {
        assert(seq(b)[0].0 == k);
    }
}

/// The stream tables' part of `H3Conn::wf`, opaque: revealed only by the fns that read or change a table.
#[verifier::opaque]
pub(super) open spec fn tables_ok(
    reqs: Tree<Box<ReqEntry>>,
    unis: Tree<Box<UniEntry>>,
    rhist: Map<u64, RHist>,
    uhist: Map<u64, UHist>,
    rstate: Map<u64, ReqState>,
    uset: Set<u64>,
) -> bool {
    &&& tbl(reqs, 0)
    &&& tbl(unis, 2)
    &&& reqs_ok(tv(reqs), rhist)
    &&& unis_ok(tv(unis), uhist)
    &&& req_dom(tv(reqs), rstate)
    &&& uni_dom(tv(unis), uset)
    &&& counts_ok(reqs, unis)
}

/// Ruling G1: at most `H3_MAX_PEER_STREAMS` request and `H3_MAX_PEER_UNI` uni streams are tracked (the transport's stream credit; the
/// entry points require it of a stream the connection does not track yet).
pub(super) open spec fn counts_ok(reqs: Tree<Box<ReqEntry>>, unis: Tree<Box<UniEntry>>) -> bool {
    &&& seq(reqs).len() <= H3_MAX_PEER_STREAMS
    &&& seq(unis).len() <= H3_MAX_PEER_UNI
}

/// `tables_ok`'s parts.
pub(super) proof fn lemma_tables_open(
    reqs: Tree<Box<ReqEntry>>,
    unis: Tree<Box<UniEntry>>,
    rhist: Map<u64, RHist>,
    uhist: Map<u64, UHist>,
    rstate: Map<u64, ReqState>,
    uset: Set<u64>,
)
    requires
        tables_ok(reqs, unis, rhist, uhist, rstate, uset),
    ensures
        tbl(reqs, 0),
        tbl(unis, 2),
        reqs_ok(tv(reqs), rhist),
        unis_ok(tv(unis), uhist),
        req_dom(tv(reqs), rstate),
        uni_dom(tv(unis), uset),
        counts_ok(reqs, unis),
        ht(reqs) <= tbl_h(),
        ht(unis) <= tbl_h(),
{
    reveal(tables_ok);
    lemma_tbl_h(reqs);
    lemma_tbl_h(unis);
}

/// `tables_ok` from its parts.
pub(super) proof fn lemma_tables_close(
    reqs: Tree<Box<ReqEntry>>,
    unis: Tree<Box<UniEntry>>,
    rhist: Map<u64, RHist>,
    uhist: Map<u64, UHist>,
    rstate: Map<u64, ReqState>,
    uset: Set<u64>,
)
    requires
        tbl(reqs, 0),
        tbl(unis, 2),
        reqs_ok(tv(reqs), rhist),
        unis_ok(tv(unis), uhist),
        req_dom(tv(reqs), rstate),
        uni_dom(tv(unis), uset),
        counts_ok(reqs, unis),
    ensures
        tables_ok(reqs, unis, rhist, uhist, rstate, uset),
{
    reveal(tables_ok);
}

/// The entry points' cost per level of the stream's table: the lookup (`c_get()`), a take (`c_take()`), and a put
/// (`c_join()`) or the two halves' join (`c_join2()`).
#[verifier::inline]
pub open spec fn c_map() -> nat {
    58
}

/// The height of the table stream `id` is looked up in.
pub open(super) spec fn ht_of(c: H3Conn, id: u64) -> nat {
    if id % 4 == 2 {
        ht(c.unis)
    } else {
        ht(c.reqs)
    }
}

/// The streams the connection tracks in the table stream `id` is looked up in: its uni streams for a client uni ID, else
/// its request streams.
pub open(super) spec fn tracked_of(c: H3Conn, id: u64) -> nat {
    if id % 4 == 2 {
        c.uset@.len()
    } else {
        c.rstate@.dom().len()
    }
}

/// The table height the entry points charge for (`ht_of`) is logarithmic in the streams the table holds: avl's
/// `lemma_height` over the map view, whose keys the mirrors `rstate` and `uset` are. So `c_map()·(ht_of + 1)` is the
/// spec's `L(n)`: `ht_of <= 2·log2(n + 1) + 1`.
pub proof fn lemma_ht_of(c: H3Conn, id: u64)
    requires
        c.wf(),
    ensures
        pow2(ht_of(c, id) / 2) <= tracked_of(c, id) + 1,
{
    lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
    reveal(req_dom);
    reveal(uni_dom);
    lemma_tv_len(c.reqs);
    lemma_tv_len(c.unis);
    lemma_height(c.reqs);
    lemma_height(c.unis);
    assert(c.rstate@.dom() == tv(c.reqs).dom());
}

/// What `request_data` and its parts ensure, their costs aside.
#[verifier::opaque]
pub(super) open spec fn req_done(c0: H3Conn, c1: H3Conn, o0: CapVec<Output>, o1: CapVec<Output>, id: u64, data: Seq<u8>, fin: bool) -> bool {
    &&& o1.wf()
    &&& o1.cap() == o0.cap()
    &&& o1@.len() <= o0@.len() + MAX_OUTS
    &&& step(c0, c1, o0@, o1@)
    &&& c1.goaways() == c0.goaways()
    &&& c1.peer_max == c0.peer_max
    &&& frame(c0, c1, Some(id))
    &&& req_call(c0, c1, id, data, fin, added(o0@, o1@))
    &&& c1.seen == c0.seen
    // Ruling H34F-R16: the stream is dropped (or, new, not kept) only once its FIN was seen (now or before).
    &&& !c1.req_known(id) && !c1.closed ==> fin || (c0.req_known(id) && c0.req_state(id)->0.fin_seen)
}

// =============================================================================
// The budget forms (FD-7): each fn above that returns a `Ghost<nat>` cost, with its cost taken from the budget.
// =============================================================================
/// `tbl_get` on the Budget API: the entry under key `k`, if any: `get_le`, then its key compared.
pub(super) fn tbl_get_b<'a, V>(t: &'a Tree<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<&'a V>)
    requires
        wf(*t),
        old(bud).n() >= c_get() * (ht(*t) + 1) + 1,
    ensures
        forall|z: nat| z >= byteq::avl::node_bytes::<V>() ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
        final(bud).asked() <= old(bud).asked(),
        (r is Some) == tv(*t).contains_key(k),
        r matches Some(v) ==> *v == tv(*t)[k],
        old(bud).n() - final(bud).n() <= c_get() * (ht(*t) + 1) + 1,
{
    tick(Tracked(bud), 1);
    let g = get_le_b(t, k, Tracked(bud));
    proof {
        lemma_wf_sorted(*t);
        lemma_mview_has(seq(*t), k);
    }
    match g {
        Some((key, v)) => {
            let ghost i = choose|i: int| #[trigger] last_le(seq(*t), k, i, key, *v);
            if key == k {
                proof {
                    lemma_mview_at(seq(*t), i);
                }
                Some(v)
            } else {
                proof {
                    let s = seq(*t);
                    assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).0 != k by {
                        if j < i {
                            assert(s[j].0 < s[i].0);
                        }
                    }
                }
                None
            }
        },
        None => {
            proof {
                let s = seq(*t);
                assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).0 != k by {
                    assert(s[j].0 > k);
                }
            }
            None
        },
    }
}

/// A table's height: at most 100 entries (`H3_MAX_PEER_STREAMS`).
pub open spec fn tbl_h() -> nat {
    13
}

/// A table's node, at most (rustc checks it at the end of mod.rs).
pub open spec fn tbl_node() -> nat {
    40
}

/// Taking an entry out of a table asks for at most.
pub open spec fn m_take() -> nat {
    tbl_node() * c_take() * (tbl_h() + 1)
}

/// Putting an entry back, or joining the two parts without it, asks for at most.
pub open spec fn m_put() -> nat {
    tbl_node() * c_join2() * (tbl_h() + 1)
}

/// One entry taken out and put back in a new box, or dropped.
pub open spec fn m_put_box() -> nat {
    m_take() + m_put() + REQ_BOX_BYTES as nat
}

/// `m_put_box()`'s value.
pub(super) proof fn lemma_m_put_box()
    ensures
        m_put_box() == 32_704,
{
    assert(m_put_box() == 32_704) by (compute_only);
}

/// The bytes asked for, from the units spent on a table of height at most `h`.
proof fn lemma_tbl_asked<V>(a: Budget, b: Budget, c: nat, h: nat)
    requires
        a.n() - b.n() <= c * (h + 1),
        forall|z: nat| z >= byteq::avl::node_bytes::<V>() ==> #[trigger] owed(b, z) <= owed(a, z),
    ensures
        byteq::avl::node_bytes::<V>() <= tbl_node() && h <= tbl_h() ==> b.asked() <= a.asked() + tbl_node() * c * (tbl_h() + 1),
{
    if byteq::avl::node_bytes::<V>() <= tbl_node() && h <= tbl_h() {
        assert(owed(b, tbl_node()) <= owed(a, tbl_node()));
        byteq::budget::lemma_owed_asked(a, b, tbl_node());
        assert(40 * (a.n() - b.n()) <= 40 * c * (13 + 1)) by (nonlinear_arith)
            requires
                a.n() - b.n() <= c * (h + 1),
                h <= 13,
        ;
    }
}

/// A table of at most 100 entries is at most `tbl_h()` high.
pub(super) proof fn lemma_tbl_h<V>(t: Tree<V>)
    requires
        wf(t),
        seq(t).len() <= 100,
    ensures
        ht(t) <= tbl_h(),
{
    lemma_height(t);
    if ht(t) >= 14 {
        assert(vstd::arithmetic::power2::pow2(7) == 128) by {
            vstd::arithmetic::power2::lemma2_to64();
        }
        if ht(t) / 2 > 7 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(7, ht(t) / 2);
        }
    }
}

/// Takes request stream `id`'s entry, if any, out of the table: the entries below it, the entry, and the entries above
/// it (`split`, then `pop_min` of the upper part when its first key is `id`).
// The popped key `k2` is read only by the proof.
#[allow(unused_variables)]
pub(super) fn req_take_w_b(t: Tree<Box<ReqEntry>>, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Tree<Box<ReqEntry>>, Option<Box<ReqEntry>>, Tree<Box<ReqEntry>>))
    requires
        old(bud).n() >= c_take() * (ht(t) + 1),
        tbl(t, 0),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() && ht(t) <= tbl_h() ==> final(bud).asked() <= old(bud).asked() + m_take(),
        tbl(r.0, 0),
        tbl(r.2, 0),
        keys_lt(r.0, id),
        keys_gt(r.2, id),
        ht(r.0) <= ht(t),
        ht(r.2) <= ht(t),
        (r.1 is Some) == tv(t).contains_key(id),
        r.1 matches Some(e) ==> e == tv(t)[id],
        tv(r.0).union_prefer_right(tv(r.2)) == tv(t).remove(id),
        seq(r.0).len() + seq(r.2).len() + (if r.1 is Some { 1int } else { 0int }) == seq(t).len(),
        old(bud).n() - final(bud).n() <= c_take() * (ht(t) + 1),
{
    let ghost h0 = ht(t);
    let ghost t0 = t;
    let ghost bs0 = bud.n();
    proof {
        lemma_tbl_sizes();
    }
    proof {
        lemma_tbl_len(t0, 0);
        assert(c_split6() == 37 && c_first() == 1 && c_pop() == 6);
    }
    let (a, b) = split_b(t, id, Tracked(bud));
    let ghost c1: nat = if bs0 - bud.n() > 0 { (bs0 - bud.n()) as nat } else { 0 };
    proof {
        lemma_split_cost(t0, a, b, c1);
        lemma_split_tbl(t0, a, b, id, 0);
    }
    let f = first_b(&b, Tracked(bud));
    let hit = match f {
        Some((k, _)) => k == id,
        None => false,
    };
    proof {
        lemma_take_hit(t0, a, b, id, 0, hit);
    }
    if hit {
        let ghost b0 = b;
        let (b2, k2, e) = pop_min_b(b, Tracked(bud));
        proof {
            lemma_tbl_asked::<Box<ReqEntry>>(*old(bud), *bud, c_take(), h0);
            lemma_take(t0, a, b0, b2, id, k2, e, 0);
            assert(seq(b0).len() == 1 + seq(b2).len());
        }
        (a, Some(e), b2)
    } else {
        proof {
            lemma_tbl_asked::<Box<ReqEntry>>(*old(bud), *bud, c_take(), h0);
            assert(tv(t0).remove(id) =~= tv(t0));
            lemma_split_tbl(t0, a, b, id, 0);
        }
        (a, None, b)
    }
}

/// Puts request entry `e` back between the tables `lo` and `hi` (`join`), `h` bounding their heights.
pub(super) fn req_put_w_b(lo: Tree<Box<ReqEntry>>, e: Box<ReqEntry>, hi: Tree<Box<ReqEntry>>, Ghost(h): Ghost<nat>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<Box<ReqEntry>>)
    requires
        old(bud).n() >= c_join() * (h + 1),
        tbl(lo, 0),
        tbl(hi, 0),
        keys_lt(lo, e.id),
        keys_gt(hi, e.id),
        e.id % 4 == 0,
        ht(lo) <= h,
        ht(hi) <= h,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() && h <= tbl_h() ==> final(bud).asked() <= old(bud).asked() + m_put(),
        tbl(r, 0),
        tv(r) == tv(lo).union_prefer_right(tv(hi)).insert(e.id, e),
        seq(r).len() == seq(lo).len() + seq(hi).len() + 1,
        old(bud).n() - final(bud).n() <= c_join() * (h + 1),
{
    let ghost (a, b) = (lo, hi);
    proof {
        lemma_tbl_sizes();
    }
    let k = e.id;
    proof {
        lemma_put_len(a, k, e, b, 0);
    }
    let ghost ev = e;
    let j = join_b(lo, k, e, hi, Tracked(bud));
    proof {
        assert(c_join() * (h + 1) <= c_join2() * (h + 1)) by (nonlinear_arith)
            requires
                c_join() <= c_join2(),
        ;
        lemma_tbl_asked::<Box<ReqEntry>>(*old(bud), *bud, c_join2(), h);
        reveal(keys_mod);
        lemma_put(a, k, ev, b, j, 0);
    }
    j
}

/// `uni`'s `req_take_w`.
// The popped key `k2` is read only by the proof.
#[allow(unused_variables)]
pub(super) fn uni_take_w_b(t: Tree<Box<UniEntry>>, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Tree<Box<UniEntry>>, Option<Box<UniEntry>>, Tree<Box<UniEntry>>))
    requires
        old(bud).n() >= c_take() * (ht(t) + 1),
        tbl(t, 2),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() && ht(t) <= tbl_h() ==> final(bud).asked() <= old(bud).asked() + m_take(),
        tbl(r.0, 2),
        tbl(r.2, 2),
        keys_lt(r.0, id),
        keys_gt(r.2, id),
        ht(r.0) <= ht(t),
        ht(r.2) <= ht(t),
        (r.1 is Some) == tv(t).contains_key(id),
        r.1 matches Some(e) ==> e == tv(t)[id],
        tv(r.0).union_prefer_right(tv(r.2)) == tv(t).remove(id),
        seq(r.0).len() + seq(r.2).len() + (if r.1 is Some { 1int } else { 0int }) == seq(t).len(),
        old(bud).n() - final(bud).n() <= c_take() * (ht(t) + 1),
{
    let ghost h0 = ht(t);
    let ghost t0 = t;
    let ghost bs0 = bud.n();
    proof {
        lemma_tbl_sizes();
    }
    proof {
        lemma_tbl_len(t0, 2);
        assert(c_split6() == 37 && c_first() == 1 && c_pop() == 6);
    }
    let (a, b) = split_b(t, id, Tracked(bud));
    let ghost c1: nat = if bs0 - bud.n() > 0 { (bs0 - bud.n()) as nat } else { 0 };
    proof {
        lemma_split_cost(t0, a, b, c1);
        lemma_split_tbl(t0, a, b, id, 2);
    }
    let f = first_b(&b, Tracked(bud));
    let hit = match f {
        Some((k, _)) => k == id,
        None => false,
    };
    proof {
        lemma_take_hit(t0, a, b, id, 2, hit);
    }
    if hit {
        let ghost b0 = b;
        let (b2, k2, e) = pop_min_b(b, Tracked(bud));
        proof {
            lemma_tbl_asked::<Box<UniEntry>>(*old(bud), *bud, c_take(), h0);
            lemma_take(t0, a, b0, b2, id, k2, e, 2);
            assert(seq(b0).len() == 1 + seq(b2).len());
        }
        (a, Some(e), b2)
    } else {
        proof {
            lemma_tbl_asked::<Box<UniEntry>>(*old(bud), *bud, c_take(), h0);
            assert(tv(t0).remove(id) =~= tv(t0));
            lemma_split_tbl(t0, a, b, id, 2);
        }
        (a, None, b)
    }
}

/// `uni`'s `req_put_w`.
pub(super) fn uni_put_w_b(lo: Tree<Box<UniEntry>>, e: Box<UniEntry>, hi: Tree<Box<UniEntry>>, Ghost(h): Ghost<nat>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<Box<UniEntry>>)
    requires
        old(bud).n() >= c_join() * (h + 1),
        tbl(lo, 2),
        tbl(hi, 2),
        keys_lt(lo, e.id),
        keys_gt(hi, e.id),
        e.id % 4 == 2,
        ht(lo) <= h,
        ht(hi) <= h,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() && h <= tbl_h() ==> final(bud).asked() <= old(bud).asked() + m_put(),
        tbl(r, 2),
        tv(r) == tv(lo).union_prefer_right(tv(hi)).insert(e.id, e),
        seq(r).len() == seq(lo).len() + seq(hi).len() + 1,
        old(bud).n() - final(bud).n() <= c_join() * (h + 1),
{
    let ghost (a, b) = (lo, hi);
    proof {
        lemma_tbl_sizes();
    }
    let k = e.id;
    proof {
        lemma_put_len(a, k, e, b, 2);
    }
    let ghost ev = e;
    let j = join_b(lo, k, e, hi, Tracked(bud));
    proof {
        assert(c_join() * (h + 1) <= c_join2() * (h + 1)) by (nonlinear_arith)
            requires
                c_join() <= c_join2(),
        ;
        lemma_tbl_asked::<Box<UniEntry>>(*old(bud), *bud, c_join2(), h);
        reveal(keys_mod);
        lemma_put(a, k, ev, b, j, 2);
    }
    j
}

/// The two tables around a taken entry, joined again without it (`join2`), `h` bounding their heights.
pub(super) fn tbl_join_b<V>(lo: Tree<V>, hi: Tree<V>, Ghost(k): Ghost<u64>, Ghost(r): Ghost<u64>, Ghost(h): Ghost<nat>, Tracked(bud): Tracked<&mut Budget>) -> (res: Tree<V>)
    requires
        old(bud).n() >= c_join2() * (h + 1),
        tbl(lo, r),
        tbl(hi, r),
        keys_lt(lo, k),
        keys_gt(hi, k),
        k % 4 == r,
        ht(lo) <= h,
        ht(hi) <= h,
    ensures
        byteq::avl::node_bytes::<V>() <= tbl_node() && h <= tbl_h() ==> final(bud).asked() <= old(bud).asked() + m_put(),
        forall|z: nat| z >= byteq::avl::node_bytes::<V>() ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
        tbl(res, r),
        tv(res) == tv(lo).union_prefer_right(tv(hi)),
        seq(res).len() == seq(lo).len() + seq(hi).len(),
        old(bud).n() - final(bud).n() <= c_join2() * (h + 1),
{
    proof {
        reveal(keys_mod);
    }
    let ghost (a, b) = (lo, hi);
    proof {
        lemma_put_len(a, k, arbitrary(), b, r);
        assert forall|i: int, j: int| 0 <= i < seq(a).len() && 0 <= j < seq(b).len() implies #[trigger] seq(a)[i].0
            < #[trigger] seq(b)[j].0 by {
            assert(seq(a)[i].0 < k && seq(b)[j].0 > k);
        }
    }
    let j = join2_b(lo, hi, Tracked(bud));
    proof {
        lemma_tbl_asked::<V>(*old(bud), *bud, c_join2(), h);
        let s = seq(j);
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).0 % 4 == r by {
            if i < seq(a).len() {
                assert(s[i] == seq(a)[i]);
            } else {
                assert(s[i] == seq(b)[i - seq(a).len()]);
            }
        }
        lemma_mview_app(seq(a), seq(b));
    }
    j
}

} // verus!
