//! ruling POLLC-R1: the streams' pending index (docs/rca/2026-12-13-poll-window-starvation.md). Two sets of stream ids
//! on `byteq::avl` (`Tree<()>`), kept exact by the map at every entry change (`EntryMap::em_swap*`): `ctl`, the entries
//! with a control frame or owed STREAM data whatever the credit (`ent_ctl`), and `dat`, those with new bytes within
//! their own credit (`ent_dat`). `poll_frames_b` picks from them in O(log n), as quinn's `StreamsState::pending` queue
//! and quiche's `flushable` / `reset` / `stopped` / `almost_full` sets do, so a pending frame never waits behind a
//! scan window. Each set holds at most one id per entry (`lemma_ix_len`), so its height is within `map_ht()`.
// Ghost-only bindings (a popped key) are unused in a plain `cargo build`.
#![allow(unused_variables)]
use super::*;
use crate::avl;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;

verus! {

/// The entry owes a control frame: RESET_STREAM, STOP_SENDING or MAX_STREAM_DATA (RFC 9000 §3.1, §3.5, §4.1).
pub(super) open spec fn ent_ctl(e: Entry) -> bool {
    ||| (e.send matches Some(p) && p.pending_reset_spec() is Some)
    ||| (e.recv matches Some(r) && (r.pending_stop_spec() is Some || r.pending_credit_spec() is Some))
}

/// The entry owes STREAM data whatever the credit: a lost range or a lone FIN (RFC 9000 §13.3).
pub(super) open spec fn ent_own(e: Entry) -> bool {
    e.send matches Some(p) && p.data_owed_spec()
}

/// The entry has new STREAM bytes within its own credit (`SendStream::dat_due_spec`).
pub(super) open spec fn ent_dat(e: Entry) -> bool {
    e.send matches Some(p) && p.dat_due_spec()
}

/// Set `kind`'s membership: 0 `ent_ctl`, 1 `ent_own`, else `ent_dat`.
pub(super) open spec fn ent_due(e: Entry, kind: int) -> bool {
    if kind == 0 {
        ent_ctl(e)
    } else if kind == 1 {
        ent_own(e)
    } else {
        ent_dat(e)
    }
}

/// An entry due in no set.
pub(super) open spec fn ent_idle(e: Entry) -> bool {
    !ent_ctl(e) && !ent_own(e) && !ent_dat(e)
}

/// `(ent_ctl(e), ent_own(e), ent_dat(e))`, O(1).
pub(super) fn ent_bits(e: &Entry) -> (r: (bool, bool, bool))
    requires
        ent_ok(*e),
    ensures
        r.0 == ent_ctl(*e),
        r.1 == ent_own(*e),
        r.2 == ent_dat(*e),
{
    let (sr, so, sd) = match &e.send {
        Some(p) => p.due_bits(),
        None => (false, false, false),
    };
    let rc = match &e.recv {
        Some(r) => r.pending_stop().is_some() || r.pending_credit().is_some(),
        None => false,
    };
    (sr || rc, so, sd)
}

/// `t` holds exactly the ids of `s`'s entries due by kind `kind`.
pub(super) open spec fn ix_exact(s: Seq<Entry>, t: avl::Tree<()>, kind: int) -> bool {
    &&& avl::wf(t)
    &&& forall|i: int| 0 <= i < s.len() ==> (avl::has_key(t, (#[trigger] s[i]).id) <==> ent_due(s[i], kind))
    &&& forall|k: u64| #[trigger] avl::has_key(t, k) ==> has_id(s, k)
}

/// The ids strictly increase (`EntryMap::lemma_wf`).
pub(super) open spec fn ids_inc(s: Seq<Entry>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i].id < s[j].id
}

/// A set holds at most one key per entry.
pub(super) proof fn lemma_ix_len(s: Seq<Entry>, t: avl::Tree<()>, kind: int)
    requires
        ix_exact(s, t, kind),
        ids_inc(s),
    ensures
        avl::seq(t).len() <= s.len(),
{
    let st = avl::seq(t);
    avl::lemma_wf_sorted(t);
    let ks = st.map_values(|p: (u64, ())| p.0);
    let is = s.map_values(|e: Entry| e.id);
    assert(ks.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < ks.len() && 0 <= b < ks.len() && a != b implies ks[a] != ks[b] by {
            if a < b {
                assert(st[a].0 < st[b].0);
            } else {
                assert(st[b].0 < st[a].0);
            }
        }
    }
    assert(is.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < is.len() && 0 <= b < is.len() && a != b implies is[a] != is[b] by {
            if a < b {
                assert(s[a].id < s[b].id);
            } else {
                assert(s[b].id < s[a].id);
            }
        }
    }
    ks.unique_seq_to_set();
    is.unique_seq_to_set();
    assert(ks.to_set().subset_of(is.to_set())) by {
        assert forall|x: u64| ks.to_set().contains(x) implies is.to_set().contains(x) by {
            let a = choose|a: int| 0 <= a < ks.len() && ks[a] == x;
            assert(st[a].0 == x);
            assert(avl::has_key(t, x));
            let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == x;
            assert(is[j] == x);
        }
    }
    vstd::set_lib::lemma_len_subset(ks.to_set(), is.to_set());
}

/// Entry `i` replaced by `e1` (same id), the sets updated at its id: still exact.
pub(super) proof fn lemma_ix_swap(s0: Seq<Entry>, t0: avl::Tree<()>, t1: avl::Tree<()>, i: int, e1: Entry, kind: int)
    requires
        ix_exact(s0, t0, kind),
        ids_inc(s0),
        avl::wf(t1),
        0 <= i < s0.len(),
        e1.id == s0[i].id,
        forall|x: u64| x != s0[i].id ==> (#[trigger] avl::has_key(t1, x) == avl::has_key(t0, x)),
        avl::has_key(t1, s0[i].id) == ent_due(e1, kind),
    ensures
        ix_exact(s0.update(i, e1), t1, kind),
{
    let s1 = s0.update(i, e1);
    assert forall|j: int| 0 <= j < s1.len() implies (avl::has_key(t1, (#[trigger] s1[j]).id) <==> ent_due(s1[j], kind)) by {
        if j != i {
            assert(s1[j] == s0[j]);
            if j < i {
                assert(s0[j].id < s0[i].id);
            } else {
                assert(s0[i].id < s0[j].id);
            }
        }
    }
    assert forall|k: u64| #[trigger] avl::has_key(t1, k) implies has_id(s1, k) by {
        if k == s0[i].id {
            assert(s1[i].id == k);
        } else {
            assert(has_id(s0, k));
            let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).id == k;
            assert(j != i);
            assert(s1[j].id == k);
        }
    }
}

/// An idle entry whose id is new inserted at `r`: the sets unchanged are still exact.
pub(super) proof fn lemma_ix_insert(s0: Seq<Entry>, t: avl::Tree<()>, r: int, e: Entry, kind: int)
    requires
        ix_exact(s0, t, kind),
        0 <= r <= s0.len(),
        !has_id(s0, e.id),
        !ent_due(e, kind),
    ensures
        ix_exact(s0.insert(r, e), t, kind),
{
    let s1 = s0.insert(r, e);
    assert(!avl::has_key(t, e.id));
    assert forall|j: int| 0 <= j < s1.len() implies (avl::has_key(t, (#[trigger] s1[j]).id) <==> ent_due(s1[j], kind)) by {
        if j < r {
            assert(s1[j] == s0[j]);
        } else if j > r {
            assert(s1[j] == s0[j - 1]);
        }
    }
    assert forall|k: u64| #[trigger] avl::has_key(t, k) implies has_id(s1, k) by {
        let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).id == k;
        if j < r {
            assert(s1[j] == s0[j]);
        } else {
            assert(s1[j + 1] == s0[j]);
        }
    }
}

/// An entry whose id is new inserted at `r`, the sets gaining its id where it is due: exact.
pub(super) proof fn lemma_ix_insert_due(s0: Seq<Entry>, t0: avl::Tree<()>, t1: avl::Tree<()>, r: int, e: Entry, kind: int)
    requires
        ix_exact(s0, t0, kind),
        avl::wf(t1),
        0 <= r <= s0.len(),
        !has_id(s0, e.id),
        forall|x: u64| x != e.id ==> (#[trigger] avl::has_key(t1, x) == avl::has_key(t0, x)),
        avl::has_key(t1, e.id) == ent_due(e, kind),
    ensures
        ix_exact(s0.insert(r, e), t1, kind),
{
    let s1 = s0.insert(r, e);
    assert forall|j: int| 0 <= j < s1.len() implies (avl::has_key(t1, (#[trigger] s1[j]).id) <==> ent_due(s1[j], kind)) by {
        if j < r {
            assert(s1[j] == s0[j]);
        } else if j > r {
            assert(s1[j] == s0[j - 1]);
        }
    }
    assert forall|k: u64| #[trigger] avl::has_key(t1, k) implies has_id(s1, k) by {
        if k == e.id {
            assert(s1[r].id == k);
        } else {
            let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).id == k;
            if j < r {
                assert(s1[j] == s0[j]);
            } else {
                assert(s1[j + 1] == s0[j]);
            }
        }
    }
}

/// An idle entry removed: the sets unchanged are still exact.
pub(super) proof fn lemma_ix_remove(s0: Seq<Entry>, t: avl::Tree<()>, i: int, kind: int)
    requires
        ix_exact(s0, t, kind),
        ids_inc(s0),
        0 <= i < s0.len(),
        !ent_due(s0[i], kind),
    ensures
        ix_exact(s0.remove(i), t, kind),
{
    let s1 = s0.remove(i);
    assert forall|j: int| 0 <= j < s1.len() implies (avl::has_key(t, (#[trigger] s1[j]).id) <==> ent_due(s1[j], kind)) by {
        if j < i {
            assert(s1[j] == s0[j]);
        } else {
            assert(s1[j] == s0[j + 1]);
        }
    }
    assert forall|k: u64| #[trigger] avl::has_key(t, k) implies has_id(s1, k) by {
        let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).id == k;
        assert(j != i);
        if j < i {
            assert(s1[j] == s0[j]);
        } else {
            assert(s1[j - 1] == s0[j]);
        }
    }
}

/// One set update: `avl::insert_b` or a removal (`split`, `pop_min`, `join2`), within a removal's cost.
pub open spec fn c_ixu() -> nat {
    c_rm()
}

/// The facts a set of at most `max_entries()` keys gives its operations.
proof fn lemma_ix_small(t: avl::Tree<()>)
    requires
        avl::wf(t),
        avl::seq(t).len() <= max_entries(),
    ensures
        avl::ht(t) <= map_ht(),
        avl::seq(t).len() + 1 < pow2(63),
        avl::sorted(avl::seq(t)),
{
    lemma_map_ht(t);
    avl::lemma_wf_sorted(t);
    lemma2_to64();
    lemma2_to64_rest();
    assert(max_entries() == 111) by (compute_only);
}

/// A split at a key present: the upper half starts with it.
proof fn lemma_ix_split_head(s0: Seq<(u64, ())>, a: avl::Tree<()>, b: avl::Tree<()>, k: u64)
    requires
        avl::sorted(s0),
        avl::seq_has(s0, k),
        avl::seq(a) + avl::seq(b) == s0,
        avl::keys_lt(a, k),
        avl::keys_ge(b, k),
    ensures
        avl::seq(b).len() > 0,
        avl::seq(b)[0].0 == k,
{
    let (sa, sb) = (avl::seq(a), avl::seq(b));
    let na = sa.len() as int;
    let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).0 == k;
    if j < na {
        assert(s0[j] == sa[j]);
    }
    assert(s0[j] == sb[j - na]);
    if j > na {
        assert(s0[na] == sb[0]);
        assert(s0[na].0 < s0[j].0);
    }
}

/// A removal's halves: `k` heads the upper one, every key of `a` below it and of `b2` above it.
proof fn lemma_ix_rm_keys(s0: Seq<(u64, ())>, a: avl::Tree<()>, b: avl::Tree<()>, b2: avl::Tree<()>, k: u64, k2: u64)
    requires
        avl::sorted(s0),
        avl::seq_has(s0, k),
        avl::seq(a) + avl::seq(b) == s0,
        avl::keys_lt(a, k),
        avl::keys_ge(b, k),
        avl::seq(b).len() > 0 ==> seq![(k2, ())] + avl::seq(b2) == avl::seq(b),
        avl::seq(b).len() > 0 ==> avl::keys_gt(b2, k2),
    ensures
        avl::seq(b).len() > 0,
        k2 == k,
        avl::keys_ge(b2, k),
        s0 == avl::seq(a) + seq![(k, ())] + avl::seq(b2),
        forall|x: u64| avl::seq_has(avl::seq(a) + avl::seq(b2), x) == (avl::seq_has(s0, x) && x != k),
{
    let (sa, sb, sb2) = (avl::seq(a), avl::seq(b), avl::seq(b2));
    let na = sa.len() as int;
    let j = choose|j: int| 0 <= j < s0.len() && (#[trigger] s0[j]).0 == k;
    if j < na {
        assert(s0[j] == sa[j]);
    }
    assert(sb.len() > 0);
    assert(s0[na] == sb[0]);
    if j > na {
        assert(s0[na].0 < s0[j].0);
    }
    assert(sb[0].0 == k);
    assert(k2 == k);
    assert(s0 =~= sa + seq![(k, ())] + sb2);
    let s2 = sa + sb2;
    assert forall|x: u64| avl::seq_has(s2, x) == (avl::seq_has(s0, x) && x != k) by {
        if avl::seq_has(s2, x) {
            let m = choose|m: int| 0 <= m < s2.len() && (#[trigger] s2[m]).0 == x;
            if m < na {
                assert(s0[m] == s2[m]);
                assert(sa[m].0 < k);
            } else {
                assert(s0[m + 1] == s2[m]);
                assert(sb2[m - na].0 > k);
            }
        }
        if avl::seq_has(s0, x) && x != k {
            let m = choose|m: int| 0 <= m < s0.len() && (#[trigger] s0[m]).0 == x;
            if m < na {
                assert(s2[m] == s0[m]);
            } else {
                assert(m != na);
                assert(s2[m - 1] == s0[m]);
            }
        }
    }
}

/// Removes `k` from the set `t`: `split` at it, `pop_min` of the upper half (`k`), `join2` of the rest.
pub(super) fn ix_rm_b(t: &mut avl::Tree<()>, k: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        avl::wf(*old(t)),
        avl::has_key(*old(t), k),
        avl::seq(*old(t)).len() <= max_entries(),
        old(bud).n() >= c_ixu(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == (avl::has_key(*old(t), x) && x != k),
        avl::seq(*final(t)).len() + 1 == avl::seq(*old(t)).len(),
        old(bud).n() - final(bud).n() <= c_ixu(),
        final(bud).asked() <= old(bud).asked() + avl::node_bytes::<()>(),
{
    let ghost t0 = *t;
    let ghost s0 = avl::seq(t0);
    proof {
        lemma_ix_small(t0);
        lemma_hc(avl::c_split6(), avl::ht(t0) as int);
        lemma_rm_sum();
    }
    let t1 = t.take();
    proof {
        assert(t1 == t0);
    }
    let (a, b) = avl::split_b(t1, k, Tracked(bud));
    proof {
        avl::lemma_split_cost(t0, a, b, avl::c_join() * (avl::ht(a) + avl::ht(b) + 4 * (avl::ht(t0) + 1)) + avl::c_split()
            * (avl::ht(t0) + 1));
        lemma_ix_split_head(s0, a, b, k);
        lemma_hc(avl::c_pop(), avl::ht(b) as int);
    }
    let (b2, k2, v) = avl::pop_min_b(b, Tracked(bud));
    proof {
        lemma_ix_rm_keys(s0, a, b, b2, k, k2);
        avl::lemma_join2_order(a, b2, k);
        lemma_hc2(avl::c_join2(), avl::ht(a) as int, avl::ht(b2) as int);
    }
    let t2 = avl::join2_b(a, b2, Tracked(bud));
    *t = t2;
}

/// `ix_rm_b` with its cost as a ghost result.
pub(super) fn ix_rm(t: &mut avl::Tree<()>, k: u64) -> (r: Ghost<nat>)
    requires
        avl::wf(*old(t)),
        avl::has_key(*old(t), k),
        avl::seq(*old(t)).len() <= max_entries(),
    ensures
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == (avl::has_key(*old(t), x) && x != k),
        avl::seq(*final(t)).len() + 1 == avl::seq(*old(t)).len(),
        r@ <= c_ixu(),
{
    let ghost t0 = *t;
    let ghost s0 = avl::seq(t0);
    proof {
        lemma_ix_small(t0);
    }
    let t1 = t.take();
    proof {
        assert(t1 == t0);
    }
    let (a, b, Ghost(cs)) = avl::split(t1, k);
    proof {
        avl::lemma_split_cost(t0, a, b, cs);
        lemma_ix_split_head(s0, a, b, k);
    }
    let (b2, k2, v, Ghost(cp)) = avl::pop_min(b);
    proof {
        lemma_ix_rm_keys(s0, a, b, b2, k, k2);
        avl::lemma_join2_order(a, b2, k);
    }
    let (t2, Ghost(cj)) = avl::join2(a, b2);
    *t = t2;
    proof {
        assert(cs + cp + cj <= c_ixu()) by (nonlinear_arith)
            requires
                cs <= avl::c_split6() * (avl::ht(t0) + 1),
                cp <= avl::c_pop() * (avl::ht(b) + 1),
                cj <= avl::c_join2() * (vstd::math::max(avl::ht(a) as int, avl::ht(b2) as int) + 1),
                avl::ht(t0) <= map_ht(),
                avl::ht(a) <= map_ht(),
                avl::ht(b) <= map_ht(),
                avl::ht(b2) <= map_ht(),
                c_ixu() == (avl::c_split6() + avl::c_pop() + avl::c_join2()) * (map_ht() + 1),
        ;
    }
    Ghost(cs + cp + cj)
}

/// Inserts `k` (absent) into the set `t`: `avl::insert_b`.
pub(super) fn ix_ins_b(t: &mut avl::Tree<()>, k: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        avl::wf(*old(t)),
        !avl::has_key(*old(t), k),
        avl::seq(*old(t)).len() <= max_entries(),
        old(bud).n() >= c_ixu(),
    ensures
        final(bud).asked() <= old(bud).asked() + node_bytes::<()>(),
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == (avl::has_key(*old(t), x) || x == k),
        avl::seq(*final(t)).len() == avl::seq(*old(t)).len() + 1,
        old(bud).n() - final(bud).n() <= c_ixu(),
        final(bud).asked() <= old(bud).asked() + avl::node_bytes::<()>(),
{
    let ghost t0 = *t;
    proof {
        lemma_ix_small(t0);
        assert(avl::c_ins() * (avl::ht(t0) + 1) <= c_ixu()) by (nonlinear_arith)
            requires
                avl::ht(t0) <= map_ht(),
                avl::c_ins() == 19,
                c_ixu() == (avl::c_split6() + avl::c_pop() + avl::c_join2()) * (map_ht() + 1),
                avl::c_split6() == 37,
        ;
    }
    let t1 = t.take();
    proof {
        assert(t1 == t0);
    }
    let t2 = avl::insert_b(t1, k, (), Tracked(bud));
    *t = t2;
}

/// A split at an absent key: every key of the upper half is above it.
proof fn lemma_ix_split_above(s0: Seq<(u64, ())>, a: avl::Tree<()>, b: avl::Tree<()>, k: u64)
    requires
        !avl::seq_has(s0, k),
        avl::seq(a) + avl::seq(b) == s0,
        avl::keys_ge(b, k),
    ensures
        forall|j: int| 0 <= j < avl::seq(b).len() ==> #[trigger] avl::seq(b)[j].0 > k,
{
    let (sa, sb) = (avl::seq(a), avl::seq(b));
    assert forall|j: int| 0 <= j < sb.len() implies #[trigger] sb[j].0 > k by {
        assert(s0[sa.len() + j] == sb[j]);
    }
}

/// `join` of a split's halves around the absent key: the keys gain it.
proof fn lemma_ix_join_keys(s0: Seq<(u64, ())>, a: avl::Tree<()>, b: avl::Tree<()>, t2: avl::Tree<()>, k: u64)
    requires
        avl::seq(a) + avl::seq(b) == s0,
        avl::seq(t2) == avl::seq(a) + seq![(k, ())] + avl::seq(b),
    ensures
        forall|x: u64| #[trigger] avl::has_key(t2, x) == (avl::seq_has(s0, x) || x == k),
{
    let (sa, sb, s2) = (avl::seq(a), avl::seq(b), avl::seq(t2));
    assert forall|x: u64| #[trigger] avl::has_key(t2, x) == (avl::seq_has(s0, x) || x == k) by {
        if avl::has_key(t2, x) && x != k {
            let m = choose|m: int| 0 <= m < s2.len() && (#[trigger] s2[m]).0 == x;
            if m < sa.len() {
                assert(s0[m] == s2[m]);
            } else {
                assert(m != sa.len());
                assert(s0[m - 1] == s2[m]);
            }
        }
        if avl::seq_has(s0, x) {
            let m = choose|m: int| 0 <= m < s0.len() && (#[trigger] s0[m]).0 == x;
            if m < sa.len() {
                assert(s2[m] == s0[m]);
            } else {
                assert(s2[m + 1] == s0[m]);
            }
        }
        if x == k {
            assert(s2[sa.len() as int].0 == k);
        }
    }
}

/// `ix_ins_b` with its cost as a ghost result: `split` at `k`, `join` around it.
pub(super) fn ix_ins(t: &mut avl::Tree<()>, k: u64) -> (r: Ghost<nat>)
    requires
        avl::wf(*old(t)),
        !avl::has_key(*old(t), k),
        avl::seq(*old(t)).len() <= max_entries(),
    ensures
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == (avl::has_key(*old(t), x) || x == k),
        avl::seq(*final(t)).len() == avl::seq(*old(t)).len() + 1,
        r@ <= c_ixu(),
{
    let ghost t0 = *t;
    let ghost s0 = avl::seq(t0);
    proof {
        lemma_ix_small(t0);
    }
    let t1 = t.take();
    proof {
        assert(t1 == t0);
    }
    let (a, b, Ghost(cs)) = avl::split(t1, k);
    proof {
        avl::lemma_split_cost(t0, a, b, cs);
        lemma_ix_split_above(s0, a, b, k);
    }
    let (t2, Ghost(cj)) = avl::join(a, k, (), b);
    *t = t2;
    proof {
        lemma_ix_join_keys(s0, a, b, t2, k);
        assert(cs + cj <= c_ixu()) by (nonlinear_arith)
            requires
                cs <= avl::c_split6() * (avl::ht(t0) + 1),
                cj <= avl::c_join() * (vstd::math::abs(avl::ht(a) - avl::ht(b)) + 1),
                avl::ht(t0) <= map_ht(),
                avl::ht(a) <= map_ht(),
                avl::ht(b) <= map_ht(),
                c_ixu() == (avl::c_split6() + avl::c_pop() + avl::c_join2()) * (map_ht() + 1),
                avl::c_join() == 6,
                avl::c_pop() == 6,
        ;
    }
    Ghost(cs + cj)
}

/// Sets `k`'s membership in `t` to `due`, given it is `was`: nothing, an insert or a removal.
pub(super) fn ix_set_b(t: &mut avl::Tree<()>, k: u64, was: bool, due: bool, Tracked(bud): Tracked<&mut Budget>)
    requires
        avl::wf(*old(t)),
        avl::has_key(*old(t), k) == was,
        avl::seq(*old(t)).len() <= max_entries(),
        old(bud).n() >= c_ixu(),
    ensures
        final(bud).asked() <= old(bud).asked() + node_bytes::<()>(),
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == if x == k {
            due
        } else {
            avl::has_key(*old(t), x)
        },
        old(bud).n() - final(bud).n() <= c_ixu(),
        final(bud).asked() <= old(bud).asked() + avl::node_bytes::<()>(),
{
    if due && !was {
        ix_ins_b(t, k, Tracked(bud));
    } else if was && !due {
        ix_rm_b(t, k, Tracked(bud));
    }
}

/// `ix_set_b` with its cost as a ghost result.
pub(super) fn ix_set(t: &mut avl::Tree<()>, k: u64, was: bool, due: bool) -> (r: Ghost<nat>)
    requires
        avl::wf(*old(t)),
        avl::has_key(*old(t), k) == was,
        avl::seq(*old(t)).len() <= max_entries(),
    ensures
        avl::wf(*final(t)),
        forall|x: u64| #[trigger] avl::has_key(*final(t), x) == if x == k {
            due
        } else {
            avl::has_key(*old(t), x)
        },
        r@ <= c_ixu(),
{
    if due && !was {
        ix_ins(t, k)
    } else if was && !due {
        ix_rm(t, k)
    } else {
        Ghost(0)
    }
}

/// The least key of `t` at least `c`, if any: one descent (the poll's round robin).
pub(super) fn ix_ge_b(t: &avl::Tree<()>, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        avl::wf(*t),
        avl::seq(*t).len() <= max_entries(),
        old(bud).n() >= emap_ht1(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is None ==> forall|x: u64| #[trigger] avl::has_key(*t, x) ==> x < c,
        r matches Some(k) ==> avl::has_key(*t, k) && c <= k && forall|x: u64|
            #[trigger] avl::has_key(*t, x) && c <= x ==> k <= x,
        old(bud).n() - final(bud).n() <= emap_ht1(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_ix_small(*t);
        avl::lemma_wf_sorted(*t);
    }
    let ghost s = avl::seq(*t);
    if c == 0 {
        proof {
            lemma_hc(1, avl::ht(*t) as int);
        }
        let f = avl::first_b(t, Tracked(bud));
        match f {
            Some((key, _v)) => {
                proof {
                    assert(s[0].0 == key);
                    assert forall|x: u64| #[trigger] avl::has_key(*t, x) && c <= x implies key <= x by {
                        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == x;
                        if j > 0 {
                            assert(s[0].0 < s[j].0);
                        }
                    }
                }
                Some(key)
            },
            None => {
                proof {
                    assert(s.len() == 0);
                }
                None
            },
        }
    } else {
        let g = tree_gt_b(t, c - 1, Tracked(bud));
        proof {
            match g {
                Some(key) => {
                    let i = choose|i: int| #[trigger] first_gt(s, (c - 1) as u64, i, key);
                    assert forall|x: u64| #[trigger] avl::has_key(*t, x) && c <= x implies key <= x by {
                        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == x;
                        if j < i {
                            assert(s[j].0 <= c - 1);
                        } else if j > i {
                            assert(s[i].0 < s[j].0);
                        }
                    }
                },
                None => {
                    assert forall|x: u64| #[trigger] avl::has_key(*t, x) implies x < c by {
                        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == x;
                        assert(s[j].0 <= c - 1);
                    }
                },
            }
        }
        g
    }
}

/// A dead map's set loses one key, if it has any (`EntryMap::em_remove_root`): `pop_min`.
pub(super) fn ix_drop1(t: &mut avl::Tree<()>) -> (r: Ghost<nat>)
    requires
        avl::wf(*old(t)),
        avl::seq(*old(t)).len() <= max_entries(),
    ensures
        avl::wf(*final(t)),
        avl::seq(*final(t)).len() == if avl::seq(*old(t)).len() > 0 {
            avl::seq(*old(t)).len() - 1
        } else {
            0
        },
        r@ <= avl::c_pop() * emap_ht1(),
{
    proof {
        lemma_ix_small(*t);
    }
    if t.is_some() {
        let ghost t0 = *t;
        let t1 = t.take();
        proof {
            assert(t1 == t0);
        }
        let (t2, _k, _v, Ghost(c)) = avl::pop_min(t1);
        *t = t2;
        proof {
            assert(avl::seq(t0).len() == 1 + avl::seq(t2).len());
            lemma_hc(avl::c_pop(), avl::ht(t0) as int);
        }
        Ghost(c)
    } else {
        proof {
            assert(avl::seq(*t) =~= Seq::<(u64, ())>::empty());
        }
        Ghost(0)
    }
}

/// `ix_drop1` on the Budget API.
pub(super) fn ix_drop1_b(t: &mut avl::Tree<()>, Tracked(bud): Tracked<&mut Budget>)
    requires
        avl::wf(*old(t)),
        avl::seq(*old(t)).len() <= max_entries(),
        old(bud).n() >= avl::c_pop() * emap_ht1(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        avl::wf(*final(t)),
        avl::seq(*final(t)).len() == if avl::seq(*old(t)).len() > 0 {
            avl::seq(*old(t)).len() - 1
        } else {
            0
        },
        old(bud).n() - final(bud).n() <= avl::c_pop() * emap_ht1(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_ix_small(*t);
    }
    if t.is_some() {
        let ghost t0 = *t;
        let t1 = t.take();
        proof {
            assert(t1 == t0);
            lemma_hc(avl::c_pop(), avl::ht(t0) as int);
        }
        let (t2, _k, _v) = avl::pop_min_b(t1, Tracked(bud));
        *t = t2;
        proof {
            assert(avl::seq(t0).len() == 1 + avl::seq(t2).len());
        }
    } else {
        proof {
            assert(avl::seq(*t) =~= Seq::<(u64, ())>::empty());
        }
    }
}

} // verus!
