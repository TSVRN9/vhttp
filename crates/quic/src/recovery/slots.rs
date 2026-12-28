//! The path slots (wt-6 D13): at most `MAX_PATHS`, in a fixed array, one per path slot (`path_slot`), kept
//! when a new path replaces an evicted one. Each holds the
//! path's estimator, controller and persistent-congestion fold, and the bytes each space has in flight on it (D11).
//! `smap` views the first `n` slots as a map keyed by path id, as `SpecRecovery`'s `rtt`, `cc` and `space_bytes` are.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::path_state::{PathCc, PathRtt};
use super::pc::PcRun;
use crate::api_spec::conn_api::{SpecPathCc, SpecPathRtt};

verus! {

#[derive(Clone, Copy)]
pub struct PathSlot {
    pub id: u64,
    pub rtt: PathRtt,
    pub cc: PathCc,
    pub run: PcRun,
    /// D11: the bytes of each space's records on this path (`space_bytes[k][id]`), and whether the space's map has a
    /// key for it (the relations insert keys at a send or a processed record and clear them at a discard).
    pub bytes: [u64; 3],
    pub touched: [bool; 3],
    /// The estimate's part of a persistent congestion duration as of the front batch (`state::lag`).
    pub lag: u64,
}

/// The first `n` slots as a map: slot `i` maps its id to `f(slot)` when that is `Some`.
pub open spec fn smap<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>) -> Map<u64, V>
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        let m = smap(s, (n - 1) as nat, f);
        match f(s[n - 1]) {
            Some(v) => m.insert(s[n - 1].id, v),
            None => m.remove(s[n - 1].id),
        }
    }
}

pub open spec fn distinct(s: Seq<PathSlot>, n: nat) -> bool {
    forall|i: int, j: int| 0 <= i < j < n ==> (#[trigger] s[i]).id != (#[trigger] s[j]).id
}

pub open spec fn f_cc() -> spec_fn(PathSlot) -> Option<SpecPathCc> {
    |p: PathSlot| Some(p.cc@)
}

pub open spec fn f_rtt() -> spec_fn(PathSlot) -> Option<SpecPathRtt> {
    |p: PathSlot| Some(p.rtt@)
}

pub open spec fn f_sb(k: int) -> spec_fn(PathSlot) -> Option<u64> {
    |p: PathSlot|
        if p.touched[k] {
            Some(p.bytes[k])
        } else {
            None
        }
}

/// A key of the map is a slot's id whose projection is `Some`.
pub proof fn lemma_smap_dom<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>, q: u64)
    requires
        n <= s.len(),
    ensures
        smap(s, n, f).contains_key(q) ==> exists|i: int| 0 <= i < n && (#[trigger] s[i]).id == q && f(s[i]) is Some,
        smap(s, n, f).dom().finite(),
        smap(s, n, f).dom().len() <= n,
    decreases n,
{
    if n > 0 {
        lemma_smap_dom(s, (n - 1) as nat, f, q);
        let m = smap(s, (n - 1) as nat, f);
        if smap(s, n, f).contains_key(q) && s[n - 1].id != q {
            assert(m.contains_key(q));
        }
        if f(s[n - 1]) is Some && !m.contains_key(s[n - 1].id) {
            assert(m.dom().insert(s[n - 1].id).len() == m.dom().len() + 1);
        }
    }
}

/// Slot `i`'s entry, when the ids are distinct.
pub proof fn lemma_smap_get<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>, i: int)
    requires
        n <= s.len(),
        0 <= i < n,
        distinct(s, n),
    ensures
        f(s[i]) matches Some(v) ==> smap(s, n, f).contains_key(s[i].id) && smap(s, n, f)[s[i].id] == v,
        f(s[i]) is None ==> !smap(s, n, f).contains_key(s[i].id),
    decreases n,
{
    if i < n - 1 {
        lemma_smap_get(s, (n - 1) as nat, f, i);
        assert(s[i].id != s[n - 1].id);
    }
}

/// The map reads the first `n` slots only through their ids and projections.
pub proof fn lemma_smap_congr<V>(
    s: Seq<PathSlot>,
    s2: Seq<PathSlot>,
    n: nat,
    f: spec_fn(PathSlot) -> Option<V>,
    f2: spec_fn(PathSlot) -> Option<V>,
)
    requires
        n <= s.len(),
        n <= s2.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] s[i]).id == s2[i].id && f(s[i]) == f2(s2[i]),
    ensures
        smap(s, n, f) == smap(s2, n, f2),
    decreases n,
{
    if n > 0 {
        lemma_smap_congr(s, s2, (n - 1) as nat, f, f2);
        assert(s[n - 1].id == s2[n - 1].id && f(s[n - 1]) == f2(s2[n - 1]));
    }
}

/// Slot `i` replaced by `x` of the same id: the map changes at that id only.
pub proof fn lemma_smap_update<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>, i: int, x: PathSlot)
    requires
        n <= s.len(),
        0 <= i < n,
        distinct(s, n),
        x.id == s[i].id,
    ensures
        smap(s.update(i, x), n, f) == match f(x) {
            Some(v) => smap(s, n, f).insert(x.id, v),
            None => smap(s, n, f).remove(x.id),
        },
{
    let s2 = s.update(i, x);
    assert(distinct(s2, n)) by {
        assert forall|a: int, b: int| 0 <= a < b < n implies (#[trigger] s2[a]).id != (#[trigger] s2[b]).id by {
            assert(s2[a].id == s[a].id && s2[b].id == s[b].id);
        }
    }
    let lhs = smap(s2, n, f);
    let m = smap(s, n, f);
    let rhs = match f(x) {
        Some(v) => m.insert(x.id, v),
        None => m.remove(x.id),
    };
    assert forall|q: u64| #[trigger] lhs.contains_key(q) == rhs.contains_key(q) && (lhs.contains_key(q) ==> lhs[q]
        == rhs[q]) by {
        lemma_smap_dom(s2, n, f, q);
        lemma_smap_dom(s, n, f, q);
        if q == x.id {
            lemma_smap_get(s2, n, f, i);
        } else {
            if lhs.contains_key(q) {
                let j = choose|j: int| 0 <= j < n && (#[trigger] s2[j]).id == q && f(s2[j]) is Some;
                assert(j != i);
                lemma_smap_get(s2, n, f, j);
                lemma_smap_get(s, n, f, j);
            }
            if m.contains_key(q) {
                let j = choose|j: int| 0 <= j < n && (#[trigger] s[j]).id == q && f(s[j]) is Some;
                assert(j != i);
                lemma_smap_get(s2, n, f, j);
                lemma_smap_get(s, n, f, j);
            }
        }
    }
    assert(lhs =~= rhs);
}

/// A slot `x` appended at `n`.
pub proof fn lemma_smap_push<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>, x: PathSlot)
    requires
        n < s.len(),
    ensures
        smap(s.update(n as int, x), n + 1, f) == match f(x) {
            Some(v) => smap(s, n, f).insert(x.id, v),
            None => smap(s, n, f).remove(x.id),
        },
{
    lemma_smap_congr(s.update(n as int, x), s, n, f, f);
}

/// A map with a value at every slot id has exactly the slots' ids, `n` of them.
pub proof fn lemma_smap_total<V>(s: Seq<PathSlot>, n: nat, f: spec_fn(PathSlot) -> Option<V>, q: u64)
    requires
        n <= s.len(),
        distinct(s, n),
        forall|i: int| 0 <= i < n ==> (#[trigger] f(s[i])) is Some,
    ensures
        smap(s, n, f).contains_key(q) == exists|i: int| 0 <= i < n && (#[trigger] s[i]).id == q,
        smap(s, n, f).dom().len() == n,
    decreases n,
{
    lemma_smap_dom(s, n, f, q);
    if exists|i: int| 0 <= i < n && (#[trigger] s[i]).id == q {
        let i = choose|i: int| 0 <= i < n && (#[trigger] s[i]).id == q;
        lemma_smap_get(s, n, f, i);
    }
    if n > 0 {
        lemma_smap_total(s, (n - 1) as nat, f, s[n - 1].id);
        assert(!smap(s, (n - 1) as nat, f).contains_key(s[n - 1].id)) by {
            if smap(s, (n - 1) as nat, f).contains_key(s[n - 1].id) {
                lemma_smap_dom(s, (n - 1) as nat, f, s[n - 1].id);
                let j = choose|j: int| 0 <= j < n - 1 && (#[trigger] s[j]).id == s[n - 1].id && f(s[j]) is Some;
            }
        }
        lemma_smap_dom(s, (n - 1) as nat, f, 0);
    }
}

} // verus!
