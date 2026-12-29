//! SCT-R10's guarantee: the route table never refuses a CID a connection issued, and no two connections share one.
//! The table mirrors each connection's routed CIDs (`routes_ok`, N11's `cid_routed`); a poll's updates (N11's
//! `polled`) only add keys drawn fresh for the unit (N9, `draw`), so every `Add` and `Remove` succeeds (`apply_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use super::needs::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::codes::MAX_CID_LEN;
#[allow(unused_imports)]
use quic::route::{CidUpdate, ConnId, SpecTable};
#[cfg(verus_keep_ghost)]
use quic::route::{count_of, drop_id, find_key, keys_unique, member, table_wf, MAX_CONNS, PER_CONN};
#[cfg(verus_keep_ghost)]
use quic::api::route::route_step_apply;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_dcid;
#[cfg(verus_keep_ghost)]
use quic::route::lemma_drop_find;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_long_header;
#[cfg(verus_keep_ghost)]
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]  // N11 (quic::conn::cid_route)
use quic::conn::{lemma_fold_empty, lemma_fold_push, lemma_fresh_intro, lemma_valid_at, log_fresh, route_fold};
#[cfg(verus_keep_ghost)]
use quictls::api::polled_out;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
#[allow(unused_imports)]
use crate::io::RAND_POOL;
#[cfg(verus_keep_ghost)]
use crate::units::{cids_drawn, part_fresh};

verus! {

/// The keys connection `c` owns in `s`.
pub open spec fn owned(s: Seq<(Seq<u8>, ConnId)>, c: ConnId) -> Set<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else if s[0].1 == c {
        owned(s.skip(1), c).insert(s[0].0)
    } else {
        owned(s.skip(1), c)
    }
}

/// With unique keys, `c` owns exactly the keys that find it, and `count_of` counts them.
pub proof fn lemma_owned(s: Seq<(Seq<u8>, ConnId)>, c: ConnId)
    requires
        keys_unique(s),
    ensures
        forall|k: Seq<u8>| #[trigger] owned(s, c).contains(k) == (find_key(s, k) == Some(c)),
        count_of(s, c) == owned(s, c).len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.skip(1);
        lemma_owned(t, c);
        assert(find_key(t, s[0].0) is None);
        assert forall|k: Seq<u8>| #[trigger] owned(s, c).contains(k) == (find_key(s, k) == Some(c)) by {
            if k != s[0].0 {
                assert(find_key(s, k) == find_key(t, k));
            }
        }
        if s[0].1 == c {
            assert(!owned(t, c).contains(s[0].0));
            vstd::set::lemma_set_insert_len(owned(t, c), s[0].0);
        }
    }
}

/// A pushed entry is found only where no earlier one is.
pub proof fn lemma_find_push(s: Seq<(Seq<u8>, ConnId)>, e: (Seq<u8>, ConnId), k: Seq<u8>)
    ensures
        find_key(s.push(e), k) == if find_key(s, k) is Some {
            find_key(s, k)
        } else if e.0 == k {
            Some(e.1)
        } else {
            None
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find_push(s.skip(1), e, k);
        assert(s.push(e).skip(1) =~= s.skip(1).push(e));
        assert(s.push(e)[0] == s[0]);
    } else {
        assert(s.push(e).skip(1) =~= Seq::<(Seq<u8>, ConnId)>::empty());
        assert(s.push(e)[0] == e);
        assert(find_key(Seq::<(Seq<u8>, ConnId)>::empty(), k) is None);
    }
}

pub proof fn lemma_member_push(s: Seq<ConnId>, e: ConnId, x: ConnId)
    ensures
        member(s.push(e), x) == (member(s, x) || x == e),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_member_push(s.skip(1), e, x);
        assert(s.push(e).skip(1) =~= s.skip(1).push(e));
        assert(s.push(e)[0] == s[0]);
    } else {
        assert(s.push(e).skip(1) =~= Seq::<ConnId>::empty());
        assert(s.push(e)[0] == e);
        assert(!member(Seq::<ConnId>::empty(), x));
    }
}

pub proof fn lemma_member_drop(s: Seq<ConnId>, c: ConnId, x: ConnId)
    ensures
        member(drop_id(s, c), x) == (member(s, x) && x != c),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_member_drop(s.skip(1), c, x);
        if s[0] != c {
            let d = seq![s[0]] + drop_id(s.skip(1), c);
            assert(d[0] == s[0]);
            assert(d.skip(1) =~= drop_id(s.skip(1), c));
        }
    }
}

/// `out` removes key `k`.
pub open spec fn removed(out: Seq<CidUpdate>, k: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Remove && out[i]->Remove_0@ == k
}

/// `out` adds key `k`.
pub open spec fn added(out: Seq<CidUpdate>, k: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Add && out[i]->Add_0@ == k
}

pub open spec fn has_add(out: Seq<CidUpdate>) -> bool {
    exists|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Add
}

/// Key `k` changed owner between `t0` and `t` only to or from `c`.
pub open spec fn moved_by(t0: SpecTable, t: SpecTable, c: ConnId, k: Seq<u8>) -> bool {
    ||| find_key(t.cids, k) == find_key(t0.cids, k)
    ||| find_key(t.cids, k) is None && find_key(t0.cids, k) == Some(c)
    ||| find_key(t0.cids, k) is None && find_key(t.cids, k) == Some(c)
}

/// What the prefix `out` of a poll's updates did to the table `t0` it started on (`apply_all`'s invariant): `c`'s keys
/// are `s0`'s not removed plus the added ones, every other key's owner unchanged, keys of `ks` present only once
/// added, `c` admitted once added.
pub open spec fn applied_ok(
    t0: SpecTable,
    c: ConnId,
    s0: Set<Seq<u8>>,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
    t: SpecTable,
) -> bool {
    &&& table_wf(t)
    &&& forall|k: Seq<u8>|
        #![trigger find_key(t.cids, k)]
        (find_key(t.cids, k) == Some(c)) == route_fold(s0, out).contains(k)
    &&& forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] moved_by(t0, t, c, k)
    &&& forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] ks.contains(k) && find_key(t.cids, k) is Some ==> added(out, k)
    &&& forall|x: ConnId| #[trigger] member(t.conns, x) == (member(t0.conns, x) || (x == c && has_add(out)))
    &&& !has_add(out) ==> t.conns == t0.conns
    &&& t0.conns.no_duplicates() ==> t.conns.no_duplicates()
}

/// What `apply_all` needs of a poll's updates `out` on connection `c`: N11's `polled` from `s0` (the keys the table
/// holds for `c`) to `s1`, its `Add`s distinct and among `ks`, keys new to the table and of a version 1 CID's length;
/// `c` admitted or room for it.
pub open spec fn apply_pre(t0: SpecTable, c: ConnId, s0: Set<Seq<u8>>, s1: Set<Seq<u8>>, ks: Seq<Seq<u8>>, out: Seq<
    CidUpdate,
>) -> bool {
    &&& table_wf(t0)
    &&& polled(s0, out, s1)
    &&& forall|k: Seq<u8>| #![trigger find_key(t0.cids, k)] (find_key(t0.cids, k) == Some(c)) == s0.contains(k)
    &&& forall|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Add ==> ks.contains(out[i]->Add_0@)
    &&& forall|i: int, j: int|
        0 <= i < j < out.len() && (#[trigger] out[i]) is Add && (#[trigger] out[j]) is Add ==> out[i]->Add_0@
            != out[j]->Add_0@
    &&& forall|k: Seq<u8>| #[trigger] ks.contains(k) ==> find_key(t0.cids, k) is None && k.len() <= MAX_CID_LEN
    &&& member(t0.conns, c) || t0.conns.len() < MAX_CONNS
}

/// The prefix facts one more update adds.
pub proof fn lemma_take_step(out: Seq<CidUpdate>, j: int)
    requires
        0 <= j < out.len(),
    ensures
        forall|k: Seq<u8>|
            #[trigger] removed(out.take(j + 1), k) == (removed(out.take(j), k) || (out[j] is Remove && out[j]->Remove_0@
                == k)),
        forall|k: Seq<u8>|
            #[trigger] added(out.take(j + 1), k) == (added(out.take(j), k) || (out[j] is Add && out[j]->Add_0@ == k)),
        has_add(out.take(j + 1)) == (has_add(out.take(j)) || out[j] is Add),
{
    let a = out.take(j);
    let b = out.take(j + 1);
    assert forall|k: Seq<u8>| #[trigger] removed(b, k) == (removed(a, k) || (out[j] is Remove && out[j]->Remove_0@ == k)) by {
        if removed(b, k) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Remove && b[i]->Remove_0@ == k;
            if i < j {
                assert(a[i] == b[i]);
            }
        }
        if removed(a, k) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Remove && a[i]->Remove_0@ == k;
            assert(b[i] == a[i]);
        }
        if out[j] is Remove && out[j]->Remove_0@ == k {
            assert(b[j] == out[j]);
        }
    }
    assert forall|k: Seq<u8>| #[trigger] added(b, k) == (added(a, k) || (out[j] is Add && out[j]->Add_0@ == k)) by {
        if added(b, k) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Add && b[i]->Add_0@ == k;
            if i < j {
                assert(a[i] == b[i]);
            }
        }
        if added(a, k) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Add && a[i]->Add_0@ == k;
            assert(b[i] == a[i]);
        }
        if out[j] is Add && out[j]->Add_0@ == k {
            assert(b[j] == out[j]);
        }
    }
    if has_add(b) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Add;
        if i < j {
            assert(a[i] == b[i]);
        }
    }
    if has_add(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Add;
        assert(b[i] == a[i]);
    }
    if out[j] is Add {
        assert(b[j] == out[j]);
    }
}

/// The empty prefix did nothing.
pub proof fn lemma_applied_start(t0: SpecTable, c: ConnId, s0: Set<Seq<u8>>, s1: Set<Seq<u8>>, ks: Seq<Seq<u8>>, out: Seq<
    CidUpdate,
>)
    requires
        apply_pre(t0, c, s0, s1, ks, out),
    ensures
        applied_ok(t0, c, s0, ks, out.take(0), t0),
{
    let e = out.take(0);
    assert(e =~= Seq::<CidUpdate>::empty());
    lemma_fold_empty(s0);
    assert forall|k: Seq<u8>| !removed(e, k) && !added(e, k) by {}
    assert(!has_add(e));
}

/// One more update of the poll applied (`route_step_apply`) keeps `applied_ok`, and a CID update succeeds.
pub proof fn lemma_apply_step(
    t0: SpecTable,
    c: ConnId,
    s0: Set<Seq<u8>>,
    s1: Set<Seq<u8>>,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
    j: int,
    t: SpecTable,
    t2: SpecTable,
    ok: bool,
)
    requires
        apply_pre(t0, c, s0, s1, ks, out),
        0 <= j < out.len(),
        applied_ok(t0, c, s0, ks, out.take(j), t),
        route_step_apply(t, t2, c, out[j], ok),
        table_wf(t2),
    ensures
        applied_ok(t0, c, s0, ks, out.take(j + 1), t2),
        out[j] is Add || out[j] is Remove ==> ok,
{
    let a = out.take(j);
    let b = out.take(j + 1);
    lemma_take_step(out, j);
    assert(b =~= a.push(out[j]));
    lemma_fold_push(s0, a, out[j]);
    lemma_valid_at(s0, out, j);
    lemma_valid_at(s0, out, j + 1);
    match out[j] {
        CidUpdate::Add(kv) => {
            let k = kv@;
            assert(ks.contains(k));
            // `k` is new to the table: only this poll's adds put keys of `ks` in, and they are distinct
            if find_key(t.cids, k) is Some {
                assert(added(a, k));
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Add && a[i]->Add_0@ == k;
                assert(a[i] == out[i]);
            }
            // room: `c`'s keys are the fold so far, and with `k` they stay within `PER_CONN` (`route_valid`)
            lemma_owned(t.cids, c);
            let o = owned(t.cids, c);
            assert(o =~= route_fold(s0, a)) by {
                assert forall|x: Seq<u8>| #[trigger] o.contains(x) == route_fold(s0, a).contains(x) by {
                    assert((find_key(t.cids, x) == Some(c)) == route_fold(s0, a).contains(x));
                }
            }
            assert(!o.contains(k));
            vstd::set::lemma_set_insert_len(o, k);
            if !member(t.conns, c) {
                assert(!has_add(a));
            }
            assert(ok);
            assert forall|x: Seq<u8>| #[trigger] find_key(t2.cids, x) == (if x == k {
                Some(c)
            } else {
                find_key(t.cids, x)
            }) by {
                lemma_find_push(t.cids, (k, c), x);
            }
            assert forall|x: ConnId| #[trigger] member(t2.conns, x) == (member(t0.conns, x) || (x == c && has_add(b))) by {
                if !member(t.conns, c) {
                    lemma_member_push(t.conns, c, x);
                }
            }
            if !member(t.conns, c) && t0.conns.no_duplicates() {
                lemma_member_contains(t.conns, c);
                lemma_push_nodup(t.conns, c);
            }
        },
        CidUpdate::Remove(kv) => {
            let k = kv@;
            // `route_valid`: the CID is routed at this point, so the table holds it for `c`
            assert(route_fold(s0, a).contains(k));
            assert(find_key(t.cids, k) == Some(c));
            assert(ok);
            assert forall|x: Seq<u8>| #[trigger] added(b, x) == added(a, x) by {}
            assert(has_add(b) == has_add(a));
            if has_add(a) {
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Add;
                assert(a[i] == out[i]);
            }
            assert forall|x: Seq<u8>| #[trigger] find_key(t2.cids, x) == (if x == k {
                None
            } else {
                find_key(t.cids, x)
            }) by {}
        },
        CidUpdate::AddToken(_) => {
            assert forall|x: Seq<u8>| #[trigger] added(b, x) == added(a, x) && removed(b, x) == removed(a, x) by {}
        },
        CidUpdate::RemoveToken(_) => {
            assert forall|x: Seq<u8>| #[trigger] added(b, x) == added(a, x) && removed(b, x) == removed(a, x) by {}
        },
    }
}

/// `member` is `contains`.
pub proof fn lemma_member_contains(s: Seq<ConnId>, x: ConnId)
    ensures
        member(s, x) == s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.skip(1);
        lemma_member_contains(r, x);
        if r.contains(x) {
            let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
            assert(s[i + 1] == x);
        }
        if s.contains(x) && s[0] != x {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(r[i - 1] == x);
        }
    }
}

/// A new id pushed keeps the ids distinct.
pub proof fn lemma_push_nodup(s: Seq<ConnId>, x: ConnId)
    requires
        s.no_duplicates(),
        !s.contains(x),
    ensures
        s.push(x).no_duplicates(),
{
    let d = s.push(x);
    assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by {
        if i < s.len() && j < s.len() {
            assert(d[i] == s[i] && d[j] == s[j]);
        } else if i < s.len() {
            assert(d[i] == s[i]);
        } else if j < s.len() {
            assert(d[j] == s[j]);
        }
    }
}

/// `drop_id` keeps the ids distinct.
pub proof fn lemma_drop_nodup(s: Seq<ConnId>, c: ConnId)
    requires
        s.no_duplicates(),
    ensures
        drop_id(s, c).no_duplicates(),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.skip(1);
        assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies r[i] != r[j] by {
            assert(r[i] == s[i + 1] && r[j] == s[j + 1]);
        }
        lemma_drop_nodup(r, c);
        if s[0] != c {
            let dr = drop_id(r, c);
            let d = seq![s[0]] + dr;
            assert(!r.contains(s[0])) by {
                if r.contains(s[0]) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == s[0];
                    assert(s[i + 1] == s[0]);
                }
            }
            lemma_member_drop(r, c, s[0]);
            lemma_member_contains(dr, s[0]);
            lemma_member_contains(r, s[0]);
            assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by {
                if i > 0 {
                    assert(d[i] == dr[i - 1]);
                }
                if j > 0 {
                    assert(d[j] == dr[j - 1]);
                }
                if i == 0 {
                    assert(dr.contains(dr[j - 1]));
                }
                if j == 0 {
                    assert(dr.contains(dr[i - 1]));
                }
            }
            assert(drop_id(s, c) == d);
        }
    }
}

/// A poll's updates applied: the table holds for `c` exactly its routed CIDs after (N11's `s1`).
pub proof fn lemma_applied_post(
    t0: SpecTable,
    c: ConnId,
    s0: Set<Seq<u8>>,
    s1: Set<Seq<u8>>,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
    t: SpecTable,
)
    requires
        applied_ok(t0, c, s0, ks, out, t),
        polled(s0, out, s1),
    ensures
        forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] (find_key(t.cids, k) == Some(c)) == s1.contains(k),
        forall|x: ConnId| #[trigger] member(t.conns, x) ==> member(t0.conns, x) || x == c,
{
    assert forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] (find_key(t.cids, k) == Some(c)) == s1.contains(k) by {
        assert(s1 == route_fold(s0, out));
    }
}

/// Every key of table `t` was in `t0` or is one of `ks`.
pub open spec fn cids_in(t0: SpecTable, t: SpecTable, ks: Seq<Seq<u8>>) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(t.cids, k) is Some ==> find_key(t0.cids, k) is Some || ks.contains(k)
}

/// A poll's updates applied add keys of `ks` alone.
pub proof fn lemma_applied_in(
    t0: SpecTable,
    c: ConnId,
    s0: Set<Seq<u8>>,
    s1: Set<Seq<u8>>,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
    t: SpecTable,
)
    requires
        apply_pre(t0, c, s0, s1, ks, out),
        applied_ok(t0, c, s0, ks, out, t),
    ensures
        cids_in(t0, t, ks),
{
    assert forall|k: Seq<u8>| #[trigger] find_key(t.cids, k) is Some && find_key(t0.cids, k) is None implies ks.contains(k) by {
        assert(moved_by(t0, t, c, k));
        assert(route_fold(s0, out).contains(k));
        lemma_fold_in(s0, out, k);
        assert(!s0.contains(k));
    }
}

/// Dropping connection `c`'s entries adds no key.
pub proof fn lemma_cids_gone(t0: SpecTable, t: SpecTable, td: SpecTable, ks: Seq<Seq<u8>>, c: ConnId)
    requires
        cids_in(t0, t, ks),
        table_wf(t),
        quic::api::route::route_step_remove_conn(t, td, c),
    ensures
        cids_in(t0, td, ks),
{
    assert forall|k: Seq<u8>| #[trigger] find_key(td.cids, k) is Some implies find_key(t0.cids, k) is Some || ks.contains(k) by {
        lemma_drop_find(t.cids, c, k);
        assert(find_key(t.cids, k) is Some);
    }
}

/// `cids_in` for the pool's own ranges is `cids_drawn`: all of them, or the connection's part alone.
pub proof fn lemma_cids_drawn(t0: SpecTable, t: SpecTable, p: Seq<u8>, m: int)
    requires
        p.len() == RAND_POOL,
        m == N_RANGES && cids_in(t0, t, rand_ranges(rand_of(p))) || m == 4 && cids_in(t0, t, part_ranges(rand_of(p).conn)),
    ensures
        cids_drawn(t0, t, p, m),
{
    let ks = if m == 4 {
        part_ranges(rand_of(p).conn)
    } else {
        rand_ranges(rand_of(p))
    };
    lemma_ranges_cands(p);
    assert forall|k: Seq<u8>| #[trigger] find_key(t.cids, k) is Some && find_key(t0.cids, k) is None implies exists|j: int|
        0 <= j < m && #[trigger] cand(p, j) == k by {
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
        assert(cand(p, j) == k);
    }
}

/// Distinct keys of a version 1 CID's length, none in the table `t`: the CIDs a unit hands its connection (SCT-R10).
pub open spec fn ks_fresh(t: SpecTable, ks: Seq<Seq<u8>>) -> bool {
    &&& ks.no_duplicates()
    &&& forall|k: Seq<u8>| #[trigger] ks.contains(k) ==> find_key(t.cids, k) is None && k.len() <= MAX_CID_LEN
}

/// Every `Add` of the log `l` is one of `ks`, and no two share a key (N9's `issues_from` from a log without `Add`s).
pub open spec fn adds_in(l: Seq<CidUpdate>, ks: Seq<Seq<u8>>) -> bool {
    &&& forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add ==> ks.contains(l[i]->Add_0@)
    &&& forall|i: int, j: int|
        0 <= i < j < l.len() && (#[trigger] l[i]) is Add && (#[trigger] l[j]) is Add ==> l[i]->Add_0@ != l[j]->Add_0@
}

/// What `tail` needs of slot `c`'s connection `q` after its main call, and of the table `t`: the table holds for `c`
/// exactly its routed CIDs (N11), its log's `Add`s are among the fresh `ks`, and `c` is admitted or has room.
#[verifier::opaque]
pub open spec fn tail_pre<'a, S: QsNeeds<'a>>(t: SpecTable, c: ConnId, q: SpecQuicServer, ks: Seq<Seq<u8>>) -> bool {
    &&& forall|k: Seq<u8>|
        #![trigger find_key(t.cids, k)]
        (find_key(t.cids, k) == Some(c)) == S::cid_routed(q).contains(k)
    &&& S::cid_clean(q)
    &&& adds_in(qlog(q), ks)
    &&& ks_fresh(t, ks)
    &&& member(t.conns, c) || t.conns.len() < MAX_CONNS
}

/// What `tail` leaves: the table `t` (from `t0`) holds for `c` exactly its routed CIDs, its log has no `Add` pending,
/// every other key kept, and the admitted connections only `t0`'s and `c`, still listed once.
#[verifier::opaque]
pub open spec fn tail_post<'a, S: QsNeeds<'a>>(t0: SpecTable, c: ConnId, q: SpecQuicServer, t: SpecTable) -> bool {
    &&& table_wf(t)
    &&& forall|k: Seq<u8>|
        #![trigger find_key(t.cids, k)]
        #![trigger S::cid_routed(q).contains(k)]
        (find_key(t.cids, k) == Some(c)) == S::cid_routed(q).contains(k)
    &&& rested::<S>(q)
    &&& S::cid_clean(q)
    &&& forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] moved_by(t0, t, c, k)
    &&& forall|x: ConnId| #[trigger] member(t.conns, x) ==> member(t0.conns, x) || x == c
    &&& t0.conns.no_duplicates() ==> t.conns.no_duplicates()
}

/// SCT-R10's invariant, the table against the slots: each key's owner is a slot that routes it, each slot's routed
/// CIDs (N11) are in the table as its own, no slot's log has an `Add` pending, and the admitted connections are slots,
/// each listed once.
#[verifier::opaque]
pub open spec fn routes_ok<'a, S: QsNeeds<'a>>(slots: Map<ConnId, SpecSlot>, route: SpecTable) -> bool {
    let v = SpecServer { slots, route, ..arbitrary() };
    &&& forall|k: Seq<u8>|
        #![trigger find_key(v.route.cids, k)]
        find_key(v.route.cids, k) is Some ==> v.slots.contains_key(find_key(v.route.cids, k)->Some_0)
            && S::cid_routed(v.slots[find_key(v.route.cids, k)->Some_0].q).contains(k)
    &&& forall|x: ConnId, k: Seq<u8>|
        #![trigger S::cid_routed(v.slots[x].q).contains(k)]
        v.slots.contains_key(x) && S::cid_routed(v.slots[x].q).contains(k) ==> find_key(v.route.cids, k) == Some(x)
    &&& forall|x: ConnId| #![trigger v.slots[x]] v.slots.contains_key(x) ==> rested::<S>(v.slots[x].q) && S::cid_clean(
        v.slots[x].q,
    )
    &&& forall|x: ConnId| #[trigger] member(v.route.conns, x) ==> v.slots.contains_key(x)
    &&& v.route.conns.no_duplicates()
}

/// `c` is admitted, or the table has room for it: the admitted connections are distinct slots other than `c`.
pub proof fn lemma_room<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId)
    requires
        routes_ok::<S>(v.slots, v.route),
        v.slots.dom().finite(),
        (v.slots.contains_key(c) && v.slots.dom().len() <= MAX_CONNS) || v.slots.dom().len() < MAX_CONNS,
    ensures
        member(v.route.conns, c) || v.route.conns.len() < MAX_CONNS,
{
    reveal(routes_ok);
    reveal(tail_pre);
    reveal(tail_post);
    let s = v.route.conns;
    if !member(s, c) {
        let d = v.slots.dom().remove(c);
        assert forall|x: ConnId| #[trigger] s.to_set().contains(x) implies d.contains(x) by {
            lemma_member_contains(s, x);
        }
        vstd::set_lib::lemma_len_subset(s.to_set(), d);
        s.unique_seq_to_set();
    }
}

/// `tail_pre` for a slot of the view, its connection moved by a main call that keeps its routed CIDs and issues from
/// the fresh `ks` (N9, N11).
pub proof fn lemma_pre_slot<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, q: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        routes_ok::<S>(v.slots, v.route),
        v.slots.dom().finite(),
        v.slots.dom().len() <= MAX_CONNS,
        v.slots.contains_key(c),
        S::cid_routed(q) == S::cid_routed(v.slots[c].q),
        S::cid_clean(q) == S::cid_clean(v.slots[c].q),
        issues_from(qlog(v.slots[c].q), qlog(q), ks),
        ks_fresh(v.route, ks),
    ensures
        tail_pre::<S>(v.route, c, q, ks),
{
    reveal(routes_ok);
    reveal(tail_pre);
    reveal(tail_post);
    assert(rested::<S>(v.slots[c].q));
    assert forall|k: Seq<u8>| #![trigger find_key(v.route.cids, k)] (find_key(v.route.cids, k) == Some(c))
        == S::cid_routed(q).contains(k) by {
        if S::cid_routed(v.slots[c].q).contains(k) {
            assert(find_key(v.route.cids, k) == Some(c));
        }
    }
    lemma_room::<S>(v, c);
}

/// `tail_pre` for a connection new to the view: it routes nothing yet (N11), and the table has room (`lemma_room`: the
/// admission took it, so a slot was free).
pub proof fn lemma_pre_new<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, q: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        routes_ok::<S>(v.slots, v.route),
        !v.slots.contains_key(c),
        S::cid_routed(q) == Set::<Seq<u8>>::empty(),
        S::cid_clean(q),
        issues_from(Seq::empty(), qlog(q), ks),
        ks_fresh(v.route, ks),
        quic::route::table_room(v.route),
    ensures
        tail_pre::<S>(v.route, c, q, ks),
{
    reveal(routes_ok);
    reveal(tail_pre);
    reveal(tail_post);
    assert(no_adds(Seq::<CidUpdate>::empty()));
    assert forall|k: Seq<u8>| #![trigger find_key(v.route.cids, k)] (find_key(v.route.cids, k) == Some(c))
        == S::cid_routed(q).contains(k) by {}
}

/// `tail_post` on the view `v`'s table, then `c`'s entries dropped when `!kept`: `routes_ok` holds of the view `w` that
/// differs from `v` at slot `c` alone (its connection `q` when kept).
pub proof fn lemma_routes_after<'a, S: QsNeeds<'a>>(
    v: SpecServer,
    c: ConnId,
    q: SpecQuicServer,
    t: SpecTable,
    kept: bool,
    w: SpecServer,
)
    requires
        routes_ok::<S>(v.slots, v.route),
        tail_post::<S>(v.route, c, q, t),
        forall|x: ConnId| x != c ==> (#[trigger] w.slots.contains_key(x) <==> v.slots.contains_key(x)),
        forall|x: ConnId| x != c && #[trigger] v.slots.contains_key(x) ==> w.slots[x] == v.slots[x],
        kept ==> w.slots.contains_key(c) && w.slots[c].q == q && w.route == t,
        !kept ==> !w.slots.contains_key(c) && quic::api::route::route_step_remove_conn(t, w.route, c),
    ensures
        routes_ok::<S>(w.slots, w.route),
{
    reveal(routes_ok);
    reveal(tail_pre);
    reveal(tail_post);
    let t0 = v.route;
    let u = w.route;
    if kept {
        assert forall|k: Seq<u8>| #![trigger find_key(u.cids, k)] find_key(u.cids, k) is Some implies w.slots.contains_key(
            find_key(u.cids, k)->Some_0,
        ) && S::cid_routed(w.slots[find_key(u.cids, k)->Some_0].q).contains(k) by {
            assert(moved_by(t0, t, c, k));
            if find_key(u.cids, k) != Some(c) {
                assert(find_key(t0.cids, k) == find_key(u.cids, k));
            }
        }
        assert forall|x: ConnId, k: Seq<u8>| #![trigger S::cid_routed(w.slots[x].q).contains(k)] w.slots.contains_key(x)
            && S::cid_routed(w.slots[x].q).contains(k) implies find_key(u.cids, k) == Some(x) by {
            if x != c {
                assert(S::cid_routed(v.slots[x].q).contains(k));
                assert(find_key(t0.cids, k) == Some(x));
                assert(moved_by(t0, t, c, k));
            }
        }
        assert forall|x: ConnId| #![trigger w.slots[x]] w.slots.contains_key(x) implies rested::<S>(w.slots[x].q)
            && S::cid_clean(w.slots[x].q) by {
            if x != c {
                assert(rested::<S>(v.slots[x].q) && S::cid_clean(v.slots[x].q));
            }
        }
        assert forall|x: ConnId| #[trigger] member(u.conns, x) implies w.slots.contains_key(x) by {
            if x != c {
                assert(member(t0.conns, x));
            }
        }
    } else {
        assert forall|k: Seq<u8>| #![trigger find_key(u.cids, k)] find_key(u.cids, k) is Some implies w.slots.contains_key(
            find_key(u.cids, k)->Some_0,
        ) && S::cid_routed(w.slots[find_key(u.cids, k)->Some_0].q).contains(k) by {
            lemma_drop_find(t.cids, c, k);
            assert(moved_by(t0, t, c, k));
            assert(find_key(t0.cids, k) == find_key(u.cids, k));
        }
        assert forall|x: ConnId, k: Seq<u8>| #![trigger S::cid_routed(w.slots[x].q).contains(k)] w.slots.contains_key(x)
            && S::cid_routed(w.slots[x].q).contains(k) implies find_key(u.cids, k) == Some(x) by {
            assert(x != c);
            assert(S::cid_routed(v.slots[x].q).contains(k));
            assert(find_key(t0.cids, k) == Some(x));
            assert(moved_by(t0, t, c, k));
            lemma_drop_find(t.cids, c, k);
        }
        assert forall|x: ConnId| #![trigger w.slots[x]] w.slots.contains_key(x) implies rested::<S>(w.slots[x].q)
            && S::cid_clean(w.slots[x].q) by {
            assert(rested::<S>(v.slots[x].q) && S::cid_clean(v.slots[x].q));
        }
        assert forall|x: ConnId| #[trigger] member(u.conns, x) implies w.slots.contains_key(x) by {
            lemma_member_drop(t.conns, c, x);
            assert(member(t0.conns, x));
        }
        lemma_drop_nodup(t.conns, c);
    }
}

/// The pool's CID ranges are its first candidates: `rand_ranges` and the connection part's `part_ranges` (N9).
pub proof fn lemma_ranges_cands(p: Seq<u8>)
    requires
        p.len() == RAND_POOL,
    ensures
        rand_ranges(rand_of(p)).len() == N_RANGES,
        forall|j: int| 0 <= j < N_RANGES ==> #[trigger] rand_ranges(rand_of(p))[j] == cand(p, j),
        part_ranges(rand_of(p).conn).len() == 4,
        forall|j: int| 0 <= j < 4 ==> #[trigger] part_ranges(rand_of(p).conn)[j] == cand(p, j),
{
    let r = rand_of(p);
    let ks = rand_ranges(r);
    assert forall|j: int| 0 <= j < N_RANGES implies #[trigger] ks[j] == cand(p, j) by {
        let m = j % 4;
        let o = range_off(j);
        if j < 4 {
            assert(ks[j] == part_ranges(r.conn)[j]);
            assert(o == 24 * j);
            assert(ks[j] =~= cand(p, j));
        } else if j < 8 {
            assert(ks[j] == part_ranges(r.refeed)[j - 4]);
            assert(o == RAND_LEN + 24 * (j - 4));
            assert(ks[j] =~= cand(p, j));
        } else {
            assert(ks[j] == part_ranges(r.complete)[j - 8]);
            assert(o == 2 * RAND_LEN + 24 * (j - 8));
            assert(ks[j] =~= cand(p, j));
        }
    }
    assert forall|j: int| 0 <= j < 4 implies #[trigger] part_ranges(r.conn)[j] == cand(p, j) by {
        assert(ks[j] == part_ranges(r.conn)[j]);
    }
}

/// A fresh pool's ranges are fresh keys (`draw`'s guarantee read as `ks_fresh`), and none is `od`.
pub proof fn lemma_ks_pool(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>, ks: Seq<Seq<u8>>)
    requires
        p.len() == RAND_POOL,
        fresh_pool(p, t, od),
        ks == rand_ranges(rand_of(p)) || ks == part_ranges(rand_of(p).conn),
    ensures
        ks_fresh(t, ks),
        od matches Some(o) ==> !ks.contains(o),
{
    lemma_ranges_cands(p);
    assert(ks.len() <= N_RANGES);
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] ks[j] == cand(p, j) by {}
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        if i < j {
            assert(cand(p, i) != cand(p, j));
        } else {
            assert(cand(p, j) != cand(p, i));
        }
    }
    assert forall|k: Seq<u8>| #[trigger] ks.contains(k) implies find_key(t.cids, k) is None && k.len()
        <= MAX_CID_LEN && od != Some(k) by {
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
        assert(find_key(t.cids, cand(p, j)) is None);
    }
}

/// The connection's part of a fresh pool is fresh.
pub proof fn lemma_fresh_part(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>)
    requires
        fresh_pool(p, t, od),
    ensures
        part_fresh(p, t),
{
    assert forall|i: int, j: int| 0 <= i < j < 4 implies #[trigger] cand(p, i) != #[trigger] cand(p, j) by {
        assert(find_key(t.cids, cand(p, j)) is None);
    }
}

/// A fresh part's ranges are fresh keys (`part_fresh` read as `ks_fresh`).
pub proof fn lemma_ks_part(p: Seq<u8>, t: SpecTable)
    requires
        p.len() == RAND_POOL,
        part_fresh(p, t),
    ensures
        ks_fresh(t, part_ranges(rand_of(p).conn)),
{
    let ks = part_ranges(rand_of(p).conn);
    lemma_ranges_cands(p);
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        assert(ks[i] == cand(p, i) && ks[j] == cand(p, j));
        if i < j {
            assert(cand(p, i) != cand(p, j));
        } else {
            assert(cand(p, j) != cand(p, i));
        }
    }
    assert forall|k: Seq<u8>| #[trigger] ks.contains(k) implies find_key(t.cids, k) is None && k.len() <= MAX_CID_LEN by {
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
        assert(find_key(t.cids, cand(p, j)) is None);
    }
}

/// `o`, new to the table and to `ks`, appended keeps `ks` fresh.
pub proof fn lemma_ks_push(t: SpecTable, ks: Seq<Seq<u8>>, o: Seq<u8>)
    requires
        ks_fresh(t, ks),
        !ks.contains(o),
        find_key(t.cids, o) is None,
        o.len() <= MAX_CID_LEN,
    ensures
        ks_fresh(t, ks.push(o)),
{
    let d = ks.push(o);
    assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by {
        if i < ks.len() && j < ks.len() {
            assert(d[i] == ks[i] && d[j] == ks[j]);
        } else if i < ks.len() {
            assert(d[i] == ks[i]);
            assert(ks.contains(ks[i]));
        } else if j < ks.len() {
            assert(d[j] == ks[j]);
            assert(ks.contains(ks[j]));
        }
    }
    assert forall|k: Seq<u8>| #[trigger] d.contains(k) implies find_key(t.cids, k) is None && k.len() <= MAX_CID_LEN by {
        let i = choose|i: int| 0 <= i < d.len() && d[i] == k;
        if i < ks.len() {
            assert(ks[i] == d[i]);
            assert(ks.contains(k));
        }
    }
}

/// A datagram the table routes as a new connection carries an Initial whose DCID the table does not hold, of a version
/// 1 CID's length, and holds 1200 bytes (`rfc_route`'s `opens_connection`).
pub proof fn lemma_od_fresh(d: Seq<u8>, t: SpecTable)
    requires
        crate::theorem::fresh_initial(d, t),
    ensures
        initial_od(d) is Some,
        find_key(t.cids, initial_od(d)->Some_0) is None,
        initial_od(d)->Some_0.len() <= MAX_CID_LEN,
        d.len() >= quic::codes::MIN_INITIAL_DATAGRAM,
{
    let h = quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat);
    assert(d.len() > 0 && d[0] & 0x80u8 != 0);
    assert(h == rfc_long_header(d));
}

/// `routes_ok` kept when slot `c`'s connection moves without changing its routed CIDs or logging an `Add`, the table
/// and every other slot kept.
pub proof fn lemma_routes_q<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, w: SpecServer)
    requires
        routes_ok::<S>(v.slots, v.route),
        w.route == v.route,
        v.slots.contains_key(c),
        w.slots.contains_key(c),
        forall|x: ConnId| x != c ==> (#[trigger] w.slots.contains_key(x) <==> v.slots.contains_key(x)),
        forall|x: ConnId| x != c && #[trigger] v.slots.contains_key(x) ==> w.slots[x] == v.slots[x],
        S::cid_routed(w.slots[c].q) == S::cid_routed(v.slots[c].q),
        S::cid_clean(w.slots[c].q) == S::cid_clean(v.slots[c].q),
        rested::<S>(w.slots[c].q),
    ensures
        routes_ok::<S>(w.slots, w.route),
{
    reveal(routes_ok);
    reveal(tail_pre);
    reveal(tail_post);
    let t = v.route;
    assert forall|k: Seq<u8>| #![trigger find_key(t.cids, k)] find_key(t.cids, k) is Some implies w.slots.contains_key(
        find_key(t.cids, k)->Some_0,
    ) && S::cid_routed(w.slots[find_key(t.cids, k)->Some_0].q).contains(k) by {}
    assert forall|x: ConnId, k: Seq<u8>| #![trigger S::cid_routed(w.slots[x].q).contains(k)] w.slots.contains_key(x)
        && S::cid_routed(w.slots[x].q).contains(k) implies find_key(t.cids, k) == Some(x) by {
        assert(S::cid_routed(v.slots[x].q).contains(k));
    }
    assert forall|x: ConnId| #![trigger w.slots[x]] w.slots.contains_key(x) implies rested::<S>(w.slots[x].q)
        && S::cid_clean(w.slots[x].q) by {
        if x != c {
            assert(rested::<S>(v.slots[x].q) && S::cid_clean(v.slots[x].q));
        } else {
            assert(S::cid_clean(v.slots[c].q));
        }
    }
}

/// Every slot's connection keeps its invariant.
pub open spec fn slots_inv_held(v: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] v.slots.contains_key(c) ==> quictls::api::qs_inv(v.slots[c].q)
}

/// An ID a slot has is routed to it.
proof fn lemma_held_routed<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, x: Seq<u8>)
    requires
        routes_ok::<S>(v.slots, v.route),
        slots_at(v),
        slots_inv_held(v),
        v.slots.contains_key(c),
        holds_id(v.slots[c].q, x),
    ensures
        find_key(v.route.cids, x) == Some(c),
{
    reveal(routes_ok);
    assert(rested::<S>(v.slots[c].q) && S::cid_clean(v.slots[c].q));
    S::lemma_issued_routed(v.slots[c].q, v.cfg.reset_key, x);
    assert(S::cid_routed(v.slots[c].q).contains(x));
}

/// A datagram the table leads to a connection names it by an ID of its own.
pub proof fn lemma_routes_own<'a, S: QsNeeds<'a>>(v: SpecServer, d: Seq<u8>, c: ConnId)
    requires
        routes_ok::<S>(v.slots, v.route),
        route_spec(v.route, d) == quic::route::SpecRoute::Existing(c),
    ensures
        names_own(v.slots[c].q, d),
{
    reveal(routes_ok);
    reveal(names_own);
    reveal(named);
    assert forall|k: Seq<u8>| #[trigger] find_key(v.route.cids, k) == Some(c) implies quictls::drawn::own_id(v.slots[c].q, k) by {
        assert(rested::<S>(v.slots[c].q));
        assert(S::cid_routed(v.slots[c].q).contains(k));
    }
}

/// So no two slots have one ID, and each leads to its slot.
pub proof fn lemma_ids_own<'a, S: QsNeeds<'a>>(v: SpecServer)
    requires
        routes_ok::<S>(v.slots, v.route),
        slots_at(v),
        slots_inv_held(v),
    ensures
        ids_own(v),
        crate::theorem::routes_held(v),
{
    reveal(ids_own);
    assert(crate::theorem::routes_held(v)) by {
        reveal(crate::theorem::routes_held);
        assert forall|c: ConnId, x: Seq<u8>| v.slots.contains_key(c) && #[trigger] holds_id(v.slots[c].q, x) implies find_key(v.route.cids, x) == Some(c) by {
            lemma_held_routed::<S>(v, c, x);
        }
    }
    assert forall|c: ConnId, d: ConnId, x: Seq<u8>| #![trigger holds_id(v.slots[c].q, x), holds_id(v.slots[d].q, x)]
        v.slots.contains_key(c) && v.slots.contains_key(d) && c != d && holds_id(v.slots[c].q, x) implies !holds_id(v.slots[d].q, x) by {
        lemma_held_routed::<S>(v, c, x);
        if holds_id(v.slots[d].q, x) {
            lemma_held_routed::<S>(v, d, x);
        }
    }
}

/// A datagram the table drops, or one that opens a connection, names no connection ID a slot has (`lemma_unrouted`).
pub proof fn lemma_unissued<'a, S: QsNeeds<'a>>(v: SpecServer, d: Seq<u8>)
    requires
        routes_ok::<S>(v.slots, v.route),
        slots_at(v),
        slots_inv_held(v),
    ensures
        (route_spec(v.route, d) is Drop || route_spec(v.route, d) is Reset) && rfc_reset_dcid(d) is Some ==> unissued(v, rfc_reset_dcid(d)->Some_0),
        crate::theorem::fresh_initial(d, v.route) ==> (quic::api_spec::p10a::initial_of(d) matches Some(i) ==> unissued(v, i.0)),
{
    if (route_spec(v.route, d) is Drop || route_spec(v.route, d) is Reset) && rfc_reset_dcid(d) is Some {
        lemma_unrouted::<S>(v, rfc_reset_dcid(d)->Some_0);
    }
    if crate::theorem::fresh_initial(d, v.route) {
        if let Some(i) = quic::api_spec::p10a::initial_of(d) {
            lemma_unrouted::<S>(v, i.0);
        }
    }
}

/// A connection ID the table does not hold is none a slot has: each one is routed (N12), so the table would have found it.
pub proof fn lemma_unrouted<'a, S: QsNeeds<'a>>(v: SpecServer, x: Seq<u8>)
    requires
        routes_ok::<S>(v.slots, v.route),
        slots_at(v),
        slots_inv_held(v),
        find_key(v.route.cids, x) is None,
    ensures
        unissued(v, x),
{
    assert forall|c: ConnId| #[trigger] v.slots.contains_key(c) implies !holds_id(v.slots[c].q, x) by {
        if holds_id(v.slots[c].q, x) {
            lemma_held_routed::<S>(v, c, x);
        }
    }
}

/// The empty table against no slots.
pub proof fn lemma_routes_boot<'a, S: QsNeeds<'a>>(t: SpecTable)
    requires
        t == quic::api::route::route_empty(),
    ensures
        routes_ok::<S>(Map::empty(), t),
{
    reveal(routes_ok);
    assert(t.conns.no_duplicates());
}

/// `tail`'s poll: from `tail_pre` and N11's poll clause, `apply_all`'s precondition.
pub proof fn lemma_tail_apply_pre<'a, S: QsNeeds<'a>>(
    t0: SpecTable,
    c: ConnId,
    a: SpecQuicServer,
    z: SpecQuicServer,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
)
    requires
        tail_pre::<S>(t0, c, a, ks),
        table_wf(t0),
        polled_out(qlog(a), out),
        polled(S::cid_routed(a), out, S::cid_routed(z)),
    ensures
        apply_pre(t0, c, S::cid_routed(a), S::cid_routed(z), ks, out),
{
    reveal(tail_pre);
    let l = qlog(a);
    // the updates past the log are token updates: every `Add` is the log's
    assert forall|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Add implies i < l.len() && out[i] == l[i] by {}
    assert forall|i: int, j: int| 0 <= i < j < out.len() && (#[trigger] out[i]) is Add && (#[trigger] out[j]) is Add
        implies out[i]->Add_0@ != out[j]->Add_0@ by {
        assert(out[i] == l[i] && out[j] == l[j]);
    }
}

/// `tail_pre`'s log is fresh over the routed CIDs: its `Add`s are distinct draws the table lacks, so none is routed
/// at its point (the fold so far is the routed CIDs and the earlier `Add`s).
pub proof fn lemma_tail_fresh<'a, S: QsNeeds<'a>>(t: SpecTable, c: ConnId, q: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        tail_pre::<S>(t, c, q, ks),
    ensures
        log_fresh(S::cid_routed(q), qlog(q)),
        S::cid_clean(q),
{
    reveal(tail_pre);
    let s0 = S::cid_routed(q);
    let l = qlog(q);
    assert forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]) is Add implies !route_fold(s0, l.take(j)).contains(
        l[j]->Add_0@,
    ) by {
        let k = l[j]->Add_0@;
        lemma_fold_in(s0, l.take(j), k);
        assert(find_key(t.cids, k) is None);
        if exists|i: int| 0 <= i < l.take(j).len() && (#[trigger] l.take(j)[i]) is Add && l.take(j)[i]->Add_0@ == k {
            let i = choose|i: int| 0 <= i < l.take(j).len() && (#[trigger] l.take(j)[i]) is Add && l.take(j)[i]->Add_0@
                == k;
            assert(l[i] == l.take(j)[i]);
        }
    }
    lemma_fresh_intro(s0, l);
}

/// A CID the fold routes was routed before or added by one of the updates.
pub proof fn lemma_fold_in(s: Set<Seq<u8>>, l: Seq<CidUpdate>, k: Seq<u8>)
    ensures
        route_fold(s, l).contains(k) ==> s.contains(k) || exists|i: int|
            0 <= i < l.len() && (#[trigger] l[i]) is Add && l[i]->Add_0@ == k,
    decreases l.len(),
{
    if l.len() == 0 {
        assert(l =~= Seq::<CidUpdate>::empty());
        lemma_fold_empty(s);
    } else {
        let p = l.drop_last();
        lemma_fold_in(s, p, k);
        assert(p.push(l.last()) =~= l);
        lemma_fold_push(s, p, l.last());
        if route_fold(s, l).contains(k) && !s.contains(k) {
            if exists|i: int| 0 <= i < p.len() && (#[trigger] p[i]) is Add && p[i]->Add_0@ == k {
                let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]) is Add && p[i]->Add_0@ == k;
                assert(l[i] == p[i]);
            } else {
                assert(l[l.len() - 1] is Add);
            }
        }
    }
}

/// `tail`'s poll applied: `tail_post`.
pub proof fn lemma_tail_post_poll<'a, S: QsNeeds<'a>>(
    t0: SpecTable,
    c: ConnId,
    a: SpecQuicServer,
    z: SpecQuicServer,
    ks: Seq<Seq<u8>>,
    out: Seq<CidUpdate>,
    t: SpecTable,
)
    requires
        applied_ok(t0, c, S::cid_routed(a), ks, out, t),
        polled(S::cid_routed(a), out, S::cid_routed(z)),
        rested::<S>(z),
        S::cid_clean(z),
    ensures
        tail_post::<S>(t0, c, z, t),
{
    reveal(tail_post);
    lemma_applied_post(t0, c, S::cid_routed(a), S::cid_routed(z), ks, out, t);
}

/// A later shell call keeps `tail_post`.
pub proof fn lemma_tail_post_sent<'a, S: QsNeeds<'a>>(t0: SpecTable, c: ConnId, a: SpecQuicServer, z: SpecQuicServer, t: SpecTable)
    requires
        tail_post::<S>(t0, c, a, t),
        S::cid_routed(z) == S::cid_routed(a),
        S::cid_clean(z) == S::cid_clean(a),
        rested::<S>(a) ==> rested::<S>(z),
    ensures
        tail_post::<S>(t0, c, z, t),
{
    reveal(tail_post);
}

/// A slot's log has no `Add` pending, and what is routed to it is its own.
pub proof fn lemma_slot_no_adds<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId)
    requires
        routes_ok::<S>(v.slots, v.route),
        v.slots.contains_key(c),
    ensures
        rested::<S>(v.slots[c].q),
{
    reveal(routes_ok);
}

/// A connection that lasts a unit and knows what it did (`ids_held`) keeps its place in the table, once none of its
/// updates waited before.
pub proof fn lemma_routes_kept<'a, S: QsNeeds<'a>>(v: SpecServer, w: SpecServer, c: ConnId)
    requires
        routes_ok::<S>(v.slots, v.route),
        routes_ok::<S>(w.slots, w.route),
        slots_at(v),
        slots_at(w),
        v.cfg.reset_key == w.cfg.reset_key,
        v.slots.contains_key(c),
        w.slots.contains_key(c),
        v.slots[c].q.v_conn_spec().v_updates_spec().len() == 0,
        quictls::api::ids_held(v.slots[c].q, w.slots[c].q),
    ensures
        forall|k: Seq<u8>| #[trigger] find_key(v.route.cids, k) == Some(c) ==> find_key(w.route.cids, k) == Some(c),
{
    reveal(routes_ok);
    let (a, z) = (v.slots[c].q, w.slots[c].q);
    assert(slot_from(v.cfg.reset_key, v.slots[c]));
    assert(slot_from(w.cfg.reset_key, w.slots[c]));
    assert(rested::<S>(a) && S::cid_clean(a));
    assert(rested::<S>(z) && S::cid_clean(z));
    S::lemma_routes_grew(a, z, v.cfg.reset_key);
    assert forall|k: Seq<u8>| #[trigger] find_key(v.route.cids, k) == Some(c) implies find_key(w.route.cids, k) == Some(c) by {
        assert(S::cid_routed(a).contains(k));
        assert(S::cid_routed(z).contains(k));
    }
}

/// The shell's own calls on slot `c` (`slot_tail`) keep what its connection knows.
pub proof fn lemma_tail_held(c: ConnId, vs: Seq<SpecServer>)
    requires
        crate::compose::slot_tail(c, vs),
        vs.last().slots.contains_key(c),
    ensures
        vs[0].slots.contains_key(c),
        quictls::api::ids_held(vs[0].slots[c].q, vs.last().slots[c].q),
    decreases vs.len(),
{
    if vs.len() > 1 {
        let n = vs.len() - 2;
        let (u, w) = (vs[n], vs[n + 1]);
        assert(unit_ok(u, Unit::Slot { c }, w));
        assert(slot_step(u, c, w));
        let head = vs.drop_last();
        assert(crate::compose::slot_tail(c, head)) by {
            assert forall|i: int| 0 <= i < head.len() - 1 implies #[trigger] unit_ok(head[i], Unit::Slot { c }, head[i + 1]) by {
                assert(unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]));
            }
        }
        lemma_tail_held(c, head);
        quictls::api::lemma_ids_held(u.slots[c].q, w.slots[c].q);
        assert(quictls::api::ids_held(u.slots[c].q, w.slots[c].q));
    }
}

/// A timer's unit, the call (`vs[0]`) and the shell's own after it (`vs`), keeps the connection's place in the table.
pub proof fn lemma_timer_route<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, now: u64, rand: Seq<u8>, ev: Seq<quic::h3s_event::AppEvent>, vs: Seq<SpecServer>)
    requires
        routes_ok::<S>(v.slots, v.route),
        routes_ok::<S>(vs.last().slots, vs.last().route),
        slots_at(v),
        slots_at(vs.last()),
        v.cfg.reset_key == vs.last().cfg.reset_key,
        v.slots.contains_key(c),
        vs.last().slots.contains_key(c),
        crate::compose::slot_tail(c, vs),
        quictls::api_spec::qs_step::timeout_step(v.slots[c].q, now, rand, vs[0].slots[c].q, ev),
    ensures
        v.slots[c].q.v_conn_spec().v_updates_spec().len() == 0 ==> forall|k: Seq<u8>| #[trigger]
            find_key(v.route.cids, k) == Some(c) ==> find_key(vs.last().route.cids, k) == Some(c),
{
    if v.slots[c].q.v_conn_spec().v_updates_spec().len() == 0 {
        lemma_tail_held(c, vs);
        quictls::api::lemma_ids_held(v.slots[c].q, vs[0].slots[c].q);
        assert(quictls::api::ids_held(v.slots[c].q, vs[0].slots[c].q));
        lemma_routes_kept::<S>(v, vs.last(), c);
    }
}

} // verus!
