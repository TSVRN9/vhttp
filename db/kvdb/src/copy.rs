//! A copy of a database while it is in use: online backup, and compaction, since a copy has the pages its entries need and no
//! others. A read-only transaction of the source is the snapshot (`Snap`); a `Copier` fills a new database on another device with
//! it, some entries at a time in the order of their keys. Between two steps the source is anybody's. `crate::session::copy` is the same for
//! SQL, `crate::shared::copy` for many threads.
//!
//! What a crash leaves of an unfinished copy is a database too, with a beginning of the snapshot (`is_part`), and nothing in it
//! says that it is not whole. So a copy must not have the name it is meant for before `finish` gave it back: `db_cli::backup`.
use crate::api::*;
#[cfg(verus_only)]
use crate::db::{device, flushes, lemma_past, lemma_reopens, lemma_synced, past, reopens, theorem};
use crate::db::Db;
use db_disk::disk::Disk;
#[cfg(verus_only)]
use db_disk::disk::{steps, Media};
#[cfg(verus_only)]
use db_disk::part::any;
#[cfg(verus_only)]
use db_txn::batch::val_view;
#[cfg(verus_only)]
use db_txn::db::{born, frame, same_risk, same_room};
#[allow(unused_imports)]
use db_txn::history::*;
use db_txn::key::copy;
#[cfg(verus_only)]
use db_txn::serial::{lemma_push, lemma_unborn_calls};
pub use db_disk::either::Flushes;
pub use dbpager::duo::Content;
#[cfg(verus_only)]
use dbpager::kv::recovers_to;
#[cfg(verus_only)]
use dbpager::pager::too_small;
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
#[allow(unused_imports)]
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// `k` comes before the place `next`; `None` is the end.
pub open spec fn before(k: Bytes, next: Option<Bytes>) -> bool {
    next matches Some(n) ==> lex_lt(k, n)
}

/// The entries of `m` before `next`, and nothing else.
pub open spec fn below(m: KvMap, next: Option<Bytes>) -> KvMap {
    m.filter_keys(|k: Bytes| before(k, next))
}

/// `s` is a beginning of `m`: all its entries up to some key, and nothing else.
pub open spec fn is_part(m: KvMap, s: KvMap) -> bool {
    exists|next: Option<Bytes>| s == #[trigger] below(m, next)
}

/// How many entries of `m` are at `next` or after it.
pub open spec fn todo(m: KvMap, next: Option<Bytes>) -> nat {
    m.dom().filter(|k: Bytes| !before(k, next)).len()
}

/// `m` with the entries `s`.
pub open spec fn with(m: KvMap, s: Seq<(Bytes, Bytes)>) -> KvMap
    decreases s.len(),
{
    if s.len() == 0 {
        m
    } else {
        with(m, s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// Where entry `i` of `s` is, and after the last where the list ends.
pub open spec fn bound(s: Seq<(Bytes, Bytes)>, i: int, hi: Option<Bytes>) -> Option<Bytes> {
    if i < s.len() {
        Some(s[i].0)
    } else {
        hi
    }
}

/// `s` is a list of entries of `m`, from its first up to `hi`, that leaves none out.
spec fn listed(s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> {
        &&& m.contains_pair((#[trigger] s[i]).0, s[i].1)
        &&& before(s[i].0, bound(s, i + 1, hi))
        &&& forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, bound(s, i + 1, hi)) ==> before(k, Some(s[i].0)) || k == s[i].0
        &&& forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, Some(s[i].0)) ==> before(k, bound(s, i + 1, hi))
    }
}

/// The store has no room for the one entry `(k, v)`, in a transaction by itself; or 2^64 transactions were opened.
pub open spec fn no_room<D: Disk>(d: &Db<D>, k: Bytes, v: Bytes) -> bool {
    ||| !d.takes(seq![(k, Some(v))])
    ||| forall|t: nat| t < u64::MAX ==> #[trigger] born(d.history(), t)
}

/// What was recorded stays, and of each moment since a crash leaves something that is `ok`.
pub open spec fn leaves_only(a: History<KvMap>, b: History<KvMap>, ok: spec_fn(KvMap) -> bool) -> bool {
    &&& a.len() <= b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
    &&& forall|k: int, r: Option<KvMap>| a.len() <= k < b.len() && #[trigger] b[k].contains(r) ==> r is Some && ok(r->0)
}

/// `d` holds exactly `m`, and so does whatever a crash leaves of it.
pub open spec fn is_copy<D: Disk>(d: &Db<D>, m: KvMap) -> bool {
    &&& d.state() == m
    &&& d.waiting() == 0
    &&& past(d).len() > 0
    &&& past(d).last() == device(d).media
    &&& forall|n: Media| #[trigger] past(d).last().crashes_to(n) ==> reopens(n, |s: KvMap| s == m)
}

pub(crate) proof fn lemma_todo(m: KvMap, a: Option<Bytes>, b: Option<Bytes>, k: Bytes)
    requires
        m.contains_key(k),
        !before(k, a),
        before(k, b),
        forall|j: Bytes| #[trigger] before(j, a) ==> before(j, b),
    ensures
        todo(m, b) < todo(m, a),
{
    let x = m.dom().filter(|k: Bytes| !before(k, a));
    let y = m.dom().filter(|k: Bytes| !before(k, b));
    assert(x.contains(k));
    assert(y.subset_of(x.remove(k)));
    vstd::set_lib::lemma_len_subset(y, x.remove(k));
}

/// All of `m`, and nothing.
proof fn lemma_ends(m: KvMap)
    ensures
        below(m, None) == m,
        below(m, Some(Seq::<u8>::empty())) == KvMap::empty(),
{
    assert(below(m, None) =~= m);
    assert(below(m, Some(Seq::<u8>::empty())) =~= KvMap::empty());
}

proof fn lemma_listed(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, m, from, hi),
        hi matches Some(h) ==> lex_lt(from, h),
    ensures
        listed(s, m, hi),
        below(m, Some(from)) == below(m, bound(s, 0, hi)),
{
    assert forall|k: Bytes, j: Bytes| #[trigger] lex_lt(k, j) implies !lex_le(j, k) by {
        lemma_lex_irrefl(k);
        if lex_lt(j, k) {
            lemma_lex_trans(k, j, k);
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies {
        &&& m.contains_pair((#[trigger] s[i]).0, s[i].1)
        &&& before(s[i].0, bound(s, i + 1, hi))
        &&& forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, bound(s, i + 1, hi)) ==> before(k, Some(s[i].0)) || k == s[i].0
        &&& forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, Some(s[i].0)) ==> before(k, bound(s, i + 1, hi))
    } by {
        assert(in_range(s[i].0, from, hi));
        if i + 1 < s.len() {
            assert(lex_lt(s[i].0, s[i + 1].0));
        }
        assert forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, bound(s, i + 1, hi)) implies before(k, Some(s[i].0)) || k
            == s[i].0 by {
            lemma_lex_total(k, s[i].0);
            if lex_lt(s[i].0, k) {
                lemma_after(s, m, from, hi, i, k);
            }
        }
        assert forall|k: Bytes| #[trigger] m.contains_key(k) && before(k, Some(s[i].0)) implies before(k, bound(s, i + 1, hi)) by {
            if let Some(b) = bound(s, i + 1, hi) {
                lemma_lex_trans(k, s[i].0, b);
            }
        }
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) implies before(k, Some(from)) == before(k, bound(s, 0, hi)) by {
        lemma_first(s, m, from, hi, k);
    }
    assert(below(m, Some(from)) =~= below(m, bound(s, 0, hi)));
}

/// No key of `m` lies between entry `i` and the next.
proof fn lemma_after(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, hi: Option<Bytes>, i: int, k: Bytes)
    requires
        is_scan(s, m, from, hi),
        0 <= i < s.len(),
        m.contains_key(k),
        lex_lt(s[i].0, k),
        before(k, bound(s, i + 1, hi)),
    ensures
        false,
{
    assert(in_range(s[i].0, from, hi));
    if s[i].0 != from {
        lemma_lex_trans(from, s[i].0, k);
    }
    if i + 1 < s.len() {
        assert(in_range(s[i + 1].0, from, hi));
        if let Some(h) = hi {
            lemma_lex_trans(k, s[i + 1].0, h);
        }
    }
    let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
    if j < i {
        assert(lex_lt(s[j].0, s[i].0));
        lemma_lex_trans(k, s[i].0, k);
    } else if j > i + 1 {
        assert(lex_lt(s[i + 1].0, s[j].0));
        lemma_lex_trans(k, s[i + 1].0, k);
    }
    lemma_lex_irrefl(k);
}

/// Nor between where the list was asked to begin and its first entry.
proof fn lemma_first(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, hi: Option<Bytes>, k: Bytes)
    requires
        is_scan(s, m, from, hi),
        hi matches Some(h) ==> lex_lt(from, h),
        m.contains_key(k),
    ensures
        before(k, Some(from)) == before(k, bound(s, 0, hi)),
{
    lemma_lex_total(k, from);
    lemma_lex_irrefl(k);
    if s.len() > 0 {
        assert(in_range(s[0].0, from, hi));
    }
    if lex_lt(k, from) {
        if let Some(b) = bound(s, 0, hi) {
            if b != from {
                lemma_lex_trans(k, from, b);
            }
        }
    } else if before(k, bound(s, 0, hi)) {
        if s.len() > 0 {
            if let Some(h) = hi {
                lemma_lex_trans(k, s[0].0, h);
            }
        }
        assert(in_range(k, from, hi));
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
        if j > 0 {
            assert(lex_lt(s[0].0, s[j].0));
            lemma_lex_trans(k, s[0].0, k);
        }
    }
    if lex_lt(from, k) && lex_lt(k, from) {
        lemma_lex_trans(k, from, k);
    }
}

/// Entry `i` leads from one beginning of `m` to the next.
proof fn lemma_one(s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>, i: int)
    requires
        listed(s, m, hi),
        0 <= i < s.len(),
    ensures
        below(m, bound(s, i, hi)).insert(s[i].0, s[i].1) == below(m, bound(s, i + 1, hi)),
{
    assert(m.contains_pair(s[i].0, s[i].1));
    assert(bound(s, i, hi) == Some(s[i].0));
    assert(below(m, bound(s, i, hi)).insert(s[i].0, s[i].1) =~= below(m, bound(s, i + 1, hi)));
}

/// The entries from `i` up to `j` lead from one beginning of `m` to a later one.
proof fn lemma_with(s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>, i: int, j: int)
    requires
        listed(s, m, hi),
        0 <= i <= j <= s.len(),
    ensures
        with(below(m, bound(s, i, hi)), s.subrange(i, j)) == below(m, bound(s, j, hi)),
        is_part(m, below(m, bound(s, i, hi))),
        is_part(m, below(m, bound(s, j, hi))),
    decreases j - i,
{
    hide(listed);
    hide(below);
    hide(bound);
    let q = s.subrange(i, j);
    if i < j {
        lemma_with(s, m, hi, i, j - 1);
        lemma_one(s, m, hi, j - 1);
        assert(q.drop_last() =~= s.subrange(i, j - 1));
        assert(q.last() == s[j - 1]);
    }
}

/// Entry `i` is one of `m`, and the first that the copy does not have.
proof fn lemma_not_there(s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>, i: int)
    requires
        listed(s, m, hi),
        0 <= i < s.len(),
    ensures
        !below(m, bound(s, i, hi)).contains_key(s[i].0),
        m.contains_pair(s[i].0, s[i].1),
{
    lemma_lex_irrefl(s[i].0);
}

/// The transaction `t` that wrote the entry `(k, v)` and nothing else has just that to commit.
proof fn lemma_lone<D: Disk>(d: &Db<D>, t: nat, k: Bytes, v: Bytes)
    requires
        d.inv(),
        d.active(t),
        !d.snapshot(t).contains_key(k),
        calls(d.history(), t) == seq![TxEv::Write((k, Some(v)))],
        d.seen(t) == d.snapshot(t).insert(k, v),
    ensures
        d.buffer(t) == seq![(k, Some(v))],
{
    let b = d.buffer(t);
    let c = calls(d.history(), t);
    d.lemma_buffer(t);
    assert(c.drop_last() =~= Seq::empty());
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).0 == k by {
        assert(wrote(c, b[i].0));
        assert(!wrote(c.drop_last(), b[i].0));
    }
    if b.len() > 1 {
        assert(lex_lt(b[0].0, b[1].0));
        lemma_lex_irrefl(k);
    }
    assert(d.seen(t).contains_pair(k, v));
    if b.len() == 1 {
        assert(b.drop_last() =~= Seq::empty());
        assert(apply(d.snapshot(t), b.drop_last()) == d.snapshot(t));
        assert(b[0] == b.last());
    }
    assert(b =~= seq![(k, Some(v))]);
}

/// What one transaction that stores `q` does, of a database whose commits are all durable: all of it, or nothing, or it died, and nobody
/// knows which.
spec fn stored<D: Disk>(a: &Db<D>, b: &Db<D>, q: Seq<(Bytes, Bytes)>, r: Result<(), DbError>) -> bool {
    a.waiting() == 0 ==> {
        let (s0, s1) = (a.state(), with(a.state(), q));
        &&& leaves_only(a.hist(), b.hist(), |s: KvMap| s == s0 || s == s1)
        &&& !b.dead() ==> b.waiting() == 0
        &&& r is Ok ==> b.state() == s1
        &&& r matches Err(e) ==> !(e is Io) ==> b.state() == s0
    }
}

/// Stores the rows from `i` up to `j` in one transaction, durably: all of them or none.
fn store<D: Disk>(d: &mut Db<D>, rows: &Vec<(Vec<u8>, Vec<u8>)>, i: usize, j: usize) -> (r: Result<(), DbError>)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
        i <= j <= rows@.len(),
    ensures
        final(d).inv(),
        final(d).lent() is None,
        final(d).faulty() == old(d).faulty(),
        final(d).made() == old(d).made(),
        r is Ok ==> !final(d).dead(),
        r matches Err(e) ==> {
            &&& e is Io <==> final(d).dead()
            &&& e is Full || e is TooBig || old(d).faulty()
            &&& !(e is Conflict)
        },
        stored(old(d), final(d), pairs_view(rows@).subrange(i as int, j as int), r),
        r matches Err(e) ==> (e is Full || e is TooBig) && j == i + 1 && !old(d).state().contains_key(rows@[i as int].0@) ==> no_room(
            final(d),
            rows@[i as int].0@,
            rows@[i as int].1@,
        ),
{
    let ghost (s, s0) = (pairs_view(rows@), d.state());
    let t = d.begin()?;
    let mut x = i;
    proof {
        lemma_unborn_calls(old(d).history(), t as nat);
        lemma_push(old(d).history(), Event::Begin { t: t as nat }, t as nat);
        assert(s.subrange(i as int, i as int) =~= Seq::empty());
    }
    while x < j
        invariant
            i <= x <= j <= rows@.len(),
            s == pairs_view(rows@),
            s0 == old(d).state(),
            d.inv(),
            !d.dead(),
            d.lent() is None,
            d.active(t as nat),
            d.newest(t as nat),
            d.faulty() == old(d).faulty(),
            d.made() == old(d).made(),
            d.hist() == old(d).hist(),
            same_risk(old(d), d),
            d.state() == s0,
            same_room(old(d), d),
            d.snapshot(t as nat) == s0,
            d.seen(t as nat) == with(s0, s.subrange(i as int, x as int)),
            x == i ==> calls(d.history(), t as nat) == Seq::<TxEv>::empty(),
            x == i + 1 ==> calls(d.history(), t as nat) == seq![TxEv::Write((s[i as int].0, Some(s[i as int].1)))],
        decreases j - x,
    {
        let ghost h = d.history();
        let ghost q = s.subrange(i as int, x + 1);
        d.write(t, copy(rows[x].0.as_slice()), Some(copy(rows[x].1.as_slice())));
        proof {
            assert(born(h, t as nat));
            lemma_push(h, d.history().last(), t as nat);
            assert(q.drop_last() =~= s.subrange(i as int, x as int));
            assert(q.last() == s[x as int]);
            assert(calls(h, t as nat).len() == 0 ==> calls(h, t as nat).push(TxEv::Write((s[x as int].0, Some(s[x as int].1)))) =~= seq![
                TxEv::Write((s[x as int].0, Some(s[x as int].1))),
            ]);
        }
        x += 1;
    }
    proof {
        if j == i + 1 && !s0.contains_key(s[i as int].0) {
            let q = s.subrange(i as int, j as int);
            assert(q.drop_last() =~= Seq::empty());
            assert(with(s0, q.drop_last()) == s0);
            assert(q.last() == s[i as int]);
            lemma_lone(d, t as nat, s[i as int].0, s[i as int].1);
        }
        if d.waiting() == 0 {
            lemma_synced(d);
        }
    }
    d.commit_lazy(t)?;
    match d.sync() {
        Ok(()) => Ok(()),
        Err(_) => Err(DbError::Io),
    }
}

/// One stretch of time after another.
proof fn lemma_chain(a: History<KvMap>, b: History<KvMap>, c: History<KvMap>, one: spec_fn(KvMap) -> bool, ok: spec_fn(KvMap) -> bool)
    requires
        leaves_only(a, b, ok),
        leaves_only(b, c, one),
        forall|s: KvMap| #[trigger] one(s) ==> ok(s),
    ensures
        leaves_only(a, c, ok),
{
    assert forall|k: int, r: Option<KvMap>| a.len() <= k < c.len() && #[trigger] c[k].contains(r) implies r is Some && ok(r->0) by {
        if k < b.len() {
            assert(b[k].contains(r));
        } else {
            assert(one(r->0));
        }
    }
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] c[k] == a[k] by {
        assert(b[k] == a[k]);
    }
}

/// `d` holds what `m` has before `next`, durably.
pub closed spec fn has_below<D: Disk>(d: &Db<D>, m: KvMap, next: Option<Bytes>) -> bool {
    d.waiting() == 0 && d.state() == below(m, next)
}

/// From `a` to `b` a crash left beginnings of `m` only.
pub closed spec fn left_parts<D: Disk>(a: &Db<D>, b: &Db<D>, m: KvMap) -> bool {
    leaves_only(a.hist(), b.hist(), |s: KvMap| is_part(m, s))
}

/// One transaction of `pour`, from `a` to `b`, with the entries from `i` up to `j`.
proof fn lemma_poured<D: Disk>(o: &Db<D>, a: &Db<D>, b: &Db<D>, s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>, i: int, j: int, r: Result<
    (),
    DbError,
>)
    requires
        listed(s, m, hi),
        0 <= i < j <= s.len(),
        has_below(a, m, bound(s, i, hi)),
        left_parts(o, a, m),
        stored(a, b, s.subrange(i, j), r),
        r is Ok ==> !b.dead(),
        r matches Err(e) ==> (e is Io <==> b.dead()),
    ensures
        left_parts(o, b, m),
        r is Ok ==> has_below(b, m, bound(s, j, hi)),
        r is Err && !b.dead() ==> has_below(b, m, bound(s, i, hi)),
        !a.state().contains_key(s[i].0),
{
    lemma_with(s, m, hi, i, j);
    lemma_not_there(s, m, hi, i);
    let (s0, s1) = (below(m, bound(s, i, hi)), below(m, bound(s, j, hi)));
    lemma_chain(o.hist(), a.hist(), b.hist(), |s: KvMap| s == s0 || s == s1, |s: KvMap| is_part(m, s));
}

/// `d`, which was `o` when `pour` began, has what comes before entry `i` of the list `s`, if `o` was as `pour` wants it.
spec fn so_far<D: Disk>(o: &Db<D>, d: &Db<D>, s: Seq<(Bytes, Bytes)>, m: KvMap, hi: Option<Bytes>, i: int) -> bool {
    listed(s, m, hi) && has_below(o, m, bound(s, 0, hi)) ==> left_parts(o, d, m) && (!d.dead() ==> has_below(d, m, bound(s, i, hi)))
}

/// One transaction of `pour`: `store`, said of a list `s` of entries of `m`, when `d` held what comes before them and `o` is where it began.
fn pour1<D: Disk>(
    d: &mut Db<D>,
    rows: &Vec<(Vec<u8>, Vec<u8>)>,
    i: usize,
    j: usize,
    Ghost(o): Ghost<Db<D>>,
    Ghost(m): Ghost<KvMap>,
    Ghost(hi): Ghost<Option<Bytes>>,
) -> (r: Result<(), DbError>)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
        i < j <= rows@.len(),
    ensures
        final(d).inv(),
        final(d).lent() is None,
        final(d).faulty() == old(d).faulty(),
        final(d).made() == old(d).made(),
        r is Ok ==> !final(d).dead(),
        r matches Err(e) ==> (e is Io <==> final(d).dead()) && (e is Full || e is TooBig || old(d).faulty()),
        so_far(&o, old(d), pairs_view(rows@), m, hi, i as int) ==> {
            let s = pairs_view(rows@);
            &&& so_far(&o, final(d), s, m, hi, if r is Ok { j as int } else { i as int })
            &&& listed(s, m, hi) && has_below(&o, m, bound(s, 0, hi)) ==> (r matches Err(e) ==> (e is Full || e is TooBig) && j == i + 1
                ==> no_room(final(d), s[i as int].0, s[i as int].1))
        },
{
    hide(listed);
    hide(stored);
    hide(no_room);
    hide(bound);
    let ghost s = pairs_view(rows@);
    let r = store(d, rows, i, j);
    proof {
        assert(s[i as int] == (rows@[i as int].0@, rows@[i as int].1@));
        if so_far(&o, old(d), s, m, hi, i as int) && listed(s, m, hi) && has_below(&o, m, bound(s, 0, hi)) {
            lemma_poured(&o, old(d), d, s, m, hi, i as int, j as int, r);
        }
    }
    r
}

/// Where the next `size` of `n` end.
fn upto(i: usize, size: usize, n: usize) -> (j: usize)
    requires
        i < n,
        size > 0,
    ensures
        i < j <= n,
        j - i <= size,
{
    if size < n - i {
        i + size
    } else {
        n
    }
}

/// One turn of `pour`, from entry `i` on with `size` entries: where to go on and with how many, or why entry `i` is not stored.
fn turn<D: Disk>(
    d: &mut Db<D>,
    rows: &Vec<(Vec<u8>, Vec<u8>)>,
    i: usize,
    size: usize,
    Ghost(o): Ghost<Db<D>>,
    Ghost(m): Ghost<KvMap>,
    Ghost(hi): Ghost<Option<Bytes>>,
) -> (r: Result<(usize, usize), DbError>)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
        i < rows@.len(),
        size > 0,
    ensures
        final(d).inv(),
        final(d).lent() is None,
        final(d).faulty() == old(d).faulty(),
        final(d).made() == old(d).made(),
        r matches Ok(x) ==> {
            &&& !final(d).dead()
            &&& i < x.0 <= rows@.len() && x.1 == size || x.0 == i && 0 < x.1 < size
        },
        r matches Err(e) ==> (e is Io <==> final(d).dead()) && (e is Full || e is TooBig || old(d).faulty()),
        so_far(&o, old(d), pairs_view(rows@), m, hi, i as int) ==> {
            let s = pairs_view(rows@);
            &&& so_far(&o, final(d), s, m, hi, if r is Ok { r->Ok_0.0 as int } else { i as int })
            &&& listed(s, m, hi) && has_below(&o, m, bound(s, 0, hi)) ==> (r matches Err(e) ==> (e is Full || e is TooBig) ==> no_room(
                final(d),
                s[i as int].0,
                s[i as int].1,
            ))
        },
{
    hide(so_far);
    hide(pairs_view);
    hide(listed);
    hide(no_room);
    hide(bound);
    hide(has_below);
    let j = upto(i, size, rows.len());
    match pour1(d, rows, i, j, Ghost(o), Ghost(m), Ghost(hi)) {
        Ok(()) => Ok((j, size)),
        Err(e) => {
            if j - i == 1 || !matches!(e, DbError::Full | DbError::TooBig) {
                Err(e)
            } else {
                Ok((i, (j - i) / 2))
            }
        },
    }
}

/// Stores the rows, in their order, by transactions as large as go through: one that the store has no room for is tried
/// again with half as many. Returns how many are stored; fewer than all with the reason why the next one is not.
fn pour<D: Disk>(d: &mut Db<D>, rows: &Vec<(Vec<u8>, Vec<u8>)>, Ghost(m): Ghost<KvMap>, Ghost(hi): Ghost<Option<Bytes>>) -> (r: (
    usize,
    Result<(), DbError>,
))
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
    ensures
        final(d).inv(),
        final(d).lent() is None,
        final(d).faulty() == old(d).faulty(),
        final(d).made() == old(d).made(),
        r.1 is Ok ==> r.0 == rows@.len() && !final(d).dead(),
        r.1 matches Err(e) ==> {
            &&& r.0 < rows@.len()
            &&& e is Io <==> final(d).dead()
            &&& e is Full || e is TooBig || old(d).faulty()
        },
        so_far(old(d), final(d), pairs_view(rows@), m, hi, r.0 as int),
        listed(pairs_view(rows@), m, hi) && has_below(old(d), m, bound(pairs_view(rows@), 0, hi)) ==> {
            let s = pairs_view(rows@);
            r.1 matches Err(e) ==> (e is Full || e is TooBig) ==> no_room(final(d), s[r.0 as int].0, s[r.0 as int].1)
        },
{
    hide(so_far);
    hide(pairs_view);
    hide(listed);
    hide(no_room);
    hide(bound);
    hide(has_below);
    let n = rows.len();
    let ghost s = pairs_view(rows@);
    let mut i = 0;
    let mut size = n;
    assert(so_far(d, d, s, m, hi, 0)) by {
        reveal(so_far);
    }
    while i < n
        invariant
            i <= n == rows@.len(),
            i < n ==> size > 0,
            s == pairs_view(rows@),
            d.inv(),
            !d.dead(),
            d.lent() is None,
            d.faulty() == old(d).faulty(),
            d.made() == old(d).made(),
            so_far(old(d), d, s, m, hi, i as int),
        decreases n - i, size,
    {
        match turn(d, rows, i, size, Ghost(*old(d)), Ghost(m), Ghost(hi)) {
            Ok(x) => {
                i = x.0;
                size = x.1;
            },
            Err(e) => return (i, Err(e)),
        }
    }
    (i, Ok(()))
}

/// Which of the two databases a step failed in, and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// `NoTxn`: the snapshot's transaction has ended. `Read`, `Corrupt` and `Busy`: the step can be tried again.
    Source(Error),
    /// `Full`, `TooBig`: the next entry alone does not fit, the pages or the log. `Io`: the copy is lost.
    Dest(Error),
}

/// A database being made of a snapshot. It is nobody else's until `finish` gives it back.
pub struct Copier<E: Disk> {
    to: Database<E>,
    /// Where to go on; `None` when all is there.
    next: Option<Vec<u8>>,
    #[allow(dead_code)]
    snap: Ghost<KvMap>,
    /// The moments of the device from here on are the copy's, the first with nothing in it yet.
    #[allow(dead_code)]
    start: Ghost<nat>,
}

impl<E: Disk> Copier<E> {
    /// Nobody flushes it but this.
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.to.whole() ==> self.to.db().lent() is None
    }

    /// The database so far.
    pub closed spec fn db(&self) -> Db<E> {
        self.to.db()
    }

    /// Its device failed, or panicked: there is nothing to go on with.
    pub closed spec fn closed(&self) -> bool {
        self.to.closed()
    }

    pub closed spec fn whole(&self) -> bool {
        self.to.whole()
    }

    /// What it is to be a copy of.
    pub closed spec fn snap(&self) -> KvMap {
        self.snap@
    }

    pub closed spec fn next(&self) -> Option<Bytes> {
        val_view(self.next)
    }

    pub closed spec fn start(&self) -> nat {
        self.start@
    }

    /// The copy has the snapshot's entries before `next` and nothing else, all durable; and a crash, whenever it came since the
    /// copy began, left a beginning of the snapshot.
    pub open spec fn on_track(&self) -> bool {
        self.whole() ==> {
            &&& self.start() < self.db().hist().len()
            &&& forall|k: int, r: Option<KvMap>|
                self.start() <= k < self.db().hist().len() && #[trigger] self.db().hist()[k].contains(r) ==> r is Some && is_part(
                    self.snap(),
                    r->0,
                )
            &&& !self.closed() ==> self.db().waiting() == 0 && self.db().state() == below(self.snap(), self.next())
        }
    }

    /// The claim about an unfinished copy: at every moment since it began, inside a step as between two, a crash left a database, and in it a
    /// beginning of the snapshot; between two steps, what the copy has. So it can be opened, and only its name can say that it is not whole.
    pub proof fn theorem(tracked &self)
        requires
            self.whole(),
            self.on_track(),
        ensures
            self.start() < past(&self.db()).len(),
            past(&self.db()).last() == device(&self.db()).media,
            forall|k: int, n: Media|
                self.start() <= k < past(&self.db()).len() && #[trigger] past(&self.db())[k].crashes_to(n) ==> reopens(
                    n,
                    |s: KvMap| is_part(self.snap(), s),
                ),
            !self.closed() ==> is_copy(&self.db(), below(self.snap(), self.next())),
    {
        let d = self.db();
        self.to.theorem();
        lemma_past(&d);
        assert forall|k: int, n: Media| self.start() <= k < past(&d).len() && #[trigger] past(&d)[k].crashes_to(n) implies reopens(
            n,
            |s: KvMap| is_part(self.snap(), s),
        ) by {
            assert(d.hist()[k] == recovers_to(past(&d)[k]));
            lemma_reopens(past(&d)[k], n, |s: KvMap| is_part(self.snap(), s));
        }
    }

    /// `what` is what the source was made for, `k` how often it flushes.
    pub(crate) fn create(dev: E, log: u64, m: Ghost<KvMap>, what: Content, k: Flushes) -> (r: Result<Self, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == m@ && c.next() == Some(Seq::<u8>::empty())
                && steps(dev@, device(&c.db()), any()) && flushes(&c.db()) == k,
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        let to = Database::create_as(dev, log, what, k)?;
        let ghost d = to.db();
        let next: Vec<u8> = Vec::new();
        proof {
            to.theorem();
            d.lemma_none_waits();
            d.lemma_leaves();
            lemma_ends(m@);
            assert(next@ =~= Seq::<u8>::empty());
            assert(is_part(m@, below(m@, Some(next@))));
            assert forall|r: Option<KvMap>| #[trigger] d.hist().last().contains(r) implies r is Some && is_part(m@, r->0) by {
                assert(d.leaves(r->0));
            }
        }
        let c = Copier { to, next: Some(next), snap: m, start: Ghost((d.hist().len() - 1) as nat) };
        assert(c.start() < c.db().hist().len());
        assert(c.next() == Some(next@));
        assert(c.db().waiting() == 0);
        assert(steps(dev@, device(&c.db()), any()));
        assert forall|k: int, r: Option<KvMap>|
            c.start() <= k < c.db().hist().len() && #[trigger] c.db().hist()[k].contains(r) implies r is Some && is_part(c.snap(), r->0) by {
            assert(d.hist().last().contains(r));
        }
        assert(c.db().state() == below(c.snap(), c.next()));
        Ok(c)
    }

    pub fn is_closed(&self) -> (r: bool)
        ensures
            r == self.closed(),
    {
        self.to.is_closed()
    }

    /// The key to go on from.
    pub(crate) fn place(&self) -> (r: Option<&[u8]>)
        ensures
            opt_view(r) == self.next(),
    {
        match &self.next {
            Some(k) => Some(k.as_slice()),
            None => None,
        }
    }

    /// Whether the copy is whole.
    pub fn is_done(&self) -> (r: bool)
        ensures
            r == (self.next() is None),
    {
        self.next.is_none()
    }

    /// What `pour` did to the database of a copier on track.
    proof fn lemma_taken(a: &Self, b: &Self, s: Seq<(Bytes, Bytes)>, hi: Option<Bytes>, n: int)
        requires
            a.whole(),
            a.on_track(),
            b.snap() == a.snap(),
            b.start() == a.start(),
            left_parts(&a.db(), &b.db(), a.snap()),
            !b.closed() ==> has_below(&b.db(), b.snap(), bound(s, n, hi)) && b.next() == bound(s, n, hi),
        ensures
            b.on_track(),
    {
        assert forall|k: int, r: Option<KvMap>| b.start() <= k < b.db().hist().len() && #[trigger] b.db().hist()[k].contains(r) implies r
            is Some && is_part(b.snap(), r->0) by {
            assert(k < a.db().hist().len() ==> a.db().hist()[k].contains(r));
        }
    }

    /// What `pour` needs of a copier on track.
    proof fn lemma_ready(&self, c: Chunk)
        requires
            !self.closed(),
            self.on_track(),
            gives(c, self.snap(), self.next()),
        ensures
            listed(pairs_view(c.rows@), self.snap(), ends(c.next, None)),
            has_below(&self.db(), self.snap(), bound(pairs_view(c.rows@), 0, ends(c.next, None))),
    {
        lemma_listed(pairs_view(c.rows@), self.snap(), self.next()->0, ends(c.next, None));
    }

    /// Stores what was read of the snapshot from `next` on, the entries `c` (`gives`). If one alone has no room, those before it are there.
    fn take_in(&mut self, c: Chunk) -> (r: Result<(), Error>)
        ensures
            final(self).snap() == old(self).snap(),
            final(self).start() == old(self).start(),
            old(self).closed() ==> r == Err::<(), Error>(Error::Closed) && *final(self) == *old(self),
            !old(self).closed() ==> {
                &&& final(self).whole()
                &&& final(self).db().faulty() == old(self).db().faulty()
                &&& final(self).db().made() == old(self).db().made()
                &&& r is Ok ==> !final(self).closed() && final(self).next() == ends(c.next, None)
                &&& r matches Err(e) ==> (e is Io <==> final(self).closed()) && (e is Full || e is TooBig || old(self).db().faulty())
            },
            old(self).on_track() && gives(c, old(self).snap(), old(self).next()) ==> {
                &&& final(self).on_track()
                &&& r matches Err(e) ==> (e is Full || e is TooBig) ==> final(self).stuck()
            },
    {
        hide(listed);
        hide(gives);
        hide(no_room);
        hide(Copier::on_track);
        if self.to.is_closed() {
            return Err(Error::Closed);
        }
        let ghost o = *self;
        let ghost (s, hi, m) = (pairs_view(c.rows@), ends(c.next, None), self.snap@);
        let ghost good = self.on_track() && gives(c, m, self.next());
        proof {
            if good {
                self.lemma_ready(c);
            }
        }
        proof {
            use_type_invariant(&*self);
        }
        let mut d = match self.to.take() {
            Some(d) => d,
            None => return Err(Error::Closed),
        };
        let (n, r) = pour(&mut d, &c.rows, self.snap, Ghost(hi));
        self.to = Database::of(d);
        let r = match r {
            Ok(()) => {
                self.next = c.next;
                Ok(())
            },
            Err(e) => {
                assert(s[n as int] == (c.rows@[n as int].0@, c.rows@[n as int].1@));
                self.next = Some(copy(c.rows[n].0.as_slice()));
                Err(error(e))
            },
        };
        proof {
            if good {
                Self::lemma_taken(&o, self, s, hi, n as int);
                if r is Err {
                    lemma_not_there(s, m, hi, n as int);
                }
            }
        }
        r
    }

    /// The second half of a step whose first half read `c` for this copy (`shared::Txn::read_for`): stores it; `true` when all is there.
    pub fn add(&mut self, c: Chunk) -> (r: Result<bool, Stop>)
        ensures
            stepped(old(self), final(self), old(self).snap(), old(self).next() is Some ==> gives(c, old(self).snap(), old(self).next()), r),
            !(r matches Err(Stop::Source(_))),
    {
        if self.is_closed() {
            return Err(Stop::Dest(Error::Closed));
        }
        if self.is_done() {
            return Ok(true);
        }
        let m = self.snap;
        go_on(self, c, m)
    }

    /// The entry at `next` is one of the snapshot, and there is no room for it, not even alone.
    pub open spec fn stuck(&self) -> bool {
        &&& self.next() matches Some(k) && self.snap().contains_key(k) && no_room(&self.db(), k, self.snap()[k])
    }

    /// The copy, once it is whole: durable, and nothing else is ever found on its device from here on. `Err`: it is not whole,
    /// or its device failed.
    pub fn finish(self) -> (r: Result<Database<E>, Self>)
        ensures
            r matches Ok(d) ==> self.next() is None && !d.closed() && d.db() == self.db() && d.db().lent() is None && (self.on_track() ==> is_copy(&d.db(), self.snap())),
            r matches Err(c) ==> c == self && (self.closed() || self.next() is Some),
    {
        proof {
            use_type_invariant(&self);
        }
        if self.is_closed() || !self.is_done() {
            return Err(self);
        }
        proof {
            if self.on_track() {
                self.theorem();
                lemma_ends(self.snap());
            }
        }
        Ok(self.to)
    }
}

/// `c` is what a read of `m` from `next` on gives.
pub open spec fn gives(c: Chunk, m: KvMap, next: Option<Bytes>) -> bool {
    next matches Some(from) && is_scan(pairs_view(c.rows@), m, from, ends(c.next, None)) && goes_on(c.next, from, None) && (c.next is Some
        ==> c.rows@.len() > 0)
}

/// What a copier `b` is after a step of `a` with a snapshot `m` of the source: `on`, if the step read `m`.
pub open spec fn stepped<E: Disk>(a: &Copier<E>, b: &Copier<E>, m: KvMap, on: bool, r: Result<bool, Stop>) -> bool {
    &&& b.snap() == a.snap() && b.start() == a.start()
    &&& r matches Ok(done) ==> !a.closed() && !b.closed() && done == (b.next() is None)
    &&& r matches Err(Stop::Source(_)) ==> *b == *a
    &&& r matches Err(Stop::Dest(e)) ==> if a.closed() {
        e is Closed && *b == *a
    } else {
        (e is Io <==> b.closed()) && (e is Full || e is TooBig || a.db().faulty())
    }
    &&& on && a.on_track() && a.snap() == m ==> {
        &&& b.on_track()
        // so many steps at most as there are entries, and one more
        &&& r matches Ok(done) ==> !done ==> todo(m, b.next()) < todo(m, a.next())
        &&& r matches Err(Stop::Dest(e)) ==> (e is Full || e is TooBig) ==> b.stuck()
    }
}

/// A step's second half: what was read goes into the copy.
pub(crate) fn go_on<E: Disk>(to: &mut Copier<E>, c: Chunk, Ghost(m): Ghost<KvMap>) -> (r: Result<bool, Stop>)
    requires
        !old(to).closed(),
    ensures
        stepped(old(to), final(to), m, gives(c, m, old(to).next()), r),
        !(r matches Err(Stop::Source(_))),
{
    let ghost (s, a, hi) = (pairs_view(c.rows@), to.next(), ends(c.next, None));
    match to.take_in(c) {
        Ok(()) => {
            proof {
                if gives(c, m, a) && hi is Some {
                    let (from, h) = (a->0, hi->0);
                    assert(in_range(s[0].0, from, hi) && m.contains_pair(s[0].0, s[0].1));
                    lemma_lex_irrefl(from);
                    if lex_lt(s[0].0, from) {
                        lemma_lex_trans(from, s[0].0, from);
                    }
                    assert forall|j: Bytes| #[trigger] before(j, a) implies before(j, hi) by {
                        lemma_lex_trans(j, from, h);
                    }
                    lemma_todo(m, a, hi, s[0].0);
                }
            }
            Ok(to.is_done())
        },
        Err(e) => Err(Stop::Dest(e)),
    }
}

/// `es` are reads of ranges in `t`.
pub open spec fn reads_of(es: Seq<Event>, t: nat) -> bool {
    forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i] matches Event::Call { t: u, ev } && u == t && ev is Scan)
}

/// What reading for a copy does to the source: nothing but reads in the history of the snapshot's transaction.
pub open spec fn only_read<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat) -> bool {
    &&& read_only(a, b, t)
    &&& exists|es: Seq<Event>| #[trigger] reads_of(es, t) && b.history() == a.history() + es
}

/// `[from, mid)` and then `[mid, hi)`.
proof fn lemma_join(x: Seq<(Bytes, Bytes)>, y: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, mid: Bytes, hi: Option<Bytes>)
    requires
        is_scan(x, m, from, Some(mid)),
        is_scan(y, m, mid, hi),
        lex_lt(from, mid),
        hi matches Some(h) ==> lex_lt(mid, h),
    ensures
        is_scan(x + y, m, from, hi),
{
    let s = x + y;
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, from, hi) && m.contains_pair(s[i].0, s[i].1) by {
        let k = s[i].0;
        if i < x.len() {
            assert(s[i] == x[i]);
            if let Some(h) = hi {
                lemma_lex_trans(k, mid, h);
            }
        } else {
            assert(s[i] == y[i - x.len()]);
            if k != mid {
                lemma_lex_trans(from, mid, k);
            }
        }
    }
    assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() implies lex_lt(s[i].0, s[j].0) by {
        if j < x.len() {
            assert(lex_lt(x[i].0, x[j].0));
        } else if i >= x.len() {
            assert(lex_lt(y[i - x.len()].0, y[j - x.len()].0));
        } else {
            assert(in_range(x[i].0, from, Some(mid)));
            assert(in_range(y[j - x.len()].0, mid, hi));
            if s[j].0 != mid {
                lemma_lex_trans(s[i].0, mid, s[j].0);
            }
        }
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, from, hi) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == k by {
        lemma_lex_total(k, mid);
        if lex_lt(k, mid) {
            assert(in_range(k, from, Some(mid)));
            let i = choose|i: int| 0 <= i < x.len() && (#[trigger] x[i]).0 == k;
            assert(s[i].0 == k);
        } else {
            assert(in_range(k, mid, hi));
            let i = choose|i: int| 0 <= i < y.len() && (#[trigger] y[i]).0 == k;
            assert(s[x.len() + i].0 == k);
        }
    }
}

/// A read goes on with another.
pub(crate) proof fn lemma_gives(x: Chunk, y: Chunk, z: Chunk, m: KvMap, from: Bytes)
    requires
        gives(x, m, Some(from)),
        x.next matches Some(n) && gives(y, m, Some(n@)),
        z.rows@ == x.rows@ + y.rows@,
        z.next == y.next,
    ensures
        gives(z, m, Some(from)),
{
    let mid = x.next->0@;
    lemma_join(pairs_view(x.rows@), pairs_view(y.rows@), m, from, mid, ends(y.next, None));
    assert(pairs_view(z.rows@) =~= pairs_view(x.rows@) + pairs_view(y.rows@));
    if let Some(n) = y.next {
        lemma_lex_trans(from, mid, n@);
    }
}

/// The bytes at which a read for a copy stops, whatever it was asked for. What it holds is less than this and one page of entries, or one
/// long value.
pub const ENOUGH: usize = 0x10_0000;

/// What the entries take in memory, or more than `ENOUGH`.
pub(crate) fn mass(rows: &Vec<(Vec<u8>, Vec<u8>)>) -> usize {
    let mut n: usize = 0;
    for i in 0..rows.len() {
        n = n.saturating_add(rows[i].0.len()).saturating_add(rows[i].1.len());
    }
    n
}

/// Reads entries of `t` from `from` on, page after page, until there are `most` or they are `ENOUGH`: a page has few, and a
/// step of a copy costs a flush.
pub(crate) fn gather<D: Disk>(d: &mut Db<D>, t: u64, from: &[u8], most: usize) -> (r: Result<Chunk, DbError>)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).active(t as nat),
    ensures
        final(d).inv(),
        only_read(old(d), final(d), t as nat),
        r matches Ok(c) ==> gives(c, old(d).seen(t as nat), Some(from@)) && c.rows@.len() <= if most == 0 { 1 } else { most },
        r is Err ==> old(d).faulty() || old(d).lent() is Some,
{
    hide(is_scan);
    let top = if most == 0 {
        1
    } else {
        most
    };
    let ghost m = d.seen(t as nat);
    let r = d.chunk(t, from, None, top);
    let ghost mut es: Seq<Event> = Seq::empty();
    proof {
        if r is Ok {
            es = seq![d.history().last()];
            assert(old(d).history().push(es[0]).last() == es[0]);
            assert(old(d).history() + es =~= old(d).history().push(es[0]));
        } else {
            assert(old(d).history() + es =~= old(d).history());
        }
        assert(reads_of(es, t as nat));
    }
    let mut c = r?;
    let mut n = mass(&c.rows);
    while c.next.is_some() && c.rows.len() < top && n < ENOUGH
        invariant
            m == old(d).seen(t as nat),
            d.inv(),
            !old(d).dead(),
            read_only(old(d), d, t as nat),
            reads_of(es, t as nat),
            d.history() == old(d).history() + es,
            gives(c, m, Some(from@)),
            c.rows@.len() <= top == if most == 0 { 1 } else { most },
        decreases top - c.rows@.len(),
    {
        let ghost (a, x) = (*d, c);
        let r = match &c.next {
            Some(k) => d.chunk(t, k.as_slice(), None, top - c.rows.len()),
            None => return Ok(c),
        };
        let more = match r {
            Ok(more) => more,
            // what there is will do; who asks again gets the error
            Err(_) => return Ok(c),
        };
        proof {
            let e = d.history().last();
            assert(a.history().push(e).last() == e);
            assert(old(d).history() + es.push(e) =~= (old(d).history() + es).push(e));
            es = es.push(e);
            assert(reads_of(es, t as nat) && d.history() == old(d).history() + es);
        }
        if more.rows.len() == 0 {
            proof {
                let z = Chunk { rows: c.rows, next: more.next, pages: c.pages };
                assert(z.rows@ =~= x.rows@ + more.rows@);
                lemma_gives(x, more, z, m, from@);
            }
            c.next = more.next;
            return Ok(c);
        }
        n = n.saturating_add(mass(&more.rows));
        let ghost y = more;
        let mut more = more;
        c.rows.append(&mut more.rows);
        c.next = more.next;
        proof {
            lemma_gives(x, y, c, m, from@);
        }
    }
    Ok(c)
}

/// A transaction of the source that only reads: the snapshot.
pub struct Snap {
    t: u64,
    /// How often its database flushes.
    k: Flushes,
    #[allow(dead_code)]
    m: Ghost<KvMap>,
}

impl Snap {
    pub closed spec fn id(&self) -> nat {
        self.t as nat
    }

    pub closed spec fn snap(&self) -> KvMap {
        self.m@
    }

    /// How often a commit flushes in the source, and so in the copy.
    pub closed spec fn flushes(&self) -> Flushes {
        self.k
    }

    /// It is one of `src`, and nobody but this copy used it. Others may have done what they like (`lemma_kept`).
    pub open spec fn of<D: Disk>(&self, src: &Database<D>) -> bool {
        src.whole() && src.db().active(self.id()) && src.db().seen(self.id()) == self.snap()
    }

    /// Whatever the source does in other transactions, the snapshot stays. `es` is what a call, or many, added to the history.
    pub proof fn lemma_kept<D: Disk>(&self, a: &Database<D>, b: &Database<D>, es: Seq<Event>)
        requires
            self.of(a),
            b.whole(),
            frame(&a.db(), &b.db()),
            b.db().history() == a.db().history() + es,
            forall|i: int| 0 <= i < es.len() ==> !of(#[trigger] es[i], self.id()),
        ensures
            self.of(b),
    {
        lemma_others(a.db().history(), es, self.id());
        assert(born(a.db().history(), self.id()));
    }

    /// Takes the committed contents of `src` as they are now: those that the transactions committed so far lead to, one after
    /// the other (`Database::theorem` of `src`).
    pub fn begin<D: Disk>(src: &mut Database<D>) -> (r: Result<Self, Error>)
        ensures
            old(src).closed() ==> r == Err::<Self, Error>(Error::Closed) && *final(src) == *old(src),
            !old(src).closed() ==> final(src).whole() && quiet(&old(src).db(), &final(src).db()),
            r matches Ok(s) ==> {
                &&& s.of(final(src))
                &&& s.snap() == old(src).db().state()
                &&& s.flushes() == flushes(&old(src).db())
                &&& status(old(src).db().history(), s.id()) is Unborn
                &&& final(src).db().history() == old(src).db().history().push(Event::Begin { t: s.id() })
            },
            r matches Err(e) ==> !old(src).closed() ==> e is Full && final(src).db().history() == old(src).db().history(),
    {
        let ghost m = src.db().state();
        let k = src.flushes();
        let t = src.begin()?;
        match k {
            Some(k) => Ok(Snap { t, k, m: Ghost(m) }),
            None => Err(Error::Closed),
        }
    }

    /// Entries of the snapshot from `from` on, at most `most` and at least one if there is one, and where to go on (`gather`).
    pub fn rows<D: Disk>(&self, src: &mut Database<D>, from: &[u8], most: usize) -> (r: Result<Chunk, Error>)
        ensures
            old(src).refusal_of(self.id()) matches Some(e) ==> r == Err::<Chunk, Error>(e) && *final(src) == *old(src),
            old(src).refusal_of(self.id()) is None ==> {
                &&& final(src).whole() && only_read(&old(src).db(), &final(src).db(), self.id())
                &&& r matches Err(e) ==> looked_in_vain(e, old(src).db().faulty(), old(src).db().lent() is Some)
            },
            self.of(old(src)) ==> self.of(final(src)),
            r matches Ok(c) ==> c.rows@.len() <= if most == 0 { 1 } else { most } && (self.of(old(src)) ==> gives(
                c,
                self.snap(),
                Some(from@),
            )),
    {
        if src.is_closed() {
            return Err(Error::Closed);
        }
        if !src.is_active(self.t) {
            return Err(Error::NoTxn);
        }
        let mut d = match src.take() {
            Some(d) => d,
            None => return Err(Error::Closed),
        };
        let r = gather(&mut d, self.t, from, most);
        let lent = d.is_lent();
        *src = Database::of(d);
        match r {
            Ok(c) => Ok(c),
            Err(e) => Err(if lent { Error::Busy } else { read_error(e) }),
        }
    }

    /// A new, empty copy to be, with a log of the kind the source has, on a device nobody looks at yet; `log` as in `Database::create`. A crash before this returns can leave anything.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.snap() && c.next() == Some(
                Seq::<u8>::empty(),
            ) && steps(dev@, device(&c.db()), any()) && flushes(&c.db()) == self.flushes(),
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        self.copier_for(dev, log, Content::Pairs)
    }

    /// The same from a file that was made for `what`, which the copy will say too.
    pub fn copier_for<E: Disk>(&self, dev: E, log: u64, what: Content) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.snap() && c.next() == Some(
                Seq::<u8>::empty(),
            ) && steps(dev@, device(&c.db()), any()) && flushes(&c.db()) == self.flushes(),
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        Copier::create(dev, log, self.m, what, self.k)
    }

    /// Copies at most `most` entries more; `true` when all are there. In memory are those entries, twice, and no more than
    /// about `ENOUGH` bytes of them or one long value. After an error the source and the copy are as good as before, unless the error says that a device failed.
    pub fn step<D: Disk, E: Disk>(&self, src: &mut Database<D>, to: &mut Copier<E>, most: usize) -> (r: Result<bool, Stop>)
        ensures
            stepped(old(to), final(to), self.snap(), self.of(old(src)), r),
            *final(src) == *old(src) || old(src).refusal_of(self.id()) is None && final(src).whole() && only_read(&old(src).db(), &final(src).db(), self.id()),
            self.of(old(src)) ==> self.of(final(src)),
            r matches Err(Stop::Source(e)) ==> old(src).refusal_of(self.id()) == Some(e) || old(src).refusal_of(self.id()) is None
                && looked_in_vain(e, old(src).db().faulty(), old(src).db().lent() is Some),
    {
        if to.is_closed() {
            return Err(Stop::Dest(Error::Closed));
        }
        let r = match to.place() {
            Some(from) => self.rows(src, from, most),
            None => return Ok(true),
        };
        match r {
            Ok(c) => go_on(to, c, self.m),
            Err(e) => Err(Stop::Source(e)),
        }
    }

    /// Ends the transaction; until then the source keeps in memory what was changed since it began.
    pub fn end<D: Disk>(self, src: &mut Database<D>) -> (r: Result<(), Error>)
        ensures
            r is Ok <==> old(src).whole() && old(src).db().active(self.id()),
            r is Err ==> *final(src) == *old(src),
            r is Ok ==> {
                &&& final(src).whole()
                &&& quiet(&old(src).db(), &final(src).db())
                &&& final(src).db().history() == old(src).db().history().push(Event::Abort { t: self.id() })
            },
    {
        src.abort(self.t)
    }
}

/// Events of others are nothing to `t`.
pub(crate) proof fn lemma_others(h: Seq<Event>, es: Seq<Event>, t: nat)
    requires
        forall|i: int| 0 <= i < es.len() ==> !of(#[trigger] es[i], t),
    ensures
        status(h + es, t) == status(h, t),
        calls(h + es, t) == calls(h, t),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(h + es =~= h);
    } else {
        lemma_others(h, es.drop_last(), t);
        assert(h + es =~= (h + es.drop_last()).push(es.last()));
        lemma_push(h + es.drop_last(), es.last(), t);
    }
}

/// The history `h` got one more transaction, which only read and then ended; or nothing, when none could begin.
pub open spec fn one_reader(h: Seq<Event>, g: Seq<Event>) -> bool {
    ||| g == h
    ||| exists|t: nat, es: Seq<Event>| #[trigger] reads_of(es, t) && status(h, t) is Unborn && g == (h.push(Event::Begin { t }) + es).push(
        Event::Abort { t },
    )
}

/// The whole copy in one call, for a source that nobody else uses meanwhile: `most` entries a step, on the new device `dev`.
/// The source is as it was, and has one more transaction in its history (`one_reader`).
pub fn copy_all<D: Disk, E: Disk>(src: &mut Database<D>, dev: E, log: u64, most: usize) -> (r: Result<Database<E>, Stop>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> !d.closed() && is_copy(&d.db(), old(src).db().state()),
        old(src).closed() ==> *final(src) == *old(src),
        !old(src).closed() ==> final(src).whole() && quiet(&old(src).db(), &final(src).db()) && one_reader(
            old(src).db().history(),
            final(src).db().history(),
        ),
{
    let s = match Snap::begin(src) {
        Ok(s) => s,
        Err(e) => return Err(Stop::Source(e)),
    };
    let ghost h = src.db().history();
    let r = copy_steps(src, &s, dev, log, most);
    proof {
        let es = choose|es: Seq<Event>| #[trigger] reads_of(es, s.id()) && src.db().history() == h + es;
        assert(reads_of(es, s.id()));
    }
    let _ = s.end(src);
    r
}

fn copy_steps<D: Disk, E: Disk>(src: &mut Database<D>, s: &Snap, dev: E, log: u64, most: usize) -> (r: Result<Database<E>, Stop>)
    requires
        dev@.ready(),
        s.of(old(src)),
        !old(src).closed(),
    ensures
        r matches Ok(d) ==> !d.closed() && is_copy(&d.db(), s.snap()),
        s.of(final(src)),
        quiet(&old(src).db(), &final(src).db()),
        exists|es: Seq<Event>| #[trigger] reads_of(es, s.id()) && final(src).db().history() == old(src).db().history() + es,
{
    let ghost h = src.db().history();
    let ghost mut es: Seq<Event> = Seq::empty();
    assert(h + es =~= h);
    assert(reads_of(es, s.id()));
    let mut to = match s.copier(dev, log) {
        Ok(to) => to,
        Err(e) => return Err(Stop::Dest(e)),
    };
    loop
        invariant
            s.of(src),
            !src.closed(),
            quiet(&old(src).db(), &src.db()),
            to.on_track(),
            !to.closed(),
            to.snap() == s.snap(),
            reads_of(es, s.id()),
            src.db().history() == h + es,
            h == old(src).db().history(),
        decreases todo(s.snap(), to.next()),
    {
        let ghost a = *src;
        let r = s.step(src, &mut to, most);
        proof {
            let more = if *src == a {
                Seq::empty()
            } else {
                choose|more: Seq<Event>| #[trigger] reads_of(more, s.id()) && src.db().history() == a.db().history() + more
            };
            assert(reads_of(more, s.id()));
            assert(src.db().history() =~= h + (es + more));
            es = es + more;
            assert(reads_of(es, s.id()));
        }
        if r? {
            return match to.finish() {
                Ok(d) => Ok(d),
                Err(_) => Err(Stop::Dest(Error::Closed)),
            };
        }
    }
}

} // verus!
