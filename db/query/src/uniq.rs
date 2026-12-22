//! UNIQUE indexes: which rows can stand together, and the check of a new row: one read for each such index, however long the
//! indexed columns are.
use crate::ast::*;
#[cfg(verus_only)]
use crate::codec::*;
use crate::cursor::*;
#[cfg(verus_only)]
use crate::change::at_table;
use crate::entries::*;
#[cfg(verus_only)]
use crate::ixscan::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::schema::*;
use crate::sem::*;
use crate::slots::*;
use crate::sort::*;
use crate::store::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use crate::pile::*;
use vstd::prelude::*;

verus! {

// ---- rows that can stand together ----

/// The rows of `a` are rows of `b`.
pub open spec fn rows_in(a: Seq<SRow>, b: Seq<SRow>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i])
}

/// What nothing in `b` forbids, nothing in a part of it does.
pub proof fn lemma_free_in(sc: SSchema, a: Seq<SRow>, b: Seq<SRow>, r: SRow)
    requires
        rows_in(a, b),
        !taken(sc, b, r),
    ensures
        !taken(sc, a, r),
{
    if has_key(sc, a, key_of(sc, r)) {
        let i = choose|i: int| 0 <= i < a.len() && key_of(sc, #[trigger] a[i]) == key_of(sc, r);
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
        assert(key_of(sc, b[j]) == key_of(sc, r));
    }
    assert forall|k: int| 0 <= k < sc.idx.len() implies !clashes(#[trigger] sc.idx[k], a, r) by {
        if clashes(sc.idx[k], a, r) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] clash(sc.idx[k], a[i], r);
            let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
            assert(clash(sc.idx[k], b[j], r));
            assert(clashes(sc.idx[k], b, r));
        }
    }
}

pub proof fn lemma_uniq_insert(sc: SSchema, s: Seq<SRow>, p: int, r: SRow)
    requires
        all_uniq(sc.idx, s),
        !taken(sc, s, r),
        0 <= p <= s.len(),
    ensures
        all_uniq(sc.idx, s.insert(p, r)),
{
    let t = s.insert(p, r);
    assert forall|k: int| 0 <= k < sc.idx.len() implies uniq_rows(#[trigger] sc.idx[k], t) by {
        let x = sc.idx[k];
        assert(!clashes(x, s, r));
        assert(uniq_rows(x, s));
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies !#[trigger] clash(x, t[i], t[j]) by {
            let a = if i < p { i } else { i - 1 };
            let b = if j < p { j } else { j - 1 };
            if i == p {
                assert(t[j] == s[b]);
                assert(!clash(x, s[b], r));
            } else if j == p {
                assert(t[i] == s[a]);
                assert(!clash(x, s[a], r));
            } else {
                assert(t[i] == s[a] && t[j] == s[b]);
                assert(!clash(x, s[a], s[b]));
            }
        }
    }
}

pub proof fn lemma_uniq_part(idx: Seq<SIndex>, rs: Seq<SRow>, lo: int, hi: int)
    requires
        all_uniq(idx, rs),
        0 <= lo <= hi <= rs.len(),
    ensures
        all_uniq(idx, rs.subrange(lo, hi)),
{
    let t = rs.subrange(lo, hi);
    assert forall|k: int| 0 <= k < idx.len() implies uniq_rows(#[trigger] idx[k], t) by {
        assert(uniq_rows(idx[k], rs));
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies !#[trigger] clash(idx[k], t[i], t[j]) by {
            assert(!clash(idx[k], rs[lo + i], rs[lo + j]));
        }
    }
}

/// The last row and the first clash with none of the others.
pub proof fn lemma_uniq_ends(idx: Seq<SIndex>, rs: Seq<SRow>)
    requires
        all_uniq(idx, rs),
        rs.len() > 0,
    ensures
        forall|k: int| 0 <= k < idx.len() ==> !clashes(#[trigger] idx[k], rs.drop_last(), rs.last()) && !clashes(idx[k], rs.skip(1), rs[0]),
{
    let n = rs.len() - 1;
    assert forall|k: int| 0 <= k < idx.len() implies !clashes(#[trigger] idx[k], rs.drop_last(), rs.last()) && !clashes(
        idx[k],
        rs.skip(1),
        rs[0],
    ) by {
        let x = idx[k];
        assert(uniq_rows(x, rs));
        assert forall|i: int| 0 <= i < rs.drop_last().len() implies !#[trigger] clash(x, rs.drop_last()[i], rs.last()) by {
            assert(!clash(x, rs[i], rs[n]));
        }
        assert forall|i: int| 0 <= i < rs.skip(1).len() implies !#[trigger] clash(x, rs.skip(1)[i], rs[0]) by {
            assert(!clash(x, rs[0], rs[i + 1]));
        }
    }
}

// ---- the check of a new row ----

/// Encodings of as many values: one starts with the other when the values are the same.
proof fn lemma_enc_starts(a: SRow, b: SRow, s: Bytes, t: Bytes)
    requires
        a.len() == b.len(),
        enc_vals(a) + s == enc_vals(b) + t,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a =~= b);
    } else {
        let (p, q) = (enc_vals(a.skip(1)), enc_vals(b.skip(1)));
        assert(enc_vals(a) + s =~= enc_val(a[0]) + (p + s));
        assert(enc_vals(b) + t =~= enc_val(b[0]) + (q + t));
        lemma_enc_split(a[0], p + s, b[0], q + t);
        lemma_enc_starts(a.skip(1), b.skip(1), s, t);
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
}

/// `x` is UNIQUE, and `r` has no NULL in it.
spec fn whole(x: SIndex, r: SRow) -> bool {
    x.uniq && !has_null(ix_cols(x, r))
}

/// The entry of a row that clashes starts with the columns.
proof fn lemma_entry_clash(db: SDb, n: Name, x: SIndex, r: SRow, i: int)
    requires
        whole(x, r),
        clash(x, db[n].rows[i], r),
    ensures
        enc_vals(says(db, n, x, i)) == enc_vals(ix_cols(x, r)) + enc_vals(key_of(db[n].schema, db[n].rows[i])),
        ix_by(db[n].schema, x, db[n].rows[i]) == enc_vals(ix_cols(x, r)),
{
    let (sc, q) = (db[n].schema, db[n].rows[i]);
    lemma_enc_vals_add(ix_cols(x, q), key_of(sc, q));
}

/// And only those do.
proof fn lemma_entry_has(db: SDb, n: Name, x: SIndex, r: SRow, i: int, z: Bytes)
    requires
        whole(x, r),
        0 <= i < db[n].rows.len(),
        enc_vals(says(db, n, x, i)) == enc_vals(ix_cols(x, r)) + z,
    ensures
        clashes(x, db[n].rows, r),
{
    let (sc, q) = (db[n].schema, db[n].rows[i]);
    lemma_enc_vals_add(ix_cols(x, q), key_of(sc, q));
    lemma_enc_starts(ix_cols(x, q), ix_cols(x, r), enc_vals(key_of(sc, q)), z);
    assert(clash(x, db[n].rows[i], r));
}

/// Columns that fit in a key: the key of a row that has them starts with them.
proof fn lemma_short_at(db: SDb, n: Name, x: SIndex, r: SRow, i: int) -> (z: Bytes)
    requires
        whole(x, r),
        enc_vals(ix_cols(x, r)).len() <= CUT,
        clash(x, db[n].rows[i], r),
    ensures
        spot_at(db, n, x, i).0 == ix_head(n, x.name) + enc_vals(ix_cols(x, r)) + z,
{
    let h = ix_head(n, x.name);
    let c = enc_vals(ix_cols(x, r));
    lemma_entry_clash(db, n, x, r, i);
    let e = enc_vals(says(db, n, x, i));
    let b = spot_at(db, n, x, i).0;
    let z = b.skip((h + c).len() as int);
    assert(e.take(c.len() as int) =~= c);
    assert(b =~= h + c + z);
    z
}

/// The entry under a key that starts with them has them.
#[verifier::spinoff_prover]
proof fn lemma_short_back(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow, s: Bytes)
    requires
        stores(m, db),
        index_at(db, n, x),
        whole(x, r),
        enc_vals(ix_cols(x, r)).len() <= CUT,
        m.dom().contains(ix_head(n, x.name) + (enc_vals(ix_cols(x, r)) + s)),
    ensures
        clashes(x, db[n].rows, r),
{
    hide(whole);
    hide(ix_cols);
    hide(says);
    hide(spot_at);
    hide(index_at);
    hide(known_spots);
    hide(clash);
    let c = enc_vals(ix_cols(x, r));
    let ts = lemma_slot(m, db, n, x, c + s);
    assert(ts.contains(ts[0]));
    assert(db_wf(db));
    let i = lemma_entry_known(db, n, x, c + s, ts[0]);
    let e = enc_vals(says(db, n, x, i));
    let z = if (c + s).len() <= CUT { s } else { s.take(CUT - c.len()) + ts[0] };
    assert(e =~= c + z);
    lemma_entry_has(db, n, x, r, i, z);
}

/// So a row has them if and only if there is an entry that starts with them: `s` is a run of those, empty only if there is none.
#[verifier::spinoff_prover]
proof fn lemma_short_run(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow, s: Seq<(Vec<u8>, Vec<u8>)>, end: Option<Bytes>)
    requires
        stores(m, db),
        index_at(db, n, x),
        whole(x, r),
        enc_vals(ix_cols(x, r)).len() <= CUT,
        is_run(s, m, ix_front(n, x, r), end),
        end == cap(ix_front(n, x, r)) || (s.len() > 0 && end is Some && between(end->0, ix_front(n, x, r), cap(ix_front(n, x, r)))),
    ensures
        clashes(x, db[n].rows, r) <==> s.len() > 0,
{
    hide(stores);
    hide(whole);
    hide(ix_cols);
    hide(spot_at);
    hide(index_at);
    hide(known_spots);
    hide(clash);
    hide(cap);
    let h = ix_head(n, x.name);
    let c = enc_vals(ix_cols(x, r));
    let p = h + c;
    if s.len() > 0 {
        let k = s[0].0@;
        assert(between(k, p, end));
        if let Some(t) = cap(p) {
            if end != cap(p) {
                lemma_bytes_trans(k, end->0, t);
            }
        }
        lemma_cap(p, k);
        let z = choose|z: Bytes| k == #[trigger] (p + z);
        assert(k =~= h + (c + z));
        lemma_short_back(m, db, n, x, r, z);
    }
    if clashes(x, db[n].rows, r) {
        let i = choose|i: int| 0 <= i < db[n].rows.len() && #[trigger] clash(x, db[n].rows[i], r);
        lemma_entry_in(m, db, n, x, i);
        let z = lemma_short_at(db, n, x, r, i);
        lemma_cap(p, p + z);
        assert(m.dom().contains(p + z));
    }
}

/// Longer columns: the rows that have them are under one key, and their tails start with the rest of the columns.
proof fn lemma_long_at(db: SDb, n: Name, x: SIndex, r: SRow, i: int)
    requires
        whole(x, r),
        enc_vals(ix_cols(x, r)).len() > CUT,
        clash(x, db[n].rows[i], r),
    ensures
        ({
            let c = enc_vals(ix_cols(x, r));
            let (k, w) = spot(ix_head(n, x.name), c, c);
            spot_at(db, n, x, i) == (k, w + enc_vals(key_of(db[n].schema, db[n].rows[i])))
        }),
{
    let c = enc_vals(ix_cols(x, r));
    lemma_entry_clash(db, n, x, r, i);
    let e = enc_vals(says(db, n, x, i));
    assert(e.take(CUT as int) =~= c.take(CUT as int));
    assert(e.skip(CUT as int) =~= c.skip(CUT as int) + enc_vals(key_of(db[n].schema, db[n].rows[i])));
}

proof fn lemma_long_none(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow)
    requires
        stores(m, db),
        index_at(db, n, x),
        whole(x, r),
        enc_vals(ix_cols(x, r)).len() > CUT,
        !m.dom().contains(spot(ix_head(n, x.name), enc_vals(ix_cols(x, r)), enc_vals(ix_cols(x, r))).0),
    ensures
        !clashes(x, db[n].rows, r),
{
    hide(stores);
    hide(whole);
    hide(ix_cols);
    hide(clash);
    if clashes(x, db[n].rows, r) {
        let i = choose|i: int| 0 <= i < db[n].rows.len() && #[trigger] clash(x, db[n].rows[i], r);
        lemma_entry_in(m, db, n, x, i);
        lemma_long_at(db, n, x, r, i);
    }
}

/// `s` is the key of the columns of `r` after the head, and `ts` the list under it.
spec fn long_at(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow, s: Bytes, ts: Seq<Bytes>) -> bool {
    let (h, c) = (ix_head(n, x.name), enc_vals(ix_cols(x, r)));
    c.len() > CUT && h + s == spot(h, c, c).0 && lists(m[h + s], h + s, known_spots(db), ts)
}

proof fn lemma_long_key(h: Bytes, c: Bytes, s: Bytes)
    requires
        c.len() > CUT,
        h + s == spot(h, c, c).0,
    ensures
        s.len() > CUT,
        s.take(CUT as int) == c.take(CUT as int),
{
    let k = c.take(CUT as int) + enc_val(Val::Int(digest(c) as i64));
    lemma_int_len(digest(c) as i64);
    assert((h + s).skip(h.len() as int) =~= s);
    assert((h + k).skip(h.len() as int) =~= k);
    assert(k.take(CUT as int) =~= c.take(CUT as int));
}

/// A tail that starts with the rest of the columns is of a row that has them.
#[verifier::spinoff_prover]
proof fn lemma_long_back(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow, s: Bytes, ts: Seq<Bytes>, a: int, z: Bytes)
    requires
        db_wf(db),
        index_at(db, n, x),
        whole(x, r),
        long_at(m, db, n, x, r, s, ts),
        0 <= a < ts.len(),
        ts[a] == enc_vals(ix_cols(x, r)).skip(CUT as int) + z,
    ensures
        clashes(x, db[n].rows, r),
{
    hide(db_wf);
    hide(whole);
    hide(ix_cols);
    hide(index_at);
    hide(clashes);
    hide(enc_vals);
    hide(key_of);
    hide(clash);
    let c = enc_vals(ix_cols(x, r));
    lemma_long_key(ix_head(n, x.name), c, s);
    assert(ts.contains(ts[a]));
    let i = lemma_entry_known(db, n, x, s, ts[a]);
    assert(c.take(CUT as int) + (c.skip(CUT as int) + z) =~= c + z);
    lemma_entry_has(db, n, x, r, i, z);
}

#[verifier::spinoff_prover]
proof fn lemma_long_found(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, r: SRow, s: Bytes, ts: Seq<Bytes>)
    requires
        stores(m, db),
        db_wf(db),
        index_at(db, n, x),
        whole(x, r),
        long_at(m, db, n, x, r, s, ts),
    ensures
        ts != seq![Seq::<u8>::empty()],
        clashes(x, db[n].rows, r) <==> exists|a: int, z: Bytes|
            0 <= a < ts.len() && #[trigger] ts[a] == #[trigger] (enc_vals(ix_cols(x, r)).skip(CUT as int) + z),
{
    hide(stores);
    hide(db_wf);
    hide(whole);
    hide(ix_cols);
    hide(index_at);
    hide(clash);
    let h = ix_head(n, x.name);
    let c = enc_vals(ix_cols(x, r));
    let (k, w) = spot(h, c, c);
    lemma_long_key(h, c, s);
    assert(ts.contains(ts[0]));
    let i0 = lemma_entry_known(db, n, x, s, ts[0]);
    if clashes(x, db[n].rows, r) {
        let i = choose|i: int| 0 <= i < db[n].rows.len() && #[trigger] clash(x, db[n].rows[i], r);
        let z = enc_vals(key_of(db[n].schema, db[n].rows[i]));
        lemma_entry_in(m, db, n, x, i);
        lemma_long_at(db, n, x, r, i);
        assert(known_spots(db)((k, w + z)));
        assert(ts.contains(w + z));
        let a = choose|a: int| 0 <= a < ts.len() && ts[a] == w + z;
        assert(ts[a] == w + z);
    }
    if exists|a: int, z: Bytes| 0 <= a < ts.len() && #[trigger] ts[a] == #[trigger] (w + z) {
        let (a, z) = choose|a: int, z: Bytes| 0 <= a < ts.len() && #[trigger] ts[a] == #[trigger] (w + z);
        lemma_long_back(m, db, n, x, r, s, ts, a, z);
    }
}

/// Whether one of the texts starts with `w`.
fn any_starts(ts: &Vec<Value>, w: &Vec<u8>) -> (r: bool)
    requires
        all_texts(ts@),
    ensures
        r <==> exists|a: int, z: Bytes| 0 <= a < tailsv(ts@).len() && #[trigger] tailsv(ts@)[a] == #[trigger] (w@ + z),
{
    let ghost v = tailsv(ts@);
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len(),
            all_texts(ts@),
            v == tailsv(ts@),
            forall|a: int, z: Bytes| 0 <= a < i ==> #[trigger] v[a] != #[trigger] (w@ + z),
        decreases ts@.len() - i,
    {
        assert(vals(ts@)[i as int] is Text);
        if let Val::Text(t) = &ts[i] {
            assert(t@ == v[i as int]);
            if starts_with(t, w) {
                return true;
            }
        }
        i += 1;
    }
    false
}

// ---- what the check searches ----

/// What the keys of the entries begin with that have the columns of `r`.
pub open spec fn ix_front(n: Name, x: SIndex, r: SRow) -> Bytes {
    ix_head(n, x.name) + enc_vals(ix_cols(x, r))
}

/// The search for a row that clashes with `r` in `x`: one entry, of those that have all its columns, and of no others.
pub open spec fn probe(n: Name, x: SIndex, r: SRow) -> Ask {
    let p = ix_front(n, x, r);
    Ask { from: p, to: cap(p), most: 1 }
}

/// `k` looks for a clash of one of the rows `rs` in one of the first `g` indexes.
pub open spec fn is_probe(k: Ask, n: Name, sc: SSchema, g: int, rs: Seq<SRow>) -> bool {
    exists|j: int, i: int| 0 <= j < g && 0 <= i < rs.len() && k == #[trigger] probe(n, sc.idx[j], rs[i])
}

/// From `a` to `b` the map was searched for clashes of the rows `rs` and for nothing else.
pub open spec fn probed(a: Seq<Ask>, b: Seq<Ask>, n: Name, sc: SSchema, g: int, rs: Seq<SRow>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|t: int| 0 <= t < a.len() ==> #[trigger] b[t] == a[t]
    &&& forall|t: int| a.len() <= t < b.len() ==> is_probe(#[trigger] b[t], n, sc, g, rs)
}

pub proof fn lemma_probed_then(a: Seq<Ask>, b: Seq<Ask>, c: Seq<Ask>, n: Name, sc: SSchema, g: int, rs: Seq<SRow>, h: int, ss: Seq<SRow>)
    requires
        probed(a, b, n, sc, g, rs),
        probed(b, c, n, sc, h, ss),
        g <= h,
        rows_in(rs, ss),
    ensures
        probed(a, c, n, sc, h, ss),
{
    assert forall|t: int| a.len() <= t < c.len() implies is_probe(#[trigger] c[t], n, sc, h, ss) by {
        if t < b.len() {
            assert(c[t] == b[t]);
            let (j, i) = choose|j: int, i: int| 0 <= j < g && 0 <= i < rs.len() && b[t] == #[trigger] probe(n, sc.idx[j], rs[i]);
            assert(ss.contains(rs[i]));
            let i2 = choose|i2: int| 0 <= i2 < ss.len() && ss[i2] == rs[i];
            assert(c[t] == probe(n, sc.idx[j], ss[i2]));
        }
    }
    assert forall|t: int| 0 <= t < a.len() implies #[trigger] c[t] == a[t] by {
        assert(b[t] == a[t]);
    }
}

/// Whether the UNIQUE index `x` forbids `r`: one read, and one search at most, of the entries with the same columns.
#[verifier::spinoff_prover]
fn clashes_exec<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, x: &Index, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (b: Result<
    bool,
    M::Error,
>)
    requires
        ready(*old(m), db),
        hd@ == head(true, n),
        index_at(db, n, x@),
        forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < r@.len(),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: 1, ..free_of_charge() }, 0, b is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks() || final(m).asks() == old(m).asks().push(probe(n, x@, vals(r@))),
        match b {
            Ok(b) => ready(*final(m), db) && final(m).view() == old(m).view() && b == clashes(x@, db[n].rows, vals(r@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(index_at);
    hide(ix_cols);
    hide(clashes);
    hide(whole);
    hide(known_spots);
    let ghost w = vals(r@);
    if !x.uniq || any_null(r, &x.cols, Ghost(x@)) {
        assert(!clashes(x@, db[n].rows, w)) by {
            reveal(clashes);
            assert forall|i: int| 0 <= i < db[n].rows.len() implies !#[trigger] clash(x@, db[n].rows[i], w) by {}
        }
        return Ok(false);
    }
    let ih = ix_head_exec(hd, &x.name, Ghost(n));
    let mut c = copy_bytes(ih.as_slice());
    push_cols(&mut c, &x.cols, r);
    let ghost e = enc_vals(ix_cols(x@, w));
    proof {
        assert(whole(x@, w)) by {
            reveal(whole);
        }
        assert(c@ == ih@ + e) by {
            reveal(ix_cols);
        }
        assert(c@.take(ih@.len() as int) =~= ih@);
        assert(c@.skip(ih@.len() as int) =~= e);
    }
    if c.len() - ih.len() <= CUT {
        let to = cap_exec(c.as_slice());
        let hi = match &to {
            Some(t) => Some(t.as_slice()),
            None => None,
        };
        match m.chunk(c.as_slice(), hi, 1) {
            Err(e) => Err(e),
            Ok(got) => {
                proof {
                    lemma_short_run(m.view(), db, n, x@, w, got.rows@, got.end(cap(c@)));
                }
                Ok(got.rows.len() > 0)
            },
        }
    } else {
        let c2 = copy_bytes(c.as_slice());
        let s = spot_exec(c, ih.len(), &c2);
        match m.get(s.0.as_slice()) {
            Err(e) => Err(e),
            Ok(None) => {
                proof {
                    lemma_long_none(m.view(), db, n, x@, w);
                }
                Ok(false)
            },
            Ok(Some(v)) => {
                let ghost t = s.0@.skip(ih@.len() as int);
                proof {
                    lemma_spot_key(ih@, e, e);
                }
                let ghost ts = lemma_slot(m.view(), db, n, x@, t);
                proof {
                    assert(db_wf(db)) by {
                        reveal(stores);
                    }
                    lemma_long_found(m.view(), db, n, x@, w, t, ts);
                }
                let tails = read_tails(&v, Ghost(ts));
                Ok(any_starts(&tails, &s.1))
            },
        }
    }
}

/// `taken`: one read for the primary key, and at most one for each index.
#[verifier::spinoff_prover]
pub fn taken_exec<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (b:
    Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        r@.len() == sc@.cols.len(),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: 1 + sc@.idx.len(), ..free_of_charge() }, 0, b is Ok),
        final(m).base() == old(m).base(),
        probed(old(m).asks(), final(m).asks(), n, sc@, sc@.idx.len() as int, seq![vals(r@)]),
        match b {
            Ok(b) => ready(*final(m), db) && final(m).view() == old(m).view() && b == taken(sc@, db[n].rows, vals(r@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(has_key);
    hide(clashes);
    hide(probe);
    let ghost w = vals(r@);
    let ghost b0 = m.work();
    let ghost view0 = m.view();
    let key = row_key_exec(hd, sc, r, Ghost(n));
    if has_key_exec(m, &key, Ghost(n), Ghost(key_of(sc@, w)), Ghost(db))? {
        return Ok(true);
    }
    let mut i = 0;
    while i < sc.idx.len()
        invariant
            i <= sc.idx@.len(),
            b0 == old(m).work(),
            view0 == old(m).view(),
            m.view() == view0,
            m.base() == old(m).base(),
            probed(old(m).asks(), m.asks(), n, sc@, i as int, seq![w]),
            ready(*m, db),
            at_table(db, n, sc@, hd@),
            r@.len() == sc@.cols.len(),
            w == vals(r@),
            !has_key(sc@, db[n].rows, key_of(sc@, w)),
            forall|k: int| 0 <= k < i ==> !clashes(#[trigger] sc@.idx[k], db[n].rows, w),
            b0.reads <= m.work().reads <= b0.reads + 1 + i,
            m.work().writes == b0.writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
        decreases sc.idx@.len() - i,
    {
        let x = &sc.idx[i];
        proof {
            assert(sc@.idx[i as int] == x@);
            assert(sc@.idx.contains(x@));
            assert forall|k: int| 0 <= k < x@.cols.len() implies #[trigger] x@.cols[k] < r@.len() by {
                assert(sc@.idx[i as int].cols[k] < sc@.cols.len());
            }
        }
        let ghost a = m.asks();
        let c = clashes_exec(m, hd, x, r, Ghost(n), Ghost(db));
        proof {
            assert(seq![w][0] == w);
            assert(m.asks().len() > a.len() ==> m.asks()[a.len() as int] == probe(n, sc@.idx[i as int], seq![w][0]));
            lemma_probed_then(old(m).asks(), a, m.asks(), n, sc@, i as int, seq![w], i + 1, seq![w]);
        }
        match c {
            Err(e) => return Err(e),
            Ok(true) => return Ok(true),
            Ok(false) => {},
        }
        i += 1;
    }
    Ok(false)
}

// ---- CREATE UNIQUE INDEX ----

/// The indexed columns of the rows that have no NULL there.
pub open spec fn full_cols(x: SIndex, rs: Seq<SRow>) -> Seq<SRow>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        let s = full_cols(x, rs.drop_last());
        if has_null(ix_cols(x, rs.last())) {
            s
        } else {
            s.push(ix_cols(x, rs.last()))
        }
    }
}

/// The rows clash with none of each other when no columns come twice.
proof fn lemma_full_cols(x: SIndex, rs: Seq<SRow>)
    requires
        x.uniq,
    ensures
        uniq_rows(x, rs) <==> full_cols(x, rs).no_duplicates(),
        forall|r: SRow| !has_null(ix_cols(x, r)) ==> (#[trigger] clashes(x, rs, r) <==> full_cols(x, rs).contains(ix_cols(x, r))),
        full_cols(x, rs).len() <= rs.len(),
        forall|i: int| 0 <= i < full_cols(x, rs).len() ==> (#[trigger] full_cols(x, rs)[i]).len() == x.cols.len(),
    decreases rs.len(),
{
    let v = full_cols(x, rs);
    if rs.len() > 0 {
        let (d, l) = (rs.drop_last(), rs.last());
        let c = ix_cols(x, l);
        let u = full_cols(x, d);
        let n = d.len() as int;
        lemma_full_cols(x, d);
        assert(forall|i: int| 0 <= i < n ==> d[i] == rs[i]);
        assert forall|r: SRow| !has_null(ix_cols(x, r)) implies (#[trigger] clashes(x, rs, r) <==> v.contains(ix_cols(x, r))) by {
            assert(clashes(x, d, r) <==> u.contains(ix_cols(x, r)));
            if clashes(x, rs, r) {
                let i = choose|i: int| 0 <= i < rs.len() && #[trigger] clash(x, rs[i], r);
                if i < n {
                    assert(clash(x, d[i], r));
                    let j = choose|j: int| 0 <= j < u.len() && u[j] == ix_cols(x, r);
                    assert(v[j] == u[j]);
                } else {
                    assert(v[u.len() as int] == c);
                }
            }
            if v.contains(ix_cols(x, r)) {
                let j = choose|j: int| 0 <= j < v.len() && v[j] == ix_cols(x, r);
                if j < u.len() {
                    assert(u[j] == v[j]);
                    let i = choose|i: int| 0 <= i < d.len() && #[trigger] clash(x, d[i], r);
                    assert(clash(x, rs[i], r));
                } else {
                    assert(clash(x, rs[n], r));
                }
            }
        }
        // a new pair is one with the last row
        assert(uniq_rows(x, rs) <==> uniq_rows(x, d) && !clashes(x, d, l)) by {
            if uniq_rows(x, rs) {
                assert forall|i: int, j: int| 0 <= i < j < d.len() implies !#[trigger] clash(x, d[i], d[j]) by {
                    assert(!clash(x, rs[i], rs[j]));
                }
                assert forall|i: int| 0 <= i < d.len() implies !#[trigger] clash(x, d[i], l) by {
                    assert(!clash(x, rs[i], rs[n]));
                }
            }
            if uniq_rows(x, d) && !clashes(x, d, l) {
                assert forall|i: int, j: int| 0 <= i < j < rs.len() implies !#[trigger] clash(x, rs[i], rs[j]) by {
                    if j < n {
                        assert(!clash(x, d[i], d[j]));
                    } else {
                        assert(!clash(x, d[i], l));
                    }
                }
            }
        }
        if has_null(c) {
            assert forall|i: int| 0 <= i < d.len() implies !#[trigger] clash(x, d[i], l) by {}
        } else {
            assert(v.drop_last() =~= u);
            assert(clashes(x, d, l) <==> u.contains(c));
            assert(v.no_duplicates() <==> u.no_duplicates() && !u.contains(c)) by {
                if v.no_duplicates() {
                    assert forall|i: int, j: int| 0 <= i < u.len() && 0 <= j < u.len() && i != j implies u[i] != u[j] by {
                        assert(v[i] != v[j]);
                    }
                    if u.contains(c) {
                        let i = choose|i: int| 0 <= i < u.len() && u[i] == c;
                        assert(v[i] != v[u.len() as int]);
                    }
                }
            }
        }
    }
}

/// Sorted rows of which no two neighbours are the same are all different.
proof fn lemma_neighbours(s: Seq<SRow>, d: Seq<bool>)
    requires
        ordered(s, d),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
        forall|i: int| 0 < i < s.len() ==> s[i - 1] != #[trigger] s[i],
    ensures
        s.no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies s[i] != s[j] by {
        assert(s[j - 1] != s[j]);
        lemma_order_row(s[j - 1], s[j], d);
        lemma_order_row(s[i], s[j], d);
        lemma_row_eq(s[j - 1], s[j]);
        lemma_row_eq(s[i], s[j]);
        if i < j - 1 {
            assert(order_cmp(s[i], s[j - 1], d) != Ordering::Greater);
            lemma_order_trans(s[i], s[j - 1], s[j], d);
        }
        assert(order_cmp(s[j - 1], s[j], d) != Ordering::Greater);
    }
}

proof fn lemma_sorted_twice(v: Seq<SRow>, d: Seq<bool>)
    ensures
        sort(v, d).no_duplicates() <==> v.no_duplicates(),
        forall|r: SRow| #[trigger] sort(v, d).contains(r) ==> v.contains(r),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let s = sort(v, d);
    lemma_sort(v, d);
    if v.no_duplicates() {
        v.lemma_multiset_has_no_duplicates();
        s.lemma_multiset_has_no_duplicates_conv();
    }
    if s.no_duplicates() {
        s.lemma_multiset_has_no_duplicates();
        v.lemma_multiset_has_no_duplicates_conv();
    }
    assert forall|r: SRow| #[trigger] s.contains(r) implies v.contains(r) by {
        assert(s.to_multiset().count(r) > 0);
    }
}

/// Sorting `n` rows and comparing neighbours.
pub open spec fn twice_cost(n: nat) -> nat {
    sort_cost(n) + n
}

/// Whether no row comes twice.
fn no_twice(t: &mut Tally, v: Pile<Row>, w: usize) -> (r: (bool, Tracked<Room>))
    requires
        wide(v@, w as nat),
    ensures
        r.0 == rows(v@).no_duplicates(),
        r.1@.n() == v@.len(),
        old(t).n() <= final(t).n() <= old(t).n() + twice_cost(v@.len()),
{
    let mut desc: Vec<bool> = Vec::new();
    while desc.len() < w
        invariant
            desc@.len() <= w,
            forall|i: int| 0 <= i < desc@.len() ==> !#[trigger] desc@[i],
        decreases w - desc@.len(),
    {
        desc.push(false);
    }
    let ghost v0 = rows(v@);
    let ghost n0 = t.n();
    let s = sort_exec(t, v, &desc, Ghost(w as nat));
    let ghost u = rows(s@);
    proof {
        lemma_sort(v0, desc@);
        lemma_sorted_twice(v0, desc@);
        assert(u.len() == s@.len());
    }
    let ghost n1 = t.n();
    let mut i = 1;
    while i < s.len()
        invariant
            1 <= i,
            wide(s@, w as nat),
            u == rows(s@),
            i <= s@.len() || i == 1,
            n0 == old(t).n(),
            v0 == rows(v@),
            v@.len() == s@.len(),
            u.no_duplicates() <==> v0.no_duplicates(),
            n0 <= n1 <= n0 + sort_cost(v@.len()),
            n1 <= t.n() < n1 + i,
            forall|j: int| 0 < j < i && j < s@.len() ==> u[j - 1] != #[trigger] u[j],
        decreases s@.len() - i,
    {
        let same = t.same_key(s.at(i - 1), s.at(i), w);
        proof {
            assert(vals(s@[i - 1]@).take(w as int) =~= u[i - 1]);
            assert(vals(s@[i as int]@).take(w as int) =~= u[i as int]);
        }
        if same {
            assert(u[i - 1] == u[i as int]);
            return (false, s.free());
        }
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).len() == desc@.len() by {
            assert(s@[j]@.len() == w);
        }
        lemma_neighbours(u, desc@);
    }
    (true, s.free())
}

fn cols_exec(x: &Index, r: &Row) -> (c: Row)
    requires
        forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < r@.len(),
    ensures
        vals(c@) == ix_cols(x@, vals(r@)),
        c@.len() == x@.cols.len(),
{
    let mut out: Row = Vec::new();
    let ghost w = ix_cols(x@, vals(r@));
    let mut i = 0;
    while i < x.cols.len()
        invariant
            i <= x.cols@.len(),
            out@.len() == i,
            forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < r@.len(),
            w == ix_cols(x@, vals(r@)),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == w[j],
        decreases x.cols@.len() - i,
    {
        assert(x@.cols[i as int] < r@.len());
        out.push(r[x.cols[i]].copy());
        i += 1;
    }
    assert(vals(out@) =~= w);
    out
}

/// What it takes to see that the rows can have a UNIQUE index: they are read once and their columns sorted.
pub open spec fn uniq_cost(n: nat) -> Cost {
    Cost { reads: n + 1, writes: 0, cmps: twice_cost(n), peak: n }
}

/// Whether the rows of the table can have the UNIQUE index `x`.
#[verifier::spinoff_prover]
pub fn uniq_rows_exec<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, x: &Index, Ghost(sc): Ghost<SSchema>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc, hd@),
        x@.uniq,
        forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < sc.cols.len(),
    ensures
        spent(old(m).work(), final(m).work(), uniq_cost(db[n].rows.len()), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(b) => ready(*final(m), db) && final(m).view() == old(m).view() && b == uniq_rows(x@, db[n].rows),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(scan_at);
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    let ghost mut i: int = 0;
    let mut cur = Cursor::new(copy_bytes(hd.as_slice()), cap_exec(hd.as_slice()));
    let mut out: Pile<Row> = Pile::new();
    proof {
        crate::scan::lemma_scan_all(db, n);
        assert(rs.take(0) =~= Seq::empty());
        assert(rows(out@) =~= full_cols(x@, rs.take(0)));
    }
    loop
        invariant_except_break
            m.work().reads == b0.reads + i,
            scan_at(db, n, cur.at(), i),
        invariant
            b0 == old(m).work(),
            m.work().writes == b0.writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held + out@.len(),
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + out@.len()),
            ready(*m, db),
            db_wf(db),
            m.base() == old(m).base(),
            m.view() == view0,
            at_table(db, n, sc, hd@),
            forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < sc.cols.len(),
            rs == db[n].rows,
            0 <= i <= rs.len(),
            out@.len() <= i,
            cur.good(view0),
            cur.to() == cap(hd@),
            wide(out@, x@.cols.len()),
            rows(out@) == full_cols(x@, rs.take(i)),
        ensures
            i == rs.len(),
            m.work().reads == b0.reads + rs.len() + 1,
        decreases rs.len() - i,
    {
        match next_row(m, hd, &mut cur, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => break,
            Ok(Some((_, r))) => {
                proof {
                    assert(rs.take(i + 1).drop_last() =~= rs.take(i));
                    assert(rs.take(i + 1).last() == rs[i]);
                }
                if !any_null(&r, &x.cols, Ghost(x@)) {
                    let c = cols_exec(x, &r);
                    let ghost o = rows(out@);
                    let Tracked(mut place) = m.take(Ghost(1));
                    out.push(c, Tracked(&mut place));
                    assert(rows(out@) =~= o.push(ix_cols(x@, rs[i])));
                }
                proof {
                    i = i + 1;
                }
            },
        }
    }
    let ghost c = out@.len();
    proof {
        assert(rs.take(i) =~= rs);
        lemma_full_cols(x@, rs);
        lemma_sort_cost_up(c, rs.len());
    }
    let mut t = Tally::new();
    let (b, places) = no_twice(&mut t, out, x.cols.len());
    m.compared(Ghost(t.n()));
    m.give(places);
    Ok(b)
}

} // verus!
