//! Index entries: what changing a row, or the indexes of a table, does to the map; and the code that keeps them.
use crate::ast::*;
use crate::codec::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::map::*;
#[cfg(verus_only)]
use crate::meter::*;
use crate::schema::*;
use crate::sem::*;
use crate::slots::*;
use crate::sort::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

// ---- the two parts of the map ----

pub proof fn lemma_part_change(m: Map<Bytes, Bytes>, k: Bytes, v: Bytes)
    requires
        k.len() > 0,
        k[0] == 2,
    ensures
        part(m.insert(k, v), 2) == part(m, 2).insert(k, v),
        part(m.insert(k, v), 1) == part(m, 1),
        part(m.remove(k), 2) == part(m, 2).remove(k),
        part(m.remove(k), 1) == part(m, 1),
{
    assert(part(m.insert(k, v), 2) =~= part(m, 2).insert(k, v));
    assert(part(m.insert(k, v), 1) =~= part(m, 1));
    assert(part(m.remove(k), 2) =~= part(m, 2).remove(k));
    assert(part(m.remove(k), 1) =~= part(m, 1));
}

/// First bytes of the keys.
pub proof fn lemma_tags(n: Name, s: Bytes)
    ensures
        forall|k: bool| (#[trigger] head(k, n)).len() > 0 && head(k, n)[0] == 2 && (head(k, n) + s)[0] == 2,
        cat_key(n).len() > 0,
        cat_key(n)[0] == 2,
{
    lemma_head(true, n);
    lemma_head(false, n);
}

pub proof fn lemma_ix_head(n: Name, x: Name)
    ensures
        ix_head(n, x) == seq![1u8] + enc_val(Val::Text(n)) + enc_val(Val::Text(x)),
        ix_head(n, x)[0] == 1,
        ix_head(n, x).len() > 0,
{
    let s = seq![Val::<Seq<u8>>::Null, Val::Text(n), Val::Text(x)];
    assert(s.skip(1) =~= seq![Val::Text(n), Val::Text(x)]);
    assert(s.skip(1).skip(1) =~= seq![Val::Text(x)]);
    assert(s.skip(1).skip(1).skip(1) =~= Seq::<SVal>::empty());
    reveal_with_fuel(enc_vals, 4);
    assert(ix_head(n, x) =~= seq![1u8] + enc_val(Val::Text(n)) + enc_val(Val::Text(x)));
}

pub proof fn lemma_ix_tag(n: Name, sc: SSchema, x: SIndex, r: SRow)
    ensures
        ix_key(n, sc, x, r).len() > 0,
        ix_key(n, sc, x, r)[0] == 1,
{
    lemma_ix_head(n, x.name);
}

// ---- entries are told apart ----

/// The first value of an encoding is read off its bytes.
pub proof fn lemma_enc_split(a: SVal, s: Bytes, b: SVal, t: Bytes)
    requires
        enc_val(a) + s == enc_val(b) + t,
    ensures
        a == b,
        s == t,
{
    lemma_val_eq(a, b);
    lemma_val_flip(a, b);
    lemma_bytes_eq(enc_val(a) + s, enc_val(a) + s);
    if val_cmp(a, b) == Ordering::Less {
        lemma_enc_val_order(a, b, s, t);
    } else if val_cmp(b, a) == Ordering::Less {
        lemma_enc_val_order(b, a, t, s);
    }
    lemma_prefix(enc_val(a), s, t);
    lemma_bytes_eq(s, t);
    lemma_bytes_eq(enc_val(a) + s, enc_val(a) + t);
}

/// A key belongs to one index only.
pub proof fn lemma_ix_head_of(n: Name, x: Name, s: Bytes, n2: Name, x2: Name, t: Bytes)
    requires
        ix_head(n, x) + s == ix_head(n2, x2) + t,
    ensures
        n == n2,
        x == x2,
        s == t,
{
    lemma_ix_head(n, x);
    lemma_ix_head(n2, x2);
    let nul = Val::<Seq<u8>>::Null;
    let (a, b) = (Val::<Seq<u8>>::Text(n), Val::<Seq<u8>>::Text(x));
    let (a2, b2) = (Val::<Seq<u8>>::Text(n2), Val::<Seq<u8>>::Text(x2));
    assert(ix_head(n, x) + s =~= enc_val(nul) + (enc_val(a) + (enc_val(b) + s)));
    assert(ix_head(n2, x2) + t =~= enc_val(nul) + (enc_val(a2) + (enc_val(b2) + t)));
    lemma_enc_split(nul, enc_val(a) + (enc_val(b) + s), nul, enc_val(a2) + (enc_val(b2) + t));
    lemma_enc_split(a, enc_val(b) + s, a2, enc_val(b2) + t);
    lemma_enc_split(b, s, b2, t);
}

/// Two rows' entries in one index stand as what they say does.
pub proof fn lemma_ix_cmp(n: Name, x: Name, a: SRow, b: SRow)
    ensures
        bytes_cmp(ix_head(n, x) + enc_vals(a), ix_head(n, x) + enc_vals(b)) == row_cmp(a, b),
{
    lemma_prefix(ix_head(n, x), enc_vals(a), enc_vals(b));
    lemma_enc_cmp(a, b);
}

/// Rows with the same entry in an index have the same primary key.
pub proof fn lemma_ix_same(n: Name, sc: SSchema, x: SIndex, r: SRow, n2: Name, sc2: SSchema, x2: SIndex, r2: SRow)
    requires
        ix_key(n, sc, x, r) == ix_key(n2, sc2, x2, r2),
    ensures
        n == n2,
        x.name == x2.name,
        ix_vals(sc, x, r) == ix_vals(sc2, x2, r2),
        sc == sc2 && x == x2 ==> key_of(sc, r) == key_of(sc, r2),
{
    let (a, b) = (ix_vals(sc, x, r), ix_vals(sc2, x2, r2));
    lemma_ix_head_of(n, x.name, enc_vals(a), n2, x2.name, enc_vals(b));
    lemma_enc_cmp(a, b);
    if sc == sc2 && x == x2 {
        let c = x.cols.len() as int;
        assert(a.skip(c) =~= key_of(sc, r));
        assert(b.skip(c) =~= key_of(sc, r2));
    }
}

/// The names are short enough for the keys.
pub proof fn lemma_head_len(n: Name, x: Name)
    requires
        n.len() <= MAX_NAME,
        x.len() <= MAX_NAME,
    ensures
        ix_head(n, x).len() <= 263,
{
    lemma_ix_head(n, x);
    lemma_esc_len(n);
    lemma_esc_len(x);
}

proof fn lemma_esc_len(t: Seq<u8>)
    ensures
        esc(t).len() <= 2 * t.len() + 2,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_esc_len(t.skip(1));
    }
}

/// Every key of an index is one that the map takes (511 bytes in `db/btree`), however long the columns are.
pub proof fn lemma_index_keys_fit(m: Map<Bytes, Bytes>, db: SDb, b: Bytes)
    requires
        stores(m, db),
        m.dom().contains(b),
        b.len() > 0,
        b[0] == 1,
    ensures
        b.len() <= 504,
{
    reveal(db_wf);
    reveal(stores);
    lemma_parts(m);
    let p = part(m, 1);
    let ts = choose|ts: Seq<Bytes>| #[trigger] lists(p[b], b, known_spots(db), ts);
    assert(p.dom().contains(b));
    assert(ts.contains(ts[0]));
    let s = (b, ts[0]);
    assert(known_spots(db)(s));
    let (n, x, r) = choose|n: Name, x: SIndex, r: SRow| #[trigger] ix_of(db, n, x, r) && s == ix_spot(n, db[n].schema, x, r);
    let sc = db[n].schema;
    assert(table_wf(db[n]));
    let i = choose|i: int| 0 <= i < sc.idx.len() && sc.idx[i] == x;
    assert(sc.idx[i].name.len() <= MAX_NAME);
    lemma_head_len(n, x.name);
    lemma_spot_key(ix_head(n, x.name), enc_vals(ix_vals(sc, x, r)), ix_by(sc, x, r));
}

/// A spot is of one entry only, and under one key are only cut entries or one whole one.
pub proof fn lemma_spot_same(n: Name, sc: SSchema, x: SIndex, r: SRow, n2: Name, sc2: SSchema, x2: SIndex, r2: SRow)
    requires
        ix_spot(n, sc, x, r).0 == ix_spot(n2, sc2, x2, r2).0,
    ensures
        n == n2,
        x.name == x2.name,
        ix_spot(n, sc, x, r).1.len() == 0 <==> ix_spot(n2, sc2, x2, r2).1.len() == 0,
        ix_spot(n, sc, x, r).1 == ix_spot(n2, sc2, x2, r2).1 ==> ix_key(n, sc, x, r) == ix_key(n2, sc2, x2, r2),
{
    let (h, h2) = (ix_head(n, x.name), ix_head(n2, x2.name));
    let (e, e2) = (enc_vals(ix_vals(sc, x, r)), enc_vals(ix_vals(sc2, x2, r2)));
    let (by, by2) = (ix_by(sc, x, r), ix_by(sc2, x2, r2));
    lemma_spot_key(h, e, by);
    lemma_spot_key(h2, e2, by2);
    lemma_ix_head_of(n, x.name, spot(h, e, by).0.skip(h.len() as int), n2, x2.name, spot(h2, e2, by2).0.skip(h2.len() as int));
}

pub proof fn lemma_spot_tag(n: Name, sc: SSchema, x: SIndex, r: SRow)
    ensures
        ix_spot(n, sc, x, r).0.len() > 0,
        ix_spot(n, sc, x, r).0[0] == 1,
{
    lemma_ix_head(n, x.name);
    lemma_spot_key(ix_head(n, x.name), enc_vals(ix_vals(sc, x, r)), ix_by(sc, x, r));
}

// ---- one row more or less ----

/// The entries of the row `r` in the table's indexes.
pub open spec fn row_spots(n: Name, sc: SSchema, r: SRow) -> Seq<Spot> {
    sc.idx.map_values(|x: SIndex| ix_spot(n, sc, x, r))
}

/// The entries of the rows `rs` in the index `x`.
pub open spec fn rows_spots(n: Name, sc: SSchema, x: SIndex, rs: Seq<SRow>) -> Seq<Spot> {
    rs.map_values(|r: SRow| ix_spot(n, sc, x, r))
}

pub proof fn lemma_row_spots(n: Name, sc: SSchema, r: SRow, db: SDb)
    ensures
        forall|b: Spot| #[trigger] row_spots(n, sc, r).contains(b) <==> exists|x: SIndex| #[trigger]
            sc.idx.contains(x) && b == ix_spot(n, sc, x, r),
        all_apart(known_spots(db), row_spots(n, sc, r)),
{
    let ks = row_spots(n, sc, r);
    assert forall|b: Spot| #[trigger] ks.contains(b) implies exists|x: SIndex| #[trigger]
        sc.idx.contains(x) && b == ix_spot(n, sc, x, r) by {
        let i = choose|i: int| 0 <= i < ks.len() && ks[i] == b;
        assert(sc.idx.contains(sc.idx[i]));
    }
    assert forall|x: SIndex| #[trigger] sc.idx.contains(x) implies ks.contains(ix_spot(n, sc, x, r)) by {
        let i = choose|i: int| 0 <= i < sc.idx.len() && sc.idx[i] == x;
        assert(ks[i] == ix_spot(n, sc, x, r));
    }
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).0.len() > 0 && ks[i].0[0] == 1 && apart(known_spots(db), ks[i]) by {
        lemma_spot_tag(n, sc, sc.idx[i], r);
        lemma_apart(n, sc, sc.idx[i], r, db);
    }
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && (#[trigger] ks[i]).0 == (#[trigger] ks[j]).0 implies (ks[i].1.len()
        == 0 <==> ks[j].1.len() == 0) by {
        lemma_spot_same(n, sc, sc.idx[i], r, n, sc, sc.idx[j], r);
    }
}

proof fn lemma_apart(n: Name, sc: SSchema, x: SIndex, r: SRow, db: SDb)
    ensures
        apart(known_spots(db), ix_spot(n, sc, x, r)),
{
    let s = ix_spot(n, sc, x, r);
    assert forall|t: Bytes| #[trigger] known_spots(db)((s.0, t)) implies (t.len() == 0 <==> s.1.len() == 0) by {
        let (n2, x2, r2) = choose|n2: Name, x2: SIndex, r2: SRow| #[trigger]
            ix_of(db, n2, x2, r2) && (s.0, t) == ix_spot(n2, db[n2].schema, x2, r2);
        lemma_spot_same(n, sc, x, r, n2, db[n2].schema, x2, r2);
    }
}

proof fn lemma_rows_spots(n: Name, sc: SSchema, x: SIndex, rs: Seq<SRow>, db: SDb)
    ensures
        forall|b: Spot| #[trigger] rows_spots(n, sc, x, rs).contains(b) <==> exists|r: SRow| #[trigger]
            rs.contains(r) && b == ix_spot(n, sc, x, r),
        all_apart(known_spots(db), rows_spots(n, sc, x, rs)),
{
    let ks = rows_spots(n, sc, x, rs);
    assert forall|b: Spot| #[trigger] ks.contains(b) implies exists|r: SRow| #[trigger]
        rs.contains(r) && b == ix_spot(n, sc, x, r) by {
        let i = choose|i: int| 0 <= i < ks.len() && ks[i] == b;
        assert(rs.contains(rs[i]));
    }
    assert forall|r: SRow| #[trigger] rs.contains(r) implies ks.contains(ix_spot(n, sc, x, r)) by {
        let i = choose|i: int| 0 <= i < rs.len() && rs[i] == r;
        assert(ks[i] == ix_spot(n, sc, x, r));
    }
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).0.len() > 0 && ks[i].0[0] == 1 && apart(known_spots(db), ks[i]) by {
        lemma_spot_tag(n, sc, x, rs[i]);
        lemma_apart(n, sc, x, rs[i], db);
    }
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && (#[trigger] ks[i]).0 == (#[trigger] ks[j]).0 implies (ks[i].1.len()
        == 0 <==> ks[j].1.len() == 0) by {
        lemma_spot_same(n, sc, x, rs[i], n, sc, x, rs[j]);
    }
}

/// `rs` with `r` has `r` and what `rs` has.
proof fn lemma_with_row(sc: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        sorted_rows(sc, rs),
        !has_key(sc, rs, key_of(sc, r)),
    ensures
        forall|y: SRow| #[trigger] insert_key(sc, rs, r).contains(y) <==> rs.contains(y) || y == r,
        !rs.contains(r),
{
    let p = lemma_insert_key(sc, rs, r);
    let t = rs.insert(p, r);
    assert(t[p] == r);
    assert forall|y: SRow| rs.contains(y) implies #[trigger] t.contains(y) by {
        let i = choose|i: int| 0 <= i < rs.len() && rs[i] == y;
        assert(t[if i < p { i } else { i + 1 }] == y);
    }
    assert forall|y: SRow| #[trigger] t.contains(y) implies rs.contains(y) || y == r by {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
        if i != p {
            assert(rs[if i < p { i } else { i - 1 }] == y);
        }
    }
}

/// With the row `r` the indexes hold its entries too, and no more.
pub proof fn lemma_known_row(db: SDb, n: Name, r: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, r)),
    ensures
        ({
            let sc = db[n].schema;
            let d2 = with_rows(db, n, insert_key(sc, db[n].rows, r));
            forall|b: Spot|
                {
                    &&& #[trigger] ix_known(d2, b) <==> ix_known(db, b) || row_spots(n, sc, r).contains(b)
                    &&& !(ix_known(db, b) && row_spots(n, sc, r).contains(b))
                }
        }),
{
    reveal(db_wf);
    reveal(stores);
    let sc = db[n].schema;
    let d2 = with_rows(db, n, insert_key(sc, db[n].rows, r));
    let ks = row_spots(n, sc, r);
    assert(table_wf(db[n]));
    lemma_row_spots(n, sc, r, db);
    lemma_with_row(sc, db[n].rows, r);
    assert forall|b: Spot| #[trigger] ix_known(d2, b) implies ix_known(db, b) || ks.contains(b) by {
        let (n2, x, r2) = choose|n2: Name, x: SIndex, r2: SRow| #[trigger]
            ix_of(d2, n2, x, r2) && b == ix_spot(n2, d2[n2].schema, x, r2);
        if n2 == n && r2 == r {
            assert(sc.idx.contains(x));
        } else {
            assert(ix_of(db, n2, x, r2));
        }
    }
    assert forall|b: Spot| ix_known(db, b) implies #[trigger] ix_known(d2, b) by {
        let (n2, x, r2) = choose|n2: Name, x: SIndex, r2: SRow| #[trigger]
            ix_of(db, n2, x, r2) && b == ix_spot(n2, db[n2].schema, x, r2);
        assert(ix_of(d2, n2, x, r2));
    }
    assert forall|b: Spot| ks.contains(b) implies #[trigger] ix_known(d2, b) by {
        let x = choose|x: SIndex| #[trigger] sc.idx.contains(x) && b == ix_spot(n, sc, x, r);
        assert(ix_of(d2, n, x, r));
    }
    assert forall|b: Spot| #[trigger] ix_known(db, b) implies !ks.contains(b) by {
        if ks.contains(b) {
            let x = choose|x: SIndex| #[trigger] sc.idx.contains(x) && b == ix_spot(n, sc, x, r);
            let (n2, x2, r2) = choose|n2: Name, x2: SIndex, r2: SRow| #[trigger]
                ix_of(db, n2, x2, r2) && b == ix_spot(n2, db[n2].schema, x2, r2);
            lemma_spot_same(n, sc, x, r, n2, db[n2].schema, x2, r2);
            lemma_ix_same(n, sc, x, r, n2, db[n2].schema, x2, r2);
            lemma_same_index(sc, x, x2);
            let i = choose|i: int| 0 <= i < db[n].rows.len() && db[n].rows[i] == r2;
            assert(key_of(sc, db[n].rows[i]) == key_of(sc, r));
        }
    }
}

pub proof fn lemma_same_index(sc: SSchema, x: SIndex, y: SIndex)
    requires
        idx_wf(sc.idx, sc.cols.len()),
        sc.idx.contains(x),
        sc.idx.contains(y),
        x.name == y.name,
    ensures
        x == y,
{
    let i = choose|i: int| 0 <= i < sc.idx.len() && sc.idx[i] == x;
    let j = choose|j: int| 0 <= j < sc.idx.len() && sc.idx[j] == y;
    if i < j {
        assert(sc.idx[i].name != sc.idx[j].name);
    } else if j < i {
        assert(sc.idx[j].name != sc.idx[i].name);
    }
}

/// Before the entries of the new row `r` go in, and after.
#[verifier::spinoff_prover]
pub proof fn lemma_store_row(m: Map<Bytes, Bytes>, db: SDb, n: Name, r: SRow)
    requires
        stores(m, db),
        db.dom().contains(n),
        row_ok(db[n].schema, r),
        !taken(db[n].schema, db[n].rows, r),
    ensures
        ({
            let sc = db[n].schema;
            let m1 = m.insert(row_key(n, key_of(sc, r)), enc_vals(r));
            entries_next(m1, known_spots(db), row_spots(n, sc, r), true, with_rows(db, n, insert_key(sc, db[n].rows, r)))
        }),
{
    reveal(stores);
    let sc = db[n].schema;
    let d2 = with_rows(db, n, insert_key(sc, db[n].rows, r));
    let k = row_key(n, key_of(sc, r));
    let ks = row_spots(n, sc, r);
    let m1 = m.insert(k, enc_vals(r));
    lemma_tags(n, enc_vals(key_of(sc, r)));
    lemma_row_spots(n, sc, r, db);
    lemma_put_row(part(m, 2), db, n, r);
    lemma_part_change(m, k, enc_vals(r));
    lemma_known_row(db, n, r);
    lemma_entries_next(m1, known_spots(db), ks, true, d2);
}

/// `m` has the entries `has`, its other part is that of `db`, and with the change `ss` it holds `db`.
pub open spec fn entries_next(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool, ss: Seq<Spot>, put: bool, db: SDb) -> bool {
    &&& two_parts(m)
    &&& holds_spots(ones(m), has)
    &&& all_apart(has, ss)
    &&& forall|w: Map<Bytes, Bytes>|
        two_parts(w) && part(w, 2) == part(m, 2) && holds_spots(ones(w), changed(has, ss, put)) ==> #[trigger] stores(w, db)
}

proof fn lemma_entries_next(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool, ss: Seq<Spot>, put: bool, db: SDb)
    requires
        two_parts(m),
        holds_spots(ones(m), has),
        all_apart(has, ss),
        stores_rows(part(m, 2), db),
        forall|s: Spot| #[trigger] ix_known(db, s) <==> changed(has, ss, put)(s),
    ensures
        entries_next(m, has, ss, put, db),
{
    reveal(stores);
    assert forall|w: Map<Bytes, Bytes>|
        two_parts(w) && part(w, 2) == part(m, 2) && holds_spots(ones(w), changed(has, ss, put)) implies #[trigger] stores(w, db) by {
        assert forall|s: Spot| #[trigger] changed(has, ss, put)(s) <==> known_spots(db)(s) by {
            assert(ix_known(db, s) <==> changed(has, ss, put)(s));
        }
        lemma_spots_ext(ones(w), changed(has, ss, put), known_spots(db));
    }
}

/// The opposite: `m` holds `db` with the row `r`.
#[verifier::spinoff_prover]
pub proof fn lemma_unstore_row(m: Map<Bytes, Bytes>, db: SDb, n: Name, r: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, r)),
        stores(m, with_rows(db, n, insert_key(db[n].schema, db[n].rows, r))),
    ensures
        ({
            let sc = db[n].schema;
            let d2 = with_rows(db, n, insert_key(sc, db[n].rows, r));
            entries_next(m.remove(row_key(n, key_of(sc, r))), known_spots(d2), row_spots(n, sc, r), false, db)
        }),
{
    hide(has_key);
    hide(insert_key);
    hide(row_spots);
    hide(ix_known);
    hide(all_apart);
    hide(holds_spots);
    hide(stores_rows);
    reveal(stores);
    let sc = db[n].schema;
    let d2 = with_rows(db, n, insert_key(sc, db[n].rows, r));
    let k = row_key(n, key_of(sc, r));
    let ks = row_spots(n, sc, r);
    let m1 = m.remove(k);
    lemma_tags(n, enc_vals(key_of(sc, r)));
    lemma_row_spots(n, sc, r, d2);
    lemma_del_row(part(m, 2), db, n, r);
    lemma_part_change(m, k, Seq::empty());
    lemma_known_row(db, n, r);
    lemma_entries_next(m1, known_spots(d2), ks, false, db);
}

// ---- tables without rows ----

proof fn lemma_known_table(db: SDb, d2: SDb, n: Name)
    requires
        forall|x: Name| x != n ==> (#[trigger] db.dom().contains(x) <==> d2.dom().contains(x)) && db[x] == d2[x],
        db.dom().contains(n) ==> db[n].rows.len() == 0,
        d2.dom().contains(n) ==> d2[n].rows.len() == 0,
    ensures
        forall|b: Spot| ix_known(db, b) <==> #[trigger] ix_known(d2, b),
{
    assert forall|b: Spot| ix_known(db, b) implies #[trigger] ix_known(d2, b) by {
        let (n2, x, r2) = choose|n2: Name, x: SIndex, r2: SRow| #[trigger]
            ix_of(db, n2, x, r2) && b == ix_spot(n2, db[n2].schema, x, r2);
        assert(ix_of(d2, n2, x, r2));
    }
    assert forall|b: Spot| #[trigger] ix_known(d2, b) implies ix_known(db, b) by {
        let (n2, x, r2) = choose|n2: Name, x: SIndex, r2: SRow| #[trigger]
            ix_of(d2, n2, x, r2) && b == ix_spot(n2, d2[n2].schema, x, r2);
        assert(db.dom().contains(n2) <==> d2.dom().contains(n2) || n2 == n);
        assert(ix_of(db, n2, x, r2));
    }
}

pub proof fn lemma_store_table(m: Map<Bytes, Bytes>, db: SDb, n: Name, sc: SSchema)
    requires
        stores(m, db),
        !db.dom().contains(n),
        schema_wf(sc),
        n.len() <= MAX_NAME,
    ensures
        stores(m.insert(cat_key(n), enc_vals(schema_row(sc))), db.insert(n, STable { schema: sc, rows: Seq::empty() })),
{
    reveal(stores);
    let d2 = db.insert(n, STable { schema: sc, rows: Seq::empty() });
    lemma_put_table(part(m, 2), db, n, sc);
    lemma_tags(n, Seq::empty());
    lemma_part_change(m, cat_key(n), enc_vals(schema_row(sc)));
    lemma_known_table(db, d2, n);
    lemma_spots_ext(part(m, 1), known_spots(db), known_spots(d2));
}

pub proof fn lemma_unstore_table(m: Map<Bytes, Bytes>, db: SDb, n: Name)
    requires
        stores(m, db),
        db.dom().contains(n),
        db[n].rows.len() == 0,
    ensures
        stores(m.remove(cat_key(n)), db.remove(n)),
{
    hide(idx_wf);
    reveal(stores);
    lemma_del_table(part(m, 2), db, n);
    lemma_tags(n, Seq::empty());
    lemma_part_change(m, cat_key(n), Seq::empty());
    lemma_known_table(db, db.remove(n), n);
    lemma_spots_ext(part(m, 1), known_spots(db), known_spots(db.remove(n)));
}

// ---- an index more or less ----

/// The indexes have no say in whether the rows are well formed.
pub proof fn lemma_table_idx(db: SDb, n: Name, idx: Seq<SIndex>)
    requires
        table_wf(db[n]),
        idx_wf(idx, db[n].schema.cols.len()),
        all_uniq(idx, db[n].rows),
    ensures
        table_wf(with_idx(db, n, idx)[n]),
{
    let (sc, sc2) = (db[n].schema, with_idx(db, n, idx)[n].schema);
    assert forall|i: int, j: int| 0 <= i < j < db[n].rows.len() implies row_lt(
        key_of(sc2, #[trigger] db[n].rows[i]),
        key_of(sc2, #[trigger] db[n].rows[j]),
    ) by {
        assert(key_of(sc2, db[n].rows[i]) =~= key_of(sc, db[n].rows[i]));
        assert(key_of(sc2, db[n].rows[j]) =~= key_of(sc, db[n].rows[j]));
    }
}

/// Another schema with the same primary key, the same rows.
proof fn lemma_set_schema(m: Map<Bytes, Bytes>, db: SDb, n: Name, sc2: SSchema)
    requires
        stores_rows(m, db),
        db.dom().contains(n),
        table_wf(STable { schema: sc2, rows: db[n].rows }),
        sc2.pk == db[n].schema.pk,
    ensures
        ({
            let d2 = db.insert(n, STable { schema: sc2, rows: db[n].rows });
            stores_rows(m.insert(cat_key(n), enc_vals(schema_row(sc2))), d2)
        }),
{
    reveal(db_wf);
    reveal(stores);
    let d2 = db.insert(n, STable { schema: sc2, rows: db[n].rows });
    let v = enc_vals(schema_row(sc2));
    let m2 = m.insert(cat_key(n), v);
    assert forall|x: Name| #[trigger] d2.dom().contains(x) implies table_wf(d2[x]) && x.len() <= MAX_NAME && has_entry(
        m2,
        cat_key(x),
        enc_vals(schema_row(d2[x].schema)),
    ) by {
        assert(db.dom().contains(x));
        if x != n && cat_key(x) == cat_key(n) {
            lemma_cat_key(x);
            lemma_cat_key(n);
            lemma_head_of(false, x, Seq::empty(), false, n, Seq::empty());
        }
    }
    assert forall|x: Name, i: int| #[trigger] row_at(d2, x, i) implies has_entry(m2, key_at(d2, x, i), enc_vals(d2[x].rows[i])) by {
        assert(row_at(db, x, i));
        assert(key_of(d2[x].schema, d2[x].rows[i]) =~= key_of(db[x].schema, db[x].rows[i]));
        if key_at(db, x, i) == cat_key(n) {
            lemma_cat_key(n);
            lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), false, n, Seq::empty());
        }
    }
    assert forall|b: Bytes| #[trigger] m2.dom().contains(b) implies known_key(d2, b) by {
        if b == cat_key(n) {
            assert(d2.dom().contains(n));
        } else {
            assert(m.dom().contains(b) && known_key(db, b));
            if exists|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x) {
                let x = choose|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x);
                assert(d2.dom().contains(x));
            } else {
                let (x, i) = choose|x: Name, i: int| #[trigger] row_at(db, x, i) && b == key_at(db, x, i);
                assert(key_of(d2[x].schema, d2[x].rows[i]) =~= key_of(db[x].schema, db[x].rows[i]));
                assert(row_at(d2, x, i) && b == key_at(d2, x, i));
            }
        }
    }
}

/// Other indexes, the same rows.
proof fn lemma_set_idx(m: Map<Bytes, Bytes>, db: SDb, n: Name, idx: Seq<SIndex>)
    requires
        stores_rows(m, db),
        db.dom().contains(n),
        idx_wf(idx, db[n].schema.cols.len()),
        all_uniq(idx, db[n].rows),
    ensures
        ({
            let d2 = with_idx(db, n, idx);
            stores_rows(m.insert(cat_key(n), enc_vals(schema_row(d2[n].schema))), d2)
        }),
{
    reveal(db_wf);
    reveal(stores);
    assert(table_wf(db[n]));
    lemma_table_idx(db, n, idx);
    lemma_set_schema(m, db, n, with_idx(db, n, idx)[n].schema);
}

/// The same primary key, indexes and rows: the index entries stay.
pub proof fn lemma_store_schema(m: Map<Bytes, Bytes>, db: SDb, n: Name, sc2: SSchema)
    requires
        stores(m, db),
        db.dom().contains(n),
        table_wf(STable { schema: sc2, rows: db[n].rows }),
        sc2.pk == db[n].schema.pk,
        sc2.idx == db[n].schema.idx,
    ensures
        stores(m.insert(cat_key(n), enc_vals(schema_row(sc2))), db.insert(n, STable { schema: sc2, rows: db[n].rows })),
{
    reveal(stores);
    let sc = db[n].schema;
    let d2 = db.insert(n, STable { schema: sc2, rows: db[n].rows });
    let v = enc_vals(schema_row(sc2));
    lemma_set_schema(part(m, 2), db, n, sc2);
    lemma_tags(n, Seq::empty());
    lemma_part_change(m, cat_key(n), v);
    assert forall|x: SIndex, r: SRow| ix_spot(n, sc2, x, r) == #[trigger] ix_spot(n, sc, x, r) by {
        assert(ix_vals(sc2, x, r) == ix_vals(sc, x, r));
    }
    assert forall|b: Spot| ix_known(db, b) <==> #[trigger] ix_known(d2, b) by {
        if ix_known(db, b) {
            let (n2, x, r) = choose|n2: Name, x: SIndex, r: SRow| #[trigger] ix_of(db, n2, x, r) && b == ix_spot(n2, db[n2].schema, x, r);
            assert(ix_of(d2, n2, x, r));
        }
        if ix_known(d2, b) {
            let (n2, x, r) = choose|n2: Name, x: SIndex, r: SRow| #[trigger] ix_of(d2, n2, x, r) && b == ix_spot(n2, d2[n2].schema, x, r);
            assert(ix_of(db, n2, x, r));
        }
    }
    lemma_spots_ext(part(m, 1), known_spots(db), known_spots(d2));
}

/// `d2` has the index `x` on table `n` and is `db` otherwise.
proof fn lemma_known_index(db: SDb, d2: SDb, n: Name, x: SIndex)
    requires
        db_wf(db),
        db_wf(d2),
        db.dom().contains(n),
        d2 == with_idx(db, n, d2[n].schema.idx),
        !db[n].schema.idx.contains(x),
        forall|y: SIndex| #[trigger] d2[n].schema.idx.contains(y) <==> db[n].schema.idx.contains(y) || y == x,
    ensures
        forall|b: Spot|
            {
                &&& #[trigger] ix_known(d2, b) <==> ix_known(db, b) || rows_spots(n, db[n].schema, x, db[n].rows).contains(b)
                &&& !(ix_known(db, b) && rows_spots(n, db[n].schema, x, db[n].rows).contains(b))
            },
{
    reveal(db_wf);
    reveal(stores);
    let (sc, sc2) = (db[n].schema, d2[n].schema);
    let rs = db[n].rows;
    let ks = rows_spots(n, sc, x, rs);
    assert(d2.dom().contains(n));
    assert(table_wf(d2[n]));
    assert(d2[n].rows == rs && sc2.pk == sc.pk);
    lemma_rows_spots(n, sc, x, rs, db);
    assert forall|y: SIndex, r: SRow| ix_spot(n, sc2, y, r) == #[trigger] ix_spot(n, sc, y, r) by {
        assert(ix_vals(sc2, y, r) == ix_vals(sc, y, r));
    }
    assert forall|b: Spot| #[trigger] ix_known(d2, b) implies ix_known(db, b) || ks.contains(b) by {
        let (n2, y, r2) = choose|n2: Name, y: SIndex, r2: SRow| #[trigger]
            ix_of(d2, n2, y, r2) && b == ix_spot(n2, d2[n2].schema, y, r2);
        if n2 == n {
            assert(b == ix_spot(n, sc, y, r2));
        }
        if n2 == n && y == x {
            assert(rs.contains(r2));
        } else {
            assert(ix_of(db, n2, y, r2));
        }
    }
    assert forall|b: Spot| ix_known(db, b) implies #[trigger] ix_known(d2, b) by {
        let (n2, y, r2) = choose|n2: Name, y: SIndex, r2: SRow| #[trigger]
            ix_of(db, n2, y, r2) && b == ix_spot(n2, db[n2].schema, y, r2);
        assert(ix_of(d2, n2, y, r2));
    }
    assert forall|b: Spot| ks.contains(b) implies #[trigger] ix_known(d2, b) by {
        let r = choose|r: SRow| #[trigger] rs.contains(r) && b == ix_spot(n, sc, x, r);
        assert(ix_of(d2, n, x, r));
    }
    assert forall|b: Spot| #[trigger] ix_known(db, b) implies !ks.contains(b) by {
        if ks.contains(b) {
            let r = choose|r: SRow| #[trigger] rs.contains(r) && b == ix_spot(n, sc, x, r);
            let (n2, y, r2) = choose|n2: Name, y: SIndex, r2: SRow| #[trigger]
                ix_of(db, n2, y, r2) && b == ix_spot(n2, db[n2].schema, y, r2);
            lemma_spot_same(n, sc, x, r, n2, db[n2].schema, y, r2);
            lemma_ix_same(n, sc, x, r, n2, db[n2].schema, y, r2);
            assert(sc2.idx.contains(x) && sc2.idx.contains(y));
            lemma_same_index(sc2, x, y);
        }
    }
}

/// CREATE INDEX: `x` with the entries of all rows.
pub proof fn lemma_store_index(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex)
    requires
        stores(m, db),
        db.dom().contains(n),
        idx_wf(db[n].schema.idx.push(x), db[n].schema.cols.len()),
        uniq_rows(x, db[n].rows),
    ensures
        ({
            let d2 = with_idx(db, n, db[n].schema.idx.push(x));
            entries_next(
                m.insert(cat_key(n), enc_vals(schema_row(d2[n].schema))),
                known_spots(db),
                rows_spots(n, db[n].schema, x, db[n].rows),
                true,
                d2,
            )
        }),
{
    reveal(db_wf);
    reveal(stores);
    let sc = db[n].schema;
    let idx = sc.idx;
    let d2 = with_idx(db, n, idx.push(x));
    let v = enc_vals(schema_row(d2[n].schema));
    let ks = rows_spots(n, sc, x, db[n].rows);
    let m1 = m.insert(cat_key(n), v);
    lemma_push_uniq(idx, x, db[n].rows);
    lemma_set_idx(part(m, 2), db, n, idx.push(x));
    lemma_tags(n, Seq::empty());
    lemma_part_change(m, cat_key(n), v);
    lemma_rows_spots(n, sc, x, db[n].rows, db);
    lemma_push_idx(idx, x);
    assert(table_wf(db[n]));
    lemma_known_index(db, d2, n, x);
    lemma_entries_next(m1, known_spots(db), ks, true, d2);
}

pub proof fn lemma_push_uniq(idx: Seq<SIndex>, x: SIndex, rs: Seq<SRow>)
    requires
        all_uniq(idx, rs),
        !x.uniq || uniq_rows(x, rs),
    ensures
        all_uniq(idx.push(x), rs),
{
    assert forall|k: int| 0 <= k < idx.push(x).len() implies uniq_rows(#[trigger] idx.push(x)[k], rs) by {
        if k < idx.len() {
            assert(idx.push(x)[k] == idx[k]);
        }
    }
}

pub proof fn lemma_remove_uniq(idx: Seq<SIndex>, i: int, rs: Seq<SRow>)
    requires
        all_uniq(idx, rs),
        0 <= i < idx.len(),
    ensures
        all_uniq(idx.remove(i), rs),
{
    let t = idx.remove(i);
    assert forall|k: int| 0 <= k < t.len() implies uniq_rows(#[trigger] t[k], rs) by {
        assert(t[k] == idx[if k < i { k } else { k + 1 }]);
    }
}

proof fn lemma_push_idx(idx: Seq<SIndex>, x: SIndex)
    requires
        forall|i: int, j: int| 0 <= i < j < idx.len() + 1 ==> (#[trigger] idx.push(x)[i]).name != (#[trigger] idx.push(x)[j]).name,
    ensures
        !idx.contains(x),
        forall|y: SIndex| #[trigger] idx.push(x).contains(y) <==> idx.contains(y) || y == x,
{
    let t = idx.push(x);
    assert(t[idx.len() as int] == x);
    if idx.contains(x) {
        let i = choose|i: int| 0 <= i < idx.len() && idx[i] == x;
        assert(t[i].name != t[idx.len() as int].name);
    }
    assert forall|y: SIndex| idx.contains(y) implies #[trigger] t.contains(y) by {
        let i = choose|i: int| 0 <= i < idx.len() && idx[i] == y;
        assert(t[i] == y);
    }
}

pub proof fn lemma_remove_idx(idx: Seq<SIndex>, i: int, n: nat)
    requires
        0 <= i < idx.len(),
        idx_wf(idx, n),
    ensures
        idx_wf(idx.remove(i), n),
        !idx.remove(i).contains(idx[i]),
        forall|y: SIndex| #[trigger] idx.contains(y) <==> idx.remove(i).contains(y) || y == idx[i],
{
    let t = idx.remove(i);
    assert(forall|j: int| 0 <= j < t.len() ==> #[trigger] t[j] == idx[if j < i { j } else { j + 1 }]);
    assert forall|j: int, k: int| 0 <= j < k < t.len() implies (#[trigger] t[j]).name != (#[trigger] t[k]).name by {
        assert(idx[if j < i { j } else { j + 1 }].name != idx[if k < i { k } else { k + 1 }].name);
    }
    if t.contains(idx[i]) {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == idx[i];
        if j < i {
            assert(idx[j].name != idx[i].name);
        } else {
            assert(idx[i].name != idx[j + 1].name);
        }
    }
    assert forall|y: SIndex| #[trigger] idx.contains(y) implies t.contains(y) || y == idx[i] by {
        let j = choose|j: int| 0 <= j < idx.len() && idx[j] == y;
        if j < i {
            assert(t[j] == y);
        } else if j > i {
            assert(t[j - 1] == y);
        }
    }
    assert forall|y: SIndex| t.contains(y) implies #[trigger] idx.contains(y) by {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == y;
        assert(idx[if j < i { j } else { j + 1 }] == y);
    }
}

/// The entries of an index depend on the columns of the primary key, not on what other indexes there are.
#[verifier::spinoff_prover]
proof fn lemma_same_spots_of(n: Name, a: SSchema, b: SSchema, x: SIndex, rs: Seq<SRow>)
    requires
        a.pk == b.pk,
    ensures
        rows_spots(n, b, x, rs) == rows_spots(n, a, x, rs),
{
    assert(rows_spots(n, b, x, rs) =~= rows_spots(n, a, x, rs)) by {
        assert forall|r: SRow| ix_spot(n, b, x, r) == #[trigger] ix_spot(n, a, x, r) by {
            assert(ix_vals(b, x, r) == ix_vals(a, x, r));
        }
    }
}

/// DROP INDEX: the `i`-th index with its entries goes.
#[verifier::spinoff_prover]
pub proof fn lemma_unstore_index(m: Map<Bytes, Bytes>, db: SDb, n: Name, i: int)
    requires
        stores(m, db),
        db.dom().contains(n),
        0 <= i < db[n].schema.idx.len(),
    ensures
        ({
            let sc = db[n].schema;
            let d2 = with_idx(db, n, sc.idx.remove(i));
            entries_next(
                m.insert(cat_key(n), enc_vals(schema_row(d2[n].schema))),
                known_spots(db),
                rows_spots(n, sc, sc.idx[i], db[n].rows),
                false,
                d2,
            )
        }),
{
    reveal(db_wf);
    reveal(stores);
    let sc = db[n].schema;
    let idx = sc.idx;
    let x = idx[i];
    let d2 = with_idx(db, n, idx.remove(i));
    let v = enc_vals(schema_row(d2[n].schema));
    let ks = rows_spots(n, sc, x, db[n].rows);
    let m1 = m.insert(cat_key(n), v);
    assert(table_wf(db[n]));
    lemma_remove_idx(idx, i, sc.cols.len());
    lemma_remove_uniq(idx, i, db[n].rows);
    lemma_set_idx(part(m, 2), db, n, idx.remove(i));
    lemma_tags(n, Seq::empty());
    lemma_part_change(m, cat_key(n), v);
    lemma_rows_spots(n, sc, x, db[n].rows, db);
    assert(with_idx(d2, n, idx) =~= db);
    lemma_known_index(d2, db, n, x);
    lemma_same_spots_of(n, sc, d2[n].schema, x, db[n].rows);
    lemma_entries_next(m1, known_spots(db), ks, false, d2);
}

/// `db` and `m` determine each other.
pub proof fn lemma_stores_map(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb)
    requires
        stores(m, db),
        stores(w, db),
    ensures
        m == w,
{
    reveal(stores);
    lemma_rows_map(part(m, 2), part(w, 2), db);
    lemma_spots_map(part(m, 1), part(w, 1), known_spots(db));
    lemma_parts(m);
    lemma_parts(w);
    assert forall|b: Bytes| #[trigger] m.dom().contains(b) <==> w.dom().contains(b) by {
        assert(part(m, 2).dom().contains(b) <==> part(w, 2).dom().contains(b));
        assert(part(m, 1).dom().contains(b) <==> part(w, 1).dom().contains(b));
    }
    assert forall|b: Bytes| #[trigger] m.dom().contains(b) implies m[b] == w[b] by {
        assert(part(m, 2)[b] == part(w, 2)[b]);
        assert(part(m, 1)[b] == part(w, 1)[b]);
    }
    assert(m =~= w);
}

pub proof fn lemma_parts(m: Map<Bytes, Bytes>)
    ensures
        forall|t: u8, b: Bytes| #[trigger]
            part(m, t).dom().contains(b) <==> m.dom().contains(b) && b.len() > 0 && b[0] == t,
        forall|t: u8, b: Bytes| #[trigger] part(m, t).dom().contains(b) ==> part(m, t)[b] == m[b],
{
}

// ---- keys in code ----

/// `ix_head(n, x)`, given `head(true, n)`.
pub fn ix_head_exec(hd: &Vec<u8>, x: &Vec<u8>, Ghost(n): Ghost<Name>) -> (r: Vec<u8>)
    requires
        hd@ == head(true, n),
    ensures
        r@ == ix_head(n, x@),
{
    proof {
        lemma_head(true, n);
        lemma_ix_head(n, x@);
    }
    let mut out: Vec<u8> = Vec::new();
    out.push(1);
    let mut i = 2;
    let ghost t = enc_val(Val::Text(n));
    assert(hd@ =~= seq![2u8, 1u8] + t);
    while i < hd.len()
        invariant
            2 <= i <= hd@.len(),
            hd@ == seq![2u8, 1u8] + t,
            out@ == seq![1u8] + t.take(i - 2),
        decreases hd@.len() - i,
    {
        out.push(hd[i]);
        i += 1;
        assert(t.take(i - 2) =~= t.take(i - 3).push(t[i - 3]));
        assert(out@ =~= seq![1u8] + t.take(i - 2));
    }
    assert(t.take(i - 2) =~= t);
    push_val(&mut out, &Val::Text(copy_bytes(x.as_slice())));
    out
}

/// Appends the encoding of the columns `cs` of `r`.
pub fn push_cols(out: &mut Vec<u8>, cs: &Vec<usize>, r: &Row)
    requires
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
    ensures
        final(out)@ == old(out)@ + enc_vals(cs@.map_values(|c: usize| vals(r@)[c as int])),
{
    let ghost o = out@;
    let ghost w = cs@.map_values(|c: usize| vals(r@)[c as int]);
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(out@ =~= o + enc_vals(w.take(0)));
    while i < cs.len()
        invariant
            i <= cs@.len(),
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
            w == cs@.map_values(|c: usize| vals(r@)[c as int]),
            out@ == o + enc_vals(w.take(i as int)),
        decreases cs@.len() - i,
    {
        let c = cs[i];
        let v = &r[c];
        push_val(out, v);
        proof {
            crate::store::lemma_enc_push(w.take(i as int), v@);
            assert(w.take(i as int).push(v@) =~= w.take(i + 1));
            assert(out@ =~= o + enc_vals(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
}

pub fn any_null(r: &Row, cs: &Vec<usize>, Ghost(x): Ghost<SIndex>) -> (b: bool)
    requires
        x.cols == cs@,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
    ensures
        b == has_null(ix_cols(x, vals(r@))),
{
    let ghost v = ix_cols(x, vals(r@));
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            x.cols == cs@,
            v == ix_cols(x, vals(r@)),
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] v[j] != Val::<Seq<u8>>::Null,
        decreases cs@.len() - i,
    {
        let c = cs[i];
        assert(v[i as int] == r@[c as int]@);
        if let Val::Null = &r[c] {
            return true;
        }
        i += 1;
    }
    false
}

/// `ix_spot(n, sc, x, r)`, given the index's head.
pub fn ix_spot_exec(ih: &Vec<u8>, sc: &Schema, x: &Index, r: &Row, Ghost(n): Ghost<Name>) -> (k: (Vec<u8>, Vec<u8>))
    requires
        ih@ == ix_head(n, x@.name),
        schema_wf(sc@),
        r@.len() == sc@.cols.len(),
        forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < sc@.cols.len(),
    ensures
        spotv(k) == ix_spot(n, sc@, x@, vals(r@)),
{
    let mut out = copy_bytes(ih.as_slice());
    let ghost (a, b) = (ix_cols(x@, vals(r@)), key_of(sc@, vals(r@)));
    let ghost e = enc_vals(ix_vals(sc@, x@, vals(r@)));
    push_cols(&mut out, &x.cols, r);
    assert(out@ =~= ih@ + enc_vals(a));
    let by_cols = if x.uniq {
        !any_null(r, &x.cols, Ghost(x@))
    } else {
        false
    };
    let by = if by_cols {
        copy_bytes(out.as_slice())
    } else {
        Vec::new()
    };
    assert forall|i: int| 0 <= i < sc.pk@.len() implies #[trigger] sc.pk@[i] < r@.len() by {
        assert(sc@.pk[i] < sc@.cols.len());
    }
    push_cols(&mut out, &sc.pk, r);
    proof {
        lemma_enc_vals_add(a, b);
        assert(out@ =~= ih@ + e);
        assert(out@.take(ih@.len() as int) =~= ih@);
        assert(out@.skip(ih@.len() as int) =~= e);
    }
    let by = if by_cols {
        assert(by@.skip(ih@.len() as int) =~= enc_vals(a));
        by
    } else {
        copy_bytes(out.as_slice())
    };
    spot_exec(out, ih.len(), &by)
}

/// `row_spots(n, sc, r)`
pub fn row_spots_exec(hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>) -> (ks: Vec<(Vec<u8>, Vec<u8>)>)
    requires
        hd@ == head(true, n),
        schema_wf(sc@),
        r@.len() == sc@.cols.len(),
    ensures
        spotsv(ks@) == row_spots(n, sc@, vals(r@)),
{
    let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let ghost w = row_spots(n, sc@, vals(r@));
    while out.len() < sc.idx.len()
        invariant
            hd@ == head(true, n),
            schema_wf(sc@),
            r@.len() == sc@.cols.len(),
            w == row_spots(n, sc@, vals(r@)),
            out@.len() <= sc.idx@.len(),
            forall|i: int| 0 <= i < out@.len() ==> spotv(#[trigger] out@[i]) == w[i],
        decreases sc.idx@.len() - out@.len(),
    {
        let j = out.len();
        let x = &sc.idx[j];
        assert(sc@.idx[j as int] == x@);
        let ih = ix_head_exec(hd, &x.name, Ghost(n));
        let k = ix_spot_exec(&ih, sc, x, r, Ghost(n));
        out.push(k);
    }
    assert(spotsv(out@) =~= w);
    out
}

} // verus!
