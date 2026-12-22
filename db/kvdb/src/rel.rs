//! The relational reading of a map: the one database `sem` speaks of that the map stores, if there is one. `is_rel` and `rel`
//! are closed so that the proofs above this do not carry the layout of rows.
use crate::script::*;
use crate::text::*;
use db_query::ast::Name;
use db_query::codec::*;
use db_query::layout::*;
use db_query::sem::*;
use db_query::val::*;
use db_query::entries::lemma_stores_map;
use dbspec::bytes::KvMap;
use dbtree::big::MAX_VALUE;
use dbtree::node::MAX_KEY;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The map is what the query layer made of some database.
pub closed spec fn is_rel(m: KvMap) -> bool {
    exists|db: SDb| #[trigger] stores(m, db)
}

/// That database.
pub closed spec fn rel(m: KvMap) -> SDb {
    choose|db: SDb| #[trigger] stores(m, db)
}

/// It is the only one.
pub proof fn lemma_rel(m: KvMap, db: SDb)
    requires
        stores(m, db),
    ensures
        is_rel(m),
        rel(m) == db,
        stores(m, rel(m)),
{
    lemma_unique_db(m, rel(m), db);
}

pub proof fn lemma_is_rel(m: KvMap)
    requires
        is_rel(m),
    ensures
        stores(m, rel(m)),
{
}

/// Two maps with the same tables are one map: rows and indexes have one way to be stored.
pub proof fn lemma_same_map(m: KvMap, n: KvMap)
    requires
        is_rel(m),
        is_rel(n),
        rel(m) == rel(n),
    ensures
        m == n,
{
    lemma_is_rel(m);
    lemma_is_rel(n);
    lemma_stores_map(m, n, rel(m));
}

/// The statement would make a database with an entry that the store cannot take.
pub open spec fn too_long(sql: Seq<u8>, params: Seq<SVal>, db: SDb) -> bool {
    means(sql, params, db) matches Ok(w) && over_long(w.0)
}

/// So would one of the statements of `s`, after those before it, each with the answer it says.
pub open spec fn some_too_long(db: SDb, s: Script) -> bool {
    exists|i: int| #[trigger] long_step(db, s, i)
}

pub open spec fn long_step(db: SDb, s: Script, i: int) -> bool {
    0 <= i < s.len() && (run(db, s.take(i)) matches Some(d) && too_long(s[i].sql, s[i].params, d))
}

/// A map without entries is a database without tables.
pub proof fn lemma_rel_empty()
    ensures
        is_rel(KvMap::empty()),
        rel(KvMap::empty()) == SDb::empty(),
{
    lemma_stores_empty();
    lemma_rel(KvMap::empty(), Map::empty());
}

/// An entry that the store cannot take: its key or its value is too long.
pub open spec fn long_at(m: KvMap, k: Seq<u8>) -> bool {
    m.dom().contains(k) && (k.len() > MAX_KEY || m[k].len() > MAX_VALUE)
}

/// The map that the database `db` is has an entry that the store cannot take: of a row, a schema or an index.
pub closed spec fn over_long(db: SDb) -> bool {
    exists|m: KvMap, k: Seq<u8>| stores(m, db) && #[trigger] long_at(m, k)
}

pub proof fn lemma_over_long(m: KvMap)
    requires
        is_rel(m),
    ensures
        over_long(rel(m)) <==> exists|k: Seq<u8>| #[trigger] long_at(m, k),
{
    let db = rel(m);
    if over_long(db) {
        let (n, k) = choose|n: KvMap, k: Seq<u8>| stores(n, db) && #[trigger] long_at(n, k);
        lemma_stores_map(n, m, db);
        assert(long_at(m, k));
    }
    if exists|k: Seq<u8>| #[trigger] long_at(m, k) {
        let k = choose|k: Seq<u8>| #[trigger] long_at(m, k);
        assert(stores(m, db) && long_at(m, k));
    }
}

proof fn lemma_unique_db(m: KvMap, a: SDb, b: SDb)
    requires
        stores(m, a),
        stores(m, b),
    ensures
        a == b,
{
    lemma_unique_rows(part(m, 2), a, b);
}

proof fn lemma_unique_rows(m: KvMap, a: SDb, b: SDb)
    requires
        stores_rows(m, a),
        stores_rows(m, b),
    ensures
        a == b,
{
    assert forall|n: Name| #[trigger] a.dom().contains(n) <==> b.dom().contains(n) by {
        if a.dom().contains(n) {
            lemma_has_table(m, a, b, n);
        }
        if b.dom().contains(n) {
            lemma_has_table(m, b, a, n);
        }
    }
    assert forall|n: Name| #[trigger] a.dom().contains(n) implies a[n] == b[n] by {
        lemma_has_table(m, a, b, n);
        assert(table_wf(a[n]) && table_wf(b[n]));
        let sc = a[n].schema;
        assert forall|i: int| 0 <= i < a[n].rows.len() implies b[n].rows.contains(#[trigger] a[n].rows[i]) by {
            lemma_has_row(m, a, b, n, i);
        }
        assert forall|i: int| 0 <= i < b[n].rows.len() implies a[n].rows.contains(#[trigger] b[n].rows[i]) by {
            lemma_has_row(m, b, a, n, i);
        }
        lemma_same_sorted(sc, a[n].rows, b[n].rows);
    }
    assert(a =~= b);
}

proof fn lemma_has_table(m: KvMap, a: SDb, b: SDb, n: Name)
    requires
        stores_rows(m, a),
        stores_rows(m, b),
        a.dom().contains(n),
    ensures
        b.dom().contains(n),
        a[n].schema == b[n].schema,
{
    let k = cat_key(n);
    lemma_cat_key(n);
    assert(has_entry(m, k, enc_vals(schema_row(a[n].schema))));
    assert(known_key(b, k));
    if exists|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x) {
        let x = choose|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x);
        lemma_cat_key(x);
        lemma_head_of(false, n, Seq::empty(), false, x, Seq::empty());
    } else {
        let (x, i) = choose|x: Name, i: int| #[trigger] row_at(b, x, i) && k == key_at(b, x, i);
        lemma_head_of(false, n, Seq::empty(), true, x, enc_vals(key_of(b[x].schema, b[x].rows[i])));
    }
    assert(has_entry(m, k, enc_vals(schema_row(b[n].schema))));
    lemma_enc_cmp(schema_row(a[n].schema), schema_row(b[n].schema));
    lemma_schema_row(a[n].schema, b[n].schema);
}

proof fn lemma_has_row(m: KvMap, a: SDb, b: SDb, n: Name, i: int)
    requires
        stores_rows(m, a),
        stores_rows(m, b),
        a.dom().contains(n),
        b.dom().contains(n),
        a[n].schema == b[n].schema,
        0 <= i < a[n].rows.len(),
    ensures
        b[n].rows.contains(a[n].rows[i]),
{
    let r = a[n].rows[i];
    let k = key_at(a, n, i);
    assert(row_at(a, n, i));
    assert(has_entry(m, k, enc_vals(r)));
    assert(known_key(b, k));
    let s = enc_vals(key_of(a[n].schema, r));
    if exists|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x) {
        let x = choose|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x);
        lemma_cat_key(x);
        lemma_head_of(true, n, s, false, x, Seq::empty());
    } else {
        let (x, j) = choose|x: Name, j: int| #[trigger] row_at(b, x, j) && k == key_at(b, x, j);
        lemma_head_of(true, n, s, true, x, enc_vals(key_of(b[x].schema, b[x].rows[j])));
        assert(has_entry(m, k, enc_vals(b[n].rows[j])));
        lemma_enc_cmp(r, b[n].rows[j]);
        assert(b[n].rows[j] == r);
    }
}

proof fn lemma_schema_row(a: SSchema, b: SSchema)
    requires
        schema_row(a) == schema_row(b),
        schema_wf(a),
        schema_wf(b),
    ensures
        a == b,
{
    let (x, y) = (schema_row(a), schema_row(b));
    assert(x[0] == y[0]);
    let n = a.cols.len();
    assert(n == b.cols.len());
    let (u, v) = (schema_fix(a), schema_fix(b));
    assert forall|j: int| 0 <= j < 2 + 3 * n implies schema_val(a, j) == schema_val(b, j) by {
        assert(x[j] == u[j] && y[j] == v[j]);
    }
    assert(schema_val(a, 3 * n as int + 1) == schema_val(b, 3 * n as int + 1));
    assert(a.pk.len() == b.pk.len());
    assert forall|i: int| 0 <= i < n implies #[trigger] a.cols[i] == b.cols[i] by {
        assert(schema_val(a, 1 + 3 * i) == schema_val(b, 1 + 3 * i));
        assert(schema_val(a, 2 + 3 * i) == schema_val(b, 2 + 3 * i));
        assert(schema_val(a, 3 + 3 * i) == schema_val(b, 3 + 3 * i));
    }
    assert forall|i: int| 0 <= i < a.pk.len() implies #[trigger] a.pk[i] == b.pk[i] by {
        let j = 2 + 3 * n + i;
        assert(x[j] == u[j] && y[j] == v[j]);
        assert(j - 2 - 3 * n == i);
        assert(schema_val(a, j) == Val::<Seq<u8>>::Int(a.pk[i] as i64));
        assert(schema_val(b, j) == Val::<Seq<u8>>::Int(b.pk[i] as i64));
        assert(a.pk[i] < a.cols.len() && b.pk[i] < b.cols.len());
    }
    assert(x.skip(u.len() as int) =~= idx_row(a.idx));
    assert(y.skip(v.len() as int) =~= idx_row(b.idx));
    lemma_idx_row(a.idx, b.idx, n);
    assert(a.cols =~= b.cols);
    assert(a.pk =~= b.pk);
}

/// So do the indexes.
proof fn lemma_idx_row(a: Seq<SIndex>, b: Seq<SIndex>, n: nat)
    requires
        idx_row(a) == idx_row(b),
        n <= MAX_COLS,
        idx_small(a, n),
        idx_small(b, n),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        if a.len() > 0 {
            assert(idx_row(a)[0] == index_row(a[0])[0]);
        }
        if b.len() > 0 {
            assert(idx_row(b)[0] == index_row(b[0])[0]);
        }
        assert(a =~= b);
    } else {
        let (x, y) = (idx_row(a), idx_row(b));
        let (p, q) = (index_row(a[0]), index_row(b[0]));
        assert(x[0] == p[0] && y[0] == q[0]);
        assert(x[1] == p[1] && y[1] == q[1]);
        let (c, d) = (a[0].cols, b[0].cols);
        assert(c.len() == d.len());
        assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] == d[i] by {
            assert(x[2 + i] == p[2 + i] && y[2 + i] == q[2 + i]);
            assert(p[2 + i] == Val::<Seq<u8>>::Int(c[i] as i64));
            assert(q[2 + i] == Val::<Seq<u8>>::Int(d[i] as i64));
        }
        assert(c =~= d);
        assert(x.skip(p.len() as int) =~= idx_row(a.skip(1)));
        assert(y.skip(q.len() as int) =~= idx_row(b.skip(1)));
        lemma_idx_row(a.skip(1), b.skip(1), n);
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
}

/// Numbers that fit.
spec fn idx_small(a: Seq<SIndex>, n: nat) -> bool {
    forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).cols.len() <= MAX_COLS && forall|j: int|
        0 <= j < a[i].cols.len() ==> #[trigger] a[i].cols[j] < n
}

/// Two lists sorted by key with the same rows are one list.
proof fn lemma_same_sorted(sc: SSchema, s: Seq<SRow>, t: Seq<SRow>)
    requires
        sorted_rows(sc, s),
        sorted_rows(sc, t),
        forall|i: int| 0 <= i < s.len() ==> t.contains(#[trigger] s[i]),
        forall|i: int| 0 <= i < t.len() ==> s.contains(#[trigger] t[i]),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() == 0 {
        if t.len() > 0 {
            assert(s.contains(t[0]));
        }
        assert(s =~= t);
    } else {
        let (n, m) = (s.len() - 1, t.len() - 1);
        assert(t.contains(s[n]));
        let j = choose|j: int| 0 <= j < t.len() && t[j] == s[n];
        assert(s.contains(t[m]));
        let i = choose|i: int| 0 <= i < s.len() && s[i] == t[m];
        if s[n] != t[m] {
            assert(row_lt(key_of(sc, t[j]), key_of(sc, t[m])));
            assert(row_lt(key_of(sc, s[i]), key_of(sc, s[n])));
            lemma_row_flip(key_of(sc, s[n]), key_of(sc, t[m]));
        }
        let (u, v) = (s.drop_last(), t.drop_last());
        lemma_shorter(sc, s, t);
        lemma_shorter(sc, t, s);
        lemma_same_sorted(sc, u, v);
        assert(s =~= u.push(s[n]));
        assert(t =~= v.push(t[m]));
    }
}

proof fn lemma_shorter(sc: SSchema, s: Seq<SRow>, t: Seq<SRow>)
    requires
        s.len() > 0,
        t.len() > 0,
        s.last() == t.last(),
        sorted_rows(sc, s),
        forall|i: int| 0 <= i < s.len() ==> t.contains(#[trigger] s[i]),
    ensures
        sorted_rows(sc, s.drop_last()),
        forall|i: int| 0 <= i < s.len() - 1 ==> t.drop_last().contains(#[trigger] s.drop_last()[i]),
{
    let (u, v) = (s.drop_last(), t.drop_last());
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies row_lt(key_of(sc, #[trigger] u[i]), key_of(sc, #[trigger] u[j])) by {
        assert(u[i] == s[i] && u[j] == s[j]);
    }
    assert forall|i: int| 0 <= i < u.len() implies v.contains(#[trigger] u[i]) by {
        assert(t.contains(s[i]));
        let j = choose|j: int| 0 <= j < t.len() && t[j] == s[i];
        let k = key_of(sc, s[i]);
        assert(row_lt(k, key_of(sc, s[s.len() - 1])));
        if j == t.len() - 1 {
            lemma_row_flip(k, k);
        }
        assert(v[j] == u[i]);
    }
}

} // verus!
