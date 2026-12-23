//! The relational reading of a map: the one database `sem` speaks of that the map stores, if there is one. `is_rel` and `rel`
//! are closed so that the proofs above this do not carry the layout of rows.
use crate::script::*;
use crate::text::*;
#[cfg(verus_only)]
use db_query::ast::FkAct;
use db_query::ast::Name;
use db_query::ast::SStmt;
use db_query::checks::{lemma_checks_first, lemma_wf_up};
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

/// The map is what the query layer made of some database, whose foreign keys hold.
pub closed spec fn is_rel(m: KvMap) -> bool {
    exists|db: SDb| #[trigger] stores(m, db) && tied(db)
}

/// That database.
pub closed spec fn rel(m: KvMap) -> SDb {
    choose|db: SDb| #[trigger] stores(m, db) && tied(db)
}

/// It is the only one.
pub proof fn lemma_rel(m: KvMap, db: SDb)
    requires
        stores(m, db),
        tied(db),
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
        tied(rel(m)),
        db_wf(rel(m)),
{
    reveal(stores);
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

/// What a statement leaves is a database whose foreign keys hold.
pub proof fn lemma_rel_next(m: KvMap, n: KvMap, q: SStmt, params: Seq<SVal>)
    requires
        is_rel(m),
        sem(q, params, rel(m)) matches Ok(w) && stores(n, w.0),
    ensures
        is_rel(n),
        rel(n) == (sem(q, params, rel(m))->Ok_0).0,
{
    lemma_is_rel(m);
    db_query::exec::lemma_sem_wf(q, params, rel(m));
    lemma_rel(n, (sem(q, params, rel(m))->Ok_0).0);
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
    db_query::stay::lemma_tied_empty();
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
    reveal(stores);
    lemma_unique_rows(part(m, 2), a, b);
}

proof fn lemma_unique_rows(m: KvMap, a: SDb, b: SDb)
    requires
        stores_rows(m, a),
        stores_rows(m, b),
    ensures
        a == b,
{
    reveal(db_wf);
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
    reveal(db_wf);
    assert(table_wf(a[n]) && table_wf(b[n]));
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
    let (e, f) = (links_row(a.links) + kids_row(a.kids), links_row(b.links) + kids_row(b.kids));
    let (c, d) = (checks_row(a.checks) + e, checks_row(b.checks) + f);
    assert(x.skip(u.len() as int) =~= idx_row(a.idx) + c);
    assert(y.skip(v.len() as int) =~= idx_row(b.idx) + d);
    lemma_checks_first(a.checks);
    lemma_checks_first(b.checks);
    lemma_tail_first(a);
    lemma_tail_first(b);
    assert(idx_small(a.idx) && idx_small(b.idx)) by {
        assert forall|i: int, j: int| 0 <= i < a.idx.len() && 0 <= j < a.idx[i].cols.len() implies #[trigger] a.idx[i].cols[j] < MAX_COLS by {
            assert(a.idx[i].cols[j] < n);
        }
        assert forall|i: int, j: int| 0 <= i < b.idx.len() && 0 <= j < b.idx[i].cols.len() implies #[trigger] b.idx[i].cols[j] < MAX_COLS by {
            assert(b.idx[i].cols[j] < n);
        }
    }
    lemma_idx_row(a.idx, b.idx, c, d);
    lemma_checks_row(a.checks, b.checks, e, f, n);
    lemma_links_row(a.links, b.links, kids_row(a.kids), kids_row(b.kids), n);
    lemma_kids_row(a.kids, b.kids);
    assert(a.cols =~= b.cols);
    assert(a.pk =~= b.pk);
}

/// So do the indexes, whatever comes after them, if it does not start with a name.
#[verifier::spinoff_prover]
proof fn lemma_idx_row(a: Seq<SIndex>, b: Seq<SIndex>, u: SRow, v: SRow)
    requires
        idx_row(a) + u == idx_row(b) + v,
        u.len() > 0 ==> !(u[0] is Text),
        v.len() > 0 ==> !(v[0] is Text),
        idx_small(a),
        idx_small(b),
    ensures
        a == b,
        u == v,
    decreases a.len(),
{
    let (x, y) = (idx_row(a) + u, idx_row(b) + v);
    if a.len() == 0 || b.len() == 0 {
        if a.len() > 0 {
            assert(x[0] == index_row(a[0])[0]);
            assert(y =~= v);
        }
        if b.len() > 0 {
            assert(y[0] == index_row(b[0])[0]);
            assert(x =~= u);
        }
        assert(a =~= b);
        assert(x =~= u && y =~= v);
    } else {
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
        assert(x.skip(p.len() as int) =~= idx_row(a.skip(1)) + u);
        assert(y.skip(q.len() as int) =~= idx_row(b.skip(1)) + v);
        lemma_idx_row(a.skip(1), b.skip(1), u, v);
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
}

/// Numbers that fit.
spec fn idx_small(a: Seq<SIndex>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).cols.len() <= MAX_COLS && forall|j: int|
        0 <= j < a[i].cols.len() ==> #[trigger] a[i].cols[j] < MAX_COLS
}

/// The code of an expression says what it is.
proof fn lemma_expr_code(a: SRExpr, b: SRExpr)
    requires
        expr_code(a) == expr_code(b),
    ensures
        a is Lit <==> b is Lit,
        a is Col <==> b is Col,
        a is Not <==> b is Not,
        a is Neg <==> b is Neg,
        a is IsNull <==> b is IsNull,
        a is If <==> b is If,
        a is Coalesce <==> b is Coalesce,
        a is Among <==> b is Among,
        a is Fun <==> b is Fun,
        a is Bin <==> b is Bin,
        a is Fun3 <==> b is Fun3,
        a is Fun ==> a->Fun_0 == b->Fun_0,
        a is Fun3 ==> a->Fun3_0 == b->Fun3_0,
        a is Bin ==> a->Bin_0 == b->Bin_0,
{
}

/// How many expressions are in one that a CHECK can have.
spec fn size(e: SRExpr) -> nat
    decreases e,
{
    match e {
        RExpr::Not(a) | RExpr::Neg(a) | RExpr::IsNull(a) | RExpr::Fun(_, a) => 1 + size(*a),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => 1 + size(*a) + size(*b),
        RExpr::If(a, b, c) | RExpr::Fun3(_, a, b, c) => 1 + size(*a) + size(*b) + size(*c),
        _ => 1,
    }
}

/// The parts of an expression that are expressions, in the order of its row.
spec fn parts(e: SRExpr) -> Seq<SRExpr> {
    match e {
        RExpr::Not(a) | RExpr::Neg(a) | RExpr::IsNull(a) | RExpr::Fun(_, a) => seq![*a],
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => seq![*a, *b],
        RExpr::If(a, b, c) | RExpr::Fun3(_, a, b, c) => seq![*a, *b, *c],
        _ => Seq::empty(),
    }
}

spec fn parts_row(s: Seq<SRExpr>) -> SRow
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        expr_row(s[0]) + parts_row(s.skip(1))
    }
}

/// A row is the code, then the value of a leaf or the parts.
proof fn lemma_expr_parts(e: SRExpr, n: nat)
    requires
        check_wf(e, n),
    ensures
        expr_row(e).len() > 0,
        expr_row(e)[0] == Val::<Seq<u8>>::Int(expr_code(e) as i64),
        e is Lit || e is Col ==> expr_row(e).len() == 2,
        !(e is Lit || e is Col) ==> expr_row(e).skip(1) == parts_row(parts(e)),
        forall|i: int| 0 <= i < parts(e).len() ==> check_wf(#[trigger] parts(e)[i], n) && size(parts(e)[i]) < size(e),
{
    reveal_with_fuel(parts_row, 4);
    let s = parts(e);
    if !(e is Lit || e is Col) {
        if s.len() > 1 {
            assert(s.skip(1)[0] == s[1]);
        }
        if s.len() > 2 {
            assert(s.skip(1).skip(1)[0] == s[2]);
        }
        assert(expr_row(e).skip(1) =~= parts_row(s));
    }
}

/// Expressions of one kind with the same parts are the same.
proof fn lemma_same_parts(a: SRExpr, b: SRExpr, n: nat)
    requires
        expr_code(a) == expr_code(b),
        check_wf(a, n),
        check_wf(b, n),
        !(a is Lit || a is Col),
    ensures
        parts(a).len() == parts(b).len(),
        parts(a) == parts(b) ==> a == b,
{
    lemma_expr_code(a, b);
    let (s, t) = (parts(a), parts(b));
    if s == t {
        assert(s.len() > 0 ==> s[0] == t[0]);
        assert(s.len() > 1 ==> s[1] == t[1]);
        assert(s.len() > 2 ==> s[2] == t[2]);
    }
}

/// No row of an expression begins another, so the expression is known from a row that starts with it.
#[verifier::spinoff_prover]
proof fn lemma_expr_row(a: SRExpr, b: SRExpr, u: SRow, v: SRow)
    requires
        expr_row(a) + u == expr_row(b) + v,
        check_wf(a, MAX_COLS as nat),
        check_wf(b, MAX_COLS as nat),
    ensures
        a == b,
        u == v,
    decreases size(a), 4nat,
{
    let n = MAX_COLS as nat;
    let (x, y) = (expr_row(a) + u, expr_row(b) + v);
    lemma_expr_parts(a, n);
    lemma_expr_parts(b, n);
    assert(x[0] == expr_row(a)[0] && y[0] == expr_row(b)[0]);
    lemma_expr_code(a, b);
    if a is Lit || a is Col {
        assert(x[1] == expr_row(a)[1] && y[1] == expr_row(b)[1]);
        assert(x.skip(2) =~= u && y.skip(2) =~= v);
    } else {
        assert(x.skip(1) =~= parts_row(parts(a)) + u);
        assert(y.skip(1) =~= parts_row(parts(b)) + v);
        lemma_same_parts(a, b, n);
        lemma_parts_row(size(a), parts(a), parts(b), u, v);
    }
}

proof fn lemma_parts_row(m: nat, s: Seq<SRExpr>, t: Seq<SRExpr>, u: SRow, v: SRow)
    requires
        parts_row(s) + u == parts_row(t) + v,
        s.len() == t.len(),
        forall|i: int| 0 <= i < s.len() ==> check_wf(#[trigger] s[i], MAX_COLS as nat) && size(s[i]) < m,
        forall|i: int| 0 <= i < t.len() ==> check_wf(#[trigger] t[i], MAX_COLS as nat),
    ensures
        s == t,
        u == v,
    decreases m, s.len(),
{
    hide(expr_row);
    hide(check_wf);
    if s.len() == 0 {
        assert(s =~= t);
        assert(parts_row(s) + u =~= u && parts_row(t) + v =~= v);
    } else {
        let (c, d) = (s.skip(1), t.skip(1));
        assert(parts_row(s) + u =~= expr_row(s[0]) + (parts_row(c) + u));
        assert(parts_row(t) + v =~= expr_row(t[0]) + (parts_row(d) + v));
        assert(check_wf(s[0], MAX_COLS as nat) && check_wf(t[0], MAX_COLS as nat) && size(s[0]) < m);
        lemma_expr_row(s[0], t[0], parts_row(c) + u, parts_row(d) + v);
        assert forall|i: int| 0 <= i < c.len() implies check_wf(#[trigger] c[i], MAX_COLS as nat) && size(c[i]) < m by {
            assert(c[i] == s[i + 1]);
        }
        assert forall|i: int| 0 <= i < d.len() implies check_wf(#[trigger] d[i], MAX_COLS as nat) by {
            assert(d[i] == t[i + 1]);
        }
        lemma_parts_row(m, c, d, u, v);
        assert(s =~= seq![s[0]] + c);
        assert(t =~= seq![t[0]] + d);
    }
}

/// So do the CHECKs, whatever comes after them.
proof fn lemma_checks_row(a: Seq<SRExpr>, b: Seq<SRExpr>, u: SRow, v: SRow, n: nat)
    requires
        checks_row(a) + u == checks_row(b) + v,
        u.len() > 0 ==> u[0] != Val::<Seq<u8>>::Bool(true),
        v.len() > 0 ==> v[0] != Val::<Seq<u8>>::Bool(true),
        n <= MAX_COLS,
        forall|i: int| 0 <= i < a.len() ==> check_wf(#[trigger] a[i], n),
        forall|i: int| 0 <= i < b.len() ==> check_wf(#[trigger] b[i], n),
    ensures
        a == b,
        u == v,
    decreases a.len(),
{
    hide(expr_row);
    hide(check_wf);
    lemma_checks_first(a);
    lemma_checks_first(b);
    let (x, y) = (checks_row(a) + u, checks_row(b) + v);
    if a.len() == 0 || b.len() == 0 {
        if a.len() > 0 {
            assert(x[0] == Val::<Seq<u8>>::Bool(true));
            assert(y =~= v);
        }
        if b.len() > 0 {
            assert(y[0] == Val::<Seq<u8>>::Bool(true));
            assert(x =~= u);
        }
        assert(a =~= b);
        assert(x =~= u && y =~= v);
    } else {
        let (c, d) = (a.skip(1), b.skip(1));
        assert(check_wf(a[0], MAX_COLS as nat) && check_wf(b[0], MAX_COLS as nat)) by {
            lemma_wf_up(a[0], n, MAX_COLS as nat);
            lemma_wf_up(b[0], n, MAX_COLS as nat);
        }
        assert(x.skip(1) =~= expr_row(a[0]) + (checks_row(c) + u));
        assert(y.skip(1) =~= expr_row(b[0]) + (checks_row(d) + v));
        lemma_expr_row(a[0], b[0], checks_row(c) + u, checks_row(d) + v);
        assert forall|i: int| 0 <= i < c.len() implies check_wf(#[trigger] c[i], n) by {
            assert(c[i] == a[i + 1]);
        }
        assert forall|i: int| 0 <= i < d.len() implies check_wf(#[trigger] d[i], n) by {
            assert(d[i] == b[i + 1]);
        }
        lemma_checks_row(c, d, u, v, n);
        assert(a =~= seq![a[0]] + c);
        assert(b =~= seq![b[0]] + d);
    }
}

/// What the row of a schema has after its CHECKs begins with neither a name nor TRUE.
proof fn lemma_tail_first(sc: SSchema)
    ensures
        ({
            let k = kids_row(sc.kids);
            let e = links_row(sc.links) + k;
            let c = checks_row(sc.checks) + e;
            &&& k.len() > 0 ==> k[0] is Null
            &&& e.len() > 0 ==> e[0] is Null || e[0] == Val::<Seq<u8>>::Bool(false)
            &&& c.len() > 0 ==> !(c[0] is Text)
        }),
{
    let k = kids_row(sc.kids);
    let e = links_row(sc.links) + k;
    if sc.links.len() > 0 {
        assert(e[0] == link_row(sc.links[0])[0]);
    } else {
        assert(e =~= k);
    }
    if sc.checks.len() > 0 {
        assert((checks_row(sc.checks) + e)[0] == Val::<Seq<u8>>::Bool(true));
    } else {
        assert(checks_row(sc.checks) + e =~= e);
    }
}

/// Where both have what a foreign key does on DELETE, and then no number.
proof fn lemma_act_row(a: FkAct, b: FkAct, x: SRow, y: SRow, at: int, u: SRow, v: SRow)
    requires
        x == y,
        0 <= at <= x.len(),
        x.skip(at) == act_row(a) + u,
        y.skip(at) == act_row(b) + v,
        u.len() > 0 ==> !(u[0] is Int),
        v.len() > 0 ==> !(v[0] is Int),
    ensures
        a == b,
{
    let s = x.skip(at);
    if a is Keep {
        assert(s =~= u);
    } else {
        assert(s[0] == act_row(a)[0]);
    }
    if b is Keep {
        assert(s =~= v);
    } else {
        assert(s[0] == act_row(b)[0]);
    }
}

/// What is behind the columns of a foreign key.
proof fn lemma_link_rest(l: SLink, more: SRow, u: SRow)
    ensures
        ((link_row(l) + more) + u).skip(3 + l.cols.len() as int) == act_row(l.act) + (more + u),
{
    let head = seq![Val::Bool(false), Val::Text(l.table), Val::Int(l.cols.len() as i64)] + l.cols.map_values(|c: usize| Val::<Seq<u8>>::Int(c as i64));
    assert(link_row(l) == head + act_row(l.act));
    assert(((link_row(l) + more) + u).skip(3 + l.cols.len() as int) =~= act_row(l.act) + (more + u));
}

/// The next foreign key, or what is behind them, starts with no number.
proof fn lemma_first_null(s: Seq<SLink>, u: SRow)
    requires
        u.len() > 0 ==> u[0] is Null,
    ensures
        (links_row(s) + u).len() > 0 ==> !((links_row(s) + u)[0] is Int),
{
    if s.len() > 0 {
        assert((links_row(s) + u)[0] == link_row(s[0])[0]);
    } else {
        assert(links_row(s) + u =~= u);
    }
}

proof fn lemma_link_row(l: SLink)
    ensures
        link_row(l).len() >= 3 + l.cols.len(),
        link_row(l)[0] == Val::<Seq<u8>>::Bool(false),
{
}

proof fn lemma_rest_wf(a: Seq<SLink>, n: nat)
    requires
        links_wf(a, n),
        a.len() > 0,
    ensures
        links_wf(a.skip(1), n),
{
    let s = a.skip(1);
    assert forall|i: int| 0 <= i < s.len() implies 0 < (#[trigger] s[i]).cols.len() <= MAX_COLS by {
        assert(s[i] == a[i + 1]);
    }
    assert forall|i: int, k: int| 0 <= i < s.len() && 0 <= k < s[i].cols.len() implies #[trigger] s[i].cols[k] < n by {
        assert(a[i + 1].cols[k] < n);
    }
}

/// The table and the columns of the first one can be read off.
proof fn lemma_same_link(a: SLink, b: SLink, s: SRow, t: SRow, u: SRow, v: SRow, n: nat)
    requires
        (link_row(a) + s) + u == (link_row(b) + t) + v,
        n <= MAX_COLS,
        a.cols.len() <= MAX_COLS,
        b.cols.len() <= MAX_COLS,
        forall|k: int| 0 <= k < a.cols.len() ==> #[trigger] a.cols[k] < n,
        forall|k: int| 0 <= k < b.cols.len() ==> #[trigger] b.cols[k] < n,
    ensures
        a.table == b.table,
        a.cols == b.cols,
{
    let (x, y) = ((link_row(a) + s) + u, (link_row(b) + t) + v);
    let (p, q) = (link_row(a), link_row(b));
    let (c, d) = (a.cols, b.cols);
    assert(x[1] == p[1] && y[1] == q[1]);
    assert(x[2] == p[2] && y[2] == q[2]);
    assert(c.len() == d.len());
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] == d[i] by {
        assert(x[3 + i] == p[3 + i] && y[3 + i] == q[3 + i]);
        assert(p[3 + i] == Val::<Seq<u8>>::Int(c[i] as i64));
        assert(q[3 + i] == Val::<Seq<u8>>::Int(d[i] as i64));
    }
    assert(c =~= d);
}

/// So do the foreign keys, whatever comes after them.
#[verifier::spinoff_prover]
proof fn lemma_links_row(a: Seq<SLink>, b: Seq<SLink>, u: SRow, v: SRow, n: nat)
    requires
        links_row(a) + u == links_row(b) + v,
        u.len() > 0 ==> u[0] is Null,
        v.len() > 0 ==> v[0] is Null,
        n <= MAX_COLS,
        links_wf(a, n),
        links_wf(b, n),
    ensures
        a == b,
        u == v,
    decreases a.len(),
{
    hide(link_row);
    hide(act_row);
    let (x, y) = (links_row(a) + u, links_row(b) + v);
    if a.len() > 0 {
        lemma_link_row(a[0]);
        assert(x[0] == link_row(a[0])[0]);
    }
    if b.len() > 0 {
        lemma_link_row(b[0]);
        assert(y[0] == link_row(b[0])[0]);
    }
    if a.len() == 0 {
        assert(x =~= u);
    }
    if b.len() == 0 {
        assert(y =~= v);
    }
    if a.len() == 0 || b.len() == 0 {
        assert(a =~= b);
    } else {
        let (s, t) = (a.skip(1), b.skip(1));
        lemma_same_link(a[0], b[0], links_row(s), links_row(t), u, v, n);
        lemma_link_rest(a[0], links_row(s), u);
        lemma_link_rest(b[0], links_row(t), v);
        lemma_first_null(s, u);
        lemma_first_null(t, v);
        lemma_act_row(a[0].act, b[0].act, x, y, 3 + a[0].cols.len() as int, links_row(s) + u, links_row(t) + v);
        let p = link_row(a[0]);
        assert(a[0] == b[0]);
        assert(x.skip(p.len() as int) =~= links_row(s) + u);
        assert(y.skip(p.len() as int) =~= links_row(t) + v);
        lemma_rest_wf(a, n);
        lemma_rest_wf(b, n);
        lemma_links_row(s, t, u, v, n);
        assert(a =~= seq![a[0]] + s);
        assert(b =~= seq![b[0]] + t);
    }
}

/// And the tables that have one to this.
proof fn lemma_kids_row(a: Seq<Name>, b: Seq<Name>)
    requires
        kids_row(a) == kids_row(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        assert(a =~= b);
    } else {
        let (x, y) = (kids_row(a), kids_row(b));
        assert(x[1] == Val::<Seq<u8>>::Text(a[0]) && y[1] == Val::<Seq<u8>>::Text(b[0]));
        assert(x.skip(2) =~= kids_row(a.skip(1)));
        assert(y.skip(2) =~= kids_row(b.skip(1)));
        lemma_kids_row(a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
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
