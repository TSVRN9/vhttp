//! How a database lies in the ordered map: `stores(m, db)`. One entry for each table, its schema; one for each row, under the
//! table's name and the row's primary key. Keys are order-preserving, so a table's rows lie together, in primary-key order.
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::codec::*;
#[cfg(verus_only)]
use crate::map::*;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::slots::*;
#[cfg(verus_only)]
use crate::uniq::*;
#[cfg(verus_only)]
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// What every key starts with. `kind` is false for a schema and true for a row.
pub open spec fn head(kind: bool, n: Name) -> Bytes {
    enc_vals(seq![Val::Bool(kind), Val::Text(n)])
}

pub open spec fn cat_key(n: Name) -> Bytes {
    head(false, n)
}

pub open spec fn row_key(n: Name, k: SRow) -> Bytes {
    head(true, n) + enc_vals(k)
}

pub open spec fn ty_code(t: Ty) -> i64 {
    match t {
        Ty::Bool => 0,
        Ty::Int => 1,
        Ty::Text => 2,
    }
}

/// The type of a column, 10 more if it has a DEFAULT, and 20 more if it is NOT NULL as well.
pub open spec fn col_code(c: SCol) -> i64 {
    match c.default {
        Val::Null => ty_code(c.ty),
        _ => if c.not_null {
            (20 + ty_code(c.ty)) as i64
        } else {
            (10 + ty_code(c.ty)) as i64
        },
    }
}

/// The DEFAULT if there is one, else whether the column is NOT NULL: so a schema without DEFAULT has the bytes that it had before
/// there was any, and the row has three values for a column.
pub open spec fn col_rest(c: SCol) -> SVal {
    match c.default {
        Val::Null => Val::Bool(c.not_null),
        d => d,
    }
}

/// The first values of a schema's row: the number of columns; the name, `col_code` and `col_rest` of each; the length of the primary
/// key; its column numbers.
pub open spec fn schema_val(sc: SSchema, i: int) -> SVal {
    let n = sc.cols.len();
    if i == 0 {
        Val::Int(n as i64)
    } else if i <= 3 * n {
        let c = sc.cols[(i - 1) / 3];
        if (i - 1) % 3 == 0 {
            Val::Text(c.name)
        } else if (i - 1) % 3 == 1 {
            Val::Int(col_code(c))
        } else {
            col_rest(c)
        }
    } else if i == 3 * n + 1 {
        Val::Int(sc.pk.len() as i64)
    } else {
        Val::Int(sc.pk[i - 2 - 3 * n] as i64)
    }
}

pub open spec fn schema_fix(sc: SSchema) -> SRow {
    Seq::new(2 + 3 * sc.cols.len() + sc.pk.len(), |i: int| schema_val(sc, i))
}

/// How many columns an index has; below zero, by one more, for a UNIQUE one.
pub open spec fn index_len(x: SIndex) -> int {
    if x.uniq {
        -1 - x.cols.len()
    } else {
        x.cols.len() as int
    }
}

/// An index in a schema's row: its name, how many columns, and their numbers.
pub open spec fn index_row(x: SIndex) -> SRow {
    seq![Val::Text(x.name), Val::Int(index_len(x) as i64)] + x.cols.map_values(|c: usize| Val::<Seq<u8>>::Int(c as i64))
}

pub open spec fn idx_row(idx: Seq<SIndex>) -> SRow
    decreases idx.len(),
{
    if idx.len() == 0 {
        Seq::empty()
    } else {
        index_row(idx[0]) + idx_row(idx.skip(1))
    }
}

pub open spec fn op_code(o: BinOp) -> int {
    match o {
        BinOp::Or => 0,
        BinOp::And => 1,
        BinOp::Eq => 2,
        BinOp::Ne => 3,
        BinOp::Lt => 4,
        BinOp::Le => 5,
        BinOp::Gt => 6,
        BinOp::Ge => 7,
        BinOp::Like => 8,
        BinOp::Add => 9,
        BinOp::Sub => 10,
        BinOp::Mul => 11,
        BinOp::Div => 12,
        BinOp::Rem => 13,
        BinOp::Comma => 14,
        BinOp::Then => 15,
        BinOp::When => 16,
        BinOp::Else => 17,
        BinOp::Cat => 18,
        BinOp::As => 19,
    }
}

pub open spec fn fun_code(f: Fun) -> int {
    match f {
        Fun::Abs => 0,
        Fun::Length => 1,
        Fun::Lower => 2,
        Fun::Upper => 3,
        Fun::Trim => 4,
        Fun::Ltrim => 5,
        Fun::Rtrim => 6,
        Fun::ToText => 7,
        Fun::ToInt => 8,
        Fun::ToBool => 9,
    }
}

pub open spec fn fun3_code(f: Fun3) -> int {
    match f {
        Fun3::Substr => 0,
        Fun3::Replace => 1,
        Fun3::NullIf => 2,
    }
}

/// What an expression in a schema's row starts with.
pub open spec fn expr_code(e: SRExpr) -> int {
    match e {
        RExpr::Lit(_) => 0,
        RExpr::Col(_) => 1,
        RExpr::Not(_) => 2,
        RExpr::Neg(_) => 3,
        RExpr::IsNull(_) => 4,
        RExpr::If(_, _, _) => 5,
        RExpr::Coalesce(_, _) => 6,
        RExpr::Among(_, _) => 7,  // in no schema
        RExpr::Fun(f, _) => 10 + fun_code(f),
        RExpr::Bin(o, _, _) => 20 + op_code(o),
        RExpr::Fun3(f, _, _, _) => 50 + fun3_code(f),
    }
}

/// An expression in a schema's row: its code, then its value, its column, or its parts.
pub open spec fn expr_row(e: SRExpr) -> SRow
    decreases e,
{
    seq![Val::Int(expr_code(e) as i64)] + match e {
        RExpr::Lit(v) => seq![v],
        RExpr::Col(i) => seq![Val::Int(i as i64)],
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => expr_row(*x),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => expr_row(*l) + expr_row(*r),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => expr_row(*c) + (expr_row(*l) + expr_row(*r)),
    }
}

/// The CHECKs in a schema's row. Each starts with a Boolean, where an index has its name.
pub open spec fn checks_row(cs: Seq<SRExpr>) -> SRow
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        (seq![Val::Bool(true)] + expr_row(cs[0])) + checks_row(cs.skip(1))
    }
}

/// What it does on DELETE. NO ACTION is not written, as before there was another.
pub open spec fn act_row(a: FkAct) -> SRow {
    match a {
        FkAct::Keep => Seq::empty(),
        FkAct::Cascade => seq![Val::Int(1)],
        FkAct::SetNull => seq![Val::Int(2)],
    }
}

pub open spec fn link_row(l: SLink) -> SRow {
    (seq![Val::Bool(false), Val::Text(l.table), Val::Int(l.cols.len() as i64)] + l.cols.map_values(|c: usize| Val::<Seq<u8>>::Int(c as i64)))
        + act_row(l.act)
}

pub open spec fn links_row(ls: Seq<SLink>) -> SRow
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        link_row(ls[0]) + links_row(ls.skip(1))
    }
}

/// Each name after a NULL, so that they are not taken for more of what comes before.
pub open spec fn kids_row(ks: Seq<Name>) -> SRow
    decreases ks.len(),
{
    if ks.len() == 0 {
        Seq::empty()
    } else {
        seq![Val::Null, Val::Text(ks[0])] + kids_row(ks.skip(1))
    }
}

/// The value that a part begins with says which one it is: a name an index, TRUE a CHECK, FALSE a foreign key, NULL a table that has one to
/// this. So a schema without them has the row that it had before there were any.
pub open spec fn schema_row(sc: SSchema) -> SRow {
    schema_fix(sc) + (idx_row(sc.idx) + (checks_row(sc.checks) + (links_row(sc.links) + kids_row(sc.kids))))
}

pub open spec fn has_entry(m: Map<Bytes, Bytes>, k: Bytes, v: Bytes) -> bool {
    m.dom().contains(k) && m[k] == v
}

pub open spec fn row_at(db: SDb, n: Name, i: int) -> bool {
    db.dom().contains(n) && 0 <= i < db[n].rows.len()
}

pub open spec fn key_at(db: SDb, n: Name, i: int) -> Bytes {
    row_key(n, key_of(db[n].schema, db[n].rows[i]))
}

pub open spec fn known_key(db: SDb, b: Bytes) -> bool {
    ||| exists|n: Name| #[trigger] db.dom().contains(n) && b == cat_key(n)
    ||| exists|n: Name, i: int| #[trigger] row_at(db, n, i) && b == key_at(db, n, i)
}

/// `m` holds the schemas and rows of `db`, and nothing else.
pub open spec fn stores_rows(m: Map<Bytes, Bytes>, db: SDb) -> bool {
    &&& db_wf(db)
    &&& forall|n: Name| #[trigger] db.dom().contains(n) ==> has_entry(m, cat_key(n), enc_vals(schema_row(db[n].schema)))
    &&& forall|n: Name, i: int| #[trigger] row_at(db, n, i) ==> has_entry(m, key_at(db, n, i), enc_vals(db[n].rows[i]))
    &&& forall|b: Bytes| #[trigger] m.dom().contains(b) ==> known_key(db, b)
}

/// What the keys of the index `x` of table `n` start with. NULL as the kind keeps them before every other key.
pub open spec fn ix_head(n: Name, x: Name) -> Bytes {
    enc_vals(seq![Val::Null, Val::Text(n), Val::Text(x)])
}

/// What an index entry says of the row `r`: the indexed columns, then the primary key.
pub open spec fn ix_vals(sc: SSchema, x: SIndex, r: SRow) -> SRow {
    x.cols.map_values(|c: usize| r[c as int]) + key_of(sc, r)
}

pub open spec fn ix_key(n: Name, sc: SSchema, x: SIndex, r: SRow) -> Bytes {
    ix_head(n, x.name) + enc_vals(ix_vals(sc, x, r))
}

/// What is hashed of an entry too long for a key. In a UNIQUE index the indexed columns only, so that a row with the same ones is
/// found under one key.
pub open spec fn ix_by(sc: SSchema, x: SIndex, r: SRow) -> Bytes {
    enc_vals(
        if x.uniq && !has_null(ix_cols(x, r)) {
            ix_cols(x, r)
        } else {
            ix_vals(sc, x, r)
        },
    )
}

/// Where the entry `ix_key(n, sc, x, r)` is: under itself, or cut short (`slots`).
pub open spec fn ix_spot(n: Name, sc: SSchema, x: SIndex, r: SRow) -> Spot {
    spot(ix_head(n, x.name), enc_vals(ix_vals(sc, x, r)), ix_by(sc, x, r))
}

/// `x` is an index of table `n`, and `r` a row.
pub open spec fn ix_of(db: SDb, n: Name, x: SIndex, r: SRow) -> bool {
    db.dom().contains(n) && db[n].schema.idx.contains(x) && db[n].rows.contains(r)
}

pub open spec fn ix_known(db: SDb, s: Spot) -> bool {
    exists|n: Name, x: SIndex, r: SRow| #[trigger] ix_of(db, n, x, r) && s == ix_spot(n, db[n].schema, x, r)
}

pub open spec fn known_spots(db: SDb) -> spec_fn(Spot) -> bool {
    |s: Spot| ix_known(db, s)
}

/// `m` holds one entry for each index of a table and each row of it, and nothing else.
pub open spec fn stores_idx(m: Map<Bytes, Bytes>, db: SDb) -> bool {
    holds_spots(m, known_spots(db))
}

/// The entries whose key starts with the byte `t`: with 2, schemas and rows; with 1, indexes.
pub open spec fn part(m: Map<Bytes, Bytes>, t: u8) -> Map<Bytes, Bytes> {
    Map::new(m.dom().filter(|b: Bytes| b.len() > 0 && b[0] == t), |b: Bytes| m[b])
}

/// The map `m` holds the database `db`, and nothing else.
#[verifier::opaque]
pub open spec fn stores(m: Map<Bytes, Bytes>, db: SDb) -> bool {
    &&& stores_rows(part(m, 2), db)
    &&& stores_idx(part(m, 1), db)
    &&& forall|b: Bytes| #[trigger] m.dom().contains(b) ==> b.len() > 0 && (b[0] == 2 || b[0] == 1)
}

/// The empty map is the empty database.
pub proof fn lemma_stores_empty()
    ensures
        stores(Map::empty(), Map::empty()),
{
    reveal(db_wf);
    reveal(stores);
    let e = Map::<Bytes, Bytes>::empty();
    let e2: SDb = Map::empty();
    assert(part(e, 2) =~= e);
    assert(part(e, 1) =~= e);
    assert forall|b: Bytes, t: Bytes| !(#[trigger] known_spots(e2)((b, t))) by {
    }
}

// ---- keys ----

/// Different heads: every key under one comes before every key under the other.
pub proof fn lemma_heads(a: bool, x: Name, b: bool, y: Name)
    requires
        a != b || x != y,
    ensures
        (forall|s: Bytes, t: Bytes| #![trigger head(a, x) + s, head(b, y) + t] bytes_lt(head(a, x) + s, head(b, y) + t)) || (forall|
            s: Bytes,
            t: Bytes,
        |
            #![trigger head(a, x) + s, head(b, y) + t]
            bytes_lt(head(b, y) + t, head(a, x) + s)),
{
    lemma_head(a, x);
    lemma_head(b, y);
    let (va, vb) = (Val::<Bytes>::Bool(a), Val::<Bytes>::Bool(b));
    let (vx, vy) = (Val::<Bytes>::Text(x), Val::<Bytes>::Text(y));
    lemma_val_eq(vx, vy);
    lemma_val_flip(vx, vy);
    let less = if a != b {
        b
    } else {
        val_cmp(vx, vy) == Ordering::Less
    };
    assert forall|s: Bytes, t: Bytes| #![trigger head(a, x) + s, head(b, y) + t] if less {
        bytes_lt(head(a, x) + s, head(b, y) + t)
    } else {
        bytes_lt(head(b, y) + t, head(a, x) + s)
    } by {
        let (ex, ey) = (enc_val(vx), enc_val(vy));
        assert(head(a, x) + s =~= enc_val(va) + (ex + s));
        assert(head(b, y) + t =~= enc_val(vb) + (ey + t));
        if a != b {
            if b {
                lemma_enc_val_order(va, vb, ex + s, ey + t);
            } else {
                lemma_enc_val_order(vb, va, ey + t, ex + s);
            }
        } else {
            lemma_prefix(enc_val(va), ex + s, ey + t);
            lemma_prefix(enc_val(va), ey + t, ex + s);
            if less {
                lemma_enc_val_order(vx, vy, s, t);
            } else {
                lemma_enc_val_order(vy, vx, t, s);
            }
        }
    }
}

pub proof fn lemma_head(k: bool, n: Name)
    ensures
        head(k, n) == enc_val(Val::Bool(k)) + enc_val(Val::Text(n)),
{
    let s = seq![Val::Bool(k), Val::Text(n)];
    assert(s.skip(1) =~= seq![Val::Text(n)]);
    assert(s.skip(1).skip(1) =~= Seq::<SVal>::empty());
    reveal_with_fuel(enc_vals, 3);
    assert(head(k, n) =~= enc_val(Val::Bool(k)) + enc_val(Val::Text(n)));
}

/// A key belongs to one head only.
pub proof fn lemma_head_of(a: bool, x: Name, s: Bytes, b: bool, y: Name, t: Bytes)
    requires
        head(a, x) + s == head(b, y) + t,
    ensures
        a == b,
        x == y,
{
    if a != b || x != y {
        lemma_heads(a, x, b, y);
        lemma_bytes_eq(head(a, x) + s, head(a, x) + s);
    }
}

pub proof fn lemma_cat_key(n: Name)
    ensures
        cat_key(n) == head(false, n) + Seq::<u8>::empty(),
{
    assert(head(false, n) + Seq::<u8>::empty() =~= head(false, n));
}

pub proof fn lemma_row_key_cmp(n: Name, a: SRow, b: SRow)
    ensures
        bytes_cmp(row_key(n, a), row_key(n, b)) == row_cmp(a, b),
        row_key(n, a) == row_key(n, b) <==> a == b,
{
    lemma_prefix(head(true, n), enc_vals(a), enc_vals(b));
    lemma_enc_cmp(a, b);
    lemma_bytes_eq(row_key(n, a), row_key(n, b));
    lemma_row_eq(a, b);
}

/// `k` with a zero byte is the least string after `k`.
pub proof fn lemma_next_key(k: Bytes, j: Bytes)
    ensures
        bytes_cmp(k + seq![0u8], j) != Ordering::Greater <==> bytes_lt(k, j),
    decreases k.len(),
{
    let z = k + seq![0u8];
    if k.len() == 0 {
        assert(z.skip(1) =~= Seq::<u8>::empty());
        reveal_with_fuel(bytes_cmp, 2);
    } else if j.len() > 0 {
        assert(z.skip(1) =~= k.skip(1) + seq![0u8]);
        lemma_next_key(k.skip(1), j.skip(1));
    }
}

/// `db` and `m` determine each other.
pub proof fn lemma_rows_map(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb)
    requires
        stores_rows(m, db),
        stores_rows(w, db),
    ensures
        m == w,
{
    assert forall|b: Bytes| m.dom().contains(b) implies #[trigger] w.dom().contains(b) && m[b] == w[b] by {
        assert(known_key(db, b));
    }
    assert forall|b: Bytes| w.dom().contains(b) implies #[trigger] m.dom().contains(b) by {
        assert(known_key(db, b));
    }
    assert(m =~= w);
}

// ---- changing one row ----

pub proof fn lemma_insert_key(sc: SSchema, s: Seq<SRow>, r: SRow) -> (i: int)
    requires
        sorted_rows(sc, s),
        !has_key(sc, s, key_of(sc, r)),
    ensures
        0 <= i <= s.len(),
        insert_key(sc, s, r) == s.insert(i, r),
        sorted_rows(sc, insert_key(sc, s, r)),
    decreases s.len(),
{
    let k = key_of(sc, r);
    if s.len() == 0 {
        assert(s.insert(0, r) =~= seq![r]);
        0
    } else {
        let (d, l) = (s.drop_last(), s.last());
        let kl = key_of(sc, l);
        assert(s[s.len() - 1] == l);
        lemma_row_eq(kl, k);
        lemma_row_flip(kl, k);
        if row_lt(kl, k) {
            let t = s.push(r);
            assert(s.insert(s.len() as int, r) =~= t);
            assert forall|i: int, j: int| 0 <= i < j < t.len() implies row_lt(key_of(sc, #[trigger] t[i]), key_of(sc, #[trigger] t[j])) by {
                if j == s.len() && i < s.len() - 1 {
                    assert(row_lt(key_of(sc, s[i]), kl));
                    lemma_row_trans(key_of(sc, s[i]), kl, k);
                }
            }
            s.len() as int
        } else {
            assert(row_lt(k, kl));
            assert(!has_key(sc, d, k)) by {
                if has_key(sc, d, k) {
                    let i = choose|i: int| 0 <= i < d.len() && key_of(sc, #[trigger] d[i]) == k;
                    assert(s[i] == d[i]);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < d.len() implies row_lt(key_of(sc, #[trigger] d[i]), key_of(sc, #[trigger] d[j])) by {
                assert(d[i] == s[i] && d[j] == s[j]);
            }
            let p = lemma_insert_key(sc, d, r);
            let u = insert_key(sc, d, r);
            let t = u.push(l);
            assert(t =~= s.insert(p, r));
            assert forall|i: int, j: int| 0 <= i < j < t.len() implies row_lt(key_of(sc, #[trigger] t[i]), key_of(sc, #[trigger] t[j])) by {
                if j == u.len() {
                    if i < p {
                        assert(t[i] == s[i]);
                    } else if i > p {
                        assert(t[i] == s[i - 1]);
                    }
                } else {
                    assert(t[i] == u[i] && t[j] == u[j]);
                }
            }
            p
        }
    }
}

pub proof fn lemma_with_rows(db: SDb, n: Name, rows: Seq<SRow>)
    requires
        db_wf(db),
        db.dom().contains(n),
        table_wf(STable { schema: db[n].schema, rows }),
    ensures
        db_wf(with_rows(db, n, rows)),
{
    reveal(db_wf);
    let d2 = with_rows(db, n, rows);
    assert forall|x: Name| #[trigger] d2.dom().contains(x) implies table_wf(d2[x]) && x.len() <= MAX_NAME by {
        if x != n {
            assert(db.dom().contains(x));
        }
    }
}

pub proof fn lemma_insert_ok(t: STable, r: SRow)
    requires
        table_wf(t),
        row_ok(t.schema, r),
        !taken(t.schema, t.rows, r),
    ensures
        table_wf(STable { schema: t.schema, rows: insert_key(t.schema, t.rows, r) }),
{
    let s = t.rows;
    let p = lemma_insert_key(t.schema, s, r);
    let u = s.insert(p, r);
    assert forall|i: int| 0 <= i < u.len() implies row_ok(t.schema, #[trigger] u[i]) by {
        if i < p {
            assert(u[i] == s[i]);
        } else if i > p {
            assert(u[i] == s[i - 1]);
        }
    }
    lemma_uniq_insert(t.schema, s, p, r);
}

#[verifier::spinoff_prover]
proof fn lemma_put_known(db: SDb, n: Name, r: SRow, p: int, b: Bytes)
    requires
        db.dom().contains(n),
        0 <= p <= db[n].rows.len(),
        b == row_key(n, key_of(db[n].schema, r)) || known_key(db, b),
    ensures
        known_key(with_rows(db, n, db[n].rows.insert(p, r)), b),
{
    let sc = db[n].schema;
    let s = db[n].rows;
    let key = row_key(n, key_of(sc, r));
    let t = s.insert(p, r);
    let d2 = with_rows(db, n, t);
    if b == key {
        assert(row_at(d2, n, p) && b == key_at(d2, n, p));
    } else {
        if exists|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x) {
            let x = choose|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x);
            assert(d2.dom().contains(x));
        } else {
            let (x, i) = choose|x: Name, i: int| #[trigger] row_at(db, x, i) && b == key_at(db, x, i);
            if x == n {
                let j = if i < p {
                    i
                } else {
                    i + 1
                };
                assert(t[j] == s[i]);
                assert(row_at(d2, n, j) && b == key_at(d2, n, j));
            } else {
                assert(row_at(d2, x, i) && b == key_at(d2, x, i));
            }
        }
    }
}

/// `m` with the row `r` holds `db` with the row `r`.
#[verifier::spinoff_prover]
pub proof fn lemma_put_row(m: Map<Bytes, Bytes>, db: SDb, n: Name, r: SRow)
    requires
        stores_rows(m, db),
        db.dom().contains(n),
        row_ok(db[n].schema, r),
        !taken(db[n].schema, db[n].rows, r),
    ensures
        stores_rows(
            m.insert(row_key(n, key_of(db[n].schema, r)), enc_vals(r)),
            with_rows(db, n, insert_key(db[n].schema, db[n].rows, r)),
        ),
{
    hide(schema_wf);
    hide(schema_row);
    hide(known_key);
    reveal(db_wf);
    let sc = db[n].schema;
    let s = db[n].rows;
    let k = key_of(sc, r);
    let key = row_key(n, k);
    assert(table_wf(db[n]));
    let p = lemma_insert_key(sc, s, r);
    let t = s.insert(p, r);
    let d2 = with_rows(db, n, t);
    let m2 = m.insert(key, enc_vals(r));
    lemma_insert_ok(db[n], r);
    lemma_with_rows(db, n, t);
    assert forall|x: Name| #[trigger] d2.dom().contains(x) implies has_entry(m2, cat_key(x), enc_vals(schema_row(d2[x].schema))) by {
        assert(db.dom().contains(x));
        lemma_cat_key(x);
        if cat_key(x) == key {
            lemma_head_of(false, x, Seq::empty(), true, n, enc_vals(k));
        }
    }
    assert forall|x: Name, i: int| #[trigger] row_at(d2, x, i) implies has_entry(m2, key_at(d2, x, i), enc_vals(d2[x].rows[i])) by {
        if x != n {
            assert(row_at(db, x, i));
            if key_at(db, x, i) == key {
                lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), true, n, enc_vals(k));
            }
        } else if i != p {
            let j = if i < p {
                i
            } else {
                i - 1
            };
            assert(t[i] == s[j]);
            assert(row_at(db, n, j));
            lemma_row_key_cmp(n, key_of(sc, s[j]), k);
        }
    }
    assert forall|b: Bytes| #[trigger] m2.dom().contains(b) implies known_key(d2, b) by {
        if b != key {
            assert(m.dom().contains(b));
        }
        lemma_put_known(db, n, r, p, b);
    }
}

/// A key of the database with `r` that is not `r`'s own is one of the database without it.
proof fn lemma_del_known(db: SDb, n: Name, r: SRow, b: Bytes)
    requires
        db_wf(db),
        db.dom().contains(n),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, r)),
        known_key(with_rows(db, n, insert_key(db[n].schema, db[n].rows, r)), b),
        b != row_key(n, key_of(db[n].schema, r)),
    ensures
        known_key(db, b),
{
    hide(schema_wf);
    reveal(db_wf);
    let sc = db[n].schema;
    let s = db[n].rows;
    assert(table_wf(db[n]));
    let p = lemma_insert_key(sc, s, r);
    let t = s.insert(p, r);
    let d2 = with_rows(db, n, t);
    if exists|x: Name| #[trigger] d2.dom().contains(x) && b == cat_key(x) {
        let x = choose|x: Name| #[trigger] d2.dom().contains(x) && b == cat_key(x);
        assert(db.dom().contains(x));
    } else {
        let (x, i) = choose|x: Name, i: int| #[trigger] row_at(d2, x, i) && b == key_at(d2, x, i);
        if x == n {
            assert(i != p);
            let j = if i < p {
                i
            } else {
                i - 1
            };
            assert(t[i] == s[j]);
            assert(row_at(db, n, j) && b == key_at(db, n, j));
        } else {
            assert(row_at(db, x, i) && b == key_at(db, x, i));
        }
    }
}

/// The opposite: `db` is what `m` without `r`'s key holds, when `m` holds `db` with `r`.
pub proof fn lemma_del_row(m: Map<Bytes, Bytes>, db: SDb, n: Name, r: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, r)),
        stores_rows(m, with_rows(db, n, insert_key(db[n].schema, db[n].rows, r))),
    ensures
        stores_rows(m.remove(row_key(n, key_of(db[n].schema, r))), db),
{
    hide(schema_wf);
    hide(known_key);
    reveal(db_wf);
    let sc = db[n].schema;
    let s = db[n].rows;
    let k = key_of(sc, r);
    let key = row_key(n, k);
    assert(table_wf(db[n]));
    let p = lemma_insert_key(sc, s, r);
    let t = s.insert(p, r);
    let d2 = with_rows(db, n, t);
    let m2 = m.remove(key);
    assert forall|x: Name| #[trigger] db.dom().contains(x) implies has_entry(m2, cat_key(x), enc_vals(schema_row(db[x].schema))) by {
        assert(d2.dom().contains(x));
        lemma_cat_key(x);
        if cat_key(x) == key {
            lemma_head_of(false, x, Seq::empty(), true, n, enc_vals(k));
        }
    }
    assert forall|x: Name, i: int| #[trigger] row_at(db, x, i) implies has_entry(m2, key_at(db, x, i), enc_vals(db[x].rows[i])) by {
        if x != n {
            assert(row_at(d2, x, i));
            if key_at(db, x, i) == key {
                lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), true, n, enc_vals(k));
            }
        } else {
            let j = if i < p {
                i
            } else {
                i + 1
            };
            assert(t[j] == s[i]);
            assert(row_at(d2, n, j));
            lemma_row_key_cmp(n, key_of(sc, s[i]), k);
        }
    }
    assert forall|b: Bytes| #[trigger] m2.dom().contains(b) implies known_key(db, b) by {
        assert(m.dom().contains(b) && known_key(d2, b));
        lemma_del_known(db, n, r, b);
    }
}

// ---- changing the catalog ----

#[verifier::spinoff_prover]
pub proof fn lemma_put_table(m: Map<Bytes, Bytes>, db: SDb, n: Name, sc: SSchema)
    requires
        stores_rows(m, db),
        !db.dom().contains(n),
        schema_wf(sc),
        n.len() <= MAX_NAME,
    ensures
        stores_rows(m.insert(cat_key(n), enc_vals(schema_row(sc))), db.insert(n, STable { schema: sc, rows: Seq::empty() })),
{
    hide(schema_wf);
    hide(schema_row);
    let d2 = db.insert(n, STable { schema: sc, rows: Seq::empty() });
    let m2 = m.insert(cat_key(n), enc_vals(schema_row(sc)));
    assert(db_wf(d2)) by {
        reveal(db_wf);
        assert forall|x: Name| #[trigger] d2.dom().contains(x) implies table_wf(d2[x]) && x.len() <= MAX_NAME by {
            if x != n {
                assert(db.dom().contains(x));
            }
        }
    }
    lemma_cat_key(n);
    assert forall|x: Name| #[trigger] d2.dom().contains(x) implies has_entry(m2, cat_key(x), enc_vals(schema_row(d2[x].schema))) by {
        if x != n {
            assert(db.dom().contains(x));
            lemma_cat_key(x);
            if cat_key(x) == cat_key(n) {
                lemma_head_of(false, x, Seq::empty(), false, n, Seq::empty());
            }
        }
    }
    assert forall|x: Name, i: int| #[trigger] row_at(d2, x, i) implies has_entry(m2, key_at(d2, x, i), enc_vals(d2[x].rows[i])) by {
        assert(row_at(db, x, i));
        if key_at(db, x, i) == cat_key(n) {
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
                assert(row_at(d2, x, i) && b == key_at(d2, x, i));
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_del_table(m: Map<Bytes, Bytes>, db: SDb, n: Name)
    requires
        stores_rows(m, db),
        db.dom().contains(n),
        db[n].rows.len() == 0,
    ensures
        stores_rows(m.remove(cat_key(n)), db.remove(n)),
{
    reveal(db_wf);
    let d2 = db.remove(n);
    let m2 = m.remove(cat_key(n));
    lemma_cat_key(n);
    assert forall|x: Name| #[trigger] d2.dom().contains(x) implies has_entry(m2, cat_key(x), enc_vals(schema_row(d2[x].schema))) by {
        assert(db.dom().contains(x));
        lemma_cat_key(x);
        if cat_key(x) == cat_key(n) {
            lemma_head_of(false, x, Seq::empty(), false, n, Seq::empty());
        }
    }
    assert forall|x: Name, i: int| #[trigger] row_at(d2, x, i) implies has_entry(m2, key_at(d2, x, i), enc_vals(d2[x].rows[i])) by {
        assert(row_at(db, x, i));
        if key_at(db, x, i) == cat_key(n) {
            lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), false, n, Seq::empty());
        }
    }
    assert forall|b: Bytes| #[trigger] m2.dom().contains(b) implies known_key(d2, b) by {
        assert(m.dom().contains(b) && known_key(db, b));
        if exists|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x) {
            let x = choose|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x);
            assert(d2.dom().contains(x));
        } else {
            let (x, i) = choose|x: Name, i: int| #[trigger] row_at(db, x, i) && b == key_at(db, x, i);
            assert(row_at(d2, x, i) && b == key_at(d2, x, i));
        }
    }
}

} // verus!
