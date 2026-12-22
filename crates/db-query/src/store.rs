//! Reading and writing schemas and rows in an `OrderedMap` that `stores` a database.
use crate::ast::*;
use crate::codec::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::lex::same;
use crate::map::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The map is usable and holds `db`.
pub open spec fn ready<M: OrderedMap>(m: M, db: SDb) -> bool {
    m.inv() && !m.failed() && stores(m.view(), db)
}

/// The map has failed; its transaction can only be aborted.
pub open spec fn broken<M: OrderedMap>(m: M) -> bool {
    m.inv() && m.failed()
}

// ---- schemas ----

fn ty_code_exec(t: Ty) -> (r: i64)
    ensures
        r == ty_code(t),
{
    match t {
        Ty::Bool => 0,
        Ty::Int => 1,
        Ty::Text => 2,
    }
}

fn encode_schema(sc: &Schema) -> (r: Vec<u8>)
    requires
        schema_wf(sc@),
    ensures
        r@ == enc_vals(schema_row(sc@)),
{
    let n = sc.cols.len();
    let mut v: Vec<Value> = Vec::new();
    v.push(Val::Int(n as i64));
    let mut j = 0;
    while j < n
        invariant
            j <= n <= MAX_COLS,
            n == sc.cols@.len(),
            v@.len() == 1 + 3 * j,
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i]@ == schema_val(sc@, i),
        decreases n - j,
    {
        let c = &sc.cols[j];
        assert(sc@.cols[j as int] == c@);
        v.push(Val::Text(copy_bytes(c.name.as_slice())));
        v.push(Val::Int(ty_code_exec(c.ty)));
        v.push(Val::Bool(c.not_null));
        j += 1;
    }
    let mut j = 0;
    while j < sc.pk.len()
        invariant
            j <= sc.pk@.len(),
            n == sc.cols@.len(),
            v@.len() == 1 + 3 * n + j,
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i]@ == schema_val(sc@, i),
            schema_wf(sc@),
        decreases sc.pk@.len() - j,
    {
        assert(sc@.pk[j as int] < sc@.cols.len());
        v.push(Val::Int(sc.pk[j] as i64));
        j += 1;
    }
    assert(vals(v@) =~= schema_row(sc@));
    encode(&v)
}

fn decode_schema(b: &[u8], Ghost(sc): Ghost<SSchema>) -> (r: Schema)
    requires
        schema_wf(sc),
        b@ == enc_vals(schema_row(sc)),
    ensures
        r@ == sc,
{
    let v = decode(b, Ghost(schema_row(sc)));
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies #[trigger] v@[i]@ == schema_val(sc, i) by {
            assert(vals(v@)[i] == schema_row(sc)[i]);
        }
        assert(v@[0]@ == schema_val(sc, 0));
    }
    let n = match &v[0] {
        Val::Int(n) => *n as usize,
        _ => 0,
    };
    let mut cols: Vec<Col> = Vec::new();
    let mut j = 0;
    while j < n
        invariant
            j <= n <= MAX_COLS,
            n == sc.cols.len(),
            v@.len() >= 1 + 3 * n,
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i]@ == schema_val(sc, i),
            cols@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] cols@[i]@ == sc.cols[i],
        decreases n - j,
    {
        assert(v@[1 + 3 * j]@ == schema_val(sc, 1 + 3 * j));
        assert(v@[2 + 3 * j]@ == schema_val(sc, 2 + 3 * j));
        assert(v@[3 + 3 * j]@ == schema_val(sc, 3 + 3 * j));
        let name = match &v[1 + 3 * j] {
            Val::Text(t) => copy_bytes(t.as_slice()),
            _ => Vec::new(),
        };
        let ty = match &v[2 + 3 * j] {
            Val::Int(0) => Ty::Bool,
            Val::Int(1) => Ty::Int,
            _ => Ty::Text,
        };
        let not_null = match &v[3 + 3 * j] {
            Val::Bool(b) => *b,
            _ => false,
        };
        cols.push(Col { name, ty, not_null });
        j += 1;
    }
    let mut pk: Vec<usize> = Vec::new();
    let mut i = 1 + 3 * n;
    while i < v.len()
        invariant
            schema_wf(sc),
            n == sc.cols.len(),
            1 + 3 * n <= i <= v@.len(),
            v@.len() == 1 + 3 * n + sc.pk.len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i]@ == schema_val(sc, i),
            pk@.len() == i - 1 - 3 * n,
            forall|j: int| 0 <= j < pk@.len() ==> pk@[j] == sc.pk[j],
        decreases v@.len() - i,
    {
        assert(v@[i as int]@ == schema_val(sc, i as int));
        assert(sc.pk[i - 1 - 3 * n] < sc.cols.len());
        pk.push(
            match &v[i] {
                Val::Int(p) => *p as usize,
                _ => 0,
            },
        );
        i += 1;
    }
    assert(colsv(cols@) =~= sc.cols);
    assert(pk@ =~= sc.pk);
    Schema { cols, pk }
}

pub fn head_exec(kind: bool, n: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == head(kind, n@),
{
    let mut out: Vec<u8> = Vec::new();
    push_val(&mut out, &Val::Bool(kind));
    push_val(&mut out, &Val::Text(copy_bytes(n.as_slice())));
    proof {
        lemma_head(kind, n@);
        assert(out@ =~= enc_val(Val::Bool(kind)) + enc_val(Val::Text(n@)));
    }
    out
}

/// The schema of table `name`, if there is one.
pub fn load_schema<M: OrderedMap>(m: &mut M, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<Option<Schema>, M::Error>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && match o {
                Some(sc) => db.dom().contains(name@) && db[name@].schema == sc@ && schema_wf(sc@),
                None => !db.dom().contains(name@),
            },
            Err(_) => broken(*final(m)),
        },
{
    let key = head_exec(false, name);
    match m.get(key.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if db.dom().contains(name@) {
                    assert(has_entry(m.view(), cat_key(name@), enc_vals(schema_row(db[name@].schema))));
                }
            }
            Ok(None)
        },
        Ok(Some(b)) => {
            proof {
                assert(known_key(db, key@));
                lemma_cat_key(name@);
                if exists|x: Name| #[trigger] db.dom().contains(x) && key@ == cat_key(x) {
                    let x = choose|x: Name| #[trigger] db.dom().contains(x) && key@ == cat_key(x);
                    lemma_cat_key(x);
                    lemma_head_of(false, x, Seq::empty(), false, name@, Seq::empty());
                } else {
                    let (x, i) = choose|x: Name, i: int| #[trigger] row_at(db, x, i) && key@ == key_at(db, x, i);
                    lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), false, name@, Seq::empty());
                }
                assert(table_wf(db[name@]));
            }
            Ok(Some(decode_schema(b.as_slice(), Ghost(db[name@].schema))))
        },
    }
}

/// Adds an empty table.
pub fn create_table<M: OrderedMap>(m: &mut M, name: &Vec<u8>, sc: &Schema, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        !db.dom().contains(name@),
        schema_wf(sc@),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), db.insert(name@, STable { schema: sc@, rows: Seq::empty() })),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_put_table(m.view(), db, name@, sc@);
    }
    let key = head_exec(false, name);
    let val = encode_schema(sc);
    m.put(key.as_slice(), val.as_slice())
}

/// Removes an empty table.
pub fn drop_table<M: OrderedMap>(m: &mut M, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(name@),
        db[name@].rows.len() == 0,
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), db.remove(name@)),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_del_table(m.view(), db, name@);
    }
    let key = head_exec(false, name);
    m.delete(key.as_slice())
}

// ---- rows ----

fn check_val_exec(c: &Col, v: &Value) -> (r: Result<(), SqlErr>)
    ensures
        r == check_val(c@, v@),
{
    match crate::eval::ty_of_exec(v) {
        None => if c.not_null {
            Err(SqlErr::NotNull)
        } else {
            Ok(())
        },
        Some(t) => if t == c.ty {
            Ok(())
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

proof fn lemma_check_row_err(cols: Seq<SCol>, r: SRow, i: int)
    requires
        0 < i <= cols.len(),
        check_row(cols.take(i), r) is Err,
    ensures
        check_row(cols, r) == check_row(cols.take(i), r),
    decreases cols.len(),
{
    if i == cols.len() {
        assert(cols.take(i) =~= cols);
    } else {
        assert(cols.drop_last().take(i) =~= cols.take(i));
        lemma_check_row_err(cols.drop_last(), r, i);
    }
}

pub fn check_row_exec(cols: &Vec<Col>, r: &Row) -> (x: Result<(), SqlErr>)
    requires
        r@.len() == cols@.len(),
    ensures
        x == check_row(colsv(cols@), vals(r@)),
{
    let ghost w = colsv(cols@);
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    while i < cols.len()
        invariant
            i <= cols@.len(),
            r@.len() == cols@.len(),
            w == colsv(cols@),
            check_row(w.take(i as int), vals(r@)) == Ok::<(), SqlErr>(()),
        decreases cols@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cols@[i as int]@);
        match check_val_exec(&cols[i], &r[i]) {
            Ok(_) => {},
            Err(e) => {
                proof {
                    lemma_check_row_err(w, vals(r@), i + 1);
                }
                return Err(e);
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(())
}

/// `row_key(n, key_of(sc, r))`, given `head(true, n)`.
pub fn row_key_exec(hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>) -> (k: Vec<u8>)
    requires
        hd@ == head(true, n),
        schema_wf(sc@),
        r@.len() == sc@.cols.len(),
    ensures
        k@ == row_key(n, key_of(sc@, vals(r@))),
{
    let mut out = copy_bytes(hd.as_slice());
    let ghost w = key_of(sc@, vals(r@));
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(out@ =~= hd@ + enc_vals(w.take(0)));
    while i < sc.pk.len()
        invariant
            i <= sc.pk@.len(),
            schema_wf(sc@),
            r@.len() == sc@.cols.len(),
            w == key_of(sc@, vals(r@)),
            out@ == hd@ + enc_vals(w.take(i as int)),
        decreases sc.pk@.len() - i,
    {
        assert(sc@.pk[i as int] < sc@.cols.len());
        let v = &r[sc.pk[i]];
        push_val(&mut out, v);
        proof {
            lemma_enc_push(w.take(i as int), v@);
            assert(w.take(i as int).push(v@) =~= w.take(i + 1));
            assert(out@ =~= hd@ + enc_vals(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

pub proof fn lemma_enc_push(s: SRow, v: SVal)
    ensures
        enc_vals(s.push(v)) == enc_vals(s) + enc_val(v),
{
    lemma_enc_vals_add(s, seq![v]);
    assert(s + seq![v] =~= s.push(v));
    assert(seq![v].skip(1) =~= Seq::<SVal>::empty());
    reveal_with_fuel(enc_vals, 2);
    assert(enc_vals(seq![v]) =~= enc_val(v));
}

/// Whether a row with this key (`key == row_key(n, k)`) is in table `n`.
pub fn has_key_exec<M: OrderedMap>(m: &mut M, key: &Vec<u8>, Ghost(n): Ghost<Name>, Ghost(k): Ghost<SRow>, Ghost(db): Ghost<SDb>) -> (r:
    Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        key@ == row_key(n, k),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(b) => ready(*final(m), db) && final(m).view() == old(m).view() && b == has_key(db[n].schema, db[n].rows, k),
            Err(_) => broken(*final(m)),
        },
{
    let ghost sc = db[n].schema;
    match m.get(key.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if has_key(sc, db[n].rows, k) {
                    let i = choose|i: int| 0 <= i < db[n].rows.len() && key_of(sc, #[trigger] db[n].rows[i]) == k;
                    assert(row_at(db, n, i));
                }
            }
            Ok(false)
        },
        Ok(Some(_)) => {
            proof {
                let _ = lemma_row_known(m.view(), db, n, enc_vals(k));
                let i = lemma_row_known(m.view(), db, n, enc_vals(k));
                lemma_row_key_cmp(n, key_of(sc, db[n].rows[i]), k);
            }
            Ok(true)
        },
    }
}

/// A key under a table's head is one of its rows'.
pub proof fn lemma_row_known(m: Map<Bytes, Bytes>, db: SDb, n: Name, s: Bytes) -> (i: int)
    requires
        stores(m, db),
        m.dom().contains(head(true, n) + s),
    ensures
        row_at(db, n, i),
        head(true, n) + s == key_at(db, n, i),
{
    let b = head(true, n) + s;
    assert(known_key(db, b));
    if exists|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x) {
        let x = choose|x: Name| #[trigger] db.dom().contains(x) && b == cat_key(x);
        lemma_cat_key(x);
        lemma_head_of(false, x, Seq::empty(), true, n, s);
        0
    } else {
        let (x, i) = choose|x: Name, i: int| #[trigger] row_at(db, x, i) && b == key_at(db, x, i);
        lemma_head_of(true, x, enc_vals(key_of(db[x].schema, db[x].rows[i])), true, n, s);
        i
    }
}

/// Inserts a row whose key is new.
pub fn put_row<M: OrderedMap>(m: &mut M, key: &Vec<u8>, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (x: Result<
    (),
    M::Error,
>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        key@ == row_key(n, key_of(db[n].schema, vals(r@))),
        row_ok(db[n].schema, vals(r@)),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, vals(r@))),
    ensures
        final(m).base() == old(m).base(),
        match x {
            Ok(_) => ready(*final(m), with_rows(db, n, insert_key(db[n].schema, db[n].rows, vals(r@)))),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_put_row(m.view(), db, n, vals(r@));
    }
    let val = encode(r);
    m.put(key.as_slice(), val.as_slice())
}

/// Takes the row back out: the map holds `db` with it before, `db` after.
pub fn del_row<M: OrderedMap>(m: &mut M, key: &Vec<u8>, Ghost(r): Ghost<SRow>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (x: Result<
    (),
    M::Error,
>)
    requires
        db_wf(db),
        db.dom().contains(n),
        key@ == row_key(n, key_of(db[n].schema, r)),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, r)),
        ready(*old(m), with_rows(db, n, insert_key(db[n].schema, db[n].rows, r))),
    ensures
        final(m).base() == old(m).base(),
        match x {
            Ok(_) => ready(*final(m), db),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_del_row(m.view(), db, n, r);
    }
    m.delete(key.as_slice())
}

// ---- scanning ----

/// Scanning table `n` from the key `from` on gives the rows from the `i`-th on.
pub open spec fn scan_at(db: SDb, n: Name, from: Bytes, i: int) -> bool {
    &&& 0 <= i <= db[n].rows.len()
    &&& exists|s: Bytes| from == #[trigger] (head(true, n) + s)
    &&& forall|j: int| #[trigger] row_at(db, n, j) ==> (bytes_cmp(from, key_at(db, n, j)) != Ordering::Greater <==> j >= i)
}

/// `from` moved past the row `i`.
pub proof fn lemma_scan_next(db: SDb, n: Name, i: int)
    requires
        db_wf(db),
        row_at(db, n, i),
    ensures
        scan_at(db, n, key_at(db, n, i) + seq![0u8], i + 1),
{
    let sc = db[n].schema;
    let rs = db[n].rows;
    let k = key_at(db, n, i);
    assert(table_wf(db[n]));
    assert(k + seq![0u8] =~= head(true, n) + (enc_vals(key_of(sc, rs[i])) + seq![0u8]));
    assert forall|j: int| #[trigger] row_at(db, n, j) implies (bytes_cmp(k + seq![0u8], key_at(db, n, j)) != Ordering::Greater
        <==> j >= i + 1) by {
        lemma_next_key(k, key_at(db, n, j));
        lemma_row_key_cmp(n, key_of(sc, rs[i]), key_of(sc, rs[j]));
        lemma_row_flip(key_of(sc, rs[i]), key_of(sc, rs[j]));
        lemma_row_eq(key_of(sc, rs[i]), key_of(sc, rs[j]));
    }
}

fn starts_with(k: &Vec<u8>, p: &Vec<u8>) -> (r: bool)
    ensures
        r <==> exists|s: Bytes| k@ == #[trigger] (p@ + s),
{
    if k.len() < p.len() {
        return false;
    }
    let mut i = 0;
    while i < p.len()
        invariant
            i <= p@.len() <= k@.len(),
            forall|j: int| 0 <= j < i ==> k@[j] == p@[j],
        decreases p@.len() - i,
    {
        if k[i] != p[i] {
            assert(forall|s: Bytes| (#[trigger] (p@ + s))[i as int] == p@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(k@ =~= p@ + k@.skip(p@.len() as int));
    true
}

/// What the next key at or after `from` tells: it is row `i`, or it is outside the table.
proof fn lemma_scan_found(m: Map<Bytes, Bytes>, db: SDb, n: Name, from: Bytes, i: int, k: Bytes)
    requires
        stores(m, db),
        db.dom().contains(n),
        scan_at(db, n, from, i),
        is_least_from(m, from, k),
    ensures
        i < db[n].rows.len() ==> k == key_at(db, n, i),
        i == db[n].rows.len() ==> !(exists|s: Bytes| k == #[trigger] (head(true, n) + s)),
{
    let rs = db[n].rows;
    if exists|s: Bytes| k == #[trigger] (head(true, n) + s) {
        let s = choose|s: Bytes| k == #[trigger] (head(true, n) + s);
        let j = lemma_row_known(m, db, n, s);
        assert(j >= i);
        assert(row_at(db, n, i));
        assert(m.dom().contains(key_at(db, n, i)));
        if j > i {
            assert(table_wf(db[n]));
            lemma_row_key_cmp(n, key_of(db[n].schema, rs[i]), key_of(db[n].schema, rs[j]));
            lemma_bytes_flip(key_at(db, n, i), k);
        }
    } else if i < rs.len() {
        assert(row_at(db, n, i));
        assert(m.dom().contains(key_at(db, n, i)));
        let f = choose|s: Bytes| from == #[trigger] (head(true, n) + s);
        let e = enc_vals(key_of(db[n].schema, rs[i]));
        assert(known_key(db, k));
        let (kind, x, t) = if exists|x: Name| #[trigger] db.dom().contains(x) && k == cat_key(x) {
            let x = choose|x: Name| #[trigger] db.dom().contains(x) && k == cat_key(x);
            lemma_cat_key(x);
            (false, x, Seq::<u8>::empty())
        } else {
            let (x, j) = choose|x: Name, j: int| #[trigger] row_at(db, x, j) && k == key_at(db, x, j);
            (true, x, enc_vals(key_of(db[x].schema, db[x].rows[j])))
        };
        assert(k == head(kind, x) + t);
        lemma_heads(true, n, kind, x);
        assert(bytes_cmp(head(true, n) + f, head(kind, x) + t) != Ordering::Greater);
        assert(bytes_cmp(head(kind, x) + t, head(true, n) + e) != Ordering::Greater);
        lemma_bytes_flip(head(true, n) + f, head(kind, x) + t);
        lemma_bytes_flip(head(true, n) + e, head(kind, x) + t);
    }
}

/// The next row of a scan, with its key; `None` after the last.
pub fn next_row<M: OrderedMap>(m: &mut M, hd: &Vec<u8>, from: &Vec<u8>, Ghost(n): Ghost<Name>, Ghost(i): Ghost<int>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Option<(Vec<u8>, Row)>, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        hd@ == head(true, n),
        scan_at(db, n, from@, i),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && match o {
                Some((k, x)) => row_at(db, n, i) && k@ == key_at(db, n, i) && vals(x@) == db[n].rows[i] && x@.len()
                    == db[n].schema.cols.len(),
                None => i == db[n].rows.len(),
            },
            Err(_) => broken(*final(m)),
        },
{
    match m.seek(from.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if i < db[n].rows.len() {
                    assert(row_at(db, n, i));
                    assert(m.view().dom().contains(key_at(db, n, i)));
                }
            }
            Ok(None)
        },
        Ok(Some((k, v))) => {
            proof {
                lemma_scan_found(m.view(), db, n, from@, i, k@);
            }
            if starts_with(&k, hd) {
                proof {
                    assert(row_at(db, n, i));
                    assert(table_wf(db[n]));
                    assert(row_ok(db[n].schema, db[n].rows[i]));
                }
                let r = decode(v.as_slice(), Ghost(db[n].rows[i]));
                Ok(Some((k, r)))
            } else {
                proof {
                    if i < db[n].rows.len() {
                        assert(k@ == head(true, n) + enc_vals(key_of(db[n].schema, db[n].rows[i])));
                    }
                }
                Ok(None)
            }
        },
    }
}

} // verus!
