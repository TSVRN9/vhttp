//! Reading and writing schemas and rows in an `OrderedMap` that `stores` a database.
use crate::ast::*;
use crate::checks::*;
use crate::links::*;
use crate::codec::*;
use crate::cursor::*;
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::lex::same;
use crate::map::*;
use crate::meter::*;
use crate::schema::*;
use crate::sem::*;
use crate::slots::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::syn::lemma_assoc;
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

/// `col_code` and `col_rest`
fn encode_col(c: &Col) -> (r: (Value, Value))
    ensures
        r.0@ == Val::<Seq<u8>>::Int(col_code(c@)),
        r.1@ == col_rest(c@),
{
    let t = ty_code_exec(c.ty);
    match &c.default {
        Val::Null => (Val::Int(t), Val::Bool(c.not_null)),
        d => (Val::Int(if c.not_null { 20 + t } else { 10 + t }), d.copy()),
    }
}

/// The type, NOT NULL and DEFAULT of the column `c`.
fn decode_col(code: &Value, rest: &Value, Ghost(c): Ghost<SCol>) -> (r: (Ty, bool, Value))
    requires
        code@ == Val::<Seq<u8>>::Int(col_code(c)),
        rest@ == col_rest(c),
    ensures
        r.0 == c.ty,
        r.1 == c.not_null,
        r.2@ == c.default,
{
    let n = match code {
        Val::Int(n) => *n,
        _ => 0,
    };
    let ty = match n % 10 {
        0 => Ty::Bool,
        1 => Ty::Int,
        _ => Ty::Text,
    };
    if n >= 10 {
        (ty, n >= 20, rest.copy())
    } else {
        let not_null = match rest {
            Val::Bool(b) => *b,
            _ => false,
        };
        (ty, not_null, Val::Null)
    }
}

/// Appends the row of an index.
fn push_index(v: &mut Vec<Value>, x: &Index)
    requires
        x@.cols.len() <= MAX_COLS,
    ensures
        vals(final(v)@) == vals(old(v)@) + index_row(x@),
{
    let ghost o = vals(v@);
    let ghost w = index_row(x@);
    v.push(Val::Text(copy_bytes(x.name.as_slice())));
    let len = x.cols.len() as i64;
    v.push(
        Val::Int(
            if x.uniq {
                -1 - len
            } else {
                len
            },
        ),
    );
    let mut i = 0;
    assert(vals(v@) =~= o + w.take(2));
    while i < x.cols.len()
        invariant
            i <= x.cols@.len(),
            w == index_row(x@),
            vals(v@) == o + w.take(2 + i),
        decreases x.cols@.len() - i,
    {
        let ghost prev = v@;
        v.push(Val::Int(x.cols[i] as i64));
        assert(vals(v@) =~= vals(prev).push(w[2 + i]));
        assert(w.take(3 + i) =~= w.take(2 + i).push(w[2 + i]));
        i += 1;
    }
    assert(w.take(2 + i) =~= w);
}

pub fn encode_schema(sc: &Schema) -> (r: Vec<u8>)
    requires
        schema_wf(sc@),
    ensures
        r@ == enc_vals(schema_row(sc@)),
{
    let ghost fix = schema_fix(sc@);
    let ghost idx = sc@.idx;
    let mut v = encode_fix(sc);
    let mut j = 0;
    assert(vals(v@) =~= fix);
    assert(idx.skip(0) =~= idx);
    while j < sc.idx.len()
        invariant
            j <= sc.idx@.len(),
            idx == idxv(sc.idx@),
            forall|i: int| 0 <= i < idx.len() ==> (#[trigger] idx[i]).cols.len() <= MAX_COLS,
            vals(v@) + idx_row(idx.skip(j as int)) == fix + idx_row(idx),
        decreases sc.idx@.len() - j,
    {
        let ghost prev = vals(v@);
        assert(idx[j as int] == sc.idx@[j as int]@);
        push_index(&mut v, &sc.idx[j]);
        proof {
            let s = idx.skip(j as int);
            assert(s[0] == sc.idx@[j as int]@);
            assert(s.skip(1) =~= idx.skip(j + 1));
            lemma_assoc(prev, index_row(s[0]), idx_row(s.skip(1)));
        }
        j += 1;
    }
    assert(vals(v@) + idx_row(idx.skip(j as int)) =~= vals(v@));
    assert forall|i: int| 0 <= i < sc.checks@.len() implies check_wf(#[trigger] cexprs(sc.checks@)[i], sc@.cols.len()) by {
        assert(check_wf(sc@.checks[i], sc@.cols.len()));
    }
    push_checks(&mut v, &sc.checks, Ghost(sc@.cols.len()));
    push_links(&mut v, &sc.links);
    push_kids(&mut v, &sc.kids);
    assert(vals(v@) =~= schema_row(sc@));
    encode(&v)
}

/// `schema_fix`
fn encode_fix(sc: &Schema) -> (v: Vec<Value>)
    requires
        schema_wf(sc@),
    ensures
        v@.len() == schema_fix(sc@).len(),
        vals(v@) == schema_fix(sc@),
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
        let (code, rest) = encode_col(c);
        v.push(code);
        v.push(rest);
        j += 1;
    }
    v.push(Val::Int(sc.pk.len() as i64));
    let mut j = 0;
    while j < sc.pk.len()
        invariant
            j <= sc.pk@.len(),
            n == sc.cols@.len(),
            v@.len() == 2 + 3 * n + j,
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i]@ == schema_val(sc@, i),
            schema_wf(sc@),
        decreases sc.pk@.len() - j,
    {
        assert(sc@.pk[j as int] < sc@.cols.len());
        v.push(Val::Int(sc.pk[j] as i64));
        j += 1;
    }
    assert(vals(v@) =~= schema_fix(sc@));
    v
}

fn decode_schema(b: &[u8], Ghost(sc): Ghost<SSchema>) -> (r: Schema)
    requires
        b@ == enc_vals(schema_row(sc)),
        schema_wf(sc),
    ensures
        r@ == sc,
{
    let v = decode(b, Ghost(schema_row(sc)));
    proof {
        assert forall|i: int| 0 <= i < schema_fix(sc).len() implies #[trigger] v@[i]@ == schema_val(sc, i) by {
            assert(vals(v@)[i] == schema_row(sc)[i]);
        }
        assert(vals(v@).skip(schema_fix(sc).len() as int) =~= idx_row(sc.idx) + (checks_row(sc.checks) + (links_row(sc.links) + kids_row(sc.kids))));
        lemma_checks_first(sc.checks);
        lemma_links_first(sc.links);
        lemma_kids_first(sc.kids);
    }
    let (cols, pk) = decode_fix(&v, Ghost(sc));
    let (idx, p) = decode_idx(&v, 2 + 3 * cols.len() + pk.len(), Ghost(sc.idx), Ghost(sc.cols.len()), Ghost(checks_row(sc.checks) + (links_row(sc.links) + kids_row(sc.kids))));
    let (checks, p) = decode_checks(&v, p, Ghost(sc.checks), Ghost(sc.cols.len()), Ghost(links_row(sc.links) + kids_row(sc.kids)));
    let (links, p) = decode_links(&v, p, Ghost(sc.links), Ghost(sc.cols.len()), Ghost(kids_row(sc.kids)));
    let kids = decode_kids(&v, p, Ghost(sc.kids));
    Schema { cols, pk, idx, checks, links, kids }
}

/// The columns and the primary key.
fn decode_fix(v: &Vec<Value>, Ghost(sc): Ghost<SSchema>) -> (r: (Vec<Col>, Vec<usize>))
    requires
        schema_wf(sc),
        v@.len() >= schema_fix(sc).len(),
        forall|i: int| 0 <= i < schema_fix(sc).len() ==> #[trigger] v@[i]@ == schema_val(sc, i),
    ensures
        colsv(r.0@) == sc.cols,
        r.1@ == sc.pk,
{
    assert(v@[0]@ == schema_val(sc, 0));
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
            v@.len() >= 2 + 3 * n,
            forall|i: int| 0 <= i < 1 + 3 * n ==> #[trigger] v@[i]@ == schema_val(sc, i),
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
        let (ty, not_null, default) = decode_col(&v[2 + 3 * j], &v[3 + 3 * j], Ghost(sc.cols[j as int]));
        cols.push(Col { name, ty, not_null, default });
        j += 1;
    }
    assert(v@[1 + 3 * n]@ == schema_val(sc, 1 + 3 * n));
    let np = match &v[1 + 3 * n] {
        Val::Int(p) => *p as usize,
        _ => 0,
    };
    let mut pk: Vec<usize> = Vec::new();
    while pk.len() < np
        invariant
            schema_wf(sc),
            n == sc.cols.len(),
            np == sc.pk.len(),
            v@.len() >= 2 + 3 * n + np,
            forall|i: int| 0 <= i < 2 + 3 * n + np ==> #[trigger] v@[i]@ == schema_val(sc, i),
            pk@.len() <= np,
            forall|j: int| 0 <= j < pk@.len() ==> pk@[j] == sc.pk[j],
        decreases np - pk@.len(),
    {
        let i = 2 + 3 * n + pk.len();
        assert(v@[i as int]@ == schema_val(sc, i as int));
        assert(sc.pk[pk@.len() as int] < sc.cols.len());
        pk.push(
            match &v[i] {
                Val::Int(p) => *p as usize,
                _ => 0,
            },
        );
    }
    assert(colsv(cols@) =~= sc.cols);
    assert(pk@ =~= sc.pk);
    (cols, pk)
}

proof fn lemma_idx_first(s: Seq<SIndex>)
    ensures
        s.len() == 0 ==> idx_row(s).len() == 0,
        s.len() > 0 ==> idx_row(s) == index_row(s[0]) + idx_row(s.skip(1)) && idx_row(s).len() > 0 && idx_row(s)[0] is Text,
{
}

/// The indexes, from the value `p` on.
fn decode_idx(v: &Vec<Value>, p: usize, Ghost(idx): Ghost<Seq<SIndex>>, Ghost(n): Ghost<nat>, Ghost(z): Ghost<SRow>) -> (r: (Vec<Index>, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == idx_row(idx) + z,
        z.len() > 0 ==> !(z[0] is Text),
        idx_wf(idx, n),
        n <= MAX_COLS,
    ensures
        idxv(r.0@) == idx,
        r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
{
    hide(idx_row);
    hide(index_row);
    let ghost w = vals(v@);
    let mut out: Vec<Index> = Vec::new();
    let mut p = p;
    assert(idx.skip(0) =~= idx);
    while p < v.len() && matches!(&v[p], Val::Text(_))
        invariant
            z.len() > 0 ==> !(z[0] is Text),
            p <= v@.len(),
            w == vals(v@),
            idx_wf(idx, n),
            n <= MAX_COLS,
            out@.len() <= idx.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i]@ == idx[i],
            w.skip(p as int) == idx_row(idx.skip(out@.len() as int)) + z,
        decreases v@.len() - p,
    {
        let ghost s = idx.skip(out@.len() as int);
        let ghost t = w.skip(p as int);
        let ghost x = idx[out@.len() as int];
        proof {
            lemma_idx_first(s);
            if s.len() > 0 {
                lemma_assoc(index_row(s[0]), idx_row(s.skip(1)), z);
            }
        }
        assert(t[0] == w[p as int]);
        assert(t[0] is Text);
        assert(s.len() == 0 ==> t =~= z);
        assert(s[0] == x);
        assert(s.skip(1) =~= idx.skip(out@.len() + 1int));
        let (y, q) = decode_index(v, p, Ghost(x), Ghost(idx_row(s.skip(1)) + z));
        out.push(y);
        p = q;
    }
    proof {
        let s = idx.skip(out@.len() as int);
        lemma_idx_first(s);
        let t = w.skip(p as int);
        if s.len() > 0 {
            assert(t[0] == idx_row(s)[0]);
            assert(t[0] == w[p as int]);
        }
        assert(idx_row(s) + z =~= z);
        assert(idxv(out@) =~= idx);
    }
    (out, p)
}

fn decode_index(v: &Vec<Value>, p: usize, Ghost(x): Ghost<SIndex>, Ghost(rest): Ghost<SRow>) -> (r: (Index, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == index_row(x) + rest,
        x.cols.len() <= MAX_COLS,
        forall|k: int| 0 <= k < x.cols.len() ==> #[trigger] x.cols[k] < MAX_COLS,
    ensures
        r.0@ == x,
        p < r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == rest,
{
    let ghost t = vals(v@).skip(p as int);
    let ghost w = index_row(x);
    let _len = v.len(); // brings in `v.len() <= usize::MAX`
    assert(w.len() == 2 + x.cols.len());
    assert(t.len() == w.len() + rest.len());
    assert forall|i: int| 0 <= i < w.len() implies v@[p + i]@ == #[trigger] w[i] by {
        assert(t[i] == w[i]);
    }
    assert(v@[p + 0]@ == w[0]);
    let name = match &v[p] {
        Val::Text(t) => copy_bytes(t.as_slice()),
        _ => Vec::new(),
    };
    assert(v@[p + 1]@ == w[1]);
    let n = match &v[p + 1] {
        Val::Int(n) => *n,
        _ => 0,
    };
    let uniq = n < 0;
    let n = if uniq {
        (-1 - n) as usize
    } else {
        n as usize
    };
    let mut cols: Vec<usize> = Vec::new();
    while cols.len() < n
        invariant
            n == x.cols.len(),
            w == index_row(x),
            w.len() == 2 + n,
            p + w.len() <= v@.len() <= usize::MAX,
            forall|i: int| 0 <= i < w.len() ==> v@[p + i]@ == #[trigger] w[i],
            forall|k: int| 0 <= k < x.cols.len() ==> #[trigger] x.cols[k] < MAX_COLS,
            cols@.len() <= n,
            forall|k: int| 0 <= k < cols@.len() ==> cols@[k] == x.cols[k],
        decreases n - cols@.len(),
    {
        let k = cols.len();
        assert(v@[p + (2 + k)]@ == w[2 + k]);
        assert(x.cols[k as int] < MAX_COLS);
        cols.push(
            match &v[p + 2 + k] {
                Val::Int(c) => *c as usize,
                _ => 0,
            },
        );
    }
    assert(cols@ =~= x.cols);
    assert(vals(v@).skip(p + 2 + n) =~= t.skip(w.len() as int));
    assert(t.skip(w.len() as int) =~= rest);
    (Index { name, cols, uniq }, p + 2 + n)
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
pub fn load_schema<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<Option<Schema>, M::Error>)
    requires
        ready(*old(m), db),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && match o {
                Some(sc) => db.dom().contains(name@) && db[name@].schema == sc@ && schema_wf(sc@),
                None => !db.dom().contains(name@),
            },
            Err(_) => broken(*final(m)),
        },
{
    proof {
        reveal(db_wf);
    }
    proof {
        reveal(stores);
    }
    let key = head_exec(false, name);
    proof {
        lemma_tags(name@, Seq::empty());
        lemma_parts(m.view());
    }
    let ghost mr = part(m.view(), 2);
    match m.get(key.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if db.dom().contains(name@) {
                    assert(has_entry(mr, cat_key(name@), enc_vals(schema_row(db[name@].schema))));
                }
            }
            Ok(None)
        },
        Ok(Some(b)) => {
            proof {
                assert(mr.dom().contains(key@));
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
pub fn create_table<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: &Schema, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        !db.dom().contains(name@),
        schema_wf(sc@),
        name@.len() <= MAX_NAME,
    ensures
        final(m).work() == (Work { writes: old(m).work().writes + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), db.insert(name@, STable { schema: sc@, rows: Seq::empty() })),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_store_table(m.view(), db, name@, sc@);
    }
    let key = head_exec(false, name);
    let val = encode_schema(sc);
    m.put(key.as_slice(), val.as_slice())
}

/// Removes an empty table.
pub fn drop_table<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(name@),
        db[name@].rows.len() == 0,
    ensures
        final(m).work() == (Work { writes: old(m).work().writes + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), db.remove(name@)),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_unstore_table(m.view(), db, name@);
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

/// `sem::check_new`
pub fn check_new_exec(sc: &Schema, r: &Row) -> (x: Result<(), SqlErr>)
    requires
        r@.len() == sc@.cols.len(),
    ensures
        x == check_new(sc@, vals(r@)),
{
    match check_row_exec(&sc.cols, r) {
        Err(e) => Err(e),
        Ok(_) => check_all_exec(&sc.checks, r),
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
pub fn has_key_exec<M: OrderedMap>(m: &mut Meter<M>, key: &Vec<u8>, Ghost(n): Ghost<Name>, Ghost(k): Ghost<SRow>, Ghost(db): Ghost<SDb>) -> (r:
    Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        key@ == row_key(n, k),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match r {
            Ok(b) => ready(*final(m), db) && final(m).view() == old(m).view() && b == has_key(db[n].schema, db[n].rows, k),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        reveal(stores);
    }
    let ghost sc = db[n].schema;
    proof {
        lemma_tags(n, enc_vals(k));
        lemma_parts(m.view());
    }
    let ghost mr = part(m.view(), 2);
    match m.get(key.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if has_key(sc, db[n].rows, k) {
                    let i = choose|i: int| 0 <= i < db[n].rows.len() && key_of(sc, #[trigger] db[n].rows[i]) == k;
                    assert(row_at(db, n, i));
                    assert(has_entry(mr, key_at(db, n, i), enc_vals(db[n].rows[i])));
                }
            }
            Ok(false)
        },
        Ok(Some(_)) => {
            proof {
                let i = lemma_row_known(mr, db, n, enc_vals(k));
                lemma_row_key_cmp(n, key_of(sc, db[n].rows[i]), k);
            }
            Ok(true)
        },
    }
}

/// A key under a table's head is one of its rows'.
pub proof fn lemma_row_known(m: Map<Bytes, Bytes>, db: SDb, n: Name, s: Bytes) -> (i: int)
    requires
        stores_rows(m, db),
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

/// What it takes to put one row in or out: the row and its entry in each index. An entry too long for a key is read first.
pub open spec fn row_cost(sc: SSchema) -> Cost {
    Cost { reads: sc.idx.len(), writes: 1 + sc.idx.len(), ..free_of_charge() }
}

/// Inserts a row whose key is new, with its index entries.
pub fn put_row<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (x: Result<
    (),
    M::Error,
>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        row_ok(sc@, vals(r@)),
        !taken(sc@, db[n].rows, vals(r@)),
    ensures
        spent(old(m).work(), final(m).work(), row_cost(sc@), 0, x is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match x {
            Ok(_) => ready(*final(m), with_rows(db, n, insert_key(sc@, db[n].rows, vals(r@)))),
            Err(_) => broken(*final(m)),
        },
{
    hide(row_ok);
    hide(taken);
    proof {
        reveal(db_wf);
    }
    proof {
        reveal(stores);
    }
    proof {
        assert(table_wf(db[n]));
        assert(r@.len() == sc@.cols.len()) by {
            reveal(row_ok);
        }
        lemma_store_row(m.view(), db, n, vals(r@));
            }
    let key = row_key_exec(hd, sc, r, Ghost(n));
    let val = encode(r);
    m.put(key.as_slice(), val.as_slice())?;
    let ks = row_spots_exec(hd, sc, r, Ghost(n));
    assert(spotsv(ks@).len() == ks@.len());
    set_spots(m, &ks, true, Ghost(known_spots(db)))
}

/// Takes the row back out: the map holds `db` with it before, `db` after.
pub fn del_row<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (x: Result<
    (),
    M::Error,
>)
    requires
        db_wf(db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        r@.len() == sc@.cols.len(),
        !has_key(sc@, db[n].rows, key_of(sc@, vals(r@))),
        ready(*old(m), with_rows(db, n, insert_key(sc@, db[n].rows, vals(r@)))),
    ensures
        spent(old(m).work(), final(m).work(), row_cost(sc@), 0, x is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match x {
            Ok(_) => ready(*final(m), db),
            Err(_) => broken(*final(m)),
        },
{
    hide(has_key);
    proof {
        reveal(db_wf);
    }
    proof {
        reveal(stores);
    }
    proof {
        assert(table_wf(db[n]));
        lemma_unstore_row(m.view(), db, n, vals(r@));
    }
    let key = row_key_exec(hd, sc, r, Ghost(n));
    m.delete(key.as_slice())?;
    let ks = row_spots_exec(hd, sc, r, Ghost(n));
    assert(spotsv(ks@).len() == ks@.len());
    set_spots(m, &ks, false, Ghost(known_spots(with_rows(db, n, insert_key(sc@, db[n].rows, vals(r@))))))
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
    reveal(db_wf);
    reveal(stores);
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

pub fn starts_with(k: &Vec<u8>, p: &Vec<u8>) -> (r: bool)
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
        stores_rows(m, db),
        db.dom().contains(n),
        scan_at(db, n, from, i),
        is_least_from(m, from, k),
    ensures
        i < db[n].rows.len() ==> k == key_at(db, n, i),
        i == db[n].rows.len() ==> !(exists|s: Bytes| k == #[trigger] (head(true, n) + s)),
{
    reveal(db_wf);
    reveal(stores);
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

/// A scan of rows never meets an index entry: those come before.
proof fn lemma_scan_part(m: Map<Bytes, Bytes>, db: SDb, n: Name, from: Bytes)
    requires
        stores(m, db),
        exists|s: Bytes| from == #[trigger] (head(true, n) + s),
    ensures
        forall|k: Bytes| #[trigger] is_least_from(m, from, k) ==> is_least_from(part(m, 2), from, k),
{
    reveal(stores);
    let s = choose|s: Bytes| from == #[trigger] (head(true, n) + s);
    lemma_tags(n, s);
    lemma_parts(m);
    assert forall|k: Bytes| #[trigger] is_least_from(m, from, k) implies is_least_from(part(m, 2), from, k) by {
        assert(from.len() > 0 && k.len() > 0);
        assert(from[0] == 2 && k[0] >= 2);
    }
}

/// The next row of a scan, with its key; `None` when no more are before `cur.to()`. The scan is of the whole rest of the table
/// when that is `cap` of the table's head.
pub fn next_row<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, cur: &mut Cursor, Ghost(n): Ghost<Name>, Ghost(i): Ghost<int>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Option<(Vec<u8>, Row)>, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        hd@ == head(true, n),
        old(cur).good(old(m).view()),
        scan_at(db, n, old(cur).at(), i),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        final(cur).to() == old(cur).to(),
        match r {
            Ok(o) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(cur).good(final(m).view())
                &&& match o {
                    Some((k, x)) => {
                        &&& row_at(db, n, i)
                        &&& k@ == key_at(db, n, i)
                        &&& vals(x@) == db[n].rows[i]
                        &&& x@.len() == db[n].schema.cols.len()
                        &&& final(cur).at() == k@ + seq![0u8]
                        &&& scan_at(db, n, final(cur).at(), i + 1)
                    },
                    None => {
                        ||| i == db[n].rows.len()
                        ||| {
                            &&& row_at(db, n, i)
                            &&& final(cur).to() matches Some(t) && !bytes_lt(key_at(db, n, i), t)
                            &&& final(cur).to() != cap(head(true, n))
                        }
                    },
                }
            },
            Err(_) => broken(*final(m)),
        },
{
    proof {
        reveal(db_wf);
    }
    proof {
        reveal(stores);
    }
    let ghost from = cur.at();
    proof {
        lemma_scan_part(m.view(), db, n, from);
        lemma_parts(m.view());
    }
    let ghost mr = part(m.view(), 2);
    match cur.next(m) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                if i < db[n].rows.len() {
                    assert(row_at(db, n, i));
                    let k = key_at(db, n, i);
                    assert(mr.dom().contains(k));
                    assert(m.view().dom().contains(k));
                    lemma_cap(head(true, n), k);
                    assert(k == head(true, n) + enc_vals(key_of(db[n].schema, db[n].rows[i])));
                }
            }
            Ok(None)
        },
        Ok(Some((k, v))) => {
            proof {
                lemma_scan_found(mr, db, n, from, i, k@);
            }
            if starts_with(&k, hd) {
                proof {
                    assert(row_at(db, n, i));
                    assert(table_wf(db[n]));
                    assert(row_ok(db[n].schema, db[n].rows[i]));
                    lemma_scan_next(db, n, i);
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
