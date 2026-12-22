//! Reading a table by an index: the entries of a range, then their rows in primary-key order, as PostgreSQL's bitmap scan does.
//! So the rows come in the order of the table, whichever index was used.
use crate::ast::*;
use crate::codec::*;
use crate::cursor::*;
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::plan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// `x` is an index of table `n`.
pub open spec fn index_at(db: SDb, n: Name, x: SIndex) -> bool {
    db.dom().contains(n) && db[n].schema.idx.contains(x)
}

/// The key of the `i`-th row in the index `x`.
pub open spec fn entry_at(db: SDb, n: Name, x: SIndex, i: int) -> Bytes {
    ix_key(n, db[n].schema, x, db[n].rows[i])
}

/// The entry of the `i`-th row is not before `from`.
pub open spec fn ahead(db: SDb, n: Name, x: SIndex, from: Bytes, i: int) -> bool {
    bytes_cmp(from, entry_at(db, n, x, i)) != Ordering::Greater
}

/// What lies between two strings that start with `h` starts with `h`.
proof fn lemma_between(h: Bytes, f: Bytes, g: Bytes, k: Bytes)
    requires
        bytes_cmp(h + f, k) != Ordering::Greater,
        bytes_cmp(k, h + g) != Ordering::Greater,
    ensures
        k.len() >= h.len(),
        k == h + k.skip(h.len() as int),
    decreases h.len(),
{
    if h.len() == 0 {
        assert(k =~= h + k.skip(0));
    } else {
        assert((h + f)[0] == h[0] && (h + g)[0] == h[0]);
        assert((h + f).skip(1) =~= h.skip(1) + f);
        assert((h + g).skip(1) =~= h.skip(1) + g);
        assert(k.len() > 0 && k[0] == h[0]);
        lemma_between(h.skip(1), f, g, k.skip(1));
        assert(k =~= seq![h[0]] + k.skip(1));
        assert(k.skip(1).skip(h.len() - 1) =~= k.skip(h.len() as int));
        assert(k =~= h + k.skip(h.len() as int));
    }
}

/// The entry of a row is in the map.
proof fn lemma_entry_in(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, i: int)
    requires
        stores(m, db),
        index_at(db, n, x),
        0 <= i < db[n].rows.len(),
    ensures
        m.dom().contains(entry_at(db, n, x, i)),
{
    lemma_parts(m);
    assert(db[n].rows.contains(db[n].rows[i]));
    assert(ix_of(db, n, x, db[n].rows[i]));
    assert(ix_known(db, entry_at(db, n, x, i)));
    assert(part(m, 1).dom().contains(entry_at(db, n, x, i)));
}

/// A key under an index's head is the entry of a row.
proof fn lemma_entry_known(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, s: Bytes) -> (i: int)
    requires
        stores(m, db),
        index_at(db, n, x),
        m.dom().contains(ix_head(n, x.name) + s),
    ensures
        0 <= i < db[n].rows.len(),
        ix_head(n, x.name) + s == entry_at(db, n, x, i),
{
    let b = ix_head(n, x.name) + s;
    lemma_ix_head(n, x.name);
    lemma_parts(m);
    assert(part(m, 1).dom().contains(b));
    assert(ix_known(db, b));
    let (n2, y, r) = choose|n2: Name, y: SIndex, r: SRow| #[trigger]
        ix_of(db, n2, y, r) && b == ix_key(n2, db[n2].schema, y, r);
    lemma_ix_head_of(n, x.name, s, n2, y.name, enc_vals(ix_vals(db[n2].schema, y, r)));
    assert(table_wf(db[n]));
    lemma_same_index(db[n].schema, x, y);
    choose|i: int| 0 <= i < db[n].rows.len() && db[n].rows[i] == r
}

/// What the next key tells.
proof fn lemma_entry_found(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, f: Bytes, k: Bytes)
    requires
        stores(m, db),
        index_at(db, n, x),
        is_least_from(m, ix_head(n, x.name) + f, k),
    ensures
        ({
            let from = ix_head(n, x.name) + f;
            &&& forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) ==> ahead(db, n, x, k, i)
            &&& (exists|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i)) ==> exists|s: Bytes|
                k == #[trigger] (ix_head(n, x.name) + s)
        }),
{
    let h = ix_head(n, x.name);
    assert forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, h + f, i) implies ahead(db, n, x, k, i)
        && k == h + k.skip(h.len() as int) by {
        lemma_entry_in(m, db, n, x, i);
        lemma_between(h, f, enc_vals(ix_vals(db[n].schema, x, db[n].rows[i])), k);
    }
}

/// The next entry of the index at `cur`: its key, and what it says. `None` when there is none before `cur.to()`.
fn next_entry<M: OrderedMap>(m: &mut M, ih: &Vec<u8>, cur: &mut Cursor, Ghost(n): Ghost<Name>, Ghost(x): Ghost<SIndex>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Option<(Vec<u8>, Row)>, M::Error>)
    requires
        ready(*old(m), db),
        index_at(db, n, x),
        ih@ == ix_head(n, x.name),
        old(cur).good(old(m).view()),
        exists|f: Bytes| old(cur).at() == #[trigger] (ih@ + f),
    ensures
        final(m).base() == old(m).base(),
        final(cur).to() == old(cur).to(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && final(cur).good(final(m).view()) && match o {
                Some((k, v)) => {
                    &&& final(cur).at() == k@ + seq![0u8]
                    &&& exists|i: int|
                        {
                            &&& 0 <= i < db[n].rows.len()
                            &&& #[trigger] ahead(db, n, x, old(cur).at(), i)
                            &&& k@ == entry_at(db, n, x, i)
                            &&& vals(v@) == ix_vals(db[n].schema, x, db[n].rows[i])
                        }
                    &&& forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, old(cur).at(), i) ==> ahead(db, n, x, k@, i)
                },
                None => forall|i: int|
                    0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, old(cur).at(), i) ==> (old(cur).to() matches Some(t)
                        && !bytes_lt(entry_at(db, n, x, i), t)),
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    let ghost from = cur.at();
    let ghost f = choose|f: Bytes| from == #[trigger] (ih@ + f);
    match cur.next(m) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                assert forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) implies (cur.to() matches Some(t)
                    && !bytes_lt(entry_at(db, n, x, i), t)) by {
                    lemma_entry_in(m.view(), db, n, x, i);
                    assert(!between(entry_at(db, n, x, i), from, cur.to()));
                }
            }
            Ok(None)
        },
        Ok(Some((k, _))) => {
            proof {
                lemma_entry_found(m.view(), db, n, x, f, k@);
            }
            if !starts_with(&k, ih) {
                return Ok(None);
            }
            let ghost s = choose|s: Bytes| k@ == #[trigger] (ih@ + s);
            let ghost i = lemma_entry_known(m.view(), db, n, x, s);
            let ghost row = ix_vals(db[n].schema, x, db[n].rows[i]);
            assert(k@.skip(ih@.len() as int) =~= s);
            proof {
                lemma_ix_head_of(n, x.name, s, n, x.name, enc_vals(row));
            }
            let v = decode(vstd::slice::slice_subrange(k.as_slice(), ih.len(), k.len()), Ghost(row));
            assert(ahead(db, n, x, from, i));
            Ok(Some((k, v)))
        },
    }
}

// ---- the primary keys of a range ----

/// `ids` are the rows whose entry is before `from`, except some on which the condition does not hold.
spec fn read_to(pred: SRExpr, w: SRow, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>) -> bool {
    let rs = db[n].rows;
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len() && !ahead(db, n, x, from, ids[i])
    &&& forall|j: int|
        0 <= j < rs.len() ==> kills(pred, w + #[trigger] rs[j]) || ids.contains(j) || ahead(db, n, x, from, j)
}

proof fn lemma_entry_cmp(db: SDb, n: Name, x: SIndex, i: int, j: int)
    ensures
        bytes_cmp(entry_at(db, n, x, i), entry_at(db, n, x, j)) == row_cmp(
            ix_vals(db[n].schema, x, db[n].rows[i]),
            ix_vals(db[n].schema, x, db[n].rows[j]),
        ),
{
    lemma_ix_cmp(n, x.name, ix_vals(db[n].schema, x, db[n].rows[i]), ix_vals(db[n].schema, x, db[n].rows[j]));
}

/// A row's place is known by its primary key.
proof fn lemma_one_place(sc: SSchema, rs: Seq<SRow>, i: int, j: int)
    requires
        sorted_rows(sc, rs),
        0 <= i < rs.len(),
        0 <= j < rs.len(),
        key_of(sc, rs[i]) == key_of(sc, rs[j]),
    ensures
        i == j,
{
    lemma_row_eq(key_of(sc, rs[i]), key_of(sc, rs[j]));
    if i < j {
        assert(row_lt(key_of(sc, rs[i]), key_of(sc, rs[j])));
    } else if j < i {
        assert(row_lt(key_of(sc, rs[j]), key_of(sc, rs[i])));
        lemma_row_eq(key_of(sc, rs[j]), key_of(sc, rs[i]));
    }
}

proof fn lemma_ids_len(s: Seq<int>, n: nat)
    requires
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < n,
    ensures
        s.len() <= n,
{
    broadcast use Seq::to_set_ensures;

    s.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(s.to_set().subset_of(vstd::set_lib::set_int_range(0, n as int)));
    vstd::set_lib::lemma_len_subset(s.to_set(), vstd::set_lib::set_int_range(0, n as int));
}

proof fn lemma_read_start(pred: SRExpr, w: SRow, db: SDb, n: Name, x: SIndex, lo: SRow)
    requires
        db_wf(db),
        index_at(db, n, x),
        key_bounds(pred, w, db[n].schema, x.cols, false, lo),
    ensures
        read_to(pred, w, db, n, x, ix_head(n, x.name) + enc_vals(lo), Seq::empty()),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    lemma_index_cols(sc, x);
    let from = ix_head(n, x.name) + enc_vals(lo);
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || ahead(db, n, x, from, j) by {
        let k = ix_vals(sc, x, rs[j]);
        lemma_ix_cmp(n, x.name, lo, k);
        if !ahead(db, n, x, from, j) {
            lemma_out_of_bounds(pred, w, sc, x.cols, false, lo, rs[j], k);
        }
    }
}

pub proof fn lemma_index_cols(sc: SSchema, x: SIndex)
    requires
        schema_wf(sc),
        sc.idx.contains(x),
    ensures
        cols_in(sc, x.cols),
{
    let i = choose|i: int| 0 <= i < sc.idx.len() && sc.idx[i] == x;
    assert forall|k: int| 0 <= k < x.cols.len() implies #[trigger] x.cols[k] < sc.cols.len() by {
        assert(sc.idx[i].cols[k] < sc.cols.len());
    }
}

/// The entry of the row `i`, the first at or after `from`, is read.
proof fn lemma_read_step(pred: SRExpr, w: SRow, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, i: int)
    requires
        db_wf(db),
        index_at(db, n, x),
        read_to(pred, w, db, n, x, from, ids),
        0 <= i < db[n].rows.len(),
        ahead(db, n, x, from, i),
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> ahead(db, n, x, entry_at(db, n, x, i), j),
    ensures
        read_to(pred, w, db, n, x, entry_at(db, n, x, i) + seq![0u8], ids.push(i)),
        ids.len() < db[n].rows.len(),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    let k = entry_at(db, n, x, i);
    let k0 = k + seq![0u8];
    let ids2 = ids.push(i);
    assert(table_wf(db[n]));
    assert(!ids.contains(i));
    assert forall|a: int| 0 <= a < ids2.len() implies 0 <= #[trigger] ids2[a] < rs.len() && !ahead(db, n, x, k0, ids2[a]) by {
        let e = entry_at(db, n, x, ids2[a]);
        lemma_next_key(k, e);
        if a < ids.len() {
            assert(ids2[a] == ids[a]);
            if bytes_lt(k, e) {
                lemma_bytes_trans(from, k, e);
            }
        } else {
            lemma_bytes_eq(k, k);
        }
    }
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || ids2.contains(j) || ahead(db, n, x, k0, j) by {
        if ids.contains(j) {
            let a = choose|a: int| 0 <= a < ids.len() && ids[a] == j;
            assert(ids2[a] == j);
        } else if ahead(db, n, x, from, j) {
            let e = entry_at(db, n, x, j);
            assert(ahead(db, n, x, k, j));
            lemma_next_key(k, e);
            lemma_bytes_eq(k, e);
            if k == e {
                lemma_ix_same(n, sc, x, rs[i], n, sc, x, rs[j]);
                lemma_one_place(sc, rs, i, j);
                assert(ids2[ids.len() as int] == j);
            }
        }
    }
    lemma_ids_len(ids2, rs.len());
}

/// All is read: nothing is ahead, or what is ahead is out of bounds.
spec fn read_all(pred: SRExpr, w: SRow, db: SDb, n: Name, ids: Seq<int>) -> bool {
    let rs = db[n].rows;
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len()
    &&& forall|j: int| 0 <= j < rs.len() ==> kills(pred, w + #[trigger] rs[j]) || ids.contains(j)
}

proof fn lemma_read_past(pred: SRExpr, w: SRow, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, i: int, hi: SRow)
    requires
        db_wf(db),
        index_at(db, n, x),
        read_to(pred, w, db, n, x, from, ids),
        0 <= i < db[n].rows.len(),
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> ahead(db, n, x, entry_at(db, n, x, i), j),
        key_bounds(pred, w, db[n].schema, x.cols, true, hi),
        past(hi, ix_vals(db[n].schema, x, db[n].rows[i])),
    ensures
        read_all(pred, w, db, n, ids),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    lemma_index_cols(sc, x);
    let a = ix_vals(sc, x, rs[i]);
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || ids.contains(j) by {
        if ahead(db, n, x, from, j) {
            let b = ix_vals(sc, x, rs[j]);
            assert(ahead(db, n, x, entry_at(db, n, x, i), j));
            lemma_entry_cmp(db, n, x, i, j);
            lemma_row_eq(a, b);
            if a != b {
                lemma_past_mono(hi, a, b);
            }
            lemma_out_of_bounds(pred, w, sc, x.cols, true, hi, rs[j], b);
        }
    }
}

/// The cursor's end is reached: what is ahead is out of bounds.
proof fn lemma_read_end(pred: SRExpr, w: SRow, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, hi: SRow, to: Option<Bytes>)
    requires
        db_wf(db),
        index_at(db, n, x),
        read_to(pred, w, db, n, x, from, ids),
        key_bounds(pred, w, db[n].schema, x.cols, true, hi),
        to == cap(ix_head(n, x.name) + enc_vals(hi)),
        forall|i: int|
            0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) ==> (to matches Some(t) && !bytes_lt(
                entry_at(db, n, x, i),
                t,
            )),
    ensures
        read_all(pred, w, db, n, ids),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    lemma_index_cols(sc, x);
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || ids.contains(j) by {
        if ahead(db, n, x, from, j) {
            let b = ix_vals(sc, x, rs[j]);
            lemma_cap_past(ix_head(n, x.name), hi, b);
            lemma_out_of_bounds(pred, w, sc, x.cols, true, hi, rs[j], b);
        }
    }
}

/// `ks` are primary keys of rows, all but some on whose rows the condition does not hold.
pub open spec fn picks(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>) -> bool {
    &&& ks.no_duplicates()
    &&& forall|i: int| 0 <= i < ks.len() ==> has_key(sc, rs, #[trigger] ks[i])
    &&& forall|j: int| 0 <= j < rs.len() ==> kills(pred, w + #[trigger] rs[j]) || ks.contains(key_of(sc, rs[j]))
}

proof fn lemma_read_picks(pred: SRExpr, w: SRow, db: SDb, n: Name, ids: Seq<int>, ks: Seq<SRow>)
    requires
        db_wf(db),
        db.dom().contains(n),
        read_all(pred, w, db, n, ids),
        ks.len() == ids.len(),
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] ks[i] == key_of(db[n].schema, db[n].rows[ids[i]]),
    ensures
        picks(pred, w, db[n].schema, db[n].rows, ks),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        if ks[i] == ks[j] {
            lemma_one_place(sc, rs, ids[i], ids[j]);
        }
    }
    assert forall|i: int| 0 <= i < ks.len() implies has_key(sc, rs, #[trigger] ks[i]) by {
        assert(key_of(sc, rs[ids[i]]) == ks[i]);
    }
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || ks.contains(key_of(sc, rs[j])) by {
        if ids.contains(j) {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == j;
            assert(ks[i] == key_of(sc, rs[j]));
        }
    }
}

/// The values of `v` from the `c`-th on.
fn tail(v: &Row, c: usize) -> (r: Row)
    requires
        c <= v@.len(),
    ensures
        vals(r@) == vals(v@).skip(c as int),
        r@.len() == v@.len() - c,
{
    let mut out: Row = Vec::new();
    let mut i = c;
    while i < v.len()
        invariant
            c <= i <= v@.len(),
            out@.len() == i - c,
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k]@ == v@[c + k]@,
        decreases v@.len() - i,
    {
        out.push(v[i].copy());
        i += 1;
    }
    assert(vals(out@) =~= vals(v@).skip(c as int));
    out
}

/// Whether what an entry says is past the upper bounds.
fn entry_past(hi: &Vec<Value>, v: &Row, Ghost(c): Ghost<int>) -> (r: bool)
    requires
        hi@.len() <= c <= v@.len(),
    ensures
        r == past(vals(hi@), vals(v@)),
{
    let mut cs: Vec<usize> = Vec::new();
    while cs.len() < hi.len()
        invariant
            cs@.len() <= hi@.len() <= c <= v@.len(),
            forall|k: int| 0 <= k < cs@.len() ==> #[trigger] cs@[k] == k,
        decreases hi@.len() - cs@.len(),
    {
        let i = cs.len();
        cs.push(i);
    }
    past_exec(hi, &cs, v, Ghost(vals(v@)))
}

/// The primary keys of the rows that an index range leaves.
pub fn read_index<M: OrderedMap>(
    m: &mut M,
    hd: &Vec<u8>,
    sc: &Schema,
    j: usize,
    lo: &Vec<Value>,
    hi: &Vec<Value>,
    Ghost(pred): Ghost<SRExpr>,
    Ghost(w): Ghost<SRow>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Vec<Row>, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        j < sc@.idx.len(),
        key_bounds(pred, w, sc@, sc@.idx[j as int].cols, false, vals(lo@)),
        key_bounds(pred, w, sc@, sc@.idx[j as int].cols, true, vals(hi@)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(ks) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& wide(ks@, sc@.pk.len())
                &&& picks(pred, w, sc@, db[n].rows, rows(ks@))
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(key_bounds);
    hide(read_to);
    hide(read_all);
    hide(ix_vals);
    hide(past);
    let ghost x = sc@.idx[j as int];
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let c = sc.idx[j].cols.len();
    assert(x == sc.idx@[j as int]@);
    assert(sc@.idx.contains(x));
    let ih = ix_head_exec(hd, &sc.idx[j].name, Ghost(n));
    let mut from = copy_bytes(ih.as_slice());
    push_vals(&mut from, lo);
    let mut to = copy_bytes(ih.as_slice());
    push_vals(&mut to, hi);
    let mut cur = Cursor::new(from, cap_exec(to.as_slice()));
    let mut out: Vec<Row> = Vec::new();
    let ghost mut ids: Seq<int> = Seq::empty();
    proof {
        assert(db_wf(db)) by {
            reveal(stores);
        }
        lemma_read_start(pred, w, db, n, x, vals(lo@));
        assert(hi@.len() <= c) by {
            reveal(key_bounds);
        }
    }
    loop
        invariant_except_break
            exists|f: Bytes| cur.at() == #[trigger] (ih@ + f),
            read_to(pred, w, db, n, x, cur.at(), ids),
        invariant
            ready(*m, db),
            db_wf(db),
            m.base() == old(m).base(),
            m.view() == view0,
            index_at(db, n, x),
            db[n].schema == sc@,
            rs == db[n].rows,
            c == x.cols.len(),
            hi@.len() <= c,
            ih@ == ix_head(n, x.name),
            cur.good(view0),
            cur.to() == cap(ih@ + enc_vals(vals(hi@))),
            key_bounds(pred, w, sc@, x.cols, true, vals(hi@)),
            wide(out@, sc@.pk.len()),
            out@.len() == ids.len() <= rs.len(),
            forall|i: int| 0 <= i < out@.len() ==> vals(#[trigger] out@[i]@) == key_of(sc@, rs[ids[i]]),
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            wide(out@, sc@.pk.len()),
            out@.len() == ids.len(),
            forall|i: int| 0 <= i < out@.len() ==> vals(#[trigger] out@[i]@) == key_of(sc@, rs[ids[i]]),
            read_all(pred, w, db, n, ids),
        decreases rs.len() - ids.len(),
    {
        let ghost from = cur.at();
        match next_entry(m, &ih, &mut cur, Ghost(n), Ghost(x), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    lemma_read_end(pred, w, db, n, x, from, ids, vals(hi@), cur.to());
                }
                break;
            },
            Ok(Some((_k, v))) => {
                let ghost i = choose|i: int|
                    {
                        &&& 0 <= i < rs.len()
                        &&& #[trigger] ahead(db, n, x, from, i)
                        &&& _k@ == entry_at(db, n, x, i)
                        &&& vals(v@) == ix_vals(sc@, x, rs[i])
                    };
                proof {
                    reveal(ix_vals);
                    assert(vals(v@).skip(c as int) =~= key_of(sc@, rs[i]));
                    assert(vals(v@).len() == c + sc@.pk.len());
                }
                if entry_past(hi, &v, Ghost(c as int)) {
                    proof {
                        lemma_read_past(pred, w, db, n, x, from, ids, i, vals(hi@));
                    }
                    break;
                }
                proof {
                    lemma_read_step(pred, w, db, n, x, from, ids, i);
                }
                out.push(tail(&v, c));
                proof {
                    let e = enc_vals(ix_vals(sc@, x, rs[i]));
                    assert(cur.at() =~= ih@ + (e + seq![0u8]));
                    ids = ids.push(i);
                }
            },
        }
    }
    proof {
        lemma_read_picks(pred, w, db, n, ids, rows(out@));
    }
    Ok(out)
}

// ---- in primary-key order ----

pub open spec fn rising(ks: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ks.len() ==> row_lt(#[trigger] ks[i], #[trigger] ks[j])
}

proof fn lemma_order_row(a: SRow, b: SRow, d: Seq<bool>)
    requires
        a.len() == d.len(),
        b.len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        order_cmp(a, b, d) == row_cmp(a, b),
    decreases d.len(),
{
    if d.len() > 0 {
        assert forall|i: int| 0 <= i < d.skip(1).len() implies !#[trigger] d.skip(1)[i] by {
            assert(d.skip(1)[i] == d[i + 1]);
        }
        lemma_order_row(a.skip(1), b.skip(1), d.skip(1));
    }
}

proof fn lemma_sorted_picks(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>, d: Seq<bool>)
    requires
        picks(pred, w, sc, rs, ks),
        forall|i: int| 0 <= i < ks.len() ==> (#[trigger] ks[i]).len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        picks(pred, w, sc, rs, sort(ks, d)),
        rising(sort(ks, d)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let s = sort(ks, d);
    lemma_sort(ks, d);
    assert forall|k: SRow| ks.contains(k) <==> #[trigger] s.contains(k) by {
        assert(ks.contains(k) <==> ks.to_multiset().count(k) > 0);
        assert(s.contains(k) <==> s.to_multiset().count(k) > 0);
    }
    ks.lemma_multiset_has_no_duplicates();
    s.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int| 0 <= i < s.len() implies has_key(sc, rs, #[trigger] s[i]) && s[i].len() == d.len() by {
        assert(s.contains(s[i]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == s[i];
        assert(has_key(sc, rs, ks[j]));
    }
    assert forall|j: int| 0 <= j < rs.len() implies kills(pred, w + #[trigger] rs[j]) || s.contains(key_of(sc, rs[j])) by {
        assert(ks.contains(key_of(sc, rs[j])) ==> s.contains(key_of(sc, rs[j])));
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(#[trigger] s[i], #[trigger] s[j]) by {
        assert(order_cmp(s[i], s[j], d) != Ordering::Greater);
        lemma_order_row(s[i], s[j], d);
        lemma_row_eq(s[i], s[j]);
    }
}

pub fn sort_keys(ks: Vec<Row>, np: usize, Ghost(pred): Ghost<SRExpr>, Ghost(w): Ghost<SRow>, Ghost(sc): Ghost<SSchema>, Ghost(rs): Ghost<
    Seq<SRow>,
>) -> (r: Vec<Row>)
    requires
        wide(ks@, np as nat),
        picks(pred, w, sc, rs, rows(ks@)),
    ensures
        picks(pred, w, sc, rs, rows(r@)),
        rising(rows(r@)),
{
    let mut desc: Vec<bool> = Vec::new();
    while desc.len() < np
        invariant
            desc@.len() <= np,
            forall|i: int| 0 <= i < desc@.len() ==> !#[trigger] desc@[i],
        decreases np - desc@.len(),
    {
        desc.push(false);
    }
    proof {
        lemma_sorted_picks(pred, w, sc, rs, rows(ks@), desc@);
    }
    sort_exec(ks, &desc, Ghost(np as nat))
}

/// The rows from the `i`-th on whose keys are not among `ks[t..]` are ones on which the condition does not hold; and those keys are
/// of rows from the `i`-th on.
pub open spec fn todo(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>, t: int, i: int) -> bool {
    &&& 0 <= i <= rs.len()
    &&& 0 <= t <= ks.len()
    &&& forall|l: int| t <= l < ks.len() ==> has_place(sc, rs, i, #[trigger] ks[l])
    &&& forall|j: int| i <= j < rs.len() ==> kills(pred, w + #[trigger] rs[j]) || has_turn(ks, t, key_of(sc, rs[j]))
}

pub open spec fn has_place(sc: SSchema, rs: Seq<SRow>, i: int, k: SRow) -> bool {
    exists|j: int| i <= j < rs.len() && key_of(sc, #[trigger] rs[j]) == k
}

pub open spec fn has_turn(ks: Seq<SRow>, t: int, k: SRow) -> bool {
    exists|l: int| t <= l < ks.len() && #[trigger] ks[l] == k
}

pub proof fn lemma_todo_start(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>)
    requires
        picks(pred, w, sc, rs, ks),
    ensures
        todo(pred, w, sc, rs, ks, 0, 0),
{
    assert forall|l: int| 0 <= l < ks.len() implies has_place(sc, rs, 0, #[trigger] ks[l]) by {
        assert(has_key(sc, rs, ks[l]));
    }
}

/// The next key is that of the row `j`, and nothing between is wanted.
pub proof fn lemma_todo_step(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>, t: int, i: int) -> (j: int)
    requires
        sorted_rows(sc, rs),
        rising(ks),
        todo(pred, w, sc, rs, ks, t, i),
        t < ks.len(),
    ensures
        i <= j < rs.len(),
        key_of(sc, rs[j]) == ks[t],
        forall|a: int| i <= a < j ==> kills(pred, w + #[trigger] rs[a]),
        todo(pred, w, sc, rs, ks, t + 1, j + 1),
{
    assert(has_place(sc, rs, i, ks[t]));
    let j = choose|j: int| i <= j < rs.len() && key_of(sc, #[trigger] rs[j]) == ks[t];
    assert forall|a: int| i <= a < j implies kills(pred, w + #[trigger] rs[a]) by {
        if has_turn(ks, t, key_of(sc, rs[a])) {
            let l = choose|l: int| t <= l < ks.len() && #[trigger] ks[l] == key_of(sc, rs[a]);
            lemma_row_flip(ks[t], ks[l]);
            assert(row_lt(key_of(sc, rs[a]), key_of(sc, rs[j])));
            if l > t {
                assert(row_lt(ks[t], ks[l]));
            }
        }
    }
    assert forall|l: int| t + 1 <= l < ks.len() implies has_place(sc, rs, j + 1, #[trigger] ks[l]) by {
        assert(has_place(sc, rs, i, ks[l]));
        let a = choose|a: int| i <= a < rs.len() && key_of(sc, #[trigger] rs[a]) == ks[l];
        assert(row_lt(ks[t], ks[l]));
        lemma_row_flip(ks[t], ks[l]);
        lemma_row_eq(ks[t], ks[l]);
        if a < j {
            assert(row_lt(key_of(sc, rs[a]), key_of(sc, rs[j])));
        }
        assert(a >= j + 1);
    }
    assert forall|a: int| j + 1 <= a < rs.len() implies kills(pred, w + #[trigger] rs[a]) || has_turn(ks, t + 1, key_of(sc, rs[a])) by {
        if has_turn(ks, t, key_of(sc, rs[a])) {
            let l = choose|l: int| t <= l < ks.len() && #[trigger] ks[l] == key_of(sc, rs[a]);
            if l == t {
                lemma_one_place(sc, rs, a, j);
            }
        }
    }
    j
}

/// No key is left: nor is a row that is wanted.
pub proof fn lemma_todo_end(pred: SRExpr, w: SRow, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>, i: int)
    requires
        todo(pred, w, sc, rs, ks, ks.len() as int, i),
    ensures
        forall|a: int| i <= a < rs.len() ==> kills(pred, w + #[trigger] rs[a]),
{
}

/// The row whose primary key is `k`.
pub fn fetch_row<M: OrderedMap>(m: &mut M, hd: &Vec<u8>, k: &Row, Ghost(n): Ghost<Name>, Ghost(j): Ghost<int>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Row, M::Error>)
    requires
        ready(*old(m), db),
        row_at(db, n, j),
        hd@ == head(true, n),
        vals(k@) == key_of(db[n].schema, db[n].rows[j]),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && vals(x@) == db[n].rows[j] && x@.len()
                == db[n].schema.cols.len(),
            Err(_) => broken(*final(m)),
        },
{
    let mut key = copy_bytes(hd.as_slice());
    push_vals(&mut key, k);
    proof {
        lemma_tags(n, enc_vals(vals(k@)));
        lemma_parts(m.view());
        assert(has_entry(part(m.view(), 2), key_at(db, n, j), enc_vals(db[n].rows[j])));
        assert(table_wf(db[n]));
        assert(row_ok(db[n].schema, db[n].rows[j]));
    }
    match m.get(key.as_slice()) {
        Err(e) => Err(e),
        Ok(Some(v)) => Ok(decode(v.as_slice(), Ghost(db[n].rows[j]))),
        Ok(None) => {
            assert(false);
            Ok(Vec::new())
        },
    }
}

} // verus!
