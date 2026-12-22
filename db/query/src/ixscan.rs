//! Reading a table by an index: the entries of a range, then their rows in primary-key order, as PostgreSQL's bitmap scan does.
//! So the rows come in the order of the table, whichever index was used.
use crate::ast::*;
use crate::codec::*;
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::plan::*;
#[cfg(verus_only)]
use crate::reach::*;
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

/// The next entry of the index at or after `from`: its key, and what it says. `None` when there is none.
fn next_entry<M: OrderedMap>(m: &mut Meter<M>, ih: &Vec<u8>, from: &Vec<u8>, Ghost(n): Ghost<Name>, Ghost(x): Ghost<SIndex>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Option<(Vec<u8>, Row)>, M::Error>)
    requires
        ready(*old(m), db),
        index_at(db, n, x),
        ih@ == ix_head(n, x.name),
        exists|f: Bytes| from@ == #[trigger] (ih@ + f),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && match o {
                Some((k, v)) => {
                    &&& exists|i: int|
                        {
                            &&& 0 <= i < db[n].rows.len()
                            &&& #[trigger] ahead(db, n, x, from@, i)
                            &&& k@ == entry_at(db, n, x, i)
                            &&& vals(v@) == ix_vals(db[n].schema, x, db[n].rows[i])
                        }
                    &&& forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from@, i) ==> ahead(db, n, x, k@, i)
                },
                None => forall|i: int| 0 <= i < db[n].rows.len() ==> !#[trigger] ahead(db, n, x, from@, i),
            },
            Err(_) => broken(*final(m)),
        },
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
{
    hide(stores);
    let ghost f = choose|f: Bytes| from@ == #[trigger] (ih@ + f);
    match m.seek(from.as_slice()) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                assert forall|i: int| 0 <= i < db[n].rows.len() implies !#[trigger] ahead(db, n, x, from@, i) by {
                    lemma_entry_in(m.view(), db, n, x, i);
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
            assert(ahead(db, n, x, from@, i));
            Ok(Some((k, v)))
        },
    }
}

// ---- the primary keys of a range ----

/// `ids` are the rows inside the path's bounds whose entry is before `from`; what is ahead is not below the bounds.
spec fn read_to(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>) -> bool {
    let (sc, rs) = (db[n].schema, db[n].rows);
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len() && !ahead(db, n, x, from, ids[i]) && inside(p, sc, rs[ids[i]])
    &&& forall|j: int| 0 <= j < rs.len() ==> !inside(p, sc, #[trigger] rs[j]) || ids.contains(j) || ahead(db, n, x, from, j)
    &&& forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, from, j) ==> row_cmp(p.lo, ix_vals(sc, x, rs[j])) != Ordering::Greater
}

/// `p` is a path by the index `x` of table `n`.
pub open spec fn path_at(p: SPath, db: SDb, n: Name, x: SIndex) -> bool {
    p.ix matches Some(j) && db.dom().contains(n) && 0 <= j < db[n].schema.idx.len() && x == db[n].schema.idx[j]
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

proof fn lemma_read_start(p: SPath, db: SDb, n: Name, x: SIndex)
    requires
        db_wf(db),
        path_at(p, db, n, x),
    ensures
        read_to(p, db, n, x, ix_head(n, x.name) + enc_vals(p.lo), Seq::empty()),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    let from = ix_head(n, x.name) + enc_vals(p.lo);
    assert forall|j: int| 0 <= j < rs.len() implies (row_cmp(p.lo, ix_vals(sc, x, #[trigger] rs[j])) == Ordering::Greater <==> !ahead(db, n, x, from, j)) by {
        lemma_ix_cmp(n, x.name, p.lo, ix_vals(sc, x, rs[j]));
    }
    assert forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, from, j) implies row_cmp(p.lo, ix_vals(sc, x, rs[j])) != Ordering::Greater by {
        assert(rs[j] == rs[j]);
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
proof fn lemma_read_step(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, i: int)
    requires
        db_wf(db),
        path_at(p, db, n, x),
        read_to(p, db, n, x, from, ids),
        0 <= i < db[n].rows.len(),
        ahead(db, n, x, from, i),
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> ahead(db, n, x, entry_at(db, n, x, i), j),
        !past(p.hi, ix_vals(db[n].schema, x, db[n].rows[i])),
    ensures
        read_to(p, db, n, x, entry_at(db, n, x, i) + seq![0u8], ids.push(i)),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    let k = entry_at(db, n, x, i);
    let k0 = k + seq![0u8];
    let ids2 = ids.push(i);
    assert(table_wf(db[n]));
    assert(!ids.contains(i));
    assert(inside(p, sc, rs[i]));
    assert forall|a: int| 0 <= a < ids2.len() implies 0 <= #[trigger] ids2[a] < rs.len() && !ahead(db, n, x, k0, ids2[a]) && inside(p, sc, rs[ids2[a]]) by {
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
    assert forall|j: int| 0 <= j < rs.len() implies !inside(p, sc, #[trigger] rs[j]) || ids2.contains(j) || ahead(db, n, x, k0, j) by {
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
    assert forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, k0, j) implies row_cmp(p.lo, ix_vals(sc, x, rs[j])) != Ordering::Greater by {
        let e = entry_at(db, n, x, j);
        lemma_next_key(k, e);
        lemma_bytes_trans(from, k, e);
        assert(ahead(db, n, x, from, j));
    }
}

/// All is read: `ids` are the rows inside.
spec fn read_all(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>) -> bool {
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len() && inside(p, sc, rs[ids[i]])
    &&& forall|j: int| 0 <= j < rs.len() ==> !inside(p, sc, #[trigger] rs[j]) || ids.contains(j)
}

/// What is ahead is past the upper bounds.
proof fn lemma_read_past(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, i: int)
    requires
        db_wf(db),
        path_at(p, db, n, x),
        read_to(p, db, n, x, from, ids),
        0 <= i < db[n].rows.len(),
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> ahead(db, n, x, entry_at(db, n, x, i), j),
        past(p.hi, ix_vals(db[n].schema, x, db[n].rows[i])),
    ensures
        read_all(p, db[n].schema, db[n].rows, ids),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    let a = ix_vals(sc, x, rs[i]);
    assert forall|j: int| 0 <= j < rs.len() implies !inside(p, sc, #[trigger] rs[j]) || ids.contains(j) by {
        if ahead(db, n, x, from, j) {
            let b = ix_vals(sc, x, rs[j]);
            assert(ahead(db, n, x, entry_at(db, n, x, i), j));
            lemma_entry_cmp(db, n, x, i, j);
            lemma_row_eq(a, b);
            if a != b {
                lemma_past_mono(p.hi, a, b);
            }
        }
    }
}

/// The primary keys of rows.
pub open spec fn keys_of(sc: SSchema, rs: Seq<SRow>) -> Seq<SRow> {
    rs.map_values(|r: SRow| key_of(sc, r))
}

/// The same elements, once each in `a`.
spec fn same_ones(a: Seq<SRow>, b: Seq<SRow>) -> bool {
    &&& a.no_duplicates()
    &&& forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < b.len() ==> a.contains(#[trigger] b[i])
}

/// The keys read so far are keys of rows that are wanted.
proof fn lemma_read_keys(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, ks: Seq<SRow>)
    requires
        sorted_rows(sc, rs),
        ids.no_duplicates(),
        forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len() && inside(p, sc, rs[ids[i]]),
        ks.len() == ids.len(),
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] ks[i] == key_of(sc, rs[ids[i]]),
    ensures
        ks.no_duplicates(),
        forall|i: int| 0 <= i < ks.len() ==> keys_of(sc, wanted(p, sc, rs)).contains(#[trigger] ks[i]),
        ks.len() <= wanted(p, sc, rs).len(),
{
    let want = keys_of(sc, wanted(p, sc, rs));
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        if ks[i] == ks[j] {
            lemma_one_place(sc, rs, ids[i], ids[j]);
        }
    }
    assert forall|i: int| 0 <= i < ks.len() implies want.contains(#[trigger] ks[i]) by {
        let l = lemma_wanted_has(p, sc, rs, ids[i]);
        assert(want[l] == ks[i]);
    }
    broadcast use Seq::to_set_ensures;

    ks.unique_seq_to_set();
    want.lemma_cardinality_of_set();
    assert(ks.to_set().subset_of(want.to_set()));
    vstd::set_lib::lemma_len_subset(ks.to_set(), want.to_set());
}

proof fn lemma_read_same(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, ks: Seq<SRow>)
    requires
        sorted_rows(sc, rs),
        read_all(p, sc, rs, ids),
        ks.len() == ids.len(),
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] ks[i] == key_of(sc, rs[ids[i]]),
    ensures
        same_ones(ks, keys_of(sc, wanted(p, sc, rs))),
{
    let want = keys_of(sc, wanted(p, sc, rs));
    lemma_read_keys(p, sc, rs, ids, ks);
    assert forall|l: int| 0 <= l < want.len() implies ks.contains(#[trigger] want[l]) by {
        let j = lemma_wanted_from(p, sc, rs, l);
        assert(ids.contains(j));
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == j;
        assert(ks[i] == want[l]);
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

/// What reading the entries costs, `k` of them.
pub open spec fn entries_cost(k: nat) -> Cost {
    Cost { reads: k + 1, writes: 0, cmps: sort_cost(k), peak: 0 }
}

/// The primary keys of the rows inside the bounds of the path `p` by an index, in order.
pub fn read_index<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, p: &Path, j: usize, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Vec<Row>, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        j < sc@.idx.len(),
        p.ix == Some(j),
        p.hi@.len() <= sc@.idx[j as int].cols.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let want = wanted(p@, sc@, db[n].rows);
            &&& spent(old(m).work(), final(m).work(), entries_cost(want.len()), want.len(), r is Ok)
            &&& match r {
                Ok(ks) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& rows(ks@) == keys_of(sc@, want)
                },
                Err(_) => broken(*final(m)),
            }
        }),
{
    hide(stores);
    hide(db_wf);
    hide(read_to);
    hide(read_all);
    hide(ix_vals);
    hide(past);
    hide(inside);
    hide(sort_cost);
    let ghost x = sc@.idx[j as int];
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost w0 = m.work();
    let ghost want = wanted(p@, sc@, rs);
    let c = sc.idx[j].cols.len();
    assert(x == sc.idx@[j as int]@);
    assert(sc@.idx.contains(x));
    let ih = ix_head_exec(hd, &sc.idx[j].name, Ghost(n));
    let mut from = copy_bytes(ih.as_slice());
    push_vals(&mut from, &p.lo);
    let mut out: Vec<Row> = Vec::new();
    let ghost mut ids: Seq<int> = Seq::empty();
    proof {
        assert(db_wf(db)) by {
            reveal(stores);
        }
        assert(table_wf(db[n])) by {
            reveal(db_wf);
        }
        lemma_read_start(p@, db, n, x);
    }
    loop
        invariant_except_break
            m.work().reads == w0.reads + ids.len(),
        invariant
            ready(*m, db),
            w0 == old(m).work(),
            db_wf(db),
            sorted_rows(sc@, rs),
            m.base() == old(m).base(),
            m.view() == view0,
            index_at(db, n, x),
            path_at(p@, db, n, x),
            db[n].schema == sc@,
            rs == db[n].rows,
            want == wanted(p@, sc@, rs),
            c == x.cols.len(),
            p.hi@.len() <= c,
            ih@ == ix_head(n, x.name),
            exists|f: Bytes| from@ == #[trigger] (ih@ + f),
            wide(out@, sc@.pk.len()),
            out@.len() == ids.len() <= want.len(),
            forall|i: int| 0 <= i < out@.len() ==> vals(#[trigger] out@[i]@) == key_of(sc@, rs[ids[i]]),
            read_to(p@, db, n, x, from@, ids),
            m.work().writes == w0.writes,
            m.work().cmps == w0.cmps,
            m.work().held == w0.held + ids.len(),
            w0.peak <= m.work().peak <= most(w0.peak, w0.held + ids.len()),
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            wide(out@, sc@.pk.len()),
            out@.len() == ids.len(),
            forall|i: int| 0 <= i < out@.len() ==> vals(#[trigger] out@[i]@) == key_of(sc@, rs[ids[i]]),
            read_all(p@, sc@, rs, ids),
            m.work().reads == w0.reads + ids.len() + 1,
            m.work().writes == w0.writes,
            m.work().cmps == w0.cmps,
            m.work().held == w0.held + ids.len(),
            w0.peak <= m.work().peak <= most(w0.peak, w0.held + ids.len()),
        decreases want.len() - ids.len(),
    {
        match next_entry(m, &ih, &from, Ghost(n), Ghost(x), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    reveal(read_to);
                    reveal(read_all);
                }
                break;
            },
            Ok(Some((k, v))) => {
                let ghost i = choose|i: int|
                    {
                        &&& 0 <= i < rs.len()
                        &&& #[trigger] ahead(db, n, x, from@, i)
                        &&& k@ == entry_at(db, n, x, i)
                        &&& vals(v@) == ix_vals(sc@, x, rs[i])
                    };
                proof {
                    reveal(ix_vals);
                    assert(vals(v@).skip(c as int) =~= key_of(sc@, rs[i]));
                    assert(vals(v@).len() == c + sc@.pk.len());
                }
                if entry_past(&p.hi, &v, Ghost(c as int)) {
                    proof {
                        lemma_read_past(p@, db, n, x, from@, ids, i);
                    }
                    break;
                }
                proof {
                    lemma_read_step(p@, db, n, x, from@, ids, i);
                }
                out.push(tail(&v, c));
                m.hold(Ghost(1));
                from = k;
                let ghost k0 = from@;
                from.push(0);
                proof {
                    assert(from@ =~= k0 + seq![0u8]);
                    let e = enc_vals(ix_vals(sc@, x, rs[i]));
                    assert(from@ =~= ih@ + (e + seq![0u8]));
                    ids = ids.push(i);
                    reveal(read_to);
                    lemma_read_keys(p@, sc@, rs, ids, rows(out@));
                }
            },
        }
    }
    proof {
        lemma_read_same(p@, sc@, rs, ids, rows(out@));
        lemma_wanted_sorted(p@, sc@, rs);
    }
    let mut t = Tally::new();
    let out = sort_keys(&mut t, out, sc.pk.len(), Ghost(sc@), Ghost(want));
    m.compared(Ghost(t.n()));
    assert(rows(out@).len() == out@.len() == want.len());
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

/// Two rising sequences of the same elements are one.
proof fn lemma_same_rising(a: Seq<SRow>, b: Seq<SRow>)
    requires
        rising(a),
        rising(b),
        forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i]),
        forall|i: int| 0 <= i < b.len() ==> a.contains(#[trigger] b[i]),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(a.contains(b[0]));
        }
        assert(a =~= b);
    } else {
        let (n, k) = (a.len() - 1, b.len() - 1);
        assert(b.contains(a[n]));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[n];
        assert(a.contains(b[k]));
        let i = choose|i: int| 0 <= i < a.len() && a[i] == b[k];
        if a[n] != b[k] {
            assert(row_lt(b[j], b[k]));
            assert(row_lt(a[i], a[n]));
            lemma_row_flip(a[n], b[k]);
        }
        lemma_rising_shorter(a, b);
        lemma_rising_shorter(b, a);
        lemma_same_rising(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(a[n]));
        assert(b =~= b.drop_last().push(b[k]));
    }
}

proof fn lemma_rising_shorter(a: Seq<SRow>, b: Seq<SRow>)
    requires
        a.len() > 0,
        b.len() > 0,
        a.last() == b.last(),
        rising(a),
        forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i]),
    ensures
        rising(a.drop_last()),
        forall|i: int| 0 <= i < a.len() - 1 ==> b.drop_last().contains(#[trigger] a.drop_last()[i]),
{
    let (u, v) = (a.drop_last(), b.drop_last());
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies row_lt(#[trigger] u[i], #[trigger] u[j]) by {
        assert(u[i] == a[i] && u[j] == a[j]);
    }
    assert forall|i: int| 0 <= i < u.len() implies v.contains(#[trigger] u[i]) by {
        assert(b.contains(a[i]));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
        assert(row_lt(a[i], a[a.len() - 1]));
        lemma_row_eq(a[i], a[i]);
        assert(j != b.len() - 1);
        assert(v[j] == u[i]);
    }
}

proof fn lemma_sorted_keys(ks: Seq<SRow>, want: Seq<SRow>, d: Seq<bool>)
    requires
        same_ones(ks, want),
        rising(want),
        forall|i: int| 0 <= i < ks.len() ==> (#[trigger] ks[i]).len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        sort(ks, d) == want,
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
    assert forall|i: int| 0 <= i < s.len() implies want.contains(#[trigger] s[i]) && s[i].len() == d.len() by {
        assert(s.contains(s[i]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == s[i];
        assert(want.contains(ks[j]));
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(#[trigger] s[i], #[trigger] s[j]) by {
        assert(order_cmp(s[i], s[j], d) != Ordering::Greater);
        lemma_order_row(s[i], s[j], d);
        lemma_row_eq(s[i], s[j]);
    }
    lemma_same_rising(s, want);
}

fn sort_keys(t: &mut Tally, ks: Vec<Row>, np: usize, Ghost(sc): Ghost<SSchema>, Ghost(want): Ghost<Seq<SRow>>) -> (r: Vec<Row>)
    requires
        wide(ks@, np as nat),
        same_ones(rows(ks@), keys_of(sc, want)),
        sorted_rows(sc, want),
    ensures
        rows(r@) == keys_of(sc, want),
        r@.len() == ks@.len(),
        old(t).n() <= final(t).n() <= old(t).n() + sort_cost(want.len()),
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
        lemma_sorted_keys(rows(ks@), keys_of(sc, want), desc@);
        lemma_sort(rows(ks@), desc@);
        assert(rows(ks@).len() == ks@.len());
    }
    sort_exec(t, ks, &desc, Ghost(np as nat))
}

/// The row whose primary key is `k`.
pub fn fetch_row<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, k: &Row, Ghost(n): Ghost<Name>, Ghost(j): Ghost<int>, Ghost(db): Ghost<SDb>) -> (r:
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
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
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
