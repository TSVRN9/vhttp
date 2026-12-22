//! Reading a table by an index: the entries of a range, then their rows in primary-key order, as PostgreSQL's bitmap scan does.
//! So the rows come in the order of the table, whichever index was used.
use crate::ast::*;
use crate::codec::*;
use crate::cursor::*;
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::plan::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::schema::*;
use crate::sem::*;
use crate::slots::*;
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

/// Where the entry of the `i`-th row is.
pub open spec fn spot_at(db: SDb, n: Name, x: SIndex, i: int) -> Spot {
    ix_spot(n, db[n].schema, x, db[n].rows[i])
}

/// What the entry of the `i`-th row says.
pub open spec fn says(db: SDb, n: Name, x: SIndex, i: int) -> SRow {
    ix_vals(db[n].schema, x, db[n].rows[i])
}

/// The key of the `i`-th row's entry is not before `from`.
pub open spec fn ahead(db: SDb, n: Name, x: SIndex, from: Bytes, i: int) -> bool {
    bytes_cmp(from, spot_at(db, n, x, i).0) != Ordering::Greater
}

/// What lies between two strings that start with `h` starts with `h`.
pub proof fn lemma_between(h: Bytes, f: Bytes, g: Bytes, k: Bytes)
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

/// The entry of a row is in the map, in the list `ts` under its key.
pub proof fn lemma_entry_in(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, i: int)
    requires
        stores(m, db),
        index_at(db, n, x),
        0 <= i < db[n].rows.len(),
    ensures
        known_spots(db)(spot_at(db, n, x, i)),
        m.dom().contains(spot_at(db, n, x, i).0),
{
    reveal(stores);
    lemma_parts(m);
    let (b, t) = spot_at(db, n, x, i);
    assert(db[n].rows.contains(db[n].rows[i]));
    assert(ix_of(db, n, x, db[n].rows[i]));
    assert(ix_known(db, (b, t)));
    assert(known_spots(db)((b, t)));
    assert(part(m, 1).dom().contains(b));
}

/// The list under a key of the index.
pub proof fn lemma_slot(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, s: Bytes) -> (ts: Seq<Bytes>)
    requires
        stores(m, db),
        m.dom().contains(ix_head(n, x.name) + s),
    ensures
        lists(m[ix_head(n, x.name) + s], ix_head(n, x.name) + s, known_spots(db), ts),
{
    reveal(stores);
    let b = ix_head(n, x.name) + s;
    lemma_ix_head(n, x.name);
    lemma_parts(m);
    assert(part(m, 1).dom().contains(b));
    choose|ts: Seq<Bytes>| #[trigger] lists(part(m, 1)[b], b, known_spots(db), ts)
}

/// An entry under an index's head is that of a row, and says what the key and the tail say.
pub proof fn lemma_entry_known(db: SDb, n: Name, x: SIndex, s: Bytes, t: Bytes) -> (i: int)
    requires
        db_wf(db),
        index_at(db, n, x),
        known_spots(db)((ix_head(n, x.name) + s, t)),
    ensures
        0 <= i < db[n].rows.len(),
        spot_at(db, n, x, i) == (ix_head(n, x.name) + s, t),
        s.len() <= CUT <==> t.len() == 0,
        s.len() <= CUT ==> enc_vals(says(db, n, x, i)) == s,
        s.len() > CUT ==> enc_vals(says(db, n, x, i)) == s.take(CUT as int) + t,
{
    reveal(db_wf);
    reveal(stores);
    let h = ix_head(n, x.name);
    let b = (h + s, t);
    let (n2, y, r) = choose|n2: Name, y: SIndex, r: SRow| #[trigger]
        ix_of(db, n2, y, r) && b == ix_spot(n2, db[n2].schema, y, r);
    let (h2, e, by) = (ix_head(n2, y.name), enc_vals(ix_vals(db[n2].schema, y, r)), ix_by(db[n2].schema, y, r));
    lemma_spot_key(h2, e, by);
    lemma_ix_head_of(n, x.name, s, n2, y.name, b.0.skip(h2.len() as int));
    assert(table_wf(db[n]));
    lemma_same_index(db[n].schema, x, y);
    assert(b.0.skip(h.len() as int) =~= s);
    choose|i: int| 0 <= i < db[n].rows.len() && db[n].rows[i] == r
}

/// What a key says of its entry, up to the cut.
proof fn lemma_key_cut(db: SDb, n: Name, x: SIndex, i: int) -> (s: Bytes)
    ensures
        spot_at(db, n, x, i).0 == ix_head(n, x.name) + s,
        front(s) == front(enc_vals(says(db, n, x, i))),
{
    let h = ix_head(n, x.name);
    lemma_spot_key(h, enc_vals(says(db, n, x, i)), ix_by(db[n].schema, x, db[n].rows[i]));
    spot_at(db, n, x, i).0.skip(h.len() as int)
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
        let s = lemma_key_cut(db, n, x, i);
        lemma_between(h, f, s, k);
    }
}

/// From a key on that is past `stop` all are.
proof fn lemma_all_past(db: SDb, n: Name, x: SIndex, from: Bytes, s: Bytes, stop: Bytes)
    requires
        forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) ==> ahead(db, n, x, ix_head(n, x.name) + s, i),
        before(stop, s),
        stop.len() <= CUT,
    ensures
        forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) ==> before(stop, enc_vals(says(db, n, x, i))),
{
    let h = ix_head(n, x.name);
    assert forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) implies before(stop, enc_vals(says(db, n, x, i))) by {
        assert(ahead(db, n, x, h + s, i));
        let t = lemma_key_cut(db, n, x, i);
        lemma_prefix(h, s, t);
        lemma_before_mono(stop, s, t);
        lemma_cut_cmp(stop, t, enc_vals(says(db, n, x, i)));
    }
}

/// `at` are the rows whose entries are under the key `k`, and `vs` what the entries say.
pub open spec fn slot_at(db: SDb, n: Name, x: SIndex, k: Bytes, at: Seq<int>, vs: Seq<Row>) -> bool {
    &&& at.len() == vs.len()
    &&& at.no_duplicates()
    &&& forall|a: int| 0 <= a < at.len() ==> 0 <= #[trigger] at[a] < db[n].rows.len() && spot_at(db, n, x, at[a]).0 == k && vals(vs[a]@)
        == says(db, n, x, at[a])
    &&& forall|i: int| 0 <= i < db[n].rows.len() && (#[trigger] spot_at(db, n, x, i)).0 == k ==> at.contains(i)
}

/// All of a list is read.
proof fn lemma_slot_read(m: Map<Bytes, Bytes>, db: SDb, n: Name, x: SIndex, k: Bytes, ts: Seq<Bytes>, at: Seq<int>, vs: Seq<Row>)
    requires
        stores(m, db),
        index_at(db, n, x),
        lists(m[k], k, known_spots(db), ts),
        at.len() == ts.len() == vs.len(),
        forall|a: int| 0 <= a < at.len() ==> 0 <= #[trigger] at[a] < db[n].rows.len() && spot_at(db, n, x, at[a]) == (k, ts[a]) && vals(vs[a]@)
            == says(db, n, x, at[a]),
    ensures
        slot_at(db, n, x, k, at, vs),
{
    reveal(db_wf);
    reveal(stores);
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    assert forall|a: int, b: int| 0 <= a < b < at.len() implies at[a] != at[b] by {
        assert(bytes_lt(ts[a], ts[b]));
        lemma_bytes_eq(ts[a], ts[b]);
    }
    assert forall|i: int| 0 <= i < rs.len() && (#[trigger] spot_at(db, n, x, i)).0 == k implies at.contains(i) by {
        let t = spot_at(db, n, x, i).1;
        lemma_entry_in(m, db, n, x, i);
        assert(known_spots(db)((k, t)));
        assert(ts.contains(t));
        let a = choose|a: int| 0 <= a < ts.len() && ts[a] == t;
        assert(spot_at(db, n, x, at[a]) == (k, t));
        lemma_spot_same(n, sc, x, rs[i], n, sc, x, rs[at[a]]);
        lemma_ix_same(n, sc, x, rs[i], n, sc, x, rs[at[a]]);
        lemma_one_place(sc, rs, i, at[a]);
    }
}

/// What is under the head of an index and not before the `cap` of `stop` is past `stop`: a cursor that ends there misses nothing.
proof fn lemma_stop_cap(h: Bytes, stop: Bytes, s: Bytes)
    requires
        cap(h + stop) matches Some(t) && !bytes_lt(h + s, t),
    ensures
        before(stop, s),
{
    if !before(stop, s) {
        let p = h + stop;
        let t = cap(p)->0;
        let z = lemma_not_before(stop, s);
        lemma_cap(p, p);
        assert(p =~= p + Seq::<u8>::empty());
        assert(h + (stop + z) =~= p + z);
        lemma_cap(p, p + z);
        lemma_bytes_flip(stop + z, s);
        lemma_prefix(h, s, stop + z);
        lemma_bytes_flip(h + s, t);
        lemma_bytes_trans(h + s, p + z, t);
        lemma_bytes_flip(p + z, t);
    }
}

/// The entries under the first key at or after `cur.at()`; `None` when there is none, or the key is past `stop`, where `cur` ends.
#[verifier::spinoff_prover]
fn next_slot<M: OrderedMap>(
    m: &mut Meter<M>,
    ih: &Vec<u8>,
    cur: &mut Cursor,
    stop: &Vec<u8>,
    Ghost(n): Ghost<Name>,
    Ghost(x): Ghost<SIndex>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Option<(Vec<u8>, Pile<Row>, Ghost<Seq<int>>)>, M::Error>)
    requires
        ready(*old(m), db),
        index_at(db, n, x),
        ih@ == ix_head(n, x.name),
        exists|f: Bytes| old(cur).at() == #[trigger] (ih@ + f),
        old(cur).good(old(m).view()),
        old(cur).to() == cap(ih@ + stop@),
        stop@.len() <= CUT,
    ensures
        final(m).base() == old(m).base(),
        final(cur).to() == old(cur).to(),
        match r {
            Ok(o) => ready(*final(m), db) && final(m).view() == old(m).view() && final(cur).good(final(m).view()) && match o {
                Some((k, vs, at)) => {
                    &&& slot_at(db, n, x, k@, at@, vs@)
                    &&& at@.len() == vs@.len() > 0
                    &&& final(cur).at() == k@ + seq![0u8]
                    &&& exists|s: Bytes| k@ == #[trigger] (ih@ + s)
                    &&& bytes_cmp(old(cur).at(), k@) != Ordering::Greater
                    &&& forall|a: int| 0 <= a < at@.len() ==> !before(stop@, enc_vals(says(db, n, x, #[trigger] at@[a])))
                    &&& forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, old(cur).at(), i) ==> ahead(db, n, x, k@, i)
                },
                None => forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, old(cur).at(), i) ==> before(
                    stop@,
                    enc_vals(says(db, n, x, i)),
                ),
            },
            Err(_) => broken(*final(m)),
        },
        // the rows of the slot are held
        final(m).work() == ({
            let w = old(m).work();
            match r {
                Ok(Some((_, vs, _))) => Work { reads: w.reads + 1, held: w.held + vs@.len(), peak: most(w.peak, w.held + vs@.len()), ..w },
                _ => Work { reads: w.reads + 1, ..w },
            }
        }),
{
    hide(spot_at);
    hide(says);
    hide(known_spots);
    let ghost from = cur.at();
    let ghost f = choose|f: Bytes| from == #[trigger] (ih@ + f);
    match cur.next(m) {
        Err(e) => Err(e),
        Ok(None) => {
            proof {
                assert forall|i: int| 0 <= i < db[n].rows.len() && #[trigger] ahead(db, n, x, from, i) implies before(
                    stop@,
                    enc_vals(says(db, n, x, i)),
                ) by {
                    lemma_entry_in(m.view(), db, n, x, i);
                    assert(!between(spot_at(db, n, x, i).0, from, cur.to()));
                    let t = lemma_key_cut(db, n, x, i);
                    lemma_stop_cap(ih@, stop@, t);
                    lemma_cut_cmp(stop@, t, enc_vals(says(db, n, x, i)));
                }
            }
            Ok(None)
        },
        Ok(Some((k, v))) => {
            proof {
                lemma_entry_found(m.view(), db, n, x, f, k@);
            }
            if !starts_with(&k, ih) {
                return Ok(None);
            }
            let ghost s = choose|s: Bytes| k@ == #[trigger] (ih@ + s);
            assert(k@.skip(ih@.len() as int) =~= s);
            if before_exec(stop, &k, ih.len()) {
                proof {
                    lemma_all_past(db, n, x, from, s, stop@);
                }
                return Ok(None);
            }
            let ghost ts = lemma_slot(m.view(), db, n, x, s);
            let Tracked(mut places) = m.take(Ghost(ts.len()));
            let (vs, at) = read_slot(ih, &k, &v, Ghost(m.view()), Ghost(s), Ghost(ts), Ghost(n), Ghost(x), Ghost(db), Tracked(&mut places));
            proof {
                assert forall|a: int| 0 <= a < at@.len() implies !before(stop@, enc_vals(says(db, n, x, #[trigger] at@[a]))) by {
                    let t = lemma_key_cut(db, n, x, at@[a]);
                    assert(ih@ + t == ih@ + s);
                    assert(t =~= (ih@ + t).skip(ih@.len() as int));
                    lemma_cut_cmp(stop@, s, enc_vals(says(db, n, x, at@[a])));
                }
            }
            Ok(Some((k, vs, at)))
        },
    }
}

#[verifier::spinoff_prover]
fn read_slot(
    ih: &Vec<u8>,
    k: &Vec<u8>,
    v: &Vec<u8>,
    Ghost(m): Ghost<Map<Bytes, Bytes>>,
    Ghost(s): Ghost<Bytes>,
    Ghost(ts): Ghost<Seq<Bytes>>,
    Ghost(n): Ghost<Name>,
    Ghost(x): Ghost<SIndex>,
    Ghost(db): Ghost<SDb>,
    Tracked(p): Tracked<&mut Room>,
) -> (r: (Pile<Row>, Ghost<Seq<int>>))
    requires
        old(p).n() >= ts.len(),
        stores(m, db),
        index_at(db, n, x),
        ih@ == ix_head(n, x.name),
        k@ == ih@ + s,
        m[k@] == v@,
        lists(v@, k@, known_spots(db), ts),
    ensures
        slot_at(db, n, x, k@, r.1@, r.0@),
        r.1@.len() > 0,
        r.1@.len() == ts.len(),
{
    hide(spot_at);
    hide(says);
    hide(known_spots);
    let mut vs: Pile<Row> = Pile::new();
    let ghost mut at: Seq<int> = Seq::empty();
    assert(k@.skip(ih@.len() as int) =~= s);
    proof {
        assert(db_wf(db)) by {
            reveal(stores);
        }
        assert(ts.contains(ts[0]));
        let i = lemma_entry_known(db, n, x, s, ts[0]);
    }
    if k.len() - ih.len() <= CUT {
        proof {
            assert forall|a: int| 0 <= a < ts.len() implies ts[a].len() == 0 by {
                assert(ts.contains(ts[a]));
                let i = lemma_entry_known(db, n, x, s, ts[a]);
            }
            if ts.len() > 1 {
                assert(bytes_lt(ts[0], ts[1]));
            }
            let i = lemma_entry_known(db, n, x, s, ts[0]);
            at = seq![i];
        }
        let w = decode(vstd::slice::slice_subrange(k.as_slice(), ih.len(), k.len()), Ghost(says(db, n, x, at[0])));
        vs.push(w, Tracked(p));
        proof {
            lemma_slot_read(m, db, n, x, k@, ts, at, vs@);
        }
        return (vs, Ghost(at));
    }
    assert(ts != seq![Seq::<u8>::empty()]);
    let tails = read_tails(v, Ghost(ts));
    let mut j = 0;
    while j < tails.len()
        invariant
            j <= tails@.len() == ts.len(),
            p.n() >= ts.len() - j,
            all_texts(tails@),
            tailsv(tails@) == ts,
            db_wf(db),
            index_at(db, n, x),
            ih@ == ix_head(n, x.name),
            k@ == ih@ + s,
            s == k@.skip(ih@.len() as int),
            s.len() > CUT,
            lists(v@, k@, known_spots(db), ts),
            at.len() == vs@.len() == j,
            forall|a: int| 0 <= a < j ==> 0 <= #[trigger] at[a] < db[n].rows.len() && spot_at(db, n, x, at[a]) == (k@, ts[a])
                && vals(vs@[a]@) == says(db, n, x, at[a]),
        decreases tails@.len() - j,
    {
        assert(vals(tails@)[j as int] is Text);
        assert(ts[j as int] == vals(tails@)[j as int]->Text_0);
        if let Val::Text(t) = &tails[j] {
            assert(ts.contains(ts[j as int]));
            let ghost i = lemma_entry_known(db, n, x, s, t@);
            let e = whole_exec(k, ih.len(), t);
            let w = decode(e.as_slice(), Ghost(says(db, n, x, i)));
            vs.push(w, Tracked(p));
            proof {
                at = at.push(i);
            }
        }
        j += 1;
    }
    proof {
        lemma_slot_read(m, db, n, x, k@, ts, at, vs@);
    }
    (vs, Ghost(at))
}

// ---- the primary keys of a range ----

/// `ids` are the rows near the path's bounds whose key is before `from`; what is ahead is not below the bounds.
spec fn read_to(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>) -> bool {
    let (sc, rs) = (db[n].schema, db[n].rows);
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 <= #[trigger] ids[i] < rs.len() && !ahead(db, n, x, from, ids[i]) && near(p, sc, rs[ids[i]])
    &&& forall|j: int| 0 <= j < rs.len() ==> !near(p, sc, #[trigger] rs[j]) || ids.contains(j) || ahead(db, n, x, from, j)
    &&& forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, from, j) ==> bytes_cmp(front(enc_vals(p.lo)), enc_vals(says(db, n, x, j)))
        != Ordering::Greater
}

/// `got` are those of `ids` that are inside the bounds.
spec fn picked(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, got: Seq<int>) -> bool {
    &&& got.no_duplicates()
    &&& got.len() <= ids.len()
    &&& forall|i: int| 0 <= i < got.len() ==> ids.contains(#[trigger] got[i]) && 0 <= got[i] < rs.len() && inside(p, sc, rs[got[i]])
    &&& forall|i: int| 0 <= i < ids.len() ==> !inside(p, sc, rs[#[trigger] ids[i]]) || got.contains(ids[i])
}

proof fn lemma_pick(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, got: Seq<int>, i: int)
    requires
        picked(p, sc, rs, ids, got),
        !ids.contains(i),
        0 <= i < rs.len(),
    ensures
        picked(p, sc, rs, ids.push(i), if inside(p, sc, rs[i]) { got.push(i) } else { got }),
{
    let ids2 = ids.push(i);
    let got2 = if inside(p, sc, rs[i]) { got.push(i) } else { got };
    assert forall|a: int| 0 <= a < got2.len() implies ids2.contains(#[trigger] got2[a]) && 0 <= got2[a] < rs.len() && inside(p, sc, rs[got2[a]]) by {
        if a < got.len() {
            assert(ids.contains(got[a]));
            let b = choose|b: int| 0 <= b < ids.len() && ids[b] == got[a];
            assert(ids2[b] == got[a]);
        } else {
            assert(ids2[ids.len() as int] == i);
        }
    }
    assert forall|a: int, b: int| 0 <= a < got2.len() && 0 <= b < got2.len() && a != b implies got2[a] != got2[b] by {
        if a < got.len() {
            assert(ids.contains(got[a]));
        }
        if b < got.len() {
            assert(ids.contains(got[b]));
        }
    }
    assert forall|a: int| 0 <= a < ids2.len() implies !inside(p, sc, rs[#[trigger] ids2[a]]) || got2.contains(ids2[a]) by {
        if a < ids.len() {
            assert(ids2[a] == ids[a]);
            if inside(p, sc, rs[ids[a]]) {
                assert(got.contains(ids[a]));
                let b = choose|b: int| 0 <= b < got.len() && got[b] == ids[a];
                assert(got2[b] == ids[a]);
            }
        } else if inside(p, sc, rs[i]) {
            assert(got2[got.len() as int] == i);
        }
    }
}

/// `p` is a path by the index `x` of table `n`.
pub open spec fn path_at(p: SPath, db: SDb, n: Name, x: SIndex) -> bool {
    p.ix matches Some(j) && db.dom().contains(n) && 0 <= j < db[n].schema.idx.len() && x == db[n].schema.idx[j]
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
        read_to(p, db, n, x, ix_head(n, x.name) + front(enc_vals(p.lo)), Seq::empty()),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    let c = front(enc_vals(p.lo));
    let h = ix_head(n, x.name);
    assert forall|j: int| 0 <= j < rs.len() implies (bytes_cmp(c, enc_vals(ix_vals(sc, x, #[trigger] rs[j]))) == Ordering::Greater <==> !ahead(
        db,
        n,
        x,
        h + c,
        j,
    )) by {
        let s = lemma_key_cut(db, n, x, j);
        lemma_prefix(h, c, s);
        lemma_cut_first(enc_vals(p.lo));
        lemma_cut_cmp(c, s, enc_vals(ix_vals(sc, x, rs[j])));
    }
    assert forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, h + c, j) implies bytes_cmp(c, enc_vals(says(db, n, x, j)))
        != Ordering::Greater by {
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

/// The rows `at`, whose entries are under the first key at or after `from`, are read.
#[verifier::spinoff_prover]
proof fn lemma_read_step(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, k: Bytes, at: Seq<int>, vs: Seq<Row>)
    requires
        db_wf(db),
        path_at(p, db, n, x),
        read_to(p, db, n, x, from, ids),
        slot_at(db, n, x, k, at, vs),
        bytes_cmp(from, k) != Ordering::Greater,
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> ahead(db, n, x, k, j),
        forall|a: int| 0 <= a < at.len() ==> !before(front(enc_vals(p.hi)), enc_vals(says(db, n, x, #[trigger] at[a]))),
    ensures
        read_to(p, db, n, x, k + seq![0u8], ids + at),
        forall|a: int| 0 <= a < at.len() ==> !ids.contains(#[trigger] at[a]),
{
    hide(spot_at);
    let (sc, rs) = (db[n].schema, db[n].rows);
    let k0 = k + seq![0u8];
    let ids2 = ids + at;
    assert forall|a: int| 0 <= a < at.len() implies ahead(db, n, x, from, #[trigger] at[a]) && !ids.contains(at[a]) by {
    }
    assert forall|a: int| 0 <= a < ids2.len() implies 0 <= #[trigger] ids2[a] < rs.len() && !ahead(db, n, x, k0, ids2[a]) && near(p, sc, rs[ids2[a]]) by {
        let e = spot_at(db, n, x, ids2[a]).0;
        lemma_next_key(k, e);
        if a < ids.len() {
            assert(ids2[a] == ids[a]);
            if bytes_lt(k, e) {
                lemma_bytes_trans(from, k, e);
            }
        } else {
            assert(ids2[a] == at[a - ids.len()]);
            assert(says(db, n, x, ids2[a]) == path_key(p, sc, rs[ids2[a]]));
            lemma_bytes_eq(k, k);
        }
    }
    assert forall|a: int, b: int| 0 <= a < ids2.len() && 0 <= b < ids2.len() && a != b implies ids2[a] != ids2[b] by {
        if a < ids.len() && b >= ids.len() {
            assert(ids2[b] == at[b - ids.len()]);
            assert(ids.contains(ids[a]));
        }
        if b < ids.len() && a >= ids.len() {
            assert(ids2[a] == at[a - ids.len()]);
            assert(ids.contains(ids[b]));
        }
    }
    assert forall|j: int| 0 <= j < rs.len() implies !near(p, sc, #[trigger] rs[j]) || ids2.contains(j) || ahead(db, n, x, k0, j) by {
        if ids.contains(j) {
            let a = choose|a: int| 0 <= a < ids.len() && ids[a] == j;
            assert(ids2[a] == j);
        } else if ahead(db, n, x, from, j) {
            let e = spot_at(db, n, x, j).0;
            assert(ahead(db, n, x, k, j));
            lemma_next_key(k, e);
            lemma_bytes_eq(k, e);
            if k == e {
                assert(at.contains(j));
                let a = choose|a: int| 0 <= a < at.len() && at[a] == j;
                assert(ids2[ids.len() + a] == j);
            }
        }
    }
    assert forall|j: int| 0 <= j < rs.len() && #[trigger] ahead(db, n, x, k0, j) implies bytes_cmp(front(enc_vals(p.lo)), enc_vals(says(db, n, x, j)))
        != Ordering::Greater by {
        let e = spot_at(db, n, x, j).0;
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
proof fn lemma_read_past(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>, got: Seq<int>)
    requires
        path_at(p, db, n, x),
        read_to(p, db, n, x, from, ids),
        picked(p, db[n].schema, db[n].rows, ids, got),
        forall|j: int| 0 <= j < db[n].rows.len() && #[trigger] ahead(db, n, x, from, j) ==> before(front(enc_vals(p.hi)), enc_vals(says(db, n, x, j))),
    ensures
        read_all(p, db[n].schema, db[n].rows, got),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert forall|j: int| 0 <= j < rs.len() implies !inside(p, sc, #[trigger] rs[j]) || got.contains(j) by {
        lemma_near(p, sc, rs[j]);
        if ids.contains(j) {
            let a = choose|a: int| 0 <= a < ids.len() && ids[a] == j;
            assert(ids[a] == j);
        } else if near(p, sc, rs[j]) {
            assert(ahead(db, n, x, from, j));
            assert(says(db, n, x, j) == path_key(p, sc, rs[j]));
        }
    }
}

proof fn lemma_read_few(p: SPath, db: SDb, n: Name, x: SIndex, from: Bytes, ids: Seq<int>)
    requires
        read_to(p, db, n, x, from, ids),
    ensures
        ids.len() <= reached(p, db[n].schema, db[n].rows),
{
    broadcast use Seq::to_set_ensures;

    let rs = db[n].rows;
    ids.unique_seq_to_set();
    assert forall|i: int| #[trigger] ids.to_set().contains(i) implies 0 <= i < rs.len() && near(p, db[n].schema, rs[i]) by {
        let a = choose|a: int| 0 <= a < ids.len() && ids[a] == i;
        assert(ids[a] == i);
    }
    lemma_reached_most(p, db[n].schema, rs, 0, ids.to_set());
    assert(rs.skip(0) =~= rs);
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

/// What reading `e` entries costs, when `k` of them are of rows inside the bounds and stay in memory.
pub open spec fn entries_cost(e: nat, k: nat) -> Cost {
    Cost { reads: e + 1, writes: 0, cmps: sort_cost(k), peak: (e - k) as nat }
}

/// The order in which a list was read does not matter.
proof fn lemma_picked_order(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, at: Seq<int>, got: Seq<int>)
    requires
        picked(p, sc, rs, ids + at.reverse(), got),
    ensures
        picked(p, sc, rs, ids + at, got),
{
    let (a, b) = (ids + at.reverse(), ids + at);
    let turn = |i: int| if i < ids.len() { i } else { ids.len() + (at.len() - 1 - (i - ids.len())) };
    assert forall|i: int| 0 <= i < got.len() implies b.contains(#[trigger] got[i]) && 0 <= got[i] < rs.len() && inside(p, sc, rs[got[i]]) by {
        let j = choose|j: int| 0 <= j < a.len() && a[j] == got[i];
        assert(b[turn(j)] == got[i]);
    }
    assert forall|i: int| 0 <= i < b.len() implies !inside(p, sc, rs[#[trigger] b[i]]) || got.contains(b[i]) by {
        assert(a[turn(i)] == b[i]);
    }
}

/// Keeps the primary keys of the rows of a slot that are inside. A key takes the place that its row had; the other places go to `spare`.
#[verifier::spinoff_prover]
fn take_slot(out: &mut Pile<Row>, vs: Pile<Row>, p: &Path, c: usize, Ghost(db): Ghost<SDb>, Ghost(n): Ghost<Name>, Ghost(x): Ghost<SIndex>, Ghost(k):
    Ghost<Bytes>, Ghost(at): Ghost<Seq<int>>, Ghost(ids): Ghost<Seq<int>>, Ghost(got): Ghost<Seq<int>>, Tracked(spare): Tracked<&mut Room>) -> (r: Ghost<Seq<int>>)
    requires
        path_at(p@, db, n, x),
        slot_at(db, n, x, k, at, vs@),
        picked(p@, db[n].schema, db[n].rows, ids, got),
        forall|a: int| 0 <= a < at.len() ==> !ids.contains(#[trigger] at[a]),
        c == x.cols.len(),
        p.hi@.len() <= c,
        wide(old(out)@, db[n].schema.pk.len()),
        old(out)@.len() == got.len(),
        forall|i: int| 0 <= i < got.len() ==> vals(#[trigger] old(out)@[i]@) == key_of(db[n].schema, db[n].rows[got[i]]),
    ensures
        picked(p@, db[n].schema, db[n].rows, ids + at, r@),
        wide(final(out)@, db[n].schema.pk.len()),
        final(out)@.len() == r@.len(),
        final(out)@.len() + final(spare).n() == old(out)@.len() + old(spare).n() + vs@.len(),
        forall|i: int| 0 <= i < r@.len() ==> vals(#[trigger] final(out)@[i]@) == key_of(db[n].schema, db[n].rows[r@[i]]),
{
    hide(spot_at);
    hide(picked);
    hide(past);
    let ghost (sc, rs) = (db[n].schema, db[n].rows);
    let ghost mut got = got;
    let mut vs = vs;
    let ghost vs0 = vs@;
    let ghost back = at.reverse();
    let ghost mut a: int = 0;
    assert(ids + back.take(0) =~= ids);
    assert(vs@ =~= vs0.take(vs0.len() as int));
    while vs.len() > 0
        invariant
            0 <= a <= vs0.len(),
            vs@ == vs0.take(vs0.len() - a),
            back == at.reverse(),
            path_at(p@, db, n, x),
            slot_at(db, n, x, k, at, vs0),
            sc == db[n].schema,
            rs == db[n].rows,
            picked(p@, sc, rs, ids + back.take(a), got),
            forall|a: int| 0 <= a < at.len() ==> !ids.contains(#[trigger] at[a]),
            c == x.cols.len(),
            p.hi@.len() <= c,
            wide(out@, sc.pk.len()),
            out@.len() == got.len(),
            out@.len() + spare.n() + vs@.len() == old(out)@.len() + old(spare).n() + vs0.len(),
            forall|i: int| 0 <= i < got.len() ==> vals(#[trigger] out@[i]@) == key_of(sc, rs[got[i]]),
        decreases vs@.len(),
    {
        let ghost l = vs0.len() - 1 - a;
        let v = vs.pop(Tracked(spare)).unwrap();
        let ghost i = at[l];
        proof {
            assert(v == vs0[l]);
            assert(vs@ =~= vs0.take(l));
            let now = ids + back.take(a);
            assert(back[a] == i);
            assert(now.push(i) =~= ids + back.take(a + 1));
            if now.contains(i) {
                let b = choose|b: int| 0 <= b < now.len() && now[b] == i;
                if b < ids.len() {
                    assert(ids[b] == i);
                } else {
                    assert(at[at.len() - 1 - (b - ids.len())] == i);
                }
            }
            lemma_pick(p@, sc, rs, now, got, i);
            assert(vals(v@) == says(db, n, x, i));
            assert(vals(v@).len() == c + sc.pk.len());
            assert(vals(v@).skip(c as int) =~= key_of(sc, rs[i]));
        }
        if !matches!(row_cmp_exec(&p.lo, &v), core::cmp::Ordering::Greater) && !entry_past(&p.hi, &v, Ghost(c as int)) {
            out.push(tail(&v, c), Tracked(spare));
            proof {
                got = got.push(i);
            }
        }
        proof {
            a = a + 1;
        }
    }
    proof {
        assert(back.take(a) =~= back);
        lemma_picked_order(p@, sc, rs, ids, at, got);
    }
    Ghost(got)
}

proof fn lemma_picked_len(p: SPath, sc: SSchema, rs: Seq<SRow>, ids: Seq<int>, got: Seq<int>)
    requires
        picked(p, sc, rs, ids, got),
    ensures
        got.len() <= ids.len(),
{
}

/// All entries are read, and `out` has the primary keys of the rows `got`: these are the keys of the rows wanted, in some order.
proof fn lemma_read_end(p: SPath, sc: SSchema, rs: Seq<SRow>, got: Seq<int>, out: Seq<Row>)
    requires
        sorted_rows(sc, rs),
        read_all(p, sc, rs, got),
        out.len() == got.len(),
        forall|i: int| 0 <= i < out.len() ==> vals(#[trigger] out[i]@) == key_of(sc, rs[got[i]]),
    ensures
        same_ones(rows(out), keys_of(sc, wanted(p, sc, rs))),
        sorted_rows(sc, wanted(p, sc, rs)),
{
    let ks = rows(out);
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] ks[i] == key_of(sc, rs[got[i]]) by {
        assert(ks[i] == vals(out[i]@));
    }
    lemma_read_same(p, sc, rs, got, ks);
    lemma_wanted_sorted(p, sc, rs);
}

proof fn lemma_same_len(out: Seq<Row>, sc: SSchema, want: Seq<SRow>)
    requires
        rows(out) == keys_of(sc, want),
    ensures
        out.len() == want.len(),
{
    assert(rows(out).len() == out.len());
    assert(keys_of(sc, want).len() == want.len());
}

/// The primary keys of the rows inside the bounds of the path `p` by an index, in order.
#[verifier::spinoff_prover]
pub fn read_index<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, p: &Path, j: usize, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Pile<Row>, M::Error>)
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
            &&& spent(old(m).work(), final(m).work(), entries_cost(reached(p@, sc@, db[n].rows), want.len()), want.len(), r is Ok)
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
    hide(read_to);
    hide(read_all);
    hide(picked);
    hide(slot_at);
    hide(ix_vals);
    hide(past);
    hide(inside);
    hide(near);
    hide(reached);
    hide(wanted);
    hide(sort_cost);
    hide(same_ones);
    hide(keys_of);
    hide(sorted_rows);
    let ghost x = sc@.idx[j as int];
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost w0 = m.work();
    let ghost want = wanted(p@, sc@, rs);
    let ghost far = reached(p@, sc@, rs);
    let c = sc.idx[j].cols.len();
    assert(x == sc.idx@[j as int]@);
    assert(sc@.idx.contains(x));
    let ih = ix_head_exec(hd, &sc.idx[j].name, Ghost(n));
    let mut from = copy_bytes(ih.as_slice());
    push_vals(&mut from, &p.lo);
    proof {
        assert(from@.skip(ih@.len() as int) =~= enc_vals(vals(p.lo@)));
        assert(from@.take(ih@.len() as int) =~= ih@);
    }
    let from = cut_exec(&from, ih.len());
    let mut stop: Vec<u8> = Vec::new();
    push_vals(&mut stop, &p.hi);
    proof {
        assert(stop@.skip(0) =~= enc_vals(vals(p.hi@)));
    }
    let stop = cut_exec(&stop, 0);
    proof {
        lemma_cut_first(enc_vals(p@.hi));
        assert(stop@ =~= front(enc_vals(p@.hi)));
    }
    let mut to = copy_bytes(ih.as_slice());
    let mut i = 0;
    while i < stop.len()
        invariant
            i <= stop@.len(),
            to@ == ih@ + stop@.take(i as int),
        decreases stop@.len() - i,
    {
        to.push(stop[i]);
        i += 1;
        assert(to@ =~= ih@ + stop@.take(i as int));
    }
    assert(stop@.take(i as int) =~= stop@);
    let mut cur = Cursor::new(from, cap_exec(to.as_slice()));
    let mut out: Pile<Row> = Pile::new();
    let tracked mut spare = Room::none();
    let ghost mut ids: Seq<int> = Seq::empty();
    let ghost mut got: Seq<int> = Seq::empty();
    proof {
        assert(db_wf(db)) by {
            reveal(stores);
        }
        assert(table_wf(db[n])) by {
            reveal(db_wf);
        }
        lemma_read_start(p@, db, n, x);
        lemma_reached(p@, sc@, rs);
        reveal(picked);
    }
    loop
        invariant_except_break
            exists|f: Bytes| cur.at() == #[trigger] (ih@ + f),
            read_to(p@, db, n, x, cur.at(), ids),
            w0.reads <= m.work().reads <= w0.reads + ids.len(),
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
            far == reached(p@, sc@, rs),
            c == x.cols.len(),
            p.hi@.len() <= c,
            stop@ == front(enc_vals(p@.hi)),
            stop@.len() <= CUT,
            ih@ == ix_head(n, x.name),
            cur.good(view0),
            cur.to() == cap(ih@ + stop@),
            wide(out@, sc@.pk.len()),
            out@.len() == got.len(),
            out@.len() <= ids.len(),
            out@.len() + spare.n() == ids.len(),
            ids.len() <= far,
            forall|i: int| 0 <= i < out@.len() ==> vals(#[trigger] out@[i]@) == key_of(sc@, rs[got[i]]),
            picked(p@, sc@, rs, ids, got),
            m.work().writes == w0.writes,
            m.work().cmps == w0.cmps,
            m.work().held == w0.held + ids.len(),
            w0.peak <= m.work().peak <= most(w0.peak, w0.held + far),
        ensures
            read_all(p@, sc@, rs, got),
            w0.reads <= m.work().reads <= w0.reads + ids.len() + 1,
        decreases far - ids.len(),
    {
        let ghost from = cur.at();
        match next_slot(m, &ih, &mut cur, &stop, Ghost(n), Ghost(x), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    lemma_read_past(p@, db, n, x, from, ids, got);
                }
                break;
            },
            Ok(Some((_k, vs, slot))) => {
                let Ghost(at) = slot;
                let ghost k = _k;
                proof {
                    lemma_read_step(p@, db, n, x, from, ids, k@, at, vs@);
                    lemma_read_few(p@, db, n, x, k@ + seq![0u8], ids + at);
                }
                let Ghost(got2) = take_slot(&mut out, vs, p, c, Ghost(db), Ghost(n), Ghost(x), Ghost(k@), Ghost(at), Ghost(ids), Ghost(got), Tracked(&mut spare));
                proof {
                    let s = choose|s: Bytes| k@ == #[trigger] (ih@ + s);
                    assert(cur.at() =~= ih@ + (s + seq![0u8]));
                    ids = ids + at;
                    got = got2;
                    lemma_picked_len(p@, sc@, rs, ids, got);
                }
            },
        }
    }
    proof {
        lemma_read_end(p@, sc@, rs, got, out@);
        assert(out@.len() <= ids.len());
    }
    m.give(Tracked(spare));
    let mut t = Tally::new();
    let out = sort_keys(&mut t, out, sc.pk.len(), Ghost(sc@), Ghost(want));
    m.compared(Ghost(t.n()));
    proof {
        lemma_same_len(out@, sc@, want);
    }
    Ok(out)
}

// ---- in primary-key order ----

pub open spec fn rising(ks: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ks.len() ==> row_lt(#[trigger] ks[i], #[trigger] ks[j])
}

pub proof fn lemma_order_row(a: SRow, b: SRow, d: Seq<bool>)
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
pub proof fn lemma_same_rising(a: Seq<SRow>, b: Seq<SRow>)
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

fn sort_keys(t: &mut Tally, ks: Pile<Row>, np: usize, Ghost(sc): Ghost<SSchema>, Ghost(want): Ghost<Seq<SRow>>) -> (r: Pile<Row>)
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

/// The row with the key `k`, if there is one.
#[verifier::spinoff_prover]
pub fn find_row<M: OrderedMap>(m: &mut Meter<M>, key: &Vec<u8>, Ghost(n): Ghost<Name>, Ghost(k): Ghost<SRow>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Option<Row>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        db_wf(db),
        db.dom().contains(n),
        key@ == row_key(n, k),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                None => !has_key(db[n].schema, db[n].rows, k),
                Some(x) => db[n].rows.contains(vals(x@)) && key_of(db[n].schema, vals(x@)) == k && x@.len() == db[n].schema.cols.len(),
            },
            Err(_) => broken(*final(m)),
        },
{
    let ghost sc = db[n].schema;
    let ghost mr = part(m.view(), 2);
    proof {
        reveal(db_wf);
        reveal(stores);
        lemma_tags(n, enc_vals(k));
        lemma_parts(m.view());
    }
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
            Ok(None)
        },
        Ok(Some(v)) => {
            let ghost i = lemma_row_known(mr, db, n, enc_vals(k));
            proof {
                lemma_row_key_cmp(n, key_of(sc, db[n].rows[i]), k);
                assert(has_entry(mr, key_at(db, n, i), enc_vals(db[n].rows[i])));
                assert(table_wf(db[n]));
                assert(row_ok(sc, db[n].rows[i]));
            }
            Ok(Some(decode(v.as_slice(), Ghost(db[n].rows[i]))))
        },
    }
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
    proof {
        reveal(db_wf);
    }
    proof {
        reveal(stores);
    }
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
