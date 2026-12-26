//! The end of an upsert: `sem::refs_ok`, looked up for the rows that it put in and for the keys that it took out.
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::ixscan::find_row;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::nest::same_db;
use crate::pile::*;
use crate::refs::*;
use crate::schema::*;
use crate::sort::*;
use crate::sem::*;
use crate::store::*;
use crate::upsert::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// The row `r` put `x` in.
pub open spec fn puts_in(d: Done, r: SRow, x: SRow) -> bool {
    match d {
        Done::Nothing => false,
        Done::Put => x == r,
        Done::Swap { new, .. } => rows(new@).contains(x),
    }
}

/// One of the first `i` did.
pub open spec fn came(log: Seq<Done>, w: Seq<SRow>, i: int, x: SRow) -> bool {
    exists|j: int| 0 <= j < i && puts_in(#[trigger] log[j], w[j], x)
}

pub open spec fn all_ok(sc: SSchema, rs: Seq<SRow>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> row_ok(sc, #[trigger] rs[i])
}

/// One note: what is there after it was there before or was put in, and a key that is missing is that of a row which went.
#[verifier::spinoff_prover]
proof fn lemma_did(sc: SSchema, a: Seq<SRow>, b: Seq<SRow>, r: SRow, d: Done)
    requires
        did(sc, a, b, r, d),
        table_wf(tbl(sc, a)),
    ensures
        forall|x: SRow| #[trigger] b.contains(x) ==> a.contains(x) || puts_in(d, r, x),
        forall|x: SRow| #[trigger] a.contains(x) ==> has_key(sc, b, key_of(sc, x)) || gone_of(d).contains(x),
        all_ok(sc, gone_of(d)),
{
    hide(row_ok);
    hide(has_key);
    hide(fresh);
    hide(grow);
    match d {
        Done::Nothing => {
            assert forall|x: SRow| #[trigger] a.contains(x) implies has_key(sc, b, key_of(sc, x)) by {
                lemma_has_key_of(sc, b, x);
            }
        },
        Done::Put => {
            assert(sorted_rows(sc, a) && !has_key(sc, a, key_of(sc, r))) by {
                reveal(table_wf);
                reveal(taken);
            }
            let i = lemma_insert_key(sc, a, r);
            assert forall|x: SRow| b.contains(x) == (#[trigger] a.contains(x) || x == r) by {
                lemma_insert_has(a, i, r, x);
            }
            assert forall|x: SRow| #[trigger] a.contains(x) implies has_key(sc, b, key_of(sc, x)) by {
                lemma_has_key_of(sc, b, x);
            }
        },
        Done::Swap { new, gone, base } => {
            let (n, g) = (rows(new@), rows(gone@));
            assert forall|x: SRow| #[trigger] b.contains(x) implies a.contains(x) || n.contains(x) by {
                lemma_grow_has(sc, base@, n, x);
                lemma_grow_has(sc, base@, g, x);
            }
            assert forall|x: SRow| #[trigger] a.contains(x) implies has_key(sc, b, key_of(sc, x)) || g.contains(x) by {
                lemma_grow_has(sc, base@, g, x);
                if base@.contains(x) {
                    lemma_grow_has(sc, base@, n, x);
                    lemma_has_key_of(sc, b, x);
                }
            }
            assert forall|i: int| 0 <= i < g.len() implies row_ok(sc, #[trigger] g[i]) by {
                lemma_grow_has(sc, base@, g, g[i]);
                assert(g.contains(g[i]));
                let j = choose|j: int| 0 <= j < a.len() && a[j] == g[i];
                assert(row_ok(sc, a[j])) by {
                    reveal(table_wf);
                }
            }
        },
    }
}

proof fn lemma_has_key_in(sc: SSchema, rs: Seq<SRow>, k: SRow) -> (x: SRow)
    requires
        has_key(sc, rs, k),
    ensures
        rs.contains(x),
        key_of(sc, x) == k,
{
    let i = choose|i: int| 0 <= i < rs.len() && key_of(sc, #[trigger] rs[i]) == k;
    assert(rs.contains(rs[i]));
    rs[i]
}

proof fn lemma_has_key_more(sc: SSchema, a: Seq<SRow>, b: Seq<SRow>, k: SRow)
    ensures
        has_key(sc, a + b, k) == (has_key(sc, a, k) || has_key(sc, b, k)),
{
    let s = a + b;
    if has_key(sc, a, k) {
        let i = choose|i: int| 0 <= i < a.len() && key_of(sc, #[trigger] a[i]) == k;
        assert(key_of(sc, s[i]) == k);
    }
    if has_key(sc, b, k) {
        let i = choose|i: int| 0 <= i < b.len() && key_of(sc, #[trigger] b[i]) == k;
        assert(key_of(sc, s[a.len() + i]) == k);
    }
    if has_key(sc, s, k) {
        let i = choose|i: int| 0 <= i < s.len() && key_of(sc, #[trigger] s[i]) == k;
        if i < a.len() {
            assert(key_of(sc, a[i]) == k);
        } else {
            assert(key_of(sc, b[i - a.len()]) == k);
        }
    }
}

/// All notes.
#[verifier::spinoff_prover]
proof fn lemma_chain_moved(sc: SSchema, st: Seq<Seq<SRow>>, w: Seq<SRow>, log: Seq<Done>)
    requires
        chain(sc, st, w, log),
    ensures
        forall|x: SRow| #[trigger] st.last().contains(x) ==> st[0].contains(x) || came(log, w, log.len() as int, x),
        forall|x: SRow| #[trigger]
            st[0].contains(x) ==> has_key(sc, st.last(), key_of(sc, x)) || has_key(sc, gones(log), key_of(sc, x)),
        all_ok(sc, gones(log)),
    decreases log.len(),
{
    hide(has_key);
    hide(did);
    hide(table_wf);
    hide(row_ok);
    if log.len() == 0 {
        assert forall|x: SRow| #[trigger] st[0].contains(x) implies has_key(sc, st.last(), key_of(sc, x)) by {
            lemma_has_key_of(sc, st[0], x);
        }
    } else {
        let (s, l) = (st.drop_last(), log.drop_last());
        let k = log.len() - 1;
        assert(chain(sc, s, w, l)) by {
            assert forall|j: int| 0 <= j < s.len() implies table_wf(tbl(sc, #[trigger] s[j])) by {
                assert(s[j] == st[j]);
            }
            assert forall|j: int| 0 <= j < l.len() implies did(sc, s[j], s[j + 1], w[j], #[trigger] l[j]) by {
                assert(l[j] == log[j]);
                assert(s[j] == st[j] && s[j + 1] == st[j + 1]);
            }
        }
        lemma_chain_moved(sc, s, w, l);
        let (a, b, d) = (st[k], st.last(), log[k]);
        assert(s.last() == a && s[0] == st[0]);
        assert(did(sc, st[k], st[k + 1], w[k], log[k]));
        assert(table_wf(tbl(sc, st[k])));
        lemma_did(sc, a, b, w[k], d);
        let (g, h) = (gones(l), gone_of(d));
        assert forall|x: SRow| #[trigger] b.contains(x) implies st[0].contains(x) || came(log, w, log.len() as int, x) by {
            if puts_in(d, w[k], x) {
                assert(puts_in(log[k], w[k], x));
            } else {
                assert(a.contains(x));
                if !st[0].contains(x) {
                    let j = choose|j: int| 0 <= j < l.len() && puts_in(#[trigger] l[j], w[j], x);
                    assert(puts_in(log[j], w[j], x));
                }
            }
        }
        assert forall|x: SRow| #[trigger] st[0].contains(x) implies has_key(sc, b, key_of(sc, x)) || has_key(sc, gones(log), key_of(sc, x)) by {
            let q = key_of(sc, x);
            lemma_has_key_more(sc, g, h, q);
            if !has_key(sc, g, q) {
                let y = lemma_has_key_in(sc, a, q);
                if h.contains(y) {
                    lemma_has_key_of(sc, h, y);
                }
            }
        }
        assert forall|i: int| 0 <= i < gones(log).len() implies row_ok(sc, #[trigger] gones(log)[i]) by {
            if i < g.len() {
                assert(gones(log)[i] == g[i]);
            } else {
                assert(gones(log)[i] == h[i - g.len()]);
            }
        }
    }
}

/// Two rows with one key are one.
proof fn lemma_one_row(sc: SSchema, rs: Seq<SRow>, x: SRow, y: SRow)
    requires
        table_wf(tbl(sc, rs)),
        rs.contains(x),
        rs.contains(y),
        key_of(sc, x) == key_of(sc, y),
    ensures
        x == y,
{
    hide(row_ok);
    let i = choose|i: int| 0 <= i < rs.len() && rs[i] == x;
    let j = choose|j: int| 0 <= j < rs.len() && rs[j] == y;
    assert(sorted_rows(sc, rs));
    if i < j {
        assert(row_lt(key_of(sc, rs[i]), key_of(sc, rs[j])));
        lemma_row_eq(key_of(sc, x), key_of(sc, x));
    } else if j < i {
        assert(row_lt(key_of(sc, rs[j]), key_of(sc, rs[i])));
        lemma_row_eq(key_of(sc, x), key_of(sc, x));
    }
}

/// Without foreign keys, its own or to it, a table may change as it likes.
proof fn lemma_loose(was: SDb, n: Name, rs: Seq<SRow>)
    requires
        tied(was),
        was.dom().contains(n),
        was[n].schema.links.len() == 0,
        was[n].schema.kids.len() == 0,
    ensures
        refs_ok(with_rows(was, n, rs)),
{
    reveal(tied);
    reveal(refs_ok);
    let d = with_rows(was, n, rs);
    assert forall|x: Name, k: int, i: int| #[trigger] link_at(d, x, k) && 0 <= i < d[x].rows.len() implies has_parent(
        d[x].schema.links[k],
        #[trigger] d[x].rows[i],
        d[d[x].schema.links[k].table],
    ) by {
        assert(x != n);
        assert(link_at(was, x, k));
        assert(was[was[x].schema.links[k].table].schema.kids.contains(x));
        assert(has_parent(was[x].schema.links[k], was[x].rows[i], was[was[x].schema.links[k].table]));
    }
}

/// `x` is among the rows found, if the table has it.
spec fn found(now: Seq<SRow>, out: Seq<SRow>, x: SRow) -> bool {
    now.contains(x) ==> out.contains(x)
}

/// The row that has the key of `r` now.
#[verifier::spinoff_prover]
fn look<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, out: &mut Pile<Row>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (x:
    Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db_wf(db),
        at_table(db, n, sc@, hd@),
        r@.len() == sc@.cols.len(),
        wide(old(out)@, sc@.cols.len()),
        rows(old(out)@).all(|y: SRow| db[n].rows.contains(y)),
    ensures
        final(m).base() == old(m).base(),
        final(m).work().reads == old(m).work().reads + 1,
        final(m).work().writes == old(m).work().writes,
        final(m).work().cmps == old(m).work().cmps,
        old(m).work().peak <= final(m).work().peak <= most(old(m).work().peak, final(m).work().held),
        final(m).work().held + old(out)@.len() == old(m).work().held + final(out)@.len(),
        old(out)@.len() <= final(out)@.len() <= old(out)@.len() + 1,
        wide(final(out)@, sc@.cols.len()),
        rows(final(out)@).all(|y: SRow| db[n].rows.contains(y)),
        forall|y: SRow| #[trigger] rows(old(out)@).contains(y) ==> rows(final(out)@).contains(y),
        match x {
            Ok(_) => same_db(*old(m), *final(m), db) && found(db[n].rows, rows(final(out)@), vals(r@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(table_wf);
    hide(schema_wf);
    hide(has_key);
    let ghost k = key_of(sc@, vals(r@));
    let ghost o = rows(out@);
    let ghost m0 = *m;
    proof {
        assert(table_wf(db[n]) && schema_wf(sc@)) by {
            reveal(db_wf);
            reveal(table_wf);
        }
    }
    let key = row_key_exec(hd, sc, r, Ghost(n));
    match find_row(m, &key, Ghost(n), Ghost(k), Ghost(db)) {
        Err(e) => return Err(e),
        Ok(None) => {
            proof {
                if db[n].rows.contains(vals(r@)) {
                    lemma_has_key_of(sc@, db[n].rows, vals(r@));
                }
            }
        },
        Ok(Some(x)) => {
            let ghost v = vals(x@);
            let Tracked(mut p) = m.take(Ghost(1));
            out.push(x, Tracked(&mut p));
            proof {
                let s = rows(out@);
                assert(s =~= o.push(v));
                assert forall|y: SRow| s.contains(y) == (#[trigger] o.contains(y) || y == v) by {
                    lemma_push_has(o, v, y);
                }
                assert forall|i: int| 0 <= i < s.len() implies db[n].rows.contains(#[trigger] s[i]) by {
                    if i < o.len() {
                        assert(o[i] == s[i]);
                        assert((|y: SRow| db[n].rows.contains(y))(o[i]));
                    }
                }
                if db[n].rows.contains(vals(r@)) {
                    lemma_one_row(sc@, db[n].rows, v, vals(r@));
                }
                assert(s[o.len() as int] == v);
                assert(s.contains(v));
            }
        },
    }
    Ok(())
}

proof fn lemma_same_again<M: OrderedMap>(a: Meter<M>, b: Meter<M>, c: Meter<M>, db: SDb)
    requires
        same_db(a, b, db),
        same_db(b, c, db),
    ensures
        same_db(a, c, db),
{
}

/// The rows of `new` that the table has now.
#[verifier::spinoff_prover]
fn look_all<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, new: &Vec<Row>, out: &mut Pile<Row>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>) -> (x: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db_wf(db),
        at_table(db, n, sc@, hd@),
        wide(new@, sc@.cols.len()),
        wide(old(out)@, sc@.cols.len()),
        rows(old(out)@).all(|y: SRow| db[n].rows.contains(y)),
    ensures
        final(m).base() == old(m).base(),
        old(m).work().reads <= final(m).work().reads <= old(m).work().reads + new@.len(),
        final(m).work().writes == old(m).work().writes,
        final(m).work().cmps == old(m).work().cmps,
        old(m).work().peak <= final(m).work().peak <= most(old(m).work().peak, final(m).work().held),
        final(m).work().held + old(out)@.len() == old(m).work().held + final(out)@.len(),
        old(out)@.len() <= final(out)@.len() <= old(out)@.len() + new@.len(),
        wide(final(out)@, sc@.cols.len()),
        rows(final(out)@).all(|y: SRow| db[n].rows.contains(y)),
        forall|y: SRow| #[trigger] rows(old(out)@).contains(y) ==> rows(final(out)@).contains(y),
        match x {
            Ok(_) => same_db(*old(m), *final(m), db) && forall|y: SRow| #[trigger] rows(new@).contains(y) ==> found(db[n].rows, rows(final(out)@), y),
            Err(_) => broken(*final(m)),
        },
{
    let ghost o = out@;
    let ghost now = db[n].rows;
    let ghost m0 = *m;
    let mut i = 0;
    while i < new.len()
        invariant
            i <= new@.len(),
            o == old(out)@,
            m0 == *old(m),
            now == db[n].rows,
            same_db(m0, *m, db),
            db_wf(db),
            at_table(db, n, sc@, hd@),
            wide(new@, sc@.cols.len()),
            wide(out@, sc@.cols.len()),
            rows(out@).all(|y: SRow| db[n].rows.contains(y)),
            m.base() == m0.base(),
            m.work().reads == m0.work().reads + i,
            m.work().writes == m0.work().writes,
            m.work().cmps == m0.work().cmps,
            m0.work().peak <= m.work().peak <= most(m0.work().peak, m.work().held),
            m.work().held + o.len() == m0.work().held + out@.len(),
            o.len() <= out@.len() <= o.len() + i,
            forall|y: SRow| #[trigger] rows(o).contains(y) ==> rows(out@).contains(y),
            forall|j: int| 0 <= j < i ==> found(now, rows(out@), #[trigger] rows(new@)[j]),
        decreases new@.len() - i,
    {
        let ghost was = rows(out@);
        let ghost m1 = *m;
        look(m, hd, sc, &new[i], out, Ghost(n), Ghost(db))?;
        proof {
            lemma_same_again(m0, m1, *m, db);
            assert(rows(new@)[i as int] == vals(new@[i as int]@));
            assert forall|j: int| 0 <= j < i + 1 implies found(now, rows(out@), #[trigger] rows(new@)[j]) by {
                if j < i {
                    assert(found(now, was, rows(new@)[j]));
                }
            }
        }
        i += 1;
    }
    Ok(())
}

fn copy_all<M: OrderedMap>(m: &mut Meter<M>, rs: &Vec<Row>, out: &mut Pile<Row>, Ghost(w): Ghost<nat>)
    requires
        wide(rs@, w),
        wide(old(out)@, w),
    ensures
        same_map(*old(m), *final(m)),
        rows(final(out)@) == rows(old(out)@) + rows(rs@),
        final(out)@.len() == old(out)@.len() + rs@.len(),
        wide(final(out)@, w),
        final(m).work() == (Work {
            held: old(m).work().held + rs@.len(),
            peak: final(m).work().peak,
            ..old(m).work()
        }),
        old(m).work().peak <= final(m).work().peak <= most(old(m).work().peak, final(m).work().held),
{
    let ghost o = rows(out@);
    let ghost m0 = *m;
    let ghost k = out@.len();
    let mut i = 0;
    assert(o + rows(rs@).take(0) =~= o);
    while i < rs.len()
        invariant
            i <= rs@.len(),
            m0 == *old(m),
            same_map(m0, *m),
            wide(rs@, w),
            wide(out@, w),
            out@.len() == k + i,
            rows(out@) == o + rows(rs@).take(i as int),
            m.work() == (Work { held: (m0.work().held + i) as nat, peak: m.work().peak, ..m0.work() }),
            m0.work().peak <= m.work().peak <= most(m0.work().peak, m.work().held),
        decreases rs@.len() - i,
    {
        let Tracked(mut p) = m.take(Ghost(1));
        let ghost was = out@;
        out.push(copy_row(&rs[i]), Tracked(&mut p));
        proof {
            assert(rows(out@) =~= rows(was).push(vals(rs@[i as int]@)));
            assert(rows(out@) =~= o + rows(rs@).take(i + 1));
        }
        i += 1;
    }
    assert(rows(rs@).take(i as int) =~= rows(rs@));
}

/// The rows that the notes put in and that are still there, and those that they took out.
#[verifier::spinoff_prover]
fn gather<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    new: &Vec<Row>,
    log: &Pile<Done>,
    Ghost(st): Ghost<Seq<Seq<SRow>>>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (x: Result<(Pile<Row>, Pile<Row>), M::Error>)
    requires
        ready(*old(m), db),
        db_wf(db),
        at_table(db, n, sc@, hd@),
        wide(new@, sc@.cols.len()),
        chain(sc@, st, rows(new@), log@),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            Cost { reads: puts(log@), ..free_of_charge() },
            if x is Ok { x->Ok_0.0@.len() + x->Ok_0.1@.len() } else { 0 },
            x is Ok,
        ),
        match x {
            Ok((now, gone)) => {
                &&& same_db(*old(m), *final(m), db)
                &&& wide(now@, sc@.cols.len()) && wide(gone@, sc@.cols.len())
                &&& rows(gone@) == gones(log@)
                &&& now@.len() <= puts(log@)
                &&& rows(now@).all(|y: SRow| db[n].rows.contains(y))
                &&& forall|y: SRow| #[trigger] db[n].rows.contains(y) && came(log@, rows(new@), log@.len() as int, y) ==> rows(now@).contains(y)
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(did);
    hide(table_wf);
    let ghost now = db[n].rows;
    let ghost w = rows(new@);
    let ghost l = log@;
    let ghost m0 = *m;
    let mut out: Pile<Row> = Pile::new();
    let mut gone: Pile<Row> = Pile::new();
    let mut i = 0;
    proof {
        assert(l.take(0) =~= Seq::empty());
        assert(rows(out@) =~= Seq::empty());
        assert(rows(gone@) =~= Seq::empty());
    }
    while i < log.len()
        invariant
            i <= l.len(),
            l == log@,
            l.len() <= w.len(),
            w == rows(new@),
            now == db[n].rows,
            m0 == *old(m),
            chain(sc@, st, w, l),
            same_db(m0, *m, db),
            db_wf(db),
            at_table(db, n, sc@, hd@),
            wide(new@, sc@.cols.len()),
            wide(out@, sc@.cols.len()),
            wide(gone@, sc@.cols.len()),
            rows(out@).all(|y: SRow| db[n].rows.contains(y)),
            rows(gone@) == gones(l.take(i as int)),
            out@.len() <= puts(l.take(i as int)),
            m.base() == m0.base(),
            m0.work().reads <= m.work().reads <= m0.work().reads + puts(l.take(i as int)),
            m.work().writes == m0.work().writes,
            m.work().cmps == m0.work().cmps,
            m.work().held == m0.work().held + out@.len() + gone@.len(),
            m0.work().peak <= m.work().peak <= most(m0.work().peak, m.work().held),
            forall|y: SRow| #[trigger] now.contains(y) && came(l, w, i as int, y) ==> rows(out@).contains(y),
        decreases l.len() - i,
    {
        let ghost was = rows(out@);
        let ghost m1 = *m;
        let ghost d = l[i as int];
        proof {
            assert(l.take(i + 1).drop_last() =~= l.take(i as int));
            assert(l.take(i + 1).last() == d);
            assert(did(sc@, st[i as int], st[i + 1], w[i as int], l[i as int]));
            assert(w[i as int] == vals(new@[i as int]@));
            assert(rows(gone@).len() == gone@.len());
            assert(d matches Done::Swap { new, gone, .. } ==> wide(new@, sc@.cols.len()) && wide(gone@, sc@.cols.len())) by {
                reveal(did);
            }
        }
        let r = match &log.all()[i] {
            Done::Nothing => Ok(()),
            Done::Put => look(m, hd, sc, &new[i], &mut out, Ghost(n), Ghost(db)),
            Done::Swap { new: a, gone: g, .. } => {
                copy_all(m, g.all(), &mut gone, Ghost(sc@.cols.len()));
                look_all(m, hd, sc, a.all(), &mut out, Ghost(n), Ghost(db))
            },
        };
        proof {
            lemma_puts_up(l, i + 1);
        }
        if let Err(e) = r {
            return Err(e);
        }
        proof {
            assert(rows(gone@) =~= gones(l.take(i + 1)));
            assert forall|y: SRow| #[trigger] now.contains(y) && came(l, w, i + 1, y) implies rows(out@).contains(y) by {
                let j = choose|j: int| 0 <= j < i + 1 && puts_in(#[trigger] l[j], w[j], y);
                if j < i {
                    assert(came(l, w, i as int, y));
                    assert(was.contains(y));
                } else {
                    assert(found(now, rows(out@), y));
                }
            }
        }
        i += 1;
    }
    assert(l.take(i as int) =~= l);
    Ok((out, gone))
}

/// The first notes put in no more than all.
proof fn lemma_puts_up(l: Seq<Done>, i: int)
    requires
        0 <= i <= l.len(),
    ensures
        puts(l.take(i)) <= puts(l),
        gones(l.take(i)).len() <= gones(l).len(),
    decreases l.len() - i,
{
    if i < l.len() {
        lemma_puts_up(l, i + 1);
        assert(l.take(i + 1).drop_last() =~= l.take(i));
    } else {
        assert(l.take(i) =~= l);
    }
}

/// `sem::refs_ok` after the notes `log`.
#[verifier::spinoff_prover]
pub fn all_tied<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    name: &Vec<u8>,
    new: &Vec<Row>,
    log: &Pile<Done>,
    Ghost(st): Ghost<Seq<Seq<SRow>>>,
    Ghost(was): Ghost<SDb>,
) -> (x: Result<bool, M::Error>)
    requires
        tied(was),
        db_wf(was),
        at_table(was, name@, sc@, hd@),
        wide(new@, sc@.cols.len()),
        chain(sc@, st, rows(new@), log@),
        st[0] == was[name@].rows,
        ready(*old(m), with_rows(was, name@, st.last())),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), look_cost(with_rows(was, name@, st.last()), name@, puts(log@), gones(log@)), 0, x is Ok),
        match x {
            Ok(b) => same_db(*old(m), *final(m), with_rows(was, name@, st.last())) && b == refs_ok(with_rows(was, name@, st.last())),
            Err(_) => broken(*final(m)),
        },
{
    hide(did);
    hide(table_wf);
    hide(schema_wf);
    hide(row_ok);
    hide(has_key);
    let ghost n = name@;
    let ghost d = with_rows(was, n, st.last());
    assert(d[n].schema == sc@);
    assert(sc@.links.len() == sc.links@.len() && sc@.kids.len() == sc.kids@.len());
    if sc.links.len() == 0 && sc.kids.len() == 0 {
        proof {
            lemma_loose(was, n, st.last());
        }
        return Ok(true);
    }
    proof {
        assert(table_wf(tbl(sc@, st[st.len() - 1])));
        lemma_db_wf_rows(was, n, st.last());
        lemma_chain_moved(sc@, st, rows(new@), log@);
    }
    let ghost b0 = m.work();
    let ghost m0 = *m;
    let ghost total = look_cost(d, n, puts(log@), gones(log@));
    assert(total.peak >= puts(log@) + gones(log@).len() && total.reads >= puts(log@));
    let (now, gone) = match gather(m, hd, sc, new, log, Ghost(st), Ghost(n), Ghost(d)) {
        Err(e) => {
            assert(spent(b0, m.work(), total, 0, false));
            return Err(e);
        },
        Ok(x) => x,
    };
    let ghost m1 = *m;
    proof {
        let (a, b, x, g) = (was[n].rows, st.last(), rows(now@), rows(gone@));
        assert(moved(sc@, a, b, x, g)) by {
            assert forall|i: int| 0 <= i < b.len() implies a.contains(#[trigger] b[i]) || x.contains(b[i]) by {
                assert(b.contains(b[i]));
            }
            assert forall|i: int| 0 <= i < a.len() implies has_key(sc@, b, key_of(sc@, #[trigger] a[i])) || has_key(sc@, g, key_of(sc@, a[i])) by {
                assert(a.contains(a[i]));
            }
            assert forall|i: int| 0 <= i < x.len() implies b.contains(#[trigger] x[i]) by {
                assert((|y: SRow| d[n].rows.contains(y))(x[i]));
            }
        }
        assert(g.len() == gone@.len());
        assert(d[n].schema == sc@);
        lemma_refs_more(d, n, now@.len(), puts(log@), g);
    }
    let ghost part = refs_cost(d, n, now@.len(), rows(gone@));
    assert(total.peak >= now@.len() + gone@.len() + part.peak && total.reads >= puts(log@) + part.reads && total.writes == part.writes && total.cmps
        == part.cmps);
    let r = refs_exec(m, hd, sc, name, now.all(), gone.all(), Ghost(was), Ghost(d));
    let ghost b1 = m1.work();
    match r {
        Err(e) => {
            assert(spent(b0, m.work(), total, 0, false));
            Err(e)
        },
        Ok(b) => {
            let ghost m2 = *m;
            m.give(now.free());
            m.give(gone.free());
            proof {
                lemma_same_again(m0, m1, m2, d);
            }
            assert(spent(b0, m.work(), total, 0, true));
            Ok(b)
        },
    }
}

proof fn lemma_db_wf_rows(db: SDb, n: Name, rs: Seq<SRow>)
    requires
        db_wf(db),
        db.dom().contains(n),
        table_wf(tbl(db[n].schema, rs)),
    ensures
        db_wf(with_rows(db, n, rs)),
{
    hide(table_wf);
    reveal(db_wf);
    crate::exec::lemma_db_insert(db, n, tbl(db[n].schema, rs));
}

proof fn lemma_refs_more(d: SDb, n: Name, a: nat, b: nat, gone: Seq<SRow>)
    requires
        a <= b,
    ensures
        ({
            let (x, y) = (refs_cost(d, n, a, gone), refs_cost(d, n, b, gone));
            x.reads <= y.reads && x.writes == y.writes && x.cmps == y.cmps && x.peak == y.peak
        }),
{
    reveal(refs_cost);
    let k = d[n].schema.links.len();
    assert(a * k <= b * k) by (nonlinear_arith)
        requires
            a <= b,
    ;
}

} // verus!
