//! The primary keys of the rows that the paths of a plan lead to (`ways`), read path by path, sorted, and each kept once.
use crate::ast::*;
use crate::codec::*;
use crate::cursor::*;
use crate::eval::*;
#[cfg(verus_only)]
use crate::ixscan::{keys_of, lemma_order_row, rising};
use crate::ixscan::read_index;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::plan::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::text::*;
use crate::val::*;
use crate::ways::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// What reading the keys of one path costs, those kept (`n`) not in the peak.
pub open spec fn way_cost(p: SPath, sc: SSchema, rs: Seq<SRow>) -> Cost {
    let n = wanted(p, sc, rs).len();
    let far = way_far(p, sc, rs);
    Cost {
        reads: far + 1,
        writes: 0,
        cmps: if p.ix is Some {
            sort_cost(n)
        } else {
            0
        },
        peak: (far + 1 - n) as nat,
    }
}

/// The primary key of a row.
fn key_only(x: &Row, sc: &Schema) -> (r: Row)
    requires
        schema_wf(sc@),
        x@.len() == sc@.cols.len(),
    ensures
        vals(r@) == key_of(sc@, vals(x@)),
        r@.len() == sc@.pk.len(),
{
    let mut out: Row = Vec::new();
    let mut i = 0;
    while i < sc.pk.len()
        invariant
            schema_wf(sc@),
            x@.len() == sc@.cols.len(),
            i <= sc.pk@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k]@ == x@[sc.pk@[k] as int]@,
        decreases sc.pk@.len() - i,
    {
        assert(sc@.pk[i as int] < sc@.cols.len());
        out.push(x[sc.pk[i]].copy());
        i += 1;
    }
    assert(vals(out@) =~= key_of(sc@, vals(x@)));
    out
}

/// The keys of the rows inside the bounds of a path by the primary key.
#[verifier::spinoff_prover]
fn read_pk<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, p: &Path, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Pile<Row>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        p.ix is None,
        p.hi@.len() <= sc@.pk.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let want = wanted(p@, sc@, db[n].rows);
            &&& spent(old(m).work(), final(m).work(), way_cost(p@, sc@, db[n].rows), want.len(), r is Ok)
            &&& match r {
                Ok(ks) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& rows(ks@) == keys_of(sc@, want)
                    &&& wide(ks@, sc@.pk.len())
                },
                Err(_) => broken(*final(m)),
            }
        }),
{
    hide(table_wf);
    hide(row_ok);
    hide(sorted_rows);
    hide(scan_at);
    hide(past);
    hide(from_there);
    hide(wanted);
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    proof {
        lemma_ready_wf(*m, db, n);
    }
    let mut from = copy_bytes(hd.as_slice());
    push_vals(&mut from, &p.lo);
    let mut to = copy_bytes(hd.as_slice());
    push_vals(&mut to, &p.hi);
    let mut cur = Cursor::new(from, cap_exec(to.as_slice()));
    let ghost want = wanted(p@, sc@, rs);
    let ghost mut i = lemma_scan_from(db, n, p@);
    let mut out: Pile<Row> = Pile::new();
    let tracked mut spare = Room::none();
    proof {
        assert(rows(out@) + keys_of(sc@, want) =~= keys_of(sc@, want));
    }
    loop
        invariant_except_break
            scan_at(db, n, cur.at(), i),
            from_there(p@, sc@, rs, i),
            rows(out@) + keys_of(sc@, wanted(p@, sc@, rs.skip(i))) == keys_of(sc@, want),
            m.work() == (Work { reads: b0.reads + out@.len(), held: b0.held + out@.len(), peak: m.work().peak, ..b0 }),
        invariant
            ready(*m, db),
            db_wf(db),
            table_wf(db[n]),
            schema_wf(sc@),
            m.base() == old(m).base(),
            m.view() == view0,
            b0 == old(m).work(),
            db.dom().contains(n),
            db[n].schema == sc@,
            rs == db[n].rows,
            hd@ == head(true, n),
            p.ix is None,
            p.hi@.len() <= sc@.pk.len(),
            want == wanted(p@, sc@, rs),
            cur.good(view0),
            cur.to() == cap(head(true, n) + enc_vals(vals(p.hi@))),
            wide(out@, sc@.pk.len()),
            spare.n() == 0,
            out@.len() <= want.len(),
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + out@.len() + 1),
        ensures
            rows(out@) == keys_of(sc@, want),
            m.work() == (Work { reads: b0.reads + out@.len() + 1, held: b0.held + out@.len(), peak: m.work().peak, ..b0 }),
        decreases rs.len() - i,
    {
        let ghost left = wanted(p@, sc@, rs.skip(i));
        proof {
            lemma_there(p@, sc@, rs, i);
        }
        match next_row(m, hd, &mut cur, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    if i < rs.len() {
                        lemma_cap_past(head(true, n), vals(p.hi@), key_of(sc@, rs[i]));
                    }
                    assert(rows(out@) + keys_of(sc@, left) =~= rows(out@));
                    assert(rows(out@).len() == out@.len());
                }
                break;
            },
            Ok(Some((_, x))) => {
                let Tracked(at_hand) = m.take(Ghost(1));
                if past_key(&p.hi, sc, &x) {
                    m.give(Tracked(at_hand));
                    proof {
                        assert(rows(out@) + keys_of(sc@, left) =~= rows(out@));
                        assert(rows(out@).len() == out@.len());
                    }
                    break;
                }
                proof {
                    spare.join(at_hand);
                }
                let k = key_only(&x, sc);
                let ghost before = out@;
                out.push(k, Tracked(&mut spare));  // in the place of its row
                proof {
                    let rest = wanted(p@, sc@, rs.skip(i + 1));
                    assert(left == seq![rs[i]] + rest);
                    assert(rows(out@) =~= rows(before).push(key_of(sc@, rs[i])));
                    assert(rows(out@) + keys_of(sc@, rest) =~= rows(before) + keys_of(sc@, left));
                    assert((rows(out@) + keys_of(sc@, rest)).len() == out@.len() + rest.len());
                    assert(keys_of(sc@, want).len() == want.len());
                    i = i + 1;
                }
            },
        }
    }
    Ok(out)
}

/// The keys of the rows that the path `p` leads to.
fn read_way<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, p: &Path, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Pile<Row>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        path_fits(p@, sc@),
    ensures
        final(m).base() == old(m).base(),
        ({
            let want = wanted(p@, sc@, db[n].rows);
            &&& spent(old(m).work(), final(m).work(), way_cost(p@, sc@, db[n].rows), want.len(), r is Ok)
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
    proof {
        lemma_reached(p@, sc@, db[n].rows);
    }
    match p.ix {
        None => read_pk(m, hd, sc, p, Ghost(n), Ghost(db)),
        Some(j) => read_index(m, hd, sc, p, j, Ghost(n), Ghost(db)),
    }
}

/// The keys of the paths `ps` were read, and `k` of them are in memory.
pub open spec fn gathered(b0: Work, b: Work, ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, k: nat) -> bool {
    &&& k == listed(ps, sc, rs).len()
    &&& k <= ways_far(ps, sc, rs)
    &&& b0.reads <= b.reads <= b0.reads + ways_far(ps, sc, rs) + ps.len()
    &&& b.writes == b0.writes
    &&& b0.cmps <= b.cmps <= b0.cmps + ways_sorts(ps, sc, rs)
    &&& b.held == b0.held + k
    &&& b0.peak <= b.peak <= most(b0.peak, b0.held + ways_far(ps, sc, rs) + 1)
}

/// The same when the store failed on the way.
pub open spec fn gave_up(b0: Work, b: Work, ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> bool {
    &&& b0.reads <= b.reads <= b0.reads + ways_far(ps, sc, rs) + ps.len()
    &&& b.writes == b0.writes
    &&& b0.cmps <= b.cmps <= b0.cmps + ways_sorts(ps, sc, rs)
}

proof fn lemma_ways_add(ps: Seq<SPath>, qs: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        ways_far(ps + qs, sc, rs) == ways_far(ps, sc, rs) + ways_far(qs, sc, rs),
        ways_sorts(ps + qs, sc, rs) == ways_sorts(ps, sc, rs) + ways_sorts(qs, sc, rs),
    decreases qs.len(),
{
    if qs.len() == 0 {
        assert(ps + qs =~= ps);
    } else {
        assert((ps + qs).drop_last() =~= ps + qs.drop_last());
        assert((ps + qs).last() == qs.last());
        lemma_ways_add(ps, qs.drop_last(), sc, rs);
    }
}

proof fn lemma_gave_up(b0: Work, b: Work, ps: Seq<SPath>, qs: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    requires
        gave_up(b0, b, ps, sc, rs),
    ensures
        gave_up(b0, b, ps + qs, sc, rs),
{
    lemma_ways_add(ps, qs, sc, rs);
}

/// One path more.
proof fn lemma_one_more(b0: Work, b1: Work, b2: Work, ps: Seq<SPath>, p: SPath, sc: SSchema, rs: Seq<SRow>, ok: bool)
    requires
        gathered(b0, b1, ps, sc, rs, listed(ps, sc, rs).len()),
        spent(b1, b2, way_cost(p, sc, rs), wanted(p, sc, rs).len(), ok),
    ensures
        ok ==> gathered(b0, b2, ps.push(p), sc, rs, listed(ps.push(p), sc, rs).len()),
        !ok ==> gave_up(b0, b2, ps.push(p), sc, rs),
        listed(ps.push(p), sc, rs) == listed(ps, sc, rs) + keys_of(sc, wanted(p, sc, rs)),
{
    assert(ps.push(p).drop_last() =~= ps);
    assert(ps.push(p).last() == p);
    lemma_reached(p, sc, rs);
    assert(keys_of(sc, wanted(p, sc, rs)).len() == wanted(p, sc, rs).len());
}

/// The path to nowhere costs nothing, and gives nothing.
proof fn lemma_nowhere(b0: Work, b: Work, ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    requires
        gathered(b0, b, ps, sc, rs, listed(ps, sc, rs).len()),
        schema_wf(sc),
        forall|i: int| 0 <= i < rs.len() ==> row_ok(sc, #[trigger] rs[i]),
    ensures
        gathered(b0, b, ps.push(nowhere()), sc, rs, listed(ps.push(nowhere()), sc, rs).len()),
        listed(ps.push(nowhere()), sc, rs) == listed(ps, sc, rs),
{
    let p = nowhere();
    assert(ps.push(p).drop_last() =~= ps);
    assert(ps.push(p).last() == p);
    let w = wanted(p, sc, rs);
    if w.len() > 0 {
        let i = lemma_wanted_from(p, sc, rs, 0);
        lemma_not_nowhere(sc, rs[i]);
    }
    assert(listed(ps, sc, rs) + keys_of(sc, w) =~= listed(ps, sc, rs));
}

/// Reads the keys of all choices of `c`, after those of the paths `ps`. The paths are found one by one, so they take no memory.
#[verifier::spinoff_prover]
fn read_choices<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, c: &XExpr, pred: &XExpr, row: &Row, out: &mut Pile<Row>, Ghost(ps): Ghost<
    Seq<SPath>,
>, Ghost(b0): Ghost<Work>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        gathered(b0, old(m).work(), ps, sc@, db[n].rows, old(out)@.len()),
        rows(old(out)@) == listed(ps, sc@, db[n].rows),
    ensures
        final(m).base() == old(m).base(),
        ({
            let now = ps + ways(rv(*c), rv(*pred), vals(row@), sc@);
            match r {
                Ok(_) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& gathered(b0, final(m).work(), now, sc@, db[n].rows, final(out)@.len())
                    &&& rows(final(out)@) == listed(now, sc@, db[n].rows)
                },
                Err(_) => broken(*final(m)) && gave_up(b0, final(m).work(), now, sc@, db[n].rows),
            }
        }),
    decreases c,
{
    hide(gathered);
    hide(gave_up);
    hide(listed);
    let ghost rs = db[n].rows;
    let ghost all = ways(rv(*c), rv(*pred), vals(row@), sc@);
    match c {
        RExpr::Bin(BinOp::Or, a, b) => {
            let ghost pa = ways(rv(**a), rv(*pred), vals(row@), sc@);
            let ghost pb = ways(rv(**b), rv(*pred), vals(row@), sc@);
            proof {
                assert(all =~= pa + pb);
                assert(ps + all =~= ps + pa + pb);
            }
            match read_choices(m, hd, sc, a, pred, row, out, Ghost(ps), Ghost(b0), Ghost(n), Ghost(db)) {
                Ok(_) => {},
                Err(e) => {
                    proof {
                        lemma_gave_up(b0, m.work(), ps + pa, pb, sc@, rs);
                    }
                    return Err(e);
                },
            }
            read_choices(m, hd, sc, b, pred, row, out, Ghost(ps + pa), Ghost(b0), Ghost(n), Ghost(db))
        },
        RExpr::Among(x, vs) if matches!(&**x, RExpr::Col(_)) && vs.len() > 0 => {
            let col = match &**x {
                RExpr::Col(j) => *j,
                _ => 0,
            };
            assert(rv(**x) == RExpr::<Seq<u8>, Seq<SVal>>::Col(col));
            let mut i = 0;
            assert(ps + all.take(0) =~= ps);
            while i < vs.len()
                invariant
                    i <= vs@.len(),
                    all == ways(rv(*c), rv(*pred), vals(row@), sc@),
                    choices(rv(*c)) == vs@.map_values(|v: SVal| is_one(rv(**x), v)),
                    rv(**x) == RExpr::<Seq<u8>, Seq<SVal>>::Col(col),
                    m.base() == old(m).base(),
                    m.view() == old(m).view(),
                    ready(*m, db),
                    db.dom().contains(n),
                    db[n].schema == sc@,
                    rs == db[n].rows,
                    hd@ == head(true, n),
                    gathered(b0, m.work(), ps + all.take(i as int), sc@, rs, out@.len()),
                    rows(out@) == listed(ps + all.take(i as int), sc@, rs),
                decreases vs@.len() - i,
            {
                let d = one_of(col, vs.at(i));
                proof {
                    assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
                    assert(ps + all.take(i + 1) =~= (ps + all.take(i as int)).push(all[i as int]));
                    assert(choices(rv(*c))[i as int] == rv(d));
                }
                match read_one(m, hd, sc, &d, pred, row, out, Ghost(ps + all.take(i as int)), Ghost(b0), Ghost(n), Ghost(db)) {
                    Ok(_) => {},
                    Err(e) => {
                        proof {
                            assert(all.take(i + 1) + all.skip(i + 1) =~= all);
                            assert(ps + all.take(i + 1) + all.skip(i + 1) =~= ps + all);
                            lemma_gave_up(b0, m.work(), ps + all.take(i + 1), all.skip(i + 1), sc@, rs);
                        }
                        return Err(e);
                    },
                }
                i += 1;
            }
            assert(all.take(i as int) =~= all);
            Ok(())
        },
        _ => {
            proof {
                assert(choices(rv(*c)) =~= seq![rv(*c)]);
                assert(all =~= seq![way(rv(*c), rv(*pred), vals(row@), sc@)]);
                assert(ps + all =~= ps.push(all[0]));
            }
            read_one(m, hd, sc, c, pred, row, out, Ghost(ps), Ghost(b0), Ghost(n), Ghost(db))
        },
    }
}

/// Reads the keys of one choice.
#[verifier::spinoff_prover]
fn read_one<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, d: &XExpr, pred: &XExpr, row: &Row, out: &mut Pile<Row>, Ghost(ps): Ghost<
    Seq<SPath>,
>, Ghost(b0): Ghost<Work>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        gathered(b0, old(m).work(), ps, sc@, db[n].rows, old(out)@.len()),
        rows(old(out)@) == listed(ps, sc@, db[n].rows),
    ensures
        final(m).base() == old(m).base(),
        ({
            let now = ps.push(way(rv(*d), rv(*pred), vals(row@), sc@));
            match r {
                Ok(_) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& gathered(b0, final(m).work(), now, sc@, db[n].rows, final(out)@.len())
                    &&& rows(final(out)@) == listed(now, sc@, db[n].rows)
                },
                Err(_) => broken(*final(m)) && gave_up(b0, final(m).work(), now, sc@, db[n].rows),
            }
        }),
{
    hide(listed);
    let ghost rs = db[n].rows;
    let ghost b1 = m.work();
    proof {
        lemma_ready_wf(*m, db, n);
        assert(rows(out@).len() == out@.len());
    }
    match way_exec(d, pred, row, sc) {
        None => {
            proof {
                assert(table_wf(db[n]));
                lemma_nowhere(b0, m.work(), ps, sc@, rs);
            }
            Ok(())
        },
        Some(p) => {
            let r = read_way(m, hd, sc, &p, Ghost(n), Ghost(db));
            proof {
                lemma_one_more(b0, b1, m.work(), ps, p@, sc@, rs, r is Ok);
            }
            match r {
                Ok(ks) => {
                    let ghost before = out@;
                    let ghost more = ks@;
                    out.append(ks);
                    proof {
                        assert(rows(out@) =~= rows(before) + rows(more));
                        assert(rows(out@).len() == out@.len());
                    }
                    Ok(())
                },
                Err(e) => Err(e),
            }
        },
    }
}

// ---- each once ----

/// From the last to the first, each once.
pub open spec fn falling(ks: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ks.len() ==> row_lt(#[trigger] ks[j], #[trigger] ks[i])
}

pub open spec fn not_falling(ks: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ks.len() ==> row_cmp(#[trigger] ks[i], #[trigger] ks[j]) != Ordering::Greater
}

/// The same rows, whatever the order and however often.
pub open spec fn same_rows(a: Seq<SRow>, b: Seq<SRow>) -> bool {
    forall|k: SRow| #[trigger] a.contains(k) <==> b.contains(k)
}

/// The keys `v`, in order, from the last to the first, each once.
#[verifier::spinoff_prover]
fn once_down(m: &mut Tally, v: Pile<Row>, Tracked(spare): Tracked<&mut Room>) -> (r: Pile<Row>)
    requires
        not_falling(rows(v@)),
        old(spare).n() == 0,
    ensures
        falling(rows(r@)),
        same_rows(rows(r@), rows(v@)),
        r@.len() + final(spare).n() == v@.len(),
        old(m).n() <= final(m).n() <= old(m).n() + v@.len(),
{
    let ghost v0 = v@;
    let ghost ks = rows(v@);
    let mut v = v;
    let mut out: Pile<Row> = Pile::new();
    assert(v@ =~= v0.take(v0.len() as int));
    while v.len() > 0
        invariant
            v@.len() <= v0.len(),
            v@ == v0.take(v@.len() as int),
            ks == rows(v0),
            not_falling(ks),
            falling(rows(out@)),
            out@.len() + spare.n() + v@.len() == v0.len(),
            old(m).n() <= m.n() <= old(m).n() + (v0.len() - v@.len()),
            out@.len() == 0 <==> v@.len() == v0.len(),
            out@.len() > 0 ==> rows(out@).last() == ks[v@.len() as int],
            forall|i: int| 0 <= i < out@.len() ==> ks.contains(#[trigger] rows(out@)[i]),
            forall|i: int| v@.len() <= i < ks.len() ==> rows(out@).contains(#[trigger] ks[i]),
        decreases v@.len(),
    {
        let ghost l = v@.len() - 1;
        let ghost before = out@;
        let x = v.pop(Tracked(spare)).unwrap();
        proof {
            assert(v@ =~= v0.take(l));
            assert(x == v0[l]);
            assert(ks[l] == vals(x@));
        }
        let again = if out.len() == 0 {
            false
        } else {
            matches!(m.row_cmp(&x, out.at(out.len() - 1)), Ordering::Equal)
        };
        if again {
            proof {
                lemma_row_eq(vals(x@), rows(out@).last());
                assert(rows(out@)[out@.len() - 1] == ks[l]);
            }
        } else {
            out.push(x, Tracked(spare));
            proof {
                let (a, b) = (rows(before), rows(out@));
                assert(b =~= a.push(ks[l]));
                assert(b[a.len() as int] == ks[l]);
                assert forall|i: int, j: int| 0 <= i < j < b.len() implies row_lt(#[trigger] b[j], #[trigger] b[i]) by {
                    if j == a.len() {
                        assert(row_cmp(ks[l], ks[l + 1]) != Ordering::Greater);
                        assert(row_lt(ks[l], a.last()));
                        if i < a.len() - 1 {
                            assert(row_lt(a[a.len() - 1], a[i]));
                            lemma_row_trans(ks[l], a.last(), a[i]);
                        }
                    } else {
                        assert(b[i] == a[i] && b[j] == a[j]);
                    }
                }
                assert forall|i: int| l <= i < ks.len() implies b.contains(#[trigger] ks[i]) by {
                    if i > l {
                        let j = choose|j: int| 0 <= j < a.len() && a[j] == ks[i];
                        assert(b[j] == ks[i]);
                    }
                }
            }
        }
    }
    proof {
        let r = rows(out@);
        assert forall|k: SRow| #[trigger] r.contains(k) <==> ks.contains(k) by {
            if r.contains(k) {
                let i = choose|i: int| 0 <= i < r.len() && r[i] == k;
                assert(ks.contains(r[i]));
            }
            if ks.contains(k) {
                let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
                assert(r.contains(ks[i]));
            }
        }
    }
    out
}

/// The other way round.
fn turned(v: Pile<Row>, Tracked(spare): Tracked<&mut Room>) -> (r: Pile<Row>)
    requires
        falling(rows(v@)),
    ensures
        rising(rows(r@)),
        same_rows(rows(r@), rows(v@)),
        r@.len() == v@.len(),
        final(spare).n() == old(spare).n(),
{
    let ghost v0 = v@;
    let mut v = v;
    let mut out: Pile<Row> = Pile::new();
    assert(v@ =~= v0.take(v0.len() as int));
    while v.len() > 0
        invariant
            v@.len() + out@.len() == v0.len(),
            v@ == v0.take(v@.len() as int),
            spare.n() == old(spare).n(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == v0[v0.len() - 1 - i],
        decreases v@.len(),
    {
        let x = v.pop(Tracked(spare)).unwrap();
        out.push(x, Tracked(spare));
        assert(v@ =~= v0.take(v@.len() as int));
    }
    proof {
        let (a, b) = (rows(v0), rows(out@));
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == a[a.len() - 1 - i] by {
            assert(out@[i] == v0[v0.len() - 1 - i]);
        }
        assert forall|k: SRow| #[trigger] b.contains(k) <==> a.contains(k) by {
            if b.contains(k) {
                let i = choose|i: int| 0 <= i < b.len() && b[i] == k;
                assert(a[a.len() - 1 - i] == k);
            }
            if a.contains(k) {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == k;
                assert(b[b.len() - 1 - i] == k);
            }
        }
    }
    out
}

/// Sorted by all columns.
proof fn lemma_all_up(ks: Seq<SRow>, d: Seq<bool>)
    requires
        forall|i: int| 0 <= i < ks.len() ==> (#[trigger] ks[i]).len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        not_falling(sort(ks, d)),
        same_rows(sort(ks, d), ks),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let s = sort(ks, d);
    lemma_sort(ks, d);
    assert forall|k: SRow| #[trigger] s.contains(k) <==> ks.contains(k) by {
        assert(ks.contains(k) <==> ks.to_multiset().count(k) > 0);
        assert(s.contains(k) <==> s.to_multiset().count(k) > 0);
    }
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).len() == d.len() by {
        assert(s.contains(s[i]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == s[i];
        assert(ks[j].len() == d.len());
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_cmp(#[trigger] s[i], #[trigger] s[j]) != Ordering::Greater by {
        lemma_order_row(s[i], s[j], d);
    }
}

/// The primary keys of the rows that the choices of `c` lead to, in order.
#[verifier::spinoff_prover]
pub fn read_ways<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, c: &XExpr, pred: &XExpr, row: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Pile<Row>, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
    ensures
        final(m).base() == old(m).base(),
        ({
            let ps = ways(rv(*c), rv(*pred), vals(row@), sc@);
            let want = wanted_any(ps, sc@, db[n].rows);
            let cost = ways_cost(ps, sc@, db[n].rows);
            &&& want.len() <= cost.peak
            &&& spent(old(m).work(), final(m).work(), Cost { peak: (cost.peak - want.len()) as nat, ..cost }, want.len(), r is Ok)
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
    hide(sort_cost);
    hide(wanted_any);
    hide(listed);
    hide(ways);
    hide(ways_far);
    hide(ways_sorts);
    let ghost rs = db[n].rows;
    let ghost b0 = m.work();
    let ghost ps = ways(rv(*c), rv(*pred), vals(row@), sc@);
    let ghost want = wanted_any(ps, sc@, rs);
    let ghost none = Seq::<SPath>::empty();
    let mut out: Pile<Row> = Pile::new();
    proof {
        lemma_ready_wf(*m, db, n);
        assert(table_wf(db[n]));
        reveal(listed);
        reveal(ways_far);
        reveal(ways_sorts);
        assert(rows(out@) =~= listed(none, sc@, rs));
        assert(none + ps =~= ps);
        lemma_once_few(ps, sc@, rs);
    }
    match read_choices(m, hd, sc, c, pred, row, &mut out, Ghost(none), Ghost(b0), Ghost(n), Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(e),
    }
    let mut desc: Vec<bool> = Vec::new();
    while desc.len() < sc.pk.len()
        invariant
            desc@.len() <= sc.pk@.len(),
            forall|i: int| 0 <= i < desc@.len() ==> !#[trigger] desc@[i],
        decreases sc.pk@.len() - desc@.len(),
    {
        desc.push(false);
    }
    let ghost ks = rows(out@);
    let ghost k = out@.len();
    proof {
        lemma_listed_len(ps, sc@, rs);
        assert forall|i: int| 0 <= i < out@.len() implies (#[trigger] out@[i])@.len() == sc@.pk.len() by {
            assert(ks[i] == vals(out@[i]@));
        }
        lemma_all_up(ks, desc@);
    }
    let mut t = Tally::new();
    let out = sort_exec(&mut t, out, &desc, Ghost(sc@.pk.len()));
    let tracked mut spare = Room::none();
    let out = once_down(&mut t, out, Tracked(&mut spare));
    let out = turned(out, Tracked(&mut spare));
    m.compared(Ghost(t.n()));
    m.give(Tracked(spare));
    proof {
        lemma_listed_rising(ps, sc@, rs, rows(out@));
        assert(rows(out@).len() == out@.len());
        assert(keys_of(sc@, want).len() == want.len());
    }
    Ok(out)
}

proof fn lemma_listed_len(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        forall|i: int| 0 <= i < listed(ps, sc, rs).len() ==> (#[trigger] listed(ps, sc, rs)[i]).len() == sc.pk.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_listed_len(ps.drop_last(), sc, rs);
        let a = listed(ps.drop_last(), sc, rs);
        let s = listed(ps, sc, rs);
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).len() == sc.pk.len() by {
            if i < a.len() {
                assert(s[i] == a[i]);
            }
        }
    }
}

/// Fewer keys are left than were read.
proof fn lemma_once_few(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted_any(ps, sc, rs).len() <= ways_far(ps, sc, rs),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_once_few(ps.drop_last(), sc, rs);
        lemma_any_add(ps, sc, rs);
        lemma_reached(ps.last(), sc, rs);
    } else {
        assert(ps =~= Seq::empty());
        lemma_any_none(sc, rs);
    }
}

proof fn lemma_any_none(sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted_any(Seq::empty(), sc, rs).len() == 0,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_any_none(sc, rs.skip(1));
    }
}

proof fn lemma_any_add(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    requires
        ps.len() > 0,
    ensures
        wanted_any(ps, sc, rs).len() <= wanted_any(ps.drop_last(), sc, rs).len() + wanted(ps.last(), sc, rs).len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_any_add(ps, sc, rs.skip(1));
        if inside_any(ps, sc, rs[0]) && !inside(ps.last(), sc, rs[0]) {
            let i = choose|i: int| 0 <= i < ps.len() && inside(#[trigger] ps[i], sc, rs[0]);
            assert(ps.drop_last()[i] == ps[i]);
        }
    }
}

} // verus!
