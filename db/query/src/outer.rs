//! What a RIGHT or FULL JOIN adds (`sem::alone`): the rows of the table that are nobody's partner. The table is read once more; it comes in the
//! order of its keys, so each joined row finds its partner by halving, and marks it.
use crate::bind::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::join::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::query::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
use crate::val::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The scan that takes all gives all.
proof fn lemma_whole(q: SStage, n: nat, rs: Seq<SRow>)
    requires
        n <= usize::MAX,
        q == (SStage { pred: always(), out: own_cols(n), cap: None }),
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == n,
    ensures
        collect(q, rs) == Ok::<Seq<SRow>, SqlErr>(rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n by {
            assert(d[i] == rs[i]);
        }
        lemma_whole(q, n, d);
        lemma_steps_last(q, Ok(Seq::empty()), rs);
        lemma_eval_own(Seq::empty(), l, n);
        assert(Seq::<SRExpr>::empty() + own_cols(n) =~= own_cols(n));
        assert(eval_all(Seq::empty(), l) == Ok::<SRow, SqlErr>(Seq::empty()));
        assert(Seq::<SVal>::empty() + l.take(n as int) =~= l);
        assert(d.push(l) =~= rs);
    } else {
        assert(rs =~= Seq::empty());
    }
}

/// One row of a sorted table has the key of `x`, or none has.
proof fn lemma_side(sc: SSchema, rs: Seq<SRow>, x: SRow, i: int)
    requires
        sorted_rows(sc, rs),
        0 <= i < rs.len(),
    ensures
        row_cmp(key_of(sc, rs[i]), key_of(sc, x)) == Ordering::Less ==> forall|j: int| 0 <= j <= i ==> #[trigger] rs[j] != x,
        row_cmp(key_of(sc, rs[i]), key_of(sc, x)) == Ordering::Greater ==> forall|j: int| i <= j < rs.len() ==> #[trigger] rs[j] != x,
        row_cmp(key_of(sc, rs[i]), key_of(sc, x)) == Ordering::Equal ==> forall|j: int| 0 <= j < rs.len() && j != i ==> #[trigger] rs[j] != x,
{
    let k = key_of(sc, x);
    let o = row_cmp(key_of(sc, rs[i]), k);
    lemma_row_eq(k, k);
    lemma_row_eq(key_of(sc, rs[i]), k);
    assert forall|j: int| 0 <= j < rs.len() && (j == i ==> o != Ordering::Equal) && (o == Ordering::Less ==> j <= i) && (o == Ordering::Greater
        ==> i <= j) implies #[trigger] rs[j] != x by {
        if rs[j] == x {
            lemma_row_flip(key_of(sc, rs[i]), k);
        }
    }
}

/// Where `x` is among the rows `t` of a table.
fn find(c: &mut Tally, t: &Pile<Row>, sc: &Schema, x: &Row) -> (r: Option<usize>)
    requires
        schema_wf(sc@),
        sorted_rows(sc@, rows(t@)),
        x@.len() == sc@.cols.len(),
        forall|i: int| 0 <= i < t@.len() ==> (#[trigger] t@[i])@.len() == sc@.cols.len(),
    ensures
        final(c).n() <= old(c).n() + 1 + lg(t@.len()),
        match r {
            Some(i) => i < t@.len() && rows(t@)[i as int] == vals(x@) && forall|j: int| 0 <= j < t@.len() && j != i ==> #[trigger] rows(t@)[j] != vals(x@),
            None => forall|j: int| 0 <= j < t@.len() ==> #[trigger] rows(t@)[j] != vals(x@),
        },
{
    hide(sorted_rows);
    let ghost rs = rows(t@);
    let ghost c0 = c.n();
    let len = t.len();
    let (mut lo, mut n) = (0usize, len);
    while n > 0
        invariant
            schema_wf(sc@),
            sorted_rows(sc@, rs),
            rs == rows(t@),
            x@.len() == sc@.cols.len(),
            forall|i: int| 0 <= i < t@.len() ==> (#[trigger] t@[i])@.len() == sc@.cols.len(),
            lo + n <= len == t@.len(),
            c0 == old(c).n(),
            n > 0 ==> c.n() + 1 + lg(n as nat) <= c0 + 1 + lg(t@.len()),
            c.n() <= c0 + 1 + lg(t@.len()),
            forall|j: int| 0 <= j < t@.len() && !(lo <= j < lo + n) ==> #[trigger] rs[j] != vals(x@),
        decreases n,
    {
        let h = n / 2;
        let i = lo + h;
        let r = t.at(i);
        assert(rs[i as int] == vals(r@));
        assert forall|j: int| 0 <= j < sc.pk@.len() implies #[trigger] sc.pk@[j] < sc@.cols.len() by {
            assert(sc@.pk[j] < sc@.cols.len());
        }
        let o = c.key_cmp(r, x, &sc.pk);
        proof {
            assert(sc.pk@.map_values(|i: usize| vals(r@)[i as int]) =~= key_of(sc@, vals(r@)));
            assert(sc.pk@.map_values(|i: usize| vals(x@)[i as int]) =~= key_of(sc@, vals(x@)));
            lemma_side(sc@, rs, vals(x@), i as int);
            lemma_lg_up(h as nat, (n - n / 2) as nat);
            lemma_lg_up((n - h - 1) as nat, (n - n / 2) as nat);
        }
        match o {
            Ordering::Equal => {
                proof {
                    lemma_row_eq(vals(r@), vals(x@));
                }
                return match row_cmp_exec(r, x) {
                    Ordering::Equal => Some(i),
                    _ => None,
                };
            },
            Ordering::Less => {
                lo = i + 1;
                n = n - h - 1;
            },
            Ordering::Greater => {
                n = h;
            },
        }
    }
    None
}

/// NULLs for `k` columns, then `r`.
fn behind(k: usize, r: &Row) -> (x: Row)
    ensures
        vals(x@) == nulls(k as nat) + vals(r@),
{
    let none: Row = Vec::new();
    let mut x = padded(none, k);
    let ghost x0 = x@;
    assert(vals(x@) =~= nulls(k as nat));
    let mut j = 0;
    while j < r.len()
        invariant
            j <= r@.len(),
            x@.len() == k + j,
            x0.len() == k,
            vals(x0) == nulls(k as nat),
            forall|i: int| 0 <= i < k ==> #[trigger] x@[i] == x0[i],
            forall|i: int| 0 <= i < j ==> (#[trigger] x@[k + i])@ == r@[i]@,
        decreases r@.len() - j,
    {
        x.push(r[j].copy());
        j += 1;
    }
    assert(vals(x@) =~= nulls(k as nat) + vals(r@)) by {
        assert forall|i: int| 0 <= i < x@.len() implies #[trigger] vals(x@)[i] == (nulls(k as nat) + vals(r@))[i] by {
            if i < k {
                assert(vals(x0)[i] == x0[i]@);
            } else {
                assert(x@[k + (i - k)]@ == r@[i - k]@);
            }
        }
    }
    x
}

/// One of the rows `a` has `r` behind the first `k` columns.
pub open spec fn taken(a: Seq<SRow>, k: nat, r: SRow) -> bool {
    exists|i: int| 0 <= i < a.len() && has_behind(#[trigger] a[i], k, r)
}

proof fn lemma_taken_more(a: Seq<SRow>, j: int, k: nat, r: SRow)
    requires
        0 <= j < a.len(),
    ensures
        taken(a.take(j + 1), k, r) == (taken(a.take(j), k, r) || has_behind(a[j], k, r)),
{
    let (p, q) = (a.take(j), a.take(j + 1));
    assert(q[j] == a[j]);
    if taken(p, k, r) {
        let i = choose|i: int| 0 <= i < p.len() && has_behind(#[trigger] p[i], k, r);
        assert(q[i] == p[i]);
    }
    if taken(q, k, r) {
        let i = choose|i: int| 0 <= i < q.len() && has_behind(#[trigger] q[i], k, r);
        if i < j {
            assert(p[i] == q[i]);
        }
    }
}

/// Which rows `t` of the table are behind one of the rows `a`.
#[verifier::spinoff_prover]
fn marks_exec(c: &mut Tally, a: &Pile<Row>, k: usize, t: &Pile<Row>, sc: &Schema, Tracked(p): Tracked<&mut Room>) -> (r: Pile<bool>)
    requires
        schema_wf(sc@),
        sorted_rows(sc@, rows(t@)),
        forall|i: int| 0 <= i < t@.len() ==> (#[trigger] t@[i])@.len() == sc@.cols.len(),
        old(p).n() == t@.len(),
    ensures
        final(p).n() == 0,
        final(c).n() <= old(c).n() + a@.len() * (1 + lg(t@.len())),
        r@.len() == t@.len(),
        forall|i: int| 0 <= i < t@.len() ==> #[trigger] r@[i] == taken(rows(a@), k as nat, rows(t@)[i]),
{
    hide(sorted_rows);
    hide(schema_wf);
    let ghost c0 = c.n();
    let ghost (av, tv) = (rows(a@), rows(t@));
    let ghost one = 1 + lg(t@.len());
    let n = t.len();
    let mut out: Pile<bool> = Pile::new();
    let mut i = 0;
    while i < n
        invariant
            i <= n == t@.len(),
            out@.len() == i,
            p.n() == n - i,
            forall|q: int| 0 <= q < i ==> !(#[trigger] out@[q]),
        decreases n - i,
    {
        out.push(false, Tracked(p));
        i += 1;
    }
    let w = sc.cols.len();
    let mut j = 0;
    while j < a.len()
        invariant
            j <= a@.len(),
            n == t@.len() == out@.len(),
            w == sc@.cols.len(),
            schema_wf(sc@),
            sorted_rows(sc@, tv),
            av == rows(a@),
            tv == rows(t@),
            one == 1 + lg(t@.len()),
            p.n() == 0,
            forall|i: int| 0 <= i < t@.len() ==> (#[trigger] t@[i])@.len() == sc@.cols.len(),
            c.n() <= c0 + j * one,
            forall|i: int| 0 <= i < n ==> #[trigger] out@[i] == taken(av.take(j as int), k as nat, tv[i]),
        decreases a@.len() - j,
    {
        let x = a.at(j);
        let ghost before = out@;
        assert(av[j as int] == vals(x@));
        assert((j + 1) * one == j * one + one) by (nonlinear_arith);
        let ghost mut hit: int = -1;
        if x.len() >= k && x.len() - k == w {
            let y = tail_exec(x, k);
            assert(vals(y@).len() == y@.len());
            if let Some(i) = find(c, t, sc, &y) {
                out.set(i, true);
                proof {
                    hit = i as int;
                }
            }
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] out@[i] == taken(av.take(j + 1), k as nat, tv[i]) by {
            lemma_taken_more(av, j as int, k as nat, tv[i]);
            assert(tv[i].len() == w) by {
                assert(t@[i]@.len() == w);
            }
            assert(before[i] == taken(av.take(j as int), k as nat, tv[i]));
        }
        j += 1;
    }
    assert(av.take(j as int) =~= av);
    out
}

/// All rows of the table.
#[verifier::spinoff_prover]
fn whole_exec<M: OrderedMap>(m: &mut Meter<M>, tab: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<Pile<Row>, M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tab@, db),
        tab@.len() == 1,
    ensures
        final(m).base() == old(m).base(),
        ({
            let t = db[tab@[0].name@];
            let c = collect_cost(whole_stage(t), seq![t]);
            match r {
                Ok(v) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& rows(v@) == t.rows
                    &&& v@.len() == t.rows.len()
                    &&& forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i])@.len() == t.schema.cols.len()
                    &&& table_wf(t)
                    &&& spent(old(m).work(), final(m).work(), c, v@.len(), true)
                },
                Err(_) => broken(*final(m)) && spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
{
    hide(stores);
    hide(schema_wf);
    hide(scan_cost);
    hide(cross);
    hide(steps);
    hide(sorted_rows);
    let ghost tb = db[tab@[0].name@];
    let sc = &tab[0].schema;
    let w = sc.cols.len();
    proof {
        assert(tab_ok(tab@[0], db));
        lemma_ready_wf(*m, db, tab@[0].name@);
        assert(tab_rows(tab@, db) =~= seq![tb.rows]);
        assert(tab_tables(tab@, db) =~= seq![tb]);
        lemma_cross_one(tb.rows);
        assert forall|i: int| 0 <= i < tb.rows.len() implies (#[trigger] tb.rows[i]).len() == w by {
            assert(row_ok(tb.schema, tb.rows[i]));
        }
        assert(sc@.cols.len() == w);
        lemma_whole(whole_stage(tb), w as nat, tb.rows);
    }
    let st = own_stage(&RExpr::Lit(Val::Bool(true)), w);
    match collect_scan(m, &st, tab, Ghost(db))? {
        Ok(t) => {
            assert(rows(t@).len() == t@.len());
            assert forall|i: int| 0 <= i < t@.len() implies (#[trigger] t@[i])@.len() == w by {
                assert(rows(t@)[i].len() == t@[i]@.len());
            }
            Ok(t)
        },
        Err(_) => {
            assert(false);
            Ok(Pile::new())
        },
    }
}

/// Those of the table's rows `t` that have no mark, behind the rows `a`.
#[verifier::spinoff_prover]
fn unmarked_exec(a: Pile<Row>, k: usize, t: &Pile<Row>, marks: &Pile<bool>, Tracked(p): Tracked<&mut Room>) -> (out: Pile<Row>)
    requires
        marks@.len() == t@.len() == old(p).n(),
        forall|i: int| 0 <= i < t@.len() ==> #[trigger] marks@[i] == taken(rows(a@), k as nat, rows(t@)[i]),
    ensures
        rows(out@) == rows(a@) + alone(rows(a@), k as nat, rows(t@)),
        a@.len() <= out@.len() <= a@.len() + t@.len(),
        final(p).n() + out@.len() == a@.len() + t@.len(),
{
    let ghost av = rows(a@);
    let ghost rs = rows(t@);
    let n = t.len();
    let mut out = a;
    let mut i = 0;
    assert(rs.take(0) =~= Seq::empty());
    assert(av + Seq::<SRow>::empty() =~= av);
    while i < n
        invariant
            i <= n == t@.len() == marks@.len(),
            rs == rows(t@),
            forall|i: int| 0 <= i < n ==> #[trigger] marks@[i] == taken(av, k as nat, rs[i]),
            rows(out@) == av + alone(av, k as nat, rs.take(i as int)),
            p.n() + out@.len() == n + a@.len(),
            a@.len() <= out@.len() <= a@.len() + i,
        decreases n - i,
    {
        let ghost o = out@;
        assert(rs.take(i + 1).drop_last() =~= rs.take(i as int));
        assert(rs.take(i + 1).last() == rs[i as int]);
        assert(marks@[i as int] == taken(av, k as nat, rs[i as int]));
        if !*marks.at(i) {
            let x = behind(k, t.at(i));
            assert(vals(t@[i as int]@) == rs[i as int]);
            out.push(x, Tracked(p));
            assert(rows(out@) =~= rows(o).push(vals(x@)));
            assert(rows(out@) =~= av + alone(av, k as nat, rs.take(i + 1)));
        }
        i += 1;
    }
    assert(rs.take(n as int) =~= rs);
    out
}

/// `sem::alone`, behind the rows `a`.
#[verifier::spinoff_prover]
pub fn alone_exec<M: OrderedMap>(m: &mut Meter<M>, a: Pile<Row>, s: &Step, tab: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<Pile<Row>, M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tab@, db),
        tab@.len() == 1,
        tab@[0].name@ == s.table@,
        old(m).work().held >= a@.len(),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && rows(v@) == rows(a@) + alone(
                rows(a@),
                cols_before(s@),
                db[s.table@].rows,
            ) && swapped(old(m).work(), final(m).work(), alone_cost(a@.len(), db[s.table@]), a@.len(), v@.len()),
            Err(_) => broken(*final(m)) && spent(old(m).work(), final(m).work(), alone_cost(a@.len(), db[s.table@]), 0, false),
        },
{
    hide(stores);
    hide(schema_wf);
    hide(collect_cost);
    hide(sorted_rows);
    hide(alone);
    hide(taken);
    let sc = &tab[0].schema;
    proof {
        assert(tab_ok(tab@[0], db));
        assert(a@.len() * (1 + lg(db[s.table@].rows.len())) >= 0) by (nonlinear_arith);
    }
    let t = whole_exec(m, tab, Ghost(db))?;
    let k = if s.to >= s.width {
        s.to - s.width
    } else {
        0
    };
    let n = t.len();
    let mut c = Tally::new();
    let Tracked(mut place) = m.take(Ghost(n as nat));
    let marks = marks_exec(&mut c, &a, k, &t, sc, Tracked(&mut place));
    m.compared(Ghost(c.n()));
    let Tracked(mut place) = m.take(Ghost(n as nat));
    let out = unmarked_exec(a, k, &t, &marks, Tracked(&mut place));
    m.give(marks.free());
    m.give(t.free());
    m.give(Tracked(place));
    Ok(out)
}

} // verus!
