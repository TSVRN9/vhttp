//! Running a bound SELECT, proved equal to `sem::run_query`; and the scan that UPDATE and DELETE start with.
use crate::agg::*;
use crate::ast::*;
use crate::bind::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::eval::*;
use crate::map::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::scan::*;
#[cfg(verus_only)]
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

/// ORDER BY, LIMIT and OFFSET, and the sort keys dropped (`sem::finish`).
fn finish_exec(c: &mut Tally, rs: Vec<Row>, desc: &Vec<bool>, win: &Window, Ghost(q): Ghost<SQuery>, Ghost(w): Ghost<nat>) -> (r: Vec<Row>)
    requires
        wide(rs@, w),
        desc@.len() <= w,
        q.desc == desc@,
        q.win == win@,
    ensures
        rows(r@) == finish(rows(rs@), q),
        r@.len() <= rs@.len(),
        old(c).n() <= final(c).n() <= old(c).n() + sort_cost(rs@.len()),
{
    let nkeys = desc.len();
    let ghost all = sort(rows(rs@), desc@);
    let mut s = sort_exec(c, rs, desc, Ghost(w));
    let ghost s0 = s@;
    let lo: usize = if win.skip >= s.len() as u64 {
        s.len()
    } else {
        win.skip as usize
    };
    let mut t = s.split_off(lo);
    if let Some(n) = win.take {
        if n < t.len() as u64 {
            t.truncate(n as usize);
        }
    }
    proof {
        assert(all.len() == s0.len());
        assert(rows(t@) =~= cut(all, win@));
        assert(wide(t@, w)) by {
            assert forall|i: int| 0 <= i < t@.len() implies (#[trigger] t@[i])@.len() == w by {
                assert(t@[i] == s0[lo + i]);
            }
        }
    }
    let ghost want = finish(rows(rs@), q);
    if nkeys == 0 {
        assert(want =~= rows(t@)) by {
            assert forall|i: int| 0 <= i < want.len() implies want[i] == rows(t@)[i] by {
                assert(rows(t@)[i].skip(0) =~= rows(t@)[i]);
            }
        }
        return t;
    }
    let mut out: Vec<Row> = Vec::with_capacity(t.len());
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            wide(t@, w),
            nkeys <= w,
            nkeys == q.desc.len(),
            want == cut(all, q.win).map_values(|r: SRow| r.skip(q.desc.len() as int)),
            rows(t@) == cut(all, q.win),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> vals((#[trigger] out@[j])@) == want[j],
        decreases t@.len() - i,
    {
        let r = &t[i];
        assert(t@[i as int]@.len() == w);
        let x = tail_exec(r, nkeys);
        assert(rows(t@)[i as int] == vals(r@));
        out.push(x);
        i += 1;
    }
    assert(rows(out@) =~= want);
    out
}

fn tail_exec(r: &Row, k: usize) -> (x: Row)
    requires
        k <= r@.len(),
    ensures
        vals(x@) == vals(r@).skip(k as int),
{
    let mut x: Row = Vec::with_capacity(r.len() - k);
    let mut j = k;
    while j < r.len()
        invariant
            k <= j <= r@.len(),
            x@.len() == j - k,
            forall|i: int| 0 <= i < x@.len() ==> (#[trigger] x@[i])@ == r@[k + i]@,
        decreases r@.len() - j,
    {
        x.push(r[j].copy());
        j += 1;
    }
    assert(vals(x@) =~= vals(r@).skip(k as int));
    x
}

fn cap_exec(win: &Window, desc: &Vec<bool>, Ghost(q): Ghost<SQuery>) -> (r: Option<u128>)
    requires
        q.desc == desc@,
        q.win == win@,
    ensures
        capv(r) == cap_of(q),
{
    match win.take {
        Some(n) => if desc.len() == 0 {
            Some(win.skip as u128 + n as u128)
        } else {
            None
        },
        None => None,
    }
}

/// `sem::agg_stage`
fn agg_stage_exec(pred: XExpr, g: &Vec<usize>, aggs: Vec<Agg>) -> (r: (Stage, Vec<AggFn>))
    ensures
        r.0@ == agg_stage(rv(pred), g@, aggsv(aggs@)),
        r.0.out@.len() == g@.len() + aggs@.len(),
        r.1@ == aggsv(aggs@).map_values(|a: SAgg| a.f),
{
    let mut out: Vec<XExpr> = Vec::new();
    let mut fns: Vec<AggFn> = Vec::new();
    let mut i = 0;
    while i < g.len()
        invariant
            i <= g@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> rv(#[trigger] out@[j]) == RExpr::<Seq<u8>>::Col(g@[j]),
        decreases g@.len() - i,
    {
        out.push(RExpr::Col(g[i]));
        i += 1;
    }
    let mut i = 0;
    while i < aggs.len()
        invariant
            i <= aggs@.len(),
            out@.len() == g@.len() + i,
            fns@.len() == i,
            forall|j: int| 0 <= j < g@.len() ==> rv(#[trigger] out@[j]) == RExpr::<Seq<u8>>::Col(g@[j]),
            forall|j: int| g@.len() <= j < out@.len() ==> rv(#[trigger] out@[j]) == rv(aggs@[j - g@.len()].arg),
            forall|j: int| 0 <= j < i ==> fns@[j] == aggs@[j].f,
        decreases aggs@.len() - i,
    {
        fns.push(aggs[i].f);
        out.push(crate::dml::copy_expr(&aggs[i].arg));
        i += 1;
    }
    let ghost a = aggsv(aggs@);
    assert(fns@ =~= a.map_values(|a: SAgg| a.f));
    assert(rvs(out@) =~= g@.map_values(|i: usize| RExpr::<Seq<u8>>::Col(i)) + a.map_values(|a: SAgg| a.arg));
    (Stage { pred, out, cap: None }, fns)
}

/// Groups the rows `src`, which are in memory, and runs the stage `st` over the groups. The rows go, and the result stays.
fn run_groups<M: OrderedMap>(m: &mut Meter<M>, src: Vec<Row>, ng: usize, fns: &Vec<AggFn>, st: &Stage) -> (r: Result<Vec<Row>, SqlErr>)
    requires
        wide(src@, ng as nat + fns@.len()),
        old(m).work().held >= src@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, n, k) = (old(m).work(), final(m).work(), src@.len(), group_most(src@.len(), ng as int));
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps <= w0.cmps + group_cost(n, ng as int)
            &&& w1.held == w0.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, (w0.held + 2 * k) as nat)
            &&& r matches Ok(v) ==> v@.len() <= k
        }),
        ({
            let gs = group_rows(rows(src@), ng as int, fns@);
            match r {
                Ok(v) => gs is Ok && collect(st@, gs->Ok_0) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(v@, st.out@.len()),
                Err(e) => gs == Err::<Seq<SRow>, SqlErr>(e) || gs is Ok && collect(st@, gs->Ok_0) == Err::<Seq<SRow>, SqlErr>(e),
            }
        }),
{
    hide(group_cost);
    hide(group_most);
    hide(group_rows);
    hide(collect);
    let mut c = Tally::new();
    let ghost n = src@.len();
    let ghost k = group_most(n, ng as int);
    m.hold(Ghost(k));  // the groups
    let gs = group_rows_exec(&mut c, src, ng, fns);
    m.compared(Ghost(c.n()));
    m.free(Ghost(n));
    let r = match gs {
        Err(e) => Err(e),
        Ok(gs) => {
            m.hold(Ghost(k));  // what the stage makes of them
            let r = collect_exec(st, &gs);
            m.free(Ghost(k));
            r
        },
    };
    m.free(Ghost((k - if r is Ok { r->Ok_0@.len() } else { 0 }) as nat));
    r
}

/// Runs a bound query over its tables; gives the names of the columns and the rows.
#[verifier::spinoff_prover]
pub fn run_query_exec<M: OrderedMap>(m: &mut Meter<M>, q: Query, tabs: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Vec<u8>>, Vec<Row>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == tables_of(q@.tables, db),
        q.desc@.len() <= q.out@.len(),
    ensures
        spent(
            old(m).work(),
            final(m).work(),
            query_cost(q@, db),
            if r is Ok { r->Ok_0.1@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        final(m).base() == old(m).base(),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && run_query(q@, db) == Ok::<Seq<SRow>, SqlErr>(
                rows(v.1@),
            ) && names(v.0@) == q@.names,
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && run_query(q@, db) == Err::<
                Seq<SRow>,
                SqlErr,
            >(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(scan_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(stores);
    hide(db_wf);
    hide(sort_cost);
    hide(group_cost);
    hide(group_most);
    let ghost sq = q@;
    let cap = cap_exec(&q.win, &q.desc, Ghost(sq));
    let Query { tables: _, pred, group, having, out, desc, names: cols, win } = q;
    let ghost width = out@.len();
    let ghost ts = tables_of(sq.tables, db);
    proof {
        assert(tab_rows(tabs@, db) =~= rows_of(ts));
        assert(rows_of(ts) =~= sq.tables.map_values(|n: Name| db[n].rows));
    }
    let rs = match group {
        None => {
            let st = Stage { pred, out, cap };
            match collect_scan(m, &st, tabs, Ghost(db)) {
                Err(e) => return Err(DbErr::Store(e)),
                Ok(Err(e)) => return Err(DbErr::Sql(e)),
                Ok(Ok(rs)) => rs,
            }
        },
        Some((g, aggs)) => {
            let (first, fns) = agg_stage_exec(pred, &g, aggs);
            let src = match collect_scan(m, &first, tabs, Ghost(db)) {
                Err(e) => return Err(DbErr::Store(e)),
                Ok(Err(e)) => return Err(DbErr::Sql(e)),
                Ok(Ok(rs)) => rs,
            };
            let st = Stage { pred: having, out, cap };
            proof {
                let k = group_most(src@.len(), g@.len() as int);
                assert forall|j: nat| j <= k implies sort_cost(j) <= sort_cost(k) by {
                    lemma_sort_cost_up(j, k);
                }
            }
            match run_groups(m, src, g.len(), &fns, &st) {
                Err(e) => return Err(DbErr::Sql(e)),
                Ok(rs) => rs,
            }
        },
    };
    let ghost n = rs@.len();
    let mut c = Tally::new();
    let r = finish_exec(&mut c, rs, &desc, &win, Ghost(sq), Ghost(width));
    m.compared(Ghost(c.n()));
    m.hold(Ghost(r@.len()));
    m.free(Ghost(n));
    Ok((cols, r))
}

// ---- UPDATE and DELETE ----

/// Column `i` of the row itself.
pub open spec fn own_cols(k: nat) -> Seq<SRExpr> {
    Seq::new(k, |i: int| RExpr::Col(i as usize))
}

proof fn lemma_eval_own(out: Seq<SRExpr>, r: SRow, k: nat)
    requires
        k <= r.len(),
        k <= usize::MAX,
    ensures
        eval_all(out + own_cols(k), r) == match eval_all(out, r) {
            Ok(o) => Ok::<SRow, SqlErr>(o + r.take(k as int)),
            Err(e) => Err(e),
        },
    decreases k,
{
    let es = out + own_cols(k);
    if k == 0 {
        assert(es =~= out);
        if let Ok(o) = eval_all(out, r) {
            assert(o + r.take(0) =~= o);
        }
    } else {
        let p = (k - 1) as nat;
        lemma_eval_own(out, r, p);
        assert(es.drop_last() =~= out + own_cols(p));
        assert(es.last() == RExpr::<Seq<u8>>::Col(p as usize));
        if let Ok(o) = eval_all(out, r) {
            assert((o + r.take(p as int)).push(r[p as int]) =~= o + r.take(k as int));
        }
    }
}

proof fn lemma_steps_last(q: SStage, acc: Acc, s: Seq<SRow>)
    requires
        s.len() > 0,
    ensures
        steps(q, acc, s) == step(q, steps(q, acc, s.drop_last()), s.last()),
{
    let one = seq![s.last()];
    assert(s =~= s.drop_last() + one);
    assert(one.skip(1) =~= Seq::<SRow>::empty());
    lemma_steps_add(q, acc, s.drop_last(), one);
    reveal_with_fuel(steps, 2);
}

/// `new` followed by `old`, row by row.
pub open spec fn paired(both: Seq<SRow>, new: Seq<SRow>, old: Seq<SRow>) -> bool {
    &&& both.len() == new.len() == old.len()
    &&& forall|i: int| 0 <= i < both.len() ==> #[trigger] both[i] == new[i] + old[i]
}

/// Computing `out` and the row itself in one pass gives `out` as asked for, and the rows that the condition picks.
proof fn lemma_both(pred: SRExpr, out: Seq<SRExpr>, n: nat, rs: Seq<SRow>)
    requires
        n <= usize::MAX,
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == n,
    ensures
        match collect(SStage { pred, out: out + own_cols(n), cap: None }, rs) {
            Ok(b) => collect(SStage { pred, out, cap: None }, rs) matches Ok(a) && paired(b, a, hits(pred, rs)),
            Err(e) => collect(SStage { pred, out, cap: None }, rs) == Err::<Seq<SRow>, SqlErr>(e),
        },
    decreases rs.len(),
{
    let qa = SStage { pred, out, cap: None };
    let qb = SStage { pred, out: out + own_cols(n), cap: None };
    if rs.len() > 0 {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n by {
            assert(d[i] == rs[i]);
        }
        lemma_both(pred, out, n, d);
        lemma_steps_last(qa, Ok(Seq::empty()), rs);
        lemma_steps_last(qb, Ok(Seq::empty()), rs);
        lemma_eval_own(out, l, n);
        assert(l.take(n as int) =~= l);
    }
}

/// UPDATE's and DELETE's scan of table `t`: for the rows that `pred` picks, `out` and the row.
#[verifier::spinoff_prover]
pub fn pick<M: OrderedMap>(m: &mut Meter<M>, t: &Vec<Tab>, pred: XExpr, out: Vec<XExpr>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Row>, Vec<Row>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tabs_ok(t@, db),
        t@.len() == 1,
    ensures
        ({
            let t = db[t@[0].name@];
            let st = pick_stage(rv(pred), rvs(out@), t.schema.cols.len());
            let c = collect_cost(st, seq![t]);
            match r {
                Ok((new, _)) => new@.len() == given(st, seq![t]) && kept_of(st, seq![t]) == new@.len() && spent(
                    old(m).work(),
                    final(m).work(),
                    c,
                    2 * new@.len(),
                    true,
                ),
                Err(DbErr::Sql(_)) => spent(old(m).work(), final(m).work(), Cost { peak: c.peak + kept_of(st, seq![t]), ..c }, 0, true),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        final(m).base() == old(m).base(),
        ({
            let rs = db[t@[0].name@].rows;
            let want = collect(SStage { pred: rv(pred), out: rvs(out@), cap: None }, rs);
            match r {
                Ok((new, gone)) => {
                    &&& ready(*final(m), db)
                    &&& final(m).view() == old(m).view()
                    &&& want == Ok::<Seq<SRow>, SqlErr>(rows(new@))
                    &&& rows(gone@) == hits(rv(pred), rs)
                    &&& wide(new@, out@.len())
                    &&& wide(gone@, t@[0].schema@.cols.len())
                    &&& new@.len() == gone@.len()
                },
                Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && want == Err::<Seq<SRow>, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(scan_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(stores);
    hide(db_wf);
    let k = out.len();
    let n = t[0].schema.cols.len();
    let ghost name = t@[0].name@;
    let ghost rs = db[name].rows;
    let ghost out0 = rvs(out@);
    proof {
        assert(tab_ok(t@[0], db));
        lemma_ready_wf(*m, db, name);
        assert forall|i: int| 0 <= i < rs.len() implies (#[trigger] rs[i]).len() == n by {
            assert(row_ok(db[name].schema, rs[i]));
        }
        lemma_both(rv(pred), out0, n as nat, rs);
        lemma_cross_one(rs);
        assert(tab_rows(t@, db) =~= seq![rs]);
    }
    let mut out = out;
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            rvs(out@) == out0 + own_cols(i as nat),
        decreases n - i,
    {
        let ghost prev = out@;
        out.push(RExpr::Col(i));
        assert(rvs(out@) =~= rvs(prev).push(RExpr::Col(i)));
        assert(out0 + own_cols((i + 1) as nat) =~= (out0 + own_cols(i as nat)).push(RExpr::Col(i)));
        i += 1;
    }
    assert(rvs(out@).len() == k + n);
    assert(tab_tables(t@, db) =~= seq![db[name]]);
    assert(rvs(out@) =~= pick_stage(rv(pred), out0, n as nat).out);
    let st = Stage { pred, out, cap: None };
    match collect_scan(m, &st, t, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(Err(e)) => Err(DbErr::Sql(e)),
        Ok(Ok(both)) => {
            let ghost a = collect(SStage { pred: rv(pred), out: out0, cap: None }, rs)->Ok_0;
            let ghost h = hits(rv(pred), rs);
            let (new, old) = unzip(both, k, Ghost(n as nat));
            m.hold(Ghost(new@.len()));  // a row was both
            proof {
                lemma_hits_len(rv(pred), rs, n as nat);
                assert(h.len() == a.len() == new@.len());
                assert forall|i: int| 0 <= i < new@.len() implies rows(new@)[i] == a[i] && rows(old@)[i] == h[i] by {
                    let b = rows(both@)[i];
                    assert(b == a[i] + h[i]);
                    assert(b == vals(new@[i]@) + vals(old@[i]@));
                    assert(h[i].len() == n);
                    assert(b.take(k as int) =~= a[i]);
                    assert(b.take(k as int) =~= vals(new@[i]@));
                    assert(b.skip(k as int) =~= h[i]);
                    assert(b.skip(k as int) =~= vals(old@[i]@));
                }
                assert(rows(new@) =~= a);
                assert(rows(old@) =~= h);
            }
            Ok((new, old))
        },
    }
}

proof fn lemma_hits_len(pred: SRExpr, rs: Seq<SRow>, n: nat)
    requires
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == n,
    ensures
        forall|i: int| 0 <= i < hits(pred, rs).len() ==> (#[trigger] hits(pred, rs)[i]).len() == n,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert(rs.last() == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n by {
            assert(d[i] == rs[i]);
        }
        lemma_hits_len(pred, d, n);
        let (g, h) = (hits(pred, rs), hits(pred, d));
        assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).len() == n by {
            if i < h.len() {
                assert(g[i] == h[i]);
            }
        }
    }
}

fn reverse(v: Vec<Row>) -> (r: Vec<Row>)
    ensures
        r@ == v@.reverse(),
{
    let mut v = v;
    let ghost v0 = v@;
    let mut out: Vec<Row> = Vec::with_capacity(v.len());
    loop
        invariant
            v@.len() <= v0.len(),
            v@ == v0.take(v@.len() as int),
            out@ == v0.reverse().take(v0.len() - v@.len()),
        ensures
            out@ == v0.reverse(),
        decreases v@.len(),
    {
        let ghost n = v@.len() as int;
        match v.pop() {
            Some(x) => {
                out.push(x);
                assert(v@ =~= v0.take(n - 1));
                assert(out@ =~= v0.reverse().take(v0.len() - (n - 1)));
            },
            None => {
                assert(out@ =~= v0.reverse());
                break;
            },
        }
    }
    out
}

/// Cuts each row after its first `k` values.
fn unzip(both: Vec<Row>, k: usize, Ghost(n): Ghost<nat>) -> (r: (Vec<Row>, Vec<Row>))
    requires
        wide(both@, k as nat + n),
    ensures
        wide(r.0@, k as nat),
        wide(r.1@, n),
        r.0@.len() == both@.len(),
        r.1@.len() == both@.len(),
        forall|i: int| 0 <= i < both@.len() ==> vals((#[trigger] both@[i])@) == vals(r.0@[i]@) + vals(r.1@[i]@),
{
    let ghost b0 = both@;
    let mut rev = reverse(both);
    let ghost r0 = rev@;
    let mut a: Vec<Row> = Vec::with_capacity(rev.len());
    let mut b: Vec<Row> = Vec::with_capacity(rev.len());
    loop
        invariant
            wide(b0, k as nat + n),
            r0 == b0.reverse(),
            rev@.len() <= b0.len(),
            rev@ == r0.take(rev@.len() as int),
            a@.len() == b0.len() - rev@.len(),
            b@.len() == a@.len(),
            wide(a@, k as nat),
            wide(b@, n),
            forall|i: int| 0 <= i < a@.len() ==> vals((#[trigger] b0[i])@) == vals(a@[i]@) + vals(b@[i]@),
        ensures
            rev@.len() == 0,
        decreases rev@.len(),
    {
        let ghost j = b0.len() - rev@.len();
        let ghost rl = rev@.len() as int;
        match rev.pop() {
            None => break,
            Some(x) => {
                let mut x = x;
                assert(x == r0[rl - 1]);
                assert(x == b0[j]);
                let ghost x0 = x@;
                let y = x.split_off(k);
                assert(vals(x0) =~= vals(x@) + vals(y@));
                assert(rev@ =~= r0.take(rl - 1));
                a.push(x);
                b.push(y);
            },
        }
    }
    (a, b)
}

} // verus!
