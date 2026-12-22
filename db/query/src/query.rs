//! Running a bound SELECT, proved equal to `sem::run_query`; and the scan that UPDATE and DELETE start with.
use crate::agg::*;
use crate::ast::*;
use crate::bind::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::eval::*;
use crate::join::*;
use crate::map::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::pile::*;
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
/// The rows `rs` go: their places are among those that `p` has afterwards.
fn finish_exec(c: &mut Tally, rs: Pile<Row>, desc: &Vec<bool>, win: &Window, Ghost(q): Ghost<SQuery>, Ghost(w): Ghost<nat>, Tracked(p): Tracked<&mut Room>) -> (r: Pile<Row>)
    requires
        old(p).n() >= rs@.len(),
        wide(rs@, w),
        desc@.len() <= w,
        q.desc == desc@,
        q.win == win@,
    ensures
        rows(r@) == finish(rows(rs@), q),
        r@.len() <= rs@.len(),
        final(p).n() == old(p).n() + rs@.len() - r@.len(),
        old(c).n() <= final(c).n() <= old(c).n() + sort_cost(rs@.len()),
{
    let nkeys = desc.len();
    let ghost all = sort(rows(rs@), desc@);
    let s = sort_exec(c, rs, desc, Ghost(w));
    let ghost s0 = s@;
    let lo: usize = if win.skip >= s.len() as u64 {
        s.len()
    } else {
        win.skip as usize
    };
    let left = s.len() - lo;
    let n: usize = match win.take {
        Some(n) => if n < left as u64 { n as usize } else { left },
        None => left,
    };
    let t = s.cut(lo, n, Tracked(p));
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
    let mut out: Pile<Row> = Pile::new();
    let ghost p1 = p.n();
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
            p.n() == p1 - i,
            p1 >= t@.len(),
            forall|j: int| 0 <= j < i ==> vals((#[trigger] out@[j])@) == want[j],
        decreases t@.len() - i,
    {
        let r = t.at(i);
        assert(t@[i as int]@.len() == w);
        let x = tail_exec(r, nkeys);
        assert(rows(t@)[i as int] == vals(r@));
        out.push(x, Tracked(p));
        i += 1;
    }
    let Tracked(places) = t.free();
    proof {
        p.join(places);
    }
    assert(rows(out@) =~= want);
    out
}

pub fn tail_exec(r: &Row, k: usize) -> (x: Row)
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

fn cap_exec(win: &Window, desc: &Vec<bool>, distinct: bool, Ghost(q): Ghost<SQuery>) -> (r: Option<u128>)
    requires
        q.desc == desc@,
        q.win == win@,
        q.distinct == distinct,
    ensures
        capv(r) == cap_of(q),
{
    match win.take {
        Some(n) => if desc.len() == 0 && !distinct {
            Some(win.skip as u128 + n as u128)
        } else {
            None
        },
        None => None,
    }
}

/// `sem::agg_stage`
fn agg_stage_exec<'a>(pred: XExpr<'a>, g: &Vec<usize>, aggs: Vec<Agg<'a>>) -> (r: (Stage<'a>, Vec<AggFn>))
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
            forall|j: int| 0 <= j < i ==> rv(#[trigger] out@[j]) == RExpr::<Seq<u8>, Seq<SVal>>::Col(g@[j]),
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
            forall|j: int| 0 <= j < g@.len() ==> rv(#[trigger] out@[j]) == RExpr::<Seq<u8>, Seq<SVal>>::Col(g@[j]),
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
    assert(rvs(out@) =~= g@.map_values(|i: usize| RExpr::<Seq<u8>, Seq<SVal>>::Col(i)) + a.map_values(|a: SAgg| a.arg));
    (Stage { pred, out, cap: None }, fns)
}

/// Groups the rows `src`, which are in memory, and runs the stage `st` over the groups. The rows go, and the result stays.
fn run_groups<M: OrderedMap>(m: &mut Meter<M>, src: Pile<Row>, ng: usize, fns: &Vec<AggFn>, st: &Stage) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        wide(src@, ng as nat + fns@.len()),
        old(m).work().held >= src@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, n, k) = (old(m).work(), final(m).work(), src@.len(), group_most(src@.len(), ng as int));
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps <= w0.cmps + group_cost(n, ng as int) + aggs_cost(fns@, n)
            &&& w1.held == w0.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, (w0.held + aggs_held(fns@, n) + 2 * k) as nat)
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
    let ghost x = aggs_held(fns@, n);
    let Tracked(mut places) = m.take(Ghost(k + x));  // for the groups, and the copies that COUNT(DISTINCT) sorts
    let gs = group_rows_exec(&mut c, src, ng, fns, Tracked(&mut places));
    m.give(Tracked(places));
    m.compared(Ghost(c.n()));
    match gs {
        Err(e) => Err(e),
        Ok(gs) => {
            let r = collect_exec(m, st, gs.all());
            m.give(gs.free());
            r
        },
    }
}

/// The rows without repetitions, if `distinct`.
pub fn distinct_exec(c: &mut Tally, rs: Pile<Row>, distinct: bool, w: usize, Tracked(p): Tracked<&mut Room>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        old(p).n() >= rs@.len(),
        wide(rs@, w as nat),
    ensures
        old(c).n() <= final(c).n() <= old(c).n() + if distinct && w > 0 { group_cost(rs@.len(), w as int) } else { 0 },
        r matches Ok(v) ==> wide(v@, w as nat) && v@.len() <= rs@.len(),
        final(p).n() == old(p).n() + rs@.len() - if r is Ok { r->Ok_0@.len() } else { 0 },
        match r {
            Ok(v) => Ok::<Seq<SRow>, SqlErr>(rows(v@)),
            Err(e) => Err(e),
        } == if distinct && w > 0 {
            group_rows(rows(rs@), w as int, Seq::empty())
        } else {
            Ok(rows(rs@))
        },
{
    if distinct && w > 0 {
        let none: Vec<AggFn> = Vec::new();
        assert(none@ =~= Seq::empty());
        assert(aggs_cost(none@, rs@.len()) == 0);
        group_rows_exec(c, rs, w, &none, Tracked(p))
    } else {
        Ok(rs)
    }
}

/// From the rows that the last stage gave, which are in memory, to the result.
#[verifier::spinoff_prover]
fn last_rows<M: OrderedMap>(m: &mut Meter<M>, rs: Pile<Row>, desc: &Vec<bool>, win: &Window, distinct: bool, width: usize, Ghost(q): Ghost<SQuery>) -> (r:
    Result<Pile<Row>, SqlErr>)
    requires
        wide(rs@, width as nat),
        width == q.out.len(),
        desc@.len() <= width,
        q.desc == desc@,
        q.win == win@,
        q.distinct == distinct,
        old(m).work().held >= rs@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, n) = (old(m).work(), final(m).work(), rs@.len());
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps <= w0.cmps + distinct_cost(q, n) + sort_cost(n)
            &&& w1.held == w0.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, w0.held + n)
            &&& r matches Ok(v) ==> v@.len() <= n
        }),
        match r {
            Ok(v) => unrepeated(rows(rs@), q) matches Ok(d) && finish(d, q) == rows(v@),
            Err(e) => unrepeated(rows(rs@), q) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(group_cost);
    hide(sort_cost);
    hide(group_rows);
    hide(finish);
    let ghost n = rs@.len();
    let mut c = Tally::new();
    let Tracked(mut places) = m.take(Ghost(n));  // for what is made of the rows
    let d = distinct_exec(&mut c, rs, distinct, width, Tracked(&mut places));
    proof {
        assert(group_cost(n, 0) == 0) by {
            reveal(group_cost);
        }
    }
    let rs = match d {
        Ok(rs) => rs,
        Err(e) => {
            m.compared(Ghost(c.n()));
            m.give(Tracked(places));
            return Err(e);
        },
    };
    proof {
        lemma_sort_cost_up(rs@.len(), n);
    }
    let r = finish_exec(&mut c, rs, desc, win, Ghost(q), Ghost(width as nat), Tracked(&mut places));
    m.compared(Ghost(c.n()));
    m.give(Tracked(places));
    Ok(r)
}

/// Grouping, if there is any; `last` is then the stage over the groups.
#[verifier::spinoff_prover]
fn grouped_exec<M: OrderedMap>(m: &mut Meter<M>, rs: Pile<Row>, group: Option<(usize, Vec<AggFn>)>, last: &Stage, Ghost(q): Ghost<SQuery>) -> (r:
    Result<Pile<Row>, SqlErr>)
    requires
        group_as(group, last@, q),
        wide(rs@, first_stage(q).out.len()),
        old(m).work().held >= rs@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, n) = (old(m).work(), final(m).work(), rs@.len());
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps
            &&& w1.held == w0.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, (w0.held + end_peak(q, n)) as nat)
            &&& match r {
                Ok(v) => wide(v@, q.out.len()) && 2 * v@.len() <= n + end_peak(q, n) && w1.cmps + distinct_cost(q, v@.len()) + sort_cost(
                    v@.len(),
                ) <= w0.cmps + end_cmps(q, n),
                Err(_) => w1.cmps <= w0.cmps + end_cmps(q, n),
            }
        }),
        match r {
            Ok(v) => grouped(rows(rs@), q) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
            Err(e) => grouped(rows(rs@), q) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(group_cost);
    hide(group_most);
    hide(group_rows);
    hide(sort_cost);
    hide(distinct_cost);
    hide(collect);
    match group {
        None => Ok(rs),
        Some((ng, fns)) => {
            let ghost k = group_most(rs@.len(), ng as int);
            let r = run_groups(m, rs, ng, &fns, last);
            proof {
                if r is Ok {
                    lemma_end_cost_up(q, r->Ok_0@.len(), k);
                }
            }
            r
        },
    }
}

/// The parts of a query as `grouped_exec` takes them.
pub open spec fn group_as(group: Option<(usize, Vec<AggFn>)>, last: SStage, q: SQuery) -> bool {
    match (group, q.group) {
        (None, None) => true,
        (Some((ng, fns)), Some((g, aggs))) => {
            &&& ng == g.len()
            &&& fns@ == fns_of(aggs)
            &&& last == (SStage { pred: q.having, out: q.out, cap: cap_of(q) })
        },
        _ => false,
    }
}

/// `sem::end_query`
#[verifier::spinoff_prover]
pub fn end_exec<M: OrderedMap>(m: &mut Meter<M>, rs: Pile<Row>, e: Ending, Ghost(q): Ghost<SQuery>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        e.of(q),
        wide(rs@, first_stage(q).out.len()),
        old(m).work().held >= rs@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, n) = (old(m).work(), final(m).work(), rs@.len());
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps <= w0.cmps + end_cmps(q, n)
            &&& w1.held == w0.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, (w0.held + end_peak(q, n)) as nat)
        }),
        match r {
            Ok(v) => end_query(rows(rs@), q) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
            Err(e) => end_query(rows(rs@), q) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(end_cmps);
    hide(end_peak);
    hide(sort_cost);
    hide(distinct_cost);
    hide(grouped);
    hide(unrepeated);
    hide(finish);
    hide(first_stage);
    let rs = match grouped_exec(m, rs, e.group, &e.last, Ghost(q)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    last_rows(m, rs, &e.desc, &e.win, e.distinct, e.width, Ghost(q))
}

/// What a query does after its first pass.
pub struct Ending<'a> {
    pub group: Option<(usize, Vec<AggFn>)>,
    pub last: Stage<'a>,
    pub distinct: bool,
    pub width: usize,
    pub desc: Vec<bool>,
    pub win: Window,
}

impl<'a> Ending<'a> {
    pub open spec fn of(&self, q: SQuery) -> bool {
        &&& group_as(self.group, self.last@, q)
        &&& self.distinct == q.distinct
        &&& self.width == q.out.len()
        &&& self.desc@ == q.desc
        &&& self.desc@.len() <= self.width
        &&& self.win@ == q.win
    }
}

/// What a query does until its first pass is over.
pub struct Beginning<'a> {
    pub base: Stage<'a>,
    pub steps: Vec<Step<'a>>,
    pub first: Stage<'a>,
}

impl<'a> Beginning<'a> {
    pub open spec fn of(&self, q: SQuery) -> bool {
        &&& self.base@ == base_stage(q)
        &&& stepsv(self.steps@) == q.steps
        &&& self.first@ == first_stage(q)
    }
}

/// The parts of a query, and the names of its columns.
pub fn stages<'a>(q: Query<'a>) -> (r: (Beginning<'a>, Ending<'a>, Vec<Vec<u8>>))
    requires
        q.desc@.len() <= q.out@.len(),
    ensures
        r.0.of(q@),
        r.1.of(q@),
        names(r.2@) == q@.names,
{
    let ghost sq = q@;
    let cap = cap_exec(&q.win, &q.desc, q.distinct, Ghost(sq));
    let Query { tables: _, base, on, steps, pred, group, having, out, desc, tys: _, names: cols, distinct, win } = q;
    let base = own_stage(&on, base);
    let width = out.len();
    match group {
        None => (
            Beginning { base, steps, first: Stage { pred, out, cap } },
            Ending { group: None, last: Stage { pred: having, out: Vec::new(), cap: None }, distinct, width, desc, win },
            cols,
        ),
        Some((g, aggs)) => {
            let (first, fns) = agg_stage_exec(pred, &g, aggs);
            (
                Beginning { base, steps, first },
                Ending { group: Some((g.len(), fns)), last: Stage { pred: having, out, cap }, distinct, width, desc, win },
                cols,
            )
        },
    }
}

/// A stage over the tables, with what it keeps.
fn pass_exec<M: OrderedMap>(m: &mut Meter<M>, st: &Stage, tabs: &Vec<Tab>, Ghost(ts): Ghost<Seq<STable>>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == ts,
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = pass_cost(st@, ts);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v@.len()) && v@.len() <= c.peak,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(st@, cross(Seq::empty(), rows_of(ts))) == Ok::<
                Seq<SRow>,
                SqlErr,
            >(rows(v@)) && wide(v@, st.out@.len()),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(
                st@,
                cross(Seq::empty(), rows_of(ts)),
            ) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(stores);
    hide(db_wf);
    hide(collect);
    hide(cross);
    assert(tab_rows(tabs@, db) =~= rows_of(ts));
    match collect_scan(m, st, tabs, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(Err(e)) => Err(DbErr::Sql(e)),
        Ok(Ok(rs)) => Ok(rs),
    }
}

/// `sem::first_rows`
#[verifier::spinoff_prover]
pub fn first_exec<M: OrderedMap>(m: &mut Meter<M>, b: Beginning, tabs: &Vec<Tab>, more: &Vec<Vec<Tab>>, Ghost(q): Ghost<SQuery>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        b.of(q),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == tables_of(q.tables, db),
        more_ok(more@, q.steps, db),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = first_cost(q, db);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v@.len()) && v@.len() <= c.peak,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && first_rows(q, db) == Ok::<Seq<SRow>, SqlErr>(rows(v@))
                && wide(v@, first_stage(q).out.len()),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && first_rows(q, db) == Err::<
                Seq<SRow>,
                SqlErr,
            >(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(pass_cost);
    hide(steps_cost);
    hide(join_steps);
    hide(stores);
    hide(db_wf);
    hide(collect);
    hide(cross);
    hide(tabs_ok);
    hide(first_stage);
    hide(base_stage);
    let ghost ts = tables_of(q.tables, db);
    proof {
        assert(rows_of(ts) =~= q.tables.map_values(|n: Name| db[n].rows));
        assert(rvs(b.first.out@).len() == b.first.out@.len());
        assert(stepsv(b.steps@).skip(0) =~= q.steps);
    }
    if b.steps.len() == 0 {
        return pass_exec(m, &b.first, tabs, Ghost(ts), Ghost(db));
    }
    let ws = match pass_exec(m, &b.base, tabs, Ghost(ts), Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let src = match join_steps_exec(m, ws, &b.steps, more, 0, Ghost(db)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(Err(e)) => return Err(DbErr::Sql(e)),
        Ok(Ok(v)) => v,
    };
    let ghost n = src@.len();
    assert(rows(src@).len() == n);
    let r = collect_exec(m, &b.first, src.all());
    m.give(src.free());
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

/// Runs a bound query over its tables; gives the names of the columns and the rows.
#[verifier::spinoff_prover]
pub fn run_query_exec<M: OrderedMap>(m: &mut Meter<M>, q: Query, tabs: &Vec<Tab>, more: &Vec<Vec<Tab>>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Vec<u8>>, Pile<Row>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == tables_of(q@.tables, db),
        more_ok(more@, q@.steps, db),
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
    hide(first_cost);
    hide(first_rows);
    hide(stores);
    hide(db_wf);
    hide(end_cmps);
    hide(end_peak);
    hide(end_query);
    hide(first_stage);
    hide(tabs_ok);
    hide(more_ok);
    let ghost sq = q@;
    let (first, end, cols) = stages(q);
    let rs = match first_exec(m, first, tabs, more, Ghost(sq), Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    assert(rows(rs@).len() == rs@.len());
    match end_exec(m, rs, end, Ghost(sq)) {
        Ok(r) => Ok((cols, r)),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

// ---- UPDATE and DELETE ----

pub proof fn lemma_eval_own(out: Seq<SRExpr>, r: SRow, k: nat)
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
        assert(es.last() == RExpr::<Seq<u8>, Seq<SVal>>::Col(p as usize));
        if let Ok(o) = eval_all(out, r) {
            assert((o + r.take(p as int)).push(r[p as int]) =~= o + r.take(k as int));
        }
    }
}

pub proof fn lemma_steps_last(q: SStage, acc: Acc, s: Seq<SRow>)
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
    (Pile<Row>, Pile<Row>),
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
            let Tracked(mut places) = m.take(Ghost(both@.len()));  // a row was both
            let (new, old) = unzip(both, k, Ghost(n as nat), Tracked(&mut places));
            m.give(Tracked(places));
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

fn reverse(v: Pile<Row>) -> (r: Pile<Row>)
    ensures
        r@ == v@.reverse(),
{
    let mut v = v;
    let ghost v0 = v@;
    let mut out: Pile<Row> = Pile::new();
    let tracked mut at_hand = Room::none();
    assert(v@ =~= v0.take(v@.len() as int));
    assert(out@ =~= v0.reverse().take(0));
    loop
        invariant
            at_hand.n() == 0,
            v@.len() <= v0.len(),
            v@ == v0.take(v@.len() as int),
            out@ == v0.reverse().take(v0.len() - v@.len()),
        ensures
            out@ == v0.reverse(),
        decreases v@.len(),
    {
        let ghost n = v@.len() as int;
        match v.pop(Tracked(&mut at_hand)) {
            Some(x) => {
                out.push(x, Tracked(&mut at_hand));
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
fn unzip(both: Pile<Row>, k: usize, Ghost(n): Ghost<nat>, Tracked(p): Tracked<&mut Room>) -> (r: (Pile<Row>, Pile<Row>))
    requires
        old(p).n() >= both@.len(),
        wide(both@, k as nat + n),
    ensures
        wide(r.0@, k as nat),
        wide(r.1@, n),
        r.0@.len() == both@.len(),
        r.1@.len() == both@.len(),
        final(p).n() == old(p).n() - both@.len(),
        forall|i: int| 0 <= i < both@.len() ==> vals((#[trigger] both@[i])@) == vals(r.0@[i]@) + vals(r.1@[i]@),
{
    let ghost b0 = both@;
    let mut rev = reverse(both);
    let ghost r0 = rev@;
    let mut a: Pile<Row> = Pile::new();
    let mut b: Pile<Row> = Pile::new();
    loop
        invariant
            p.n() == old(p).n() - a@.len(),
            old(p).n() >= b0.len(),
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
        match rev.pop(Tracked(p)) {
            None => break,
            Some(x) => {
                let mut x = x;
                assert(x == r0[rl - 1]);
                assert(x == b0[j]);
                let ghost x0 = x@;
                let y = x.split_off(k);
                assert(vals(x0) =~= vals(x@) + vals(y@));
                assert(rev@ =~= r0.take(rl - 1));
                a.push(x, Tracked(p));
                b.push(y, Tracked(p));
            },
        }
    }
    (a, b)
}

} // verus!
