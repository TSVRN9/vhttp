//! What ON DELETE CASCADE costs (`fall`). Every row that goes, its own or by CASCADE, pays the same way: twice a search in each table with a
//! foreign key to its table, for the rows that go with it and for those that must not need it; and the writes that take it out, and put it
//! back if the statement fails. So a DELETE that takes many rows with it costs what they are and what stands next to them, not what the
//! tables are.
use crate::ast::*;
use crate::change::*;
use crate::cost::*;
use crate::fall::*;
use crate::layout::*;
use crate::meter::*;
use crate::plan::*;
use crate::reach::*;
use crate::refs::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
use crate::sub::without_rows;
use crate::val::*;
use crate::ways::*;
use vstd::prelude::*;

verus! {

// ==== one search ====

/// Both are needed at once.
pub open spec fn plus(a: Cost, b: Cost) -> Cost {
    Cost { reads: a.reads + b.reads, writes: a.writes + b.writes, cmps: a.cmps + b.cmps, peak: a.peak + b.peak }
}

pub open spec fn at_most(a: Cost, b: Cost) -> bool {
    a.reads <= b.reads && a.writes <= b.writes && a.cmps <= b.cmps && a.peak <= b.peak
}

/// How a row with `k` in the columns `cs` is looked for: by an index that begins with some of them, or the primary key, or else in the whole
/// table.
pub open spec fn key_way(sc: SSchema, cs: Seq<usize>, k: SRow) -> SPath {
    plan(at_key(cs, k), Seq::empty(), sc)[0]
}

/// The search for the rows with `k` in the columns `cs`: `e` entries are where the path leads, and each row there is read.
pub open spec fn seek_cost(t: STable, cs: Seq<usize>, k: SRow) -> Cost {
    let e = reached(key_way(t.schema, cs, k), t.schema, t.rows);
    Cost { reads: 1 + 2 * e, writes: 0, cmps: sort_cost(e), peak: 2 + e }
}

proof fn lemma_one_conjunct(cs: Seq<usize>, k: SRow)
    ensures
        most_ways(at_key(cs, k)) == 1,
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_one_conjunct(cs.drop_last(), k);
        reveal_with_fuel(most_ways, 2);
    }
}

proof fn lemma_some_choice(e: SRExpr)
    ensures
        choices(e).len() > 0,
    decreases e,
{
    if let RExpr::Bin(BinOp::Or, a, b) = e {
        lemma_some_choice(*a);
    }
}

proof fn lemma_some_way(pred: SRExpr, row: SRow, sc: SSchema)
    ensures
        plan(pred, row, sc).len() > 0,
{
    reveal(plan);
    let p = one_path(pred, row, sc);
    if let Some(c) = split(pred, pred, row, sc, score_of(p)) {
        lemma_some_choice(c);
    }
}

proof fn lemma_each_once(q: SStage, acc: Acc, rs: Seq<SRow>, t: STable)
    ensures
        rows_cost(q, acc, Seq::empty(), rs, seq![t]).reads <= rs.len(),
        rows_cost(q, acc, Seq::empty(), rs, seq![t]).writes == 0,
        rows_cost(q, acc, Seq::empty(), rs, seq![t]).cmps == 0,
        rows_cost(q, acc, Seq::empty(), rs, seq![t]).peak == 0,
    decreases rs.len(),
{
    hide(steps);
    hide(cross);
    if rs.len() > 0 && !full(q, acc) {
        lemma_no_tables(q, acc, Seq::empty() + rs[0], seq![t].skip(1));
        lemma_each_once(q, steps(q, acc, cross(Seq::empty() + rs[0], rows_of(seq![t].skip(1)))), rs.skip(1), t);
    }
}

/// Whatever is done with the rows found.
pub proof fn lemma_seek(q: SStage, t: STable, cs: Seq<usize>, k: SRow)
    requires
        q.pred == at_key(cs, k),
    ensures
        ({
            let (c, s) = (collect_cost(q, seq![t]), seek_cost(t, cs, k));
            c.reads <= s.reads && c.writes == 0 && c.cmps <= s.cmps && c.peak < s.peak
        }),
{
    hide(rows_cost);
    let ps = plan(at_key(cs, k), Seq::empty(), t.schema);
    let p = key_way(t.schema, cs, k);
    lemma_one_conjunct(cs, k);
    lemma_most_ways(at_key(cs, k), Seq::empty(), t.schema);
    lemma_some_way(at_key(cs, k), Seq::empty(), t.schema);
    assert(ps =~= seq![p]);
    lemma_any_one(p, t.schema, t.rows);
    lemma_reached(p, t.schema, t.rows);
    lemma_each_once(q, Ok(Seq::empty()), wanted(p, t.schema, t.rows), t);
    lemma_table_cost(q, Ok(Seq::empty()), Seq::empty(), seq![t]);
    lemma_sort_cost_up(wanted(p, t.schema, t.rows).len(), reached(p, t.schema, t.rows));
}

proof fn lemma_reached_last(p: SPath, sc: SSchema, rs: Seq<SRow>)
    requires
        rs.len() > 0,
    ensures
        reached(p, sc, rs) == reached(p, sc, rs.drop_last()) + if near(p, sc, rs.last()) {
            1nat
        } else {
            0
        },
    decreases rs.len(),
{
    let t = rs.skip(1);
    if rs.len() == 1 {
        assert(rs.drop_last() =~= Seq::empty());
        assert(t =~= Seq::empty());
    } else {
        lemma_reached_last(p, sc, t);
        assert(t.drop_last() =~= rs.drop_last().skip(1));
        assert(t.last() == rs.last());
        assert(rs.drop_last()[0] == rs[0]);
    }
}

proof fn lemma_reached_less(p: SPath, sc: SSchema, a: Seq<SRow>, b: Seq<SRow>)
    requires
        within(a, b),
    ensures
        reached(p, sc, a) <= reached(p, sc, b),
    decreases b.len(),
{
    if a.len() > 0 {
        lemma_reached_last(p, sc, b);
        if within(a, b.drop_last()) {
            lemma_reached_less(p, sc, a, b.drop_last());
        } else {
            lemma_reached_last(p, sc, a);
            lemma_reached_less(p, sc, a.drop_last(), b.drop_last());
        }
    }
}

/// In a table with fewer rows a search costs less.
pub proof fn lemma_seek_less(a: STable, b: STable, cs: Seq<usize>, k: SRow)
    requires
        a.schema == b.schema,
        within(a.rows, b.rows),
    ensures
        at_most(seek_cost(a, cs, k), seek_cost(b, cs, k)),
{
    let p = key_way(a.schema, cs, k);
    lemma_reached_less(p, a.schema, a.rows, b.rows);
    lemma_sort_cost_up(reached(p, a.schema, a.rows), reached(p, a.schema, b.rows));
}

// ==== one row ====

/// A search for each foreign key of `t` to `p`, from the `i`-th on.
pub open spec fn links_toll(t: STable, i: int, p: Name, k: SRow) -> Cost
    decreases t.schema.links.len() - i,
{
    if i < 0 || i >= t.schema.links.len() {
        free_of_charge()
    } else {
        let l = t.schema.links[i];
        plus(
            if l.table == p {
                seek_cost(t, l.cols, k)
            } else {
                free_of_charge()
            },
            links_toll(t, i + 1, p, k),
        )
    }
}

/// The same in each of the tables `kids`, from the `x`-th on.
pub open spec fn kids_toll(db: SDb, kids: Seq<Name>, x: int, p: Name, k: SRow) -> Cost
    decreases kids.len() - x,
{
    if x < 0 || x >= kids.len() {
        free_of_charge()
    } else {
        plus(links_toll(db[kids[x]], 0, p, k), kids_toll(db, kids, x + 1, p, k))
    }
}

/// The searches for the rows that need the row `r` of `p`, for which the schemas of their tables are read first.
#[verifier::opaque]
pub open spec fn asks(db: SDb, p: Name, r: SRow) -> Cost {
    let sc = db[p].schema;
    let c = kids_toll(db, sc.kids, 0, p, key_of(sc, r));
    Cost { reads: 1 + sc.kids.len() + c.reads, ..c }
}

/// All for a row whose DELETE is paid already, but for the place that it has in memory: the rows that go with it are looked for, then any
/// that must not need it, and it may be put back.
pub open spec fn own_toll(db: SDb, p: Name, r: SRow) -> Cost {
    plus(plus(asks(db, p, r), asks(db, p, r)), move_cost(db[p].schema, 1))
}

/// And for one that goes by CASCADE: it is taken out, and has two places in memory when it is found (`query::pick`), then one.
pub open spec fn fall_toll(db: SDb, p: Name, r: SRow) -> Cost {
    let c = plus(own_toll(db, p, r), move_cost(db[p].schema, 1));
    Cost { peak: 2 + c.peak, ..c }
}

// ==== all rows ====

/// The sum of `f` over the rows from the `j`-th on.
pub open spec fn sum_rows(f: spec_fn(SRow) -> Cost, rs: Seq<SRow>, j: int) -> Cost
    decreases rs.len() - j,
{
    if j < 0 || j >= rs.len() {
        free_of_charge()
    } else {
        plus(f(rs[j]), sum_rows(f, rs, j + 1))
    }
}

pub open spec fn when_doomed(db: SDb, n: Name) -> spec_fn(SRow) -> Cost {
    |r: SRow| if doomed(db, n, r) { fall_toll(db, n, r) } else { free_of_charge() }
}

/// For the rows of `c` in the tables `ns` that go from `db` by CASCADE.
pub open spec fn sum_doomed(db: SDb, c: SDb, ns: Set<Name>) -> Cost
    decreases ns.len(),
{
    if ns.len() == 0 {
        free_of_charge()
    } else {
        let n = ns.choose();
        plus(sum_rows(when_doomed(db, n), c[n].rows, 0), sum_doomed(db, c, ns.remove(n)))
    }
}

pub open spec fn owns(db: SDb, n: Name) -> spec_fn(SRow) -> Cost {
    |r: SRow| own_toll(db, n, r)
}

/// The end of a DELETE that took the rows `gone` out of `n` and left `db`, if rows of other tables, or more of this one, may go with them.
#[verifier::opaque]
pub open spec fn fall_cost(db: SDb, n: Name, gone: Seq<SRow>) -> Cost {
    plus(sum_rows(owns(db, n), gone, 0), sum_doomed(db, db, db.dom()))
}

/// The `i`-th of these foreign keys is to `p`, with CASCADE.
pub open spec fn cascades(ls: Seq<SLink>, i: int, p: Name) -> bool {
    0 <= i < ls.len() && ls[i].table == p && ls[i].act is Cascade
}

/// One of the tables `kids` has one.
pub open spec fn cascaded(db: SDb, kids: Seq<Name>, p: Name) -> bool {
    exists|x: int, i: int| 0 <= x < kids.len() && #[trigger] cascades(db[kids[x]].schema.links, i, p)
}

/// The end of a DELETE that took the rows `gone` out of `n` and left `db`: `refs::settle_cost`, or `fall_cost` if more rows can go. Which it is
/// the schemas of the tables with a foreign key to `n` tell.
#[verifier::opaque]
pub open spec fn leave_cost(db: SDb, n: Name, gone: Seq<SRow>) -> Cost {
    let kids = db[n].schema.kids;
    after(
        kids.len(),
        if gone.len() > 0 && cascaded(db, kids, n) {
            fall_cost(db, n, gone)
        } else {
            settle_cost(db, n, 0, gone, gone.len())
        },
    )
}

pub proof fn lemma_sum_push(f: spec_fn(SRow) -> Cost, rs: Seq<SRow>, x: SRow, j: int)
    requires
        0 <= j <= rs.len(),
    ensures
        sum_rows(f, rs.push(x), j) == plus(sum_rows(f, rs, j), f(x)),
    decreases rs.len() - j,
{
    let s = rs.push(x);
    if j < rs.len() {
        lemma_sum_push(f, rs, x, j + 1);
        assert(s[j] == rs[j]);
    } else {
        assert(sum_rows(f, s, j + 1) == free_of_charge());
        assert(s[j] == x);
    }
}

proof fn lemma_sum_insert(f: spec_fn(SRow) -> Cost, rs: Seq<SRow>, i: int, x: SRow, j: int)
    requires
        0 <= j <= i <= rs.len(),
    ensures
        sum_rows(f, rs.insert(i, x), j) == plus(sum_rows(f, rs, j), f(x)),
    decreases rs.len() - j,
{
    let s = rs.insert(i, x);
    if j < i {
        lemma_sum_insert(f, rs, i, x, j + 1);
        assert(s[j] == rs[j]);
    } else {
        assert(s[j] == x);
        lemma_sum_same(f, s, rs, i + 1, i);
    }
}

proof fn lemma_sum_same(f: spec_fn(SRow) -> Cost, a: Seq<SRow>, b: Seq<SRow>, i: int, j: int)
    requires
        0 <= i <= a.len(),
        0 <= j <= b.len(),
        a.len() - i == b.len() - j,
        forall|x: int| i <= x < a.len() ==> #[trigger] a[x] == b[x - i + j],
    ensures
        sum_rows(f, a, i) == sum_rows(f, b, j),
    decreases a.len() - i,
{
    if i < a.len() {
        lemma_sum_same(f, a, b, i + 1, j + 1);
    }
}

proof fn lemma_sum_grow(f: spec_fn(SRow) -> Cost, sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
        fresh(sc, base, hs),
    ensures
        sum_rows(f, grow(sc, base, hs), 0) == plus(sum_rows(f, base, 0), sum_rows(f, hs, 0)),
    decreases hs.len(),
{
    hide(table_wf);
    hide(row_ok);
    if hs.len() > 0 {
        let d = hs.drop_last();
        let g = grow(sc, base, d);
        let x = hs.last();
        lemma_sum_grow(f, sc, base, d);
        lemma_grow_wf(sc, base, d);
        assert(sorted_rows(sc, g)) by {
            reveal(table_wf);
        }
        assert(!has_key(sc, g, key_of(sc, x)));
        let i = lemma_insert_key(sc, g, x);
        lemma_sum_insert(f, g, i, x, 0);
        assert(hs =~= d.push(x));
        lemma_sum_push(f, d, x, 0);
    }
}

proof fn lemma_sum_all(f: spec_fn(SRow) -> Cost, g: spec_fn(SRow) -> Cost, rs: Seq<SRow>, j: int)
    requires
        0 <= j,
        forall|i: int| 0 <= i < rs.len() ==> f(#[trigger] rs[i]) == g(rs[i]),
    ensures
        sum_rows(f, rs, j) == sum_rows(g, rs, j),
    decreases rs.len() - j,
{
    if j < rs.len() {
        lemma_sum_all(f, g, rs, j + 1);
    }
}

/// The table `n` counts by itself.
proof fn lemma_sum_split(db: SDb, c: SDb, ns: Set<Name>, n: Name)
    requires
        ns.contains(n),
    ensures
        sum_doomed(db, c, ns) == plus(sum_rows(when_doomed(db, n), c[n].rows, 0), sum_doomed(db, c, ns.remove(n))),
    decreases ns.len(),
{
    let m = ns.choose();
    if m != n {
        lemma_sum_split(db, c, ns.remove(m), n);
        lemma_sum_split(db, c, ns.remove(n), m);
        assert(ns.remove(m).remove(n) =~= ns.remove(n).remove(m));
    }
}

proof fn lemma_sum_elsewhere(db: SDb, a: SDb, b: SDb, ns: Set<Name>)
    requires
        forall|n: Name| #[trigger] ns.contains(n) ==> a[n].rows == b[n].rows,
    ensures
        sum_doomed(db, a, ns) == sum_doomed(db, b, ns),
    decreases ns.len(),
{
    if ns.len() > 0 {
        lemma_sum_elsewhere(db, a, b, ns.remove(ns.choose()));
    }
}

/// What a row will cost is set aside from the start; when it goes that much is free.
pub proof fn lemma_set_free(db: SDb, c: SDb, g: SGone)
    requires
        db_wf(c),
        kin(c),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
        forall|y: int| 0 <= y < g.rows.len() ==> doomed(db, g.n, #[trigger] g.rows[y]),
    ensures
        sum_doomed(db, c, c.dom()) == plus(sum_doomed(db, less(c, g), c.dom()), sum_rows(|r: SRow| fall_toll(db, g.n, r), g.rows, 0)),
{
    hide(table_wf);
    hide(fall_toll);
    hide(doomed);
    let b = less(c, g);
    let (n, t) = (g.n, c[g.n]);
    let f = when_doomed(db, n);
    lemma_less(c, g);
    assert(table_wf(t)) by {
        reveal(db_wf);
    }
    assert(tbl(t.schema, t.rows) == t);
    lemma_split_rows(t.schema, t.rows, g.rows);
    lemma_sum_grow(f, t.schema, without_rows(t.rows, g.rows), g.rows);
    lemma_sum_split(db, c, c.dom(), n);
    lemma_sum_split(db, b, c.dom(), n);
    lemma_sum_elsewhere(db, c, b, c.dom().remove(n));
    lemma_sum_all(f, |r: SRow| fall_toll(db, n, r), g.rows, 0);
}

// ==== the notes ====

/// The searches for the rows noted from the `e`-th note on.
pub open spec fn sum_asks(db: SDb, lg: Seq<SGone>, e: int) -> Cost
    decreases lg.len() - e,
{
    if e < 0 || e >= lg.len() {
        free_of_charge()
    } else {
        plus(sum_rows(|r: SRow| asks(db, lg[e].n, r), lg[e].rows, 0), sum_asks(db, lg, e + 1))
    }
}

/// To put back the rows of the first `e` notes.
pub open spec fn sum_back(db: SDb, lg: Seq<SGone>, e: int) -> Cost
    decreases e,
{
    if e <= 0 || e > lg.len() {
        free_of_charge()
    } else {
        plus(sum_back(db, lg, e - 1), move_cost(db[lg[e - 1].n].schema, lg[e - 1].rows.len()))
    }
}

/// The rows in all notes.
pub open spec fn sum_len(lg: Seq<SGone>) -> nat
    decreases lg.len(),
{
    if lg.len() == 0 {
        0
    } else {
        sum_len(lg.drop_last()) + lg.last().rows.len()
    }
}

pub proof fn lemma_asks_push(db: SDb, lg: Seq<SGone>, g: SGone, e: int)
    requires
        0 <= e <= lg.len(),
    ensures
        sum_asks(db, lg.push(g), e) == plus(sum_asks(db, lg, e), sum_rows(|r: SRow| asks(db, g.n, r), g.rows, 0)),
    decreases lg.len() - e,
{
    let s = lg.push(g);
    if e < lg.len() {
        lemma_asks_push(db, lg, g, e + 1);
        assert(s[e] == lg[e]);
    } else {
        assert(s[e] == g);
        assert(sum_asks(db, s, e + 1) == free_of_charge());
    }
}

proof fn lemma_back_take(db: SDb, a: Seq<SGone>, b: Seq<SGone>, e: int)
    requires
        0 <= e <= a.len(),
        e <= b.len(),
        forall|x: int| 0 <= x < e ==> a[x] == b[x],
    ensures
        sum_back(db, a, e) == sum_back(db, b, e),
    decreases e,
{
    if e > 0 {
        lemma_back_take(db, a, b, e - 1);
    }
}

pub proof fn lemma_back_push(db: SDb, lg: Seq<SGone>, g: SGone)
    ensures
        sum_back(db, lg.push(g), lg.len() as int + 1) == plus(sum_back(db, lg, lg.len() as int), move_cost(db[g.n].schema, g.rows.len())),
{
    lemma_back_take(db, lg.push(g), lg, lg.len() as int);
    assert(lg.push(g)[lg.len() as int] == g);
}

/// The sum of a sum; and `k` moves are one move `k` times.
pub proof fn lemma_sum_tolls(db: SDb, n: Name, rs: Seq<SRow>, j: int)
    requires
        0 <= j <= rs.len(),
    ensures
        ({
            let k = (rs.len() - j) as nat;
            let (a, o, f) = (
                sum_rows(|r: SRow| asks(db, n, r), rs, j),
                sum_rows(owns(db, n), rs, j),
                sum_rows(|r: SRow| fall_toll(db, n, r), rs, j),
            );
            let m = move_cost(db[n].schema, k);
            &&& o == plus(plus(a, a), m)
            &&& f == plus(plus(o, m), Cost { peak: 2 * k, ..free_of_charge() })
        }),
    decreases rs.len() - j,
{
    if j < rs.len() {
        lemma_sum_tolls(db, n, rs, j + 1);
        let k = (rs.len() - j - 1) as nat;
        let i = db[n].schema.idx.len();
        assert((k + 1) * i == k * i + i && (k + 1) * (1 + i) == k * (1 + i) + (1 + i)) by (nonlinear_arith);
        assert(1 * i == i && 1 * (1 + i) == 1 + i);
    } else {
        let i = db[n].schema.idx.len();
        assert(0 * i == 0 && 0 * (1 + i) == 0) by (nonlinear_arith);
    }
}

// ==== the bill ====

/// Since `b0` less than `tot` was spent, so much that `rest` can be spent still; and `h` more rows are in memory.
pub open spec fn billed(b0: Work, b: Work, tot: Cost, rest: Cost, h: nat) -> bool {
    &&& b0.reads <= b.reads && b.reads + rest.reads <= b0.reads + tot.reads
    &&& b0.writes <= b.writes && b.writes + rest.writes <= b0.writes + tot.writes
    &&& b0.cmps <= b.cmps && b.cmps + rest.cmps <= b0.cmps + tot.cmps
    &&& b.held == b0.held + h
    &&& h + rest.peak <= tot.peak
    &&& b0.peak <= b.peak <= most(b0.peak, b0.held + tot.peak)
}

/// `c` was spent of `rest`, and `left` is left.
pub proof fn lemma_pay(b0: Work, b: Work, b1: Work, tot: Cost, rest: Cost, h: nat, c: Cost, k: nat, left: Cost, ok: bool)
    requires
        billed(b0, b, tot, rest, h),
        spent(b, b1, c, k, ok),
        c.reads + left.reads <= rest.reads,
        c.writes + left.writes <= rest.writes,
        c.cmps + left.cmps <= rest.cmps,
        k + c.peak <= rest.peak,
        k + left.peak <= rest.peak,
    ensures
        ok ==> billed(b0, b1, tot, left, h + k),
        spent(b0, b1, tot, 0, false),
{
}

} // verus!
