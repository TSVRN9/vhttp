//! ON DELETE CASCADE. `sem::cut_down` says which rows go: those that need a parent which is not there, or which goes itself. A DELETE finds
//! them in rounds: for each row that has gone it looks in the tables with a foreign key to its table for those that needed it, takes them
//! out, and notes them, for they are rows that have gone. When there is no more to look for, what is left needs nothing that is not there.
//! The notes are what the check of the other foreign keys goes over, and what undoes the statement if it fails.
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::refs::*;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::without_rows;
use crate::val::*;
use vstd::prelude::*;

verus! {

// ==== filters ====

pub proof fn lemma_filter_same(s: Seq<SRow>, f: spec_fn(SRow) -> bool, g: spec_fn(SRow) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) == g(s[i]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies f(#[trigger] d[i]) == g(d[i]) by {
            assert(d[i] == s[i]);
        }
        lemma_filter_same(d, f, g);
        assert(s.last() == s[s.len() - 1]);
    }
}

proof fn lemma_filter_both(s: Seq<SRow>, f: spec_fn(SRow) -> bool, g: spec_fn(SRow) -> bool)
    ensures
        s.filter(f).filter(g) == s.filter(|r: SRow| f(r) && g(r)),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_filter_both(s.drop_last(), f, g);
        if f(s.last()) {
            let t = s.drop_last().filter(f);
            assert(t.push(s.last()).drop_last() =~= t);
        }
    }
}

pub proof fn lemma_filter_has(s: Seq<SRow>, f: spec_fn(SRow) -> bool, r: SRow)
    ensures
        s.filter(f).contains(r) <==> s.contains(r) && f(r),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let (d, l) = (s.drop_last(), s.last());
        lemma_filter_has(d, f, r);
        assert(s =~= d.push(l));
        lemma_push_has(d, l, r);
        lemma_push_has(d.filter(f), l, r);
    }
}

/// `s` is `rs` less some rows.
pub open spec fn less_of(s: Seq<SRow>, rs: Seq<SRow>) -> bool {
    s == rs.filter(|r: SRow| s.contains(r))
}

proof fn lemma_less_self(rs: Seq<SRow>)
    ensures
        less_of(rs, rs),
{
    let f = |r: SRow| rs.contains(r);
    lemma_filter_same(rs, f, |r: SRow| true);
    lemma_filter_all(rs);
}

proof fn lemma_filter_all(rs: Seq<SRow>)
    ensures
        rs.filter(|r: SRow| true) == rs,
    decreases rs.len(),
{
    reveal(Seq::filter);
    if rs.len() > 0 {
        lemma_filter_all(rs.drop_last());
        assert(rs.drop_last().push(rs.last()) =~= rs);
    }
}

pub proof fn lemma_without_has(rs: Seq<SRow>, h: Seq<SRow>, r: SRow)
    ensures
        without_rows(rs, h).contains(r) <==> rs.contains(r) && !h.contains(r),
{
    reveal(without_rows);
    lemma_filter_has(rs, |r: SRow| !h.contains(r), r);
}

proof fn lemma_less_more(s: Seq<SRow>, rs: Seq<SRow>, h: Seq<SRow>)
    requires
        less_of(s, rs),
    ensures
        less_of(without_rows(s, h), rs),
{
    reveal(without_rows);
    let f = |r: SRow| s.contains(r);
    let g = |r: SRow| !h.contains(r);
    let t = without_rows(s, h);
    lemma_filter_both(rs, f, g);
    let a = |r: SRow| f(r) && g(r);
    let b = |r: SRow| t.contains(r);
    assert forall|i: int| 0 <= i < rs.len() implies a(#[trigger] rs[i]) == b(rs[i]) by {
        lemma_without_has(s, h, rs[i]);
    }
    lemma_filter_same(rs, a, b);
}

// ==== the notes ====

/// Rows of one table that have gone.
pub ghost struct SGone {
    pub n: Name,
    pub rows: Seq<SRow>,
}

pub open spec fn less(db: SDb, g: SGone) -> SDb {
    with_rows(db, g.n, without_rows(db[g.n].rows, g.rows))
}

/// The database after all that `lg` notes.
pub open spec fn after_gone(db: SDb, lg: Seq<SGone>) -> SDb
    decreases lg.len(),
{
    if lg.len() == 0 {
        db
    } else {
        less(after_gone(db, lg.drop_last()), lg.last())
    }
}

/// Each time the rows were there.
pub open spec fn were_there(db: SDb, lg: Seq<SGone>) -> bool
    decreases lg.len(),
{
    lg.len() > 0 ==> {
        let c = after_gone(db, lg.drop_last());
        &&& were_there(db, lg.drop_last())
        &&& db.dom().contains(lg.last().n)
        &&& within(lg.last().rows, c[lg.last().n].rows)
    }
}

pub proof fn lemma_gone_push(db: SDb, lg: Seq<SGone>, g: SGone)
    ensures
        after_gone(db, lg.push(g)) == less(after_gone(db, lg), g),
        were_there(db, lg.push(g)) == (were_there(db, lg) && db.dom().contains(g.n) && within(g.rows, after_gone(db, lg)[g.n].rows)),
{
    assert(lg.push(g).drop_last() =~= lg);
}

/// The `y`-th row of the note `x`.
pub open spec fn noted(lg: Seq<SGone>, x: int, y: int) -> bool {
    0 <= x < lg.len() && 0 <= y < lg[x].rows.len()
}

/// A row noted from the place (`e`, `j`) on had the key `k` in the table `n`.
pub open spec fn due(db: SDb, lg: Seq<SGone>, e: int, j: int, n: Name, k: SRow) -> bool {
    exists|x: int, y: int| #[trigger] noted(lg, x, y) && (x > e || x == e && y >= j) && lg[x].n == n && key_of(db[n].schema, lg[x].rows[y]) == k
}

/// The same tables, with no row that was not there.
pub open spec fn shrunk(c: SDb, db: SDb) -> bool {
    &&& c.dom() == db.dom()
    &&& forall|n: Name| #[trigger] db.dom().contains(n) ==> c[n].schema == db[n].schema && less_of(c[n].rows, db[n].rows)
}

pub open spec fn row_in(db: SDb, n: Name, r: SRow) -> bool {
    db.dom().contains(n) && db[n].rows.contains(r)
}

/// The `i`-th foreign key of `n` makes `r` need a parent, whose key this is.
pub open spec fn needs(db: SDb, n: Name, i: int, r: SRow) -> bool {
    link_at(db, n, i) && row_in(db, n, r) && !has_null(link_key(db[n].schema.links[i], r))
}

/// Every parent is there, or due.
pub open spec fn served(c: SDb, lg: Seq<SGone>, e: int, j: int, cascade: bool) -> bool {
    forall|n: Name, i: int, r: SRow| #[trigger]
        needs(c, n, i, r) && (cascade ==> c[n].schema.links[i].act is Cascade) ==> {
            let l = c[n].schema.links[i];
            has_key(c[l.table].schema, c[l.table].rows, link_key(l, r)) || due(c, lg, e, j, l.table, link_key(l, r))
        }
}

/// What is noted is not there; and as far as a row of `d` has its key, that row goes.
pub open spec fn notes_true(d: SDb, c: SDb, lg: Seq<SGone>) -> bool {
    forall|x: int, y: int| #[trigger]
        noted(lg, x, y) ==> {
            let (n, r) = (lg[x].n, lg[x].rows[y]);
            let k = key_of(d[n].schema, r);
            &&& d.dom().contains(n)
            &&& row_ok(d[n].schema, r)
            &&& !has_key(c[n].schema, c[n].rows, k)
            &&& forall|z: int| 0 <= z < d[n].rows.len() && key_of(d[n].schema, #[trigger] d[n].rows[z]) == k ==> doomed(d, n, d[n].rows[z])
        }
}

/// The state of a DELETE that began with `was`: its own rows were taken out (`d`), all that is noted has gone (`c`), and for the notes from
/// (`e`, `j`) on it has yet to look for the rows that need them.
#[verifier::opaque]
pub open spec fn falling(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int) -> bool {
    &&& c == after_gone(was, lg)
    &&& were_there(was, lg)
    &&& db_wf(c)
    &&& db_wf(d)
    &&& kin(c)
    &&& shrunk(c, d)
    &&& forall|n: Name, r: SRow| #[trigger] row_in(d, n, r) && !row_in(c, n, r) ==> doomed(d, n, r)
    &&& served(c, lg, e, j, true)
    &&& served(c, lg, 0, 0, false)
    &&& notes_true(d, c, lg)
}

/// One row has a key.
pub proof fn lemma_one_key(t: STable, a: SRow, b: SRow)
    requires
        table_wf(t),
        t.rows.contains(a),
        t.rows.contains(b),
        key_of(t.schema, a) == key_of(t.schema, b),
    ensures
        a == b,
{
    let i = choose|i: int| 0 <= i < t.rows.len() && t.rows[i] == a;
    let j = choose|j: int| 0 <= j < t.rows.len() && t.rows[j] == b;
    lemma_row_flip(key_of(t.schema, a), key_of(t.schema, b));
    if i < j {
        assert(row_lt(key_of(t.schema, t.rows[i]), key_of(t.schema, t.rows[j])));
    } else if j < i {
        assert(row_lt(key_of(t.schema, t.rows[j]), key_of(t.schema, t.rows[i])));
    }
}

pub proof fn lemma_key_row(sc: SSchema, rs: Seq<SRow>, k: SRow) -> (r: SRow)
    requires
        has_key(sc, rs, k),
    ensures
        rs.contains(r),
        key_of(sc, r) == k,
{
    let i = choose|i: int| 0 <= i < rs.len() && key_of(sc, #[trigger] rs[i]) == k;
    rs[i]
}

/// The schemas say which tables belong together.
proof fn lemma_kin_same(a: SDb, b: SDb)
    requires
        kin(a),
        a.dom() == b.dom(),
        forall|n: Name| #[trigger] a.dom().contains(n) ==> b[n].schema == a[n].schema,
    ensures
        kin(b),
{
    assert forall|n: Name, k: int| #[trigger] link_at(b, n, k) implies {
        let l = b[n].schema.links[k];
        b.dom().contains(l.table) && link_fits(l, b[n].schema, b[l.table].schema) && b[l.table].schema.kids.contains(n)
    } by {
        assert(link_at(a, n, k));
        assert(a.dom().contains(a[n].schema.links[k].table));
    }
    assert forall|p: Name, j: int| b.dom().contains(p) && 0 <= j < b[p].schema.kids.len() implies b.dom().contains(#[trigger] b[p].schema.kids[j]) && links_to(
        b[b[p].schema.kids[j]].schema,
        p,
    ) by {
        assert(a.dom().contains(p));
        assert(a.dom().contains(a[p].schema.kids[j]));
    }
    assert forall|p: Name| #[trigger] b.dom().contains(p) implies b[p].schema.kids.no_duplicates() by {
        assert(a.dom().contains(p));
    }
}

/// Rows leave one table.
pub proof fn lemma_less(c: SDb, g: SGone)
    requires
        db_wf(c),
        kin(c),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
    ensures
        db_wf(less(c, g)),
        kin(less(c, g)),
        less(c, g).dom() == c.dom(),
        forall|n: Name| #[trigger] c.dom().contains(n) ==> less(c, g)[n].schema == c[n].schema,
        forall|n: Name, r: SRow| #[trigger] row_in(less(c, g), n, r) <==> row_in(c, n, r) && !(n == g.n && g.rows.contains(r)),
{
    hide(table_wf);
    let b = less(c, g);
    let t = c[g.n];
    assert(b.dom() =~= c.dom());
    assert(table_wf(t)) by {
        reveal(db_wf);
    }
    assert(tbl(t.schema, t.rows) == t);
    lemma_split_rows(t.schema, t.rows, g.rows);
    lemma_kin_same(c, b);
    assert(db_wf(b)) by {
        reveal(db_wf);
        assert forall|n: Name| #[trigger] b.dom().contains(n) implies table_wf(b[n]) && n.len() <= MAX_NAME by {
            assert(c.dom().contains(n));
        }
    }
    assert forall|n: Name, r: SRow| #[trigger] row_in(b, n, r) <==> row_in(c, n, r) && !(n == g.n && g.rows.contains(r)) by {
        lemma_without_has(t.rows, g.rows, r);
    }
}

proof fn lemma_due_push(db: SDb, lg: Seq<SGone>, g: SGone, e: int, j: int, n: Name, k: SRow)
    ensures
        due(db, lg, e, j, n, k) ==> due(db, lg.push(g), e, j, n, k),
{
    if due(db, lg, e, j, n, k) {
        let (x, y) = choose|x: int, y: int| #[trigger]
            noted(lg, x, y) && (x > e || x == e && y >= j) && lg[x].n == n && key_of(db[n].schema, lg[x].rows[y]) == k;
        assert(lg.push(g)[x] == lg[x]);
        assert(noted(lg.push(g), x, y));
    }
}

/// `due` knows of the database only where the keys are.
proof fn lemma_due_same(a: SDb, b: SDb, lg: Seq<SGone>, e: int, j: int, n: Name, k: SRow)
    requires
        a[n].schema == b[n].schema,
    ensures
        due(a, lg, e, j, n, k) == due(b, lg, e, j, n, k),
{
}

/// The parents that were there are there still, or were noted now.
proof fn lemma_served_less(c: SDb, lg: Seq<SGone>, g: SGone, e: int, j: int, cascade: bool)
    requires
        db_wf(c),
        kin(c),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
        e <= lg.len(),
        lg.len() == e ==> j <= 0,
        served(c, lg, e, j, cascade),
    ensures
        served(less(c, g), lg.push(g), e, j, cascade),
{
    hide(due);
    hide(has_key);
    let b = less(c, g);
    let lh = lg.push(g);
    lemma_less(c, g);
    assert forall|n: Name, i: int, r: SRow| #[trigger] needs(b, n, i, r) && (cascade ==> b[n].schema.links[i].act is Cascade) implies {
        let l = b[n].schema.links[i];
        has_key(b[l.table].schema, b[l.table].rows, link_key(l, r)) || due(b, lh, e, j, l.table, link_key(l, r))
    } by {
        assert(row_in(b, n, r));
        assert(row_in(c, n, r));
        assert(needs(c, n, i, r));
        let l = c[n].schema.links[i];
        let k = link_key(l, r);
        assert(link_at(c, n, i));
        assert(c.dom().contains(l.table));
        if has_key(c[l.table].schema, c[l.table].rows, k) {
            let p = lemma_key_row(c[l.table].schema, c[l.table].rows, k);
            assert(row_in(c, l.table, p));
            if row_in(b, l.table, p) {
                lemma_has_key_of(b[l.table].schema, b[l.table].rows, p);
            } else {
                let y = choose|y: int| 0 <= y < g.rows.len() && g.rows[y] == p;
                assert(lh[lg.len() as int] == g);
                assert(noted(lh, lg.len() as int, y));
                assert(due(b, lh, e, j, l.table, k)) by {
                    reveal(due);
                }
            }
        } else {
            lemma_due_push(c, lg, g, e, j, l.table, k);
            lemma_due_same(c, b, lh, e, j, l.table, k);
        }
    }
}

/// No row of `c` needs the row with the key `k` of `p` for one of the first `i` foreign keys of `t` with CASCADE.
pub open spec fn none_falls(c: SDb, t: Name, i: int, p: Name, k: SRow) -> bool {
    forall|x: int, r: SRow| #[trigger]
        needs(c, t, x, r) && x < i && c[t].schema.links[x].act is Cascade && c[t].schema.links[x].table == p ==> link_key(c[t].schema.links[x], r) != k
}

proof fn lemma_none_less(c: SDb, g: SGone, t: Name, i: int, p: Name, k: SRow)
    requires
        db_wf(c),
        kin(c),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
        none_falls(c, t, i, p, k),
    ensures
        none_falls(less(c, g), t, i, p, k),
{
    lemma_less(c, g);
    let b = less(c, g);
    assert forall|x: int, r: SRow| #[trigger]
        needs(b, t, x, r) && x < i && b[t].schema.links[x].act is Cascade && b[t].schema.links[x].table == p implies link_key(b[t].schema.links[x], r) != k by {
        assert(row_in(b, t, r));
        assert(needs(c, t, x, r));
    }
}

/// They go by `sem::doomed`.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_doomed(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int, g: SGone, i: int)
    requires
        falling(was, d, c, lg, e, j),
        noted(lg, e, j),
        link_at(c, g.n, i),
        c[g.n].schema.links[i].act is Cascade,
        c[g.n].schema.links[i].table == lg[e].n,
        within(g.rows, c[g.n].rows),
        forall|y: int| 0 <= y < g.rows.len() ==> link_key(c[g.n].schema.links[i], #[trigger] g.rows[y]) == key_of(d[lg[e].n].schema, lg[e].rows[j]),
    ensures
        forall|y: int| 0 <= y < g.rows.len() ==> doomed(d, g.n, #[trigger] g.rows[y]) && row_in(d, g.n, g.rows[y]),
{
    hide(due);
    hide(has_key);
    hide(row_ok);
    hide(served);
    hide(within);
    reveal(falling);
    let l = c[g.n].schema.links[i];
    let k = key_of(d[l.table].schema, lg[e].rows[j]);
    lemma_within_in(g.rows, c[g.n].rows);
    assert(d.dom().contains(l.table) && d.dom().contains(g.n));
    assert(!has_null(k)) by {
        assert(table_wf(d[l.table])) by {
            reveal(db_wf);
        }
        lemma_key_full(d[l.table].schema, lg[e].rows[j]);
    }
    assert forall|y: int| 0 <= y < g.rows.len() implies doomed(d, g.n, #[trigger] g.rows[y]) && row_in(d, g.n, g.rows[y]) by {
        let r = g.rows[y];
        assert(row_in(c, g.n, r));
        lemma_shrunk_in(c, d, g.n, r);
        let p = d[l.table];
        assert(link_at(d, g.n, i));
        assert(link_key(l, r) == k);
        if has_key(p.schema, p.rows, k) {
            let q = lemma_key_row(p.schema, p.rows, k);
            let z = choose|z: int| 0 <= z < p.rows.len() && p.rows[z] == q;
            assert(doomed(d, l.table, p.rows[z]));
            let m = choose|m: nat| #[trigger] falls(d, l.table, q, m);
            assert forall|x: int| 0 <= x < p.rows.len() && key_of(p.schema, #[trigger] p.rows[x]) == link_key(l, r) implies falls(d, l.table, p.rows[x], m) by {
                assert(table_wf(p)) by {
                    reveal(db_wf);
                }
                assert(p.rows.contains(p.rows[x]));
                lemma_one_key(p, p.rows[x], q);
            }
            assert(falls(d, g.n, r, m + 1));
        } else {
            assert forall|x: int| 0 <= x < p.rows.len() && key_of(p.schema, #[trigger] p.rows[x]) == link_key(l, r) implies falls(d, l.table, p.rows[x], 0) by {
                lemma_has_key_of(p.schema, p.rows, p.rows[x]);
            }
            assert(falls(d, g.n, r, 1));
        }
    }
}

/// The rows that are left, in their order.
pub proof fn lemma_shrunk_within(c: SDb, d: SDb, n: Name)
    requires
        shrunk(c, d),
        d.dom().contains(n),
    ensures
        within(c[n].rows, d[n].rows),
{
    lemma_filter_within(d[n].rows, |r: SRow| c[n].rows.contains(r));
}

/// The rows `g` of a table, which needed a row that is noted, go.
#[verifier::spinoff_prover]
pub proof fn lemma_more_fall(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int, g: SGone, i: int)
    requires
        falling(was, d, c, lg, e, j),
        noted(lg, e, j),
        link_at(c, g.n, i),
        c[g.n].schema.links[i].act is Cascade,
        c[g.n].schema.links[i].table == lg[e].n,
        within(g.rows, c[g.n].rows),
        forall|y: int| 0 <= y < g.rows.len() ==> link_key(c[g.n].schema.links[i], #[trigger] g.rows[y]) == key_of(d[lg[e].n].schema, lg[e].rows[j]),
    ensures
        falling(was, d, less(c, g), lg.push(g), e, j),
{
    hide(due);
    hide(has_key);
    hide(row_ok);
    hide(served);
    hide(within);
    reveal(falling);
    let b = less(c, g);
    let lh = lg.push(g);
    let l = c[g.n].schema.links[i];
    lemma_less(c, g);
    lemma_gone_push(was, lg, g);
    lemma_served_less(c, lg, g, e, j, true);
    lemma_served_less(c, lg, g, 0, 0, false);
    lemma_within_in(g.rows, c[g.n].rows);
    lemma_wf_dom(was, lg);
    assert(shrunk(b, d)) by {
        assert forall|n: Name| #[trigger] d.dom().contains(n) implies b[n].schema == d[n].schema && less_of(b[n].rows, d[n].rows) by {
            assert(c.dom().contains(n));
            if n == g.n {
                lemma_less_more(c[n].rows, d[n].rows, g.rows);
            }
        }
    }
    lemma_gone_doomed(was, d, c, lg, e, j, g, i);
    assert forall|n: Name, r: SRow| #[trigger] row_in(d, n, r) && !row_in(b, n, r) implies doomed(d, n, r) by {
        if row_in(c, n, r) {
            let y = choose|y: int| 0 <= y < g.rows.len() && g.rows[y] == r;
            assert(doomed(d, g.n, g.rows[y]));
        }
    }
    lemma_notes_more(d, c, lg, g);
}

proof fn lemma_wf_dom(db: SDb, lg: Seq<SGone>)
    requires
        were_there(db, lg),
    ensures
        after_gone(db, lg).dom() == db.dom(),
    decreases lg.len(),
{
    if lg.len() > 0 {
        lemma_wf_dom(db, lg.drop_last());
        assert(after_gone(db, lg).dom() =~= db.dom());
    }
}

pub proof fn lemma_shrunk_in(c: SDb, d: SDb, n: Name, r: SRow)
    requires
        shrunk(c, d),
        row_in(c, n, r),
    ensures
        row_in(d, n, r),
{
    assert(d.dom().contains(n));
    lemma_filter_has(d[n].rows, |x: SRow| c[n].rows.contains(x), r);
}

/// `notes_true`, with the rows that have gone now.
#[verifier::spinoff_prover]
proof fn lemma_notes_more(d: SDb, c: SDb, lg: Seq<SGone>, g: SGone)
    requires
        db_wf(c),
        db_wf(d),
        kin(c),
        shrunk(c, d),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
        forall|y: int| 0 <= y < g.rows.len() ==> doomed(d, g.n, #[trigger] g.rows[y]) && row_in(d, g.n, g.rows[y]),
        notes_true(d, c, lg),
    ensures
        notes_true(d, less(c, g), lg.push(g)),
{
    hide(doomed);
    hide(within);
    let b = less(c, g);
    let lh = lg.push(g);
    lemma_less(c, g);
    lemma_within_in(g.rows, c[g.n].rows);
    assert forall|x: int, y: int| #[trigger] noted(lh, x, y) implies {
        let (n, r) = (lh[x].n, lh[x].rows[y]);
        let k = key_of(d[n].schema, r);
        &&& d.dom().contains(n)
        &&& row_ok(d[n].schema, r)
        &&& !has_key(b[n].schema, b[n].rows, k)
        &&& forall|z: int| 0 <= z < d[n].rows.len() && key_of(d[n].schema, #[trigger] d[n].rows[z]) == k ==> doomed(d, n, d[n].rows[z])
    } by {
        let (n, r) = (lh[x].n, lh[x].rows[y]);
        let k = key_of(d[n].schema, r);
        if x < lg.len() {
            assert(lh[x] == lg[x]);
            assert(noted(lg, x, y));
            assert(c.dom().contains(n));
            if has_key(b[n].schema, b[n].rows, k) {
                let q = lemma_key_row(b[n].schema, b[n].rows, k);
                assert(row_in(b, n, q));
                assert(row_in(c, n, q));
                lemma_has_key_of(c[n].schema, c[n].rows, q);
            }
        } else {
            assert(lh[x] == g);
            assert(row_in(d, n, g.rows[y]));
            let t = d[n];
            assert(table_wf(t) && table_wf(c[n])) by {
                reveal(db_wf);
                assert(c.dom().contains(n));
            }
            let z = choose|z: int| 0 <= z < t.rows.len() && t.rows[z] == r;
            assert(row_ok(t.schema, t.rows[z]));
            if has_key(b[n].schema, b[n].rows, k) {
                let q = lemma_key_row(b[n].schema, b[n].rows, k);
                assert(row_in(b, n, q));
                assert(row_in(c, n, q));
                assert(c[n].rows.contains(g.rows[y]));
                lemma_one_key(c[n], q, r);
                assert(g.rows.contains(r));
            }
            assert forall|z: int| 0 <= z < t.rows.len() && key_of(t.schema, #[trigger] t.rows[z]) == k implies doomed(d, n, t.rows[z]) by {
                assert(t.rows.contains(t.rows[z]));
                lemma_one_key(t, t.rows[z], r);
            }
        }
    }
}

/// A note is done with when no row needs it for a foreign key with CASCADE.
pub proof fn lemma_fall_next(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int)
    requires
        falling(was, d, c, lg, e, j),
        noted(lg, e, j),
        forall|x: int|
            0 <= x < c[lg[e].n].schema.kids.len() ==> none_falls(
                c,
                #[trigger] c[lg[e].n].schema.kids[x],
                c[c[lg[e].n].schema.kids[x]].schema.links.len() as int,
                lg[e].n,
                key_of(d[lg[e].n].schema, lg[e].rows[j]),
            ),
    ensures
        falling(was, d, c, lg, e, j + 1),
{
    hide(has_key);
    hide(row_ok);
    reveal(falling);
    let p = lg[e].n;
    let k = key_of(d[p].schema, lg[e].rows[j]);
    assert(d.dom().contains(p));
    assert forall|n: Name, i: int, r: SRow| #[trigger] needs(c, n, i, r) && c[n].schema.links[i].act is Cascade implies {
        let l = c[n].schema.links[i];
        has_key(c[l.table].schema, c[l.table].rows, link_key(l, r)) || due(c, lg, e, j + 1, l.table, link_key(l, r))
    } by {
        let l = c[n].schema.links[i];
        let q = link_key(l, r);
        assert(link_at(c, n, i));
        if !has_key(c[l.table].schema, c[l.table].rows, q) {
            let (x, y) = choose|x: int, y: int| #[trigger]
                noted(lg, x, y) && (x > e || x == e && y >= j) && lg[x].n == l.table && key_of(c[l.table].schema, lg[x].rows[y]) == q;
            if x == e && y == j {
                let z = choose|z: int| 0 <= z < c[p].schema.kids.len() && c[p].schema.kids[z] == n;
                assert(none_falls(c, c[p].schema.kids[z], c[n].schema.links.len() as int, p, k));
            }
            assert(noted(lg, x, y));
        }
    }
}

/// On to the next table's rows.
pub proof fn lemma_fall_on(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int)
    requires
        falling(was, d, c, lg, e, j),
        0 <= e < lg.len(),
        j >= lg[e].rows.len(),
    ensures
        falling(was, d, c, lg, e + 1, 0),
{
    hide(has_key);
    reveal(falling);
    assert forall|n: Name, i: int, r: SRow| #[trigger] needs(c, n, i, r) && c[n].schema.links[i].act is Cascade implies {
        let l = c[n].schema.links[i];
        has_key(c[l.table].schema, c[l.table].rows, link_key(l, r)) || due(c, lg, e + 1, 0, l.table, link_key(l, r))
    } by {
        let l = c[n].schema.links[i];
        let q = link_key(l, r);
        if !has_key(c[l.table].schema, c[l.table].rows, q) {
            let (x, y) = choose|x: int, y: int| #[trigger]
                noted(lg, x, y) && (x > e || x == e && y >= j) && lg[x].n == l.table && key_of(c[l.table].schema, lg[x].rows[y]) == q;
            assert(noted(lg, x, y));
        }
    }
}

/// A row that is left when nothing is due does not go in any round.
proof fn lemma_stays_up(d: SDb, c: SDb, lg: Seq<SGone>, n: Name, r: SRow, k: nat)
    requires
        served(c, lg, lg.len() as int, 0, true),
        shrunk(c, d),
        kin(c),
        row_in(c, n, r),
    ensures
        !falls(d, n, r, k),
    decreases k,
{
    if falls(d, n, r, k) {
        let i = choose|i: int| #[trigger]
            link_at(d, n, i) && {
                let l = d[n].schema.links[i];
                let p = d[l.table];
                &&& l.act is Cascade
                &&& !has_null(link_key(l, r))
                &&& forall|j: int|
                    0 <= j < p.rows.len() && key_of(p.schema, #[trigger] p.rows[j]) == link_key(l, r) ==> falls(d, l.table, p.rows[j], (k - 1) as nat)
            };
        let l = d[n].schema.links[i];
        assert(link_at(c, n, i));
        assert(needs(c, n, i, r));
        assert(c.dom().contains(l.table));
        assert(!due(c, lg, lg.len() as int, 0, l.table, link_key(l, r)));
        let q = lemma_key_row(c[l.table].schema, c[l.table].rows, link_key(l, r));
        assert(row_in(c, l.table, q));
        lemma_shrunk_in(c, d, l.table, q);
        let j = choose|j: int| 0 <= j < d[l.table].rows.len() && d[l.table].rows[j] == q;
        lemma_stays_up(d, c, lg, l.table, q, (k - 1) as nat);
        assert(falls(d, l.table, d[l.table].rows[j], (k - 1) as nat));
    }
}

/// When nothing is due any more, this is `sem::cut_down`.
pub proof fn lemma_fallen(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>)
    requires
        falling(was, d, c, lg, lg.len() as int, 0),
    ensures
        c == cut_down(d),
{
    hide(falls);
    reveal(falling);
    reveal(cut_down);
    let b = cut_down(d);
    assert(b.dom() =~= c.dom());
    assert forall|n: Name| #[trigger] c.dom().contains(n) implies c[n] == b[n] by {
        assert(d.dom().contains(n));
        let f = |r: SRow| c[n].rows.contains(r);
        let g = |r: SRow| !doomed(d, n, r);
        assert forall|i: int| 0 <= i < d[n].rows.len() implies f(#[trigger] d[n].rows[i]) == g(d[n].rows[i]) by {
            let r = d[n].rows[i];
            assert(row_in(d, n, r));
            if row_in(c, n, r) {
                if doomed(d, n, r) {
                    let k = choose|k: nat| #[trigger] falls(d, n, r, k);
                    lemma_stays_up(d, c, lg, n, r, k);
                }
            }
        }
        lemma_filter_same(d[n].rows, f, g);
    }
    assert(b =~= c);
}

/// How it begins.
#[verifier::spinoff_prover]
pub proof fn lemma_fall_start(was: SDb, g: SGone)
    requires
        tied(was),
        db_wf(was),
        was.dom().contains(g.n),
        within(g.rows, was[g.n].rows),
    ensures
        falling(was, less(was, g), less(was, g), seq![g], 0, 0),
{
    hide(due);
    hide(has_key);
    hide(within);
    reveal(tied);
    let d = less(was, g);
    let lg = seq![g];
    let none = Seq::<SGone>::empty();
    assert(none.push(g) =~= lg);
    lemma_gone_push(was, none, g);
    lemma_less(was, g);
    assert(served(was, none, 0, 0, false)) by {
        reveal(refs_ok);
        assert forall|n: Name, i: int, r: SRow| #[trigger] needs(was, n, i, r) implies {
            let l = was[n].schema.links[i];
            has_key(was[l.table].schema, was[l.table].rows, link_key(l, r))
        } by {
            assert(row_in(was, n, r));
            let x = choose|x: int| 0 <= x < was[n].rows.len() && was[n].rows[x] == r;
            assert(link_at(was, n, i));
            assert(has_parent(was[n].schema.links[i], was[n].rows[x], was[was[n].schema.links[i].table]));
        }
    }
    lemma_served_less(was, none, g, 0, 0, false);
    assert(served(d, lg, 0, 0, true));
    assert(shrunk(d, d)) by {
        assert forall|n: Name| #[trigger] d.dom().contains(n) implies less_of(d[n].rows, d[n].rows) by {
            lemma_less_self(d[n].rows);
        }
    }
    assert(notes_true(d, d, lg)) by {
        lemma_within_in(g.rows, was[g.n].rows);
        let t = was[g.n];
        assert(table_wf(t)) by {
            reveal(db_wf);
        }
        assert forall|x: int, y: int| #[trigger] noted(lg, x, y) implies {
            let (n, r) = (lg[x].n, lg[x].rows[y]);
            &&& row_ok(d[n].schema, r)
            &&& !has_key(d[n].schema, d[n].rows, key_of(d[n].schema, r))
        } by {
            let r = g.rows[y];
            let z = choose|z: int| 0 <= z < t.rows.len() && t.rows[z] == r;
            assert(row_ok(t.schema, t.rows[z]));
            if has_key(t.schema, d[g.n].rows, key_of(t.schema, r)) {
                let q = lemma_key_row(t.schema, d[g.n].rows, key_of(t.schema, r));
                assert(row_in(d, g.n, q));
                assert(row_in(was, g.n, q));
                lemma_one_key(t, q, r);
                assert(g.rows.contains(r));
            }
        }
        assert forall|x: int, y: int, z: int| #[trigger] noted(lg, x, y) && 0 <= z < d[lg[x].n].rows.len() && key_of(d[lg[x].n].schema, #[trigger] d[lg[x].n].rows[z])
            == key_of(d[lg[x].n].schema, lg[x].rows[y]) implies false by {
            lemma_has_key_of(d[g.n].schema, d[g.n].rows, d[g.n].rows[z]);
        }
    }
    reveal(falling);
}

// ==== the check ====

/// No row needs one that is noted.
pub open spec fn none_missed(c: SDb, lg: Seq<SGone>) -> bool {
    forall|x: int| 0 <= x < lg.len() ==> none_needed(c, (#[trigger] lg[x]).n, lg[x].rows)
}

/// That is `sem::refs_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_none_missed(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int)
    requires
        falling(was, d, c, lg, e, j),
    ensures
        none_missed(c, lg) == refs_ok(c),
{
    hide(has_key);
    hide(row_ok);
    hide(has_null);
    reveal(falling);
    reveal(refs_ok);
    if none_missed(c, lg) {
        assert forall|n: Name, k: int, i: int| #[trigger] link_at(c, n, k) && 0 <= i < c[n].rows.len() implies has_parent(
            c[n].schema.links[k],
            #[trigger] c[n].rows[i],
            c[c[n].schema.links[k].table],
        ) by {
            let l = c[n].schema.links[k];
            let r = c[n].rows[i];
            let q = link_key(l, r);
            if !has_null(q) && !has_key(c[l.table].schema, c[l.table].rows, q) {
                assert(c[n].rows.contains(r));
                assert(needs(c, n, k, r));
                let (x, y) = choose|x: int, y: int| #[trigger]
                    noted(lg, x, y) && (x > 0 || x == 0 && y >= 0) && lg[x].n == l.table && key_of(c[l.table].schema, lg[x].rows[y]) == q;
                assert(noted(lg, x, y));
                assert(none_needed(c, lg[x].n, lg[x].rows));
                assert(!needed(c, c[l.table].schema.kids, l.table, key_of(c[l.table].schema, lg[x].rows[y])));
                let z = choose|z: int| 0 <= z < c[l.table].schema.kids.len() && c[l.table].schema.kids[z] == n;
                assert(l.cols.map_values(|c1: usize| c[n].rows[i][c1 as int]) =~= q);
                assert(some_at(l.cols, c[n].rows, q));
                assert(refers_all(c[c[l.table].schema.kids[z]], l.table, q));
            }
        }
    }
    if refs_ok(c) {
        assert forall|x: int, y: int| 0 <= x < lg.len() && 0 <= y < lg[x].rows.len() implies !needed(
            c,
            c[lg[x].n].schema.kids,
            lg[x].n,
            key_of(c[lg[x].n].schema, #[trigger] lg[x].rows[y]),
        ) by {
            let p = lg[x].n;
            assert(noted(lg, x, y));
            let key = key_of(c[p].schema, lg[x].rows[y]);
            assert(table_wf(d[p])) by {
                reveal(db_wf);
            }
            lemma_key_full(d[p].schema, lg[x].rows[y]);
            if needed(c, c[p].schema.kids, p, key) {
                let z = choose|z: int| 0 <= z < c[p].schema.kids.len() && refers_all(c[#[trigger] c[p].schema.kids[z]], p, key);
                let n = c[p].schema.kids[z];
                let t = c[n];
                assert(c.dom().contains(c[p].schema.kids[z]));
                let j = choose|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == p && some_at(t.schema.links[j].cols, t.rows, key);
                let l = t.schema.links[j];
                let i = choose|i: int| 0 <= i < t.rows.len() && l.cols.map_values(|c1: usize| (#[trigger] t.rows[i])[c1 as int]) == key;
                assert(link_at(c, n, j));
                assert(has_parent(c[n].schema.links[j], c[n].rows[i], c[c[n].schema.links[j].table]));
                assert(link_key(l, t.rows[i]) =~= key);
            }
        }
    }
}

// ==== what the statement keeps ====

pub proof fn lemma_cut_kin(d: SDb)
    requires
        kin(d),
    ensures
        kin(cut_down(d)),
{
    reveal(cut_down);
    assert(cut_down(d).dom() =~= d.dom());
    lemma_kin_same(d, cut_down(d));
}

pub proof fn lemma_cut_tied(d: SDb)
    requires
        db_wf(d),
        kin(d),
    ensures
        db_wf(cut_down(d)),
        kin(cut_down(d)),
        cut_down(d).dom() == d.dom(),
{
    hide(table_wf);
    hide(doomed);
    reveal(cut_down);
    let b = cut_down(d);
    assert(b.dom() =~= d.dom());
    lemma_kin_same(d, b);
    assert(db_wf(b)) by {
        reveal(db_wf);
        assert forall|n: Name| #[trigger] b.dom().contains(n) implies table_wf(b[n]) && n.len() <= MAX_NAME by {
            assert(d.dom().contains(n));
            lemma_filter_wf(d[n].schema, d[n].rows, |r: SRow| !doomed(d, n, r));
        }
    }
}

/// A table less some rows is one.
proof fn lemma_filter_wf(sc: SSchema, rs: Seq<SRow>, f: spec_fn(SRow) -> bool)
    requires
        table_wf(tbl(sc, rs)),
    ensures
        table_wf(tbl(sc, rs.filter(f))),
{
    hide(table_wf);
    let g = rs.filter(|r: SRow| !f(r));
    lemma_filter_within(rs, |r: SRow| !f(r));
    lemma_split_rows(sc, rs, g);
    reveal(without_rows);
    let h = |r: SRow| !g.contains(r);
    assert forall|i: int| 0 <= i < rs.len() implies f(#[trigger] rs[i]) == h(rs[i]) by {
        lemma_filter_has(rs, |r: SRow| !f(r), rs[i]);
    }
    lemma_filter_same(rs, f, h);
}

pub proof fn lemma_filter_within(rs: Seq<SRow>, f: spec_fn(SRow) -> bool)
    ensures
        within(rs.filter(f), rs),
    decreases rs.len(),
{
    reveal(Seq::filter);
    if rs.len() > 0 {
        lemma_filter_within(rs.drop_last(), f);
        let t = rs.drop_last().filter(f);
        if f(rs.last()) {
            assert(t.push(rs.last()).drop_last() =~= t);
        }
    }
}

} // verus!
