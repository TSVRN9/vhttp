//! Lists of rows put into a table and taken out again, in terms of `sem::insert_all` and `Seq::filter`.
use crate::ast::Name;
#[cfg(verus_only)]
use crate::cost::*;
use crate::cursor::*;
#[cfg(verus_only)]
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::uniq::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// An error of the statement, or a failure of the map.
pub enum DbErr<E> {
    Sql(SqlErr),
    Store(E),
}

/// `base` with the rows `hs` inserted.
pub open spec fn grow(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>) -> Seq<SRow>
    decreases hs.len(),
{
    if hs.len() == 0 {
        base
    } else {
        insert_key(sc, grow(sc, base, hs.drop_last()), hs.last())
    }
}

/// Each row of `hs` is good, and nothing forbids it when its turn comes.
pub open spec fn fresh(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>) -> bool
    decreases hs.len(),
{
    hs.len() > 0 ==> {
        &&& fresh(sc, base, hs.drop_last())
        &&& row_ok(sc, hs.last())
        &&& !taken(sc, grow(sc, base, hs.drop_last()), hs.last())
    }
}

pub open spec fn tbl(sc: SSchema, rows: Seq<SRow>) -> STable {
    STable { schema: sc, rows }
}

pub proof fn lemma_grow_wf(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
        fresh(sc, base, hs),
    ensures
        table_wf(tbl(sc, grow(sc, base, hs))),
    decreases hs.len(),
{
    if hs.len() > 0 {
        lemma_grow_wf(sc, base, hs.drop_last());
        lemma_insert_ok(tbl(sc, grow(sc, base, hs.drop_last())), hs.last());
    }
}

/// `fresh` and `grow`, for the first `i + 1` rows.
pub proof fn lemma_grow_step(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>, i: int)
    requires
        0 <= i < hs.len(),
    ensures
        grow(sc, base, hs.take(i + 1)) == insert_key(sc, grow(sc, base, hs.take(i)), hs[i]),
        fresh(sc, base, hs.take(i + 1)) <==> fresh(sc, base, hs.take(i)) && row_ok(sc, hs[i]) && !taken(
            sc,
            grow(sc, base, hs.take(i)),
            hs[i],
        ),
{
    assert(hs.take(i + 1).drop_last() =~= hs.take(i));
    assert(hs.take(i + 1).last() == hs[i]);
}

pub proof fn lemma_fresh_take(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>, i: int)
    requires
        fresh(sc, base, hs),
        0 <= i <= hs.len(),
    ensures
        fresh(sc, base, hs.take(i)),
    decreases hs.len() - i,
{
    if i == hs.len() {
        assert(hs.take(i) =~= hs);
    } else {
        lemma_fresh_take(sc, base, hs, i + 1);
        lemma_grow_step(sc, base, hs, i);
    }
}

/// What `insert_all` accepts is `grow`.
pub proof fn lemma_insert_all_wf(sc: SSchema, base: Seq<SRow>, new: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
        forall|i: int| 0 <= i < new.len() ==> (#[trigger] new[i]).len() == sc.cols.len(),
    ensures
        insert_all(sc, base, new) matches Ok(r) ==> table_wf(tbl(sc, r)),
    decreases new.len(),
{
    if new.len() > 0 && check_new(sc, new[0]) is Ok && !taken(sc, base, new[0]) {
        lemma_insert_ok(tbl(sc, base), new[0]);
        assert forall|i: int| 0 <= i < new.skip(1).len() implies (#[trigger] new.skip(1)[i]).len() == sc.cols.len() by {
            assert(new.skip(1)[i] == new[i + 1]);
        }
        lemma_insert_all_wf(sc, insert_key(sc, base, new[0]), new.skip(1));
    }
}

// ---- rows that a condition picks ----

pub open spec fn kept(pred: SRExpr, rs: Seq<SRow>) -> Seq<SRow> {
    rs.filter(|r: SRow| !is_hit(pred, r))
}

pub open spec fn hits(pred: SRExpr, rs: Seq<SRow>) -> Seq<SRow>
    decreases rs.len(),
{
    if rs.len() == 0 {
        rs
    } else {
        let h = hits(pred, rs.drop_last());
        if is_hit(pred, rs.last()) {
            h.push(rs.last())
        } else {
            h
        }
    }
}

proof fn lemma_kept_last(pred: SRExpr, rs: Seq<SRow>)
    requires
        rs.len() > 0,
    ensures
        kept(pred, rs) == if is_hit(pred, rs.last()) {
            kept(pred, rs.drop_last())
        } else {
            kept(pred, rs.drop_last()).push(rs.last())
        },
{
    reveal(Seq::filter);
}

/// Every key of `s` comes before `x`'s.
pub open spec fn all_below(sc: SSchema, s: Seq<SRow>, x: SRow) -> bool {
    forall|i: int| 0 <= i < s.len() ==> row_lt(key_of(sc, #[trigger] s[i]), key_of(sc, x))
}

pub proof fn lemma_push_wf(sc: SSchema, s: Seq<SRow>, x: SRow)
    requires
        table_wf(tbl(sc, s)),
        row_ok(sc, x),
        all_below(sc, s, x),
        !taken(sc, s, x),
    ensures
        table_wf(tbl(sc, s.push(x))),
        insert_key(sc, s, x) == s.push(x),
{
    if s.len() == 0 {
        assert(s.push(x) =~= seq![x]);
    } else {
        assert(s.last() == s[s.len() - 1]);
    }
    lemma_insert_ok(tbl(sc, s), x);
}

proof fn lemma_below_new(sc: SSchema, s: Seq<SRow>, x: SRow)
    requires
        all_below(sc, s, x),
    ensures
        !has_key(sc, s, key_of(sc, x)),
{
    if has_key(sc, s, key_of(sc, x)) {
        let i = choose|i: int| 0 <= i < s.len() && key_of(sc, #[trigger] s[i]) == key_of(sc, x);
        lemma_row_eq(key_of(sc, x), key_of(sc, x));
    }
}

/// A last row stays last while rows before it are inserted.
proof fn lemma_grow_push(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>, x: SRow)
    requires
        fresh(sc, base, hs),
        all_below(sc, hs, x),
        !taken(sc, hs, x),
    ensures
        grow(sc, base.push(x), hs) == grow(sc, base, hs).push(x),
        fresh(sc, base.push(x), hs),
    decreases hs.len(),
{
    if hs.len() > 0 {
        let d = hs.drop_last();
        let l = hs.last();
        let k = key_of(sc, l);
        assert(l == hs[hs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies row_lt(key_of(sc, #[trigger] d[i]), key_of(sc, x)) by {
            assert(d[i] == hs[i]);
        }
        assert(rows_in(d, hs)) by {
            assert forall|i: int| 0 <= i < d.len() implies hs.contains(#[trigger] d[i]) by {
                assert(hs[i] == d[i]);
            }
        }
        lemma_free_in(sc, d, hs, x);
        lemma_grow_push(sc, base, d, x);
        let g = grow(sc, base, d);
        let h = g.push(x);
        lemma_row_flip(k, key_of(sc, x));
        lemma_row_eq(k, key_of(sc, x));
        assert(h.drop_last() =~= g);
        if has_key(sc, h, k) {
            let i = choose|i: int| 0 <= i < h.len() && key_of(sc, #[trigger] h[i]) == k;
            assert(i < g.len());
            assert(g[i] == h[i]);
        }
        assert forall|c: int| 0 <= c < sc.idx.len() implies !clashes(#[trigger] sc.idx[c], h, l) by {
            let y = sc.idx[c];
            assert(!clashes(y, g, l) && !clashes(y, hs, x));
            assert forall|i: int| 0 <= i < h.len() implies !#[trigger] clash(y, h[i], l) by {
                if i < g.len() {
                    assert(!clash(y, g[i], l));
                } else {
                    assert(!clash(y, hs[hs.len() - 1], x));
                }
            }
        }
    }
}

proof fn lemma_picked_in(pred: SRExpr, rs: Seq<SRow>)
    ensures
        rows_in(kept(pred, rs), rs),
        rows_in(hits(pred, rs), rs),
    decreases rs.len(),
{
    let f = |r: SRow| !is_hit(pred, r);
    assert forall|i: int| 0 <= i < kept(pred, rs).len() implies rs.contains(#[trigger] kept(pred, rs)[i]) by {
        rs.lemma_filter_contains_rev(f, kept(pred, rs)[i]);
    }
    if rs.len() > 0 {
        let d = rs.drop_last();
        lemma_picked_in(pred, d);
        assert forall|i: int| 0 <= i < hits(pred, rs).len() implies rs.contains(#[trigger] hits(pred, rs)[i]) by {
            let r = hits(pred, rs)[i];
            if i < hits(pred, d).len() {
                assert(d.contains(hits(pred, d)[i]));
                let j = choose|j: int| 0 <= j < d.len() && d[j] == r;
                assert(rs[j] == r);
            } else {
                assert(rs[rs.len() - 1] == r);
            }
        }
    }
}

/// Taking out the rows a condition picks and putting them back gives the table again.
pub proof fn lemma_split(sc: SSchema, rs: Seq<SRow>, pred: SRExpr)
    requires
        table_wf(tbl(sc, rs)),
    ensures
        table_wf(tbl(sc, kept(pred, rs))),
        fresh(sc, kept(pred, rs), hits(pred, rs)),
        grow(sc, kept(pred, rs), hits(pred, rs)) == rs,
        forall|x: SRow| #[trigger] all_below(sc, rs, x) ==> all_below(sc, kept(pred, rs), x) && all_below(sc, hits(pred, rs), x),
    decreases rs.len(),
{
    if rs.len() == 0 {
        reveal(Seq::filter);
        assert(kept(pred, rs) =~= rs);
    } else {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert(d.push(l) =~= rs);
        lemma_wf_part(sc, rs);
        lemma_split(sc, d, pred);
        lemma_kept_last(pred, rs);
        let (f, h) = (kept(pred, d), hits(pred, d));
        assert(all_below(sc, d, l));
        assert(row_ok(sc, l));
        lemma_picked_in(pred, d);
        lemma_free_in(sc, f, d, l);
        lemma_free_in(sc, h, d, l);
        if is_hit(pred, l) {
            assert(h.push(l).drop_last() =~= h);
            lemma_push_wf(sc, d, l);
        } else {
            lemma_push_wf(sc, f, l);
            lemma_grow_push(sc, f, h, l);
        }
        assert forall|x: SRow| #[trigger] all_below(sc, rs, x) implies all_below(sc, kept(pred, rs), x) && all_below(sc, hits(pred, rs), x) by {
            assert(row_lt(key_of(sc, l), key_of(sc, x)));
            assert(all_below(sc, d, x)) by {
                assert forall|i: int| 0 <= i < d.len() implies row_lt(key_of(sc, #[trigger] d[i]), key_of(sc, x)) by {
                    assert(d[i] == rs[i]);
                }
            }
        }
    }
}

/// Taking out rows that are there and putting them back gives the table again.
pub proof fn lemma_split_rows(sc: SSchema, rs: Seq<SRow>, gone: Seq<SRow>)
    requires
        table_wf(tbl(sc, rs)),
        within(gone, rs),
    ensures
        table_wf(tbl(sc, without_rows(rs, gone))),
        fresh(sc, without_rows(rs, gone), gone),
        grow(sc, without_rows(rs, gone), gone) == rs,
        rows_in(without_rows(rs, gone), rs),
        rows_in(gone, rs),
        forall|x: SRow| #[trigger] all_below(sc, rs, x) ==> all_below(sc, without_rows(rs, gone), x) && all_below(sc, gone, x),
    decreases rs.len(),
{
    hide(table_wf);
    hide(row_ok);
    reveal(without_rows);
    let base = without_rows(rs, gone);
    lemma_within_in(gone, rs);
    assert(rows_in(base, rs)) by {
        assert forall|i: int| 0 <= i < base.len() implies rs.contains(#[trigger] base[i]) by {
            rs.lemma_filter_contains_rev(|r: SRow| !gone.contains(r), base[i]);
        }
    }
    if rs.len() == 0 {
        reveal(Seq::filter);
        assert(base =~= rs);
        assert(gone =~= rs);
    } else {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert(d.push(l) =~= rs);
        lemma_wf_part(sc, rs);
        assert(all_below(sc, d, l));
        assert(row_ok(sc, l)) by {
            reveal(table_wf);
        }
        assert(!d.contains(l)) by {
            if d.contains(l) {
                let j = choose|j: int| 0 <= j < d.len() && d[j] == l;
                assert(row_lt(key_of(sc, d[j]), key_of(sc, l)));
                lemma_row_eq(key_of(sc, l), key_of(sc, l));
            }
        }
        if gone.len() > 0 && gone.last() == l && within(gone.drop_last(), d) {
            let g = gone.drop_last();
            lemma_split_rows(sc, d, g);
            assert(without_rows(d, g) == base) by {
                assert forall|x: SRow| d.contains(x) implies g.contains(x) == #[trigger] gone.contains(x) by {
                    if gone.contains(x) {
                        let i = choose|i: int| 0 <= i < gone.len() && gone[i] == x;
                        assert(i < g.len());
                        assert(g[i] == x);
                    }
                    if g.contains(x) {
                        let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
                        assert(gone[i] == x);
                    }
                }
                lemma_without_same(d, g, gone);
                assert(gone.contains(l)) by {
                    assert(gone[gone.len() - 1] == l);
                }
                reveal(Seq::filter);
            }
            lemma_push_wf(sc, d, l);
        } else {
            lemma_split_rows(sc, d, gone);
            let f = without_rows(d, gone);
            assert(!gone.contains(l)) by {
                lemma_within_in(gone, d);
                if gone.contains(l) {
                    let i = choose|i: int| 0 <= i < gone.len() && gone[i] == l;
                    assert(d.contains(gone[i]));
                }
            }
            assert(base == f.push(l)) by {
                reveal(Seq::filter);
            }
            lemma_free_in(sc, f, d, l);
            lemma_free_in(sc, gone, d, l);
            lemma_push_wf(sc, d, l);
            lemma_push_wf(sc, f, l);
            lemma_grow_push(sc, f, gone, l);
        }
        assert forall|x: SRow| #[trigger] all_below(sc, rs, x) implies all_below(sc, base, x) && all_below(sc, gone, x) by {
            assert forall|i: int| 0 <= i < base.len() implies row_lt(key_of(sc, #[trigger] base[i]), key_of(sc, x)) by {
                assert(rs.contains(base[i]));
                let j = choose|j: int| 0 <= j < rs.len() && rs[j] == base[i];
                assert(row_lt(key_of(sc, rs[j]), key_of(sc, x)));
            }
            assert forall|i: int| 0 <= i < gone.len() implies row_lt(key_of(sc, #[trigger] gone[i]), key_of(sc, x)) by {
                assert(rs.contains(gone[i]));
                let j = choose|j: int| 0 <= j < rs.len() && rs[j] == gone[i];
                assert(row_lt(key_of(sc, rs[j]), key_of(sc, x)));
            }
        }
    }
}

proof fn lemma_without_same(rs: Seq<SRow>, a: Seq<SRow>, b: Seq<SRow>)
    requires
        forall|x: SRow| rs.contains(x) ==> a.contains(x) == #[trigger] b.contains(x),
    ensures
        without_rows(rs, a) == without_rows(rs, b),
    decreases rs.len(),
{
    reveal(without_rows);
    reveal(Seq::filter);
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert forall|x: SRow| d.contains(x) implies a.contains(x) == #[trigger] b.contains(x) by {
            let i = choose|i: int| 0 <= i < d.len() && d[i] == x;
            assert(rs[i] == x);
        }
        lemma_without_same(d, a, b);
        assert(rs.contains(rs.last())) by {
            assert(rs[rs.len() - 1] == rs.last());
        }
        assert(a.contains(rs.last()) == b.contains(rs.last()));
    }
}

/// `s` is what is left of `rs` when some of its rows are left out.
pub open spec fn within(s: Seq<SRow>, rs: Seq<SRow>) -> bool
    decreases rs.len(),
{
    s.len() == 0 || rs.len() > 0 && (within(s, rs.drop_last()) || s.last() == rs.last() && within(s.drop_last(), rs.drop_last()))
}

pub proof fn lemma_within_in(s: Seq<SRow>, rs: Seq<SRow>)
    requires
        within(s, rs),
    ensures
        rows_in(s, rs),
        s.len() <= rs.len(),
    decreases rs.len(),
{
    if s.len() > 0 {
        let d = rs.drop_last();
        let t = if within(s, d) {
            s
        } else {
            s.drop_last()
        };
        lemma_within_in(t, d);
        assert forall|i: int| 0 <= i < s.len() implies rs.contains(#[trigger] s[i]) by {
            if i < t.len() {
                assert(d.contains(t[i]));
                let j = choose|j: int| 0 <= j < d.len() && d[j] == t[i];
                assert(rs[j] == s[i]);
            } else {
                assert(rs[rs.len() - 1] == s[i]);
            }
        }
    }
}

pub proof fn lemma_within_trans(a: Seq<SRow>, b: Seq<SRow>, c: Seq<SRow>)
    requires
        within(a, b),
        within(b, c),
    ensures
        within(a, c),
    decreases c.len(),
{
    if a.len() > 0 {
        assert(b.len() > 0);
        let d = c.drop_last();
        if within(b, d) {
            lemma_within_trans(a, b, d);
        } else if within(a, b.drop_last()) {
            lemma_within_trans(a, b.drop_last(), d);
        } else {
            lemma_within_trans(a.drop_last(), b.drop_last(), d);
        }
    }
}

pub proof fn lemma_wf_part(sc: SSchema, rs: Seq<SRow>)
    requires
        table_wf(tbl(sc, rs)),
        rs.len() > 0,
    ensures
        table_wf(tbl(sc, rs.drop_last())),
        all_below(sc, rs.drop_last(), rs.last()),
        !taken(sc, rs.drop_last(), rs.last()),
{
    let d = rs.drop_last();
    lemma_uniq_part(sc.idx, rs, 0, d.len() as int);
    assert(rs.subrange(0, d.len() as int) =~= d);
    lemma_uniq_ends(sc.idx, rs);
    assert forall|i: int| 0 <= i < d.len() implies row_ok(sc, #[trigger] d[i]) by {
        assert(d[i] == rs[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < d.len() implies row_lt(key_of(sc, #[trigger] d[i]), key_of(sc, #[trigger] d[j])) by {
        assert(d[i] == rs[i] && d[j] == rs[j]);
    }
    assert forall|i: int| 0 <= i < d.len() implies row_lt(key_of(sc, #[trigger] d[i]), key_of(sc, rs.last())) by {
        assert(d[i] == rs[i]);
        assert(rs.last() == rs[rs.len() - 1]);
    }
    lemma_below_new(sc, d, rs.last());
}

/// A table is its first row put into the rest.
pub proof fn lemma_first(sc: SSchema, rs: Seq<SRow>)
    requires
        table_wf(tbl(sc, rs)),
        rs.len() > 0,
    ensures
        table_wf(tbl(sc, rs.skip(1))),
        insert_key(sc, rs.skip(1), rs[0]) == rs,
        !has_key(sc, rs.skip(1), key_of(sc, rs[0])),
        row_ok(sc, rs[0]),
{
    let t = rs.skip(1);
    lemma_uniq_part(sc.idx, rs, 1, rs.len() as int);
    assert(rs.subrange(1, rs.len() as int) =~= t);
    let k = key_of(sc, rs[0]);
    assert forall|i: int| 0 <= i < t.len() implies row_ok(sc, #[trigger] t[i]) by {
        assert(t[i] == rs[i + 1]);
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies row_lt(key_of(sc, #[trigger] t[i]), key_of(sc, #[trigger] t[j])) by {
        assert(t[i] == rs[i + 1] && t[j] == rs[j + 1]);
    }
    if has_key(sc, t, k) {
        let i = choose|i: int| 0 <= i < t.len() && key_of(sc, #[trigger] t[i]) == k;
        assert(t[i] == rs[i + 1]);
        lemma_row_eq(k, k);
    }
    let p = lemma_insert_key(sc, t, rs[0]);
    let u = t.insert(p, rs[0]);
    if p > 0 {
        // the first row of `u` would be `rs[1]`, yet before `rs[0]`
        assert(u[0] == t[0] && u[p] == rs[0]);
        assert(t[0] == rs[1]);
        assert(row_lt(key_of(sc, u[0]), key_of(sc, u[p])));
        lemma_row_flip(k, key_of(sc, rs[1]));
    }
    assert(u =~= rs);
}

// ---- code ----

pub proof fn lemma_with_rows_again(db: SDb, n: Name, a: Seq<SRow>, b: Seq<SRow>)
    ensures
        with_rows(with_rows(db, n, a), n, b) == with_rows(db, n, b),
        with_rows(db, n, a)[n] == tbl(db[n].schema, a),
        with_rows(db, n, a).dom().contains(n),
{
    assert(with_rows(with_rows(db, n, a), n, b) =~= with_rows(db, n, b));
}

pub proof fn lemma_with_same(db: SDb, n: Name)
    requires
        db.dom().contains(n),
    ensures
        with_rows(db, n, db[n].rows) == db,
{
    assert(with_rows(db, n, db[n].rows) =~= db);
}

/// The table a change works on.
pub open spec fn at_table(db: SDb, n: Name, sc: SSchema, hd: Seq<u8>) -> bool {
    &&& db_wf(db)
    &&& db.dom().contains(n)
    &&& db[n].schema == sc
    &&& schema_wf(sc)
    &&& hd == head(true, n)
}

/// Puts the row `r`, which nothing forbids, into the table, whose rows are `cur`.
fn put_one<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>, Ghost(cur): Ghost<
    Seq<SRow>,
>) -> (x: Result<(), M::Error>)
    requires
        ready(*old(m), with_rows(db, n, cur)),
        at_table(db, n, sc@, hd@),
        row_ok(sc@, vals(r@)),
        !taken(sc@, cur, vals(r@)),
    ensures
        spent(old(m).work(), final(m).work(), row_cost(sc@), 0, x is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match x {
            Ok(_) => ready(*final(m), with_rows(db, n, insert_key(sc@, cur, vals(r@)))),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_with_rows_again(db, n, cur, insert_key(sc@, cur, vals(r@)));
    }
    put_row(m, hd, sc, r, Ghost(n), Ghost(with_rows(db, n, cur)))
}

pub fn del_one<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>, Ghost(cur): Ghost<
    Seq<SRow>,
>) -> (x: Result<(), M::Error>)
    requires
        ready(*old(m), with_rows(db, n, insert_key(sc@, cur, vals(r@)))),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, cur)),
        r@.len() == sc@.cols.len(),
        !has_key(sc@, cur, key_of(sc@, vals(r@))),
    ensures
        spent(old(m).work(), final(m).work(), row_cost(sc@), 0, x is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match x {
            Ok(_) => ready(*final(m), with_rows(db, n, cur)),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_with_rows_again(db, n, cur, insert_key(sc@, cur, vals(r@)));
        lemma_with_rows(db, n, cur);
    }
    del_row(m, hd, sc, r, Ghost(n), Ghost(with_rows(db, n, cur)))
}

pub proof fn lemma_mul_step(i: nat, k: nat)
    ensures
        (i + 1) * k == i * k + k,
        0 <= i * k,
{
    assert((i + 1) * k == i * k + k) by (nonlinear_arith);
    assert(0 <= i * k) by (nonlinear_arith);
}

pub proof fn lemma_mul_up(i: nat, j: nat, k: nat)
    requires
        i <= j,
    ensures
        i * k <= j * k,
{
    assert(i * k <= j * k) by (nonlinear_arith)
        requires
            i <= j,
    ;
}

/// Takes the first `k` rows of `hs` out again, last first.
pub fn del_rows<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, hs: &Vec<Row>, k: usize, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>, Ghost(base): Ghost<Seq<SRow>>) -> (r: Result<(), M::Error>)
    requires
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        k <= hs@.len(),
        wide(hs@, sc@.cols.len()),
        fresh(sc@, base, rows(hs@).take(k as int)),
        ready(*old(m), with_rows(db, n, grow(sc@, base, rows(hs@).take(k as int)))),
    ensures
        spent(old(m).work(), final(m).work(), move_cost(sc@, k as nat), 0, r is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, base)),
            Err(_) => broken(*final(m)),
        },
{
    let mut i = k;
    let ghost b0 = m.work();
    let ghost e = 1 + sc@.idx.len();
    let ghost g = sc@.idx.len();
    let ghost w = rows(hs@);
    while i > 0
        invariant
            at_table(db, n, sc@, hd@),
            table_wf(tbl(sc@, base)),
            i <= k <= hs@.len(),
            b0 == old(m).work(),
            e == 1 + sc@.idx.len(),
            g == sc@.idx.len(),
            m.work().reads + i * g <= b0.reads + k * g,
            b0.reads <= m.work().reads,
            m.work().writes + i * e <= b0.writes + k * e,
            b0.writes <= m.work().writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
            wide(hs@, sc@.cols.len()),
            w == rows(hs@),
            fresh(sc@, base, w.take(i as int)),
            ready(*m, with_rows(db, n, grow(sc@, base, w.take(i as int)))),
            m.base() == old(m).base(),
            m.asks() == old(m).asks(),
        decreases i,
    {
        i -= 1;
        proof {
            lemma_grow_step(sc@, base, w, i as int);
            lemma_grow_wf(sc@, base, w.take(i as int));
            lemma_mul_step(i as nat, e);
            lemma_mul_step(i as nat, g);
        }
        del_one(m, hd, sc, &hs[i], Ghost(n), Ghost(db), Ghost(grow(sc@, base, w.take(i as int))))?;
    }
    assert(w.take(0) =~= Seq::empty());
    Ok(())
}

/// Puts rows known to be new into the table.
pub fn put_rows<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, hs: &Vec<Row>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>, Ghost(
    base,
): Ghost<Seq<SRow>>) -> (r: Result<(), M::Error>)
    requires
        at_table(db, n, sc@, hd@),
        wide(hs@, sc@.cols.len()),
        fresh(sc@, base, rows(hs@)),
        ready(*old(m), with_rows(db, n, base)),
    ensures
        spent(old(m).work(), final(m).work(), move_cost(sc@, hs@.len()), 0, r is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, grow(sc@, base, rows(hs@)))),
            Err(_) => broken(*final(m)),
        },
{
    let ghost w = rows(hs@);
    let mut i = 0;
    let ghost b0 = m.work();
    let ghost e = 1 + sc@.idx.len();
    let ghost g = sc@.idx.len();
    assert(w.take(0) =~= Seq::empty());
    while i < hs.len()
        invariant
            at_table(db, n, sc@, hd@),
            i <= hs@.len(),
            b0 == old(m).work(),
            e == 1 + sc@.idx.len(),
            g == sc@.idx.len(),
            b0.reads <= m.work().reads <= b0.reads + i * g,
            b0.writes <= m.work().writes <= b0.writes + i * e,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
            wide(hs@, sc@.cols.len()),
            w == rows(hs@),
            fresh(sc@, base, w),
            ready(*m, with_rows(db, n, grow(sc@, base, w.take(i as int)))),
            m.base() == old(m).base(),
            m.asks() == old(m).asks(),
        decreases hs@.len() - i,
    {
        proof {
            lemma_fresh_take(sc@, base, w, i + 1);
            lemma_grow_step(sc@, base, w, i as int);
            lemma_mul_step(i as nat, e);
            lemma_mul_up((i + 1) as nat, hs@.len(), e);
            lemma_mul_step(i as nat, g);
            lemma_mul_up((i + 1) as nat, hs@.len(), g);
        }
        put_one(m, hd, sc, &hs[i], Ghost(n), Ghost(db), Ghost(grow(sc@, base, w.take(i as int))))?;
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(())
}

/// What `insert_all` made of the rows from the `i`-th on, it made one by one.
pub proof fn lemma_insert_all_grow(sc: SSchema, base: Seq<SRow>, w: Seq<SRow>, i: int)
    requires
        0 <= i <= w.len(),
        fresh(sc, base, w.take(i)),
        insert_all(sc, grow(sc, base, w.take(i)), w.skip(i)) is Ok,
        forall|j: int| 0 <= j < w.len() ==> (#[trigger] w[j]).len() == sc.cols.len(),
    ensures
        fresh(sc, base, w),
        insert_all(sc, grow(sc, base, w.take(i)), w.skip(i)) == Ok::<Seq<SRow>, SqlErr>(grow(sc, base, w)),
    decreases w.len() - i,
{
    hide(taken);
    hide(insert_key);
    if i == w.len() {
        assert(w.take(i) =~= w);
    } else {
        lemma_insert_all_step(sc, grow(sc, base, w.take(i)), w, i);
        lemma_grow_step(sc, base, w, i);
        lemma_insert_all_grow(sc, base, w, i + 1);
    }
}

/// One step of `sem::insert_all`.
pub fn insert_one<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>, Ghost(cur): Ghost<
    Seq<SRow>,
>) -> (x: Result<(), DbErr<M::Error>>)
    requires
        at_table(db, n, sc@, hd@),
        r@.len() == sc@.cols.len(),
        ready(*old(m), with_rows(db, n, cur)),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: 1 + 2 * sc@.idx.len(), ..row_cost(sc@) }, 0, !(x matches Err(DbErr::Store(_)))),
        x matches Err(DbErr::Sql(_)) ==> final(m).work().writes == old(m).work().writes,
        final(m).base() == old(m).base(),
        probed(old(m).asks(), final(m).asks(), n, sc@, sc@.idx.len() as int, seq![vals(r@)]),
        match x {
            Ok(_) => {
                &&& row_ok(sc@, vals(r@))
                &&& !taken(sc@, cur, vals(r@))
                &&& ready(*final(m), with_rows(db, n, insert_key(sc@, cur, vals(r@))))
            },
            Err(DbErr::Sql(e)) => {
                &&& ready(*final(m), with_rows(db, n, cur))
                &&& check_new(sc@, vals(r@)) == Err::<(), SqlErr>(e) || (row_ok(sc@, vals(r@)) && taken(
                    sc@,
                    cur,
                    vals(r@),
                ) && e == SqlErr::Unique)
            },
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    proof {
        reveal(stores);
    }
    if let Err(e) = check_new_exec(sc, r) {
        return Err(DbErr::Sql(e));
    }
    proof {
        lemma_with_rows_again(db, n, cur, cur);
    }
    match taken_exec(m, hd, sc, r, Ghost(n), Ghost(with_rows(db, n, cur))) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(true) => Err(DbErr::Sql(SqlErr::Unique)),
        Ok(false) => match put_one(m, hd, sc, r, Ghost(n), Ghost(db), Ghost(cur)) {
            Err(e) => Err(DbErr::Store(e)),
            Ok(_) => Ok(()),
        },
    }
}

/// The searches for the `i`-th row are searches for the rows.
proof fn lemma_probed_more(a: Seq<Ask>, b: Seq<Ask>, c: Seq<Ask>, n: Name, sc: SSchema, w: Seq<SRow>, i: int)
    requires
        0 <= i < w.len(),
        probed(a, b, n, sc, sc.idx.len() as int, w),
        probed(b, c, n, sc, sc.idx.len() as int, seq![w[i]]),
    ensures
        probed(a, c, n, sc, sc.idx.len() as int, w),
{
    let g = sc.idx.len() as int;
    assert(seq![w[i]][0] == w[i]);
    assert(forall|j: int| 0 <= j < 1 ==> w.contains(#[trigger] seq![w[i]][j]));
    assert forall|t: int| b.len() <= t < c.len() implies is_probe(#[trigger] c[t], n, sc, g, w) by {
        let (j, k) = choose|j: int, k: int| 0 <= j < g && 0 <= k < 1 && c[t] == #[trigger] probe(n, sc.idx[j], seq![w[i]][k]);
        assert(c[t] == probe(n, sc.idx[j], w[i]));
    }
    assert(rows_in(w, w));
    lemma_probed_then(a, b, c, n, sc, g, w, g, w);
}

/// `sem::insert_all`; after an error of the statement the table is as before.
pub fn insert_rows<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, new: &Vec<Row>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<
    SDb,
>, Ghost(base): Ghost<Seq<SRow>>) -> (r: Result<(), DbErr<M::Error>>)
    requires
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        wide(new@, sc@.cols.len()),
        ready(*old(m), with_rows(db, n, base)),
    ensures
        spent(old(m).work(), final(m).work(), insert_cost(sc@, new@.len()), 0, !(r matches Err(DbErr::Store(_)))),
        final(m).base() == old(m).base(),
        // one search for each row and index, and never past the entries with the columns of that row
        probed(old(m).asks(), final(m).asks(), n, sc@, sc@.idx.len() as int, rows(new@)),
        match r {
            Ok(_) => insert_all(sc@, base, rows(new@)) matches Ok(rs) && ready(*final(m), with_rows(db, n, rs)),
            Err(DbErr::Sql(e)) => insert_all(sc@, base, rows(new@)) == Err::<Seq<SRow>, SqlErr>(e) && ready(
                *final(m),
                with_rows(db, n, base),
            ),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(row_ok);
    hide(taken);
    hide(insert_key);
    hide(probed);
    let ghost w = rows(new@);
    assert(probed(m.asks(), m.asks(), n, sc@, sc@.idx.len() as int, w)) by {
        reveal(probed);
    }
    let mut i = 0;
    let ghost b0 = m.work();
    let ghost e = 1 + sc@.idx.len();
    let ghost g = sc@.idx.len();
    assert(w.take(0) =~= Seq::empty());
    assert(w.skip(0) =~= w);
    while i < new.len()
        invariant
            at_table(db, n, sc@, hd@),
            table_wf(tbl(sc@, base)),
            i <= new@.len(),
            b0 == old(m).work(),
            e == 1 + sc@.idx.len(),
            g == sc@.idx.len(),
            b0.writes <= m.work().writes <= b0.writes + i * e,
            b0.reads <= m.work().reads <= b0.reads + i + 2 * (i * g),
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
            wide(new@, sc@.cols.len()),
            w == rows(new@),
            fresh(sc@, base, w.take(i as int)),
            ready(*m, with_rows(db, n, grow(sc@, base, w.take(i as int)))),
            m.base() == old(m).base(),
            probed(old(m).asks(), m.asks(), n, sc@, sc@.idx.len() as int, w),
            insert_all(sc@, base, w) == insert_all(sc@, grow(sc@, base, w.take(i as int)), w.skip(i as int)),
        decreases new@.len() - i,
    {
        let ghost cur = grow(sc@, base, w.take(i as int));
        proof {
            lemma_insert_all_step(sc@, cur, w, i as int);
            lemma_grow_step(sc@, base, w, i as int);
            lemma_mul_step(i as nat, e);
            lemma_mul_up((i + 1) as nat, new@.len(), e);
            lemma_mul_step(i as nat, g);
            lemma_mul_up((i + 1) as nat, new@.len(), g);
        }
        let ghost a = m.asks();
        let x = insert_one(m, hd, sc, &new[i], Ghost(n), Ghost(db), Ghost(cur));
        proof {
            assert(w[i as int] == vals(new@[i as int]@));
            lemma_probed_more(old(m).asks(), a, m.asks(), n, sc@, w, i as int);
        }
        match x {
            Ok(_) => {},
            Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
            Err(DbErr::Sql(e)) => {
                return match del_rows(m, hd, sc, new, i, Ghost(n), Ghost(db), Ghost(base)) {
                    Err(e) => Err(DbErr::Store(e)),
                    Ok(_) => Err(DbErr::Sql(e)),
                };
            },
        }
        i += 1;
    }
    Ok(())
}

pub proof fn lemma_insert_all_step(sc: SSchema, cur: Seq<SRow>, w: Seq<SRow>, i: int)
    requires
        0 <= i < w.len(),
        w[i].len() == sc.cols.len(),
    ensures
        row_ok(sc, w[i]) <==> check_new(sc, w[i]) is Ok,
        insert_all(sc, cur, w.skip(i)) == match check_new(sc, w[i]) {
            Err(e) => Err(e),
            Ok(_) => if taken(sc, cur, w[i]) {
                Err(SqlErr::Unique)
            } else {
                insert_all(sc, insert_key(sc, cur, w[i]), w.skip(i + 1))
            },
        },
{
    assert(w.skip(i)[0] == w[i]);
    assert(w.skip(i).skip(1) =~= w.skip(i + 1));
}

proof fn lemma_ready_db<M: OrderedMap>(m: M, db: SDb)
    requires
        ready(m, db),
    ensures
        db_wf(db),
{
    reveal(stores);
}

proof fn lemma_drop_cost(t: STable)
    ensures
        drop_cost(t).writes == t.rows.len() * (1 + t.schema.idx.len()) + 1,
        drop_cost(t).reads == drop_cost(t).writes,
        drop_cost(t) == (Cost { reads: drop_cost(t).writes, writes: drop_cost(t).writes, cmps: 0, peak: 1 }),
{
}

/// Taking the first row out changes nothing after its key.
proof fn lemma_first_out(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb, n: Name, rs: Seq<SRow>, at: Bytes)
    requires
        db.dom().contains(n),
        rs.len() > 0,
        stores(m, with_rows(db, n, rs)),
        stores(w, with_rows(db, n, rs.skip(1))),
        at == key_at(with_rows(db, n, rs), n, 0) + seq![0u8],
        scan_at(with_rows(db, n, rs), n, at, 1),
    ensures
        scan_at(with_rows(db, n, rs.skip(1)), n, at, 0),
        forall|k: Bytes| bytes_cmp(at, k) != Ordering::Greater ==> (#[trigger] m.dom().contains(k) <==> w.dom().contains(k)),
        forall|k: Bytes| bytes_cmp(at, k) != Ordering::Greater && #[trigger] w.dom().contains(k) ==> m.dom().contains(k) && m[k] == w[k],
{
    reveal(db_wf);
    reveal(stores);
    let (a, b) = (with_rows(db, n, rs), with_rows(db, n, rs.skip(1)));
    let (ma, mb) = (part(m, 2), part(w, 2));
    lemma_parts(m);
    lemma_parts(w);
    lemma_with_rows_again(db, n, rs, rs);
    lemma_with_rows_again(db, n, rs.skip(1), rs);
    assert(a.dom() =~= b.dom());
    assert forall|j: int| #[trigger] row_at(b, n, j) implies row_at(a, n, j + 1) && key_at(b, n, j) == key_at(a, n, j + 1) by {}
    lemma_tags(n, crate::codec::enc_vals(key_of(a[n].schema, a[n].rows[0])));
    assert(at[0] == 2);
    assert forall|k: Bytes| bytes_cmp(at, k) != Ordering::Greater && #[trigger] m.dom().contains(k) implies w.dom().contains(k) && m[k]
        == w[k] by {
        assert(ma.dom().contains(k));
        assert(known_key(a, k));
        if exists|x: Name| #[trigger] a.dom().contains(x) && k == cat_key(x) {
            let x = choose|x: Name| #[trigger] a.dom().contains(x) && k == cat_key(x);
            assert(b.dom().contains(x));
            assert(has_entry(mb, k, ma[k]));
        } else {
            let (x, i) = choose|x: Name, i: int| #[trigger] row_at(a, x, i) && k == key_at(a, x, i);
            if x == n {
                lemma_next_key(key_at(a, n, 0), k);
                lemma_bytes_eq(k, k);
                assert(row_at(b, n, i - 1));
                assert(has_entry(mb, k, ma[k]));
            } else {
                assert(row_at(b, x, i));
                assert(has_entry(mb, k, ma[k]));
            }
        }
        assert(mb.dom().contains(k));
    }
    assert forall|k: Bytes| bytes_cmp(at, k) != Ordering::Greater && #[trigger] w.dom().contains(k) implies m.dom().contains(k) by {
        assert(mb.dom().contains(k));
        assert(known_key(b, k));
        if exists|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x) {
            let x = choose|x: Name| #[trigger] b.dom().contains(x) && k == cat_key(x);
            assert(a.dom().contains(x));
        } else {
            let (x, i) = choose|x: Name, i: int| #[trigger] row_at(b, x, i) && k == key_at(b, x, i);
            if x == n {
                assert(row_at(a, n, i + 1));
            } else {
                assert(row_at(a, x, i));
            }
        }
        assert(ma.dom().contains(k));
    }
}

/// Takes out every row, then the table itself. One walk: the cursor goes on behind each row it has given out.
#[verifier::spinoff_prover]
pub fn drop_rows<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: &Schema, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        at_table(db, name@, sc@, head(true, name@)),
        ready(*old(m), db),
    ensures
        spent(old(m).work(), final(m).work(), drop_cost(db[name@]), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), db.remove(name@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(drop_cost);
    let hd = head_exec(true, name);
    let ghost n = name@;
    let ghost mut cur = db[n].rows;
    let mut at = Cursor::new(copy_bytes(hd.as_slice()), cap_exec(hd.as_slice()));
    let ghost b0 = m.work();
    let ghost e = 1 + sc@.idx.len();
    let ghost all = db[n].rows.len();
    let ghost bill = drop_cost(db[n]);
    let ghost total = all * e;
    proof {
        lemma_drop_cost(db[n]);
    }
    proof {
        lemma_with_same(db, n);
        assert(table_wf(db[n])) by {
            reveal(db_wf);
        }
        crate::scan::lemma_scan_all(db, n);
    }
    let at_hand = m.take(Ghost(1));  // for the row that is read
    loop
        invariant_except_break
            m.work().reads + cur.len() * e <= b0.reads + total,
            scan_at(with_rows(db, n, cur), n, at.at(), 0),
        invariant
            b0 == old(m).work(),
            e == 1 + sc@.idx.len(),
            n == name@,
            all == db[n].rows.len(),
            cur.len() <= all,
            m.work().writes + cur.len() * e <= b0.writes + total,
            bill == drop_cost(db[name@]),
            b0.reads <= m.work().reads,
            bill == (Cost { reads: total + 1, writes: total + 1, cmps: 0, peak: 1 }),
            b0.writes <= m.work().writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held + 1,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + 1),
            at_table(db, n, sc@, hd@),
            table_wf(tbl(sc@, cur)),
            ready(*m, with_rows(db, n, cur)),
            m.base() == old(m).base(),
            at.good(m.view()),
            at.to() == cap(hd@),
        ensures
            cur.len() == 0,
            m.work().reads <= b0.reads + total + 1,
            ready(*m, with_rows(db, n, cur)),
            m.base() == old(m).base(),
        decreases cur.len(),
    {
        let ghost d2 = with_rows(db, n, cur);
        proof {
            lemma_with_rows_again(db, n, cur, cur);
            lemma_ready_db(*m, d2);
            assert(cur.len() * e >= 0) by (nonlinear_arith);
        }
        let ghost m0 = m.view();
        match next_row(m, &hd, &mut at, Ghost(n), Ghost(0), Ghost(d2)) {
            Err(e) => return Err(e),
            Ok(None) => break,
            Ok(Some((_, r))) => {
                proof {
                    lemma_first(sc@, cur);
                    lemma_mul_step((cur.len() - 1) as nat, e);
                }
                del_one(m, &hd, sc, &r, Ghost(n), Ghost(db), Ghost(cur.skip(1)))?;
                proof {
                    lemma_first_out(m0, m.view(), db, n, cur, at.at());
                    at.lemma_written(m0, m.view());
                    cur = cur.skip(1);
                }
            },
        }
    }
    proof {
        lemma_with_rows_again(db, n, cur, cur);
        assert(with_rows(db, n, cur).remove(n) =~= db.remove(n));
    }
    m.give(at_hand);
    drop_table(m, name, Ghost(with_rows(db, n, cur)))
}

} // verus!
