//! A stage over several tables that are read in another order than the one written (`order`): the same rows, found in another order, then
//! sorted by the primary keys of the tables as written, which is the order that the meaning fixes (`sem::cross`).
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::order::*;
#[cfg(verus_only)]
use crate::reach::rows_of;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
#[cfg(verus_only)]
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

// ---- a joined row is one row of each table ----

/// One row after the other.
pub open spec fn glue(ps: Seq<SRow>) -> SRow
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        ps[0] + glue(ps.skip(1))
    }
}

/// The rows of `cross`, still apart.
pub open spec fn combos(tabs: Seq<Seq<SRow>>) -> Seq<Seq<SRow>>
    decreases tabs.len(), 1nat, 0nat,
{
    if tabs.len() == 0 {
        seq![Seq::empty()]
    } else {
        combo_rows(tabs[0], tabs)
    }
}

pub open spec fn combo_rows(rs: Seq<SRow>, tabs: Seq<Seq<SRow>>) -> Seq<Seq<SRow>>
    decreases tabs.len(), 0nat, rs.len(),
{
    if tabs.len() == 0 || rs.len() == 0 {
        Seq::empty()
    } else {
        combos(tabs.skip(1)).map_values(|ps: Seq<SRow>| seq![rs[0]] + ps) + combo_rows(rs.skip(1), tabs)
    }
}

proof fn lemma_glue_one(r: SRow, ps: Seq<SRow>)
    ensures
        glue(seq![r] + ps) == r + glue(ps),
{
    assert((seq![r] + ps).skip(1) =~= ps);
}

proof fn lemma_cross_combos(row: SRow, tabs: Seq<Seq<SRow>>)
    ensures
        cross(row, tabs) == combos(tabs).map_values(|ps: Seq<SRow>| row + glue(ps)),
    decreases tabs.len(), 1nat, 0nat,
{
    let f = |ps: Seq<SRow>| row + glue(ps);
    if tabs.len() == 0 {
        assert(row + glue(Seq::empty()) =~= row);
        assert(cross(row, tabs) =~= combos(tabs).map_values(f));
    } else {
        lemma_cross_combo_rows(row, tabs[0], tabs);
    }
}

proof fn lemma_cross_combo_rows(row: SRow, rs: Seq<SRow>, tabs: Seq<Seq<SRow>>)
    requires
        tabs.len() > 0,
    ensures
        cross_rows(row, rs, tabs) == combo_rows(rs, tabs).map_values(|ps: Seq<SRow>| row + glue(ps)),
    decreases tabs.len(), 0nat, rs.len(),
{
    let f = |ps: Seq<SRow>| row + glue(ps);
    if rs.len() == 0 {
        assert(cross_rows(row, rs, tabs) =~= combo_rows(rs, tabs).map_values(f));
    } else {
        let c = combos(tabs.skip(1));
        lemma_cross_combos(row + rs[0], tabs.skip(1));
        lemma_cross_combo_rows(row, rs.skip(1), tabs);
        assert forall|i: int| 0 <= i < c.len() implies row + rs[0] + glue(#[trigger] c[i]) == row + glue(seq![rs[0]] + c[i]) by {
            lemma_glue_one(rs[0], c[i]);
            assert(row + rs[0] + glue(c[i]) =~= row + (rs[0] + glue(c[i])));
        }
        assert(cross_rows(row, rs, tabs) =~= combo_rows(rs, tabs).map_values(f));
    }
}

/// One row of each table.
pub open spec fn picks(ps: Seq<SRow>, tabs: Seq<Seq<SRow>>) -> bool {
    ps.len() == tabs.len() && forall|i: int| 0 <= i < ps.len() ==> tabs[i].contains(#[trigger] ps[i])
}

proof fn lemma_combos_are(ps: Seq<SRow>, tabs: Seq<Seq<SRow>>)
    ensures
        combos(tabs).contains(ps) <==> picks(ps, tabs),
    decreases tabs.len(), 1nat, 0nat,
{
    if tabs.len() == 0 {
        assert(combos(tabs)[0] == Seq::<SRow>::empty());
        if ps.len() == 0 {
            assert(ps =~= Seq::empty());
        }
    } else {
        lemma_combo_rows_are(ps, tabs[0], tabs);
        if picks(ps, tabs) {
            assert(tabs[0].contains(ps[0]));
            assert forall|i: int| 0 <= i < ps.skip(1).len() implies tabs.skip(1)[i].contains(#[trigger] ps.skip(1)[i]) by {
                assert(tabs[i + 1].contains(ps[i + 1]));
            }
        }
        if ps.len() == tabs.len() && tabs[0].contains(ps[0]) && picks(ps.skip(1), tabs.skip(1)) {
            assert forall|i: int| 0 <= i < ps.len() implies tabs[i].contains(#[trigger] ps[i]) by {
                if i > 0 {
                    assert(tabs.skip(1)[i - 1].contains(ps.skip(1)[i - 1]));
                }
            }
        }
    }
}

proof fn lemma_combo_rows_are(ps: Seq<SRow>, rs: Seq<SRow>, tabs: Seq<Seq<SRow>>)
    requires
        tabs.len() > 0,
    ensures
        combo_rows(rs, tabs).contains(ps) <==> ps.len() == tabs.len() && rs.contains(ps[0]) && picks(ps.skip(1), tabs.skip(1)),
    decreases tabs.len(), 0nat, rs.len(),
{
    let s = combo_rows(rs, tabs);
    if rs.len() > 0 {
        let c = combos(tabs.skip(1));
        let a = c.map_values(|ps: Seq<SRow>| seq![rs[0]] + ps);
        let b = combo_rows(rs.skip(1), tabs);
        lemma_combos_are(ps.skip(1), tabs.skip(1));
        lemma_combo_rows_are(ps, rs.skip(1), tabs);
        if s.contains(ps) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == ps;
            if i < a.len() {
                assert(ps == seq![rs[0]] + c[i]);
                assert(ps.skip(1) =~= c[i]);
                lemma_combos_are(c[i], tabs.skip(1));
                assert(rs.contains(rs[0]));
            } else {
                assert(b[i - a.len()] == ps);
                let j = choose|j: int| 0 <= j < rs.skip(1).len() && rs.skip(1)[j] == ps[0];
                assert(rs[j + 1] == ps[0]);
            }
        }
        if ps.len() == tabs.len() && rs.contains(ps[0]) && picks(ps.skip(1), tabs.skip(1)) {
            let j = choose|j: int| 0 <= j < rs.len() && rs[j] == ps[0];
            if j == 0 {
                let i = choose|i: int| 0 <= i < c.len() && c[i] == ps.skip(1);
                assert(seq![rs[0]] + c[i] =~= ps);
                assert(s[i] == ps);
            } else {
                assert(rs.skip(1)[j - 1] == ps[0]);
                let i = choose|i: int| 0 <= i < b.len() && b[i] == ps;
                assert(s[a.len() + i] == ps);
            }
        }
    }
}

// ---- they come in the order of the keys ----

/// The primary keys of the rows `ps`, one after the other.
pub open spec fn keys_glued(ss: Seq<SSchema>, ps: Seq<SRow>) -> SRow
    decreases ps.len(),
{
    if ps.len() == 0 || ss.len() == 0 {
        Seq::empty()
    } else {
        key_of(ss[0], ps[0]) + keys_glued(ss.skip(1), ps.skip(1))
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lt_then(a: SRow, b: SRow, x: SRow, y: SRow)
    requires
        a.len() == b.len(),
    ensures
        row_lt(a, b) ==> row_lt(a + x, b + y),
        a == b ==> row_cmp(a + x, b + y) == row_cmp(x, y),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + x =~= x);
        assert(b + y =~= y);
    } else {
        lemma_val_eq(a[0], b[0]);
        assert((a + x)[0] == a[0] && (b + y)[0] == b[0]);
        assert((a + x).skip(1) =~= a.skip(1) + x);
        assert((b + y).skip(1) =~= b.skip(1) + y);
        lemma_lt_then(a.skip(1), b.skip(1), x, y);
        assert(a == b ==> a.skip(1) == b.skip(1));
    }
}

pub open spec fn schemas_of(ts: Seq<STable>) -> Seq<SSchema> {
    ts.map_values(|t: STable| t.schema)
}

/// The rows of each table are in the order of its primary key.
pub open spec fn all_sorted(ts: Seq<STable>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> sorted_rows((#[trigger] ts[i]).schema, ts[i].rows)
}

proof fn lemma_combos_up(ts: Seq<STable>, i: int, j: int)
    requires
        all_sorted(ts),
        0 <= i < j < combos(rows_of(ts)).len(),
    ensures
        row_lt(keys_glued(schemas_of(ts), combos(rows_of(ts))[i]), keys_glued(schemas_of(ts), combos(rows_of(ts))[j])),
    decreases ts.len(), 1nat, 0nat,
{
    if ts.len() > 0 {
        assert(ts[0].rows.skip(0) =~= ts[0].rows);
        lemma_combo_rows_up(ts, 0, i, j);
    }
}

proof fn lemma_combo_rows_up(ts: Seq<STable>, a: int, i: int, j: int)
    requires
        ts.len() > 0,
        all_sorted(ts),
        0 <= a <= ts[0].rows.len(),
        0 <= i < j < combo_rows(ts[0].rows.skip(a), rows_of(ts)).len(),
    ensures
        ({
            let s = combo_rows(ts[0].rows.skip(a), rows_of(ts));
            row_lt(keys_glued(schemas_of(ts), s[i]), keys_glued(schemas_of(ts), s[j]))
        }),
    decreases ts.len(), 0nat, ts[0].rows.len() - a,
{
    let ss = schemas_of(ts);
    let tabs = rows_of(ts);
    let rs = ts[0].rows.skip(a);
    let s = combo_rows(rs, tabs);
    if rs.len() > 0 {
        let c = combos(tabs.skip(1));
        let n = c.len() as int;
        let b = combo_rows(rs.skip(1), tabs);
        assert(rs.skip(1) =~= ts[0].rows.skip(a + 1));
        assert(rows_of(ts.skip(1)) =~= tabs.skip(1));
        assert(schemas_of(ts.skip(1)) =~= ss.skip(1));
        assert forall|k: int| 0 <= k < ts.skip(1).len() implies sorted_rows((#[trigger] ts.skip(1)[k]).schema, ts.skip(1)[k].rows) by {
            assert(ts.skip(1)[k] == ts[k + 1]);
        }
        assert forall|k: int| 0 <= k < n implies keys_glued(ss, #[trigger] s[k]) == key_of(ss[0], rs[0]) + keys_glued(ss.skip(1), c[k]) by {
            assert(s[k] == seq![rs[0]] + c[k]);
            assert(s[k].skip(1) =~= c[k]);
        }
        if j < n {
            lemma_combos_up(ts.skip(1), i, j);
            lemma_lt_then(key_of(ss[0], rs[0]), key_of(ss[0], rs[0]), keys_glued(ss.skip(1), c[i]), keys_glued(ss.skip(1), c[j]));
        } else if i >= n {
            assert(s[i] == b[i - n] && s[j] == b[j - n]);
            lemma_combo_rows_up(ts, a + 1, i - n, j - n);
        } else {
            let q = b[j - n];
            assert(s[j] == q);
            assert(b.contains(q));
            lemma_combo_rows_are(q, rs.skip(1), tabs);
            let k = choose|k: int| 0 <= k < rs.skip(1).len() && rs.skip(1)[k] == q[0];
            assert(sorted_rows(ts[0].schema, ts[0].rows));
            assert(ts[0].rows[a] == rs[0] && ts[0].rows[a + 1 + k] == q[0]);
            assert(row_lt(key_of(ss[0], rs[0]), key_of(ss[0], q[0])));
            lemma_lt_then(key_of(ss[0], rs[0]), key_of(ss[0], q[0]), keys_glued(ss.skip(1), c[i]), keys_glued(ss.skip(1), q.skip(1)));
        }
    }
}

// ---- the columns in another order ----

pub open spec fn perm<A>(s: Seq<A>, o: Seq<int>) -> Seq<A> {
    o.map_values(|i: int| s[i])
}

/// Where column `c` of a joined row is, when the tables come in the order `o`.
pub open spec fn moved(ss: Seq<SSchema>, o: Seq<int>, c: int) -> int {
    let k = choose|k: int| 0 <= k < o.len() && col_in(ss, #[trigger] o[k], c);
    start(perm(ss, o), k) + (c - start(ss, o[k]))
}

pub open spec fn places(ss: Seq<SSchema>, o: Seq<int>) -> Seq<usize> {
    Seq::new(width(ss), |c: int| moved(ss, o, c) as usize)
}

pub proof fn lemma_start_up(ss: Seq<SSchema>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        start(ss, i) <= start(ss, j),
    decreases j - i,
{
    if i < j {
        lemma_start_up(ss, i, j - 1);
    }
}

/// A column is of one table.
pub proof fn lemma_one_table(ss: Seq<SSchema>, i: int, j: int, c: int)
    requires
        0 <= i,
        0 <= j,
        col_in(ss, i, c),
        col_in(ss, j, c),
    ensures
        i == j,
{
    if i < j {
        lemma_start_up(ss, i + 1, j);
    } else if j < i {
        lemma_start_up(ss, j + 1, i);
    }
}

pub proof fn lemma_moved(ss: Seq<SSchema>, o: Seq<int>, k: int, j: int)
    requires
        is_order(o, ss.len()),
        0 <= k < o.len(),
        0 <= j < ss[o[k]].cols.len(),
    ensures
        moved(ss, o, start(ss, o[k]) + j) == start(perm(ss, o), k) + j,
        start(ss, o[k]) + j < width(ss),
        start(perm(ss, o), k) + j < width(perm(ss, o)),
{
    let c = start(ss, o[k]) + j;
    assert(col_in(ss, o[k], c));
    let h = choose|h: int| 0 <= h < o.len() && col_in(ss, #[trigger] o[h], c);
    lemma_one_table(ss, o[k], o[h], c);
    lemma_start_up(ss, o[k] + 1, ss.len() as int);
    lemma_start_up(perm(ss, o), k + 1, o.len() as int);
    assert(perm(ss, o)[k] == ss[o[k]]);
}

pub proof fn lemma_table_of(ss: Seq<SSchema>, c: int, n: int) -> (i: int)
    requires
        0 <= n,
        0 <= c < start(ss, n),
    ensures
        0 <= i < n,
        col_in(ss, i, c),
    decreases n,
{
    if c < start(ss, n - 1) {
        lemma_table_of(ss, c, n - 1)
    } else {
        n - 1
    }
}

/// Each row is as wide as its table.
pub open spec fn fits(ps: Seq<SRow>, ss: Seq<SSchema>) -> bool {
    ps.len() == ss.len() && forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).len() == ss[i].cols.len()
}

proof fn lemma_start_skip(ss: Seq<SSchema>, i: int)
    requires
        1 <= i <= ss.len(),
    ensures
        start(ss, i) == ss[0].cols.len() + start(ss.skip(1), i - 1),
    decreases i,
{
    if i > 1 {
        lemma_start_skip(ss, i - 1);
        assert(ss.skip(1)[i - 2] == ss[i - 1]);
    } else {
        assert(start(ss, 0) == 0);
    }
}

proof fn lemma_glue_len(ps: Seq<SRow>, ss: Seq<SSchema>)
    requires
        fits(ps, ss),
    ensures
        glue(ps).len() == width(ss),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_fits_skip(ps, ss);
        lemma_glue_len(ps.skip(1), ss.skip(1));
        lemma_start_skip(ss, ss.len() as int);
    }
}

proof fn lemma_fits_skip(ps: Seq<SRow>, ss: Seq<SSchema>)
    requires
        fits(ps, ss),
        ps.len() > 0,
    ensures
        fits(ps.skip(1), ss.skip(1)),
{
    assert forall|i: int| 0 <= i < ps.skip(1).len() implies (#[trigger] ps.skip(1)[i]).len() == ss.skip(1)[i].cols.len() by {
        assert(ps.skip(1)[i] == ps[i + 1]);
    }
}

/// The `j`-th column of the `i`-th row.
proof fn lemma_glue_at(ps: Seq<SRow>, ss: Seq<SSchema>, i: int, j: int)
    requires
        fits(ps, ss),
        0 <= i < ps.len(),
        0 <= j < ps[i].len(),
    ensures
        start(ss, i) + j < glue(ps).len(),
        glue(ps)[start(ss, i) + j] == ps[i][j],
    decreases i,
{
    lemma_glue_len(ps, ss);
    lemma_start_up(ss, i + 1, ss.len() as int);
    assert(ps[0].len() == ss[0].cols.len());
    if i > 0 {
        lemma_fits_skip(ps, ss);
        lemma_glue_at(ps.skip(1), ss.skip(1), i - 1, j);
        lemma_start_skip(ss, i);
        assert(ps.skip(1)[i - 1] == ps[i]);
    } else {
        assert(start(ss, 0) == 0);
    }
}

proof fn lemma_glue_same(ps: Seq<SRow>, qs: Seq<SRow>, ss: Seq<SSchema>)
    requires
        fits(ps, ss),
        fits(qs, ss),
        glue(ps) == glue(qs),
    ensures
        ps == qs,
{
    assert forall|i: int| 0 <= i < ps.len() implies ps[i] == qs[i] by {
        assert(ps[i].len() == qs[i].len());
        assert forall|j: int| 0 <= j < ps[i].len() implies ps[i][j] == qs[i][j] by {
            lemma_glue_at(ps, ss, i, j);
            lemma_glue_at(qs, ss, i, j);
        }
        assert(ps[i] =~= qs[i]);
    }
    assert(ps =~= qs);
}

/// `v` has the columns of `w` in the places `at`.
pub open spec fn turned_row(v: SRow, w: SRow, at: Seq<usize>) -> bool {
    &&& v.len() == w.len() == at.len()
    &&& forall|c: int| 0 <= c < at.len() ==> (#[trigger] at[c]) < v.len() && v[at[c] as int] == w[c]
}

proof fn lemma_perm_fits(ps: Seq<SRow>, ss: Seq<SSchema>, o: Seq<int>)
    requires
        fits(ps, ss),
        is_order(o, ss.len()),
    ensures
        fits(perm(ps, o), perm(ss, o)),
{
    assert forall|k: int| 0 <= k < perm(ps, o).len() implies (#[trigger] perm(ps, o)[k]).len() == perm(ss, o)[k].cols.len() by {
        assert(perm(ps, o)[k] == ps[o[k]]);
    }
}

proof fn lemma_turned(ps: Seq<SRow>, ss: Seq<SSchema>, o: Seq<int>)
    requires
        fits(ps, ss),
        is_order(o, ss.len()),
        width(ss) <= usize::MAX,
        width(perm(ss, o)) <= usize::MAX,
        width(perm(ss, o)) == width(ss),
    ensures
        turned_row(glue(perm(ps, o)), glue(ps), places(ss, o)),
{
    let (at, v, w) = (places(ss, o), glue(perm(ps, o)), glue(ps));
    lemma_perm_fits(ps, ss, o);
    lemma_glue_len(ps, ss);
    lemma_glue_len(perm(ps, o), perm(ss, o));
    assert forall|c: int| 0 <= c < at.len() implies (#[trigger] at[c]) < v.len() && v[at[c] as int] == w[c] by {
        let i = lemma_table_of(ss, c, ss.len() as int);
        lemma_order_all(o, ss.len(), i);
        let k = choose|k: int| 0 <= k < o.len() && o[k] == i;
        let j = c - start(ss, i);
        lemma_moved(ss, o, k, j);
        lemma_glue_at(ps, ss, i, j);
        assert(perm(ps, o)[k] == ps[i]);
        lemma_glue_at(perm(ps, o), perm(ss, o), k, j);
    }
}

/// An expression over the columns in their new places.
pub open spec fn renum(e: SRExpr, at: Seq<usize>) -> SRExpr
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v),
        RExpr::Col(i) => if i < at.len() {
            RExpr::Col(at[i as int])
        } else {
            RExpr::Col(i)
        },
        RExpr::Not(x) => RExpr::Not(Box::new(renum(*x, at))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(renum(*x, at))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(renum(*x, at))),
        RExpr::Bin(o, l, r) => RExpr::Bin(o, Box::new(renum(*l, at)), Box::new(renum(*r, at))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(renum(*c, at)), Box::new(renum(*a, at)), Box::new(renum(*b, at))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(f, Box::new(renum(*c, at)), Box::new(renum(*a, at)), Box::new(renum(*b, at))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(renum(*a, at)), Box::new(renum(*b, at))),
        RExpr::Fun(f, x) => RExpr::Fun(f, Box::new(renum(*x, at))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(renum(*x, at)), vs),
    }
}

proof fn lemma_renum_eval(e: SRExpr, at: Seq<usize>, v: SRow, w: SRow)
    requires
        turned_row(v, w, at),
    ensures
        eval(renum(e, at), v) == eval(e, w),
    decreases e,
{
    match e {
        RExpr::Lit(_) => {},
        RExpr::Col(i) => {
            if i < at.len() {
                assert(v[at[i as int] as int] == w[i as int]);
            }
        },
        RExpr::Not(x) => lemma_renum_eval(*x, at, v, w),
        RExpr::Neg(x) => lemma_renum_eval(*x, at, v, w),
        RExpr::IsNull(x) => lemma_renum_eval(*x, at, v, w),
        RExpr::Bin(_, l, r) => {
            lemma_renum_eval(*l, at, v, w);
            lemma_renum_eval(*r, at, v, w);
        },
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => {
            lemma_renum_eval(*c, at, v, w);
            lemma_renum_eval(*a, at, v, w);
            lemma_renum_eval(*b, at, v, w);
        },
        RExpr::Coalesce(a, b) => {
            lemma_renum_eval(*a, at, v, w);
            lemma_renum_eval(*b, at, v, w);
        },
        RExpr::Fun(_, x) => lemma_renum_eval(*x, at, v, w),
        RExpr::Among(x, _) => lemma_renum_eval(*x, at, v, w),
    }
}

proof fn lemma_renum_holds(e: SRExpr, at: Seq<usize>, v: SRow, w: SRow)
    requires
        turned_row(v, w, at),
    ensures
        holds(renum(e, at), v) == holds(e, w),
    decreases e,
{
    lemma_renum_eval(e, at, v, w);
    if let RExpr::Bin(BinOp::And, a, b) = e {
        lemma_renum_holds(*a, at, v, w);
        lemma_renum_holds(*b, at, v, w);
    }
}

// ---- the stage in the other order ----

/// The columns of the primary keys in a joined row whose first table starts at `base`.
pub open spec fn lead_cols(ss: Seq<SSchema>, base: nat) -> Seq<usize>
    decreases ss.len(),
{
    if ss.len() == 0 {
        Seq::empty()
    } else {
        ss[0].pk.map_values(|j: usize| (base + j) as usize) + lead_cols(ss.skip(1), base + ss[0].cols.len())
    }
}

pub open spec fn at_cols(cs: Seq<usize>, w: SRow) -> SRow {
    cs.map_values(|c: usize| w[c as int])
}

/// What to keep of a joined row: the primary keys of the tables as written, then all.
pub open spec fn kept_cols(ss: Seq<SSchema>) -> Seq<usize> {
    lead_cols(ss, 0) + Seq::new(width(ss), |c: int| c as usize)
}

/// The condition, over tables in the order `o`, and with each row what is needed to put it in its place.
pub open spec fn turned_stage(pred: SRExpr, ss: Seq<SSchema>, o: Seq<int>) -> SStage {
    let at = places(ss, o);
    SStage { pred: renum(pred, at), out: kept_cols(ss).map_values(|c: usize| RExpr::<Seq<u8>, Seq<SVal>>::Col(at[c as int])), cap: None }
}

pub open spec fn keyed(ss: Seq<SSchema>, w: SRow) -> SRow {
    at_cols(lead_cols(ss, 0), w) + w
}

/// The primary keys are columns of their tables.
pub open spec fn pks_in(ss: Seq<SSchema>) -> bool {
    forall|i: int, j: int| 0 <= i < ss.len() && 0 <= j < ss[i].pk.len() ==> #[trigger] ss[i].pk[j] < ss[i].cols.len()
}

proof fn lemma_lead_cols(ss: Seq<SSchema>, ps: Seq<SRow>, base: nat, w: SRow)
    requires
        fits(ps, ss),
        pks_in(ss),
        base + width(ss) <= usize::MAX,
        base <= w.len(),
        w.skip(base as int) == glue(ps),
    ensures
        at_cols(lead_cols(ss, base), w) == keys_glued(ss, ps),
        forall|i: int| 0 <= i < lead_cols(ss, base).len() ==> (#[trigger] lead_cols(ss, base)[i]) < base + width(ss),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let n = ss[0].cols.len();
        let rest = lead_cols(ss.skip(1), base + n);
        lemma_fits_skip(ps, ss);
        lemma_glue_len(ps, ss);
        lemma_start_skip(ss, ss.len() as int);
        assert(w.len() == base + glue(ps).len());
        assert(w.skip((base + n) as int) =~= glue(ps.skip(1))) by {
            assert(ps[0].len() == n);
            assert(w.skip((base + n) as int) =~= w.skip(base as int).skip(n as int));
        }
        assert forall|i: int, j: int| 0 <= i < ss.skip(1).len() && 0 <= j < ss.skip(1)[i].pk.len() implies #[trigger] ss.skip(1)[i].pk[j]
            < ss.skip(1)[i].cols.len() by {
            assert(ss.skip(1)[i] == ss[i + 1]);
            assert(ss[i + 1].pk[j] < ss[i + 1].cols.len());
        }
        lemma_lead_cols(ss.skip(1), ps.skip(1), base + n, w);
        let mine = ss[0].pk.map_values(|j: usize| (base + j) as usize);
        assert forall|j: int| 0 <= j < mine.len() implies #[trigger] mine[j] < base + n && w[mine[j] as int] == ps[0][ss[0].pk[j] as int] by {
            assert(ss[0].pk[j] < n);
            assert(w[mine[j] as int] == w.skip(base as int)[ss[0].pk[j] as int]);
            assert(ps[0].len() == n);
        }
        assert(at_cols(mine, w) =~= key_of(ss[0], ps[0]));
        assert(at_cols(mine + rest, w) =~= at_cols(mine, w) + at_cols(rest, w));
    } else {
        assert(at_cols(lead_cols(ss, base), w) =~= Seq::empty());
    }
}

proof fn lemma_out(cs: Seq<usize>, at: Seq<usize>, v: SRow, w: SRow)
    requires
        turned_row(v, w, at),
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < w.len(),
    ensures
        eval_all(cs.map_values(|c: usize| RExpr::<Seq<u8>, Seq<SVal>>::Col(at[c as int])), v) == Ok::<SRow, SqlErr>(at_cols(cs, w)),
    decreases cs.len(),
{
    let es = cs.map_values(|c: usize| RExpr::<Seq<u8>, Seq<SVal>>::Col(at[c as int]));
    if cs.len() > 0 {
        let c = cs.last();
        assert(es.drop_last() =~= cs.drop_last().map_values(|c: usize| RExpr::<Seq<u8>, Seq<SVal>>::Col(at[c as int])));
        lemma_out(cs.drop_last(), at, v, w);
        assert(cs[cs.len() - 1] < w.len());
        assert(v[at[c as int] as int] == w[c as int]);
        assert(at_cols(cs, w) =~= at_cols(cs.drop_last(), w).push(w[c as int]));
    } else {
        assert(at_cols(cs, w) =~= Seq::empty());
    }
}

/// The stage does with a row in the other order what the condition does with the row as written, and gives that row, keyed.
proof fn lemma_turned_stage(pred: SRExpr, ss: Seq<SSchema>, o: Seq<int>, ps: Seq<SRow>)
    requires
        fits(ps, ss),
        is_order(o, ss.len()),
        pks_in(ss),
        width(ss) <= usize::MAX,
        width(perm(ss, o)) == width(ss),
    ensures
        holds(turned_stage(pred, ss, o).pred, glue(perm(ps, o))) == holds(pred, glue(ps)),
        eval_all(turned_stage(pred, ss, o).out, glue(perm(ps, o))) == Ok::<SRow, SqlErr>(keyed(ss, glue(ps))),
        at_cols(lead_cols(ss, 0), glue(ps)) == keys_glued(ss, ps),
{
    let (at, v, w) = (places(ss, o), glue(perm(ps, o)), glue(ps));
    lemma_turned(ps, ss, o);
    lemma_renum_holds(pred, at, v, w);
    lemma_glue_len(ps, ss);
    assert(w.skip(0) =~= w);
    lemma_lead_cols(ss, ps, 0, w);
    lemma_out(kept_cols(ss), at, v, w);
    assert(at_cols(kept_cols(ss), w) =~= keyed(ss, w));
}

// ---- as wide as before ----

proof fn lemma_start_prefix(a: Seq<SSchema>, b: Seq<SSchema>, i: int)
    requires
        i <= a.len(),
        i <= b.len(),
        forall|k: int| 0 <= k < i ==> a[k] == b[k],
    ensures
        start(a, i) == start(b, i),
    decreases i,
{
    if i > 0 {
        lemma_start_prefix(a, b, i - 1);
    }
}

proof fn lemma_width_remove(ss: Seq<SSchema>, k: int)
    requires
        0 <= k < ss.len(),
    ensures
        width(ss.remove(k)) + ss[k].cols.len() == width(ss),
    decreases ss.len(),
{
    let n = ss.len() - 1;
    let less = ss.remove(k);
    lemma_start_prefix(ss, ss.drop_last(), n);
    if k == n {
        assert(less =~= ss.drop_last());
    } else {
        lemma_width_remove(ss.drop_last(), k);
        assert(less.drop_last() =~= ss.drop_last().remove(k));
        lemma_start_prefix(less, less.drop_last(), n - 1);
        assert(less[n - 1] == ss[n]);
    }
}

pub proof fn lemma_perm_width(ss: Seq<SSchema>, o: Seq<int>)
    requires
        is_order(o, ss.len()),
    ensures
        width(perm(ss, o)) == width(ss),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let n = ss.len() - 1;
        lemma_order_all(o, ss.len(), n);
        let k = choose|k: int| 0 <= k < o.len() && o[k] == n;
        let less = o.remove(k);
        assert forall|j: int| 0 <= j < less.len() implies 0 <= #[trigger] less[j] < n by {
            let i = if j < k { j } else { j + 1 };
            assert(less[j] == o[i]);
            assert(o[i] != o[k]);
        }
        assert(less.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < less.len() && 0 <= j < less.len() && i != j implies less[i] != less[j] by {
                assert(less[i] == o[if i < k { i } else { i + 1 }]);
                assert(less[j] == o[if j < k { j } else { j + 1 }]);
            }
        }
        lemma_perm_width(ss.drop_last(), less);
        assert(perm(ss, o).remove(k) =~= perm(ss.drop_last(), less));
        lemma_width_remove(perm(ss, o), k);
        lemma_start_prefix(ss, ss.drop_last(), n);
    }
}

// ---- the rows that pass ----

pub open spec fn passed(pred: SRExpr, src: Seq<SRow>) -> Seq<SRow>
    decreases src.len(),
{
    if src.len() == 0 {
        src
    } else if holds(pred, src[0]) == Ok::<bool, SqlErr>(true) {
        seq![src[0]] + passed(pred, src.skip(1))
    } else {
        passed(pred, src.skip(1))
    }
}

/// No row makes the condition fail.
pub open spec fn all_tell(pred: SRExpr, src: Seq<SRow>) -> bool {
    forall|i: int| 0 <= i < src.len() ==> holds(pred, #[trigger] src[i]) is Ok
}

proof fn lemma_steps_err(q: SStage, e: SqlErr, src: Seq<SRow>)
    ensures
        steps(q, Err(e), src) == Err::<Seq<SRow>, SqlErr>(e),
    decreases src.len(),
{
    if src.len() > 0 {
        lemma_steps_err(q, e, src.skip(1));
    }
}

/// A stage without a limit that keeps `g` of each row.
proof fn lemma_collected(q: SStage, a: Seq<SRow>, src: Seq<SRow>, g: spec_fn(SRow) -> SRow)
    requires
        q.cap is None,
        forall|i: int| 0 <= i < src.len() ==> eval_all(q.out, #[trigger] src[i]) == Ok::<SRow, SqlErr>(g(src[i])),
    ensures
        steps(q, Ok(a), src) matches Ok(rs) ==> all_tell(q.pred, src) && rs == a + passed(q.pred, src).map_values(g),
    decreases src.len(),
{
    if src.len() > 0 {
        let rest = src.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies eval_all(q.out, #[trigger] rest[i]) == Ok::<SRow, SqlErr>(g(rest[i])) by {
            assert(rest[i] == src[i + 1]);
        }
        assert(eval_all(q.out, src[0]) == Ok::<SRow, SqlErr>(g(src[0])));
        match holds(q.pred, src[0]) {
            Err(e) => lemma_steps_err(q, e, rest),
            Ok(false) => lemma_collected(q, a, rest, g),
            Ok(true) => {
                lemma_collected(q, a.push(g(src[0])), rest, g);
                let p = passed(q.pred, rest).map_values(g);
                assert(a.push(g(src[0])) + p =~= a + passed(q.pred, src).map_values(g));
            },
        }
        if steps(q, Ok(a), src) is Ok {
            assert forall|i: int| 0 <= i < src.len() implies holds(q.pred, #[trigger] src[i]) is Ok by {
                if i > 0 {
                    assert(src[i] == rest[i - 1]);
                }
            }
        }
    } else {
        assert(a + passed(q.pred, src).map_values(g) =~= a);
    }
}

/// The rows that do not pass can be left out, if none fails.
pub proof fn lemma_only_passed(q: SStage, acc: Acc, src: Seq<SRow>)
    requires
        q.cap is None,
        all_tell(q.pred, src),
    ensures
        steps(q, acc, passed(q.pred, src)) == steps(q, acc, src),
    decreases src.len(),
{
    if src.len() > 0 {
        let rest = src.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies holds(q.pred, #[trigger] rest[i]) is Ok by {
            assert(rest[i] == src[i + 1]);
        }
        assert(holds(q.pred, src[0]) is Ok);
        let p = passed(q.pred, src);
        lemma_only_passed(q, step(q, acc, src[0]), rest);
        if holds(q.pred, src[0]) == Ok::<bool, SqlErr>(true) {
            assert(p[0] == src[0]);
            assert(p.skip(1) =~= passed(q.pred, rest));
        }
    }
}

proof fn lemma_passed_from(pred: SRExpr, src: Seq<SRow>, l: int) -> (i: int)
    requires
        0 <= l < passed(pred, src).len(),
    ensures
        l <= i < src.len(),
        passed(pred, src)[l] == src[i],
        holds(pred, src[i]) == Ok::<bool, SqlErr>(true),
    decreases src.len(),
{
    if holds(pred, src[0]) == Ok::<bool, SqlErr>(true) {
        if l == 0 {
            0
        } else {
            1 + lemma_passed_from(pred, src.skip(1), l - 1)
        }
    } else {
        1 + lemma_passed_from(pred, src.skip(1), l)
    }
}

proof fn lemma_passed_has(pred: SRExpr, src: Seq<SRow>, i: int)
    requires
        0 <= i < src.len(),
        holds(pred, src[i]) == Ok::<bool, SqlErr>(true),
    ensures
        passed(pred, src).contains(src[i]),
    decreases src.len(),
{
    let p = passed(pred, src);
    if i == 0 {
        assert(p[0] == src[0]);
    } else {
        assert(src.skip(1)[i - 1] == src[i]);
        lemma_passed_has(pred, src.skip(1), i - 1);
        let q = passed(pred, src.skip(1));
        let l = choose|l: int| 0 <= l < q.len() && q[l] == src[i];
        if p.len() > q.len() {
            assert(p[l + 1] == src[i]);
        } else {
            assert(p[l] == src[i]);
        }
    }
}

/// The rows rise by the columns `cs`.
pub open spec fn up_by(cs: Seq<usize>, s: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> row_lt(at_cols(cs, #[trigger] s[i]), at_cols(cs, #[trigger] s[j]))
}

proof fn lemma_passed_up(pred: SRExpr, cs: Seq<usize>, src: Seq<SRow>)
    requires
        up_by(cs, src),
    ensures
        up_by(cs, passed(pred, src)),
    decreases src.len(),
{
    if src.len() > 0 {
        let rest = src.skip(1);
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies row_lt(at_cols(cs, #[trigger] rest[i]), at_cols(cs, #[trigger] rest[j])) by {
            assert(rest[i] == src[i + 1] && rest[j] == src[j + 1]);
        }
        lemma_passed_up(pred, cs, rest);
        let (p, q) = (passed(pred, src), passed(pred, rest));
        if holds(pred, src[0]) == Ok::<bool, SqlErr>(true) {
            assert forall|i: int, j: int| 0 <= i < j < p.len() implies row_lt(at_cols(cs, #[trigger] p[i]), at_cols(cs, #[trigger] p[j])) by {
                assert(p[j] == q[j - 1]);
                if i == 0 {
                    let k = lemma_passed_from(pred, rest, j - 1);
                    assert(rest[k] == src[k + 1]);
                } else {
                    assert(p[i] == q[i - 1]);
                }
            }
        }
    }
}

proof fn lemma_up_once(cs: Seq<usize>, s: Seq<SRow>)
    requires
        up_by(cs, s),
    ensures
        s.no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
        lemma_row_eq(at_cols(cs, s[i]), at_cols(cs, s[i]));
        if i < j {
            assert(row_lt(at_cols(cs, s[i]), at_cols(cs, s[j])));
        } else {
            assert(row_lt(at_cols(cs, s[j]), at_cols(cs, s[i])));
        }
    }
}

// ---- sorted, they are as they would have been ----

proof fn lemma_order_first(a: SRow, b: SRow, x: SRow, y: SRow, d: Seq<bool>)
    requires
        a.len() == d.len(),
        b.len() == d.len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        order_cmp(a + x, b + y, d) == row_cmp(a, b),
    decreases d.len(),
{
    if d.len() > 0 {
        assert forall|i: int| 0 <= i < d.skip(1).len() implies !#[trigger] d.skip(1)[i] by {
            assert(d.skip(1)[i] == d[i + 1]);
        }
        lemma_order_first(a.skip(1), b.skip(1), x, y, d.skip(1));
        assert((a + x).skip(1) =~= a.skip(1) + x);
        assert((b + y).skip(1) =~= b.skip(1) + y);
    }
}

/// `rs` has the rows `want`, keyed, each once: sorted by the keys they are in the order of `want`.
proof fn lemma_sorted_back(ss: Seq<SSchema>, rs: Seq<SRow>, want: Seq<SRow>, d: Seq<bool>)
    requires
        up_by(lead_cols(ss, 0), want),
        rs.no_duplicates(),
        forall|x: SRow| #[trigger] rs.contains(x) <==> want.map_values(|w: SRow| keyed(ss, w)).contains(x),
        d.len() == lead_cols(ss, 0).len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        sort(rs, d) == want.map_values(|w: SRow| keyed(ss, w)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let cs = lead_cols(ss, 0);
    let all = want.map_values(|w: SRow| keyed(ss, w));
    let s = sort(rs, d);
    lemma_sort(rs, d);
    assert forall|x: SRow| rs.contains(x) <==> #[trigger] s.contains(x) by {
        assert(rs.contains(x) <==> rs.to_multiset().count(x) > 0);
        assert(s.contains(x) <==> s.to_multiset().count(x) > 0);
    }
    rs.lemma_multiset_has_no_duplicates();
    s.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies crate::val::row_lt(#[trigger] all[i], #[trigger] all[j]) by {
        assert(row_lt(at_cols(cs, want[i]), at_cols(cs, want[j])));
        lemma_lt_then(at_cols(cs, want[i]), at_cols(cs, want[j]), want[i], want[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(#[trigger] s[i], #[trigger] s[j]) by {
        assert(s.contains(s[i]) && s.contains(s[j]));
        let a = choose|a: int| 0 <= a < all.len() && all[a] == s[i];
        let b = choose|b: int| 0 <= b < all.len() && all[b] == s[j];
        let (v, w) = (want[a], want[b]);
        assert(s[i] == keyed(ss, v) && s[j] == keyed(ss, w));
        assert(order_cmp(s[i], s[j], d) != Ordering::Greater);
        lemma_order_first(at_cols(cs, v), at_cols(cs, w), v, w, d);
        assert(s[i] != s[j]);
        assert(a != b);
        if b < a {
            assert(row_lt(at_cols(cs, w), at_cols(cs, v)));
            lemma_row_flip(at_cols(cs, w), at_cols(cs, v));
        }
        assert(row_lt(at_cols(cs, v), at_cols(cs, w)));
        lemma_lt_then(at_cols(cs, v), at_cols(cs, w), v, w);
    }
    assert forall|i: int| 0 <= i < s.len() implies all.contains(#[trigger] s[i]) by {
        assert(s.contains(s[i]));
    }
    assert forall|i: int| 0 <= i < all.len() implies s.contains(#[trigger] all[i]) by {
        assert(all.contains(all[i]));
        assert(rs.contains(all[i]));
    }
    crate::ixscan::lemma_same_rising(s, all);
}

// ---- the same rows ----

/// Tables that a stage can go over in any order.
pub open spec fn tables_ok(ts: Seq<STable>) -> bool {
    &&& all_sorted(ts)
    &&& pks_in(schemas_of(ts))
    &&& width(schemas_of(ts)) <= usize::MAX
    &&& forall|i: int, j: int| 0 <= i < ts.len() && 0 <= j < ts[i].rows.len() ==> (#[trigger] ts[i].rows[j]).len() == ts[i].schema.cols.len()
}

pub open spec fn all_rows(ts: Seq<STable>) -> Seq<SRow> {
    cross(Seq::empty(), rows_of(ts))
}

/// A joined row is one row of each table, glued.
proof fn lemma_joined(ts: Seq<STable>, i: int) -> (ps: Seq<SRow>)
    requires
        tables_ok(ts),
        0 <= i < all_rows(ts).len(),
    ensures
        ps == combos(rows_of(ts))[i],
        combos(rows_of(ts)).len() == all_rows(ts).len(),
        all_rows(ts)[i] == glue(ps),
        picks(ps, rows_of(ts)),
        fits(ps, schemas_of(ts)),
{
    let c = combos(rows_of(ts));
    lemma_cross_combos(Seq::empty(), rows_of(ts));
    let ps = c[i];
    assert(Seq::<SVal>::empty() + glue(ps) =~= glue(ps));
    assert(c.contains(ps));
    lemma_combos_are(ps, rows_of(ts));
    lemma_picks_fit(ts, ps);
    ps
}

proof fn lemma_picks_fit(ts: Seq<STable>, ps: Seq<SRow>)
    requires
        tables_ok(ts),
        picks(ps, rows_of(ts)),
    ensures
        fits(ps, schemas_of(ts)),
{
    assert forall|k: int| 0 <= k < ps.len() implies (#[trigger] ps[k]).len() == schemas_of(ts)[k].cols.len() by {
        assert(rows_of(ts)[k].contains(ps[k]));
        let j = choose|j: int| 0 <= j < ts[k].rows.len() && ts[k].rows[j] == ps[k];
        assert(ts[k].rows[j].len() == ts[k].schema.cols.len());
    }
}

/// And each choice of rows is there.
proof fn lemma_joined_has(ts: Seq<STable>, ps: Seq<SRow>) -> (i: int)
    requires
        picks(ps, rows_of(ts)),
    ensures
        0 <= i < all_rows(ts).len(),
        all_rows(ts)[i] == glue(ps),
{
    let c = combos(rows_of(ts));
    lemma_cross_combos(Seq::empty(), rows_of(ts));
    lemma_combos_are(ps, rows_of(ts));
    let i = choose|i: int| 0 <= i < c.len() && c[i] == ps;
    assert(Seq::<SVal>::empty() + glue(ps) =~= glue(ps));
    i
}

proof fn lemma_all_up(ts: Seq<STable>)
    requires
        tables_ok(ts),
    ensures
        up_by(lead_cols(schemas_of(ts), 0), all_rows(ts)),
{
    let ss = schemas_of(ts);
    let s = all_rows(ts);
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(at_cols(lead_cols(ss, 0), #[trigger] s[i]), at_cols(lead_cols(ss, 0), #[trigger] s[j])) by {
        let ps = lemma_joined(ts, i);
        let qs = lemma_joined(ts, j);
        assert(glue(ps).skip(0) =~= glue(ps));
        assert(glue(qs).skip(0) =~= glue(qs));
        lemma_lead_cols(ss, ps, 0, glue(ps));
        lemma_lead_cols(ss, qs, 0, glue(qs));
        lemma_combos_up(ts, i, j);
    }
}

proof fn lemma_perm_tables(ts: Seq<STable>, o: Seq<int>)
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
    ensures
        tables_ok(perm(ts, o)),
        schemas_of(perm(ts, o)) == perm(schemas_of(ts), o),
        rows_of(perm(ts, o)) == perm(rows_of(ts), o),
        width(perm(schemas_of(ts), o)) == width(schemas_of(ts)),
{
    let tp = perm(ts, o);
    assert(schemas_of(tp) =~= perm(schemas_of(ts), o));
    assert(rows_of(tp) =~= perm(rows_of(ts), o));
    lemma_perm_width(schemas_of(ts), o);
    assert forall|i: int| 0 <= i < tp.len() implies sorted_rows((#[trigger] tp[i]).schema, tp[i].rows) by {
        assert(tp[i] == ts[o[i]]);
    }
    assert forall|i: int, j: int| 0 <= i < tp.len() && 0 <= j < schemas_of(tp)[i].pk.len() implies #[trigger] schemas_of(tp)[i].pk[j]
        < schemas_of(tp)[i].cols.len() by {
        assert(schemas_of(tp)[i] == schemas_of(ts)[o[i]]);
        assert(schemas_of(ts)[o[i]].pk[j] < schemas_of(ts)[o[i]].cols.len());
    }
    assert forall|i: int, j: int| 0 <= i < tp.len() && 0 <= j < tp[i].rows.len() implies (#[trigger] tp[i].rows[j]).len() == tp[i].schema.cols.len() by {
        assert(tp[i] == ts[o[i]]);
        assert(ts[o[i]].rows[j].len() == ts[o[i]].schema.cols.len());
    }
}

/// A joined row of the tables in the other order is one of them as written, turned.
proof fn lemma_back(ts: Seq<STable>, o: Seq<int>, i: int) -> (r: (Seq<SRow>, int))
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
        0 <= i < all_rows(perm(ts, o)).len(),
    ensures
        fits(r.0, schemas_of(ts)),
        all_rows(perm(ts, o))[i] == glue(perm(r.0, o)),
        0 <= r.1 < all_rows(ts).len(),
        all_rows(ts)[r.1] == glue(r.0),
{
    lemma_perm_tables(ts, o);
    let qs = lemma_joined(perm(ts, o), i);
    let ps = Seq::new(ts.len(), |t: int| qs[choose|k: int| 0 <= k < o.len() && #[trigger] o[k] == t]);
    assert forall|t: int| 0 <= t < ps.len() implies rows_of(ts)[t].contains(#[trigger] ps[t]) by {
        lemma_order_all(o, ts.len(), t);
        let k = choose|k: int| 0 <= k < o.len() && #[trigger] o[k] == t;
        assert(rows_of(perm(ts, o))[k].contains(qs[k]));
    }
    assert(perm(ps, o) =~= qs) by {
        assert forall|k: int| 0 <= k < o.len() implies perm(ps, o)[k] == qs[k] by {
            let h = choose|h: int| 0 <= h < o.len() && #[trigger] o[h] == o[k];
            assert(h == k);
        }
    }
    lemma_picks_fit(ts, ps);
    (ps, lemma_joined_has(ts, ps))
}

proof fn lemma_forth(ts: Seq<STable>, o: Seq<int>, i: int) -> (r: (Seq<SRow>, int))
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
        0 <= i < all_rows(ts).len(),
    ensures
        fits(r.0, schemas_of(ts)),
        all_rows(ts)[i] == glue(r.0),
        0 <= r.1 < all_rows(perm(ts, o)).len(),
        all_rows(perm(ts, o))[r.1] == glue(perm(r.0, o)),
{
    lemma_perm_tables(ts, o);
    let ps = lemma_joined(ts, i);
    let qs = perm(ps, o);
    assert forall|k: int| 0 <= k < qs.len() implies rows_of(perm(ts, o))[k].contains(#[trigger] qs[k]) by {
        assert(rows_of(ts)[o[k]].contains(ps[o[k]]));
    }
    (ps, lemma_joined_has(perm(ts, o), qs))
}

/// A row in the other order, as written: what `turned_stage` keeps of it.
pub open spec fn as_kept(ss: Seq<SSchema>, o: Seq<int>, v: SRow) -> SRow {
    kept_cols(ss).map_values(|c: usize| v[places(ss, o)[c as int] as int])
}

proof fn lemma_as_kept(pred: SRExpr, ss: Seq<SSchema>, o: Seq<int>, ps: Seq<SRow>)
    requires
        fits(ps, ss),
        is_order(o, ss.len()),
        pks_in(ss),
        width(ss) <= usize::MAX,
        width(perm(ss, o)) == width(ss),
    ensures
        as_kept(ss, o, glue(perm(ps, o))) == keyed(ss, glue(ps)),
{
    let (at, v, w) = (places(ss, o), glue(perm(ps, o)), glue(ps));
    lemma_turned(ps, ss, o);
    lemma_glue_len(ps, ss);
    assert(w.skip(0) =~= w);
    lemma_lead_cols(ss, ps, 0, w);
    assert forall|i: int| 0 <= i < kept_cols(ss).len() implies as_kept(ss, o, v)[i] == keyed(ss, w)[i] by {
        let c = kept_cols(ss)[i];
        if i < lead_cols(ss, 0).len() {
            assert(lead_cols(ss, 0)[i] < width(ss));
        }
        assert(v[at[c as int] as int] == w[c as int]);
    }
    assert(as_kept(ss, o, v) =~= keyed(ss, w));
}

/// Of rows that differ in the other order, the stage keeps rows that differ.
#[verifier::spinoff_prover]
proof fn lemma_kept_once(pred: SRExpr, ts: Seq<STable>, o: Seq<int>, pb: Seq<SRow>)
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
        pb == passed(turned_stage(pred, schemas_of(ts), o).pred, all_rows(perm(ts, o))),
        pb.no_duplicates(),
    ensures
        pb.map_values(|v: SRow| as_kept(schemas_of(ts), o, v)).no_duplicates(),
{
    hide(passed);
    hide(turned_stage);
    hide(as_kept);
    let ss = schemas_of(ts);
    let b = all_rows(perm(ts, o));
    let q = turned_stage(pred, ss, o);
    let rs = pb.map_values(|v: SRow| as_kept(ss, o, v));
    lemma_perm_tables(ts, o);
    assert forall|i: int, j: int| 0 <= i < rs.len() && 0 <= j < rs.len() && i != j implies rs[i] != rs[j] by {
        let x = lemma_passed_from(q.pred, b, i);
        let y = lemma_passed_from(q.pred, b, j);
        let (ps, _) = lemma_back(ts, o, x);
        let (qs, _) = lemma_back(ts, o, y);
        lemma_as_kept(pred, ss, o, ps);
        lemma_as_kept(pred, ss, o, qs);
        if rs[i] == rs[j] {
            let n = lead_cols(ss, 0).len() as int;
            assert(keyed(ss, glue(ps)).skip(n) =~= glue(ps));
            assert(keyed(ss, glue(qs)).skip(n) =~= glue(qs));
            lemma_glue_same(ps, qs, ss);
            assert(pb[i] == pb[j]);
        }
    }
}

/// The rows that pass are the same in both orders.
#[verifier::spinoff_prover]
proof fn lemma_kept_same(pred: SRExpr, ts: Seq<STable>, o: Seq<int>)
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
    ensures
        ({
            let ss = schemas_of(ts);
            let rs = passed(turned_stage(pred, ss, o).pred, all_rows(perm(ts, o))).map_values(|v: SRow| as_kept(ss, o, v));
            let all = passed(pred, all_rows(ts)).map_values(|w: SRow| keyed(ss, w));
            forall|x: SRow| #[trigger] rs.contains(x) <==> all.contains(x)
        }),
{
    hide(passed);
    hide(turned_stage);
    hide(as_kept);
    hide(keyed);
    let ss = schemas_of(ts);
    let (a, b) = (all_rows(ts), all_rows(perm(ts, o)));
    let q = turned_stage(pred, ss, o);
    let pb = passed(q.pred, b);
    let pa = passed(pred, a);
    let rs = pb.map_values(|v: SRow| as_kept(ss, o, v));
    let all = pa.map_values(|w: SRow| keyed(ss, w));
    lemma_perm_tables(ts, o);
    assert forall|x: SRow| #[trigger] rs.contains(x) <==> all.contains(x) by {
        if rs.contains(x) {
            let i = choose|i: int| 0 <= i < rs.len() && rs[i] == x;
            let k = lemma_passed_from(q.pred, b, i);
            let (ps, l) = lemma_back(ts, o, k);
            lemma_as_kept(pred, ss, o, ps);
            lemma_turned_stage(pred, ss, o, ps);
            lemma_passed_has(pred, a, l);
            let h = choose|h: int| 0 <= h < pa.len() && pa[h] == a[l];
            assert(all[h] == x);
        }
        if all.contains(x) {
            let h = choose|h: int| 0 <= h < all.len() && all[h] == x;
            let l = lemma_passed_from(pred, a, h);
            let (ps, k) = lemma_forth(ts, o, l);
            lemma_as_kept(pred, ss, o, ps);
            lemma_turned_stage(pred, ss, o, ps);
            lemma_passed_has(q.pred, b, k);
            let i = choose|i: int| 0 <= i < pb.len() && pb[i] == b[k];
            assert(rs[i] == x);
        }
    }
}

/// If the stage in the other order fails on no row, the rows it gives, sorted by the first columns, are the rows as written that pass,
/// each behind its keys.
pub proof fn lemma_reordered(pred: SRExpr, ts: Seq<STable>, o: Seq<int>, rs: Seq<SRow>, d: Seq<bool>)
    requires
        tables_ok(ts),
        is_order(o, ts.len()),
        collect(turned_stage(pred, schemas_of(ts), o), all_rows(perm(ts, o))) == Ok::<Seq<SRow>, SqlErr>(rs),
        d.len() == lead_cols(schemas_of(ts), 0).len(),
        forall|i: int| 0 <= i < d.len() ==> !#[trigger] d[i],
    ensures
        all_tell(pred, all_rows(ts)),
        sort(rs, d) == passed(pred, all_rows(ts)).map_values(|w: SRow| keyed(schemas_of(ts), w)),
{
    let ss = schemas_of(ts);
    let tp = perm(ts, o);
    let (a, b) = (all_rows(ts), all_rows(tp));
    let q = turned_stage(pred, ss, o);
    let g = |v: SRow| as_kept(ss, o, v);
    lemma_perm_tables(ts, o);
    assert forall|i: int| 0 <= i < b.len() implies eval_all(q.out, #[trigger] b[i]) == Ok::<SRow, SqlErr>(g(b[i])) by {
        let (ps, _) = lemma_back(ts, o, i);
        lemma_turned_stage(pred, ss, o, ps);
        lemma_as_kept(pred, ss, o, ps);
    }
    lemma_collected(q, Seq::empty(), b, g);
    let pb = passed(q.pred, b);
    let pa = passed(pred, a);
    assert(rs =~= pb.map_values(g));
    assert forall|i: int| 0 <= i < a.len() implies holds(pred, #[trigger] a[i]) is Ok by {
        let (ps, k) = lemma_forth(ts, o, i);
        lemma_turned_stage(pred, ss, o, ps);
        assert(holds(q.pred, b[k]) is Ok);
    }
    lemma_all_up(ts);
    lemma_passed_up(pred, lead_cols(ss, 0), a);
    lemma_all_up(tp);
    lemma_passed_up(q.pred, lead_cols(schemas_of(tp), 0), b);
    lemma_up_once(lead_cols(schemas_of(tp), 0), pb);
    let all = pa.map_values(|w: SRow| keyed(ss, w));
    lemma_kept_once(pred, ts, o, pb);
    lemma_kept_same(pred, ts, o);
    lemma_sorted_back(ss, rs, pa, d);
}

/// The condition gives as many paths in the other order.
pub proof fn lemma_renum_ways(e: SRExpr, at: Seq<usize>)
    ensures
        crate::ways::most_ways(renum(e, at)) == crate::ways::most_ways(e),
    decreases e,
{
    lemma_renum_choices(e, at);
    if let RExpr::Bin(BinOp::And, a, b) = e {
        lemma_renum_ways(*a, at);
        lemma_renum_ways(*b, at);
    }
}

proof fn lemma_renum_choices(e: SRExpr, at: Seq<usize>)
    ensures
        crate::ways::choices(renum(e, at)).len() == crate::ways::choices(e).len(),
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::Or, a, b) => {
            lemma_renum_choices(*a, at);
            lemma_renum_choices(*b, at);
        },
        RExpr::Among(x, _) => {
            assert(renum(*x, at) is Col <==> *x is Col);
        },
        _ => {},
    }
}

} // verus!
