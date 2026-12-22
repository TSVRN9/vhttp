//! Which rows of a table a scan may leave out: bounds on the primary key drawn from the condition, for the rows of the
//! tables before it at hand. Leaving out is sound because the condition is false, not merely unknown, on every row left out.
use crate::ast::*;
use crate::eval::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
use crate::val::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub open spec fn ext(row: SRow, full: SRow) -> bool {
    row.len() <= full.len() && full.take(row.len() as int) == row
}

/// `pred` is false whatever follows `row`.
pub open spec fn kills(pred: SRExpr, row: SRow) -> bool {
    forall|full: SRow| #[trigger] ext(row, full) ==> eval(pred, full) == Ok::<SVal, SqlErr>(Val::Bool(false))
}

proof fn lemma_ext_add(row: SRow, r: SRow, full: SRow)
    requires
        ext(row + r, full),
    ensures
        ext(row, full),
        forall|i: int| 0 <= i < r.len() ==> full[row.len() + i] == r[i],
{
    let a = row + r;
    assert(full.take(row.len() as int) =~= a.take(row.len() as int));
    assert(a.take(row.len() as int) =~= row);
    assert forall|i: int| 0 <= i < r.len() implies full[row.len() + i] == r[i] by {
        assert(full.take(a.len() as int)[row.len() + i] == a[row.len() + i]);
    }
}

pub proof fn lemma_kills_add(pred: SRExpr, row: SRow, r: SRow)
    requires
        kills(pred, row),
    ensures
        kills(pred, row + r),
{
    assert forall|full: SRow| #[trigger] ext(row + r, full) implies eval(pred, full) == Ok::<SVal, SqlErr>(Val::Bool(false)) by {
        lemma_ext_add(row, r, full);
    }
}

proof fn lemma_cross_killed(q: SStage, acc: Acc, row: SRow, tabs: Seq<Seq<SRow>>)
    requires
        kills(q.pred, row),
    ensures
        steps(q, acc, cross(row, tabs)) == acc,
    decreases tabs.len(), 1nat, 0nat,
{
    if tabs.len() == 0 {
        assert(row.take(row.len() as int) =~= row);
        assert(ext(row, row));
        let s = seq![row];
        assert(s.skip(1) =~= Seq::<SRow>::empty());
        reveal_with_fuel(steps, 2);
    } else {
        assert forall|i: int| 0 <= i < tabs[0].len() implies kills(q.pred, row + #[trigger] tabs[0][i]) by {
            lemma_kills_add(q.pred, row, tabs[0][i]);
        }
        lemma_rows_killed(q, acc, row, tabs[0], tabs);
    }
}

/// Rows of the first table that make the condition false add nothing.
pub proof fn lemma_rows_killed(q: SStage, acc: Acc, row: SRow, rs: Seq<SRow>, tabs: Seq<Seq<SRow>>)
    requires
        forall|i: int| 0 <= i < rs.len() ==> kills(q.pred, row + #[trigger] rs[i]),
    ensures
        steps(q, acc, cross_rows(row, rs, tabs)) == acc,
    decreases tabs.len(), 0nat, rs.len(),
{
    if tabs.len() > 0 && rs.len() > 0 {
        assert(kills(q.pred, row + rs[0]));
        lemma_cross_killed(q, acc, row + rs[0], tabs.skip(1));
        assert forall|i: int| 0 <= i < rs.skip(1).len() implies kills(q.pred, row + #[trigger] rs.skip(1)[i]) by {
            assert(rs.skip(1)[i] == rs[i + 1]);
        }
        lemma_rows_killed(q, acc, row, rs.skip(1), tabs);
        lemma_steps_add(q, acc, cross(row + rs[0], tabs.skip(1)), cross_rows(row, rs.skip(1), tabs));
    }
}

/// The same for the first `i` rows.
pub proof fn lemma_skip_killed(q: SStage, acc: Acc, row: SRow, rs: Seq<SRow>, i: int, tabs: Seq<Seq<SRow>>)
    requires
        tabs.len() > 0,
        0 <= i <= rs.len(),
        forall|j: int| 0 <= j < i ==> kills(q.pred, row + #[trigger] rs[j]),
    ensures
        steps(q, acc, cross_rows(row, rs, tabs)) == steps(q, acc, cross_rows(row, rs.skip(i), tabs)),
    decreases i,
{
    if i == 0 {
        assert(rs.skip(0) =~= rs);
    } else {
        assert(kills(q.pred, row + rs[0]));
        lemma_cross_killed(q, acc, row + rs[0], tabs.skip(1));
        lemma_steps_add(q, acc, cross(row + rs[0], tabs.skip(1)), cross_rows(row, rs.skip(1), tabs));
        assert forall|j: int| 0 <= j < i - 1 implies kills(q.pred, row + #[trigger] rs.skip(1)[j]) by {
            assert(rs.skip(1)[j] == rs[j + 1]);
        }
        lemma_skip_killed(q, acc, row, rs.skip(1), i - 1, tabs);
        assert(rs.skip(1).skip(i - 1) =~= rs.skip(i));
    }
}

// ---- bounds ----

/// Every column of `e` is below `n`.
pub open spec fn cols_below(e: SRExpr, n: int) -> bool
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => i < n,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) => cols_below(*x, n),
        RExpr::Bin(_, l, r) => cols_below(*l, n) && cols_below(*r, n),
    }
}

fn cols_below_exec(e: &XExpr, n: usize) -> (r: bool)
    ensures
        r == cols_below(rv(*e), n as int),
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => *i < n,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) => cols_below_exec(x, n),
        RExpr::Bin(_, l, r) => cols_below_exec(l, n) && cols_below_exec(r, n),
    }
}

proof fn lemma_eval_ext(e: SRExpr, row: SRow, full: SRow)
    requires
        cols_below(e, row.len() as int),
        ext(row, full),
    ensures
        eval(e, full) == eval(e, row),
    decreases e,
{
    match e {
        RExpr::Lit(_) => {},
        RExpr::Col(i) => {
            assert(full.take(row.len() as int)[i as int] == row[i as int]);
        },
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) => {
            lemma_eval_ext(*x, row, full);
        },
        RExpr::Bin(_, l, r) => {
            lemma_eval_ext(*l, row, full);
            lemma_eval_ext(*r, row, full);
        },
    }
}

/// `v` bounds column `c`: `pred` is false on every row whose column `c` is on the wrong side of `v`, which is below it, or
/// above it when `upper`.
pub open spec fn bounds(pred: SRExpr, row: SRow, c: int, t: Ty, upper: bool, v: SVal) -> bool {
    forall|full: SRow|
        #![trigger ext(row, full)]
        ext(row, full) && c < full.len() && ty_of(full[c]) == Some(t) && val_cmp(v, full[c]) == wrong(upper) ==> eval(pred, full)
            == Ok::<SVal, SqlErr>(Val::Bool(false))
}

pub open spec fn wrong(upper: bool) -> Ordering {
    if upper {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

fn is_col(e: &XExpr, c: usize) -> (r: bool)
    ensures
        r == (rv(*e) == RExpr::<Seq<u8>>::Col(c)),
{
    match e {
        RExpr::Col(i) => *i == c,
        _ => false,
    }
}

/// `col op v` bounds the column on that side.
pub open spec fn op_bounds(o: BinOp, upper: bool) -> bool {
    match o {
        BinOp::Eq => true,
        BinOp::Lt | BinOp::Le => upper,
        BinOp::Gt | BinOp::Ge => !upper,
        _ => false,
    }
}

fn op_bounds_exec(o: BinOp, upper: bool) -> (r: bool)
    ensures
        r == op_bounds(o, upper),
{
    match o {
        BinOp::Eq => true,
        BinOp::Lt | BinOp::Le => upper,
        BinOp::Gt | BinOp::Ge => !upper,
        _ => false,
    }
}

/// The value of `e`, when the tables before suffice for it and it has type `t`.
fn known_value(e: &XExpr, row: &Row, t: Ty) -> (r: Option<Value>)
    ensures
        r matches Some(v) ==> ty_of(v@) == Some(t) && forall|full: SRow| #[trigger]
            ext(vals(row@), full) ==> eval(rv(*e), full) == Ok::<SVal, SqlErr>(v@),
{
    if !cols_below_exec(e, row.len()) {
        return None;
    }
    match eval_exec(e, row) {
        Ok(v) => {
            match ty_of_exec(&v) {
                Some(u) => if u == t {
                    proof {
                        assert forall|full: SRow| #[trigger] ext(vals(row@), full) implies eval(rv(*e), full) == Ok::<SVal, SqlErr>(v@) by {
                            lemma_eval_ext(rv(*e), vals(row@), full);
                        }
                    }
                    Some(v)
                } else {
                    None
                },
                None => None,
            }
        },
        Err(_) => None,
    }
}

proof fn lemma_cmp_bounds(o: BinOp, l: SRExpr, r: SRExpr, row: SRow, c: usize, t: Ty, upper: bool, v: SVal, left: bool)
    requires
        ty_of(v) == Some(t),
        !(o is And) && !(o is Or) && !is_arith(o),
        (if left { l } else { r }) == RExpr::<Seq<u8>>::Col(c),
        forall|full: SRow| #[trigger] ext(row, full) ==> eval(if left { r } else { l }, full) == Ok::<SVal, SqlErr>(v),
        op_bounds(o, if left { upper } else { !upper }),
    ensures
        bounds(RExpr::Bin(o, Box::new(l), Box::new(r)), row, c as int, t, upper, v),
{
    let pred = RExpr::Bin(o, Box::new(l), Box::new(r));
    assert forall|full: SRow| #![trigger ext(row, full)]
        ext(row, full) && c < full.len() && ty_of(full[c as int]) == Some(t) && val_cmp(v, full[c as int]) == wrong(upper) implies eval(
        pred,
        full,
    ) == Ok::<SVal, SqlErr>(Val::Bool(false)) by {
        let x = full[c as int];
        lemma_val_flip(v, x);
        assert(eval(RExpr::<Seq<u8>>::Col(c), full) == Ok::<SVal, SqlErr>(x));
        let (a, b) = if left { (x, v) } else { (v, x) };
        assert(eval(l, full) == Ok::<SVal, SqlErr>(a));
        assert(eval(r, full) == Ok::<SVal, SqlErr>(b));
        assert(eval(pred, full) == strict_op(o, a, b));
    }
}

/// The best bound that a conjunct of `pred` puts on column `c`.
fn find_bound(pred: &XExpr, row: &Row, c: usize, t: Ty, upper: bool) -> (r: Option<Value>)
    ensures
        r matches Some(v) ==> ty_of(v@) == Some(t) && bounds(rv(*pred), vals(row@), c as int, t, upper, v@),
    decreases pred,
{
    match pred {
        RExpr::Bin(BinOp::And, a, b) => {
            let x = find_bound(a, row, c, t, upper);
            let y = find_bound(b, row, c, t, upper);
            match (x, y) {
                (Some(x), Some(y)) => {
                    let o = val_cmp_exec(&x, &y);
                    if if upper {
                        matches!(o, Ordering::Greater)
                    } else {
                        matches!(o, Ordering::Less)
                    } {
                        Some(y)
                    } else {
                        Some(x)
                    }
                },
                (Some(x), None) => Some(x),
                (None, y) => y,
            }
        },
        RExpr::Bin(o, l, r) => {
            if op_bounds_exec(*o, upper) && is_col(l, c) {
                if let Some(v) = known_value(r, row, t) {
                    proof {
                        lemma_cmp_bounds(*o, rv(**l), rv(**r), vals(row@), c, t, upper, v@, true);
                    }
                    return Some(v);
                }
            }
            if op_bounds_exec(*o, !upper) && is_col(r, c) {
                if let Some(v) = known_value(l, row, t) {
                    proof {
                        lemma_cmp_bounds(*o, rv(**l), rv(**r), vals(row@), c, t, upper, v@, false);
                    }
                    return Some(v);
                }
            }
            None
        },
        _ => None,
    }
}

/// Bounds on the first columns of the primary key.
pub open spec fn key_bounds(pred: SRExpr, row: SRow, sc: SSchema, upper: bool, b: SRow) -> bool {
    &&& b.len() <= sc.pk.len()
    &&& forall|j: int| 0 <= j < b.len() ==> bounds(pred, row, row.len() + sc.pk[j], sc.cols[sc.pk[j] as int].ty, upper, #[trigger] b[j])
}

pub fn find_bounds(pred: &XExpr, row: &Row, sc: &Schema, upper: bool) -> (r: Vec<Value>)
    requires
        schema_wf(sc@),
    ensures
        key_bounds(rv(*pred), vals(row@), sc@, upper, vals(r@)),
        r@.len() <= sc@.pk.len(),
{
    let mut out: Vec<Value> = Vec::new();
    while out.len() < sc.pk.len()
        invariant
            schema_wf(sc@),
            out@.len() <= sc.pk@.len(),
            key_bounds(rv(*pred), vals(row@), sc@, upper, vals(out@)),
        decreases sc.pk@.len() - out@.len(),
    {
        let j = out.len();
        let p = sc.pk[j];
        assert(sc@.pk[j as int] < sc@.cols.len());
        assert(sc@.cols[p as int] == sc.cols@[p as int]@);
        if row.len() > usize::MAX - p {
            break;
        }
        match find_bound(pred, row, row.len() + p, sc.cols[p].ty, upper) {
            None => break,
            Some(v) => {
                let ghost prev = out@;
                out.push(v);
                assert(vals(out@) =~= vals(prev).push(v@));
            },
        }
    }
    out
}

/// `k` is past the upper bounds `b`.
pub open spec fn past(b: SRow, k: SRow) -> bool
    decreases b.len(),
{
    b.len() > 0 && k.len() > 0 && match val_cmp(b[0], k[0]) {
        Ordering::Less => true,
        Ordering::Greater => false,
        Ordering::Equal => past(b.skip(1), k.skip(1)),
    }
}

pub proof fn lemma_past_mono(b: SRow, k: SRow, l: SRow)
    requires
        past(b, k),
        row_lt(k, l),
    ensures
        past(b, l),
    decreases b.len(),
{
    if l.len() > 0 {
        lemma_val_eq(b[0], k[0]);
        lemma_val_eq(k[0], l[0]);
        if val_cmp(b[0], k[0]) == Ordering::Equal {
            if val_cmp(k[0], l[0]) == Ordering::Equal {
                lemma_past_mono(b.skip(1), k.skip(1), l.skip(1));
            }
        } else {
            lemma_val_trans(b[0], k[0], l[0]);
        }
    }
}

proof fn lemma_past_diff(b: SRow, k: SRow) -> (j: int)
    requires
        past(b, k),
    ensures
        0 <= j < b.len(),
        j < k.len(),
        val_cmp(b[j], k[j]) == Ordering::Less,
    decreases b.len(),
{
    if val_cmp(b[0], k[0]) == Ordering::Equal {
        1 + lemma_past_diff(b.skip(1), k.skip(1))
    } else {
        0
    }
}

proof fn lemma_below_diff(b: SRow, k: SRow) -> (j: int)
    requires
        row_cmp(b, k) == Ordering::Greater,
        b.len() <= k.len(),
    ensures
        0 <= j < b.len(),
        val_cmp(b[j], k[j]) == Ordering::Greater,
    decreases b.len(),
{
    if val_cmp(b[0], k[0]) == Ordering::Equal {
        1 + lemma_below_diff(b.skip(1), k.skip(1))
    } else {
        0
    }
}

proof fn lemma_check_at(cols: Seq<SCol>, r: SRow, i: int)
    requires
        check_row(cols, r) is Ok,
        0 <= i < cols.len(),
    ensures
        check_val(cols[i], r[i]) is Ok,
    decreases cols.len(),
{
    if i < cols.len() - 1 {
        lemma_check_at(cols.drop_last(), r, i);
    }
}

/// A row on the wrong side of the bounds makes the condition false.
pub proof fn lemma_out_of_bounds(pred: SRExpr, row: SRow, sc: SSchema, upper: bool, b: SRow, r: SRow)
    requires
        schema_wf(sc),
        row_ok(sc, r),
        key_bounds(pred, row, sc, upper, b),
        if upper {
            past(b, key_of(sc, r))
        } else {
            row_cmp(b, key_of(sc, r)) == Ordering::Greater
        },
    ensures
        kills(pred, row + r),
{
    let k = key_of(sc, r);
    let j = if upper {
        lemma_past_diff(b, k)
    } else {
        lemma_below_diff(b, k)
    };
    let p = sc.pk[j] as int;
    assert(p < sc.cols.len() && sc.cols[p].not_null);
    lemma_check_at(sc.cols, r, p);
    assert(bounds(pred, row, row.len() + p, sc.cols[p].ty, upper, b[j]));
    assert forall|full: SRow| #[trigger] ext(row + r, full) implies eval(pred, full) == Ok::<SVal, SqlErr>(Val::Bool(false)) by {
        lemma_ext_add(row, r, full);
        assert(full[row.len() + p] == r[p]);
        assert(ext(row, full));
    }
}

pub fn past_exec(b: &Vec<Value>, sc: &Schema, r: &Row) -> (x: bool)
    requires
        schema_wf(sc@),
        r@.len() == sc@.cols.len(),
        b@.len() <= sc@.pk.len(),
    ensures
        x == past(vals(b@), key_of(sc@, vals(r@))),
{
    let ghost w = vals(b@);
    let ghost k = key_of(sc@, vals(r@));
    let mut i = 0;
    assert(w.skip(0) =~= w);
    assert(k.skip(0) =~= k);
    while i < b.len()
        invariant
            i <= b@.len(),
            schema_wf(sc@),
            r@.len() == sc@.cols.len(),
            b@.len() <= sc@.pk.len(),
            w == vals(b@),
            k == key_of(sc@, vals(r@)),
            past(w, k) == past(w.skip(i as int), k.skip(i as int)),
        decreases b@.len() - i,
    {
        assert(sc@.pk[i as int] < sc@.cols.len());
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(k.skip(i as int).skip(1) =~= k.skip(i + 1));
        assert(w.skip(i as int)[0] == b@[i as int]@);
        assert(k.skip(i as int)[0] == r@[sc.pk@[i as int] as int]@);
        match val_cmp_exec(&b[i], &r[sc.pk[i]]) {
            Ordering::Less => return true,
            Ordering::Greater => return false,
            Ordering::Equal => {},
        }
        i += 1;
    }
    false
}

} // verus!
