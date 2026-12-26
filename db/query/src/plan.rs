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
    forall|full: SRow| #[trigger] ext(row, full) ==> holds(pred, full) == Ok::<bool, SqlErr>(false)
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
    assert forall|full: SRow| #[trigger] ext(row + r, full) implies holds(pred, full) == Ok::<bool, SqlErr>(false) by {
        lemma_ext_add(row, r, full);
    }
}

pub proof fn lemma_cross_killed(q: SStage, acc: Acc, row: SRow, tabs: Seq<Seq<SRow>>)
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

pub fn cols_below_exec(e: &XExpr, n: usize) -> (r: bool)
    ensures
        r == cols_below(rv(*e), n as int),
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => *i < n,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => cols_below_exec(x, n),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => cols_below_exec(l, n) && cols_below_exec(r, n),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => cols_below_exec(c, n) && cols_below_exec(l, n) && cols_below_exec(r, n),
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
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => {
            lemma_eval_ext(*x, row, full);
        },
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => {
            lemma_eval_ext(*c, row, full);
            lemma_eval_ext(*l, row, full);
            lemma_eval_ext(*r, row, full);
        },
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => {
            lemma_eval_ext(*l, row, full);
            lemma_eval_ext(*r, row, full);
        },
    }
}

/// `v` bounds column `c`: `pred` does not hold on any row whose column `c` is on the wrong side of `v`, which is below it, or
/// above it when `upper`.
pub open spec fn bounds(pred: SRExpr, row: SRow, c: int, t: Ty, upper: bool, v: SVal) -> bool {
    forall|full: SRow|
        #![trigger ext(row, full)]
        ext(row, full) && c < full.len() && of_ty(full[c], t) && val_cmp(v, full[c]) == wrong(upper) ==> holds(pred, full)
            == Ok::<bool, SqlErr>(false)
}

/// A value that a column of type `t` can have.
pub open spec fn of_ty(v: SVal, t: Ty) -> bool {
    v is Null || ty_of(v) == Some(t)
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
        r == (rv(*e) == RExpr::<Seq<u8>, Seq<SVal>>::Col(c)),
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

// ---- the choice, as a function: what a statement costs is said of the plan (`cost.rs`) ----

/// The value of `e`, when the tables before suffice for it and it has type `t` or is NULL.
pub open spec fn value_of(e: SRExpr, row: SRow, t: Ty) -> Option<SVal> {
    match eval(e, row) {
        Ok(v) => if cols_below(e, row.len() as int) && of_ty(v, t) {
            Some(v)
        } else {
            None
        },
        Err(_) => None,
    }
}

pub open spec fn compares(o: BinOp) -> bool {
    o is Eq || o is Ne || o is Lt || o is Le || o is Gt || o is Ge
}

/// The bound that `l o r` puts on column `c`. Compared with NULL nothing is true, so what is left is nothing: no more than NULL, and not NULL.
pub open spec fn bound_by(o: BinOp, l: SRExpr, r: SRExpr, row: SRow, c: usize, t: Ty, upper: bool) -> Option<SVal> {
    let left = l == RExpr::<Seq<u8>, Seq<SVal>>::Col(c);
    if !compares(o) || (!left && r != RExpr::<Seq<u8>, Seq<SVal>>::Col(c)) {
        None
    } else {
        match value_of(if left { r } else { l }, row, t) {
            None => None,
            Some(v) => if v is Null {
                Some(if upper { Val::Null } else { least() })
            } else if op_bounds(o, if left { upper } else { !upper }) {
                Some(v)
            } else if !upper {
                Some(least())
            } else {
                None
            },
        }
    }
}

/// The tighter of two bounds.
pub open spec fn tighter(x: Option<SVal>, y: Option<SVal>, upper: bool) -> Option<SVal> {
    match (x, y) {
        (Some(a), Some(b)) => if val_cmp(a, b) == (if upper { Ordering::Greater } else { Ordering::Less }) {
            y
        } else {
            x
        },
        (None, _) => y,
        _ => x,
    }
}

/// The tightest bound that a conjunct of `pred` puts on column `c`: a comparison of the column with something known, or whether it
/// is NULL.
pub open spec fn bound_of(pred: SRExpr, row: SRow, c: usize, t: Ty, upper: bool) -> Option<SVal>
    decreases pred,
{
    match pred {
        RExpr::Bin(BinOp::And, a, b) => tighter(bound_of(*a, row, c, t, upper), bound_of(*b, row, c, t, upper), upper),
        RExpr::Bin(o, l, r) => bound_by(o, *l, *r, row, c, t, upper),
        RExpr::IsNull(e) => if *e == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) {
            Some(Val::Null)
        } else {
            None
        },
        RExpr::Not(x) => if !upper && *x == RExpr::<Seq<u8>, Seq<SVal>>::IsNull(Box::new(RExpr::Col(c))) {
            Some(least())
        } else {
            None
        },
        _ => None,
    }
}

/// The bounds on the columns `cs`, up to the first that has none.
pub open spec fn bounds_of(pred: SRExpr, row: SRow, sc: SSchema, cs: Seq<usize>, upper: bool) -> SRow
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let b = bounds_of(pred, row, sc, cs.drop_last(), upper);
        let p = row.len() + cs.last();
        if b.len() < cs.len() - 1 || p > usize::MAX {
            b
        } else {
            match bound_of(pred, row, p as usize, sc.cols[cs.last() as int].ty, upper) {
                None => b,
                Some(v) => b.push(v),
            }
        }
    }
}

/// How many leading columns are fixed to one value.
pub open spec fn fixed(lo: SRow, hi: SRow) -> nat
    decreases lo.len(),
{
    if lo.len() == 0 || hi.len() == 0 || val_cmp(lo[0], hi[0]) != Ordering::Equal {
        0
    } else {
        1 + fixed(lo.skip(1), hi.skip(1))
    }
}

/// How to read a table: by the primary key (`ix` is `None`) or by an index, and from where to where.
pub ghost struct SPath {
    pub ix: Option<int>,
    pub lo: SRow,
    pub hi: SRow,
}

/// Twice the number of leading columns fixed to one value, and one more for a range on the next.
pub open spec fn score_of(p: SPath) -> nat {
    let i = fixed(p.lo, p.hi);
    2 * i + if i < p.hi.len() || (i < p.lo.len() && p.lo[i as int] != least() && !(p.lo[i as int] is Null)) {
        1nat
    } else {
        0
    }
}

pub open spec fn path_by(pred: SRExpr, row: SRow, sc: SSchema, ix: Option<int>) -> SPath {
    let cs = match ix {
        None => sc.pk,
        Some(j) => sc.idx[j].cols,
    };
    SPath { ix, lo: bounds_of(pred, row, sc, cs, false), hi: bounds_of(pred, row, sc, cs, true) }
}

/// The best of the primary key and the first `j` indexes.
pub open spec fn best_path(pred: SRExpr, row: SRow, sc: SSchema, j: nat) -> SPath
    decreases j,
{
    if j == 0 {
        path_by(pred, row, sc, None)
    } else {
        let p = best_path(pred, row, sc, (j - 1) as nat);
        let x = path_by(pred, row, sc, Some(j - 1));
        if score_of(x) > score_of(p) {
            x
        } else {
            p
        }
    }
}

/// The one path for the table `sc`, for the rows `row` of the tables before it: the path with the best score, the primary key if
/// it is as good or fixed whole, then the oldest index.
pub open spec fn one_path(pred: SRExpr, row: SRow, sc: SSchema) -> SPath {
    let p = path_by(pred, row, sc, None);
    if fixed(p.lo, p.hi) >= sc.pk.len() {
        p
    } else {
        best_path(pred, row, sc, sc.idx.len())
    }
}

// ---- its code ----

pub open spec fn optv(v: Option<Value>) -> Option<SVal> {
    match v {
        Some(v) => Some(v@),
        None => None,
    }
}

/// `value_of`
fn known_value(e: &XExpr, row: &Row, t: Ty) -> (r: Option<Value>)
    ensures
        optv(r) == value_of(rv(*e), vals(row@), t),
        r matches Some(v) ==> of_ty(v@, t) && forall|full: SRow| #[trigger]
            ext(vals(row@), full) ==> eval(rv(*e), full) == Ok::<SVal, SqlErr>(v@),
{
    if !cols_below_exec(e, row.len()) {
        return None;
    }
    match eval_exec(e, row) {
        Ok(v) => {
            match ty_of_exec(&v) {
                Some(u) if u != t => None,
                _ => {
                    proof {
                        assert forall|full: SRow| #[trigger] ext(vals(row@), full) implies eval(rv(*e), full) == Ok::<SVal, SqlErr>(v@) by {
                            lemma_eval_ext(rv(*e), vals(row@), full);
                        }
                    }
                    Some(v)
                },
            }
        },
        Err(_) => None,
    }
}

/// The least value but NULL: as a lower bound it leaves out the NULLs.
pub open spec fn least() -> SVal {
    Val::Bool(false)
}

proof fn lemma_cmp_bounds(o: BinOp, l: SRExpr, r: SRExpr, row: SRow, c: usize, t: Ty, upper: bool, v: SVal, left: bool)
    requires
        of_ty(v, t),
        compares(o),
        (if left { l } else { r }) == RExpr::<Seq<u8>, Seq<SVal>>::Col(c),
        forall|full: SRow| #[trigger] ext(row, full) ==> eval(if left { r } else { l }, full) == Ok::<SVal, SqlErr>(v),
    ensures
        op_bounds(o, if left { upper } else { !upper }) ==> bounds(
            RExpr::Bin(o, Box::new(l), Box::new(r)),
            row,
            c as int,
            t,
            upper,
            v,
        ),
        !upper ==> bounds(RExpr::Bin(o, Box::new(l), Box::new(r)), row, c as int, t, upper, least()),
        v is Null ==> bounds(RExpr::Bin(o, Box::new(l), Box::new(r)), row, c as int, t, upper, Val::Null),
{
    let pred = RExpr::Bin(o, Box::new(l), Box::new(r));
    assert forall|full: SRow| #![trigger ext(row, full)]
        ext(row, full) && c < full.len() && of_ty(full[c as int], t) && (v is Null || full[c as int] is Null || (op_bounds(
            o,
            if left { upper } else { !upper },
        ) && val_cmp(v, full[c as int]) == wrong(upper))) implies holds(pred, full) == Ok::<bool, SqlErr>(false) by {
        let x = full[c as int];
        lemma_val_flip(v, x);
        assert(eval(RExpr::<Seq<u8>, Seq<SVal>>::Col(c), full) == Ok::<SVal, SqlErr>(x));
        let (a, b) = if left { (x, v) } else { (v, x) };
        assert(eval(l, full) == Ok::<SVal, SqlErr>(a));
        assert(eval(r, full) == Ok::<SVal, SqlErr>(b));
        assert(eval(pred, full) == strict_op(o, a, b));
    }
    if !upper {
        assert(bounds(pred, row, c as int, t, upper, least()));
    }
}

fn is_cmp(o: BinOp) -> (r: bool)
    ensures
        r == compares(o),
{
    matches!(o, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

/// `bound_by`
fn cmp_bound(o: BinOp, l: &XExpr, r: &XExpr, row: &Row, c: usize, t: Ty, upper: bool) -> (b: Option<Value>)
    ensures
        optv(b) == bound_by(o, rv(*l), rv(*r), vals(row@), c, t, upper),
        b matches Some(v) ==> bounds(RExpr::Bin(o, Box::new(rv(*l)), Box::new(rv(*r))), vals(row@), c as int, t, upper, v@),
{
    if !is_cmp(o) {
        return None;
    }
    let left = is_col(l, c);
    if !left && !is_col(r, c) {
        return None;
    }
    match known_value(if left { r } else { l }, row, t) {
        None => None,
        Some(v) => {
            proof {
                lemma_cmp_bounds(o, rv(*l), rv(*r), vals(row@), c, t, upper, v@, left);
            }
            if matches!(v, Val::Null) {
                Some(if upper { Val::Null } else { Val::Bool(false) })
            } else if op_bounds_exec(o, if left { upper } else { !upper }) {
                Some(v)
            } else if !upper {
                Some(Val::Bool(false))
            } else {
                None
            }
        },
    }
}

proof fn lemma_is_null(c: usize, full: SRow)
    requires
        c < full.len(),
    ensures
        eval(RExpr::IsNull(Box::new(RExpr::Col(c))), full) == Ok::<SVal, SqlErr>(Val::Bool(full[c as int] is Null)),
        eval(RExpr::Not(Box::new(RExpr::IsNull(Box::new(RExpr::Col(c))))), full) == Ok::<SVal, SqlErr>(Val::Bool(!(full[c as int] is Null))),
{
    let e = RExpr::<Seq<u8>, Seq<SVal>>::Col(c);
    assert(eval(e, full) == Ok::<SVal, SqlErr>(full[c as int]));
    assert(eval(RExpr::IsNull(Box::new(e)), full) == Ok::<SVal, SqlErr>(Val::Bool(full[c as int] is Null)));
}

/// `c IS NULL` holds on NULLs only.
proof fn lemma_null_bounds(row: SRow, c: usize, t: Ty, upper: bool)
    ensures
        bounds(RExpr::IsNull(Box::new(RExpr::Col(c))), row, c as int, t, upper, Val::Null),
        bounds(RExpr::Not(Box::new(RExpr::IsNull(Box::new(RExpr::Col(c))))), row, c as int, t, false, least()),
{
    hide(eval);
    let n = RExpr::IsNull(Box::new(RExpr::<Seq<u8>, Seq<SVal>>::Col(c)));
    let m = RExpr::Not(Box::new(n));
    assert forall|full: SRow| #![trigger ext(row, full)] ext(row, full) && c < full.len() implies eval(n, full) == Ok::<SVal, SqlErr>(
        Val::Bool(full[c as int] is Null),
    ) && eval(m, full) == Ok::<SVal, SqlErr>(Val::Bool(!(full[c as int] is Null))) by {
        lemma_is_null(c, full);
    }
}

/// A bound of a conjunct is one of the condition.
proof fn lemma_and_bounds(a: SRExpr, b: SRExpr, row: SRow, c: int, t: Ty, upper: bool, v: SVal)
    ensures
        bounds(a, row, c, t, upper, v) || bounds(b, row, c, t, upper, v) ==> bounds(
            RExpr::Bin(BinOp::And, Box::new(a), Box::new(b)),
            row,
            c,
            t,
            upper,
            v,
        ),
{
}

/// `tighter`
fn tighter_exec(x: Option<Value>, y: Option<Value>, Ghost(a): Ghost<SRExpr>, Ghost(b): Ghost<SRExpr>, row: &Row, c: usize, t: Ty, upper: bool) -> (r:
    Option<Value>)
    requires
        x matches Some(v) ==> bounds(a, vals(row@), c as int, t, upper, v@),
        y matches Some(v) ==> bounds(b, vals(row@), c as int, t, upper, v@),
    ensures
        optv(r) == tighter(optv(x), optv(y), upper),
        r matches Some(v) ==> bounds(narrowed(a, b), vals(row@), c as int, t, upper, v@),
{
    match (x, y) {
        (Some(x), Some(y)) => {
            let o = val_cmp_exec(&x, &y);
            proof {
                lemma_and_bounds(a, b, vals(row@), c as int, t, upper, x@);
                lemma_and_bounds(a, b, vals(row@), c as int, t, upper, y@);
            }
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
        (Some(x), None) => {
            proof {
                lemma_and_bounds(a, b, vals(row@), c as int, t, upper, x@);
            }
            Some(x)
        },
        (None, Some(y)) => {
            proof {
                lemma_and_bounds(a, b, vals(row@), c as int, t, upper, y@);
            }
            Some(y)
        },
        (None, None) => None,
    }
}

/// `bound_of`
fn find_bound(pred: &XExpr, row: &Row, c: usize, t: Ty, upper: bool) -> (r: Option<Value>)
    ensures
        optv(r) == bound_of(rv(*pred), vals(row@), c, t, upper),
        r matches Some(v) ==> bounds(rv(*pred), vals(row@), c as int, t, upper, v@),
    decreases pred,
{
    match pred {
        RExpr::Bin(BinOp::And, a, b) => {
            let x = find_bound(a, row, c, t, upper);
            let y = find_bound(b, row, c, t, upper);
            tighter_exec(x, y, Ghost(rv(**a)), Ghost(rv(**b)), row, c, t, upper)
        },
        RExpr::Bin(o, l, r) => cmp_bound(*o, l, r, row, c, t, upper),
        RExpr::IsNull(e) => if is_col(e, c) {
            proof {
                lemma_null_bounds(vals(row@), c, t, upper);
                assert(rv(*pred) == RExpr::IsNull(Box::new(RExpr::<Seq<u8>, Seq<SVal>>::Col(c))));
            }
            Some(Val::Null)
        } else {
            None
        },
        RExpr::Not(x) => match &**x {
            RExpr::IsNull(e) => if !upper && is_col(e, c) {
                proof {
                    lemma_null_bounds(vals(row@), c, t, upper);
                    assert(rv(**x) == RExpr::IsNull(Box::new(RExpr::<Seq<u8>, Seq<SVal>>::Col(c))));
                    assert(rv(*pred) == RExpr::Not(Box::new(rv(**x))));
                }
                Some(Val::Bool(false))
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// A condition, and perhaps one more in front of it: `narrowed`, without a copy of the condition.
#[derive(Clone, Copy)]
pub struct Cond<'a> {
    pub more: Option<&'a XExpr<'a>>,
    pub pred: &'a XExpr<'a>,
}

pub open spec fn narrowed(d: SRExpr, pred: SRExpr) -> SRExpr {
    RExpr::Bin(BinOp::And, Box::new(d), Box::new(pred))
}

impl<'a> View for Cond<'a> {
    type V = SRExpr;

    open spec fn view(&self) -> SRExpr {
        match self.more {
            None => rv(*self.pred),
            Some(d) => narrowed(rv(*d), rv(*self.pred)),
        }
    }
}

/// `bound_of`
fn cond_bound(q: Cond, row: &Row, c: usize, t: Ty, upper: bool) -> (r: Option<Value>)
    ensures
        optv(r) == bound_of(q@, vals(row@), c, t, upper),
        r matches Some(v) ==> bounds(q@, vals(row@), c as int, t, upper, v@),
{
    match q.more {
        None => find_bound(q.pred, row, c, t, upper),
        Some(d) => {
            let x = find_bound(d, row, c, t, upper);
            let y = find_bound(q.pred, row, c, t, upper);
            tighter_exec(x, y, Ghost(rv(*d)), Ghost(rv(*q.pred)), row, c, t, upper)
        },
    }
}

/// `cs` are columns of the table.
pub open spec fn cols_in(sc: SSchema, cs: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < sc.cols.len()
}

/// Bounds on the first of the columns `cs`.
pub open spec fn key_bounds(pred: SRExpr, row: SRow, sc: SSchema, cs: Seq<usize>, upper: bool, b: SRow) -> bool {
    &&& b.len() <= cs.len()
    &&& forall|j: int| 0 <= j < b.len() ==> bounds(pred, row, row.len() + cs[j], sc.cols[cs[j] as int].ty, upper, #[trigger] b[j])
}

proof fn lemma_bounds_stop(pred: SRExpr, row: SRow, sc: SSchema, cs: Seq<usize>, upper: bool, i: int)
    requires
        0 <= i <= cs.len(),
        bounds_of(pred, row, sc, cs.take(i), upper).len() < i,
    ensures
        bounds_of(pred, row, sc, cs, upper) == bounds_of(pred, row, sc, cs.take(i), upper),
    decreases cs.len() - i,
{
    if i == cs.len() {
        assert(cs.take(i) =~= cs);
    } else {
        let t = cs.take(i + 1);
        assert(t.drop_last() =~= cs.take(i));
        lemma_bounds_stop(pred, row, sc, cs, upper, i + 1);
    }
}

/// `bounds_of`
pub fn find_bounds(q: Cond, row: &Row, sc: &Schema, cs: &Vec<usize>, upper: bool) -> (r: Vec<Value>)
    requires
        cols_in(sc@, cs@),
    ensures
        key_bounds(q@, vals(row@), sc@, cs@, upper, vals(r@)),
        r@.len() <= cs@.len(),
        vals(r@) == bounds_of(q@, vals(row@), sc@, cs@, upper),
{
    let mut out: Vec<Value> = Vec::new();
    assert(vals(out@) =~= Seq::empty());
    assert(cs@.take(0) =~= Seq::empty());
    assert(cs@.take(cs@.len() as int) =~= cs@);
    while out.len() < cs.len()
        invariant
            cs@.take(cs@.len() as int) == cs@,
            vals(out@) == bounds_of(q@, vals(row@), sc@, cs@.take(out@.len() as int), upper),
            cols_in(sc@, cs@),
            out@.len() <= cs@.len(),
            key_bounds(q@, vals(row@), sc@, cs@, upper, vals(out@)),
        ensures
            vals(out@) == bounds_of(q@, vals(row@), sc@, cs@, upper),
        decreases cs@.len() - out@.len(),
    {
        let j = out.len();
        let p = cs[j];
        assert(cs@[j as int] < sc@.cols.len());
        assert(sc@.cols[p as int] == sc.cols@[p as int]@);
        proof {
            let t = cs@.take(j + 1);
            assert(t.drop_last() =~= cs@.take(j as int));
            assert(t.last() == p);
            if bounds_of(q@, vals(row@), sc@, t, upper).len() < j + 1 {
                lemma_bounds_stop(q@, vals(row@), sc@, cs@, upper, j + 1);
            }
        }
        if row.len() > usize::MAX - p {
            break;
        }
        match cond_bound(q, row, row.len() + p, sc.cols[p].ty, upper) {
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

/// `score_of`, and `fixed`
fn score(lo: &Vec<Value>, hi: &Vec<Value>) -> (r: (usize, usize))
    requires
        lo@.len() <= MAX_COLS,
        hi@.len() <= MAX_COLS,
    ensures
        r.0 == score_of(SPath { ix: None, lo: vals(lo@), hi: vals(hi@) }),
        r.1 == fixed(vals(lo@), vals(hi@)),
{
    let ghost (l, h) = (vals(lo@), vals(hi@));
    let mut i: usize = 0;
    assert(l.skip(0) =~= l && h.skip(0) =~= h);
    while i < lo.len() && i < hi.len() && matches!(val_cmp_exec(&lo[i], &hi[i]), Ordering::Equal)
        invariant
            i <= lo@.len() <= MAX_COLS,
            i <= hi@.len() <= MAX_COLS,
            l == vals(lo@),
            h == vals(hi@),
            fixed(l, h) == i + fixed(l.skip(i as int), h.skip(i as int)),
        ensures
            fixed(l.skip(i as int), h.skip(i as int)) == 0,
        decreases lo@.len() - i,
    {
        assert(l.skip(i as int).skip(1) =~= l.skip(i + 1));
        assert(h.skip(i as int).skip(1) =~= h.skip(i + 1));
        i += 1;
    }
    let range = i < hi.len() || (i < lo.len() && !matches!(&lo[i], Val::Bool(false) | Val::Null));
    (2 * i + if range { 1 } else { 0 }, i)
}

/// `SPath`
pub struct Path {
    pub ix: Option<usize>,
    pub lo: Vec<Value>,
    pub hi: Vec<Value>,
}

impl View for Path {
    type V = SPath;

    open spec fn view(&self) -> SPath {
        SPath {
            ix: match self.ix {
                None => None,
                Some(j) => Some(j as int),
            },
            lo: vals(self.lo@),
            hi: vals(self.hi@),
        }
    }
}

pub open spec fn path_cols(p: SPath, sc: SSchema) -> Seq<usize> {
    match p.ix {
        None => sc.pk,
        Some(j) => sc.idx[j].cols,
    }
}

/// The condition is false on every row outside the bounds.
pub open spec fn path_sound(p: SPath, pred: SRExpr, row: SRow, sc: SSchema) -> bool {
    &&& p.ix matches Some(j) ==> 0 <= j < sc.idx.len()
    &&& key_bounds(pred, row, sc, path_cols(p, sc), false, p.lo)
    &&& key_bounds(pred, row, sc, path_cols(p, sc), true, p.hi)
}

/// `one_path`. Whatever it is, `path_sound` holds, so the result is the same: only the cost depends on it.
pub fn choose_path(q: Cond, row: &Row, sc: &Schema) -> (r: Path)
    requires
        schema_wf(sc@),
    ensures
        path_sound(r@, q@, vals(row@), sc@),
        r@ == one_path(q@, vals(row@), sc@),
{
    assert(cols_in(sc@, sc@.pk));
    let lo = find_bounds(q, row, sc, &sc.pk, false);
    let hi = find_bounds(q, row, sc, &sc.pk, true);
    let (mut best, whole) = score(&lo, &hi);
    let mut p = Path { ix: None, lo, hi };
    if whole >= sc.pk.len() {
        return p;
    }
    let mut j = 0;
    while j < sc.idx.len()
        invariant
            j <= sc.idx@.len(),
            schema_wf(sc@),
            path_sound(p@, q@, vals(row@), sc@),
            p@ == best_path(q@, vals(row@), sc@, j as nat),
            best == score_of(p@),
        decreases sc.idx@.len() - j,
    {
        let x = &sc.idx[j];
        assert(sc@.idx[j as int] == x@);
        assert(cols_in(sc@, x.cols@)) by {
            assert forall|k: int| 0 <= k < x.cols@.len() implies #[trigger] x.cols@[k] < sc@.cols.len() by {
                assert(sc@.idx[j as int].cols[k] < sc@.cols.len());
            }
        }
        let lo = find_bounds(q, row, sc, &x.cols, false);
        let hi = find_bounds(q, row, sc, &x.cols, true);
        let (s, _) = score(&lo, &hi);
        if s > best {
            best = s;
            p = Path { ix: Some(j), lo, hi };
        }
        j += 1;
    }
    p
}

/// `score_of`, and `fixed`, of a path found.
pub fn path_score(p: &Path, sc: &Schema) -> (r: (usize, usize))
    requires
        schema_wf(sc@),
        p@.ix matches Some(j) ==> 0 <= j < sc@.idx.len(),
        p@.lo.len() <= path_cols(p@, sc@).len(),
        p@.hi.len() <= path_cols(p@, sc@).len(),
    ensures
        r.0 == score_of(p@),
        r.1 == fixed(p@.lo, p@.hi),
{
    score(&p.lo, &p.hi)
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

/// `k` starts with the columns `cs` of `r`.
pub open spec fn leads(k: SRow, cs: Seq<usize>, r: SRow) -> bool {
    k.len() >= cs.len() && forall|j: int| 0 <= j < cs.len() ==> #[trigger] k[j] == r[cs[j] as int]
}

/// The condition does not hold on a row on the wrong side of the bounds.
pub proof fn lemma_out_of_bounds(pred: SRExpr, row: SRow, sc: SSchema, cs: Seq<usize>, upper: bool, b: SRow, r: SRow, k: SRow)
    requires
        cols_in(sc, cs),
        row_ok(sc, r),
        key_bounds(pred, row, sc, cs, upper, b),
        leads(k, cs, r),
        if upper {
            past(b, k)
        } else {
            row_cmp(b, k) == Ordering::Greater
        },
    ensures
        kills(pred, row + r),
{
    let j = if upper {
        lemma_past_diff(b, k)
    } else {
        lemma_below_diff(b, k)
    };
    let p = cs[j] as int;
    assert(p < sc.cols.len());
    assert(k[j] == r[p]);
    lemma_check_at(sc.cols, r, p);
    assert(bounds(pred, row, row.len() + p, sc.cols[p].ty, upper, b[j]));
    assert forall|full: SRow| #[trigger] ext(row + r, full) implies holds(pred, full) == Ok::<bool, SqlErr>(false) by {
        lemma_ext_add(row, r, full);
        assert(full[row.len() + p] == r[p]);
        assert(ext(row, full));
    }
}

/// Whether the row `r`, whose columns `cs` lead `k`, is past the upper bounds.
pub fn past_exec(b: &Vec<Value>, cs: &Vec<usize>, r: &Row, Ghost(k): Ghost<SRow>) -> (x: bool)
    requires
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
        b@.len() <= cs@.len(),
        leads(k, cs@, vals(r@)),
    ensures
        x == past(vals(b@), k),
{
    let ghost w = vals(b@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    assert(k.skip(0) =~= k);
    while i < b.len()
        invariant
            i <= b@.len(),
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] < r@.len(),
            b@.len() <= cs@.len(),
            w == vals(b@),
            leads(k, cs@, vals(r@)),
            past(w, k) == past(w.skip(i as int), k.skip(i as int)),
        decreases b@.len() - i,
    {
        let c = cs[i];
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(k.skip(i as int).skip(1) =~= k.skip(i + 1));
        assert(w.skip(i as int)[0] == b@[i as int]@);
        assert(k.skip(i as int)[0] == r@[c as int]@);
        match val_cmp_exec(&b[i], &r[c]) {
            Ordering::Less => return true,
            Ordering::Greater => return false,
            Ordering::Equal => {},
        }
        i += 1;
    }
    false
}

} // verus!
