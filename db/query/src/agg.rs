//! GROUP BY and aggregates, proved equal to `sem::group_rows`.
use crate::ast::*;
#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::grammar::of_distinct;
use crate::sem::*;
use crate::sort::*;
use crate::val::*;
use core::cmp::Ordering;
use crate::meter::Room;
use crate::pile::*;
use vstd::prelude::*;

verus! {

proof fn lemma_column_take(rs: Seq<SRow>, n: int, c: int)
    requires
        0 <= n < rs.len(),
    ensures
        column(rs.take(n + 1), c).len() > 0,
        column(rs.take(n + 1), c).drop_last() == column(rs.take(n), c),
        column(rs.take(n + 1), c).last() == rs[n][c],
{
    assert(column(rs.take(n + 1), c).drop_last() =~= column(rs.take(n), c));
}

proof fn lemma_sum_bound(vs: Seq<SVal>)
    ensures
        -0x8000_0000_0000_0000 * count(vs) <= sum(vs) <= 0x7fff_ffff_ffff_ffff * count(vs),
        count(vs) <= vs.len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_sum_bound(vs.drop_last());
    }
}

fn same_ord(a: Ordering, b: Ordering) -> (r: bool)
    ensures
        r == (a == b),
{
    matches!(
        (a, b),
        (Ordering::Less, Ordering::Less) | (Ordering::Equal, Ordering::Equal) | (Ordering::Greater, Ordering::Greater)
    )
}

// ---- each value once ----

proof fn lemma_uniques(vs: Seq<SVal>)
    ensures
        uniques(vs).no_duplicates(),
        forall|x: SVal| uniques(vs).contains(x) <==> vs.contains(x) && !(x is Null),
        uniques(vs).len() <= vs.len(),
        count(uniques(vs)) == uniques(vs).len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let (u, x) = (vs.drop_last(), vs.last());
        lemma_uniques(u);
        assert(vs =~= u.push(x));
        lemma_push_contains(u, x);
        let us = uniques(u);
        lemma_push_contains(us, x);
        if !(x is Null) && !u.contains(x) {
            assert(us.push(x).drop_last() =~= us);
            assert(!us.contains(x));
            assert forall|i: int, j: int| 0 <= i < us.len() + 1 && 0 <= j < us.len() + 1 && i != j implies us.push(x)[i] != us.push(x)[j] by {
                if i < us.len() {
                    assert(us.contains(us[i]));
                }
                if j < us.len() {
                    assert(us.contains(us[j]));
                }
            }
        }
    }
}

proof fn lemma_push_contains(s: Seq<SVal>, x: SVal)
    ensures
        forall|y: SVal| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x,
{
    let t = s.push(x);
    assert forall|y: SVal| #[trigger] t.contains(y) <==> s.contains(y) || y == x by {
        if s.contains(y) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
            assert(t[i] == y);
        }
        assert(t[s.len() as int] == x);
        if t.contains(y) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
            if i < s.len() {
                assert(s[i] == y);
            }
        }
    }
}

spec fn worth(v: SVal) -> int {
    match v {
        Val::Int(i) => i as int,
        _ => 0,
    }
}

proof fn lemma_sum_remove(s: Seq<SVal>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        sum(s) == sum(s.remove(i)) + worth(s[i]),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        lemma_sum_remove(s.drop_last(), i);
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
    }
}

/// Lists of the same values, each once, have the same length and the same sum.
proof fn lemma_same_values(a: Seq<SVal>, b: Seq<SVal>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|x: SVal| a.contains(x) <==> b.contains(x),
    ensures
        a.len() == b.len(),
        sum(a) == sum(b),
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.contains(b[0]));
            assert(a.contains(b[0]));
        }
    } else {
        let (u, x) = (a.drop_last(), a.last());
        assert(a.contains(a[a.len() - 1]));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        let c = b.remove(i);
        assert forall|y: SVal| u.contains(y) <==> c.contains(y) by {
            if u.contains(y) {
                let k = choose|k: int| 0 <= k < u.len() && u[k] == y;
                assert(a[k] == y);
                assert(a.contains(y));
                let j = choose|j: int| 0 <= j < b.len() && b[j] == y;
                assert(j != i);
                assert(c[if j < i { j } else { j - 1 }] == y);
            }
            if c.contains(y) {
                let k = choose|k: int| 0 <= k < c.len() && c[k] == y;
                let j = if k < i { k } else { k + 1 };
                assert(b[j] == y);
                assert(b.contains(y));
                let m = choose|m: int| 0 <= m < a.len() && a[m] == y;
                assert(m != a.len() - 1);
                assert(u[m] == y);
            }
        }
        lemma_same_values(u, c);
        lemma_sum_remove(b, i);
    }
}

/// Rows of one value.
spec fn singles(vs: Seq<SVal>) -> Seq<SRow> {
    vs.map_values(|v: SVal| seq![v])
}

proof fn lemma_sorted_distinct(vs: Seq<SVal>, d: Seq<bool>)
    ensures
        uniques(column(sort(singles(vs), d), 0)).len() == uniques(vs).len(),
        sum(uniques(column(sort(singles(vs), d), 0))) == sum(uniques(vs)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let (a, b) = (singles(vs), sort(singles(vs), d));
    let us = column(b, 0);
    lemma_sort(a, d);
    assert forall|x: SVal| us.contains(x) <==> vs.contains(x) by {
        if us.contains(x) {
            let i = choose|i: int| 0 <= i < us.len() && us[i] == x;
            assert(b.contains(b[i]));
            assert(a.to_multiset().count(b[i]) > 0);
            assert(a.contains(b[i]));
            let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
            assert(a[j][0] == vs[j]);
        }
        if vs.contains(x) {
            let j = choose|j: int| 0 <= j < vs.len() && vs[j] == x;
            assert(a[j] == seq![x]);
            assert(a.contains(a[j]));
            assert(b.to_multiset().count(a[j]) > 0);
            assert(b.contains(a[j]));
            let i = choose|i: int| 0 <= i < b.len() && b[i] == a[j];
            assert(us[i] == x);
        }
    }
    lemma_uniques(us);
    lemma_uniques(vs);
    assert forall|x: SVal| uniques(us).contains(x) <==> uniques(vs).contains(x) by {
        assert(us.contains(x) <==> vs.contains(x));
    }
    lemma_same_values(uniques(us), uniques(vs));
}

/// In sorted rows a value is new unless the row before has it.
proof fn lemma_new_value(b: Seq<SRow>, d: Seq<bool>, i: int)
    requires
        ordered(b, d),
        d == seq![false],
        0 < i < b.len(),
    ensures
        column(b.take(i), 0).contains(b[i][0]) <==> b[i - 1][0] == b[i][0],
{
    let c = column(b.take(i), 0);
    let x = b[i][0];
    assert(c[i - 1] == b[i - 1][0]);
    if c.contains(x) {
        let j = choose|j: int| 0 <= j < c.len() && c[j] == x;
        assert(c[j] == b[j][0]);
        if j < i - 1 {
            let y = b[i - 1][0];
            assert(order_cmp(b[j], b[i - 1], d) != Ordering::Greater);
            assert(order_cmp(b[i - 1], b[i], d) != Ordering::Greater);
            lemma_val_flip(x, y);
            lemma_val_eq(x, y);
        }
    }
}

/// How many different values the column has, and their sum, by a sort of a copy.
fn distinct_values(t: &mut Tally, rs: &Vec<Row>, lo: usize, hi: usize, c: usize, Ghost(w): Ghost<nat>, Tracked(p): Tracked<&mut Room>) -> (r: (usize, i128))
    requires
        old(p).n() >= hi - lo,
        lo <= hi <= rs@.len(),
        wide(rs@, w),
        c < w,
    ensures
        final(p).n() == old(p).n(),
        ({
            let u = uniques(column(rows(rs@).skip(lo as int).take(hi - lo), c as int));
            r.0 == u.len() && r.1 == sum(u)
        }),
        old(t).n() <= final(t).n() <= old(t).n() + sort_cost((hi - lo) as nat) + (hi - lo),
{
    let ghost vs = column(rows(rs@).skip(lo as int).take(hi - lo), c as int);
    let mut one: Pile<Row> = Pile::new();
    let mut i = lo;
    while i < hi
        invariant
            lo <= i <= hi <= rs@.len(),
            wide(rs@, w),
            c < w,
            wide(one@, 1),
            one@.len() == i - lo,
            p.n() == old(p).n() - (i - lo),
            old(p).n() >= hi - lo,
            vs == column(rows(rs@).skip(lo as int).take(hi - lo), c as int),
            forall|j: int| 0 <= j < i - lo ==> #[trigger] one@[j]@[0]@ == vs[j],
        decreases hi - i,
    {
        assert(rs@[i as int]@.len() == w);
        assert(vs[i - lo] == rs@[i as int]@[c as int]@);
        let mut r: Row = Vec::new();
        r.push(rs[i][c].copy());
        one.push(r, Tracked(p));
        i += 1;
    }
    assert(rows(one@) =~= singles(vs)) by {
        assert forall|j: int| 0 <= j < vs.len() implies rows(one@)[j] == singles(vs)[j] by {
            assert(one@[j]@.len() == 1);
            assert(rows(one@)[j] =~= seq![vs[j]]);
        }
    }
    let mut desc: Vec<bool> = Vec::new();
    desc.push(false);
    let ghost d = desc@;
    assert(d =~= seq![false]);
    let s = sort_exec(t, one, &desc, Ghost(1));
    let ghost b = rows(s@);
    proof {
        lemma_sort(singles(vs), d);
        lemma_sorted_distinct(vs, d);
    }
    let ghost t0 = t.n();
    let mut n = 0;
    let mut total: i128 = 0;
    let mut i = 0;
    let _len = s.len();
    assert(column(b.take(0), 0) =~= Seq::empty());
    while i < s.len()
        invariant
            i <= s@.len(),
            n <= i,
            wide(s@, 1),
            b == rows(s@),
            d == seq![false],
            ordered(b, d),
            s@.len() == _len,
            n == uniques(column(b.take(i as int), 0)).len(),
            total == sum(uniques(column(b.take(i as int), 0))),
            -0x8000_0000_0000_0000 * i <= total <= 0x8000_0000_0000_0000 * i,
            t0 <= t.n() <= t0 + i,
        decreases s@.len() - i,
    {
        assert(s@[i as int]@.len() == 1);
        proof {
            lemma_column_take(b, i as int, 0);
            assert(b[i as int] == vals(s@[i as int]@));
            if i > 0 {
                assert(s@[i - 1]@.len() == 1);
                assert(b[i - 1] == vals(s@[i - 1]@));
                lemma_new_value(b, d, i as int);
                assert(b[i as int].take(1) =~= seq![b[i as int][0]]);
                assert(b[i - 1].take(1) =~= seq![b[i - 1][0]]);
                assert(b[i as int].take(1)[0] == b[i as int][0]);
                assert(b[i - 1].take(1)[0] == b[i - 1][0]);
            } else {
                assert(column(b.take(0), 0) =~= Seq::empty());
            }
        }
        if !matches!(s.at(i)[0], Val::Null) && (i == 0 || !t.same_key(s.at(i), s.at(i - 1), 1)) {
            n += 1;
            if let Val::Int(x) = s.at(i)[0] {
                total = total + x as i128;
            }
            proof {
                let c = column(b.take(i + 1), 0);
                let u = uniques(c.drop_last());
                assert(u.push(c.last()).drop_last() =~= u);
            }
        }
        i += 1;
    }
    assert(b.take(i as int) =~= b);
    let Tracked(q) = s.free();
    proof {
        p.join(q);
    }
    (n, total)
}

/// What the sorts for the aggregates of each value once take over `n` rows.
pub open spec fn aggs_cost(fns: Seq<AggFn>, n: nat) -> nat
    decreases fns.len(),
{
    if fns.len() == 0 {
        0
    } else {
        aggs_cost(fns.drop_last(), n) + if of_distinct(fns.last()) {
            sort_cost(n) + n
        } else {
            0
        }
    }
}

/// The rows these sorts copy, one sort at a time.
pub open spec fn aggs_held(fns: Seq<AggFn>, n: nat) -> nat {
    if exists|i: int| 0 <= i < fns.len() && of_distinct(#[trigger] fns[i]) {
        n
    } else {
        0
    }
}

proof fn lemma_aggs_take(fns: Seq<AggFn>, n: nat, i: int)
    requires
        0 <= i <= fns.len(),
    ensures
        aggs_cost(fns.take(i), n) <= aggs_cost(fns, n),
    decreases fns.len(),
{
    if i == fns.len() {
        assert(fns.take(i) =~= fns);
    } else {
        assert(fns.drop_last().take(i) =~= fns.take(i));
        lemma_aggs_take(fns.drop_last(), n, i);
    }
}

/// Sorting the groups one by one is no more than sorting all rows.
proof fn lemma_aggs_add(fns: Seq<AggFn>, a: nat, b: nat)
    ensures
        aggs_cost(fns, a) + aggs_cost(fns, b) <= aggs_cost(fns, a + b),
    decreases fns.len(),
{
    if fns.len() > 0 {
        lemma_aggs_add(fns.drop_last(), a, b);
        lemma_sort_cost_add(a, b);
    }
}

fn out_exec(t: i128) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == in_i64(t as int),
{
    if i64::MIN as i128 <= t && t <= i64::MAX as i128 {
        Ok(Val::Int(t as i64))
    } else {
        Err(SqlErr::OutOfRange)
    }
}

/// `sem::of_total`
fn total_exec(f: AggFn, n: u64, t: i128) -> (r: Result<Value, SqlErr>)
    requires
        !(f is Min),
        !(f is Max),
        -0x8000_0000_0000_0000 * n <= t <= 0x7fff_ffff_ffff_ffff * n,
    ensures
        resv(r) == of_total(f, n as nat, t as int),
        // an average always fits
        f is Avg || f is AvgDistinct ==> r is Ok,
{
    match f {
        AggFn::Count | AggFn::CountDistinct => out_exec(n as i128),
        _ => if n == 0 {
            Ok(Val::Null)
        } else if matches!(f, AggFn::Sum | AggFn::SumDistinct) {
            out_exec(t)
        } else {
            out_exec(mean_exec(t, n))
        },
    }
}

fn mean_exec(t: i128, n: u64) -> (r: i128)
    requires
        n > 0,
        -0x8000_0000_0000_0000 * n <= t <= 0x7fff_ffff_ffff_ffff * n,
    ensures
        r == tdiv(t as int, n as int),
        i64::MIN <= r <= i64::MAX,
{
    if t < 0 {
        let q = (-t) / (n as i128);
        assert(0 <= q <= 0x8000_0000_0000_0000) by (nonlinear_arith)
            requires
                n > 0,
                0 <= -t <= 0x8000_0000_0000_0000 * n,
                q == (-t) / (n as int),
        ;
        -q
    } else {
        let q = t / (n as i128);
        assert(0 <= q <= 0x7fff_ffff_ffff_ffff) by (nonlinear_arith)
            requires
                n > 0,
                0 <= t <= 0x7fff_ffff_ffff_ffff * n,
                q == t / (n as i128),
        ;
        q
    }
}

fn of_distinct_exec(f: AggFn) -> (r: bool)
    ensures
        r == of_distinct(f),
{
    matches!(f, AggFn::CountDistinct | AggFn::SumDistinct | AggFn::AvgDistinct)
}

/// `f` over column `c` of the rows `lo..hi`; `t` counts what `aggs_cost` says.
fn agg_exec(t: &mut Tally, f: AggFn, rs: &Vec<Row>, lo: usize, hi: usize, c: usize, Ghost(w): Ghost<nat>, Tracked(p): Tracked<&mut Room>) -> (r: Result<Value, SqlErr>)
    requires
        of_distinct(f) ==> old(p).n() >= hi - lo,
        lo <= hi <= rs@.len(),
        wide(rs@, w),
        c < w,
    ensures
        final(p).n() == old(p).n(),
        resv(r) == aggregate(f, column(rows(rs@).skip(lo as int).take(hi - lo), c as int)),
        old(t).n() <= final(t).n() <= old(t).n() + if of_distinct(f) {
            sort_cost((hi - lo) as nat) + (hi - lo)
        } else {
            0
        },
{
    if of_distinct_exec(f) {
        let (n, total) = distinct_values(t, rs, lo, hi, c, Ghost(w), Tracked(p));
        proof {
            let u = column(rows(rs@).skip(lo as int).take(hi - lo), c as int);
            lemma_uniques(u);
            lemma_sum_bound(uniques(u));
        }
        total_exec(f, n as u64, total)
    } else {
        aggregate_exec(f, rs, lo, hi, c, Ghost(w))
    }
}

/// `f` over column `c` of the rows `lo..hi`.
fn aggregate_exec(f: AggFn, rs: &Vec<Row>, lo: usize, hi: usize, c: usize, Ghost(w): Ghost<nat>) -> (r: Result<Value, SqlErr>)
    requires
        lo <= hi <= rs@.len(),
        wide(rs@, w),
        c < w,
        !of_distinct(f),
    ensures
        resv(r) == aggregate(f, column(rows(rs@).skip(lo as int).take(hi - lo), c as int)),
{
    let ghost g = rows(rs@).skip(lo as int);
    let want = match f {
        AggFn::Max => Ordering::Greater,
        _ => Ordering::Less,
    };
    let mut n: u64 = 0;
    let mut t: i128 = 0;
    let mut b: Option<usize> = None;
    let mut i = lo;
    let _len = rs.len();
    assert(column(g.take(0), c as int) =~= Seq::empty());
    while i < hi
        invariant
            lo <= i <= hi <= rs@.len(),
            rs@.len() <= usize::MAX,
            wide(rs@, w),
            c < w,
            g == rows(rs@).skip(lo as int),
            n == count(column(g.take(i - lo), c as int)),
            n <= i - lo,
            t == sum(column(g.take(i - lo), c as int)),
            -0x8000_0000_0000_0000 * (i - lo) <= t <= 0x8000_0000_0000_0000 * (i - lo),
            match b {
                Some(j) => j < i && !(rs@[j as int]@[c as int]@ is Null) && best(column(g.take(i - lo), c as int), want)
                    == rs@[j as int]@[c as int]@,
                None => best(column(g.take(i - lo), c as int), want) is Null,
            },
        decreases hi - i,
    {
        proof {
            lemma_column_take(g, i - lo, c as int);
            lemma_sum_bound(column(g.take(i + 1 - lo), c as int));
            assert(g[i - lo][c as int] == rs@[i as int]@[c as int]@);
            assert(wide(rs@, w) && rs@[i as int]@.len() == w);
        }
        let v = &rs[i][c];
        match v {
            Val::Null => {},
            _ => {
                n = n + 1;
                if let Val::Int(x) = v {
                    t = t + *x as i128;
                }
                b = match b {
                    None => Some(i),
                    Some(j) => {
                        assert(rs@[j as int]@.len() == w);
                        if same_ord(val_cmp_exec(v, &rs[j][c]), want) {
                            Some(i)
                        } else {
                            Some(j)
                        }
                    },
                };
            },
        }
        i += 1;
    }
    proof {
        lemma_sum_bound(column(g.take(i - lo), c as int));
    }
    match f {
        AggFn::Count | AggFn::Sum | AggFn::Avg => total_exec(f, n, t),
        _ => match b {
            Some(j) => {
                assert(rs@[j as int]@.len() == w);
                Ok(rs[j][c].copy())
            },
            None => Ok(Val::Null),
        },
    }
}

proof fn lemma_agg_cols_err(key: SRow, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>, i: int)
    requires
        0 < i <= fns.len(),
        agg_cols(key, rs, ng, fns.take(i)) is Err,
    ensures
        agg_cols(key, rs, ng, fns) == agg_cols(key, rs, ng, fns.take(i)),
    decreases fns.len(),
{
    if i == fns.len() {
        assert(fns.take(i) =~= fns);
    } else {
        assert(fns.drop_last().take(i) =~= fns.take(i));
        lemma_agg_cols_err(key, rs, ng, fns.drop_last(), i);
    }
}

/// The group's row for the rows `lo..hi`; its key is the first `ng` columns of row `lo`.
fn agg_row_exec(c: &mut Tally, rs: &Vec<Row>, lo: usize, hi: usize, ng: usize, fns: &Vec<AggFn>, Tracked(p): Tracked<&mut Room>) -> (r: Result<Row, SqlErr>)
    requires
        old(p).n() >= aggs_held(fns@, (hi - lo) as nat),
        lo <= hi <= rs@.len(),
        ng > 0 ==> lo < hi,
        wide(rs@, ng as nat + fns@.len()),
    ensures
        final(p).n() == old(p).n(),
        rowv(r) == agg_cols(
            if ng == 0 {
                Seq::empty()
            } else {
                rows(rs@)[lo as int].take(ng as int)
            },
            rows(rs@).skip(lo as int).take(hi - lo),
            ng as int,
            fns@,
        ),
        r matches Ok(x) ==> x@.len() == ng + fns@.len(),
        old(c).n() <= final(c).n() <= old(c).n() + aggs_cost(fns@, (hi - lo) as nat),
{
    let ghost g = rows(rs@).skip(lo as int).take(hi - lo);
    let ghost key = if ng == 0 {
        Seq::empty()
    } else {
        rows(rs@)[lo as int].take(ng as int)
    };
    let ghost w = ng as nat + fns@.len();
    let mut out: Row = Vec::new();
    let mut i = 0;
    while i < ng
        invariant
            i <= ng,
            ng > 0 ==> lo < rs@.len(),
            wide(rs@, w),
            w == ng + fns@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j]@ == rs@[lo as int]@[j]@,
        decreases ng - i,
    {
        assert(rs@[lo as int]@.len() == w);
        out.push(rs[lo][i].copy());
        i += 1;
    }
    assert(vals(out@) =~= key);
    let mut k = 0;
    assert(fns@.take(0) =~= Seq::empty());
    while k < fns.len()
        invariant
            k <= fns@.len(),
            lo <= hi <= rs@.len(),
            wide(rs@, w),
            w == ng + fns@.len(),
            g == rows(rs@).skip(lo as int).take(hi - lo),
            key == if ng == 0 {
                Seq::empty()
            } else {
                rows(rs@)[lo as int].take(ng as int)
            },
            out@.len() == ng + k,
            p.n() == old(p).n(),
            old(p).n() >= aggs_held(fns@, (hi - lo) as nat),
            old(c).n() <= c.n() <= old(c).n() + aggs_cost(fns@.take(k as int), (hi - lo) as nat),
            agg_cols(key, g, ng as int, fns@.take(k as int)) == Ok::<SRow, SqlErr>(vals(out@)),
        decreases fns@.len() - k,
    {
        proof {
            let t = fns@.take(k + 1);
            assert(t.drop_last() =~= fns@.take(k as int));
            assert(t.last() == fns@[k as int]);
            lemma_aggs_take(fns@, (hi - lo) as nat, k + 1);
            if lo < hi {
                assert(rs@[lo as int]@.len() == w);
            }
        }
        // ng + k is out.len()
        match agg_exec(c, fns[k], rs, lo, hi, out.len(), Ghost(w), Tracked(p)) {
            Ok(v) => {
                let ghost prev = out@;
                out.push(v);
                assert(vals(out@) =~= vals(prev).push(v@));
            },
            Err(e) => {
                proof {
                    lemma_agg_cols_err(key, g, ng as int, fns@, k + 1);
                }
                return Err(e);
            },
        }
        k += 1;
    }
    assert(fns@.take(k as int) =~= fns@);
    Ok(out)
}

pub fn same_key(a: &Row, b: &Row, ng: usize) -> (r: bool)
    requires
        ng <= a@.len(),
        ng <= b@.len(),
    ensures
        r == (vals(a@).take(ng as int) == vals(b@).take(ng as int)),
{
    let mut i = 0;
    let ghost x = vals(a@).take(ng as int);
    let ghost y = vals(b@).take(ng as int);
    while i < ng
        invariant
            i <= ng,
            ng <= a@.len(),
            ng <= b@.len(),
            x == vals(a@).take(ng as int),
            y == vals(b@).take(ng as int),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases ng - i,
    {
        let c = val_cmp_exec(&a[i], &b[i]);
        proof {
            lemma_val_eq(a@[i as int]@, b@[i as int]@);
            assert(x[i as int] == a@[i as int]@ && y[i as int] == b@[i as int]@);
        }
        if !matches!(c, Ordering::Equal) {
            return false;
        }
        i += 1;
    }
    assert(x =~= y);
    true
}

fn groups_exec(c: &mut Tally, rs: &Vec<Row>, ng: usize, fns: &Vec<AggFn>, Tracked(p): Tracked<&mut Room>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        old(p).n() >= rs@.len() + aggs_held(fns@, rs@.len()),
        ng > 0,
        wide(rs@, ng as nat + fns@.len()),
    ensures
        old(c).n() <= final(c).n() <= old(c).n() + rs@.len() + aggs_cost(fns@, rs@.len()),
        final(p).n() == old(p).n() - if r is Ok { r->Ok_0@.len() } else { 0 },
        r matches Ok(v) ==> v@.len() <= rs@.len(),
        match r {
            Ok(v) => groups(Seq::empty(), rows(rs@), ng as int, fns@) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(
                v@,
                ng as nat + fns@.len(),
            ),
            Err(e) => groups(Seq::empty(), rows(rs@), ng as int, fns@) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    let ghost s = rows(rs@);
    let ghost w = ng as nat + fns@.len();
    let mut out: Pile<Row> = Pile::new();
    let mut lo = 0;
    assert(s.skip(0) =~= s);
    assert(rows(out@) =~= Seq::empty());
    while lo < rs.len()
        invariant
            lo <= rs@.len(),
            ng > 0,
            s == rows(rs@),
            w == ng + fns@.len(),
            wide(rs@, w),
            wide(out@, w),
            out@.len() <= lo,
            p.n() == old(p).n() - out@.len(),
            old(p).n() >= rs@.len() + aggs_held(fns@, rs@.len()),
            old(c).n() <= c.n() <= old(c).n() + lo + aggs_cost(fns@, lo as nat),
            groups(rows(out@), s.skip(lo as int), ng as int, fns@) == groups(Seq::empty(), s, ng as int, fns@),
        decreases rs@.len() - lo,
    {
        let ghost t = s.skip(lo as int);
        let ghost key = t[0].take(ng as int);
        assert(t[0] == vals(rs@[lo as int]@));
        assert(rs@[lo as int]@.len() == w);
        let mut hi = lo + 1;
        let ghost before = aggs_cost(fns@, lo as nat);
        assert(t.skip(1) =~= s.skip(hi as int));
        while hi < rs.len()
            invariant_except_break
                c.n() <= old(c).n() + hi - 1 + before,
            invariant
                lo < hi <= rs@.len(),
                old(c).n() <= c.n(),
                s == rows(rs@),
                w == ng + fns@.len(),
                wide(rs@, w),
                rs@[lo as int]@.len() == w,
                key == vals(rs@[lo as int]@).take(ng as int),
                run_len(t.skip(1), key, ng as int) == hi - lo - 1 + run_len(s.skip(hi as int), key, ng as int),
                forall|j: int| 0 <= j < rs@.len() ==> (#[trigger] rs@[j])@.len() == w,
            ensures
                run_len(s.skip(hi as int), key, ng as int) == 0,
                old(c).n() <= c.n() <= old(c).n() + hi + before,
            decreases rs@.len() - hi,
        {
            assert(s.skip(hi as int).skip(1) =~= s.skip(hi + 1));
            assert(s.skip(hi as int)[0] == vals(rs@[hi as int]@));
            if !c.same_key(&rs[hi], &rs[lo], ng) {
                break;
            }
            hi += 1;
        }
        assert(t.skip(hi - lo) =~= s.skip(hi as int));
        proof {
            lemma_aggs_add(fns@, lo as nat, (hi - lo) as nat);
            lemma_aggs_add(fns@, hi as nat, (rs@.len() - hi) as nat);
        }
        match agg_row_exec(c, rs, lo, hi, ng, fns, Tracked(p)) {
            Ok(x) => {
                let ghost prev = out@;
                out.push(x, Tracked(p));
                assert(rows(out@) =~= rows(prev).push(vals(x@)));
            },
            Err(e) => {
                let Tracked(q) = out.free();
                proof {
                    p.join(q);
                }
                return Err(e);
            },
        }
        lo = hi;
    }
    Ok(out)
}

/// The comparisons that grouping takes.
pub open spec fn group_cost(n: nat, ng: int) -> nat {
    if ng == 0 {
        0
    } else {
        sort_cost(n) + n
    }
}

pub proof fn lemma_group_cost_up(a: nat, b: nat, ng: int)
    requires
        a <= b,
    ensures
        group_cost(a, ng) <= group_cost(b, ng),
{
    lemma_sort_cost_up(a, b);
}

/// Without GROUP BY there is one group.
pub open spec fn group_most(n: nat, ng: int) -> nat {
    if ng == 0 {
        1
    } else {
        n
    }
}

/// The rows `rs` go: their places are among those that `p` has afterwards.
pub fn group_rows_exec(c: &mut Tally, rs: Pile<Row>, ng: usize, fns: &Vec<AggFn>, Tracked(p): Tracked<&mut Room>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        old(p).n() >= group_most(rs@.len(), ng as int) + aggs_held(fns@, rs@.len()),
        wide(rs@, ng as nat + fns@.len()),
    ensures
        old(c).n() <= final(c).n() <= old(c).n() + group_cost(rs@.len(), ng as int) + aggs_cost(fns@, rs@.len()),
        r matches Ok(v) ==> v@.len() <= group_most(rs@.len(), ng as int),
        final(p).n() == old(p).n() + rs@.len() - if r is Ok { r->Ok_0@.len() } else { 0 },
        match r {
            Ok(v) => group_rows(rows(rs@), ng as int, fns@) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(v@, ng as nat + fns@.len()),
            Err(e) => group_rows(rows(rs@), ng as int, fns@) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    if ng == 0 {
        let n = rs.len();
        assert(rows(rs@).skip(0).take(n as int) =~= rows(rs@));
        let x = agg_row_exec(c, rs.all(), 0, n, 0, fns, Tracked(p));
        let Tracked(q) = rs.free();
        proof {
            p.join(q);
        }
        match x {
            Ok(x) => {
                let mut out: Pile<Row> = Pile::new();
                out.push(x, Tracked(p));
                assert(rows(out@) =~= seq![vals(x@)]);
                Ok(out)
            },
            Err(e) => Err(e),
        }
    } else {
        let mut desc: Vec<bool> = Vec::new();
        while desc.len() < ng
            invariant
                desc@.len() <= ng,
                forall|i: int| 0 <= i < desc@.len() ==> !desc@[i],
            decreases ng - desc@.len(),
        {
            desc.push(false);
        }
        assert(desc@ =~= Seq::new(ng as nat, |i: int| false));
        let s = sort_exec(c, rs, &desc, Ghost(ng as nat + fns@.len()));
        let r = groups_exec(c, s.all(), ng, fns, Tracked(p));
        let Tracked(q) = s.free();
        proof {
            p.join(q);
        }
        r
    }
}

} // verus!
