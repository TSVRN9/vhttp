//! GROUP BY and aggregates, proved equal to `sem::group_rows`.
use crate::ast::*;
#[cfg(verus_only)]
use crate::eval::*;
use crate::sem::*;
use crate::sort::*;
use crate::val::*;
use core::cmp::Ordering;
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
        -0x8000_0000_0000_0000 * vs.len() <= sum(vs) <= 0x8000_0000_0000_0000 * vs.len(),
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

/// `f` over column `c` of the rows `lo..hi`.
fn aggregate_exec(f: AggFn, rs: &Vec<Row>, lo: usize, hi: usize, c: usize, Ghost(w): Ghost<nat>) -> (r: Result<Value, SqlErr>)
    requires
        lo <= hi <= rs@.len(),
        wide(rs@, w),
        c < w,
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
    match f {
        AggFn::Count => if n <= i64::MAX as u64 {
            Ok(Val::Int(n as i64))
        } else {
            Err(SqlErr::OutOfRange)
        },
        AggFn::Sum => if n == 0 {
            Ok(Val::Null)
        } else if i64::MIN as i128 <= t && t <= i64::MAX as i128 {
            Ok(Val::Int(t as i64))
        } else {
            Err(SqlErr::OutOfRange)
        },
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
fn agg_row_exec(rs: &Vec<Row>, lo: usize, hi: usize, ng: usize, fns: &Vec<AggFn>) -> (r: Result<Row, SqlErr>)
    requires
        lo <= hi <= rs@.len(),
        ng > 0 ==> lo < hi,
        wide(rs@, ng as nat + fns@.len()),
    ensures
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
            agg_cols(key, g, ng as int, fns@.take(k as int)) == Ok::<SRow, SqlErr>(vals(out@)),
        decreases fns@.len() - k,
    {
        proof {
            let t = fns@.take(k + 1);
            assert(t.drop_last() =~= fns@.take(k as int));
            assert(t.last() == fns@[k as int]);
            if lo < hi {
                assert(rs@[lo as int]@.len() == w);
            }
        }
        // ng + k is out.len()
        match aggregate_exec(fns[k], rs, lo, hi, out.len(), Ghost(w)) {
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

fn groups_exec(c: &mut Tally, rs: &Vec<Row>, ng: usize, fns: &Vec<AggFn>) -> (r: Result<Vec<Row>, SqlErr>)
    requires
        ng > 0,
        wide(rs@, ng as nat + fns@.len()),
    ensures
        old(c).n() <= final(c).n() <= old(c).n() + rs@.len(),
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
    let mut out: Vec<Row> = Vec::new();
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
            old(c).n() <= c.n() <= old(c).n() + lo,
            groups(rows(out@), s.skip(lo as int), ng as int, fns@) == groups(Seq::empty(), s, ng as int, fns@),
        decreases rs@.len() - lo,
    {
        let ghost t = s.skip(lo as int);
        let ghost key = t[0].take(ng as int);
        assert(t[0] == vals(rs@[lo as int]@));
        assert(rs@[lo as int]@.len() == w);
        let mut hi = lo + 1;
        assert(t.skip(1) =~= s.skip(hi as int));
        while hi < rs.len()
            invariant_except_break
                c.n() <= old(c).n() + hi - 1,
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
                old(c).n() <= c.n() <= old(c).n() + hi,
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
        match agg_row_exec(rs, lo, hi, ng, fns) {
            Ok(x) => {
                let ghost prev = out@;
                out.push(x);
                assert(rows(out@) =~= rows(prev).push(vals(x@)));
            },
            Err(e) => return Err(e),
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

pub fn group_rows_exec(c: &mut Tally, rs: Vec<Row>, ng: usize, fns: &Vec<AggFn>) -> (r: Result<Vec<Row>, SqlErr>)
    requires
        wide(rs@, ng as nat + fns@.len()),
    ensures
        old(c).n() <= final(c).n() <= old(c).n() + group_cost(rs@.len(), ng as int),
        r matches Ok(v) ==> v@.len() <= group_most(rs@.len(), ng as int),
        match r {
            Ok(v) => group_rows(rows(rs@), ng as int, fns@) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(v@, ng as nat + fns@.len()),
            Err(e) => group_rows(rows(rs@), ng as int, fns@) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    if ng == 0 {
        let n = rs.len();
        assert(rows(rs@).skip(0).take(n as int) =~= rows(rs@));
        match agg_row_exec(&rs, 0, n, 0, fns) {
            Ok(x) => {
                let mut out: Vec<Row> = Vec::new();
                out.push(x);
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
        groups_exec(c, &s, ng, fns)
    }
}

} // verus!
