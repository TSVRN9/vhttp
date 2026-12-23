//! Stable merge sort, proved equal to `sem::sort`, and what `sem::sort` guarantees.
#[cfg(verus_only)]
use crate::sem::*;
use crate::val::*;
use core::cmp::Ordering;
use crate::meter::Room;
use crate::pile::*;
use vstd::prelude::*;

verus! {

pub type Row = Vec<Value>;

pub proof fn lemma_order_flip(a: SRow, b: SRow, d: Seq<bool>)
    ensures
        order_cmp(b, a, d) == flip(order_cmp(a, b, d)),
    decreases d.len(),
{
    if d.len() > 0 {
        lemma_val_flip(a[0], b[0]);
        lemma_order_flip(a.skip(1), b.skip(1), d.skip(1));
    }
}

pub proof fn lemma_order_trans(a: SRow, b: SRow, c: SRow, d: Seq<bool>)
    requires
        order_cmp(a, b, d) != Ordering::Greater,
        order_cmp(b, c, d) != Ordering::Greater,
    ensures
        order_cmp(a, c, d) != Ordering::Greater,
        order_cmp(a, b, d) == Ordering::Less || order_cmp(b, c, d) == Ordering::Less ==> order_cmp(a, c, d) == Ordering::Less,
    decreases d.len(),
{
    if d.len() > 0 {
        let (x, y, z) = (a[0], b[0], c[0]);
        lemma_val_eq(x, y);
        lemma_val_eq(y, z);
        lemma_val_eq(x, z);
        lemma_val_flip(x, y);
        lemma_val_flip(y, z);
        lemma_val_flip(x, z);
        if d[0] {
            if val_cmp(x, y) != Ordering::Less && val_cmp(y, z) != Ordering::Less {
                lemma_val_trans(z, y, x);
            }
        } else {
            if val_cmp(x, y) != Ordering::Greater && val_cmp(y, z) != Ordering::Greater {
                lemma_val_trans(x, y, z);
            }
        }
        if x == y && y == z {
            lemma_order_trans(a.skip(1), b.skip(1), c.skip(1), d.skip(1));
        }
    }
}

// ---- what sort guarantees ----

pub open spec fn ordered(s: Seq<SRow>, d: Seq<bool>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> order_cmp(#[trigger] s[i], #[trigger] s[j], d) != Ordering::Greater
}

proof fn lemma_insert_rows(s: Seq<SRow>, x: SRow, d: Seq<bool>)
    ensures
        insert_row(s, x, d).to_multiset() == s.to_multiset().insert(x),
        insert_row(s, x, d).len() == s.len() + 1,
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if s.len() == 0 {
        assert(insert_row(s, x, d) =~= s.push(x));
    } else {
        let t = s.drop_last();
        assert(s =~= t.push(s.last()));
        lemma_insert_rows(t, x, d);
        assert(insert_row(s, x, d).to_multiset() =~= s.to_multiset().insert(x));
    }
}

/// Every row of `s` comes before `m` or with it.
spec fn below(s: Seq<SRow>, m: SRow, d: Seq<bool>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> order_cmp(#[trigger] s[i], m, d) != Ordering::Greater
}

proof fn lemma_insert_below(s: Seq<SRow>, x: SRow, m: SRow, d: Seq<bool>)
    requires
        below(s, m, d),
        order_cmp(x, m, d) != Ordering::Greater,
    ensures
        below(insert_row(s, x, d), m, d),
    decreases s.len(),
{
    if s.len() > 0 && order_cmp(s.last(), x, d) == Ordering::Greater {
        lemma_insert_below(s.drop_last(), x, m, d);
    }
}

proof fn lemma_insert(s: Seq<SRow>, x: SRow, d: Seq<bool>)
    requires
        ordered(s, d),
    ensures
        ordered(insert_row(s, x, d), d),
    decreases s.len(),
{
    if s.len() > 0 {
        let l = s.last();
        let t = s.drop_last();
        if order_cmp(l, x, d) != Ordering::Greater {
            assert forall|i: int| 0 <= i < s.len() implies order_cmp(#[trigger] s[i], x, d) != Ordering::Greater by {
                if i < s.len() - 1 {
                    lemma_order_trans(s[i], l, x, d);
                }
            }
        } else {
            lemma_order_flip(l, x, d);
            lemma_insert(t, x, d);
            assert(below(t, l, d));
            lemma_insert_below(t, x, l, d);
        }
    }
}

/// `sort` gives the same rows, in order.
pub proof fn lemma_sort(s: Seq<SRow>, d: Seq<bool>)
    ensures
        ordered(sort(s, d), d),
        sort(s, d).to_multiset() == s.to_multiset(),
        sort(s, d).len() == s.len(),
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if s.len() > 0 {
        lemma_sort(s.drop_last(), d);
        lemma_insert(sort(s.drop_last(), d), s.last(), d);
        lemma_insert_rows(sort(s.drop_last(), d), s.last(), d);
        assert(s =~= s.drop_last().push(s.last()));
    }
}

/// `sort` keeps rows with equal keys in the order they had: the rows equal to any `k` are the same sequence.
pub proof fn lemma_sort_stable(s: Seq<SRow>, d: Seq<bool>, k: SRow)
    ensures
        ({
            let eq = |r: SRow| order_cmp(r, k, d) == Ordering::Equal;
            sort(s, d).filter(eq) == s.filter(eq)
        }),
    decreases s.len(),
{
    let eq = |r: SRow| order_cmp(r, k, d) == Ordering::Equal;
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_sort_stable(t, d, k);
        lemma_sort(t, d);
        lemma_insert_stable(sort(t, d), s.last(), d, k);
        assert(s =~= t.push(s.last()));
        t.lemma_filter_push(s.last(), eq);
        sort(t, d).lemma_filter_push(s.last(), eq);
    }
}

proof fn lemma_insert_stable(s: Seq<SRow>, x: SRow, d: Seq<bool>, k: SRow)
    ensures
        ({
            let eq = |r: SRow| order_cmp(r, k, d) == Ordering::Equal;
            insert_row(s, x, d).filter(eq) == s.push(x).filter(eq)
        }),
    decreases s.len(),
{
    let eq = |r: SRow| order_cmp(r, k, d) == Ordering::Equal;
    if s.len() == 0 {
        assert(s.push(x) =~= seq![x]);
    } else if order_cmp(s.last(), x, d) == Ordering::Greater {
        let t = s.drop_last();
        let l = s.last();
        lemma_insert_stable(t, x, d, k);
        insert_row(t, x, d).lemma_filter_push(l, eq);
        t.lemma_filter_push(x, eq);
        t.lemma_filter_push(l, eq);
        s.lemma_filter_push(x, eq);
        assert(s =~= t.push(l));
        // l and x differ in order, so not both are equal to k
        if eq(l) && eq(x) {
            lemma_order_flip(x, k, d);
            lemma_order_trans(l, k, x, d);
        }
    }
}

// ---- merging ----

/// Two sorted runs into one; among equal rows those of `a` come first.
spec fn merge(a: Seq<SRow>, b: Seq<SRow>, d: Seq<bool>) -> Seq<SRow>
    decreases a.len() + b.len(),
{
    if b.len() == 0 {
        a
    } else if a.len() == 0 {
        b
    } else if order_cmp(a.last(), b.last(), d) != Ordering::Greater {
        merge(a, b.drop_last(), d).push(b.last())
    } else {
        merge(a.drop_last(), b, d).push(a.last())
    }
}

proof fn lemma_merge_insert(a: Seq<SRow>, b: Seq<SRow>, x: SRow, d: Seq<bool>)
    ensures
        merge(a, insert_row(b, x, d), d) == insert_row(merge(a, b, d), x, d),
    decreases a.len() + b.len(),
{
    let r = insert_row(b, x, d);
    assert(r.len() > 0);
    if a.len() == 0 {
        assert(b.len() == 0 ==> a =~= b);
    } else {
        let w = a.last();
        let ad = a.drop_last();
        if b.len() == 0 {
            assert(r.drop_last() =~= b);
            if order_cmp(w, x, d) == Ordering::Greater {
                lemma_merge_insert(ad, b, x, d);
                assert(merge(a, b, d) == a);
            }
        } else {
            let y = b.last();
            let bd = b.drop_last();
            lemma_order_flip(y, x, d);
            lemma_order_flip(w, x, d);
            lemma_order_flip(w, y, d);
            if order_cmp(y, x, d) != Ordering::Greater {
                assert(r == b.push(x));
                assert(r.drop_last() =~= b);
                if order_cmp(w, x, d) == Ordering::Greater {
                    lemma_order_trans(y, x, w, d);
                    lemma_merge_insert(ad, b, x, d);
                    assert(merge(a, b, d).drop_last() =~= merge(ad, b, d));
                }
            } else {
                let u = insert_row(bd, x, d);
                assert(r == u.push(y));
                assert(r.drop_last() =~= u);
                if order_cmp(w, y, d) != Ordering::Greater {
                    lemma_merge_insert(a, bd, x, d);
                    assert(merge(a, b, d).drop_last() =~= merge(a, bd, d));
                } else {
                    lemma_order_trans(x, y, w, d);
                    lemma_merge_insert(ad, b, x, d);
                    assert(merge(a, b, d).drop_last() =~= merge(ad, b, d));
                }
            }
        }
    }
}

proof fn lemma_sort_add(a: Seq<SRow>, b: Seq<SRow>, d: Seq<bool>)
    ensures
        sort(a + b, d) == merge(sort(a, d), sort(b, d), d),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_sort_add(a, b.drop_last(), d);
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_merge_insert(sort(a, d), sort(b.drop_last(), d), b.last(), d);
    }
}

// ---- what it costs ----

/// The binary logarithm, rounded up: how often `n` things can be halved.
pub open spec fn lg(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + lg((n - n / 2) as nat)
    }
}

/// So many comparisons sort `n` rows.
pub open spec fn sort_cost(n: nat) -> nat {
    n * lg(n)
}

/// `lg` is the logarithm: `2^(lg(n) - 1) < n <= 2^lg(n)`.
pub proof fn lemma_lg(n: nat)
    requires
        n > 0,
    ensures
        n <= vstd::arithmetic::power2::pow2(lg(n)),
        n > 1 ==> vstd::arithmetic::power2::pow2((lg(n) - 1) as nat) < n,
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 1 {
        let h = (n - n / 2) as nat;
        lemma_lg(h);
        vstd::arithmetic::power2::lemma_pow2_unfold(lg(n));
        if h > 1 {
            vstd::arithmetic::power2::lemma_pow2_unfold(lg(h));
        }
    }
}

pub proof fn lemma_lg_up(a: nat, b: nat)
    requires
        a <= b,
    ensures
        lg(a) <= lg(b),
    decreases b,
{
    if a > 1 {
        lemma_lg_up((a - a / 2) as nat, (b - b / 2) as nat);
    }
}

pub proof fn lemma_sort_cost_up(a: nat, b: nat)
    requires
        a <= b,
    ensures
        sort_cost(a) <= sort_cost(b),
{
    lemma_lg_up(a, b);
    vstd::arithmetic::mul::lemma_mul_upper_bound(a as int, b as int, lg(a) as int, lg(b) as int);
}

/// Sorting the halves and merging them.
/// Two sorts are no more than one of all the rows.
pub proof fn lemma_sort_cost_add(a: nat, b: nat)
    ensures
        sort_cost(a) + sort_cost(b) <= sort_cost(a + b),
{
    lemma_lg_up(a, a + b);
    lemma_lg_up(b, a + b);
    let l = lg(a + b);
    assert(a * lg(a) <= a * l) by (nonlinear_arith)
        requires
            lg(a) <= l,
    ;
    assert(b * lg(b) <= b * l) by (nonlinear_arith)
        requires
            lg(b) <= l,
    ;
    assert(a * l + b * l == (a + b) * l) by (nonlinear_arith);
}

proof fn lemma_sort_halves(n: nat)
    requires
        n > 1,
    ensures
        sort_cost(n / 2) + sort_cost((n - n / 2) as nat) + n <= sort_cost(n),
{
    let h = n / 2;
    let g = (n - h) as nat;
    lemma_lg_up(h, g);
    let l = lg(g);
    assert(h * lg(h) <= h * l) by (nonlinear_arith)
        requires
            lg(h) <= l,
    ;
    assert(h * l + g * l + n == n * (1 + l)) by (nonlinear_arith)
        requires
            n == h + g,
    ;
}

/// Counts comparisons of rows: only the methods here change the count, and each compares once.
pub struct Tally {
    n: Ghost<nat>,
}

impl Tally {
    pub closed spec fn n(&self) -> nat {
        self.n@
    }

    pub fn new() -> (r: Tally)
        ensures
            r.n() == 0,
    {
        Tally { n: Ghost(0) }
    }

    pub fn order_cmp(&mut self, a: &Row, b: &Row, desc: &Vec<bool>) -> (r: Ordering)
        requires
            desc@.len() <= a@.len(),
            desc@.len() <= b@.len(),
        ensures
            r == order_cmp(vals(a@), vals(b@), desc@),
            final(self).n() == old(self).n() + 1,
    {
        self.n = Ghost(self.n@ + 1);
        order_cmp_exec(a, b, desc)
    }

    /// Compares `a` with `b` by the columns `pk`.
    pub fn key_cmp(&mut self, a: &Row, b: &Row, pk: &Vec<usize>) -> (r: Ordering)
        requires
            forall|i: int| 0 <= i < pk@.len() ==> #[trigger] pk@[i] < a@.len() && pk@[i] < b@.len(),
        ensures
            r == row_cmp(pk@.map_values(|i: usize| vals(a@)[i as int]), pk@.map_values(|i: usize| vals(b@)[i as int])),
            final(self).n() == old(self).n() + 1,
    {
        self.n = Ghost(self.n@ + 1);
        key_cmp_exec(a, b, pk)
    }

    /// Compares whole rows.
    pub fn row_cmp(&mut self, a: &Row, b: &Row) -> (r: Ordering)
        ensures
            r == row_cmp(vals(a@), vals(b@)),
            final(self).n() == old(self).n() + 1,
    {
        self.n = Ghost(self.n@ + 1);
        row_cmp_exec(a, b)
    }

    pub fn same_key(&mut self, a: &Row, b: &Row, ng: usize) -> (r: bool)
        requires
            ng <= a@.len(),
            ng <= b@.len(),
        ensures
            r == (vals(a@).take(ng as int) == vals(b@).take(ng as int)),
            final(self).n() == old(self).n() + 1,
    {
        self.n = Ghost(self.n@ + 1);
        crate::agg::same_key(a, b, ng)
    }
}

// ---- code ----

fn key_cmp_exec(a: &Row, b: &Row, pk: &Vec<usize>) -> (r: Ordering)
    requires
        forall|i: int| 0 <= i < pk@.len() ==> #[trigger] pk@[i] < a@.len() && pk@[i] < b@.len(),
    ensures
        r == row_cmp(pk@.map_values(|i: usize| vals(a@)[i as int]), pk@.map_values(|i: usize| vals(b@)[i as int])),
{
    let ghost x = pk@.map_values(|i: usize| vals(a@)[i as int]);
    let ghost y = pk@.map_values(|i: usize| vals(b@)[i as int]);
    let mut i = 0;
    assert(x.skip(0) =~= x);
    assert(y.skip(0) =~= y);
    while i < pk.len()
        invariant
            i <= pk@.len(),
            forall|i: int| 0 <= i < pk@.len() ==> #[trigger] pk@[i] < a@.len() && pk@[i] < b@.len(),
            x == pk@.map_values(|i: usize| vals(a@)[i as int]),
            y == pk@.map_values(|i: usize| vals(b@)[i as int]),
            row_cmp(x, y) == row_cmp(x.skip(i as int), y.skip(i as int)),
        decreases pk@.len() - i,
    {
        let c = val_cmp_exec(&a[pk[i]], &b[pk[i]]);
        assert(x.skip(i as int)[0] == a@[pk@[i as int] as int]@);
        assert(y.skip(i as int)[0] == b@[pk@[i as int] as int]@);
        assert(x.skip(i as int).skip(1) =~= x.skip(i + 1));
        assert(y.skip(i as int).skip(1) =~= y.skip(i + 1));
        match c {
            Ordering::Equal => {},
            _ => return c,
        }
        i += 1;
    }
    Ordering::Equal
}

fn order_cmp_exec(a: &Row, b: &Row, desc: &Vec<bool>) -> (r: Ordering)
    requires
        desc@.len() <= a@.len(),
        desc@.len() <= b@.len(),
    ensures
        r == order_cmp(vals(a@), vals(b@), desc@),
{
    let ghost x = vals(a@);
    let ghost y = vals(b@);
    let ghost d = desc@;
    let mut i = 0;
    assert(x.skip(0) =~= x && y.skip(0) =~= y && d.skip(0) =~= d);
    while i < desc.len()
        invariant
            i <= d.len(),
            d == desc@,
            d.len() <= a@.len(),
            d.len() <= b@.len(),
            x == vals(a@),
            y == vals(b@),
            order_cmp(x, y, d) == order_cmp(x.skip(i as int), y.skip(i as int), d.skip(i as int)),
        decreases d.len() - i,
    {
        let c = val_cmp_exec(&a[i], &b[i]);
        assert(x.skip(i as int)[0] == a@[i as int]@);
        assert(y.skip(i as int)[0] == b@[i as int]@);
        assert(d.skip(i as int)[0] == d[i as int]);
        assert(x.skip(i as int).skip(1) =~= x.skip(i + 1));
        assert(y.skip(i as int).skip(1) =~= y.skip(i + 1));
        assert(d.skip(i as int).skip(1) =~= d.skip(i + 1));
        match c {
            Ordering::Equal => {},
            Ordering::Less => return if desc[i] {
                Ordering::Greater
            } else {
                Ordering::Less
            },
            Ordering::Greater => return if desc[i] {
                Ordering::Less
            } else {
                Ordering::Greater
            },
        }
        i += 1;
    }
    Ordering::Equal
}

/// Every row has `w` columns.
pub open spec fn wide(s: Seq<Row>, w: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i])@.len() == w
}

proof fn lemma_rows_last(s: Seq<Row>)
    requires
        s.len() > 0,
    ensures
        rows(s).last() == vals(s.last()@),
        rows(s).drop_last() == rows(s.drop_last()),
        rows(s).len() == s.len(),
{
    assert(rows(s).drop_last() =~= rows(s.drop_last()));
}

pub fn reverse(mut v: Pile<Row>, Ghost(w): Ghost<nat>) -> (r: Pile<Row>)
    requires
        wide(v@, w),
    ensures
        rows(r@) == rows(v@).reverse(),
        r@.len() == v@.len(),
        wide(r@, w),
{
    let ghost v0 = v@;
    let mut out: Pile<Row> = Pile::new();
    let tracked mut at_hand = Room::none();
    assert(v@ =~= v0.take(v@.len() as int));
    while v.len() > 0
        invariant
            at_hand.n() == 0,
            v@.len() + out@.len() == v0.len(),
            wide(v@, w),
            wide(out@, w),
            v@ == v0.take(v@.len() as int),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == v0[v0.len() - 1 - i],
        decreases v@.len(),
    {
        let ghost n = v@.len();
        let x = v.pop(Tracked(&mut at_hand)).unwrap();
        assert(v@ =~= v0.take(n - 1));
        out.push(x, Tracked(&mut at_hand));
    }
    assert(rows(out@) =~= rows(v0).reverse());
    out
}

/// The last row of a merge.
proof fn lemma_merge_pop(a: Seq<SRow>, b: Seq<SRow>, d: Seq<bool>, from_b: bool)
    requires
        a.len() > 0 || b.len() > 0,
        from_b == (b.len() > 0 && (a.len() == 0 || order_cmp(a.last(), b.last(), d) != Ordering::Greater)),
    ensures
        merge(a, b, d) == if from_b {
            merge(a, b.drop_last(), d).push(b.last())
        } else {
            merge(a.drop_last(), b, d).push(a.last())
        },
{
    if a.len() == 0 {
        assert(b =~= b.drop_last().push(b.last()));
        assert(a =~= b.drop_last() || b.drop_last().len() > 0);
    }
    if b.len() == 0 {
        assert(a =~= a.drop_last().push(a.last()));
    }
}

/// Takes the last row of the merge off its run.
fn merge_pop(c: &mut Tally, a: &mut Pile<Row>, b: &mut Pile<Row>, desc: &Vec<bool>, Ghost(w): Ghost<nat>, Tracked(p): Tracked<&mut Room>) -> (x: Row)
    requires
        old(a)@.len() > 0 || old(b)@.len() > 0,
        wide(old(a)@, w),
        wide(old(b)@, w),
        desc@.len() <= w,
    ensures
        merge(rows(old(a)@), rows(old(b)@), desc@) == merge(rows(final(a)@), rows(final(b)@), desc@).push(vals(x@)),
        final(a)@.len() + final(b)@.len() + 1 == old(a)@.len() + old(b)@.len(),
        wide(final(a)@, w),
        wide(final(b)@, w),
        x@.len() == w,
        old(c).n() <= final(c).n() <= old(c).n() + 1,
        old(a)@.len() == 0 || old(b)@.len() == 0 ==> final(c).n() == old(c).n(),
        final(p).n() == old(p).n() + 1,
{
    let ghost (a0, b0) = (a@, b@);
    proof {
        if a0.len() > 0 {
            lemma_rows_last(a0);
        }
        if b0.len() > 0 {
            lemma_rows_last(b0);
        }
    }
    let from_b = if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else {
        !matches!(c.order_cmp(a.at(a.len() - 1), b.at(b.len() - 1), desc), Ordering::Greater)
    };
    proof {
        lemma_merge_pop(rows(a0), rows(b0), desc@, from_b);
    }
    if from_b {
        b.pop(Tracked(p)).unwrap()
    } else {
        a.pop(Tracked(p)).unwrap()
    }
}

proof fn lemma_push_rev(m: Seq<SRow>, o: Seq<Row>, x: Row)
    ensures
        m.push(vals(x@)) + rows(o).reverse() == m + rows(o.push(x)).reverse(),
{
    assert(rows(o.push(x)) =~= rows(o).push(vals(x@)));
    assert(m.push(vals(x@)) + rows(o).reverse() =~= m + rows(o.push(x)).reverse());
}

/// If nothing of `b` comes before the last of `a`, both are in order one behind the other.
proof fn lemma_merge_join(a: Seq<SRow>, b: Seq<SRow>, d: Seq<bool>)
    requires
        a.len() > 0,
        b.len() > 0 ==> order_cmp(a.last(), b[0], d) != Ordering::Greater,
        ordered(b, d),
    ensures
        merge(a, b, d) == a + b,
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let t = b.drop_last();
        if t.len() > 0 {
            assert(order_cmp(b[0], b[b.len() - 1], d) != Ordering::Greater);
            lemma_order_trans(a.last(), b[0], b.last(), d);
            assert(t[0] == b[0]);
        }
        lemma_merge_join(a, t, d);
        assert((a + t).push(b.last()) =~= a + b);
    }
}

/// Without a key all rows are equal, and stay where they are.
pub proof fn lemma_sort_no_key(s: Seq<SRow>, d: Seq<bool>)
    requires
        d.len() == 0,
    ensures
        sort(s, d) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sort_no_key(s.drop_last(), d);
        let t = s.drop_last();
        if t.len() == 0 {
            assert(s =~= seq![s.last()]);
        } else {
            assert(order_cmp(t.last(), s.last(), d) == Ordering::Equal);
        }
        assert(t.push(s.last()) =~= s);
    }
}

/// One comparison if the two are in order one behind the other.
fn merge_exec(c: &mut Tally, mut a: Pile<Row>, mut b: Pile<Row>, desc: &Vec<bool>, Ghost(w): Ghost<nat>) -> (r: Pile<Row>)
    requires
        wide(a@, w),
        wide(b@, w),
        desc@.len() <= w,
        ordered(rows(b@), desc@),
    ensures
        rows(r@) == merge(rows(a@), rows(b@), desc@),
        r@.len() == a@.len() + b@.len(),
        wide(r@, w),
        old(c).n() <= final(c).n() <= old(c).n() + a@.len() + b@.len(),
{
    if a.len() > 0 && b.len() > 0 && !matches!(c.order_cmp(a.at(a.len() - 1), b.at(0), desc), Ordering::Greater) {
        proof {
            lemma_rows_last(a@);
            assert(rows(b@)[0] == vals(b@[0]@));
            lemma_merge_join(rows(a@), rows(b@), desc@);
            assert(rows(a@ + b@) =~= rows(a@) + rows(b@));
        }
        a.append(b);
        return a;
    }
    let ghost n0 = c.n();
    let ghost want = merge(rows(a@), rows(b@), desc@);
    let ghost total = a@.len() + b@.len();
    let mut out: Pile<Row> = Pile::new();
    let tracked mut at_hand = Room::none();
    assert(want + rows(out@).reverse() =~= want);
    while a.len() > 0 || b.len() > 0
        invariant
            at_hand.n() == 0,
            wide(a@, w),
            wide(b@, w),
            wide(out@, w),
            desc@.len() <= w,
            a@.len() + b@.len() + out@.len() == total,
            old(c).n() <= n0 <= old(c).n() + 1,
            total == 0 ==> n0 == old(c).n(),
            n0 <= c.n() <= n0 + out@.len(),
            a@.len() + b@.len() == 0 && total > 0 ==> c.n() < n0 + out@.len(),
            want == merge(rows(a@), rows(b@), desc@) + rows(out@).reverse(),
        decreases a@.len() + b@.len(),
    {
        let x = merge_pop(c, &mut a, &mut b, desc, Ghost(w), Tracked(&mut at_hand));
        proof {
            lemma_push_rev(merge(rows(a@), rows(b@), desc@), out@, x);
        }
        out.push(x, Tracked(&mut at_hand));
    }
    let r = reverse(out, Ghost(w));
    assert(want =~= rows(r@));
    r
}

proof fn lemma_split(v0: Seq<Row>, v1: Seq<Row>, len: int, n: int, h: int)
    requires
        0 <= h <= n <= len == v0.len(),
        v1 == v0.take(len - h),
    ensures
        rows(v0.skip(len - n)) == rows(v1.skip(len - n)) + rows(v0.skip(len - h)),
        v1.take(len - n) == v0.take(len - n),
{
    assert(rows(v0.skip(len - n)) =~= rows(v1.skip(len - n)) + rows(v0.skip(len - h)));
    assert(v1.take(len - n) =~= v0.take(len - n));
}

/// The last `n` rows of `v0` are sorted once the last `h` and the `n - h` before are, and merged.
proof fn lemma_two_runs(v0: Seq<Row>, v1: Seq<Row>, n: int, h: int, d: Seq<bool>)
    requires
        0 <= h <= n <= v0.len(),
        v1 == v0.take(v0.len() - h),
    ensures
        v1.take(v0.len() - n) == v0.take(v0.len() - n),
        v1.len() - (n - h) == v0.len() - n,
        sort(rows(v0.skip(v0.len() - n)), d) == merge(sort(rows(v1.skip(v0.len() - n)), d), sort(rows(v0.skip(v0.len() - h)), d), d),
        ordered(sort(rows(v0.skip(v0.len() - h)), d), d),
{
    let len = v0.len() as int;
    lemma_split(v0, v1, len, n, h);
    lemma_sort_add(rows(v1.skip(len - n)), rows(v0.skip(len - h)), d);
    lemma_sort(rows(v0.skip(len - h)), d);
}

/// Takes the last `n` rows off `v` and returns them sorted.
fn sort_last(c: &mut Tally, v: &mut Pile<Row>, n: usize, desc: &Vec<bool>, Ghost(w): Ghost<nat>) -> (r: Pile<Row>)
    requires
        n <= old(v)@.len(),
        wide(old(v)@, w),
        desc@.len() <= w,
    ensures
        final(v)@ == old(v)@.take(old(v)@.len() - n),
        rows(r@) == sort(rows(old(v)@.skip(old(v)@.len() - n)), desc@),
        r@.len() == n,
        wide(r@, w),
        old(c).n() <= final(c).n() <= old(c).n() + sort_cost(n as nat),
    decreases n,
{
    let ghost v0 = v@;
    let ghost len = v@.len() as int;
    if n == 0 {
        let r: Pile<Row> = Pile::new();
        assert(v@ =~= v0.take(len));
        assert(rows(r@) =~= rows(v0.skip(len)));
        return r;
    }
    if n == 1 {
        let tracked mut at_hand = Room::none();
        let x = v.pop(Tracked(&mut at_hand)).unwrap();
        let mut r: Pile<Row> = Pile::new();
        r.push(x, Tracked(&mut at_hand));
        proof {
            let s = rows(v0.skip(len - 1));
            assert(v@ =~= v0.take(len - 1));
            assert(s.len() == 1 && s.last() == vals(x@));
            assert(sort(s.drop_last(), desc@) =~= Seq::empty());
            assert(rows(r@) =~= sort(s, desc@));
        }
        return r;
    }
    let h = n / 2;
    let b = sort_last(c, v, h, desc, Ghost(w));
    let ghost v1 = v@;
    let a = sort_last(c, v, n - h, desc, Ghost(w));
    proof {
        lemma_two_runs(v0, v1, n as int, h as int, desc@);
        lemma_sort_halves(n as nat);
    }
    merge_exec(c, a, b, desc, Ghost(w))
}

/// Moves the rows: at no time are there more of them in memory than there were.
pub fn sort_exec(c: &mut Tally, mut v: Pile<Row>, desc: &Vec<bool>, Ghost(w): Ghost<nat>) -> (r: Pile<Row>)
    requires
        wide(v@, w),
        desc@.len() <= w,
    ensures
        rows(r@) == sort(rows(v@), desc@),
        r@.len() == v@.len(),
        wide(r@, w),
        old(c).n() <= final(c).n() <= old(c).n() + sort_cost(v@.len()),
{
    if desc.len() == 0 {
        proof {
            lemma_sort_no_key(rows(v@), desc@);
        }
        return v;
    }
    let n = v.len();
    assert(v@.skip(0) =~= v@);
    sort_last(c, &mut v, n, desc, Ghost(w))
}

} // verus!
