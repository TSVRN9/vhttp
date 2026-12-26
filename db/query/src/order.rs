//! In which order the tables of FROM are read. It is the order written, unless another one leaves fewer tables to be read whole for each row
//! of those before: a table is `found` if the condition fixes the first column of its primary key or of an index, once the tables before
//! it are known. For each table as the first the next ones are taken greedily, a table that is found before one that is not. There are no
//! statistics. Any order gives the same (`reorder.rs`); what the one taken costs is in `cost`.
use crate::ast::*;
use crate::eval::*;
use crate::scan::*;
#[cfg(verus_only)]
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

/// The column of a joined row at which the `i`-th table starts.
pub open spec fn start(ss: Seq<SSchema>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        start(ss, i - 1) + ss[i - 1].cols.len()
    }
}

pub open spec fn width(ss: Seq<SSchema>) -> nat {
    start(ss, ss.len() as int)
}

/// Column `c` is of the `i`-th table.
pub open spec fn col_in(ss: Seq<SSchema>, i: int, c: int) -> bool {
    start(ss, i) <= c < start(ss, i + 1)
}

/// The columns of the tables `o`.
pub open spec fn known_of(ss: Seq<SSchema>, o: Seq<int>) -> Seq<bool> {
    Seq::new(width(ss), |c: int| exists|k: int| 0 <= k < o.len() && col_in(ss, #[trigger] o[k], c))
}

/// All columns of `e` are known.
pub open spec fn knows(e: SRExpr, known: Seq<bool>) -> bool
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => i < known.len() && known[i as int],
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => knows(*x, known),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => knows(*l, known) && knows(*r, known),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => knows(*c, known) && knows(*l, known) && knows(*r, known),
    }
}

pub open spec fn is_col_at(e: SRExpr, c: int) -> bool {
    e matches RExpr::Col(i) && i == c
}

/// The condition fixes column `c` to one value, or to one of several.
pub open spec fn fixes(e: SRExpr, c: int, known: Seq<bool>) -> bool
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::And, a, b) => fixes(*a, c, known) || fixes(*b, c, known),
        RExpr::Bin(BinOp::Or, a, b) => fixes(*a, c, known) && fixes(*b, c, known),
        RExpr::Bin(BinOp::Eq, l, r) => (is_col_at(*l, c) && knows(*r, known)) || (is_col_at(*r, c) && knows(*l, known)),
        RExpr::Among(x, _) => is_col_at(*x, c),
        _ => false,
    }
}

pub open spec fn first_fixed(e: SRExpr, cs: Seq<usize>, base: int, known: Seq<bool>) -> bool {
    cs.len() > 0 && fixes(e, base + cs[0], known)
}

/// The `i`-th table need not be read whole.
pub open spec fn found(e: SRExpr, ss: Seq<SSchema>, i: int, known: Seq<bool>) -> bool {
    let base = start(ss, i) as int;
    first_fixed(e, ss[i].pk, base, known) || exists|j: int| 0 <= j < ss[i].idx.len() && first_fixed(e, (#[trigger] ss[i].idx[j]).cols, base, known)
}

/// The first of the tables from `i` on that is not among `o`, and found if `only`; else the number of tables.
pub open spec fn next_from(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>, only: bool, i: int) -> int
    decreases ss.len() - i,
{
    if i >= ss.len() {
        ss.len() as int
    } else if !o.contains(i) && (only ==> found(e, ss, i, known_of(ss, o))) {
        i
    } else {
        next_from(e, ss, o, only, i + 1)
    }
}

pub open spec fn next(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>) -> int {
    let i = next_from(e, ss, o, true, 0);
    if i < ss.len() {
        i
    } else {
        next_from(e, ss, o, false, 0)
    }
}

/// `n` tables more after `o`.
pub open spec fn greedy(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        o
    } else {
        greedy(e, ss, o.push(next(e, ss, o)), (n - 1) as nat)
    }
}

/// How many tables are read whole for each row of those before.
pub open spec fn wholes(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>) -> nat
    decreases o.len(),
{
    if o.len() == 0 {
        0
    } else {
        wholes(e, ss, o.drop_last()) + if found(e, ss, o.last(), known_of(ss, o.drop_last())) {
            0nat
        } else {
            1
        }
    }
}

pub open spec fn as_written(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

pub open spec fn from_table(e: SRExpr, ss: Seq<SSchema>, i: int) -> Seq<int> {
    greedy(e, ss, seq![i], (ss.len() - 1) as nat)
}

/// The best of the order written and those that start with one of the first `n` tables.
pub open spec fn best_order(e: SRExpr, ss: Seq<SSchema>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        as_written(ss.len())
    } else {
        let b = best_order(e, ss, (n - 1) as nat);
        let o = from_table(e, ss, n - 1);
        if wholes(e, ss, o) < wholes(e, ss, b) {
            o
        } else {
            b
        }
    }
}

/// The order for a stage: `None` is the one written. With a LIMIT that ends the stage early the rows must come in the order they have.
#[verifier::opaque]
pub open spec fn order_of(q: SStage, ss: Seq<SSchema>) -> Option<Seq<int>> {
    let o = best_order(q.pred, ss, ss.len());
    if q.cap is Some || width(ss) > usize::MAX || wholes(q.pred, ss, o) >= wholes(q.pred, ss, as_written(ss.len())) {
        None
    } else {
        Some(o)
    }
}

/// Each of the first `n` numbers once.
pub open spec fn is_order(o: Seq<int>, n: nat) -> bool {
    &&& o.len() == n
    &&& forall|k: int| 0 <= k < o.len() ==> 0 <= #[trigger] o[k] < n
    &&& o.no_duplicates()
}

/// Each number has its place.
pub proof fn lemma_order_all(o: Seq<int>, n: nat, i: int)
    requires
        is_order(o, n),
        0 <= i < n,
    ensures
        o.contains(i),
{
    broadcast use Seq::to_set_ensures;

    o.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(o.to_set().subset_of(all));
    vstd::set_lib::lemma_subset_equality(o.to_set(), all);
    assert(all.contains(i));
}

/// Fewer than `n` numbers leave one out.
proof fn lemma_one_left(o: Seq<int>, n: nat)
    requires
        o.len() < n,
        o.no_duplicates(),
    ensures
        exists|i: int| 0 <= i < n && !o.contains(i),
{
    broadcast use Seq::to_set_ensures;

    if forall|i: int| 0 <= i < n ==> o.contains(i) {
        let all = vstd::set_lib::set_int_range(0, n as int);
        vstd::set_lib::lemma_int_range(0, n as int);
        o.unique_seq_to_set();
        assert(all.subset_of(o.to_set()));
        vstd::set_lib::lemma_len_subset(all, o.to_set());
    }
}

proof fn lemma_next_from(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>, only: bool, i: int)
    requires
        0 <= i <= ss.len(),
    ensures
        ({
            let r = next_from(e, ss, o, only, i);
            &&& i <= r <= ss.len()
            &&& r < ss.len() ==> !o.contains(r)
            &&& !only && r == ss.len() ==> forall|j: int| i <= j < ss.len() ==> o.contains(j)
        }),
    decreases ss.len() - i,
{
    if i < ss.len() {
        lemma_next_from(e, ss, o, only, i + 1);
    }
}

proof fn lemma_next(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>)
    requires
        o.len() < ss.len(),
        o.no_duplicates(),
    ensures
        0 <= next(e, ss, o) < ss.len(),
        !o.contains(next(e, ss, o)),
{
    lemma_next_from(e, ss, o, true, 0);
    lemma_next_from(e, ss, o, false, 0);
    lemma_one_left(o, ss.len());
}

proof fn lemma_greedy(e: SRExpr, ss: Seq<SSchema>, o: Seq<int>, n: nat)
    requires
        o.len() + n == ss.len(),
        o.no_duplicates(),
        forall|k: int| 0 <= k < o.len() ==> 0 <= #[trigger] o[k] < ss.len(),
    ensures
        is_order(greedy(e, ss, o, n), ss.len()),
    decreases n,
{
    if n > 0 {
        lemma_next(e, ss, o);
        lemma_greedy(e, ss, o.push(next(e, ss, o)), (n - 1) as nat);
    }
}

pub proof fn lemma_best_order(e: SRExpr, ss: Seq<SSchema>, n: nat)
    requires
        n <= ss.len(),
    ensures
        is_order(best_order(e, ss, n), ss.len()),
    decreases n,
{
    if n > 0 {
        lemma_best_order(e, ss, (n - 1) as nat);
        lemma_greedy(e, ss, seq![n - 1], (ss.len() - 1) as nat);
    }
}

pub proof fn lemma_order_of(q: SStage, ss: Seq<SSchema>)
    ensures
        order_of(q, ss) matches Some(o) ==> is_order(o, ss.len()) && q.cap is None && width(ss) <= usize::MAX,
{
    reveal(order_of);
    lemma_best_order(q.pred, ss, ss.len());
}

// ---- its code ----

pub open spec fn schemas(tabs: Seq<Tab>) -> Seq<SSchema> {
    tabs.map_values(|t: Tab| t.schema@)
}

pub open spec fn ints(o: Seq<usize>) -> Seq<int> {
    o.map_values(|i: usize| i as int)
}

fn knows_exec(e: &XExpr, known: &Vec<bool>) -> (r: bool)
    ensures
        r == knows(rv(*e), known@),
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => *i < known.len() && known[*i],
        RExpr::Not(x) => knows_exec(x, known),
        RExpr::Neg(x) => knows_exec(x, known),
        RExpr::IsNull(x) => knows_exec(x, known),
        RExpr::Fun(_, x) => knows_exec(x, known),
        RExpr::Among(x, _) => knows_exec(x, known),
        RExpr::Bin(_, l, r) => knows_exec(l, known) && knows_exec(r, known),
        RExpr::Coalesce(l, r) => knows_exec(l, known) && knows_exec(r, known),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => knows_exec(c, known) && knows_exec(l, known) && knows_exec(r, known),
    }
}

/// `is_col_at` of `base + c`
fn col_here(e: &XExpr, base: usize, c: usize) -> (r: bool)
    ensures
        r == is_col_at(rv(*e), base + c),
{
    match e {
        RExpr::Col(i) => *i >= base && *i - base == c,
        _ => false,
    }
}

fn fixes_exec(e: &XExpr, base: usize, c: usize, known: &Vec<bool>) -> (r: bool)
    ensures
        r == fixes(rv(*e), base + c, known@),
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::And, a, b) => fixes_exec(a, base, c, known) || fixes_exec(b, base, c, known),
        RExpr::Bin(BinOp::Or, a, b) => fixes_exec(a, base, c, known) && fixes_exec(b, base, c, known),
        RExpr::Bin(BinOp::Eq, l, r) => (col_here(l, base, c) && knows_exec(r, known)) || (col_here(r, base, c) && knows_exec(l, known)),
        RExpr::Among(x, _) => col_here(x, base, c),
        _ => false,
    }
}

fn found_exec(e: &XExpr, tabs: &Vec<Tab>, i: usize, base: usize, known: &Vec<bool>) -> (r: bool)
    requires
        i < tabs@.len(),
        base == start(schemas(tabs@), i as int),
    ensures
        r == found(rv(*e), schemas(tabs@), i as int, known@),
{
    let sc = &tabs[i].schema;
    let ghost s = schemas(tabs@)[i as int];
    assert(s == sc@);
    if sc.pk.len() > 0 && fixes_exec(e, base, sc.pk[0], known) {
        return true;
    }
    let mut j = 0;
    while j < sc.idx.len()
        invariant
            j <= sc.idx@.len(),
            i < tabs@.len(),
            sc@ == schemas(tabs@)[i as int],
            base == start(schemas(tabs@), i as int),
            !first_fixed(rv(*e), sc@.pk, base as int, known@),
            forall|k: int| 0 <= k < j ==> !first_fixed(rv(*e), (#[trigger] sc@.idx[k]).cols, base as int, known@),
        decreases sc.idx@.len() - j,
    {
        let x = &sc.idx[j];
        assert(sc@.idx[j as int] == x@);
        if x.cols.len() > 0 && fixes_exec(e, base, x.cols[0], known) {
            return true;
        }
        j += 1;
    }
    false
}

proof fn lemma_start_up(ss: Seq<SSchema>, i: int, j: int)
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

/// Where the tables start, and behind them the width of a joined row.
pub fn starts_exec(tabs: &Vec<Tab>) -> (r: Option<Vec<usize>>)
    ensures
        r matches Some(v) ==> v@.len() == tabs@.len() + 1 && forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] == start(schemas(tabs@), i),
        r is None ==> width(schemas(tabs@)) > usize::MAX,
{
    let ghost ss = schemas(tabs@);
    let mut v: Vec<usize> = Vec::new();
    v.push(0);
    let mut i = 0;
    while i < tabs.len()
        invariant
            i <= tabs@.len(),
            ss == schemas(tabs@),
            v@.len() == i + 1,
            forall|k: int| 0 <= k < v@.len() ==> #[trigger] v@[k] == start(ss, k),
        decreases tabs@.len() - i,
    {
        let a = v[i];
        let n = tabs[i].schema.cols.len();
        assert(ss[i as int].cols.len() == n);
        if n > usize::MAX - a {
            proof {
                lemma_start_up(ss, i + 1, ss.len() as int);
            }
            return None;
        }
        v.push(a + n);
        i += 1;
    }
    Some(v)
}

/// `known` with the columns of table `i`.
fn know(known: &mut Vec<bool>, tabs: &Vec<Tab>, at: &Vec<usize>, i: usize, Ghost(o): Ghost<Seq<int>>)
    requires
        i < tabs@.len(),
        at@.len() == tabs@.len() + 1,
        forall|k: int| 0 <= k < at@.len() ==> #[trigger] at@[k] == start(schemas(tabs@), k),
        old(known)@ == known_of(schemas(tabs@), o),
    ensures
        final(known)@ == known_of(schemas(tabs@), o.push(i as int)),
{
    let ghost ss = schemas(tabs@);
    let ghost was = known@;
    proof {
        lemma_start_up(ss, i + 1, ss.len() as int);
        assert(at@[i as int] == start(ss, i as int) && at@[i + 1] == start(ss, i + 1));
        lemma_start_up(ss, i as int, i + 1);
    }
    let _len = at.len();
    let mut c = at[i];
    let end = at[i + 1];
    while c < end
        invariant
            i < at@.len(),
            at@[i as int] <= c <= end,
            end <= was.len(),
            known@.len() == was.len(),
            forall|k: int| 0 <= k < was.len() ==> #[trigger] known@[k] == (was[k] || at@[i as int] <= k < c),
        decreases end - c,
    {
        known.set(c, true);
        c += 1;
    }
    proof {
        let new = o.push(i as int);
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] known@[k] == known_of(ss, new)[k] by {
            if was[k] {
                let j = choose|j: int| 0 <= j < o.len() && col_in(ss, #[trigger] o[j], k);
                assert(new[j] == o[j]);
            }
            if at@[i as int] <= k < end {
                assert(new[o.len() as int] == i);
                assert(col_in(ss, i as int, k));
            }
            if known_of(ss, new)[k] {
                let j = choose|j: int| 0 <= j < new.len() && col_in(ss, #[trigger] new[j], k);
                if j < o.len() {
                    assert(o[j] == new[j]);
                }
            }
        }
        assert(known@ =~= known_of(ss, new));
    }
}

fn nothing_known(n: usize, Ghost(ss): Ghost<Seq<SSchema>>) -> (r: Vec<bool>)
    requires
        n == width(ss),
    ensures
        r@ == known_of(ss, Seq::empty()),
{
    let mut v: Vec<bool> = Vec::new();
    while v.len() < n
        invariant
            v@.len() <= n,
            forall|k: int| 0 <= k < v@.len() ==> !#[trigger] v@[k],
        decreases n - v@.len(),
    {
        v.push(false);
    }
    assert(v@ =~= known_of(ss, Seq::empty()));
    v
}

fn has_int(o: &Vec<usize>, i: usize) -> (r: bool)
    ensures
        r == ints(o@).contains(i as int),
{
    let mut k = 0;
    while k < o.len()
        invariant
            k <= o@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] o@[j] != i,
        decreases o@.len() - k,
    {
        if o[k] == i {
            assert(ints(o@)[k as int] == i);
            return true;
        }
        k += 1;
    }
    false
}

pub open spec fn starts_ok(at: Seq<usize>, ss: Seq<SSchema>) -> bool {
    at.len() == ss.len() + 1 && forall|k: int| 0 <= k < at.len() ==> #[trigger] at[k] == start(ss, k)
}

fn next_from_exec(e: &XExpr, tabs: &Vec<Tab>, at: &Vec<usize>, o: &Vec<usize>, only: bool, known: &Vec<bool>) -> (r: usize)
    requires
        starts_ok(at@, schemas(tabs@)),
        known@ == known_of(schemas(tabs@), ints(o@)),
    ensures
        r == next_from(rv(*e), schemas(tabs@), ints(o@), only, 0),
{
    let ghost ss = schemas(tabs@);
    let mut i = 0;
    while i < tabs.len()
        invariant
            i <= tabs@.len(),
            ss == schemas(tabs@),
            starts_ok(at@, ss),
            known@ == known_of(ss, ints(o@)),
            next_from(rv(*e), ss, ints(o@), only, 0) == next_from(rv(*e), ss, ints(o@), only, i as int),
        decreases tabs@.len() - i,
    {
        if !has_int(o, i) && (!only || found_exec(e, tabs, i, at[i], known)) {
            return i;
        }
        i += 1;
    }
    i
}

/// `from_table`, and `wholes` of it
fn from_table_exec(e: &XExpr, tabs: &Vec<Tab>, at: &Vec<usize>, i: usize) -> (r: (Vec<usize>, usize))
    requires
        starts_ok(at@, schemas(tabs@)),
        i < tabs@.len(),
    ensures
        ints(r.0@) == from_table(rv(*e), schemas(tabs@), i as int),
        r.1 == wholes(rv(*e), schemas(tabs@), ints(r.0@)),
        r.1 <= tabs@.len(),
{
    let ghost ss = schemas(tabs@);
    let ghost none = Seq::<int>::empty();
    let n = tabs.len();
    let mut known = nothing_known(at[n], Ghost(ss));
    let mut o: Vec<usize> = Vec::new();
    let mut w: usize = 0;
    if !found_exec(e, tabs, i, at[i], &known) {
        w = 1;
    }
    know(&mut known, tabs, at, i, Ghost(none));
    o.push(i);
    proof {
        assert(ints(o@) =~= seq![i as int]);
        assert(none.push(i as int) =~= seq![i as int]);
        assert(ints(o@).drop_last() =~= none);
        assert(wholes(rv(*e), ss, none) == 0);
        assert(wholes(rv(*e), ss, ints(o@)) == w);
    }
    while o.len() < n
        invariant
            1 <= o@.len() <= n,
            n == tabs@.len(),
            ss == schemas(tabs@),
            starts_ok(at@, ss),
            known@ == known_of(ss, ints(o@)),
            ints(o@).no_duplicates(),
            greedy(rv(*e), ss, ints(o@), (n - o@.len()) as nat) == from_table(rv(*e), ss, i as int),
            w == wholes(rv(*e), ss, ints(o@)),
            w <= o@.len(),
        decreases n - o@.len(),
    {
        let ghost was = ints(o@);
        proof {
            lemma_next(rv(*e), ss, was);
        }
        let mut j = next_from_exec(e, tabs, at, &o, true, &known);
        let good = j < n;
        if !good {
            j = next_from_exec(e, tabs, at, &o, false, &known);
        }
        assert(j == next(rv(*e), ss, was));
        if !found_exec(e, tabs, j, at[j], &known) {
            w += 1;
        }
        know(&mut known, tabs, at, j, Ghost(was));
        o.push(j);
        proof {
            assert(ints(o@) =~= was.push(j as int));
            assert(ints(o@).drop_last() =~= was);
        }
    }
    (o, w)
}

/// The tables as written, and `wholes` of them.
fn as_written_exec(e: &XExpr, tabs: &Vec<Tab>, at: &Vec<usize>) -> (r: (Vec<usize>, usize))
    requires
        starts_ok(at@, schemas(tabs@)),
    ensures
        ints(r.0@) == as_written(tabs@.len()),
        r.1 == wholes(rv(*e), schemas(tabs@), ints(r.0@)),
        r.1 <= tabs@.len(),
{
    let ghost ss = schemas(tabs@);
    let n = tabs.len();
    let mut known = nothing_known(at[n], Ghost(ss));
    let mut o: Vec<usize> = Vec::new();
    let mut w: usize = 0;
    assert(ints(o@) =~= Seq::empty());
    while o.len() < n
        invariant
            o@.len() <= n,
            n == tabs@.len(),
            ss == schemas(tabs@),
            starts_ok(at@, ss),
            known@ == known_of(ss, ints(o@)),
            forall|k: int| 0 <= k < o@.len() ==> #[trigger] o@[k] == k,
            w == wholes(rv(*e), ss, ints(o@)),
            w <= o@.len(),
        decreases n - o@.len(),
    {
        let ghost was = ints(o@);
        let j = o.len();
        if !found_exec(e, tabs, j, at[j], &known) {
            w += 1;
        }
        know(&mut known, tabs, at, j, Ghost(was));
        o.push(j);
        proof {
            assert(ints(o@) =~= was.push(j as int));
            assert(ints(o@).drop_last() =~= was);
        }
    }
    assert(ints(o@) =~= as_written(tabs@.len()));
    (o, w)
}

/// `order_of`, and where the tables start.
pub fn order_exec(pred: &XExpr, tabs: &Vec<Tab>, at: &Vec<usize>, Ghost(q): Ghost<SStage>) -> (r: Option<Vec<usize>>)
    requires
        q.pred == rv(*pred),
        q.cap is None,
        width(schemas(tabs@)) <= usize::MAX,
        starts_ok(at@, schemas(tabs@)),
    ensures
        match r {
            None => order_of(q, schemas(tabs@)) is None,
            Some(o) => order_of(q, schemas(tabs@)) == Some(ints(o@)),
        },
{
    reveal(order_of);
    let ghost ss = schemas(tabs@);
    let (mut b, first) = as_written_exec(pred, tabs, at);
    let mut w = first;
    let mut n = 0;
    while n < tabs.len()
        invariant
            n <= tabs@.len(),
            ss == schemas(tabs@),
            starts_ok(at@, ss),
            ints(b@) == best_order(rv(*pred), ss, n as nat),
            w == wholes(rv(*pred), ss, ints(b@)),
        decreases tabs@.len() - n,
    {
        let (o, v) = from_table_exec(pred, tabs, at, n);
        if v < w {
            b = o;
            w = v;
        }
        n += 1;
    }
    if w >= first {
        None
    } else {
        Some(b)
    }
}

} // verus!
