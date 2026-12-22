//! SQL values and their total order (docs/db/query/semantics.md, "Values"). `Val<T>` is generic in the byte-string type so
//! that one definition serves both the executable value (`Value`, text in a `Vec<u8>`) and its view (`SVal`).
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub enum Val<T> {
    Null,
    Bool(bool),
    Int(i64),
    Text(T),
}

pub type Value = Val<Vec<u8>>;

pub type SVal = Val<Seq<u8>>;

/// A row, or a key: a sequence of values.
pub type SRow = Seq<SVal>;

impl View for Val<Vec<u8>> {
    type V = Val<Seq<u8>>;

    open spec fn view(&self) -> Val<Seq<u8>> {
        match *self {
            Val::Null => Val::Null,
            Val::Bool(b) => Val::Bool(b),
            Val::Int(i) => Val::Int(i),
            Val::Text(t) => Val::Text(t@),
        }
    }
}

/// The view of a row.
pub open spec fn vals(s: Seq<Value>) -> SRow {
    s.map_values(|v: Value| v@)
}

/// The view of a sequence of rows.
pub open spec fn rows(s: Seq<Vec<Value>>) -> Seq<SRow> {
    s.map_values(|r: Vec<Value>| vals(r@))
}

pub open spec fn int_cmp(a: int, b: int) -> Ordering {
    if a < b {
        Ordering::Less
    } else if a == b {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

pub open spec fn flip(o: Ordering) -> Ordering {
    match o {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

/// Lexicographic order of byte strings: a proper prefix comes first.
pub open spec fn bytes_cmp(a: Seq<u8>, b: Seq<u8>) -> Ordering
    decreases a.len(),
{
    if a.len() == 0 {
        int_cmp(0, b.len() as int)
    } else if b.len() == 0 {
        Ordering::Greater
    } else if a[0] != b[0] {
        int_cmp(a[0] as int, b[0] as int)
    } else {
        bytes_cmp(a.skip(1), b.skip(1))
    }
}

/// Position of a value's type in the total order: NULL, then booleans, integers, text.
pub open spec fn rank(v: SVal) -> int {
    match v {
        Val::Null => 0,
        Val::Bool(_) => 1,
        Val::Int(_) => 2,
        Val::Text(_) => 3,
    }
}

/// The total order of values that primary keys, ORDER BY and GROUP BY use (NULL equals NULL and comes first).
/// The SQL comparison operators are `sem::cmp_op`, where a NULL operand gives NULL.
pub open spec fn val_cmp(a: SVal, b: SVal) -> Ordering {
    match (a, b) {
        (Val::Bool(x), Val::Bool(y)) => int_cmp(if x { 1 } else { 0 }, if y { 1 } else { 0 }),
        (Val::Int(x), Val::Int(y)) => int_cmp(x as int, y as int),
        (Val::Text(x), Val::Text(y)) => bytes_cmp(x, y),
        _ => int_cmp(rank(a), rank(b)),
    }
}

/// Lexicographic order of rows: a proper prefix comes first.
pub open spec fn row_cmp(a: SRow, b: SRow) -> Ordering
    decreases a.len(),
{
    if a.len() == 0 {
        int_cmp(0, b.len() as int)
    } else if b.len() == 0 {
        Ordering::Greater
    } else if val_cmp(a[0], b[0]) != Ordering::Equal {
        val_cmp(a[0], b[0])
    } else {
        row_cmp(a.skip(1), b.skip(1))
    }
}

pub open spec fn row_lt(a: SRow, b: SRow) -> bool {
    row_cmp(a, b) == Ordering::Less
}

pub open spec fn bytes_lt(a: Seq<u8>, b: Seq<u8>) -> bool {
    bytes_cmp(a, b) == Ordering::Less
}

// ---- order laws ----

pub proof fn lemma_bytes_flip(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(b, a) == flip(bytes_cmp(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_bytes_flip(a.skip(1), b.skip(1));
    }
}

pub proof fn lemma_cons<A>(a: Seq<A>, b: Seq<A>)
    requires
        a.len() > 0,
        b.len() > 0,
        a[0] == b[0],
        a.skip(1) == b.skip(1),
    ensures
        a == b,
{
    assert(a.len() == a.skip(1).len() + 1);
    assert(b.len() == b.skip(1).len() + 1);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        if i > 0 {
            assert(a.skip(1)[i - 1] == a[i]);
            assert(b.skip(1)[i - 1] == b[i]);
        }
    }
    assert(a =~= b);
}

pub proof fn lemma_bytes_eq(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(a, b) == Ordering::Equal <==> a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        assert(a.len() == b.len() ==> a =~= b);
    } else {
        lemma_bytes_eq(a.skip(1), b.skip(1));
        if a[0] == b[0] && a.skip(1) == b.skip(1) {
            lemma_cons(a, b);
        }
    }
}

/// `<=` is transitive, and strictly so when either step is strict.
pub proof fn lemma_bytes_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        bytes_cmp(a, b) != Ordering::Greater,
        bytes_cmp(b, c) != Ordering::Greater,
    ensures
        bytes_cmp(a, c) != Ordering::Greater,
        bytes_lt(a, b) || bytes_lt(b, c) ==> bytes_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_bytes_trans(a.skip(1), b.skip(1), c.skip(1));
    }
}

pub proof fn lemma_val_flip(a: SVal, b: SVal)
    ensures
        val_cmp(b, a) == flip(val_cmp(a, b)),
{
    if let (Val::Text(x), Val::Text(y)) = (a, b) {
        lemma_bytes_flip(x, y);
    }
}

pub proof fn lemma_val_eq(a: SVal, b: SVal)
    ensures
        val_cmp(a, b) == Ordering::Equal <==> a == b,
{
    if let (Val::Text(x), Val::Text(y)) = (a, b) {
        lemma_bytes_eq(x, y);
    }
}

pub proof fn lemma_val_trans(a: SVal, b: SVal, c: SVal)
    requires
        val_cmp(a, b) != Ordering::Greater,
        val_cmp(b, c) != Ordering::Greater,
    ensures
        val_cmp(a, c) != Ordering::Greater,
        val_cmp(a, b) == Ordering::Less || val_cmp(b, c) == Ordering::Less ==> val_cmp(a, c) == Ordering::Less,
{
    if let (Val::Text(x), Val::Text(y)) = (a, b) {
        if let Val::Text(z) = c {
            lemma_bytes_trans(x, y, z);
        }
    }
}

pub proof fn lemma_row_flip(a: SRow, b: SRow)
    ensures
        row_cmp(b, a) == flip(row_cmp(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_val_flip(a[0], b[0]);
        lemma_row_flip(a.skip(1), b.skip(1));
    }
}

pub proof fn lemma_row_eq(a: SRow, b: SRow)
    ensures
        row_cmp(a, b) == Ordering::Equal <==> a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        assert(a.len() == b.len() ==> a =~= b);
    } else {
        lemma_val_eq(a[0], b[0]);
        lemma_row_eq(a.skip(1), b.skip(1));
        if a[0] == b[0] && a.skip(1) == b.skip(1) {
            lemma_cons(a, b);
        }
    }
}

pub proof fn lemma_row_trans(a: SRow, b: SRow, c: SRow)
    requires
        row_cmp(a, b) != Ordering::Greater,
        row_cmp(b, c) != Ordering::Greater,
    ensures
        row_cmp(a, c) != Ordering::Greater,
        row_lt(a, b) || row_lt(b, c) ==> row_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_val_trans(a[0], b[0], c[0]);
        lemma_val_eq(a[0], b[0]);
        lemma_val_eq(b[0], c[0]);
        lemma_val_eq(a[0], c[0]);
        if a[0] == b[0] && b[0] == c[0] {
            lemma_row_trans(a.skip(1), b.skip(1), c.skip(1));
        }
    }
}

// ---- executable versions ----

pub fn copy_bytes(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut r: Vec<u8> = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            r@ == s@.take(i as int),
        decreases s@.len() - i,
    {
        r.push(s[i]);
        i += 1;
        assert(r@ =~= s@.take(i as int));
    }
    assert(s@.take(i as int) =~= s@);
    r
}

impl Val<Vec<u8>> {
    pub fn copy(&self) -> (r: Value)
        ensures
            r@ == self@,
    {
        match self {
            Val::Null => Val::Null,
            Val::Bool(b) => Val::Bool(*b),
            Val::Int(i) => Val::Int(*i),
            Val::Text(t) => Val::Text(copy_bytes(t.as_slice())),
        }
    }
}

pub fn copy_row(s: &Vec<Value>) -> (r: Vec<Value>)
    ensures
        vals(r@) == vals(s@),
        r@.len() == s@.len(),
{
    let mut r: Vec<Value> = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j]@ == s@[j]@,
        decreases s@.len() - i,
    {
        r.push(s[i].copy());
        i += 1;
    }
    assert(vals(r@) =~= vals(s@));
    r
}

pub fn bytes_cmp_exec(a: &[u8], b: &[u8]) -> (r: Ordering)
    ensures
        r == bytes_cmp(a@, b@),
{
    let mut i = 0;
    assert(a@.skip(0) =~= a@);
    assert(b@.skip(0) =~= b@);
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            bytes_cmp(a@, b@) == bytes_cmp(a@.skip(i as int), b@.skip(i as int)),
        decreases a@.len() - i,
    {
        let x = a[i];
        let y = b[i];
        assert(a@.skip(i as int)[0] == x);
        assert(b@.skip(i as int)[0] == y);
        if x < y {
            return Ordering::Less;
        }
        if x > y {
            return Ordering::Greater;
        }
        assert(a@.skip(i as int).skip(1) =~= a@.skip(i + 1));
        assert(b@.skip(i as int).skip(1) =~= b@.skip(i + 1));
        i += 1;
    }
    if i < a.len() {
        Ordering::Greater
    } else if i < b.len() {
        Ordering::Less
    } else {
        Ordering::Equal
    }
}

fn rank_exec(v: &Value) -> (r: u8)
    ensures
        r == rank(v@),
{
    match v {
        Val::Null => 0,
        Val::Bool(_) => 1,
        Val::Int(_) => 2,
        Val::Text(_) => 3,
    }
}

pub fn val_cmp_exec(a: &Value, b: &Value) -> (r: Ordering)
    ensures
        r == val_cmp(a@, b@),
{
    match (a, b) {
        (Val::Bool(x), Val::Bool(y)) => {
            if *x == *y {
                Ordering::Equal
            } else if *y {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        },
        (Val::Int(x), Val::Int(y)) => {
            if *x < *y {
                Ordering::Less
            } else if *x == *y {
                Ordering::Equal
            } else {
                Ordering::Greater
            }
        },
        (Val::Text(x), Val::Text(y)) => bytes_cmp_exec(x.as_slice(), y.as_slice()),
        _ => {
            let x = rank_exec(a);
            let y = rank_exec(b);
            if x < y {
                Ordering::Less
            } else if x == y {
                Ordering::Equal
            } else {
                Ordering::Greater
            }
        },
    }
}

pub fn row_cmp_exec(a: &Vec<Value>, b: &Vec<Value>) -> (r: Ordering)
    ensures
        r == row_cmp(vals(a@), vals(b@)),
{
    let mut i = 0;
    let ghost x = vals(a@);
    let ghost y = vals(b@);
    assert(x.skip(0) =~= x);
    assert(y.skip(0) =~= y);
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            x == vals(a@),
            y == vals(b@),
            row_cmp(x, y) == row_cmp(x.skip(i as int), y.skip(i as int)),
        decreases a@.len() - i,
    {
        let c = val_cmp_exec(&a[i], &b[i]);
        assert(x.skip(i as int)[0] == a@[i as int]@);
        assert(y.skip(i as int)[0] == b@[i as int]@);
        assert(x.skip(i as int).skip(1) =~= x.skip(i + 1));
        assert(y.skip(i as int).skip(1) =~= y.skip(i + 1));
        match c {
            Ordering::Equal => {},
            _ => return c,
        }
        i += 1;
    }
    if i < a.len() {
        Ordering::Greater
    } else if i < b.len() {
        Ordering::Less
    } else {
        Ordering::Equal
    }
}

} // verus!
