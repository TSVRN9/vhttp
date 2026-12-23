//! A transaction run once more. Others have committed since it began, so what it was answered need not be right any more; it is if
//! its statements, run now, get the same answers. This asks nothing of the executor but its contract.
#[cfg(verus_only)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::script::*;
#[cfg(verus_only)]
use crate::sql::*;
use crate::stmt::*;
#[cfg(verus_only)]
use crate::text::*;
use db_query::ast::*;
use db_query::change::DbErr;
use db_query::exec::*;
use db_query::sem::*;
use db_query::val::*;
use db_txn::db::TxnDb;
use db_txn::store::VersionedStore;
use dbspec::seams::DbError;
use vstd::prelude::*;

verus! {

/// One statement and its answer, as code.
pub struct Again {
    pub sql: Vec<u8>,
    pub params: Vec<Value>,
    pub out: Result<Out, SqlErr>,
}

pub open spec fn out_view(r: Result<Out, SqlErr>) -> Res<SOut> {
    match r {
        Ok(o) => Ok(o@),
        Err(e) => Err(e),
    }
}

pub open spec fn is_said(a: Again, x: Said) -> bool {
    &&& a.sql@ == x.sql
    &&& vals(a.params@) == x.params
    &&& out_view(a.out) == x.out
}

/// The list is the script.
pub open spec fn is_script(l: Seq<Again>, s: Script) -> bool {
    &&& l.len() == s.len()
    &&& forall|i: int| 0 <= i < l.len() ==> is_said(#[trigger] l[i], s[i])
}

fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn same_val(a: &Value, b: &Value) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    match (a, b) {
        (Val::Null, Val::Null) => true,
        (Val::Bool(x), Val::Bool(y)) => *x == *y,
        (Val::Int(x), Val::Int(y)) => *x == *y,
        (Val::Text(x), Val::Text(y)) => same_bytes(x, y),
        _ => false,
    }
}

fn same_row(a: &Vec<Value>, b: &Vec<Value>) -> (r: bool)
    ensures
        r == (vals(a@) == vals(b@)),
{
    let ghost (x, y) = (vals(a@), vals(b@));
    if a.len() != b.len() {
        assert(x.len() != y.len());
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            x == vals(a@),
            y == vals(b@),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases a@.len() - i,
    {
        if !same_val(&a[i], &b[i]) {
            assert(x[i as int] != y[i as int]);
            return false;
        }
        i += 1;
    }
    assert(x =~= y);
    true
}

fn same_names(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> (r: bool)
    ensures
        r == (names(a@) == names(b@)),
{
    let ghost (x, y) = (names(a@), names(b@));
    if a.len() != b.len() {
        assert(x.len() != y.len());
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            x == names(a@),
            y == names(b@),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases a@.len() - i,
    {
        if !same_bytes(&a[i], &b[i]) {
            assert(x[i as int] != y[i as int]);
            return false;
        }
        i += 1;
    }
    assert(x =~= y);
    true
}

fn same_rows(a: &Vec<Vec<Value>>, b: &Vec<Vec<Value>>) -> (r: bool)
    ensures
        r == (rows(a@) == rows(b@)),
{
    let ghost (x, y) = (rows(a@), rows(b@));
    if a.len() != b.len() {
        assert(x.len() != y.len());
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            x == rows(a@),
            y == rows(b@),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases a@.len() - i,
    {
        if !same_row(&a[i], &b[i]) {
            assert(x[i as int] != y[i as int]);
            return false;
        }
        i += 1;
    }
    assert(x =~= y);
    true
}

fn same_out(a: &Out, b: &Out) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    match (a, b) {
        (Out::Done, Out::Done) => true,
        (Out::Count(x), Out::Count(y)) => *x == *y,
        (Out::Rows(n, x), Out::Rows(m, y)) => same_names(n, m) && same_rows(x, y),
        (Out::Returned(n, x), Out::Returned(m, y)) => same_names(n, m) && same_rows(x, y),
        _ => false,
    }
}

/// The names and rows of an answer.
fn copy_answer(n: &Vec<Vec<u8>>, x: &Vec<Vec<Value>>) -> (r: (Vec<Vec<u8>>, Vec<Vec<Value>>))
    ensures
        names(r.0@) == names(n@),
        rows(r.1@) == rows(x@),
{
    let mut m: Vec<Vec<u8>> = Vec::with_capacity(n.len());
    let mut i = 0;
    while i < n.len()
        invariant
            i == m@.len() <= n@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] m@[j]@ == n@[j]@,
        decreases n@.len() - i,
    {
        m.push(copy_bytes(n[i].as_slice()));
        i += 1;
    }
    let mut y: Vec<Vec<Value>> = Vec::with_capacity(x.len());
    let mut i = 0;
    while i < x.len()
        invariant
            i == y@.len() <= x@.len(),
            forall|j: int| 0 <= j < i ==> vals(#[trigger] y@[j]@) == vals(x@[j]@),
        decreases x@.len() - i,
    {
        y.push(copy_row(&x[i]));
        i += 1;
    }
    assert(names(m@) =~= names(n@));
    assert(rows(y@) =~= rows(x@));
    (m, y)
}

pub fn copy_out(a: &Out) -> (r: Out)
    ensures
        r@ == a@,
{
    match a {
        Out::Done => Out::Done,
        Out::Count(n) => Out::Count(*n),
        Out::Rows(n, x) => {
            let (m, y) = copy_answer(n, x);
            Out::Rows(m, y)
        },
        Out::Returned(n, x) => {
            let (m, y) = copy_answer(n, x);
            Out::Returned(m, y)
        },
    }
}

/// Once wrong, a script stays wrong.
proof fn lemma_run_stuck(db: SDb, s: Script, n: int)
    requires
        0 <= n <= s.len(),
        run(db, s.take(n)) is None,
    ensures
        run(db, s) is None,
    decreases s.len() - n,
{
    if n < s.len() {
        assert(s.take(n + 1).drop_last() =~= s.take(n));
        lemma_run_stuck(db, s, n + 1);
    } else {
        assert(s.take(n) =~= s);
    }
}

/// Runs the script `s` in the open transaction `t`, each statement once, up to the first whose answer is another. `false`: there is one.
pub fn again<S: VersionedStore>(db: &mut TxnDb<S>, t: u64, l: &Vec<Again>, Ghost(s): Ghost<Script>, toll: &mut Ghost<Toll>) -> (r: Result<bool, DbError>)
    requires
        old(db).inv(),
        !old(db).dead(),
        old(db).lent() is None,
        old(db).active(t as nat),
        is_rel(old(db).seen(t as nat)),
        is_script(l@, s),
    ensures
        final(db).inv(),
        !final(db).dead(),
        final(db).lent() is None,
        final(db).active(t as nat),
        rest(final(db), t as nat) == rest(old(db), t as nat),
        within(old(toll)@, final(toll)@, s.len(), run_cost(rel(old(db).seen(t as nat)), s)),
        ({
            let d = rel(old(db).seen(t as nat));
            let e = final(db).seen(t as nat);
            match r {
                Ok(true) => is_rel(e) && run(d, s) == Some(rel(e)),
                Ok(false) => run(d, s) is None,
                Err(e) => e is TooBig && some_too_long(d, s) || (e is Read || e is Corrupt) && old(db).faulty(),
            }
        }),
{
    let ghost d = rel(db.seen(t as nat));
    let mut i = 0;
    assert(s.take(0) =~= Seq::empty());
    while i < l.len()
        invariant
            is_script(l@, s),
            d == rel(old(db).seen(t as nat)),
            i <= l@.len(),
            db.inv(),
            !db.dead(),
            db.lent() is None,
            db.active(t as nat),
            rest(db, t as nat) == rest(old(db), t as nat),
            is_rel(db.seen(t as nat)),
            run(d, s.take(i as int)) == Some(rel(db.seen(t as nat))),
            within(old(toll)@, toll@, i as nat, run_cost(d, s.take(i as int))),
        decreases l@.len() - i,
    {
        let x = &l[i];
        let ghost y = s[i as int];
        let ghost m = rel(db.seen(t as nat));
        assert(is_said(l@[i as int], y));
        let (_, q) = read(&x.sql);
        let r = statement(db, t, &q, &x.params, matches!(x.out, Err(_)), Ghost(y.sql), toll);
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == y);
            lemma_run_cost(d, s, i + 1, old(toll)@, toll@);
            assert(rest(old(db), t as nat).faulty == old(db).faulty());
        }
        let ok = match (&r, &x.out) {
            (Err(DbErr::Store(e)), _) => {
                proof {
                    if e is TooBig {
                        assert(long_step(d, s, i as int));
                    }
                }
                return Err(*e);
            },
            (Ok(a), Ok(b)) => same_out(a, b),
            (Err(DbErr::Sql(a)), Err(b)) => *a == *b,
            _ => false,
        };
        if !ok {
            proof {
                assert(say(m, y) is None);
                lemma_run_stuck(d, s, i + 1);
            }
            return Ok(false);
        }
        i += 1;
    }
    proof {
        assert(s.take(i as int) =~= s);
    }
    Ok(true)
}

} // verus!
