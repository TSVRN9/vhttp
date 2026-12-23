//! What an open transaction keeps in memory of its statements and their answers, so that a COMMIT after others can run it again:
//! `weight`, a function of what was asked and answered and of nothing else. It is in bytes and no less than what the lists take:
//! 32 for each value and each string or list, the bytes of each string, and `HEAD` for each statement, which also covers that
//! the list of statements grows by doubling (`tests/crash.rs` compares with the sizes the compiler gives). The allocator's own
//! overhead is not in it.
use crate::again::*;
#[allow(unused_imports)]
use crate::script::*;
#[allow(unused_imports)]
use db_query::ast::*;
use db_query::exec::*;
#[allow(unused_imports)]
use db_query::sem::*;
use db_query::val::*;
use vstd::prelude::*;

verus! {

/// For a value, a string or a list, besides what is in it.
pub const CELL: usize = 32;

/// For a statement.
pub const HEAD: usize = 512;

pub open spec fn val_weight(v: SVal) -> nat {
    match v {
        Val::Text(s) => CELL as nat + s.len(),
        _ => CELL as nat,
    }
}

pub open spec fn row_weight(r: SRow) -> nat
    decreases r.len(),
{
    if r.len() == 0 {
        CELL as nat
    } else {
        row_weight(r.drop_last()) + val_weight(r.last())
    }
}

pub open spec fn rows_weight(rs: Seq<SRow>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        rows_weight(rs.drop_last()) + row_weight(rs.last())
    }
}

pub open spec fn names_weight(ns: Seq<Name>) -> nat
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        names_weight(ns.drop_last()) + CELL as nat + ns.last().len()
    }
}

pub open spec fn out_weight(o: Res<SOut>) -> nat {
    match o {
        Ok(SOut::Rows(n, r)) | Ok(SOut::Returned(n, r)) => names_weight(n) + rows_weight(r),
        _ => 0,
    }
}

pub open spec fn said_weight(x: Said) -> nat {
    HEAD as nat + x.sql.len() + row_weight(x.params) + out_weight(x.out)
}

/// What a transaction that said `s` keeps.
pub open spec fn weight(s: Script) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weight(s.drop_last()) + said_weight(s.last())
    }
}

pub proof fn lemma_weight(s: Script, x: Said)
    ensures
        weight(s.push(x)) == weight(s) + said_weight(x),
{
    assert(s.push(x).drop_last() =~= s);
}

/// What is left of `room` after `w`, or `None` if that is more.
pub open spec fn leaves(r: Option<usize>, room: usize, w: nat) -> bool {
    match r {
        Some(n) => n + w == room,
        None => w > room,
    }
}

fn less(room: usize, n: usize) -> (r: Option<usize>)
    ensures
        leaves(r, room, n as nat),
{
    if n <= room {
        Some(room - n)
    } else {
        None
    }
}

fn weigh_val(room: usize, v: &Value) -> (r: Option<usize>)
    ensures
        leaves(r, room, val_weight(v@)),
{
    let room = less(room, CELL)?;
    match v {
        Val::Text(s) => less(room, s.len()),
        _ => Some(room),
    }
}

fn weigh_row(room: usize, v: &Vec<Value>) -> (r: Option<usize>)
    ensures
        leaves(r, room, row_weight(vals(v@))),
{
    let ghost s = vals(v@);
    let mut left = less(room, CELL)?;
    let mut i = 0;
    assert(s.take(0).len() == 0);
    while i < v.len()
        invariant
            i <= v@.len(),
            s == vals(v@),
            left + row_weight(s.take(i as int)) == room,
        decreases v@.len() - i,
    {
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == v@[i as int]@);
            lemma_row_part(s, i + 1);
        }
        left = weigh_val(left, &v[i])?;
        i += 1;
    }
    assert(s.take(i as int) =~= s);
    Some(left)
}

proof fn lemma_row_part(s: SRow, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        row_weight(s.take(i)) <= row_weight(s),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_row_part(s, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

proof fn lemma_rows_part(s: Seq<SRow>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        rows_weight(s.take(i)) <= rows_weight(s),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_rows_part(s, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

proof fn lemma_names_part(s: Seq<Name>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        names_weight(s.take(i)) <= names_weight(s),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_names_part(s, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

fn weigh_rows(room: usize, v: &Vec<Vec<Value>>) -> (r: Option<usize>)
    ensures
        leaves(r, room, rows_weight(rows(v@))),
{
    let ghost s = rows(v@);
    let mut left = room;
    let mut i = 0;
    assert(s.take(0).len() == 0);
    while i < v.len()
        invariant
            i <= v@.len(),
            s == rows(v@),
            left + rows_weight(s.take(i as int)) == room,
        decreases v@.len() - i,
    {
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == vals(v@[i as int]@));
            lemma_rows_part(s, i + 1);
        }
        left = weigh_row(left, &v[i])?;
        i += 1;
    }
    assert(s.take(i as int) =~= s);
    Some(left)
}

fn weigh_names(room: usize, v: &Vec<Vec<u8>>) -> (r: Option<usize>)
    ensures
        leaves(r, room, names_weight(names(v@))),
{
    let ghost s = names(v@);
    let mut left = room;
    let mut i = 0;
    assert(s.take(0).len() == 0);
    while i < v.len()
        invariant
            i <= v@.len(),
            s == names(v@),
            left + names_weight(s.take(i as int)) == room,
        decreases v@.len() - i,
    {
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == v@[i as int]@);
            lemma_names_part(s, i + 1);
        }
        left = less(less(left, CELL)?, v[i].len())?;
        i += 1;
    }
    assert(s.take(i as int) =~= s);
    Some(left)
}

/// What is left of `room` when a statement and its answer are kept. Stops at the first thing that is too much.
pub fn weigh(room: usize, sql: &[u8], params: &Vec<Value>, out: &Result<&Out, SqlErr>, Ghost(x): Ghost<Said>) -> (r: Option<usize>)
    requires
        x.sql == sql@,
        x.params == vals(params@),
        x.out == (match *out {
            Ok(o) => Ok::<SOut, SqlErr>(o@),
            Err(e) => Err::<SOut, SqlErr>(e),
        }),
    ensures
        leaves(r, room, said_weight(x)),
{
    let left = less(less(room, HEAD)?, sql.len())?;
    let left = weigh_row(left, params)?;
    match out {
        Ok(Out::Rows(n, v)) | Ok(Out::Returned(n, v)) => weigh_rows(weigh_names(left, n)?, v),
        _ => Some(left),
    }
}

} // verus!
