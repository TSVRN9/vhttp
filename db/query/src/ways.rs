//! A condition such as `a IN (1, 5)` or `a = 1 OR b = 2` as several paths: one for each value, or for each side of the OR, if every one of
//! them fixes a column that the condition without it does not. What they lead to is read, brought in the order of the primary key and read
//! once, as PostgreSQL's bitmap OR does.
use crate::ast::*;
use crate::eval::*;
use crate::plan::*;
#[cfg(verus_only)]
use crate::ixscan::{keys_of, rising};
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

// ---- the choice ----

/// One of these is true if `e` is.
pub open spec fn choices(e: SRExpr) -> Seq<SRExpr>
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::Or, a, b) => choices(*a) + choices(*b),
        RExpr::Among(x, vs) => if *x is Col && vs.len() > 0 {
            vs.map_values(|v: SVal| is_one(*x, v))
        } else {
            seq![e]
        },
        _ => seq![e],
    }
}

/// `x = v`
pub open spec fn is_one(x: SRExpr, v: SVal) -> SRExpr {
    RExpr::Bin(BinOp::Eq, Box::new(x), Box::new(RExpr::Lit(v)))
}

/// There is something to choose from.
pub open spec fn several(e: SRExpr) -> bool {
    (e matches RExpr::Among(x, _) && *x is Col) || (e matches RExpr::Bin(o, _, _) && o is Or)
}

/// One of the first `n` columns.
pub open spec fn col_below(x: SRExpr, n: nat) -> bool {
    x matches RExpr::Col(c) && c < n
}

/// A column compared with NULL, or sought in an empty list: never true, and no error.
pub open spec fn dead(d: SRExpr, n: nat) -> bool {
    match d {
        RExpr::Bin(o, l, r) => compares(o) && col_below(*l, n) && *r == RExpr::<Seq<u8>, Seq<SVal>>::Lit(Val::Null),
        RExpr::Among(x, vs) => col_below(*x, n) && vs.len() == 0,
        _ => false,
    }
}

/// The columns that a condition on `sc` can speak of: those of the row before, and its own.
pub open spec fn width_at(row: SRow, sc: SSchema) -> nat {
    row.len() + sc.cols.len()
}

/// The path to the rows without a primary key: there are none.
pub open spec fn nowhere() -> SPath {
    SPath { ix: None, lo: Seq::empty(), hi: seq![Val::Null] }
}

/// The path to the rows of the choice `d`.
pub open spec fn way(d: SRExpr, pred: SRExpr, row: SRow, sc: SSchema) -> SPath {
    if dead(d, width_at(row, sc)) {
        nowhere()
    } else {
        one_path(narrowed(d, pred), row, sc)
    }
}

/// It fixes a column, and is better than the path without the choice, whose score is `s0`. An AND that is not true can hide an error, so
/// it is no choice.
pub open spec fn good_way(d: SRExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat) -> bool {
    let p = way(d, pred, row, sc);
    dead(d, width_at(row, sc)) || (!is_and(d) && score_of(p) > s0 && fixed(p.lo, p.hi) > 0)
}

pub open spec fn ways(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema) -> Seq<SPath> {
    choices(c).map_values(|d: SRExpr| way(d, pred, row, sc))
}

pub open spec fn good_ways(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat) -> bool {
    forall|i: int| 0 <= i < choices(c).len() ==> good_way(#[trigger] choices(c)[i], pred, row, sc, s0)
}

/// The first conjunct of `c` that has only good choices.
pub open spec fn split(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat) -> Option<SRExpr>
    decreases c,
{
    match c {
        RExpr::Bin(BinOp::And, a, b) => match split(*a, pred, row, sc, s0) {
            Some(x) => Some(x),
            None => split(*b, pred, row, sc, s0),
        },
        _ => if several(c) && good_ways(c, pred, row, sc, s0) {
            Some(c)
        } else {
            None
        },
    }
}

/// How a scan reads the table `sc`, for the rows `row` of the tables before it: by the best path, or by one for each of the choices that
/// a conjunct gives, if each is better. The primary key fixed whole is as good as can be.
#[verifier::opaque]
pub open spec fn plan(pred: SRExpr, row: SRow, sc: SSchema) -> Seq<SPath> {
    let p = one_path(pred, row, sc);
    if p.ix is None && fixed(p.lo, p.hi) >= sc.pk.len() {
        seq![p]
    } else {
        match split(pred, pred, row, sc, score_of(p)) {
            None => seq![p],
            Some(c) => ways(c, pred, row, sc),
        }
    }
}

/// The most paths that `plan` gives, whatever the row.
pub open spec fn most_ways(c: SRExpr) -> nat
    decreases c,
{
    match c {
        RExpr::Bin(BinOp::And, a, b) => most(most_ways(*a), most_ways(*b)),
        _ => most(1, choices(c).len()),
    }
}

proof fn lemma_split_len(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat)
    ensures
        split(c, pred, row, sc, s0) matches Some(x) ==> choices(x).len() <= most_ways(c),
    decreases c,
{
    if let RExpr::Bin(BinOp::And, a, b) = c {
        lemma_split_len(*a, pred, row, sc, s0);
        lemma_split_len(*b, pred, row, sc, s0);
    }
}

pub proof fn lemma_most_ways(pred: SRExpr, row: SRow, sc: SSchema)
    ensures
        plan(pred, row, sc).len() <= most_ways(pred),
        1 <= most_ways(pred),
{
    reveal(plan);
    lemma_split_len(pred, pred, row, sc, score_of(one_path(pred, row, sc)));
    lemma_one_way(pred);
}

proof fn lemma_one_way(c: SRExpr)
    ensures
        1 <= most_ways(c),
    decreases c,
{
    if let RExpr::Bin(BinOp::And, a, b) = c {
        lemma_one_way(*a);
    }
}

pub open spec fn path_fits(p: SPath, sc: SSchema) -> bool {
    &&& p.ix matches Some(j) ==> 0 <= j < sc.idx.len()
    &&& p.lo.len() <= path_cols(p, sc).len()
    &&& p.hi.len() <= path_cols(p, sc).len()
}

// ---- its code ----

/// `plan`: one path, or those of the choices of a conjunct.
pub enum Plan<'a> {
    One(Path),
    Many(&'a XExpr<'a>),
}

/// `is_one` of a column
pub fn one_of<'a>(c: usize, v: &Value) -> (r: XExpr<'a>)
    ensures
        rv(r) == is_one(RExpr::Col(c), v@),
{
    proof {
        reveal_with_fuel(rv, 3);
    }
    RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(v.copy())))
}

fn dead_exec(d: &XExpr, row: &Row, sc: &Schema) -> (r: bool)
    ensures
        r == dead(rv(*d), width_at(vals(row@), sc@)),
{
    proof {
        reveal_with_fuel(rv, 3);
    }
    match d {
        RExpr::Bin(o, l, x) => matches!(o, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) && matches!(&**x, RExpr::Lit(Val::Null))
            && col_at(l, row, sc),
        RExpr::Among(x, vs) => vs.len() == 0 && col_at(x, row, sc),
        _ => false,
    }
}

/// `col_below`
fn col_at(x: &XExpr, row: &Row, sc: &Schema) -> (r: bool)
    ensures
        r == col_below(rv(*x), width_at(vals(row@), sc@)),
{
    match x {
        RExpr::Col(c) => *c < row.len() || *c - row.len() < sc.cols.len(),
        _ => false,
    }
}

/// `way`; `None` is the path to nowhere.
pub fn way_exec(d: &XExpr, pred: &XExpr, row: &Row, sc: &Schema) -> (r: Option<Path>)
    requires
        schema_wf(sc@),
    ensures
        match r {
            None => dead(rv(*d), width_at(vals(row@), sc@)),
            Some(p) => !dead(rv(*d), width_at(vals(row@), sc@)) && p@ == way(rv(*d), rv(*pred), vals(row@), sc@) && path_fits(p@, sc@),
        },
        sound_way(rv(*d), rv(*pred), vals(row@), sc@),
{
    if dead_exec(d, row, sc) {
        None
    } else {
        Some(choose_path(Cond { more: Some(d), pred }, row, sc))
    }
}

fn good_exec(d: &XExpr, pred: &XExpr, row: &Row, sc: &Schema, s0: usize) -> (r: bool)
    requires
        schema_wf(sc@),
    ensures
        r == good_way(rv(*d), rv(*pred), vals(row@), sc@, s0 as nat),
        sound_way(rv(*d), rv(*pred), vals(row@), sc@),
{
    match way_exec(d, pred, row, sc) {
        None => true,
        Some(p) => {
            let (s, whole) = path_score(&p, sc);
            !matches!(d, RExpr::Bin(BinOp::And, _, _)) && s > s0 && whole > 0
        },
    }
}

pub open spec fn sound_ways(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema) -> bool {
    forall|i: int| 0 <= i < choices(c).len() ==> sound_way(#[trigger] choices(c)[i], pred, row, sc)
}

/// `good_ways`
fn all_good(c: &XExpr, pred: &XExpr, row: &Row, sc: &Schema, s0: usize) -> (r: bool)
    requires
        schema_wf(sc@),
    ensures
        r == good_ways(rv(*c), rv(*pred), vals(row@), sc@, s0 as nat),
        r ==> sound_ways(rv(*c), rv(*pred), vals(row@), sc@),
    decreases c,
{
    hide(good_way);
    hide(sound_way);
    hide(schema_wf);
    let ghost cs = choices(rv(*c));
    match c {
        RExpr::Bin(BinOp::Or, a, b) => {
            let ghost ca = choices(rv(**a));
            let ghost cb = choices(rv(**b));
            let x = all_good(a, pred, row, sc, s0);
            if !x {
                proof {
                    let i = choose|i: int| 0 <= i < ca.len() && !good_way(#[trigger] ca[i], rv(*pred), vals(row@), sc@, s0 as nat);
                    assert(cs[i] == ca[i]);
                }
                return false;
            }
            let y = all_good(b, pred, row, sc, s0);
            proof {
                if !y {
                    let i = choose|i: int| 0 <= i < cb.len() && !good_way(#[trigger] cb[i], rv(*pred), vals(row@), sc@, s0 as nat);
                    assert(cs[ca.len() + i] == cb[i]);
                } else {
                    assert forall|i: int| 0 <= i < cs.len() implies good_way(#[trigger] cs[i], rv(*pred), vals(row@), sc@, s0 as nat) && sound_way(
                        cs[i],
                        rv(*pred),
                        vals(row@),
                        sc@,
                    ) by {
                        if i < ca.len() {
                            assert(cs[i] == ca[i]);
                        } else {
                            assert(cs[i] == cb[i - ca.len()]);
                        }
                    }
                }
            }
            y
        },
        RExpr::Among(x, vs) if matches!(&**x, RExpr::Col(_)) && vs.len() > 0 => {
            let col = match &**x {
                RExpr::Col(j) => *j,
                _ => 0,
            };
            assert(rv(**x) == RExpr::<Seq<u8>, Seq<SVal>>::Col(col));
            let mut i = 0;
            while i < vs.len()
                invariant
                    i <= vs@.len(),
                    schema_wf(sc@),
                    cs == choices(rv(*c)),
                    cs == vs@.map_values(|v: SVal| is_one(rv(**x), v)),
                    rv(**x) == RExpr::<Seq<u8>, Seq<SVal>>::Col(col),
                    forall|j: int|
                        0 <= j < i ==> good_way(#[trigger] cs[j], rv(*pred), vals(row@), sc@, s0 as nat) && sound_way(cs[j], rv(*pred), vals(row@), sc@),
                decreases vs@.len() - i,
            {
                let d = one_of(col, vs.at(i));
                assert(cs[i as int] == rv(d));
                if !good_exec(&d, pred, row, sc, s0) {
                    return false;
                }
                i += 1;
            }
            true
        },
        _ => {
            assert(cs =~= seq![rv(*c)]);
            let r = good_exec(c, pred, row, sc, s0);
            assert(cs[0] == rv(*c));
            r
        },
    }
}

/// `split` of an expression that runs, one step.
proof fn lemma_split_at(c: XExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat)
    ensures
        split(rv(c), pred, row, sc, s0) == match c {
            RExpr::Bin(BinOp::And, a, b) => match split(rv(*a), pred, row, sc, s0) {
                Some(x) => Some(x),
                None => split(rv(*b), pred, row, sc, s0),
            },
            _ => if several(rv(c)) && good_ways(rv(c), pred, row, sc, s0) {
                Some(rv(c))
            } else {
                None
            },
        },
        several(rv(c)) == match c {
            RExpr::Among(x, _) => *x is Col,
            RExpr::Bin(BinOp::Or, _, _) => true,
            _ => false,
        },
{
    hide(good_ways);
    if let RExpr::Among(x, _) = c {
        assert(rv(*x) is Col <==> *x is Col);
    }
}

/// `split`
fn split_exec<'a>(c: &'a XExpr<'a>, pred: &XExpr, row: &Row, sc: &Schema, s0: usize) -> (r: Option<&'a XExpr<'a>>)
    requires
        schema_wf(sc@),
    ensures
        match r {
            None => split(rv(*c), rv(*pred), vals(row@), sc@, s0 as nat) is None,
            Some(x) => split(rv(*c), rv(*pred), vals(row@), sc@, s0 as nat) == Some(rv(*x)) && sound_ways(rv(*x), rv(*pred), vals(row@), sc@),
        },
    decreases c,
{
    hide(schema_wf);
    hide(good_ways);
    hide(sound_ways);
    hide(split);
    hide(rv);
    proof {
        lemma_split_at(*c, rv(*pred), vals(row@), sc@, s0 as nat);
    }
    match c {
        RExpr::Bin(BinOp::And, a, b) => match split_exec(a, pred, row, sc, s0) {
            Some(x) => Some(x),
            None => split_exec(b, pred, row, sc, s0),
        },
        _ => {
            let some = match c {
                RExpr::Among(x, _) => matches!(&**x, RExpr::Col(_)),
                RExpr::Bin(BinOp::Or, _, _) => true,
                _ => false,
            };
            if some && all_good(c, pred, row, sc, s0) {
                Some(c)
            } else {
                None
            }
        },
    }
}

/// How many choices there are, two standing for more.
fn count(c: &XExpr) -> (r: usize)
    ensures
        r == if choices(rv(*c)).len() >= 2 {
            2
        } else {
            choices(rv(*c)).len()
        },
    decreases c,
{
    proof {
        reveal_with_fuel(rv, 3);
    }
    match c {
        RExpr::Bin(BinOp::Or, a, b) => {
            let n = count(a) + count(b);
            if n >= 2 {
                2
            } else {
                n
            }
        },
        RExpr::Among(x, vs) if matches!(&**x, RExpr::Col(_)) && vs.len() > 0 => if vs.len() >= 2 {
            2
        } else {
            vs.len()
        },
        _ => 1,
    }
}

/// The path of the only choice.
fn only(c: &XExpr, pred: &XExpr, row: &Row, sc: &Schema) -> (r: Path)
    requires
        schema_wf(sc@),
        choices(rv(*c)).len() == 1,
    ensures
        seq![r@] == ways(rv(*c), rv(*pred), vals(row@), sc@),
        path_fits(r@, sc@),
    decreases c,
{
    let ghost cs = choices(rv(*c));
    let ghost ps = ways(rv(*c), rv(*pred), vals(row@), sc@);
    match c {
        RExpr::Bin(BinOp::Or, a, b) => if count(a) == 1 {
            assert(cs =~= choices(rv(**a)));
            only(a, pred, row, sc)
        } else {
            assert(cs =~= choices(rv(**b)));
            only(b, pred, row, sc)
        },
        RExpr::Among(x, vs) if matches!(&**x, RExpr::Col(_)) && vs.len() > 0 => {
            let col = match &**x {
                RExpr::Col(j) => *j,
                _ => 0,
            };
            assert(rv(**x) == RExpr::<Seq<u8>, Seq<SVal>>::Col(col));
            let d = one_of(col, vs.at(0));
            assert(cs[0] == rv(d));
            let p = this_way(&d, pred, row, sc);
            assert(seq![p@] =~= ps);
            p
        },
        _ => {
            assert(cs[0] == rv(*c));
            let p = this_way(c, pred, row, sc);
            assert(seq![p@] =~= ps);
            p
        },
    }
}

/// `way`
fn this_way(d: &XExpr, pred: &XExpr, row: &Row, sc: &Schema) -> (r: Path)
    requires
        schema_wf(sc@),
    ensures
        r@ == way(rv(*d), rv(*pred), vals(row@), sc@),
        path_fits(r@, sc@),
{
    match way_exec(d, pred, row, sc) {
        Some(p) => p,
        None => {
            let mut hi: Row = Vec::new();
            hi.push(Val::Null);
            let lo: Row = Vec::new();
            let p = Path { ix: None, lo, hi };
            assert(p@.lo =~= nowhere().lo);
            assert(p@.hi =~= nowhere().hi);
            p
        },
    }
}

/// `plan`
#[verifier::spinoff_prover]
pub fn choose_plan<'a>(pred: &'a XExpr<'a>, row: &Row, sc: &Schema) -> (r: Plan<'a>)
    requires
        schema_wf(sc@),
    ensures
        plan_sound(rv(*pred), vals(row@), sc@),
        match r {
            Plan::One(p) => plan(rv(*pred), vals(row@), sc@) == seq![p@] && path_fits(p@, sc@),
            Plan::Many(c) => plan(rv(*pred), vals(row@), sc@) == ways(rv(*c), rv(*pred), vals(row@), sc@) && choices(rv(*c)).len() != 1,
        },
{
    hide(schema_wf);
    hide(path_sound);
    hide(split);
    hide(one_path);
    proof {
        reveal(plan);
        reveal(plan_sound);
    }
    let p = choose_path(Cond { more: None, pred }, row, sc);
    proof {
        reveal(path_sound);
    }
    let (s, whole) = path_score(&p, sc);
    if p.ix.is_none() && whole >= sc.pk.len() {
        return Plan::One(p);
    }
    match split_exec(pred, pred, row, sc, s) {
        None => Plan::One(p),
        Some(c) => if count(c) == 1 {
            Plan::One(only(c, pred, row, sc))
        } else {
            Plan::Many(c)
        },
    }
}

/// A row with a primary key is somewhere.
pub proof fn lemma_not_nowhere(sc: SSchema, r: SRow)
    requires
        schema_wf(sc),
        row_ok(sc, r),
    ensures
        !inside(nowhere(), sc, r),
{
    assert(sc.cols[sc.pk[0] as int].not_null);
    crate::refs::lemma_cell(sc.cols, r, sc.pk[0] as int);
    let (h, k) = (nowhere().hi, key_of(sc, r));
    assert(k[0] == r[sc.pk[0] as int]);
    lemma_val_eq(h[0], k[0]);
}

// ---- it is harmless ----

pub open spec fn is_and(e: SRExpr) -> bool {
    e matches RExpr::Bin(o, _, _) && o is And
}

pub open spec fn fails(e: SRExpr, full: SRow) -> bool {
    holds(e, full) == Ok::<bool, SqlErr>(false)
}

/// If no choice holds, neither does the whole.
proof fn lemma_choices(c: SRExpr, full: SRow)
    requires
        forall|i: int| 0 <= i < choices(c).len() ==> !is_and(#[trigger] choices(c)[i]) && fails(choices(c)[i], full),
    ensures
        eval(c, full) == Ok::<SVal, SqlErr>(Val::Null) || eval(c, full) == Ok::<SVal, SqlErr>(Val::Bool(false)),
    decreases c,
{
    match c {
        RExpr::Bin(BinOp::Or, a, b) => {
            let (s, t) = (choices(*a), choices(*b));
            assert forall|i: int| 0 <= i < s.len() implies !is_and(#[trigger] s[i]) && fails(s[i], full) by {
                assert(choices(c)[i] == s[i]);
            }
            assert forall|i: int| 0 <= i < t.len() implies !is_and(#[trigger] t[i]) && fails(t[i], full) by {
                assert(choices(c)[s.len() + i] == t[i]);
            }
            lemma_choices(*a, full);
            lemma_choices(*b, full);
        },
        RExpr::Among(x, vs) if *x is Col && vs.len() > 0 => {
            assert(choices(c)[0] == is_one(*x, vs[0]));
            assert(eval(*x, full) is Ok);
            let v = eval(*x, full)->Ok_0;
            assert forall|i: int| 0 <= i < vs.len() && !(v is Null) implies #[trigger] vs[i] != v by {
                assert(choices(c)[i] == is_one(*x, vs[i]));
                assert(eval(RExpr::<Seq<u8>, Seq<SVal>>::Lit(vs[i]), full) == Ok::<SVal, SqlErr>(vs[i]));
                lemma_val_eq(v, vs[i]);
            }
        },
        _ => {
            assert(choices(c)[0] == c);
        },
    }
}

proof fn lemma_split_fails(c: SRExpr, pred: SRExpr, row: SRow, sc: SSchema, s0: nat, full: SRow)
    ensures
        split(c, pred, row, sc, s0) matches Some(x) ==> !is_and(x) && good_ways(x, pred, row, sc, s0) && (fails(x, full) ==> fails(c, full)),
    decreases c,
{
    if let RExpr::Bin(BinOp::And, a, b) = c {
        lemma_split_fails(*a, pred, row, sc, s0, full);
        lemma_split_fails(*b, pred, row, sc, s0, full);
    }
}

pub open spec fn sound_way(d: SRExpr, pred: SRExpr, row: SRow, sc: SSchema) -> bool {
    dead(d, width_at(row, sc)) || path_sound(way(d, pred, row, sc), narrowed(d, pred), row, sc)
}

/// Each path is sound for its choice: the code that finds the paths says so.
#[verifier::opaque]
pub open spec fn plan_sound(pred: SRExpr, row: SRow, sc: SSchema) -> bool {
    let p = one_path(pred, row, sc);
    &&& path_sound(p, pred, row, sc)
    &&& p.ix is None && fixed(p.lo, p.hi) >= sc.pk.len() || (split(pred, pred, row, sc, score_of(p)) matches Some(c) ==> forall|i: int|
        0 <= i < choices(c).len() ==> sound_way(#[trigger] choices(c)[i], pred, row, sc))
}

/// A row that no path leads to makes the condition false.
pub proof fn lemma_outside_ways(pred: SRExpr, w: SRow, sc: SSchema, r: SRow)
    requires
        schema_wf(sc),
        row_ok(sc, r),
        plan_sound(pred, w, sc),
        forall|i: int| 0 <= i < plan(pred, w, sc).len() ==> !inside(#[trigger] plan(pred, w, sc)[i], sc, r),
    ensures
        kills(pred, w + r),
{
    reveal(plan);
    reveal(plan_sound);
    let p = one_path(pred, w, sc);
    let ps = plan(pred, w, sc);
    let c = split(pred, pred, w, sc, score_of(p));
    if p.ix is None && fixed(p.lo, p.hi) >= sc.pk.len() || c is None {
        assert(ps[0] == p);
        lemma_outside(pred, w, sc, p, r);
    } else {
        let c = c->Some_0;
        let cs = choices(c);
        lemma_split_fails(pred, pred, w, sc, score_of(p), w + r);
        assert forall|i: int| 0 <= i < cs.len() implies dead(#[trigger] cs[i], width_at(w, sc)) || kills(narrowed(cs[i], pred), w + r) by {
            assert(ps[i] == way(cs[i], pred, w, sc));
            if !dead(cs[i], width_at(w, sc)) {
                assert(sound_way(cs[i], pred, w, sc));
                lemma_outside(narrowed(cs[i], pred), w, sc, ps[i], r);
            }
        }
        assert forall|full: SRow| #[trigger] ext(w + r, full) implies fails(pred, full) by {
            lemma_split_fails(pred, pred, w, sc, score_of(p), full);
            if !fails(pred, full) {
                assert forall|i: int| 0 <= i < cs.len() implies !is_and(#[trigger] cs[i]) && fails(cs[i], full) by {
                    assert(good_way(cs[i], pred, w, sc, score_of(p)));
                    if dead(cs[i], width_at(w, sc)) {
                        lemma_dead(cs[i], width_at(w, sc), full);
                    } else {
                        assert(fails(narrowed(cs[i], pred), full));
                    }
                }
                lemma_choices(c, full);
            }
        }
    }
}

proof fn lemma_dead(d: SRExpr, n: nat, full: SRow)
    requires
        dead(d, n),
        n <= full.len(),
    ensures
        fails(d, full),
        !is_and(d),
{
    assert(eval(RExpr::<Seq<u8>, Seq<SVal>>::Lit(Val::Null), full) == Ok::<SVal, SqlErr>(Val::Null));
    match d {
        RExpr::Bin(_, l, _) => {
            assert(eval(*l, full) is Ok);
        },
        RExpr::Among(x, _) => {
            assert(eval(*x, full) is Ok);
        },
        _ => {},
    }
}

// ---- the rows of several paths ----

pub open spec fn inside_any(ps: Seq<SPath>, sc: SSchema, r: SRow) -> bool {
    exists|i: int| 0 <= i < ps.len() && inside(#[trigger] ps[i], sc, r)
}

/// The rows that a path leads to, in primary-key order.
pub open spec fn wanted_any(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> Seq<SRow>
    decreases rs.len(),
{
    if rs.len() == 0 {
        rs
    } else if inside_any(ps, sc, rs[0]) {
        seq![rs[0]] + wanted_any(ps, sc, rs.skip(1))
    } else {
        wanted_any(ps, sc, rs.skip(1))
    }
}

pub proof fn lemma_any_one(p: SPath, sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted_any(seq![p], sc, rs) == wanted(p, sc, rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_any_one(p, sc, rs.skip(1));
        assert(seq![p][0] == p);
        assert(inside_any(seq![p], sc, rs[0]) <==> inside(p, sc, rs[0]));
    }
}

/// They are rows of the table, in its order.
pub proof fn lemma_any_from(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, l: int) -> (i: int)
    requires
        0 <= l < wanted_any(ps, sc, rs).len(),
    ensures
        l <= i < rs.len(),
        wanted_any(ps, sc, rs)[l] == rs[i],
        inside_any(ps, sc, rs[i]),
    decreases rs.len(),
{
    if inside_any(ps, sc, rs[0]) {
        if l == 0 {
            0
        } else {
            1 + lemma_any_from(ps, sc, rs.skip(1), l - 1)
        }
    } else {
        1 + lemma_any_from(ps, sc, rs.skip(1), l)
    }
}

pub proof fn lemma_any_has(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, i: int) -> (l: int)
    requires
        0 <= i < rs.len(),
        inside_any(ps, sc, rs[i]),
    ensures
        0 <= l < wanted_any(ps, sc, rs).len(),
        wanted_any(ps, sc, rs)[l] == rs[i],
    decreases rs.len(),
{
    if i == 0 {
        0
    } else {
        assert(rs.skip(1)[i - 1] == rs[i]);
        let l = lemma_any_has(ps, sc, rs.skip(1), i - 1);
        if inside_any(ps, sc, rs[0]) {
            l + 1
        } else {
            l
        }
    }
}

pub proof fn lemma_any_len(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted_any(ps, sc, rs).len() <= rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_any_len(ps, sc, rs.skip(1));
    }
}

pub proof fn lemma_any_sorted(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    requires
        sorted_rows(sc, rs),
    ensures
        sorted_rows(sc, wanted_any(ps, sc, rs)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.skip(1);
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies row_lt(key_of(sc, #[trigger] t[i]), key_of(sc, #[trigger] t[j])) by {
            assert(t[i] == rs[i + 1] && t[j] == rs[j + 1]);
        }
        lemma_any_sorted(ps, sc, t);
        let (s, u) = (wanted_any(ps, sc, rs), wanted_any(ps, sc, t));
        if inside_any(ps, sc, rs[0]) {
            assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(key_of(sc, #[trigger] s[i]), key_of(sc, #[trigger] s[j])) by {
                assert(s[j] == u[j - 1]);
                if i == 0 {
                    let a = lemma_any_from(ps, sc, t, j - 1);
                    assert(t[a] == rs[a + 1]);
                } else {
                    assert(s[i] == u[i - 1]);
                }
            }
        }
    }
}

/// They give all there is.
pub proof fn lemma_any_steps(q: SStage, acc: Acc, w: SRow, t: STable, rs: Seq<SRow>, ts: Seq<Seq<SRow>>)
    requires
        schema_wf(t.schema),
        forall|i: int| 0 <= i < rs.len() ==> row_ok(t.schema, #[trigger] rs[i]),
        plan_sound(q.pred, w, t.schema),
        ts.len() > 0,
    ensures
        steps(q, acc, cross_rows(w, rs, ts)) == steps(q, acc, cross_rows(w, wanted_any(plan(q.pred, w, t.schema), t.schema, rs), ts)),
    decreases rs.len(),
{
    let sc = t.schema;
    let ps = plan(q.pred, w, sc);
    if rs.len() > 0 {
        let one = cross(w + rs[0], ts.skip(1));
        let rest = rs.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies row_ok(sc, #[trigger] rest[i]) by {
            assert(rest[i] == rs[i + 1]);
        }
        lemma_steps_add(q, acc, one, cross_rows(w, rest, ts));
        lemma_any_steps(q, steps(q, acc, one), w, t, rest, ts);
        assert(row_ok(sc, rs[0]));
        if inside_any(ps, sc, rs[0]) {
            let s = wanted_any(ps, sc, rs);
            assert(s[0] == rs[0]);
            assert(s.skip(1) =~= wanted_any(ps, sc, rest));
            lemma_steps_add(q, acc, one, cross_rows(w, wanted_any(ps, sc, rest), ts));
        } else {
            lemma_outside_ways(q.pred, w, sc, rs[0]);
            lemma_cross_killed(q, acc, w + rs[0], ts.skip(1));
        }
    }
}

// ---- their primary keys ----

/// The keys that the paths lead to, one path after the other: a row that two lead to is there twice.
pub open spec fn listed(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> Seq<SRow>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        listed(ps.drop_last(), sc, rs) + keys_of(sc, wanted(ps.last(), sc, rs))
    }
}

pub proof fn lemma_listed_add(ps: Seq<SPath>, qs: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        listed(ps + qs, sc, rs) == listed(ps, sc, rs) + listed(qs, sc, rs),
    decreases qs.len(),
{
    if qs.len() == 0 {
        assert(ps + qs =~= ps);
        assert(listed(ps, sc, rs) + listed(qs, sc, rs) =~= listed(ps, sc, rs));
    } else {
        lemma_listed_add(ps, qs.drop_last(), sc, rs);
        assert((ps + qs).drop_last() =~= ps + qs.drop_last());
        assert((ps + qs).last() == qs.last());
        assert(listed(ps + qs, sc, rs) =~= listed(ps, sc, rs) + listed(qs, sc, rs));
    }
}

/// A listed key is that of a row wanted.
pub proof fn lemma_listed_is(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, k: SRow)
    ensures
        listed(ps, sc, rs).contains(k) <==> keys_of(sc, wanted_any(ps, sc, rs)).contains(k),
{
    if listed(ps, sc, rs).contains(k) {
        let j = lemma_listed_from(ps, sc, rs, k);
        let l = lemma_any_has(ps, sc, rs, j);
        assert(keys_of(sc, wanted_any(ps, sc, rs))[l] == k);
    }
    if keys_of(sc, wanted_any(ps, sc, rs)).contains(k) {
        let l = choose|l: int| 0 <= l < wanted_any(ps, sc, rs).len() && keys_of(sc, wanted_any(ps, sc, rs))[l] == k;
        let j = lemma_any_from(ps, sc, rs, l);
        let i = choose|i: int| 0 <= i < ps.len() && inside(#[trigger] ps[i], sc, rs[j]);
        lemma_listed_has(ps, sc, rs, i, j);
    }
}

proof fn lemma_listed_from(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, k: SRow) -> (j: int)
    requires
        listed(ps, sc, rs).contains(k),
    ensures
        0 <= j < rs.len(),
        key_of(sc, rs[j]) == k,
        inside_any(ps, sc, rs[j]),
    decreases ps.len(),
{
    let (a, p) = (listed(ps.drop_last(), sc, rs), ps.last());
    let s = listed(ps, sc, rs);
    let i = choose|i: int| 0 <= i < s.len() && s[i] == k;
    if i < a.len() {
        assert(a[i] == k);
        let j = lemma_listed_from(ps.drop_last(), sc, rs, k);
        let x = choose|x: int| 0 <= x < ps.drop_last().len() && inside(#[trigger] ps.drop_last()[x], sc, rs[j]);
        assert(ps[x] == ps.drop_last()[x]);
        j
    } else {
        let j = lemma_wanted_from(p, sc, rs, i - a.len());
        assert(ps[ps.len() - 1] == p);
        j
    }
}

proof fn lemma_listed_has(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, i: int, j: int)
    requires
        0 <= i < ps.len(),
        0 <= j < rs.len(),
        inside(ps[i], sc, rs[j]),
    ensures
        listed(ps, sc, rs).contains(key_of(sc, rs[j])),
    decreases ps.len(),
{
    let k = key_of(sc, rs[j]);
    let a = listed(ps.drop_last(), sc, rs);
    let s = listed(ps, sc, rs);
    if i == ps.len() - 1 {
        let l = lemma_wanted_has(ps.last(), sc, rs, j);
        assert(s[a.len() + l] == k);
    } else {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_listed_has(ps.drop_last(), sc, rs, i, j);
        let x = choose|x: int| 0 <= x < a.len() && a[x] == k;
        assert(s[x] == k);
    }
}

/// The keys in order, each once.
pub proof fn lemma_listed_rising(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, ks: Seq<SRow>)
    requires
        sorted_rows(sc, rs),
        rising(ks),
        forall|k: SRow| #[trigger] ks.contains(k) <==> listed(ps, sc, rs).contains(k),
    ensures
        ks == keys_of(sc, wanted_any(ps, sc, rs)),
{
    let want = keys_of(sc, wanted_any(ps, sc, rs));
    lemma_any_sorted(ps, sc, rs);
    assert forall|i: int| 0 <= i < ks.len() implies want.contains(#[trigger] ks[i]) by {
        assert(ks.contains(ks[i]));
        lemma_listed_is(ps, sc, rs, ks[i]);
    }
    assert forall|i: int| 0 <= i < want.len() implies ks.contains(#[trigger] want[i]) by {
        assert(want.contains(want[i]));
        lemma_listed_is(ps, sc, rs, want[i]);
    }
    crate::ixscan::lemma_same_rising(ks, want);
}

// ---- cost ----

/// Reading the keys that `p` leads to: an entry for each and one more. By an index the bounds are cut, so a few more may be read, and those
/// kept are sorted.
pub open spec fn way_far(p: SPath, sc: SSchema, rs: Seq<SRow>) -> nat {
    if p.ix is Some {
        reached(p, sc, rs)
    } else {
        wanted(p, sc, rs).len()
    }
}

/// How many entries are read to find the rows, and how many comparisons bring the keys of each path in order.
pub open spec fn ways_far(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        ways_far(ps.drop_last(), sc, rs) + way_far(ps.last(), sc, rs)
    }
}

pub open spec fn ways_sorts(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        ways_sorts(ps.drop_last(), sc, rs) + if ps.last().ix is Some {
            sort_cost(wanted(ps.last(), sc, rs).len())
        } else {
            0
        }
    }
}

/// The keys of several paths, sorted, and those that are there twice dropped.
pub open spec fn ways_cost(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> Cost {
    let far = ways_far(ps, sc, rs);
    let k = listed(ps, sc, rs).len();
    Cost { reads: far + ps.len(), writes: 0, cmps: ways_sorts(ps, sc, rs) + sort_cost(k) + k, peak: far + 1 }
}

} // verus!
