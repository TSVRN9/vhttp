//! What a scan reads: the rows that its plan reaches, that no others matter, and the cost of nested loops over them.
#[cfg(verus_only)]
use crate::ast::Name;
#[cfg(verus_only)]
use crate::codec::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::map::Bytes;
#[cfg(verus_only)]
use crate::meter::*;
#[cfg(verus_only)]
use crate::plan::*;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::slots::*;
#[cfg(verus_only)]
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
#[cfg(verus_only)]
use crate::val::*;
#[cfg(verus_only)]
use crate::ways::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// What the path `p` orders a row by.
pub open spec fn path_key(p: SPath, sc: SSchema, r: SRow) -> SRow {
    match p.ix {
        None => key_of(sc, r),
        Some(j) => ix_vals(sc, sc.idx[j], r),
    }
}

/// The row is between the bounds of the path.
pub open spec fn inside(p: SPath, sc: SSchema, r: SRow) -> bool {
    row_cmp(p.lo, path_key(p, sc, r)) != Ordering::Greater && !past(p.hi, path_key(p, sc, r))
}

/// The rows between the bounds, in primary-key order: the ones that the path touches.
pub open spec fn wanted(p: SPath, sc: SSchema, rs: Seq<SRow>) -> Seq<SRow>
    decreases rs.len(),
{
    if rs.len() == 0 {
        rs
    } else if inside(p, sc, rs[0]) {
        seq![rs[0]] + wanted(p, sc, rs.skip(1))
    } else {
        wanted(p, sc, rs.skip(1))
    }
}

/// What an index sees of the bounds: their first `CUT` bytes. No row inside is missed, and with bounds of at most `CUT` bytes no other
/// is read (`lemma_near`).
pub open spec fn near(p: SPath, sc: SSchema, r: SRow) -> bool {
    let e = enc_vals(path_key(p, sc, r));
    bytes_cmp(front(enc_vals(p.lo)), e) != Ordering::Greater && !before(front(enc_vals(p.hi)), e)
}

/// How many rows an index scan reads the entries of.
pub open spec fn reached(p: SPath, sc: SSchema, rs: Seq<SRow>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        reached(p, sc, rs.skip(1)) + if near(p, sc, rs[0]) {
            1nat
        } else {
            0
        }
    }
}

/// `past` in terms of the bytes.
proof fn lemma_past_bytes(b: SRow, k: SRow)
    ensures
        past(b, k) <==> before(enc_vals(b), enc_vals(k)),
    decreases b.len(),
{
    let (c, s) = (enc_vals(b), enc_vals(k));
    if b.len() > 0 && k.len() > 0 {
        let (c1, s1) = (enc_vals(b.skip(1)), enc_vals(k.skip(1)));
        lemma_val_flip(b[0], k[0]);
        lemma_val_eq(b[0], k[0]);
        match val_cmp(b[0], k[0]) {
            Ordering::Less => {
                if !before(c, s) {
                    let z = lemma_not_before(c, s);
                    lemma_enc_val_order(b[0], k[0], c1 + z, s1);
                    assert(c + z =~= enc_val(b[0]) + (c1 + z));
                }
            },
            Ordering::Greater => {
                if before(c, s) {
                    lemma_before_lt(c, Seq::empty(), s);
                    assert(c + Seq::<u8>::empty() =~= c);
                    lemma_enc_val_order(k[0], b[0], s1, c1);
                    lemma_bytes_flip(c, s);
                }
            },
            Ordering::Equal => {
                lemma_past_bytes(b.skip(1), k.skip(1));
                lemma_before_prefix(enc_val(b[0]), c1, s1);
            },
        }
    }
}

proof fn lemma_before_prefix(p: Bytes, a: Bytes, b: Bytes)
    ensures
        before(p + a, p + b) <==> before(a, b),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + a =~= a);
        assert(p + b =~= b);
    } else {
        lemma_before_prefix(p.skip(1), a, b);
        assert((p + a).skip(1) =~= p.skip(1) + a);
        assert((p + b).skip(1) =~= p.skip(1) + b);
    }
}

pub proof fn lemma_near(p: SPath, sc: SSchema, r: SRow)
    ensures
        inside(p, sc, r) ==> near(p, sc, r),
        enc_vals(p.lo).len() <= CUT && enc_vals(p.hi).len() <= CUT ==> (near(p, sc, r) <==> inside(p, sc, r)),
{
    let k = path_key(p, sc, r);
    let (e, lo, hi) = (enc_vals(k), enc_vals(p.lo), enc_vals(p.hi));
    lemma_enc_cmp(p.lo, k);
    lemma_past_bytes(p.hi, k);
    lemma_cut_first(lo);
    lemma_cut_first(hi);
    if inside(p, sc, r) {
        lemma_bytes_trans(front(lo), lo, e);
        if before(front(hi), e) {
            let z = choose|z: Bytes| hi == #[trigger] (front(hi) + z);
            let y = lemma_not_before(hi, e);
            lemma_before_lt(front(hi), z + y, e);
            assert(hi + y =~= front(hi) + (z + y));
        }
    }
}

/// With bounds that are not cut the scan reads the entries of the rows it wants, and no others.
pub proof fn lemma_reached(p: SPath, sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted(p, sc, rs).len() <= reached(p, sc, rs) <= rs.len(),
        enc_vals(p.lo).len() <= CUT && enc_vals(p.hi).len() <= CUT ==> reached(p, sc, rs) == wanted(p, sc, rs).len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_near(p, sc, rs[0]);
        lemma_reached(p, sc, rs.skip(1));
    }
}

/// Different rows that are all `near` are no more than `reached`.
pub proof fn lemma_reached_most(p: SPath, sc: SSchema, rs: Seq<SRow>, a: int, s: Set<int>)
    requires
        0 <= a <= rs.len(),
        forall|i: int| #[trigger] s.contains(i) ==> a <= i < rs.len() && near(p, sc, rs[i]),
    ensures
        s.len() <= reached(p, sc, rs.skip(a)),
    decreases rs.len() - a,
{
    if a == rs.len() {
        assert(s =~= Set::empty());
    } else {
        let t = s.remove(a);
        assert(rs.skip(a)[0] == rs[a]);
        assert(rs.skip(a).skip(1) =~= rs.skip(a + 1));
        lemma_reached_most(p, sc, rs, a + 1, t);
    }
}

pub open spec fn rows_of(ts: Seq<STable>) -> Seq<Seq<SRow>> {
    ts.map_values(|t: STable| t.rows)
}

// ---- cost ----

/// The most that nested loops over the tables `ts` take, for the row `w` of the tables before them and what is kept so far
/// (`acc`: once LIMIT is reached, or an error is met, nothing more is read). By the primary key a scan reads the rows its bounds
/// allow and one entry more, and holds one row; by an index it reads the entries its bounds allow (`reached`) and one more, holds
/// the primary keys in them, sorts those of the rows inside, and reads each row. What is kept is not counted here.
pub open spec fn scan_cost(q: SStage, acc: Acc, w: SRow, ts: Seq<STable>) -> Cost
    decreases ts.len(), 1nat, 0nat,
{
    if ts.len() == 0 {
        free_of_charge()
    } else {
        let sc = ts[0].schema;
        let ps = plan(q.pred, w, sc);
        plan_cost(ps, sc, ts[0].rows, rows_cost(q, acc, w, wanted_any(ps, sc, ts[0].rows), ts))
    }
}

pub proof fn lemma_no_tables(q: SStage, acc: Acc, w: SRow, ts: Seq<STable>)
    ensures
        ts.len() == 0 ==> scan_cost(q, acc, w, ts) == free_of_charge(),
{
}

pub proof fn lemma_table_cost(q: SStage, acc: Acc, w: SRow, ts: Seq<STable>)
    requires
        ts.len() > 0,
    ensures
        scan_cost(q, acc, w, ts) == ({
            let ps = plan(q.pred, w, ts[0].schema);
            plan_cost(ps, ts[0].schema, ts[0].rows, rows_cost(q, acc, w, wanted_any(ps, ts[0].schema, ts[0].rows), ts))
        }),
{
}

/// What it costs to find the primary keys of the rows that the paths `ps` lead to. By one index `e` entries are read, and the `n` keys
/// wanted are sorted.
pub open spec fn keys_cost(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>) -> Cost {
    if ps.len() == 1 {
        let e = reached(ps[0], sc, rs);
        Cost { reads: e + 1, writes: 0, cmps: sort_cost(wanted(ps[0], sc, rs).len()), peak: e }
    } else {
        ways_cost(ps, sc, rs)
    }
}

/// The rows are read on the way, one more is asked for, and one is at hand.
pub open spec fn by_pk_cost(c: Cost) -> Cost {
    Cost { reads: 1 + c.reads, peak: 1 + c.peak, ..c }
}

/// The cost of a table given that of its rows, `c`. By the primary key they are read on the way.
pub open spec fn plan_cost(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>, c: Cost) -> Cost {
    if ps.len() == 1 && ps[0].ix is None {
        by_pk_cost(c)
    } else {
        let k = keys_cost(ps, sc, rs);
        Cost { reads: k.reads + c.reads, cmps: k.cmps + c.cmps, peak: k.peak + 1 + c.peak, ..c }
    }
}

/// The same for the rows `rs` of the first table: each is read, and joined with the tables after it.
pub open spec fn rows_cost(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, ts: Seq<STable>) -> Cost
    decreases ts.len(), 0nat, rs.len(),
{
    if ts.len() == 0 || rs.len() == 0 || full(q, acc) {
        free_of_charge()
    } else {
        let c = scan_cost(q, acc, w + rs[0], ts.skip(1));
        then(
            Cost { reads: 1 + c.reads, ..c },
            rows_cost(q, steps(q, acc, cross(w + rs[0], rows_of(ts.skip(1)))), w, rs.skip(1), ts),
        )
    }
}

pub proof fn lemma_no_cost(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, ts: Seq<STable>)
    requires
        rs.len() == 0 || full(q, acc),
    ensures
        rows_cost(q, acc, w, rs, ts) == free_of_charge(),
{
}

/// Reading writes nothing.
pub proof fn lemma_scan_free(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, ts: Seq<STable>)
    ensures
        rows_cost(q, acc, w, rs, ts).writes == 0,
{
    if ts.len() > 0 {
        lemma_rows_most(q, acc, w, rs, ts);
    }
}

pub proof fn lemma_row_cost(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, l: int, ts: Seq<STable>)
    requires
        ts.len() > 0,
        0 <= l < rs.len(),
        !full(q, acc),
    ensures
        rows_cost(q, acc, w, rs.skip(l), ts) == ({
            let c = scan_cost(q, acc, w + rs[l], ts.skip(1));
            then(
                Cost { reads: 1 + c.reads, ..c },
                rows_cost(q, steps(q, acc, cross(w + rs[l], rows_of(ts.skip(1)))), w, rs.skip(l + 1), ts),
            )
        }),
{
    assert(rs.skip(l)[0] == rs[l]);
    assert(rs.skip(l).skip(1) =~= rs.skip(l + 1));
}

// ---- nothing else matters ----

/// A row outside the bounds makes the condition false.
pub proof fn lemma_outside(pred: SRExpr, w: SRow, sc: SSchema, p: SPath, r: SRow)
    requires
        schema_wf(sc),
        row_ok(sc, r),
        path_sound(p, pred, w, sc),
        !inside(p, sc, r),
    ensures
        kills(pred, w + r),
{
    let k = path_key(p, sc, r);
    let cs = path_cols(p, sc);
    assert(leads(k, cs, r));
    assert(cols_in(sc, cs)) by {
        if let Some(j) = p.ix {
            assert forall|i: int| 0 <= i < cs.len() implies #[trigger] cs[i] < sc.cols.len() by {
                assert(sc.idx[j].cols[i] < sc.cols.len());
            }
        }
    }
    if row_cmp(p.lo, k) == Ordering::Greater {
        lemma_out_of_bounds(pred, w, sc, cs, false, p.lo, r, k);
    } else {
        lemma_out_of_bounds(pred, w, sc, cs, true, p.hi, r, k);
    }
}

/// The rows wanted are rows of the table, in its order.
pub proof fn lemma_wanted_from(p: SPath, sc: SSchema, rs: Seq<SRow>, l: int) -> (i: int)
    requires
        0 <= l < wanted(p, sc, rs).len(),
    ensures
        l <= i < rs.len(),
        wanted(p, sc, rs)[l] == rs[i],
        inside(p, sc, rs[i]),
    decreases rs.len(),
{
    if inside(p, sc, rs[0]) {
        if l == 0 {
            0
        } else {
            1 + lemma_wanted_from(p, sc, rs.skip(1), l - 1)
        }
    } else {
        1 + lemma_wanted_from(p, sc, rs.skip(1), l)
    }
}

pub proof fn lemma_wanted_has(p: SPath, sc: SSchema, rs: Seq<SRow>, i: int) -> (l: int)
    requires
        0 <= i < rs.len(),
        inside(p, sc, rs[i]),
    ensures
        0 <= l < wanted(p, sc, rs).len(),
        wanted(p, sc, rs)[l] == rs[i],
    decreases rs.len(),
{
    if i == 0 {
        0
    } else {
        assert(rs.skip(1)[i - 1] == rs[i]);
        let l = lemma_wanted_has(p, sc, rs.skip(1), i - 1);
        if inside(p, sc, rs[0]) {
            l + 1
        } else {
            l
        }
    }
}

pub proof fn lemma_wanted_len(p: SPath, sc: SSchema, rs: Seq<SRow>)
    ensures
        wanted(p, sc, rs).len() <= rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_wanted_len(p, sc, rs.skip(1));
    }
}

pub proof fn lemma_wanted_sorted(p: SPath, sc: SSchema, rs: Seq<SRow>)
    requires
        sorted_rows(sc, rs),
    ensures
        sorted_rows(sc, wanted(p, sc, rs)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.skip(1);
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies row_lt(key_of(sc, #[trigger] t[i]), key_of(sc, #[trigger] t[j])) by {
            assert(t[i] == rs[i + 1] && t[j] == rs[j + 1]);
        }
        lemma_wanted_sorted(p, sc, t);
        let (s, u) = (wanted(p, sc, rs), wanted(p, sc, t));
        if inside(p, sc, rs[0]) {
            assert forall|i: int, j: int| 0 <= i < j < s.len() implies row_lt(key_of(sc, #[trigger] s[i]), key_of(sc, #[trigger] s[j])) by {
                assert(s[j] == u[j - 1]);
                if i == 0 {
                    let a = lemma_wanted_from(p, sc, t, j - 1);
                    assert(t[a] == rs[a + 1]);
                } else {
                    assert(s[i] == u[i - 1]);
                }
            }
        }
    }
}

/// Rows from the front that are outside.
pub proof fn lemma_wanted_skip(p: SPath, sc: SSchema, rs: Seq<SRow>, i: int)
    requires
        0 <= i <= rs.len(),
        forall|j: int| 0 <= j < i ==> !inside(p, sc, #[trigger] rs[j]),
    ensures
        wanted(p, sc, rs) == wanted(p, sc, rs.skip(i)),
    decreases i,
{
    if i == 0 {
        assert(rs.skip(0) =~= rs);
    } else {
        assert(!inside(p, sc, rs[0]));
        assert forall|j: int| 0 <= j < i - 1 implies !inside(p, sc, #[trigger] rs.skip(1)[j]) by {
            assert(rs.skip(1)[j] == rs[j + 1]);
        }
        lemma_wanted_skip(p, sc, rs.skip(1), i - 1);
        assert(rs.skip(1).skip(i - 1) =~= rs.skip(i));
    }
}

// ---- in round numbers ----

/// Whatever the plan is, nested loops that scan every table whole are the worst: `n1 + n1 * n2 + n1 * n2 * n3 ...`, twice. With a condition
/// that gives `k` paths (`most_ways`) it is `k + 1` times: each may lead to the same rows.
pub open spec fn nested(k: nat, ts: Seq<STable>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        k * ts[0].rows.len() + k + ts[0].rows.len() + ts[0].rows.len() * nested(k, ts.skip(1))
    }
}

/// And of each table at most its primary keys are in memory, once for each path, never a product.
pub open spec fn table_sizes(k: nat, ts: Seq<STable>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        k * ts[0].rows.len() + 2 + table_sizes(k, ts.skip(1))
    }
}

proof fn lemma_far_most(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        ways_far(ps, sc, rs) <= ps.len() * rs.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_far_most(ps.drop_last(), sc, rs);
        lemma_reached(ps.last(), sc, rs);
        assert((ps.len() - 1) * rs.len() + rs.len() == ps.len() * rs.len()) by (nonlinear_arith);
    }
}

pub proof fn lemma_scan_most(q: SStage, acc: Acc, w: SRow, ts: Seq<STable>)
    ensures
        scan_cost(q, acc, w, ts).reads <= nested(most_ways(q.pred), ts),
        scan_cost(q, acc, w, ts).peak <= table_sizes(most_ways(q.pred), ts),
        scan_cost(q, acc, w, ts).writes == 0,
    decreases ts.len(), 1nat, 0nat,
{
    if ts.len() > 0 {
        let k = most_ways(q.pred);
        let (sc, rs) = (ts[0].schema, ts[0].rows);
        let ps = plan(q.pred, w, sc);
        let want = wanted_any(ps, sc, rs);
        lemma_most_ways(q.pred, w, sc);
        lemma_any_len(ps, sc, rs);
        lemma_far_most(ps, sc, rs);
        lemma_rows_most(q, acc, w, want, ts);
        if ps.len() == 1 {
            lemma_reached(ps[0], sc, rs);
        }
        assert(want.len() * nested(k, ts.skip(1)) <= rs.len() * nested(k, ts.skip(1))) by (nonlinear_arith)
            requires
                want.len() <= rs.len(),
        ;
        assert(ps.len() * rs.len() <= k * rs.len() && rs.len() <= k * rs.len()) by (nonlinear_arith)
            requires
                ps.len() <= k,
                1 <= k,
        ;
    }
}

proof fn lemma_rows_most(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, ts: Seq<STable>)
    requires
        ts.len() > 0,
    ensures
        rows_cost(q, acc, w, rs, ts).reads <= rs.len() + rs.len() * nested(most_ways(q.pred), ts.skip(1)),
        rows_cost(q, acc, w, rs, ts).peak <= table_sizes(most_ways(q.pred), ts.skip(1)),
        rows_cost(q, acc, w, rs, ts).writes == 0,
    decreases ts.len(), 0nat, rs.len(),
{
    let k = most_ways(q.pred);
    if rs.len() > 0 && !full(q, acc) {
        lemma_scan_most(q, acc, w + rs[0], ts.skip(1));
        lemma_rows_most(q, steps(q, acc, cross(w + rs[0], rows_of(ts.skip(1)))), w, rs.skip(1), ts);
        assert((rs.len() - 1) * nested(k, ts.skip(1)) + nested(k, ts.skip(1)) == rs.len() * nested(k, ts.skip(1))) by (nonlinear_arith);
    }
    assert(rs.len() * nested(k, ts.skip(1)) >= 0) by (nonlinear_arith);
}

proof fn lemma_fixed_two(lo: SRow, hi: SRow, k: SRow, l: SRow)
    requires
        fixed(lo, hi) >= k.len(),
        k.len() == l.len(),
        row_cmp(lo, k) != Ordering::Greater,
        !past(hi, k),
        row_cmp(lo, l) != Ordering::Greater,
        !past(hi, l),
    ensures
        k == l,
    decreases k.len(),
{
    if k.len() == 0 {
        assert(k =~= l);
    } else {
        lemma_val_eq(lo[0], hi[0]);
        lemma_val_eq(lo[0], k[0]);
        lemma_val_eq(lo[0], l[0]);
        lemma_fixed_two(lo.skip(1), hi.skip(1), k.skip(1), l.skip(1));
        lemma_cons(k, l);
    }
}

/// Finding a row by its whole primary key touches one row at most: so a join on the inner table's primary key reads at most two
/// entries for each outer row.
pub proof fn lemma_by_key(t: STable, p: SPath)
    requires
        table_wf(t),
        p.ix is None,
        fixed(p.lo, p.hi) >= t.schema.pk.len(),
    ensures
        wanted(p, t.schema, t.rows).len() <= 1,
{
    let (sc, s) = (t.schema, wanted(p, t.schema, t.rows));
    if s.len() > 1 {
        let i = lemma_wanted_from(p, sc, t.rows, 0);
        let j = lemma_wanted_from(p, sc, t.rows, 1);
        lemma_wanted_sorted(p, sc, t.rows);
        lemma_fixed_two(p.lo, p.hi, key_of(sc, s[0]), key_of(sc, s[1]));
        assert(row_lt(key_of(sc, s[0]), key_of(sc, s[1])));
        lemma_row_eq(key_of(sc, s[0]), key_of(sc, s[1]));
    }
}

} // verus!
