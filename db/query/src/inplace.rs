//! Rows replaced where they are: an UPDATE that leaves the primary key and the columns of the UNIQUE indexes alone writes each row once
//! and of its index entries only those that change. No new row can clash, so nothing is searched and nothing has to be undone.
use crate::ast::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::codec::*;
use crate::entries::*;
use crate::eval::*;
use crate::exec::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::refs::*;
use crate::schema::*;
use crate::sem::*;
use crate::lex::same;
use crate::slots::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::uniq::*;
use crate::val::*;
#[cfg(verus_only)]
use crate::values::*;
use vstd::prelude::*;

verus! {

// ---- what stays ----

/// What `out` makes of a row, from the row.
pub open spec fn made(out: Seq<SRExpr>, a: SRow, b: SRow) -> bool {
    &&& a.len() == out.len()
    &&& b.len() == out.len()
    &&& forall|c: usize| c < out.len() && #[trigger] out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) ==> b[c as int] == a[c as int]
}

proof fn lemma_cols_stay(cols: Seq<usize>, out: Seq<SRExpr>, a: SRow, b: SRow)
    requires
        stays(cols, out),
        made(out, a, b),
        forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols[k] < out.len(),
    ensures
        cols.map_values(|c: usize| a[c as int]) == cols.map_values(|c: usize| b[c as int]),
{
    assert forall|k: int| 0 <= k < cols.len() implies a[#[trigger] cols[k] as int] == b[cols[k] as int] by {
        assert(out[cols[k] as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(cols[k]));
    }
    assert(cols.map_values(|c: usize| a[c as int]) =~= cols.map_values(|c: usize| b[c as int]));
}

/// The key stays, and the columns of the UNIQUE indexes.
proof fn lemma_quiet_row(sc: SSchema, out: Seq<SRExpr>, a: SRow, b: SRow)
    requires
        schema_wf(sc),
        out.len() == sc.cols.len(),
        quiet(sc, out),
        made(out, a, b),
    ensures
        key_of(sc, a) == key_of(sc, b),
        forall|rs: Seq<SRow>| #[trigger] taken(sc, rs, a) == taken(sc, rs, b),
{
    lemma_cols_stay(sc.pk, out, a, b);
    assert forall|k: int| 0 <= k < sc.idx.len() && (#[trigger] sc.idx[k]).uniq implies ix_cols(sc.idx[k], a) == ix_cols(sc.idx[k], b) by {
        lemma_cols_stay(sc.idx[k].cols, out, a, b);
    }
    assert forall|rs: Seq<SRow>| #[trigger] taken(sc, rs, a) == taken(sc, rs, b) by {
        assert forall|k: int| 0 <= k < sc.idx.len() implies clashes(#[trigger] sc.idx[k], rs, a) == clashes(sc.idx[k], rs, b) by {
            let x = sc.idx[k];
            if x.uniq {
                assert forall|i: int| 0 <= i < rs.len() implies clash(x, #[trigger] rs[i], a) == clash(x, rs[i], b) by {}
                if clashes(x, rs, a) {
                    let i = choose|i: int| 0 <= i < rs.len() && #[trigger] clash(x, rs[i], a);
                    assert(clash(x, rs[i], b));
                }
                if clashes(x, rs, b) {
                    let i = choose|i: int| 0 <= i < rs.len() && #[trigger] clash(x, rs[i], b);
                    assert(clash(x, rs[i], a));
                }
            }
        }
    }
}

/// An index without a changed column has the same entry for the new row.
proof fn lemma_spot_stays(n: Name, sc: SSchema, k: int, out: Seq<SRExpr>, a: SRow, b: SRow)
    requires
        schema_wf(sc),
        out.len() == sc.cols.len(),
        0 <= k < sc.idx.len(),
        stays(sc.idx[k].cols, out),
        made(out, a, b),
        key_of(sc, a) == key_of(sc, b),
    ensures
        row_spots(n, sc, a)[k] == row_spots(n, sc, b)[k],
{
    lemma_cols_stay(sc.idx[k].cols, out, a, b);
}

pub fn stays_exec(cols: &Vec<usize>, out: &Vec<XExpr>) -> (r: bool)
    requires
        forall|k: int| 0 <= k < cols@.len() ==> #[trigger] cols@[k] < out@.len(),
    ensures
        r == stays(cols@, rvs(out@)),
{
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols@.len(),
            forall|k: int| 0 <= k < cols@.len() ==> #[trigger] cols@[k] < out@.len(),
            forall|k: int| 0 <= k < i ==> rvs(out@)[#[trigger] cols@[k] as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(cols@[k]),
        decreases cols@.len() - i,
    {
        let c = cols[i];
        assert(rvs(out@)[c as int] == rv(out@[c as int]));
        match &out[c] {
            RExpr::Col(d) if *d == c => {},
            _ => return false,
        }
        i += 1;
    }
    true
}

pub fn quiet_exec(sc: &Schema, out: &Vec<XExpr>) -> (r: bool)
    requires
        schema_wf(sc@),
        out@.len() == sc@.cols.len(),
    ensures
        r == quiet(sc@, rvs(out@)),
{
    if !stays_exec(&sc.pk, out) {
        return false;
    }
    let mut i = 0;
    while i < sc.idx.len()
        invariant
            i <= sc.idx@.len(),
            schema_wf(sc@),
            out@.len() == sc@.cols.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] sc@.idx[k]).uniq ==> stays(sc@.idx[k].cols, rvs(out@)),
        decreases sc.idx@.len() - i,
    {
        let x = &sc.idx[i];
        assert(sc@.idx[i as int] == x@);
        if x.uniq && !stays_exec(&x.cols, out) {
            return false;
        }
        i += 1;
    }
    true
}

// ---- the order in which rows go in does not matter ----

/// Two rows with different keys.
proof fn lemma_insert_twice(sc: SSchema, s: Seq<SRow>, a: SRow, b: SRow)
    requires
        key_of(sc, a) != key_of(sc, b),
    ensures
        insert_key(sc, insert_key(sc, s, a), b) == insert_key(sc, insert_key(sc, s, b), a),
    decreases s.len(),
{
    let (ka, kb) = (key_of(sc, a), key_of(sc, b));
    lemma_row_eq(ka, kb);
    lemma_row_flip(ka, kb);
    if s.len() == 0 {
        reveal_with_fuel(insert_key, 3);
        assert(s =~= Seq::empty());
        assert(seq![a].drop_last() =~= Seq::empty());
        assert(seq![b].drop_last() =~= Seq::empty());
        assert(seq![a].push(b) =~= seq![b].drop_last().push(a).push(b));
        assert(insert_key(sc, seq![a], b) == if row_lt(ka, kb) { seq![a].push(b) } else { seq![b].push(a) });
        assert(insert_key(sc, seq![b], a) == if row_lt(kb, ka) { seq![b].push(a) } else { seq![a].push(b) });
    } else {
        let (d, l) = (s.drop_last(), s.last());
        let kl = key_of(sc, l);
        let (sa, sb) = (s.push(a), s.push(b));
        assert(sa.drop_last() =~= s && sb.drop_last() =~= s);
        let (da, db) = (insert_key(sc, d, a).push(l), insert_key(sc, d, b).push(l));
        assert(da.drop_last() =~= insert_key(sc, d, a) && db.drop_last() =~= insert_key(sc, d, b));
        lemma_row_flip(kl, ka);
        lemma_row_flip(kl, kb);
        lemma_row_eq(kl, ka);
        lemma_row_eq(kl, kb);
        if row_lt(kl, ka) && row_lt(kl, kb) {
        } else if row_lt(kl, ka) {
            lemma_row_trans(kb, kl, ka);
        } else if row_lt(kl, kb) {
            lemma_row_trans(ka, kl, kb);
        } else {
            lemma_insert_twice(sc, d, a, b);
        }
    }
}

/// Where the `i`-th row of `s` is once another stands at `p`.
pub open spec fn past(p: int, i: int) -> int {
    if i < p {
        i
    } else {
        i + 1
    }
}

proof fn lemma_clash_insert(x: SIndex, s: Seq<SRow>, p: int, a: SRow, b: SRow)
    requires
        0 <= p <= s.len(),
    ensures
        clashes(x, s.insert(p, a), b) <==> clashes(x, s, b) || clash(x, a, b),
{
    let t = s.insert(p, a);
    if clashes(x, s, b) {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] clash(x, s[i], b);
        assert(clash(x, t[past(p, i)], b));
    }
    if clash(x, a, b) {
        assert(clash(x, t[p], b));
    }
    if clashes(x, t, b) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] clash(x, t[i], b);
        if i < p {
            assert(clash(x, s[i], b));
        } else if i > p {
            assert(clash(x, s[i - 1], b));
        }
    }
}

proof fn lemma_key_insert(sc: SSchema, s: Seq<SRow>, p: int, a: SRow, k: SRow)
    requires
        0 <= p <= s.len(),
    ensures
        has_key(sc, s.insert(p, a), k) <==> has_key(sc, s, k) || key_of(sc, a) == k,
{
    hide(key_of);
    let t = s.insert(p, a);
    if has_key(sc, s, k) {
        let i = choose|i: int| 0 <= i < s.len() && key_of(sc, #[trigger] s[i]) == k;
        assert(key_of(sc, t[past(p, i)]) == k);
    }
    if key_of(sc, a) == k {
        assert(key_of(sc, t[p]) == k);
    }
    if has_key(sc, t, k) {
        let i = choose|i: int| 0 <= i < t.len() && key_of(sc, #[trigger] t[i]) == k;
        if i < p {
            assert(key_of(sc, s[i]) == k);
        } else if i > p {
            assert(key_of(sc, s[i - 1]) == k);
        }
    }
}

/// Nothing forbids `b` beside `s` and `a`: neither does `s` alone, nor `a` alone.
proof fn lemma_taken_insert(sc: SSchema, s: Seq<SRow>, a: SRow, b: SRow)
    requires
        sorted_rows(sc, s),
        !has_key(sc, s, key_of(sc, a)),
    ensures
        taken(sc, insert_key(sc, s, a), b) <==> taken(sc, s, b) || taken(sc, seq![a], b),
{
    hide(has_key);
    hide(clashes);
    hide(clash);
    hide(key_of);
    let p = lemma_insert_key(sc, s, a);
    let e: Seq<SRow> = Seq::empty();
    let k = key_of(sc, b);
    assert(e.insert(0, a) =~= seq![a]);
    lemma_key_insert(sc, s, p, a, k);
    lemma_key_insert(sc, e, 0, a, k);
    assert(!has_key(sc, e, k)) by {
        reveal(has_key);
    }
    assert forall|c: int| 0 <= c < sc.idx.len() implies clashes(#[trigger] sc.idx[c], s.insert(p, a), b) == (clashes(sc.idx[c], s, b) || clashes(
        sc.idx[c],
        seq![a],
        b,
    )) by {
        lemma_clash_insert(sc.idx[c], s, p, a, b);
        lemma_clash_insert(sc.idx[c], e, 0, a, b);
        assert(!clashes(sc.idx[c], e, b)) by {
            reveal(clashes);
        }
    }
}

/// It is mutual.
proof fn lemma_taken_flip(sc: SSchema, a: SRow, b: SRow)
    ensures
        taken(sc, seq![a], b) == taken(sc, seq![b], a),
{
    assert(seq![a][0] == a && seq![b][0] == b);
    assert forall|c: int| 0 <= c < sc.idx.len() implies clashes(#[trigger] sc.idx[c], seq![a], b) == clashes(sc.idx[c], seq![b], a) by {
        let x = sc.idx[c];
        assert(clash(x, a, b) == clash(x, b, a));
        assert(clash(x, seq![a][0], b) == clash(x, seq![b][0], a));
    }
    assert(has_key(sc, seq![a], key_of(sc, b)) == has_key(sc, seq![b], key_of(sc, a))) by {
        if key_of(sc, a) == key_of(sc, b) {
            assert(key_of(sc, seq![a][0]) == key_of(sc, seq![b][0]));
        }
    }
}

/// A row in the middle may as well come last.
proof fn lemma_grow_mid(sc: SSchema, base: Seq<SRow>, a: Seq<SRow>, r: SRow, b: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
    ensures
        fresh(sc, base, a.push(r) + b) <==> fresh(sc, base, a + b) && row_ok(sc, r) && !taken(sc, grow(sc, base, a + b), r),
        fresh(sc, base, a.push(r) + b) ==> grow(sc, base, a.push(r) + b) == insert_key(sc, grow(sc, base, a + b), r),
    decreases b.len(),
{
    hide(table_wf);
    hide(taken);
    hide(insert_key);
    hide(row_ok);
    if b.len() == 0 {
        assert(a.push(r) + b =~= a.push(r));
        assert(a + b =~= a);
        assert(a.push(r).drop_last() =~= a);
    } else {
        let (d, z) = (b.drop_last(), b.last());
        let (w, v) = (a.push(r) + b, a + b);
        assert(w.drop_last() =~= a.push(r) + d && w.last() == z);
        assert(v.drop_last() =~= a + d && v.last() == z);
        lemma_grow_mid(sc, base, a, r, d);
        if fresh(sc, base, a + d) {
            let g = grow(sc, base, a + d);
            lemma_grow_wf(sc, base, a + d);
            assert(sorted_rows(sc, g)) by {
                reveal(table_wf);
            }
            lemma_taken_flip(sc, r, z);
            if !taken(sc, g, r) {
                assert(!has_key(sc, g, key_of(sc, r))) by {
                    reveal(taken);
                }
                lemma_taken_insert(sc, g, r, z);
            }
            if !taken(sc, g, z) {
                assert(!has_key(sc, g, key_of(sc, z))) by {
                    reveal(taken);
                }
                lemma_taken_insert(sc, g, z, r);
            }
            if !taken(sc, seq![r], z) {
                assert(key_of(sc, r) != key_of(sc, z)) by {
                    reveal(taken);
                    assert(key_of(sc, seq![r][0]) == key_of(sc, r));
                }
                lemma_insert_twice(sc, g, r, z);
            }
        }
    }
}

/// The first `i` replaced.
pub open spec fn part_way(gone: Seq<SRow>, new: Seq<SRow>, i: int) -> Seq<SRow> {
    new.take(i) + gone.skip(i)
}

/// All but the `i`-th of these.
pub open spec fn others(gone: Seq<SRow>, new: Seq<SRow>, i: int) -> Seq<SRow> {
    new.take(i) + gone.skip(i + 1)
}

pub open spec fn all_made(out: Seq<SRExpr>, gone: Seq<SRow>, new: Seq<SRow>) -> bool {
    &&& gone.len() == new.len()
    &&& forall|i: int| 0 <= i < new.len() ==> made(out, gone[i], #[trigger] new[i])
}

/// One more row replaced.
proof fn lemma_one_swapped(sc: SSchema, out: Seq<SRExpr>, base: Seq<SRow>, gone: Seq<SRow>, new: Seq<SRow>, i: int)
    requires
        table_wf(tbl(sc, base)),
        out.len() == sc.cols.len(),
        quiet(sc, out),
        all_made(out, gone, new),
        0 <= i < new.len(),
        row_ok(sc, new[i]),
        fresh(sc, base, part_way(gone, new, i)),
    ensures
        fresh(sc, base, part_way(gone, new, i + 1)),
        ({
            let g = grow(sc, base, others(gone, new, i));
            &&& table_wf(tbl(sc, g))
            &&& row_ok(sc, gone[i])
            &&& !taken(sc, g, gone[i])
            &&& !taken(sc, g, new[i])
            &&& grow(sc, base, part_way(gone, new, i)) == insert_key(sc, g, gone[i])
            &&& grow(sc, base, part_way(gone, new, i + 1)) == insert_key(sc, g, new[i])
        }),
{
    hide(taken);
    hide(insert_key);
    hide(row_ok);
    let (a, b) = (new.take(i), gone.skip(i + 1));
    assert(part_way(gone, new, i) =~= a.push(gone[i]) + b);
    assert(part_way(gone, new, i + 1) =~= a.push(new[i]) + b);
    lemma_grow_mid(sc, base, a, gone[i], b);
    lemma_grow_mid(sc, base, a, new[i], b);
    lemma_grow_wf(sc, base, a + b);
    lemma_quiet_row(sc, out, gone[i], new[i]);
}

/// What `insert_all` says of the new rows: only the schema can forbid one.
proof fn lemma_all_swapped(sc: SSchema, out: Seq<SRExpr>, base: Seq<SRow>, gone: Seq<SRow>, new: Seq<SRow>, i: int)
    requires
        table_wf(tbl(sc, base)),
        out.len() == sc.cols.len(),
        quiet(sc, out),
        all_made(out, gone, new),
        fresh(sc, base, gone),
        0 <= i <= new.len(),
        forall|j: int| 0 <= j < i ==> row_ok(sc, #[trigger] new[j]),
    ensures
        fresh(sc, base, part_way(gone, new, i)),
        fresh(sc, base, new.take(i)),
        insert_all(sc, base, new) == insert_all(sc, grow(sc, base, new.take(i)), new.skip(i)),
    decreases i,
{
    hide(taken);
    hide(insert_key);
    hide(table_wf);
    hide(quiet);
    if i == 0 {
        assert(part_way(gone, new, 0) =~= gone);
        assert(new.take(0) =~= Seq::empty());
        assert(new.skip(0) =~= new);
    } else {
        lemma_all_swapped(sc, out, base, gone, new, i - 1);
        lemma_one_swapped(sc, out, base, gone, new, i - 1);
        let w = part_way(gone, new, i);
        lemma_fresh_take(sc, base, w, i);
        assert(w.take(i) =~= new.take(i));
        lemma_grow_step(sc, base, new, i - 1);
        lemma_insert_all_step(sc, grow(sc, base, new.take(i - 1)), new, i - 1);
    }
}

// ---- one row ----

/// The entries of `a` that differ from those of `b` beside them.
pub open spec fn differing(a: Seq<Spot>, b: Seq<Spot>) -> Seq<Spot>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        let d = differing(a.drop_last(), b.drop_last());
        if a.last() == b.last() {
            d
        } else {
            d.push(a.last())
        }
    }
}

/// The `i`-th of `a` is `s`, and not that of `b`.
pub open spec fn off_at(a: Seq<Spot>, b: Seq<Spot>, i: int, s: Spot) -> bool {
    0 <= i < a.len() && a[i] != b[i] && a[i] == s
}

proof fn lemma_differing(a: Seq<Spot>, b: Seq<Spot>)
    requires
        a.len() == b.len(),
    ensures
        forall|s: Spot| #[trigger] differing(a, b).contains(s) <==> exists|i: int| #[trigger] off_at(a, b, i, s),
    decreases a.len(),
{
    let q = differing(a, b);
    if a.len() > 0 {
        let (c, d) = (a.drop_last(), b.drop_last());
        let r = differing(c, d);
        let l = a.len() - 1;
        lemma_differing(c, d);
        assert forall|s: Spot| q.contains(s) <==> r.contains(s) || off_at(a, b, l, s) by {
            if a.last() != b.last() {
                assert(q[r.len() as int] == a[l]);
                if r.contains(s) {
                    let j = choose|j: int| 0 <= j < r.len() && r[j] == s;
                    assert(q[j] == s);
                }
                if q.contains(s) {
                    let j = choose|j: int| 0 <= j < q.len() && q[j] == s;
                    assert(j < r.len() ==> r[j] == s);
                }
            }
        }
        assert forall|s: Spot| #[trigger] q.contains(s) <==> exists|i: int| #[trigger] off_at(a, b, i, s) by {
            if r.contains(s) {
                let i = choose|i: int| #[trigger] off_at(c, d, i, s);
                assert(off_at(a, b, i, s));
            }
            if exists|i: int| #[trigger] off_at(a, b, i, s) {
                let i = choose|i: int| #[trigger] off_at(a, b, i, s);
                if i < l {
                    assert(off_at(c, d, i, s));
                }
            }
        }
    }
}

/// Entries of one row in different indexes differ.
proof fn lemma_spots_differ(n: Name, sc: SSchema, r: SRow, i: int, j: int)
    requires
        schema_wf(sc),
        0 <= i < sc.idx.len(),
        0 <= j < sc.idx.len(),
        row_spots(n, sc, r)[i] == row_spots(n, sc, r)[j],
    ensures
        i == j,
{
    lemma_spot_same(n, sc, sc.idx[i], r, n, sc, sc.idx[j], r);
    if i < j {
        assert(sc.idx[i].name != sc.idx[j].name);
    } else if j < i {
        assert(sc.idx[j].name != sc.idx[i].name);
    }
}

pub open spec fn off(n: Name, sc: SSchema, a: SRow, b: SRow) -> Seq<Spot> {
    differing(row_spots(n, sc, a), row_spots(n, sc, b))
}

/// What to do with the entries once the row `b` stands where `a` stood: `off(a, b)` out, then `off(b, a)` in.
#[verifier::spinoff_prover]
proof fn lemma_swap_known(m: Map<Bytes, Bytes>, db: SDb, n: Name, a: SRow, b: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        key_of(db[n].schema, a) == key_of(db[n].schema, b),
        row_ok(db[n].schema, b),
        !taken(db[n].schema, db[n].rows, b),
        stores(m, with_rows(db, n, insert_key(db[n].schema, db[n].rows, a))),
    ensures
        ({
            let sc = db[n].schema;
            let d1 = with_rows(db, n, insert_key(sc, db[n].rows, a));
            let d2 = with_rows(db, n, insert_key(sc, db[n].rows, b));
            let m1 = m.insert(row_key(n, key_of(sc, b)), enc_vals(b));
            let mid = changed(known_spots(d1), off(n, sc, a, b), false);
            &&& two_parts(m1)
            &&& holds_spots(ones(m1), known_spots(d1))
            &&& all_apart(known_spots(d1), off(n, sc, a, b))
            &&& all_apart(mid, off(n, sc, b, a))
            &&& forall|w: Map<Bytes, Bytes>|
                two_parts(w) && part(w, 2) == part(m1, 2) && holds_spots(ones(w), changed(mid, off(n, sc, b, a), true)) ==> #[trigger] stores(w, d2)
        }),
{
    let sc = db[n].schema;
    let d1 = with_rows(db, n, insert_key(sc, db[n].rows, a));
    let d2 = with_rows(db, n, insert_key(sc, db[n].rows, b));
    let k = row_key(n, key_of(sc, b));
    let m1 = m.insert(k, enc_vals(b));
    let (x, y) = (off(n, sc, a, b), off(n, sc, b, a));
    let mid = changed(known_spots(d1), x, false);
    lemma_swap_spots(db, n, a, b);
    lemma_swap_row(m, db, n, a, b);
    assert(all_apart(mid, y)) by {
        assert forall|i: int| 0 <= i < y.len() implies apart(mid, #[trigger] y[i]) by {
            assert(apart(known_spots(d1), y[i]));
            assert forall|t: Bytes| #[trigger] mid((y[i].0, t)) implies (t.len() == 0 <==> y[i].1.len() == 0) by {
                assert(known_spots(d1)((y[i].0, t)));
            }
        }
    }
    reveal(stores);
    assert forall|w: Map<Bytes, Bytes>|
        two_parts(w) && part(w, 2) == part(m1, 2) && holds_spots(ones(w), changed(mid, y, true)) implies #[trigger] stores(w, d2) by {
        lemma_spots_ext(ones(w), changed(mid, y, true), known_spots(d2));
    }
}

/// The part of the rows.
proof fn lemma_swap_row(m: Map<Bytes, Bytes>, db: SDb, n: Name, a: SRow, b: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        key_of(db[n].schema, a) == key_of(db[n].schema, b),
        row_ok(db[n].schema, b),
        !taken(db[n].schema, db[n].rows, b),
        stores(m, with_rows(db, n, insert_key(db[n].schema, db[n].rows, a))),
    ensures
        ({
            let sc = db[n].schema;
            let d1 = with_rows(db, n, insert_key(sc, db[n].rows, a));
            let m1 = m.insert(row_key(n, key_of(sc, b)), enc_vals(b));
            &&& two_parts(m1)
            &&& holds_spots(ones(m1), known_spots(d1))
            &&& stores_rows(part(m1, 2), with_rows(db, n, insert_key(sc, db[n].rows, b)))
        }),
{
    hide(insert_key);
    hide(stores_rows);
    hide(row_ok);
    hide(holds_spots);
    reveal(stores);
    let sc = db[n].schema;
    let k = row_key(n, key_of(sc, b));
    let r2 = part(m, 2);
    lemma_tags(n, enc_vals(key_of(sc, b)));
    lemma_del_row(r2, db, n, a);
    lemma_put_row(r2.remove(k), db, n, b);
    assert(r2.remove(k).insert(k, enc_vals(b)) =~= r2.insert(k, enc_vals(b)));
    lemma_part_change(m, k, enc_vals(b));
}

/// The part of the entries.
#[verifier::spinoff_prover]
proof fn lemma_swap_spots(db: SDb, n: Name, a: SRow, b: SRow)
    requires
        db_wf(db),
        db.dom().contains(n),
        key_of(db[n].schema, a) == key_of(db[n].schema, b),
        !has_key(db[n].schema, db[n].rows, key_of(db[n].schema, b)),
    ensures
        ({
            let sc = db[n].schema;
            let d1 = with_rows(db, n, insert_key(sc, db[n].rows, a));
            let d2 = with_rows(db, n, insert_key(sc, db[n].rows, b));
            let (x, y) = (off(n, sc, a, b), off(n, sc, b, a));
            &&& all_apart(known_spots(d1), x)
            &&& all_apart(known_spots(d1), y)
            &&& forall|s: Spot| #[trigger] changed(changed(known_spots(d1), x, false), y, true)(s) <==> known_spots(d2)(s)
        }),
{
    hide(insert_key);
    hide(ix_known);
    hide(has_key);
    hide(ix_spot);
    hide(schema_wf);
    let sc = db[n].schema;
    let d1 = with_rows(db, n, insert_key(sc, db[n].rows, a));
    let d2 = with_rows(db, n, insert_key(sc, db[n].rows, b));
    let (p, q) = (row_spots(n, sc, a), row_spots(n, sc, b));
    let (x, y) = (off(n, sc, a, b), off(n, sc, b, a));
    lemma_wf_schema(db, n);
    lemma_row_spots(n, sc, a, d1);
    lemma_row_spots(n, sc, b, d1);
    lemma_differing(p, q);
    lemma_differing(q, p);
    lemma_known_row(db, n, a);
    lemma_known_row(db, n, b);
    assert forall|s: Spot| #[trigger] x.contains(s) implies p.contains(s) by {
        let i = choose|i: int| #[trigger] off_at(p, q, i, s);
        assert(p[i] == s);
    }
    assert forall|s: Spot| #[trigger] y.contains(s) implies q.contains(s) by {
        let i = choose|i: int| #[trigger] off_at(q, p, i, s);
        assert(q[i] == s);
    }
    lemma_apart_part(known_spots(d1), p, x);
    lemma_apart_part(known_spots(d1), q, y);
    let now = changed(changed(known_spots(d1), x, false), y, true);
    assert forall|s: Spot| #[trigger] now(s) <==> known_spots(d2)(s) by {
        assert(ix_known(d1, s) <==> ix_known(db, s) || p.contains(s));
        assert(ix_known(d2, s) <==> ix_known(db, s) || q.contains(s));
        if x.contains(s) {
            let i = choose|i: int| #[trigger] off_at(p, q, i, s);
            assert(p.contains(s));
            if q.contains(s) {
                let h = choose|h: int| 0 <= h < q.len() && q[h] == s;
                if p[h] == q[h] {
                    lemma_spots_differ(n, sc, a, i, h);
                }
                assert(off_at(q, p, h, s));
            }
        } else if p.contains(s) {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == s;
            assert(!off_at(p, q, i, s));
            assert(q.contains(q[i]));
        }
        if y.contains(s) {
            let i = choose|i: int| #[trigger] off_at(q, p, i, s);
            assert(q.contains(s));
        } else if q.contains(s) {
            let i = choose|i: int| 0 <= i < q.len() && q[i] == s;
            assert(!off_at(q, p, i, s));
            assert(p.contains(p[i]));
        }
    }
}

proof fn lemma_wf_schema(db: SDb, n: Name)
    requires
        db_wf(db),
        db.dom().contains(n),
    ensures
        schema_wf(db[n].schema),
{
    reveal(db_wf);
    assert(table_wf(db[n]));
}

/// Some of them.
proof fn lemma_apart_part(has: spec_fn(Spot) -> bool, p: Seq<Spot>, x: Seq<Spot>)
    requires
        all_apart(has, p),
        forall|s: Spot| #[trigger] x.contains(s) ==> p.contains(s),
    ensures
        all_apart(has, x),
{
    assert forall|j: int| 0 <= j < x.len() implies (#[trigger] x[j]).0.len() > 0 && x[j].0[0] == 1 && apart(has, x[j]) by {
        assert(x.contains(x[j]));
        let i = choose|i: int| 0 <= i < p.len() && p[i] == x[j];
        assert(apart(has, p[i]));
    }
    assert forall|i: int, j: int| 0 <= i < x.len() && 0 <= j < x.len() && (#[trigger] x[i]).0 == (#[trigger] x[j]).0 implies (x[i].1.len() == 0
        <==> x[j].1.len() == 0) by {
        assert(x.contains(x[i]) && x.contains(x[j]));
        let u = choose|u: int| 0 <= u < p.len() && p[u] == x[i];
        let v = choose|v: int| 0 <= v < p.len() && p[v] == x[j];
        assert(p[u].0 == p[v].0);
    }
}

/// `off` both ways: at most one of each for an index with a changed column.
fn off_exec(hd: &Vec<u8>, sc: &Schema, a: &Row, b: &Row, Ghost(n): Ghost<Name>, Ghost(out): Ghost<Seq<SRExpr>>) -> (r: (
    Vec<(Vec<u8>, Vec<u8>)>,
    Vec<(Vec<u8>, Vec<u8>)>,
))
    requires
        hd@ == head(true, n),
        schema_wf(sc@),
        out.len() == sc@.cols.len(),
        made(out, vals(a@), vals(b@)),
        key_of(sc@, vals(a@)) == key_of(sc@, vals(b@)),
    ensures
        spotsv(r.0@) == off(n, sc@, vals(a@), vals(b@)),
        spotsv(r.1@) == off(n, sc@, vals(b@), vals(a@)),
        r.0@.len() == r.1@.len() <= shifted(sc@.idx, out),
{
    let p = row_spots_exec(hd, sc, a, Ghost(n));
    let q = row_spots_exec(hd, sc, b, Ghost(n));
    let mut x: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut y: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let ghost (ps, qs) = (row_spots(n, sc@, vals(a@)), row_spots(n, sc@, vals(b@)));
    let mut i = 0;
    let ghost g = sc@.idx;
    assert(spotsv(p@) == ps && spotsv(q@) == qs);
    assert(p@.len() == ps.len() && q@.len() == qs.len());
    assert(ps.take(0) =~= Seq::empty() && qs.take(0) =~= Seq::empty() && g.take(0) =~= Seq::empty());
    assert(spotsv(x@) =~= Seq::empty() && spotsv(y@) =~= Seq::empty());
    while i < p.len()
        invariant
            schema_wf(sc@),
            out.len() == sc@.cols.len(),
            made(out, vals(a@), vals(b@)),
            key_of(sc@, vals(a@)) == key_of(sc@, vals(b@)),
            g == sc@.idx,
            ps == row_spots(n, sc@, vals(a@)),
            qs == row_spots(n, sc@, vals(b@)),
            spotsv(p@) == ps,
            spotsv(q@) == qs,
            p@.len() == g.len(),
            q@.len() == g.len(),
            i <= g.len(),
            spotsv(x@) == differing(ps.take(i as int), qs.take(i as int)),
            spotsv(y@) == differing(qs.take(i as int), ps.take(i as int)),
            x@.len() == y@.len() <= shifted(g.take(i as int), out),
        decreases g.len() - i,
    {
        let ghost (px, qx, x0, y0) = (ps.take(i + 1), qs.take(i + 1), x@, y@);
        let same_key = same(p[i].0.as_slice(), q[i].0.as_slice());
        let same_tail = same(p[i].1.as_slice(), q[i].1.as_slice());
        proof {
            assert(px.drop_last() =~= ps.take(i as int) && qx.drop_last() =~= qs.take(i as int));
            assert(g.take(i + 1).drop_last() =~= g.take(i as int));
            assert(px.last() == ps[i as int] && qx.last() == qs[i as int]);
            assert(ps[i as int] == spotv(p@[i as int]) && qs[i as int] == spotv(q@[i as int]));
            if stays(g[i as int].cols, out) {
                lemma_spot_stays(n, sc@, i as int, out, vals(a@), vals(b@));
            }
        }
        if !(same_key && same_tail) {
            let u = (copy_bytes(p[i].0.as_slice()), copy_bytes(p[i].1.as_slice()));
            let v = (copy_bytes(q[i].0.as_slice()), copy_bytes(q[i].1.as_slice()));
            x.push(u);
            y.push(v);
            assert(spotsv(x@) =~= spotsv(x0).push(ps[i as int]));
            assert(spotsv(y@) =~= spotsv(y0).push(qs[i as int]));
        }
        i += 1;
    }
    proof {
        assert(ps.take(i as int) =~= ps && qs.take(i as int) =~= qs && g.take(i as int) =~= g);
    }
    (x, y)
}

/// The row `b` where `a` is, which has the same key.
#[verifier::spinoff_prover]
fn swap_row<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    a: &Row,
    b: &Row,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
    Ghost(out): Ghost<Seq<SRExpr>>,
) -> (r: Result<(), M::Error>)
    requires
        db_wf(db),
        db.dom().contains(n),
        db[n].schema == sc@,
        hd@ == head(true, n),
        out.len() == sc@.cols.len(),
        made(out, vals(a@), vals(b@)),
        key_of(sc@, vals(a@)) == key_of(sc@, vals(b@)),
        row_ok(sc@, vals(b@)),
        !taken(sc@, db[n].rows, vals(b@)),
        ready(*old(m), with_rows(db, n, insert_key(sc@, db[n].rows, vals(a@)))),
    ensures
        spent(old(m).work(), final(m).work(), in_place_cost(sc@, out, 1), 0, r is Ok),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, insert_key(sc@, db[n].rows, vals(b@)))),
            Err(_) => broken(*final(m)),
        },
{
    hide(row_ok);
    hide(taken);
    hide(insert_key);
    hide(off);
    hide(made);
    hide(shifted);
    let ghost d1 = with_rows(db, n, insert_key(sc@, db[n].rows, vals(a@)));
    proof {
        lemma_wf_schema(db, n);
        assert(b@.len() == sc@.cols.len() && a@.len() == b@.len()) by {
            reveal(made);
        }
        lemma_swap_known(m.view(), db, n, vals(a@), vals(b@));
    }
    let key = row_key_exec(hd, sc, b, Ghost(n));
    let val = encode(b);
    let (x, y) = off_exec(hd, sc, a, b, Ghost(n), Ghost(out));
    assert(spotsv(x@).len() == x@.len() && spotsv(y@).len() == y@.len());
    m.put(key.as_slice(), val.as_slice())?;
    set_spots(m, &x, false, Ghost(known_spots(d1)))?;
    set_spots(m, &y, true, Ghost(changed(known_spots(d1), spotsv(x@), false)))
}

// ---- all rows ----

/// The first new row that the schema forbids.
fn first_wrong(sc: &Schema, new: &Vec<Row>) -> (r: Result<(), (SqlErr, Ghost<int>)>)
    requires
        wide(new@, sc@.cols.len()),
    ensures
        match r {
            Ok(_) => forall|j: int| 0 <= j < new@.len() ==> row_ok(sc@, #[trigger] rows(new@)[j]),
            Err((e, i)) => {
                &&& 0 <= i@ < new@.len()
                &&& forall|j: int| 0 <= j < i@ ==> row_ok(sc@, #[trigger] rows(new@)[j])
                &&& check_new(sc@, rows(new@)[i@]) == Err::<(), SqlErr>(e)
            },
        },
{
    let mut i = 0;
    while i < new.len()
        invariant
            i <= new@.len(),
            wide(new@, sc@.cols.len()),
            forall|j: int| 0 <= j < i ==> row_ok(sc@, #[trigger] rows(new@)[j]),
        decreases new@.len() - i,
    {
        assert(rows(new@)[i as int] == vals(new@[i as int]@));
        if let Err(e) = check_new_exec(sc, &new[i]) {
            return Err((e, Ghost(i as int)));
        }
        i += 1;
    }
    Ok(())
}

/// The rows `gone` of the table become `new`, each where it is.
#[verifier::spinoff_prover]
pub fn swap_in_place<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    new: &Vec<Row>,
    Ghost(out): Ghost<Seq<SRExpr>>,
    Ghost(base): Ghost<Seq<SRow>>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        fresh(sc@, base, rows(gone@)),
        grow(sc@, base, rows(gone@)) == db[n].rows,
        wide(new@, sc@.cols.len()),
        out.len() == sc@.cols.len(),
        quiet(sc@, out),
        all_made(out, rows(gone@), rows(new@)),
    ensures
        spent(old(m).work(), final(m).work(), in_place_cost(sc@, out, new@.len()), 0, !(r matches Err(DbErr::Store(_)))),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        match r {
            Ok(_) => insert_all(sc@, base, rows(new@)) matches Ok(rs) && ready(*final(m), with_rows(db, n, rs)),
            Err(DbErr::Sql(e)) => insert_all(sc@, base, rows(new@)) == Err::<Seq<SRow>, SqlErr>(e) && ready(
                *final(m),
                db,
            ) && final(m).view() == old(m).view(),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(row_ok);
    hide(taken);
    hide(insert_key);
    hide(table_wf);
    hide(schema_wf);
    hide(quiet);
    hide(made);
    let ghost (g, w) = (rows(gone@), rows(new@));
    let ghost k = shifted(sc@.idx, out);
    proof {
        assert(g.len() == gone@.len() && w.len() == new@.len());
    }
    if let Err((e, i)) = first_wrong(sc, new) {
        proof {
            let i = i@;
            lemma_all_swapped(sc@, out, base, g, w, i);
            assert(w.skip(i)[0] == w[i]);
            assert(insert_all(sc@, grow(sc@, base, w.take(i)), w.skip(i)) == Err::<Seq<SRow>, SqlErr>(e));
        }
        return Err(DbErr::Sql(e));
    }
    let mut i = 0;
    let ghost b0 = m.work();
    proof {
        assert(part_way(g, w, 0) =~= g);
        lemma_with_same(db, n);
    }
    while i < new.len()
        invariant
            at_table(db, n, sc@, hd@),
            table_wf(tbl(sc@, base)),
            g == rows(gone@),
            w == rows(new@),
            g.len() == gone@.len(),
            w.len() == new@.len(),
            i <= new@.len(),
            out.len() == sc@.cols.len(),
            quiet(sc@, out),
            all_made(out, g, w),
            forall|j: int| 0 <= j < w.len() ==> row_ok(sc@, #[trigger] w[j]),
            k == shifted(sc@.idx, out),
            b0 == old(m).work(),
            b0.reads <= m.work().reads <= b0.reads + 2 * (i * k),
            b0.writes <= m.work().writes <= b0.writes + i + 2 * (i * k),
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
            m.base() == old(m).base(),
            m.asks() == old(m).asks(),
            fresh(sc@, base, part_way(g, w, i as int)),
            ready(*m, with_rows(db, n, grow(sc@, base, part_way(g, w, i as int)))),
        decreases new@.len() - i,
    {
        let ghost o = grow(sc@, base, others(g, w, i as int));
        let ghost d = with_rows(db, n, o);
        proof {
            assert(g[i as int] == vals(gone@[i as int]@) && w[i as int] == vals(new@[i as int]@));
            lemma_one_swapped(sc@, out, base, g, w, i as int);
            lemma_quiet_row(sc@, out, g[i as int], w[i as int]);
            lemma_with_rows(db, n, o);
            lemma_with_rows_again(db, n, o, insert_key(sc@, o, g[i as int]));
            lemma_with_rows_again(db, n, o, insert_key(sc@, o, w[i as int]));
            lemma_mul_step(i as nat, k);
            lemma_mul_up((i + 1) as nat, w.len(), k);
        }
        if let Err(e) = swap_row(m, hd, sc, &gone[i], &new[i], Ghost(n), Ghost(d), Ghost(out)) {
            return Err(DbErr::Store(e));
        }
        i += 1;
    }
    proof {
        assert(part_way(g, w, i as int) =~= w);
        lemma_all_swapped(sc@, out, base, g, w, w.len() as int);
        assert(w.take(w.len() as int) =~= w);
    }
    Ok(())
}

/// Appends a row that is there twice to both ends.
proof fn lemma_push_made(out: Seq<SRExpr>, gone: Seq<SRow>, new: Seq<SRow>, a: SRow, b: SRow)
    requires
        all_made(out, gone, new),
        made(out, a, b),
    ensures
        all_made(out, gone.push(a), new.push(b)),
{
    hide(made);
}

/// The rows of an UPDATE.
pub proof fn lemma_picked_made(pred: SRExpr, out: Seq<SRExpr>, rs: Seq<SRow>)
    requires
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == out.len(),
    ensures
        collect(SStage { pred, out, cap: None }, rs) matches Ok(new) ==> all_made(out, hits(pred, rs), new),
    decreases rs.len(),
{
    hide(eval_all);
    hide(made);
    hide(crate::sem::holds);
    let q = SStage { pred, out, cap: None };
    if rs.len() == 0 {
        assert(collect(q, rs) == Ok::<Seq<SRow>, SqlErr>(Seq::empty()));
    } else {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == out.len() by {
            assert(d[i] == rs[i]);
        }
        lemma_picked_made(pred, out, d);
        crate::query::lemma_steps_last(q, Ok(Seq::empty()), rs);
        if let Ok(new) = collect(q, rs) {
            if crate::sem::holds(pred, l) == Ok::<bool, SqlErr>(true) {
                let o = eval_all(out, l)->Ok_0;
                assert(made(out, l, o)) by {
                    reveal(made);
                    crate::stage::lemma_eval_all_len(out, l);
                    assert forall|c: usize| c < out.len() && #[trigger] out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) implies o[c as int] == l[c as int] by {
                        lemma_eval_all_at(out, l, c as int);
                    }
                }
                lemma_push_made(out, hits(pred, d), collect(q, d)->Ok_0, l, o);
            }
        }
    }
}

/// The rows `gone` of the table become `new`, which `out` makes of them.
#[verifier::spinoff_prover]
pub fn become_new<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    new: &Vec<Row>,
    still: bool,
    Ghost(out): Ghost<Seq<SRExpr>>,
    Ghost(base): Ghost<Seq<SRow>>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        fresh(sc@, base, rows(gone@)),
        grow(sc@, base, rows(gone@)) == db[n].rows,
        wide(gone@, sc@.cols.len()),
        wide(new@, sc@.cols.len()),
        out.len() == sc@.cols.len(),
        still == quiet(sc@, out),
        all_made(out, rows(gone@), rows(new@)),
    ensures
        spent(old(m).work(), final(m).work(), put_cost(sc@, out, new@.len()), 0, !(r matches Err(DbErr::Store(_)))),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => insert_all(sc@, base, rows(new@)) matches Ok(rs) && ready(*final(m), with_rows(db, n, rs)),
            Err(DbErr::Sql(e)) => insert_all(sc@, base, rows(new@)) == Err::<Seq<SRow>, SqlErr>(e) && ready(
                *final(m),
                db,
            ) && final(m).view() == old(m).view(),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(quiet);
    hide(insert_all);
    hide(table_wf);
    hide(fresh);
    hide(grow);
    proof {
        assert(rows(gone@).len() == gone@.len() && rows(new@).len() == new@.len());
    }
    if still {
        swap_in_place(m, hd, sc, gone, new, Ghost(out), Ghost(base), Ghost(n), Ghost(db))
    } else {
        proof {
            let (k, e) = (new@.len(), 1 + sc@.idx.len());
            assert(2 * ((k + k) * e) == 4 * (k * e)) by (nonlinear_arith);
        }
        replace_rows(m, hd, sc, gone, new, Ghost(base), Ghost(n), Ghost(db))
    }
}

} // verus!
