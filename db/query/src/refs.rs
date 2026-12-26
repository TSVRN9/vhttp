//! What a statement does at its end to find out that every row has the parents that its foreign keys name (`sem::refs_ok`). Before it they
//! all did (`sem::tied`), so only two kinds of rows can be without: a new one, whose parent is looked up by its key, and one whose parent
//! has gone, which is looked for in each table that has a foreign key to this one. That search is a scan like any other: an index on the
//! columns of the foreign key makes it short.
use crate::codec::push_val;
use crate::ast::*;
#[cfg(verus_only)]
use crate::codec::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::eval::*;
use crate::exec::one_tab;
#[cfg(verus_only)]
use crate::layout::*;
use crate::lex::same;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::nest::same_db;
use crate::pile::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
use crate::store::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

// ==== the search for a row with a parent ====

/// The row has `k` in the columns `cs`.
pub open spec fn at_key(cs: Seq<usize>, k: SRow) -> SRExpr
    decreases cs.len(),
{
    if cs.len() == 0 {
        RExpr::Lit(Val::Bool(true))
    } else {
        RExpr::Bin(
            BinOp::And,
            Box::new(at_key(cs.drop_last(), k)),
            Box::new(RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(cs.last())), Box::new(RExpr::Lit(k[cs.len() - 1])))),
        )
    }
}

/// The first row of a table whose foreign key with the columns `cs` is `k`.
pub open spec fn kid_stage(cs: Seq<usize>, k: SRow) -> SStage {
    SStage { pred: at_key(cs, k), out: Seq::empty(), cap: Some(1) }
}

/// One of `rs` has `k` in the columns `cs`.
pub open spec fn some_at(cs: Seq<usize>, rs: Seq<SRow>, k: SRow) -> bool {
    exists|i: int| 0 <= i < rs.len() && cs.map_values(|c: usize| (#[trigger] rs[i])[c as int]) == k
}

/// `k` can be compared with the columns `cs` of `r`.
pub open spec fn like_key(cs: Seq<usize>, r: SRow, k: SRow) -> bool {
    &&& cs.len() == k.len()
    &&& forall|j: int|
        0 <= j < cs.len() ==> {
            let c = #[trigger] cs[j];
            c < r.len() && !(k[j] is Null) && (r[c as int] is Null || ty_of(r[c as int]) == ty_of(k[j]))
        }
}

proof fn lemma_eq_lit(c: usize, y: SVal, r: SRow)
    requires
        c < r.len(),
        !(y is Null),
        r[c as int] is Null || ty_of(r[c as int]) == ty_of(y),
    ensures
        holds(RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(y))), r) == Ok::<bool, SqlErr>(r[c as int] == y),
{
    lemma_val_eq(r[c as int], y);
    reveal_with_fuel(eval, 3);
}

proof fn lemma_last_same(v: SRow, k: SRow)
    requires
        v.len() == k.len(),
        v.len() > 0,
    ensures
        (v == k) == (v.drop_last() == k.drop_last() && v.last() == k.last()),
{
    if v.drop_last() == k.drop_last() && v.last() == k.last() {
        assert(v =~= v.drop_last().push(v.last()));
        assert(k =~= k.drop_last().push(k.last()));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_at_key(cs: Seq<usize>, r: SRow, k: SRow)
    requires
        like_key(cs, r, k),
    ensures
        holds(at_key(cs, k), r) == Ok::<bool, SqlErr>(cs.map_values(|c: usize| r[c as int]) == k),
    decreases cs.len(),
{
    hide(eval);
    let v = cs.map_values(|c: usize| r[c as int]);
    if cs.len() == 0 {
        assert(v =~= k);
        reveal(eval);
    } else {
        let (d, l) = (cs.drop_last(), k.drop_last());
        assert forall|j: int| 0 <= j < d.len() implies {
            let c = #[trigger] d[j];
            c < r.len() && !(l[j] is Null) && (r[c as int] is Null || ty_of(r[c as int]) == ty_of(l[j]))
        } by {
            assert(d[j] == cs[j]);
        }
        lemma_at_key_same(d, k, l);
        lemma_at_key(d, r, l);
        assert(d.map_values(|c: usize| r[c as int]) =~= v.drop_last());
        assert(cs[cs.len() - 1] == cs.last());
        lemma_eq_lit(cs.last(), k.last(), r);
        lemma_last_same(v, k);
    }
}

proof fn lemma_at_key_same(cs: Seq<usize>, a: SRow, b: SRow)
    requires
        cs.len() <= a.len(),
        cs.len() <= b.len(),
        forall|j: int| 0 <= j < cs.len() ==> a[j] == b[j],
    ensures
        at_key(cs, a) == at_key(cs, b),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_at_key_same(cs.drop_last(), a, b);
    }
}

pub proof fn lemma_kid_stage(cs: Seq<usize>, rs: Seq<SRow>, k: SRow)
    requires
        forall|i: int| 0 <= i < rs.len() ==> like_key(cs, #[trigger] rs[i], k),
    ensures
        steps(kid_stage(cs, k), Ok(Seq::empty()), rs) matches Ok(v) && (v.len() > 0) == some_at(cs, rs, k),
    decreases rs.len(),
{
    let q = kid_stage(cs, k);
    if rs.len() > 0 {
        let t = rs.skip(1);
        lemma_at_key(cs, rs[0], k);
        let a = step(q, Ok(Seq::empty()), rs[0]);
        if cs.map_values(|c: usize| rs[0][c as int]) == k {
            lemma_steps_full(q, a, t);
            assert(some_at(cs, rs, k));
        } else {
            assert forall|i: int| 0 <= i < t.len() implies like_key(cs, #[trigger] t[i], k) by {
                assert(t[i] == rs[i + 1]);
            }
            lemma_kid_stage(cs, t, k);
            if some_at(cs, rs, k) {
                let i = choose|i: int| 0 <= i < rs.len() && cs.map_values(|c: usize| (#[trigger] rs[i])[c as int]) == k;
                assert(t[i - 1] == rs[i]);
            }
            if some_at(cs, t, k) {
                let i = choose|i: int| 0 <= i < t.len() && cs.map_values(|c: usize| (#[trigger] t[i])[c as int]) == k;
                assert(rs[i + 1] == t[i]);
            }
        }
    }
}

/// A row that the schema allows has in each column NULL or a value of its type, and no NULL where that is not allowed.
pub proof fn lemma_cell(cols: Seq<SCol>, r: SRow, c: int)
    requires
        check_row(cols, r) is Ok,
        0 <= c < cols.len(),
    ensures
        r[c] is Null || ty_of(r[c]) == Some(cols[c].ty),
        cols[c].not_null ==> !(r[c] is Null),
    decreases cols.len(),
{
    if c < cols.len() - 1 {
        lemma_cell(cols.drop_last(), r, c);
    }
}

/// The key of a row of `p` can be compared with a foreign key to `p`.
pub proof fn lemma_like(l: SLink, sc: SSchema, p: SSchema, r: SRow, g: SRow)
    requires
        schema_wf(sc),
        schema_wf(p),
        sc.links.contains(l),
        link_fits(l, sc, p),
        row_ok(sc, r),
        row_ok(p, g),
    ensures
        like_key(l.cols, r, key_of(p, g)),
{
    let k = key_of(p, g);
    let i = choose|i: int| 0 <= i < sc.links.len() && sc.links[i] == l;
    assert forall|j: int| 0 <= j < l.cols.len() implies {
        let c = #[trigger] l.cols[j];
        c < r.len() && !(k[j] is Null) && (r[c as int] is Null || ty_of(r[c as int]) == ty_of(k[j]))
    } by {
        assert(sc.links[i].cols[j] < sc.cols.len());
        lemma_cell(sc.cols, r, l.cols[j] as int);
        assert(p.pk[j] < p.cols.len() && p.cols[p.pk[j] as int].not_null);
        lemma_cell(p.cols, g, p.pk[j] as int);
    }
}

pub fn at_key_exec<'a>(cs: &Vec<usize>, k: &Vec<Value>) -> (e: XExpr<'a>)
    requires
        cs@.len() == k@.len(),
    ensures
        rv(e) == at_key(cs@, vals(k@)),
{
    let ghost w = vals(k@);
    let mut e: XExpr = RExpr::Lit(Val::Bool(true));
    let mut i = 0;
    assert(cs@.take(0) =~= Seq::empty());
    while i < cs.len()
        invariant
            i <= cs@.len(),
            cs@.len() == k@.len(),
            w == vals(k@),
            rv(e) == at_key(cs@.take(i as int), w),
        decreases cs@.len() - i,
    {
        let c = cs[i];
        let v = k[i].copy();
        assert(v@ == w[i as int]);
        assert(cs@.take(i + 1).drop_last() =~= cs@.take(i as int));
        assert(cs@.take(i + 1).last() == c);
        let q: XExpr = RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(v)));
        assert(rv(q) == RExpr::<Seq<u8>, Seq<SVal>>::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(w[i as int])))) by {
            reveal_with_fuel(rv, 3);
        }
        let ghost was = rv(e);
        e = RExpr::Bin(BinOp::And, Box::new(e), Box::new(q));
        assert(rv(e) == RExpr::<Seq<u8>, Seq<SVal>>::Bin(BinOp::And, Box::new(was), Box::new(rv(q))));
        i += 1;
    }
    assert(cs@.take(i as int) =~= cs@);
    e
}

/// Whether a row of the table has `k` in the columns `cs`.
#[verifier::spinoff_prover]
fn some_at_exec<M: OrderedMap>(m: &mut Meter<M>, t: &Vec<Tab>, cs: &Vec<usize>, k: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(t@, db),
        t@.len() == 1,
        cs@.len() == k@.len(),
        forall|i: int| 0 <= i < db[t@[0].name@].rows.len() ==> like_key(cs@, #[trigger] db[t@[0].name@].rows[i], vals(k@)),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), kid_cost(db[t@[0].name@], cs@, vals(k@)), 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == some_at(cs@, db[t@[0].name@].rows, vals(k@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(collect_cost);
    hide(kept_of);
    let ghost n = t@[0].name@;
    let ghost rs = db[n].rows;
    let out: Vec<XExpr> = Vec::new();
    assert(rvs(out@) =~= Seq::empty());
    let st = Stage { pred: at_key_exec(cs, k), out, cap: Some(1) };
    proof {
        lemma_cross_one(rs);
        assert(tab_rows(t@, db) =~= seq![rs]);
        assert(tab_tables(t@, db) =~= seq![db[n]]);
        lemma_kid_stage(cs@, rs, vals(k@));
        assert(st@ == kid_stage(cs@, vals(k@)));
    }
    match collect_scan(m, &st, t, Ghost(db)) {
        Err(e) => Err(e),
        Ok(Err(_)) => Ok(false),
        Ok(Ok(v)) => {
            let b = v.len() > 0;
            assert(rows(v@).len() == v@.len());
            m.give(v.free());
            Ok(b)
        },
    }
}

/// The search for a row with `k` in the columns `cs`.
pub open spec fn kid_cost(t: STable, cs: Seq<usize>, k: SRow) -> Cost {
    let st = kid_stage(cs, k);
    let c = collect_cost(st, seq![t]);
    Cost { peak: c.peak + kept_of(st, seq![t]), ..c }
}

// ==== the tables that have a foreign key to this one ====

/// One of the first `i` foreign keys of `t` is to `p`, and one of its rows has `k` there.
pub open spec fn refers(t: STable, i: nat, p: Name, k: SRow) -> bool {
    exists|j: int|
        0 <= j < i && 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == p && some_at(t.schema.links[j].cols, t.rows, k)
}

pub open spec fn refers_all(t: STable, p: Name, k: SRow) -> bool {
    refers(t, t.schema.links.len(), p, k)
}

/// One of the tables `kids` has a row whose parent is the row `k` of `p`.
pub open spec fn needed(db: SDb, kids: Seq<Name>, p: Name, k: SRow) -> bool {
    exists|j: int| 0 <= j < kids.len() && refers_all(db[#[trigger] kids[j]], p, k)
}

pub open spec fn links_cost(t: STable, i: nat, p: Name, k: SRow) -> Cost
    decreases i,
{
    if i == 0 {
        free_of_charge()
    } else {
        let l = t.schema.links[i - 1];
        let c = links_cost(t, (i - 1) as nat, p, k);
        if l.table == p {
            then(c, kid_cost(t, l.cols, k))
        } else {
            c
        }
    }
}

/// The search for a row whose parent is the row `k` of `p`: one in each table with a foreign key to `p`.
pub open spec fn kids_cost(db: SDb, kids: Seq<Name>, p: Name, k: SRow) -> Cost
    decreases kids.len(),
{
    if kids.len() == 0 {
        free_of_charge()
    } else {
        let t = db[kids.last()];
        then(kids_cost(db, kids.drop_last(), p, k), links_cost(t, t.schema.links.len(), p, k))
    }
}

/// For each row that was taken out of `p`: whether its key is there still, and if not, the search for a row that needs it.
pub open spec fn gone_cost(db: SDb, p: Name, gone: Seq<SRow>) -> Cost
    decreases gone.len(),
{
    if gone.len() == 0 {
        free_of_charge()
    } else {
        let t = db[p];
        let k = key_of(t.schema, gone.last());
        then(
            gone_cost(db, p, gone.drop_last()),
            after(
                1,
                if has_key(t.schema, t.rows, k) {
                    free_of_charge()
                } else {
                    kids_cost(db, t.schema.kids, p, k)
                },
            ),
        )
    }
}

/// What it costs to know that every row has its parents, after `new` rows were put into `p` and the rows `gone` taken out. A table without
/// foreign keys, and without any to it, costs nothing.
#[verifier::opaque]
pub open spec fn refs_cost(db: SDb, p: Name, new: nat, gone: Seq<SRow>) -> Cost {
    let sc = db[p].schema;
    after(
        new * sc.links.len(),
        if sc.kids.len() == 0 || gone.len() == 0 {
            free_of_charge()
        } else {
            after(sc.kids.len(), gone_cost(db, p, gone))
        },
    )
}

/// No more work; of memory nothing is said.
pub open spec fn no_dearer(a: Cost, b: Cost) -> bool {
    a.reads <= b.reads && a.writes <= b.writes && a.cmps <= b.cmps
}

proof fn lemma_links_up(t: STable, i: nat, n: nat, p: Name, k: SRow)
    requires
        i <= n,
    ensures
        no_dearer(links_cost(t, i, p, k), links_cost(t, n, p, k)),
    decreases n - i,
{
    hide(kid_cost);
    if i < n {
        lemma_links_up(t, i + 1, n, p, k);
    }
}

proof fn lemma_kids_up(db: SDb, kids: Seq<Name>, i: int, p: Name, k: SRow)
    requires
        0 <= i <= kids.len(),
    ensures
        no_dearer(kids_cost(db, kids.take(i), p, k), kids_cost(db, kids, p, k)),
    decreases kids.len() - i,
{
    hide(links_cost);
    if i < kids.len() {
        lemma_kids_up(db, kids, i + 1, p, k);
        assert(kids.take(i + 1).drop_last() =~= kids.take(i));
    } else {
        assert(kids.take(i) =~= kids);
    }
}

proof fn lemma_gone_up(db: SDb, p: Name, gone: Seq<SRow>, i: int)
    requires
        0 <= i <= gone.len(),
    ensures
        no_dearer(gone_cost(db, p, gone.take(i)), gone_cost(db, p, gone)),
    decreases gone.len() - i,
{
    hide(kids_cost);
    if i < gone.len() {
        lemma_gone_up(db, p, gone, i + 1);
        assert(gone.take(i + 1).drop_last() =~= gone.take(i));
    } else {
        assert(gone.take(i) =~= gone);
    }
}

/// `t` is what is needed to scan the table `n`.
pub open spec fn kid_ok(t: Vec<Tab>, n: Name, db: SDb) -> bool {
    t@.len() == 1 && tabs_ok(t@, db) && t@[0].name@ == n && t@[0].schema@ == db[n].schema
}

pub open spec fn kids_ok(ks: Seq<Vec<Tab>>, ns: Seq<Name>, db: SDb) -> bool {
    ks.len() == ns.len() && forall|j: int| 0 <= j < ks.len() ==> kid_ok(#[trigger] ks[j], ns[j], db)
}

/// The key `k` of `p` can be compared with every foreign key to it.
pub open spec fn like_all(t: STable, p: Name, k: SRow) -> bool {
    forall|j: int, i: int|
        0 <= j < t.schema.links.len() && 0 <= i < t.rows.len() && t.schema.links[j].table == p ==> like_key(
            (#[trigger] t.schema.links[j]).cols,
            #[trigger] t.rows[i],
            k,
        )
}

#[verifier::spinoff_prover]
fn refers_exec<M: OrderedMap>(m: &mut Meter<M>, t: &Vec<Tab>, p: &Vec<u8>, k: &Vec<Value>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<
    bool,
    M::Error,
>)
    requires
        ready(*old(m), db),
        kid_ok(*t, n, db),
        like_all(db[n], p@, vals(k@)),
        forall|j: int|
            0 <= j < db[n].schema.links.len() && (#[trigger] db[n].schema.links[j]).table == p@ ==> db[n].schema.links[j].cols.len() == k@.len(),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), links_cost(db[n], db[n].schema.links.len(), p@, vals(k@)), 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == refers_all(db[n], p@, vals(k@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(kid_cost);
    hide(some_at);
    hide(like_key);
    let ghost kv = vals(k@);
    let ghost t0 = db[n];
    let links = &t[0].schema.links;
    assert(linksv(links@) == t0.schema.links);
    let mut found = false;
    let mut i = 0;
    while i < links.len()
        invariant
            i <= links@.len(),
            linksv(links@) == t0.schema.links,
            t0 == db[n],
            kv == vals(k@),
            kid_ok(*t, n, db),
            like_all(t0, p@, kv),
            forall|j: int| 0 <= j < t0.schema.links.len() && (#[trigger] t0.schema.links[j]).table == p@ ==> t0.schema.links[j].cols.len() == k@.len(),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), links_cost(t0, i as nat, p@, kv), 0, true),
            found == refers(t0, i as nat, p@, kv),
        decreases links@.len() - i,
    {
        let l = &links[i];
        let ghost sl = t0.schema.links[i as int];
        proof {
            lemma_links_up(t0, (i + 1) as nat, links@.len(), p@, kv);
        }
        assert(sl == l@);
        if same(l.table.as_slice(), p.as_slice()) {
            match some_at_exec(m, t, &l.cols, k, Ghost(db)) {
                Err(e) => return Err(e),
                Ok(b) => {
                    proof {
                        if b {
                            assert(refers(t0, (i + 1) as nat, p@, kv));
                        }
                    }
                    found = found || b;
                },
            }
        }
        proof {
            if refers(t0, (i + 1) as nat, p@, kv) {
                let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] t0.schema.links[j]).table == p@ && some_at(t0.schema.links[j].cols, t0.rows, kv);
                if j < i {
                    assert(refers(t0, i as nat, p@, kv));
                }
            }
        }
        i += 1;
    }
    Ok(found)
}

/// What each table with a foreign key to `p` must be for the search: of the types of `k`.
pub open spec fn like_kids(db: SDb, kids: Seq<Name>, p: Name, k: SRow) -> bool {
    forall|x: int|
        0 <= x < kids.len() ==> {
            let t = db[#[trigger] kids[x]];
            &&& like_all(t, p, k)
            &&& forall|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == p ==> t.schema.links[j].cols.len() == k.len()
        }
}

#[verifier::spinoff_prover]
fn needed_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    kids: &Vec<Vec<Tab>>,
    p: &Vec<u8>,
    k: &Vec<Value>,
    Ghost(ns): Ghost<Seq<Name>>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        kids_ok(kids@, ns, db),
        like_kids(db, ns, p@, vals(k@)),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), kids_cost(db, ns, p@, vals(k@)), 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == needed(db, ns, p@, vals(k@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(links_cost);
    hide(refers);
    hide(like_all);
    let ghost kv = vals(k@);
    let mut found = false;
    let mut i = 0;
    assert(ns.take(0) =~= Seq::empty());
    while i < kids.len()
        invariant
            i <= kids@.len(),
            kv == vals(k@),
            kids_ok(kids@, ns, db),
            like_kids(db, ns, p@, kv),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), kids_cost(db, ns.take(i as int), p@, kv), 0, true),
            found == needed(db, ns.take(i as int), p@, kv),
        decreases kids@.len() - i,
    {
        let ghost (a, c) = (ns.take(i as int), ns.take(i + 1));
        assert(kid_ok(kids@[i as int], ns[i as int], db));
        assert(c.drop_last() =~= a);
        assert(c.last() == ns[i as int]);
        proof {
            lemma_kids_up(db, ns, i + 1, p@, kv);
        }
        match refers_exec(m, &kids[i], p, k, Ghost(ns[i as int]), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(b) => {
                proof {
                    if b {
                        assert(refers_all(db[c[i as int]], p@, kv));
                    }
                    if found {
                        let j = choose|j: int| 0 <= j < a.len() && refers_all(db[#[trigger] a[j]], p@, kv);
                        assert(c[j] == a[j]);
                    }
                    if needed(db, c, p@, kv) {
                        let j = choose|j: int| 0 <= j < c.len() && refers_all(db[#[trigger] c[j]], p@, kv);
                        if j < i {
                            assert(a[j] == c[j]);
                        }
                    }
                }
                found = found || b;
            },
        }
        i += 1;
    }
    assert(ns.take(i as int) =~= ns);
    Ok(found)
}

/// The schemas of the tables `ns`.
pub fn load_kids<M: OrderedMap>(m: &mut Meter<M>, ns: &Vec<Vec<u8>>, Ghost(db): Ghost<SDb>) -> (r: Result<Vec<Vec<Tab>>, M::Error>)
    requires
        ready(*old(m), db),
        db_wf(db),
        forall|j: int| 0 <= j < ns@.len() ==> db.dom().contains(#[trigger] names(ns@)[j]),
    ensures
        final(m).base() == old(m).base(),
        final(m).work().reads <= old(m).work().reads + ns@.len(),
        final(m).work() == (Work { reads: final(m).work().reads, ..old(m).work() }),
        final(m).work().reads >= old(m).work().reads,
        match r {
            Ok(ks) => same_db(*old(m), *final(m), db) && kids_ok(ks@, names(ns@), db),
            Err(_) => broken(*final(m)),
        },
{
    let mut out: Vec<Vec<Tab>> = Vec::new();
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            i == out@.len(),
            db_wf(db),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            m.work() == (Work { reads: (old(m).work().reads + i) as nat, ..old(m).work() }),
            forall|j: int| 0 <= j < ns@.len() ==> db.dom().contains(#[trigger] names(ns@)[j]),
            forall|j: int| 0 <= j < i ==> kid_ok(#[trigger] out@[j], names(ns@)[j], db),
        decreases ns@.len() - i,
    {
        let ghost n = names(ns@)[i as int];
        assert(n == ns@[i as int]@);
        assert(db.dom().contains(n));
        match load_schema(m, &ns[i], Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {},
            Ok(Some(sc)) => {
                let t = one_tab(head_exec(true, &ns[i]), sc, Ghost(n), Ghost(db));
                out.push(t);
            },
        }
        i += 1;
    }
    Ok(out)
}

// ==== the rows that were taken out ====

/// No row needs the first `i` of the rows `gone` of `p`.
pub open spec fn none_needed(db: SDb, p: Name, gone: Seq<SRow>) -> bool {
    let t = db[p];
    forall|i: int|
        0 <= i < gone.len() ==> has_key(t.schema, t.rows, key_of(t.schema, #[trigger] gone[i])) || !needed(
            db,
            t.schema.kids,
            p,
            key_of(t.schema, gone[i]),
        )
}

/// The columns `cs` of a row.
pub fn key_vals(cs: &Vec<usize>, r: &Row) -> (k: Vec<Value>)
    requires
        forall|j: int| 0 <= j < cs@.len() ==> #[trigger] cs@[j] < r@.len(),
    ensures
        vals(k@) == cs@.map_values(|c: usize| vals(r@)[c as int]),
        k@.len() == cs@.len(),
{
    let mut out: Vec<Value> = Vec::new();
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < cs@.len() ==> #[trigger] cs@[j] < r@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == r@[cs@[j] as int]@,
        decreases cs@.len() - i,
    {
        out.push(r[cs[i]].copy());
        i += 1;
    }
    assert(vals(out@) =~= cs@.map_values(|c: usize| vals(r@)[c as int]));
    out
}

#[verifier::spinoff_prover]
pub fn none_needed_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    kids: &Vec<Vec<Tab>>,
    p: &Vec<u8>,
    gone: &Vec<Row>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(p@),
        schema_wf(sc@),
        sc@ == db[p@].schema,
        hd@ == head(true, p@),
        kids_ok(kids@, sc@.kids, db),
        wide(gone@, sc@.cols.len()),
        forall|i: int| 0 <= i < gone@.len() ==> like_kids(db, sc@.kids, p@, key_of(sc@, vals((#[trigger] gone@[i])@))),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), gone_cost(db, p@, rows(gone@)), 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == none_needed(db, p@, rows(gone@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(kids_cost);
    hide(needed);
    hide(has_key);
    hide(like_kids);
    let ghost w = rows(gone@);
    let ghost n = p@;
    let mut good = true;
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    while i < gone.len()
        invariant
            i <= gone@.len(),
            w == rows(gone@),
            n == p@,
            db.dom().contains(n),
            schema_wf(sc@),
            sc@ == db[n].schema,
            hd@ == head(true, n),
            kids_ok(kids@, sc@.kids, db),
            wide(gone@, sc@.cols.len()),
            forall|i: int| 0 <= i < gone@.len() ==> like_kids(db, sc@.kids, n, key_of(sc@, vals((#[trigger] gone@[i])@))),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), gone_cost(db, n, w.take(i as int)), 0, true),
            good == none_needed(db, n, w.take(i as int)),
        decreases gone@.len() - i,
    {
        let ghost (a, c) = (w.take(i as int), w.take(i + 1));
        let g = &gone[i];
        let ghost gv = vals(g@);
        let ghost k = key_of(sc@, gv);
        proof {
            assert(gone@[i as int]@.len() == sc@.cols.len());
            assert(c.drop_last() =~= a);
            assert(c.last() == gv);
            lemma_gone_up(db, n, w, i + 1);
            assert(like_kids(db, sc@.kids, n, k));
        }
        let key = row_key_exec(hd, sc, g, Ghost(n));
        let here = match has_key_exec(m, &key, Ghost(n), Ghost(k), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(b) => b,
        };
        let mut fine = true;
        if !here {
            let kv = key_vals(&sc.pk, g);
            assert(vals(kv@) =~= k);
            match needed_exec(m, kids, p, &kv, Ghost(sc@.kids), Ghost(db)) {
                Err(e) => return Err(e),
                Ok(b) => fine = !b,
            }
        }
        proof {
            assert forall|x: int| 0 <= x < i implies a[x] == #[trigger] c[x] by {
            }
            assert(c[i as int] == gv);
            assert(none_needed(db, n, c) == (none_needed(db, n, a) && fine)) by {
                if none_needed(db, n, c) {
                    assert forall|x: int| 0 <= x < a.len() implies has_key(sc@, db[n].rows, key_of(sc@, #[trigger] a[x])) || !needed(
                        db,
                        sc@.kids,
                        n,
                        key_of(sc@, a[x]),
                    ) by {
                        assert(c[x] == a[x]);
                    }
                }
            }
        }
        good = good && fine;
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(good)
}

// ==== the rows that were put in ====

/// `sem::link_key` as a key of the parent, if it has no NULL.
fn link_key_exec(hd: &Vec<u8>, cs: &Vec<usize>, r: &Row, Ghost(l): Ghost<SLink>, Ghost(n): Ghost<Name>) -> (k: Option<Vec<u8>>)
    requires
        hd@ == head(true, n),
        l.cols == cs@,
        forall|j: int| 0 <= j < cs@.len() ==> #[trigger] cs@[j] < r@.len(),
    ensures
        match k {
            None => has_null(link_key(l, vals(r@))),
            Some(k) => !has_null(link_key(l, vals(r@))) && k@ == row_key(n, link_key(l, vals(r@))),
        },
{
    let mut out = copy_bytes(hd.as_slice());
    let ghost w = link_key(l, vals(r@));
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(out@ =~= hd@ + enc_vals(w.take(0)));
    while i < cs.len()
        invariant
            i <= cs@.len(),
            l.cols == cs@,
            w == link_key(l, vals(r@)),
            forall|j: int| 0 <= j < cs@.len() ==> #[trigger] cs@[j] < r@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] w[j] is Null),
            out@ == hd@ + enc_vals(w.take(i as int)),
        decreases cs@.len() - i,
    {
        let v = &r[cs[i]];
        assert(w[i as int] == v@);
        if let Val::Null = v {
            assert(has_null(w));
            return None;
        }
        push_val(&mut out, v);
        proof {
            lemma_enc_push(w.take(i as int), v@);
            assert(w.take(i as int).push(v@) =~= w.take(i + 1));
            assert(out@ =~= hd@ + enc_vals(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Some(out)
}

/// Each of the rows `w` has the parents that the first `i` of the foreign keys `ls` name.
pub open spec fn parents(db: SDb, ls: Seq<SLink>, i: nat, w: Seq<SRow>) -> bool {
    forall|j: int, x: int| 0 <= j < i && 0 <= x < w.len() ==> has_parent(#[trigger] ls[j], #[trigger] w[x], db[ls[j].table])
}

#[verifier::spinoff_prover]
fn has_parents<M: OrderedMap>(m: &mut Meter<M>, l: &Link, new: &Vec<Row>, Ghost(db): Ghost<SDb>) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        db.dom().contains(l@.table),
        forall|x: int, j: int| 0 <= x < new@.len() && 0 <= j < l@.cols.len() ==> #[trigger] l@.cols[j] < (#[trigger] new@[x])@.len(),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: new@.len(), ..free_of_charge() }, 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == parents(db, seq![l@], 1, rows(new@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(has_key);
    hide(has_null);
    let ghost w = rows(new@);
    let ghost p = db[l@.table];
    let hd = head_exec(true, &l.table);
    let mut good = true;
    let mut i = 0;
    while i < new.len()
        invariant
            i <= new@.len(),
            w == rows(new@),
            p == db[l@.table],
            db.dom().contains(l@.table),
            hd@ == head(true, l@.table),
            forall|x: int, j: int| 0 <= x < new@.len() && 0 <= j < l@.cols.len() ==> #[trigger] l@.cols[j] < (#[trigger] new@[x])@.len(),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), Cost { reads: i as nat, ..free_of_charge() }, 0, true),
            good == forall|x: int| 0 <= x < i ==> has_parent(l@, #[trigger] w[x], p),
        decreases new@.len() - i,
    {
        let ghost r = vals(new@[i as int]@);
        assert(w[i as int] == r);
        let mut fine = true;
        if let Some(k) = link_key_exec(&hd, &l.cols, &new[i], Ghost(l@), Ghost(l@.table)) {
            match has_key_exec(m, &k, Ghost(l@.table), Ghost(link_key(l@, r)), Ghost(db)) {
                Err(e) => return Err(e),
                Ok(b) => fine = b,
            }
        }
        assert(fine == has_parent(l@, r, p));
        good = good && fine;
        i += 1;
    }
    assert(seq![l@][0] == l@);
    Ok(good)
}

/// Whether the rows `new` of `n` have their parents.
#[verifier::spinoff_prover]
fn parents_exec<M: OrderedMap>(m: &mut Meter<M>, sc: &Schema, new: &Vec<Row>, Ghost(db): Ghost<SDb>) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        schema_wf(sc@),
        wide(new@, sc@.cols.len()),
        forall|j: int| 0 <= j < sc@.links.len() ==> db.dom().contains((#[trigger] sc@.links[j]).table),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: new@.len() * sc@.links.len(), ..free_of_charge() }, 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == parents(db, sc@.links, sc@.links.len(), rows(new@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(has_parent);
    let ghost ls = sc@.links;
    let ghost w = rows(new@);
    let ghost n = new@.len();
    let mut good = true;
    let mut i = 0;
    assert(n * 0 == 0);
    while i < sc.links.len()
        invariant
            i <= sc.links@.len(),
            ls == sc@.links,
            w == rows(new@),
            n == new@.len(),
            schema_wf(sc@),
            wide(new@, sc@.cols.len()),
            forall|j: int| 0 <= j < ls.len() ==> db.dom().contains((#[trigger] ls[j]).table),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), Cost { reads: n * (i as nat), ..free_of_charge() }, 0, true),
            good == parents(db, ls, i as nat, w),
        decreases sc.links@.len() - i,
    {
        let l = &sc.links[i];
        assert(ls[i as int] == l@);
        proof {
            crate::change::lemma_mul_step(i as nat, n);
            crate::change::lemma_mul_up((i + 1) as nat, ls.len(), n);
            assert(n * (i as nat) == (i as nat) * n && n * ((i + 1) as nat) == ((i + 1) as nat) * n && n * ls.len() == ls.len() * n) by (nonlinear_arith);
        }
        match has_parents(m, l, new, Ghost(db)) {
            Err(e) => return Err(e),
            Ok(b) => {
                proof {
                    let one = seq![l@];
                    assert(one[0] == l@);
                    if parents(db, ls, (i + 1) as nat, w) {
                        assert forall|j: int, x: int| 0 <= j < 1 && 0 <= x < w.len() implies has_parent(#[trigger] one[j], #[trigger] w[x], db[one[j].table]) by {
                            assert(has_parent(ls[i as int], w[x], db[l@.table]));
                        }
                    }
                    if good && b {
                        assert forall|j: int, x: int| 0 <= j < i + 1 && 0 <= x < w.len() implies has_parent(#[trigger] ls[j], #[trigger] w[x], db[ls[j].table]) by {
                            if j == i {
                                assert(has_parent(one[0], w[x], db[l@.table]));
                            }
                        }
                    }
                }
                good = good && b;
            },
        }
        i += 1;
    }
    Ok(good)
}

// ==== at the end of a statement ====

/// The rows of `n` are those from before, but that the rows `new` came and that the keys of `gone` may be missing.
pub open spec fn moved(sc: SSchema, was: Seq<SRow>, now: Seq<SRow>, new: Seq<SRow>, gone: Seq<SRow>) -> bool {
    &&& forall|i: int| 0 <= i < now.len() ==> was.contains(#[trigger] now[i]) || new.contains(now[i])
    &&& forall|i: int| 0 <= i < new.len() ==> now.contains(#[trigger] new[i])
    &&& forall|i: int| 0 <= i < was.len() ==> has_key(sc, now, key_of(sc, #[trigger] was[i])) || has_key(sc, gone, key_of(sc, was[i]))
    &&& forall|i: int| 0 <= i < gone.len() ==> row_ok(sc, #[trigger] gone[i])
}

/// A key of a table has no NULL.
pub proof fn lemma_key_full(sc: SSchema, r: SRow)
    requires
        schema_wf(sc),
        row_ok(sc, r),
    ensures
        !has_null(key_of(sc, r)),
{
    let k = key_of(sc, r);
    if has_null(k) {
        let j = choose|j: int| 0 <= j < k.len() && #[trigger] k[j] == Val::<Seq<u8>>::Null;
        assert(sc.pk[j] < sc.cols.len() && sc.cols[sc.pk[j] as int].not_null);
        lemma_cell(sc.cols, r, sc.pk[j] as int);
    }
}

/// If the new rows have their parents and no row needs one that has gone, then all is well: the others had theirs.
#[verifier::spinoff_prover]
proof fn lemma_refs_ok(was: SDb, n: Name, db: SDb, new: Seq<SRow>, gone: Seq<SRow>)
    requires
        tied(was),
        was.dom().contains(n),
        db == with_rows(was, n, db[n].rows),
        moved(was[n].schema, was[n].rows, db[n].rows, new, gone),
        parents(db, was[n].schema.links, was[n].schema.links.len(), new),
        none_needed(db, n, gone),
    ensures
        refs_ok(db),
{
    hide(has_key);
    hide(row_ok);
    hide(has_null);
    reveal(tied);
    reveal(refs_ok);
    let sc = was[n].schema;
    let now = db[n].rows;
    assert forall|x: Name, k: int, i: int| #[trigger] link_at(db, x, k) && 0 <= i < db[x].rows.len() implies has_parent(
        db[x].schema.links[k],
        #[trigger] db[x].rows[i],
        db[db[x].schema.links[k].table],
    ) by {
        let l = was[x].schema.links[k];
        let r = db[x].rows[i];
        assert(link_at(was, x, k));
        if x == n && new.contains(r) {
            let y = choose|y: int| 0 <= y < new.len() && new[y] == r;
            assert(has_parent(sc.links[k], new[y], db[sc.links[k].table]));
        } else {
            let y = if x == n {
                assert(was[n].rows.contains(now[i]));
                choose|y: int| 0 <= y < was[n].rows.len() && was[n].rows[y] == r
            } else {
                i
            };
            assert(has_parent(l, was[x].rows[y], was[l.table]));
            if l.table == n && !has_null(link_key(l, r)) {
                let key = link_key(l, r);
                assert(has_key(sc, was[n].rows, key));
                assert(exists|z: int| 0 <= z < was[n].rows.len() && key_of(sc, #[trigger] was[n].rows[z]) == key) by {
                    reveal(has_key);
                }
                let z = choose|z: int| 0 <= z < was[n].rows.len() && key_of(sc, #[trigger] was[n].rows[z]) == key;
                if !has_key(sc, now, key) {
                    assert(has_key(sc, gone, key));
                    assert(exists|g: int| 0 <= g < gone.len() && key_of(sc, #[trigger] gone[g]) == key) by {
                        reveal(has_key);
                    }
                    let g = choose|g: int| 0 <= g < gone.len() && key_of(sc, #[trigger] gone[g]) == key;
                    assert(!needed(db, sc.kids, n, key_of(sc, gone[g])));
                    let c = choose|c: int| 0 <= c < sc.kids.len() && sc.kids[c] == x;
                    let t = db[x];
                    assert(t.schema.links[k] == l);
                    assert(l.cols.map_values(|c: usize| t.rows[i][c as int]) =~= key);
                    assert(some_at(l.cols, t.rows, key));
                    assert(refers_all(db[sc.kids[c]], n, key));
                }
            }
        }
    }
}

/// And if not, one has none.
#[verifier::spinoff_prover]
proof fn lemma_refs_bad(was: SDb, n: Name, db: SDb, new: Seq<SRow>, gone: Seq<SRow>)
    requires
        tied(was),
        was.dom().contains(n),
        schema_wf(was[n].schema),
        db == with_rows(was, n, db[n].rows),
        moved(was[n].schema, was[n].rows, db[n].rows, new, gone),
        refs_ok(db),
    ensures
        parents(db, was[n].schema.links, was[n].schema.links.len(), new),
        none_needed(db, n, gone),
{
    hide(has_key);
    hide(row_ok);
    hide(has_null);
    hide(schema_wf);
    reveal(tied);
    reveal(refs_ok);
    let sc = was[n].schema;
    let now = db[n].rows;
    assert forall|j: int, x: int| 0 <= j < sc.links.len() && 0 <= x < new.len() implies has_parent(#[trigger] sc.links[j], #[trigger] new[x], db[sc.links[j].table]) by {
        assert(now.contains(new[x]));
        let i = choose|i: int| 0 <= i < now.len() && now[i] == new[x];
        assert(link_at(db, n, j));
        assert(has_parent(db[n].schema.links[j], db[n].rows[i], db[db[n].schema.links[j].table]));
    }
    assert forall|i: int| 0 <= i < gone.len() implies has_key(sc, now, key_of(sc, #[trigger] gone[i])) || !needed(db, sc.kids, n, key_of(sc, gone[i])) by {
        let key = key_of(sc, gone[i]);
        lemma_key_full(sc, gone[i]);
        if needed(db, sc.kids, n, key) {
            let c = choose|c: int| 0 <= c < sc.kids.len() && refers_all(db[#[trigger] sc.kids[c]], n, key);
            let x = sc.kids[c];
            assert(was.dom().contains(was[n].schema.kids[c]));
            let t = db[x];
            let j = choose|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == n && some_at(t.schema.links[j].cols, t.rows, key);
            let l = t.schema.links[j];
            let y = choose|y: int| 0 <= y < t.rows.len() && l.cols.map_values(|c: usize| (#[trigger] t.rows[y])[c as int]) == key;
            assert(link_at(db, x, j));
            assert(has_parent(l, t.rows[y], db[l.table]));
            assert(link_key(l, t.rows[y]) =~= key);
        }
    }
}

/// The searches compare values of the same type.
#[verifier::spinoff_prover]
proof fn lemma_like_kids(was: SDb, n: Name, db: SDb, g: SRow)
    requires
        tied(was),
        was.dom().contains(n),
        db == with_rows(was, n, db[n].rows),
        db_wf(db),
        row_ok(was[n].schema, g),
    ensures
        like_kids(db, was[n].schema.kids, n, key_of(was[n].schema, g)),
{
    hide(row_ok);
    hide(schema_wf);
    hide(like_key);
    reveal(tied);
    reveal(db_wf);
    let sc = was[n].schema;
    let k = key_of(sc, g);
    assert forall|x: int| 0 <= x < sc.kids.len() implies {
        let t = db[#[trigger] sc.kids[x]];
        &&& like_all(t, n, k)
        &&& forall|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == n ==> t.schema.links[j].cols.len() == k.len()
    } by {
        let c = sc.kids[x];
        assert(was.dom().contains(was[n].schema.kids[x]));
        let t = db[c];
        assert(db.dom().contains(c) && db.dom().contains(n));
        assert(table_wf(t) && table_wf(db[n]));
        assert forall|j: int, i: int| 0 <= j < t.schema.links.len() && 0 <= i < t.rows.len() && t.schema.links[j].table == n implies like_key(
            (#[trigger] t.schema.links[j]).cols,
            #[trigger] t.rows[i],
            k,
        ) by {
            assert(link_at(was, c, j));
            assert(row_ok(t.schema, t.rows[i]));
            lemma_like(t.schema.links[j], t.schema, sc, t.rows[i], g);
        }
        assert forall|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == n implies t.schema.links[j].cols.len() == k.len() by {
            assert(link_at(was, c, j));
        }
    }
}

/// `sem::refs_ok`, after a statement that changed the rows of `p`; before it, all was well.
#[verifier::spinoff_prover]
pub fn refs_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    p: &Vec<u8>,
    new: &Vec<Row>,
    gone: &Vec<Row>,
    Ghost(was): Ghost<SDb>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        tied(was),
        crate::change::at_table(was, p@, sc@, hd@),
        db_wf(db),
        db == with_rows(was, p@, db[p@].rows),
        moved(sc@, was[p@].rows, db[p@].rows, rows(new@), rows(gone@)),
        wide(new@, sc@.cols.len()),
        wide(gone@, sc@.cols.len()),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), refs_cost(db, p@, new@.len(), rows(gone@)), 0, r is Ok),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && b == refs_ok(db),
            Err(_) => broken(*final(m)),
        },
{
    hide(parents);
    hide(none_needed);
    hide(gone_cost);
    hide(like_kids);
    hide(schema_wf);
    hide(row_ok);
    let ghost n = p@;
    let ghost (w, g) = (rows(new@), rows(gone@));
    proof {
        reveal(refs_cost);
        assert(new@.len() * sc@.links.len() >= 0) by (nonlinear_arith);
        assert forall|j: int| 0 <= j < sc@.links.len() implies db.dom().contains((#[trigger] sc@.links[j]).table) by {
            reveal(tied);
            assert(link_at(was, n, j));
        }
        assert forall|j: int| 0 <= j < sc@.kids.len() implies db.dom().contains(#[trigger] names(sc.kids@)[j]) by {
            reveal(tied);
            assert(was.dom().contains(was[n].schema.kids[j]));
        }
        assert forall|i: int| 0 <= i < gone@.len() implies like_kids(db, sc@.kids, n, key_of(sc@, vals((#[trigger] gone@[i])@))) by {
            assert(row_ok(sc@, g[i]));
            lemma_like_kids(was, n, db, g[i]);
        }
        if refs_ok(db) {
            lemma_refs_bad(was, n, db, w, g);
        }
        if parents(db, sc@.links, sc@.links.len(), w) && none_needed(db, n, g) {
            lemma_refs_ok(was, n, db, w, g);
        }
    }
    let good = match parents_exec(m, sc, new, Ghost(db)) {
        Err(e) => return Err(e),
        Ok(b) => b,
    };
    if sc.kids.len() == 0 || gone.len() == 0 {
        assert(none_needed(db, n, g)) by {
            reveal(none_needed);
            reveal(needed);
        }
        return Ok(good);
    }
    if !good {
        return Ok(false);
    }
    let kids = match load_kids(m, &sc.kids, Ghost(db)) {
        Err(e) => return Err(e),
        Ok(ks) => ks,
    };
    none_needed_exec(m, hd, sc, &kids, p, gone, Ghost(db))
}

/// `refs_cost`, and what undoes the statement if a row is without its parent: `new` rows are taken out and `gone` put back.
#[verifier::opaque]
pub open spec fn settle_cost(db: SDb, p: Name, new: nat, look: Seq<SRow>, gone: nat) -> Cost {
    let c = refs_cost(db, p, new, look);
    if refs_ok(db) {
        c
    } else {
        then(c, then(move_cost(db[p].schema, new), move_cost(db[p].schema, gone)))
    }
}

/// `grow` has the rows of both.
pub proof fn lemma_grow_has(sc: SSchema, base: Seq<SRow>, hs: Seq<SRow>, r: SRow)
    requires
        table_wf(tbl(sc, base)),
        fresh(sc, base, hs),
    ensures
        grow(sc, base, hs).contains(r) == (base.contains(r) || hs.contains(r)),
    decreases hs.len(),
{
    hide(table_wf);
    hide(row_ok);
    if hs.len() > 0 {
        let d = hs.drop_last();
        let g = grow(sc, base, d);
        let x = hs.last();
        lemma_grow_has(sc, base, d, r);
        lemma_grow_wf(sc, base, d);
        assert(sorted_rows(sc, g)) by {
            reveal(table_wf);
        }
        assert(!has_key(sc, g, key_of(sc, x)));
        let i = lemma_insert_key(sc, g, x);
        let s = g.insert(i, x);
        assert(hs =~= d.push(x));
        lemma_insert_has(g, i, x, r);
        lemma_push_has(d, x, r);
    }
}

pub proof fn lemma_insert_has(s: Seq<SRow>, i: int, x: SRow, r: SRow)
    requires
        0 <= i <= s.len(),
    ensures
        s.insert(i, x).contains(r) == (s.contains(r) || r == x),
{
    let t = s.insert(i, x);
    if s.contains(r) {
        let j = choose|j: int| 0 <= j < s.len() && s[j] == r;
        assert(t[if j < i { j } else { j + 1 }] == r);
    }
    assert(t[i] == x);
    if t.contains(r) && r != x {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == r;
        assert(s[if j < i { j } else { j - 1 }] == r);
    }
}

pub proof fn lemma_push_has(s: Seq<SRow>, x: SRow, r: SRow)
    ensures
        s.push(x).contains(r) == (s.contains(r) || r == x),
{
    assert(s.push(x) =~= s.insert(s.len() as int, x));
    lemma_insert_has(s, s.len() as int, x, r);
}

pub proof fn lemma_has_key_of(sc: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        rs.contains(r),
    ensures
        has_key(sc, rs, key_of(sc, r)),
{
    let i = choose|i: int| 0 <= i < rs.len() && rs[i] == r;
    assert(key_of(sc, rs[i]) == key_of(sc, r));
}

/// What a statement did that took out `gone` and put in `new`.
#[verifier::spinoff_prover]
proof fn lemma_moved(sc: SSchema, base: Seq<SRow>, new: Seq<SRow>, gone: Seq<SRow>, look: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
        fresh(sc, base, new),
        fresh(sc, base, gone),
        look == gone || (look.len() == 0 && forall|i: int|
            0 <= i < grow(sc, base, gone).len() ==> has_key(sc, grow(sc, base, new), key_of(sc, #[trigger] grow(sc, base, gone)[i]))),
    ensures
        moved(sc, grow(sc, base, gone), grow(sc, base, new), new, look),
{
    hide(table_wf);
    hide(row_ok);
    hide(has_key);
    hide(grow);
    hide(fresh);
    let was = grow(sc, base, gone);
    let now = grow(sc, base, new);
    assert forall|i: int| 0 <= i < now.len() implies was.contains(#[trigger] now[i]) || new.contains(now[i]) by {
        lemma_grow_has(sc, base, new, now[i]);
        lemma_grow_has(sc, base, gone, now[i]);
    }
    assert forall|i: int| 0 <= i < new.len() implies now.contains(#[trigger] new[i]) by {
        lemma_grow_has(sc, base, new, new[i]);
    }
    assert forall|i: int| 0 <= i < was.len() implies has_key(sc, now, key_of(sc, #[trigger] was[i])) || has_key(sc, look, key_of(sc, was[i])) by {
        lemma_grow_has(sc, base, gone, was[i]);
        if look.contains(was[i]) {
            lemma_has_key_of(sc, look, was[i]);
        }
        if base.contains(was[i]) {
            lemma_grow_has(sc, base, new, was[i]);
            lemma_has_key_of(sc, now, was[i]);
        }
    }
    assert forall|i: int| 0 <= i < look.len() implies row_ok(sc, #[trigger] look[i]) by {
        lemma_fresh_take(sc, base, gone, i + 1);
        lemma_grow_step(sc, base, gone, i);
    }
}

/// The end of a statement that took the rows `gone` out of the table `p` and put the rows `new` in: if a row is without a parent now, all is
/// put back. If `!look`, no key has gone.
#[verifier::spinoff_prover]
pub fn settle<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    p: &Vec<u8>,
    new: &Vec<Row>,
    gone: &Vec<Row>,
    look: bool,
    Ghost(was): Ghost<SDb>,
    Ghost(base): Ghost<Seq<SRow>>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        tied(was),
        at_table(was, p@, sc@, hd@),
        table_wf(tbl(sc@, base)),
        wide(new@, sc@.cols.len()),
        wide(gone@, sc@.cols.len()),
        fresh(sc@, base, rows(gone@)),
        grow(sc@, base, rows(gone@)) == was[p@].rows,
        insert_all(sc@, base, rows(new@)) matches Ok(rs) && ready(*old(m), with_rows(was, p@, rs)) && (!look ==> forall|i: int|
            0 <= i < was[p@].rows.len() ==> has_key(sc@, rs, key_of(sc@, #[trigger] was[p@].rows[i]))),
    ensures
        final(m).base() == old(m).base(),
        ({
            let d = with_rows(was, p@, insert_all(sc@, base, rows(new@))->Ok_0);
            &&& spent(
                old(m).work(),
                final(m).work(),
                settle_cost(d, p@, new@.len(), if look { rows(gone@) } else { Seq::empty() }, gone@.len()),
                0,
                !(r matches Err(DbErr::Store(_))),
            )
            &&& match r {
                Ok(_) => refs_ok(d) && ready(*final(m), d),
                Err(DbErr::Sql(e)) => !refs_ok(d) && e == SqlErr::ForeignKey && ready(*final(m), was),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(table_wf);
    hide(fresh);
    hide(grow);
    hide(row_ok);
    hide(moved);
    let ghost n = p@;
    let ghost rs = insert_all(sc@, base, rows(new@))->Ok_0;
    let ghost d = with_rows(was, n, rs);
    let ghost sn = rows(new@);
    let ghost seen: Seq<SRow> = if look { rows(gone@) } else { Seq::empty() };
    proof {
        reveal(settle_cost);
        assert(sn.take(0) =~= Seq::empty());
        assert(sn.skip(0) =~= sn);
        assert(fresh(sc@, base, sn.take(0)) && grow(sc@, base, sn.take(0)) == base) by {
            reveal(fresh);
            reveal(grow);
        }
        lemma_insert_all_grow(sc@, base, sn, 0);
        lemma_moved(sc@, base, sn, rows(gone@), seen);
        assert(sn.take(new@.len() as int) =~= sn);
        lemma_grow_wf(sc@, base, sn);
        lemma_with_wf(was, n, rs);
    }
    let none = nothing();
    assert(rows(none@) =~= Seq::empty());
    let ok = match refs_exec(m, hd, sc, p, new, if look { gone } else { &none }, Ghost(was), Ghost(d)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(b) => b,
    };
    if ok {
        return Ok(());
    }
    if let Err(e) = del_rows(m, hd, sc, new, new.len(), Ghost(n), Ghost(was), Ghost(base)) {
        return Err(DbErr::Store(e));
    }
    if let Err(e) = put_rows(m, hd, sc, gone, Ghost(n), Ghost(was), Ghost(base)) {
        return Err(DbErr::Store(e));
    }
    proof {
        lemma_with_same(was, n);
    }
    Err(DbErr::Sql(SqlErr::ForeignKey))
}

proof fn lemma_with_wf(db: SDb, n: Name, rs: Seq<SRow>)
    requires
        db_wf(db),
        db.dom().contains(n),
        table_wf(tbl(db[n].schema, rs)),
    ensures
        db_wf(with_rows(db, n, rs)),
{
    hide(table_wf);
    reveal(db_wf);
    let d = with_rows(db, n, rs);
    assert forall|x: Name| #[trigger] d.dom().contains(x) implies table_wf(d[x]) && x.len() <= MAX_NAME by {
        assert(db.dom().contains(x));
    }
}

// ==== an UPDATE that leaves the keys alone ====

pub fn keeps_key_exec(sc: &Schema, out: &Vec<XExpr>) -> (r: bool)
    requires
        schema_wf(sc@),
        out@.len() == sc@.cols.len(),
    ensures
        r == keeps_key(sc@, rvs(out@)),
{
    let mut i = 0;
    while i < sc.pk.len()
        invariant
            i <= sc.pk@.len(),
            schema_wf(sc@),
            out@.len() == sc@.cols.len(),
            forall|k: int| 0 <= k < i ==> rvs(out@)[#[trigger] sc@.pk[k] as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(sc@.pk[k]),
        decreases sc.pk@.len() - i,
    {
        let c = sc.pk[i];
        assert(sc@.pk[i as int] == c && c < sc@.cols.len());
        assert(rvs(out@)[c as int] == rv(out@[c as int]));
        match &out[c] {
            RExpr::Col(d) if *d == c => {},
            _ => return false,
        }
        i += 1;
    }
    true
}

pub proof fn lemma_eval_all_at(es: Seq<SRExpr>, row: SRow, k: int)
    requires
        eval_all(es, row) is Ok,
        0 <= k < es.len(),
    ensures
        eval_all(es, row)->Ok_0.len() == es.len(),
        eval(es[k], row) == Ok::<SVal, SqlErr>(eval_all(es, row)->Ok_0[k]),
    decreases es.len(),
{
    hide(eval);
    lemma_eval_all_len(es, row);
    lemma_eval_all_len(es.drop_last(), row);
    if k < es.len() - 1 {
        lemma_eval_all_at(es.drop_last(), row, k);
    }
}

/// Each row that the condition picks gave a new one.
proof fn lemma_new_of(pred: SRExpr, out: Seq<SRExpr>, rs: Seq<SRow>, r: SRow) -> (j: int)
    requires
        collect(SStage { pred, out, cap: None }, rs) is Ok,
        hits(pred, rs).contains(r),
    ensures
        0 <= j < collect(SStage { pred, out, cap: None }, rs)->Ok_0.len(),
        eval_all(out, r) == Ok::<SRow, SqlErr>(collect(SStage { pred, out, cap: None }, rs)->Ok_0[j]),
    decreases rs.len(),
{
    hide(eval_all);
    let q = SStage { pred, out, cap: None };
    let d = rs.drop_last();
    crate::query::lemma_steps_last(q, Ok(Seq::empty()), rs);
    let h = hits(pred, d);
    if h.contains(r) {
        lemma_new_of(pred, out, d, r)
    } else {
        lemma_push_has(h, rs.last(), r);
        collect(q, rs)->Ok_0.len() - 1
    }
}

/// The rows `gone` were replaced one by one with rows that have their keys.
#[verifier::spinoff_prover]
pub proof fn lemma_keys_move(sc: SSchema, rs: Seq<SRow>, base: Seq<SRow>, gone: Seq<SRow>, new: Seq<SRow>, now: Seq<SRow>)
    requires
        table_wf(tbl(sc, base)),
        fresh(sc, base, gone),
        grow(sc, base, gone) == rs,
        new.len() == gone.len(),
        forall|i: int| 0 <= i < new.len() ==> (#[trigger] new[i]).len() == sc.cols.len(),
        forall|i: int| 0 <= i < new.len() ==> key_of(sc, #[trigger] new[i]) == key_of(sc, gone[i]),
        insert_all(sc, base, new) == Ok::<Seq<SRow>, SqlErr>(now),
    ensures
        forall|i: int| 0 <= i < rs.len() ==> has_key(sc, now, key_of(sc, #[trigger] rs[i])),
{
    hide(table_wf);
    hide(has_key);
    hide(grow);
    hide(fresh);
    hide(key_of);
    assert(new.take(0) =~= Seq::empty());
    assert(new.skip(0) =~= new);
    assert(fresh(sc, base, new.take(0)) && grow(sc, base, new.take(0)) == base) by {
        reveal(fresh);
        reveal(grow);
    }
    lemma_insert_all_grow(sc, base, new, 0);
    assert forall|i: int| 0 <= i < rs.len() implies has_key(sc, now, key_of(sc, #[trigger] rs[i])) by {
        let r = rs[i];
        assert(rs.contains(r));
        lemma_grow_has(sc, base, gone, r);
        if base.contains(r) {
            lemma_grow_has(sc, base, new, r);
            lemma_has_key_of(sc, now, r);
        } else {
            let j = choose|j: int| 0 <= j < gone.len() && gone[j] == r;
            let u = new[j];
            assert(new.contains(u));
            lemma_grow_has(sc, base, new, u);
            lemma_has_key_of(sc, now, u);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_keys_stay(sc: SSchema, rs: Seq<SRow>, pred: SRExpr, out: Seq<SRExpr>, now: Seq<SRow>)
    requires
        table_wf(tbl(sc, rs)),
        keeps_key(sc, out),
        out.len() == sc.cols.len(),
        collect(SStage { pred, out, cap: None }, rs) matches Ok(new) && insert_all(sc, kept(pred, rs), new) == Ok::<Seq<SRow>, SqlErr>(now),
    ensures
        forall|i: int| 0 <= i < rs.len() ==> has_key(sc, now, key_of(sc, #[trigger] rs[i])),
{
    hide(table_wf);
    hide(has_key);
    hide(grow);
    hide(fresh);
    hide(eval_all);
    hide(kept);
    let q = SStage { pred, out, cap: None };
    let new = collect(q, rs)->Ok_0;
    let base = kept(pred, rs);
    lemma_split(sc, rs, pred);
    crate::exec::lemma_steps_width(q, Ok(Seq::empty()), rs);
    assert(new.take(0) =~= Seq::empty());
    assert(new.skip(0) =~= new);
    assert(fresh(sc, base, new.take(0)) && grow(sc, base, new.take(0)) == base) by {
        reveal(fresh);
        reveal(grow);
    }
    lemma_insert_all_grow(sc, base, new, 0);
    assert forall|i: int| 0 <= i < rs.len() implies has_key(sc, now, key_of(sc, #[trigger] rs[i])) by {
        let r = rs[i];
        lemma_grow_has(sc, base, hits(pred, rs), r);
        if base.contains(r) {
            lemma_grow_has(sc, base, new, r);
            lemma_has_key_of(sc, now, r);
        } else {
            let j = lemma_new_of(pred, out, rs, r);
            let u = new[j];
            assert(row_ok(sc, r) && schema_wf(sc)) by {
                reveal(table_wf);
            }
            assert forall|k: int| 0 <= k < sc.pk.len() implies u[sc.pk[k] as int] == r[#[trigger] sc.pk[k] as int] by {
                lemma_eval_all_at(out, r, sc.pk[k] as int);
            }
            assert(key_of(sc, u) =~= key_of(sc, r));
            lemma_grow_has(sc, base, new, u);
            lemma_has_key_of(sc, now, u);
        }
    }
}

} // verus!
