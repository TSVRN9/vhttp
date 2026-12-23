//! Every statement keeps the tables tied together (`sem::tied`): each row has the parents that its foreign keys name, and each table knows who
//! has a foreign key to it. This is about `sem` alone.
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::exec::lemma_bind_cols_ok;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::schema::lemma_pos_of;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

/// `b` is `a` as far as foreign keys can see.
pub open spec fn same_shape(a: STable, b: STable) -> bool {
    &&& b.schema.kids == a.schema.kids
    &&& b.schema.links.len() == a.schema.links.len()
    &&& b.schema.pk.len() == a.schema.pk.len()
    &&& b.rows.len() == a.rows.len()
    &&& forall|k: int|
        0 <= k < a.schema.links.len() ==> {
            let (l, m) = (#[trigger] a.schema.links[k], b.schema.links[k]);
            l.table == m.table && l.cols.len() == m.cols.len()
        }
    &&& forall|k: int, j: int|
        0 <= k < a.schema.links.len() && 0 <= j < a.schema.links[k].cols.len() ==> b.schema.cols[b.schema.links[k].cols[j] as int].ty
            == a.schema.cols[#[trigger] a.schema.links[k].cols[j] as int].ty
    &&& forall|j: int|
        0 <= j < a.schema.pk.len() ==> b.schema.cols[b.schema.pk[j] as int].ty == a.schema.cols[#[trigger] a.schema.pk[j] as int].ty
    &&& forall|i: int| 0 <= i < a.rows.len() ==> key_of(b.schema, b.rows[i]) == key_of(a.schema, #[trigger] a.rows[i])
    &&& forall|k: int, i: int|
        0 <= k < a.schema.links.len() && 0 <= i < a.rows.len() ==> link_key(b.schema.links[k], b.rows[i]) == link_key(
            #[trigger] a.schema.links[k],
            #[trigger] a.rows[i],
        )
}

pub proof fn lemma_shape_self(t: STable)
    ensures
        same_shape(t, t),
{
}

proof fn lemma_shape_key(a: STable, b: STable, k: SRow)
    requires
        same_shape(a, b),
    ensures
        has_key(a.schema, a.rows, k) == has_key(b.schema, b.rows, k),
{
    if has_key(a.schema, a.rows, k) {
        let i = choose|i: int| 0 <= i < a.rows.len() && key_of(a.schema, #[trigger] a.rows[i]) == k;
        assert(key_of(b.schema, b.rows[i]) == k);
    }
    if has_key(b.schema, b.rows, k) {
        let i = choose|i: int| 0 <= i < b.rows.len() && key_of(b.schema, #[trigger] b.rows[i]) == k;
        assert(key_of(a.schema, a.rows[i]) == k);
    }
}

pub proof fn lemma_same_shapes(a: SDb, b: SDb)
    requires
        tied(a),
        a.dom() == b.dom(),
        forall|n: Name| #[trigger] a.dom().contains(n) ==> same_shape(a[n], b[n]),
    ensures
        tied(b),
{
    reveal(tied);
    reveal(refs_ok);
    assert(kin(b)) by {
        assert forall|n: Name, k: int| #[trigger] link_at(b, n, k) implies {
            let l = b[n].schema.links[k];
            b.dom().contains(l.table) && link_fits(l, b[n].schema, b[l.table].schema) && b[l.table].schema.kids.contains(n)
        } by {
            assert(a.dom().contains(n));
            assert(link_at(a, n, k));
            let l = a[n].schema.links[k];
            assert(same_shape(a[l.table], b[l.table]));
            let m = b[n].schema.links[k];
            assert forall|j: int| 0 <= j < m.cols.len() implies b[n].schema.cols[#[trigger] m.cols[j] as int].ty
                == b[l.table].schema.cols[b[l.table].schema.pk[j] as int].ty by {
                assert(a[n].schema.cols[l.cols[j] as int].ty == a[l.table].schema.cols[a[l.table].schema.pk[j] as int].ty);
            }
        }
        assert forall|p: Name, j: int| b.dom().contains(p) && 0 <= j < b[p].schema.kids.len() implies b.dom().contains(
            #[trigger] b[p].schema.kids[j],
        ) && links_to(b[b[p].schema.kids[j]].schema, p) by {
            assert(a.dom().contains(p));
            let c = a[p].schema.kids[j];
            assert(a.dom().contains(c));
            let k = choose|k: int| 0 <= k < a[c].schema.links.len() && (#[trigger] a[c].schema.links[k]).table == p;
            assert(b[c].schema.links[k].table == p);
        }
        assert forall|p: Name| #[trigger] b.dom().contains(p) implies b[p].schema.kids.no_duplicates() by {
            assert(a.dom().contains(p));
        }
    }
    assert forall|n: Name, k: int, i: int| #[trigger] link_at(b, n, k) && 0 <= i < b[n].rows.len() implies has_parent(
        b[n].schema.links[k],
        #[trigger] b[n].rows[i],
        b[b[n].schema.links[k].table],
    ) by {
        assert(a.dom().contains(n));
        assert(link_at(a, n, k));
        let l = a[n].schema.links[k];
        assert(has_parent(l, a[n].rows[i], a[l.table]));
        assert(a.dom().contains(l.table));
        lemma_shape_key(a[l.table], b[l.table], link_key(l, a[n].rows[i]));
    }
}

/// One table changes in what foreign keys cannot see.
pub proof fn lemma_tied_insert(db: SDb, n: Name, t: STable)
    requires
        tied(db),
        db.dom().contains(n),
        same_shape(db[n], t),
    ensures
        tied(db.insert(n, t)),
{
    let d = db.insert(n, t);
    assert(d.dom() =~= db.dom());
    assert forall|x: Name| #[trigger] db.dom().contains(x) implies same_shape(db[x], d[x]) by {
        lemma_shape_self(db[x]);
    }
    lemma_same_shapes(db, d);
}

/// The tables belong together whatever their rows are.
pub proof fn lemma_kin_rows(db: SDb, n: Name, rows: Seq<SRow>)
    requires
        tied(db),
        db.dom().contains(n),
    ensures
        kin(with_rows(db, n, rows)),
{
    reveal(tied);
    let d = with_rows(db, n, rows);
    assert(d.dom() =~= db.dom());
    assert forall|x: Name, k: int| #[trigger] link_at(d, x, k) implies {
        let l = d[x].schema.links[k];
        d.dom().contains(l.table) && link_fits(l, d[x].schema, d[l.table].schema) && d[l.table].schema.kids.contains(x)
    } by {
        assert(link_at(db, x, k));
    }
    assert forall|p: Name, j: int| d.dom().contains(p) && 0 <= j < d[p].schema.kids.len() implies d.dom().contains(
        #[trigger] d[p].schema.kids[j],
    ) && links_to(d[d[p].schema.kids[j]].schema, p) by {
        assert(db.dom().contains(p));
        assert(db.dom().contains(db[p].schema.kids[j]));
    }
    assert forall|p: Name| #[trigger] d.dom().contains(p) implies d[p].schema.kids.no_duplicates() by {
        assert(db.dom().contains(p));
    }
}

/// The rows of one table changed, and the statement found that no row is without its parents.
pub proof fn lemma_tied_rows(db: SDb, n: Name, rows: Seq<SRow>)
    requires
        tied(db),
        db.dom().contains(n),
        refs_ok(with_rows(db, n, rows)),
    ensures
        tied(with_rows(db, n, rows)),
{
    reveal(tied);
    reveal(refs_ok);
    let d = with_rows(db, n, rows);
    assert(d.dom() =~= db.dom());
    assert forall|x: Name, k: int| #[trigger] link_at(d, x, k) implies link_at(db, x, k) by {
    }
    lemma_kin_rows(db, n, rows);
}

// ==== CREATE TABLE ====

/// One of `ls` is to `p`.
pub open spec fn names_table(ls: Seq<SLink>, p: Name) -> bool {
    exists|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).table == p
}

/// `b` is `a` but for the kids of its tables.
pub open spec fn but_kids(a: SDb, b: SDb) -> bool {
    &&& a.dom() == b.dom()
    &&& forall|p: Name| #[trigger] a.dom().contains(p) ==> b[p].rows == a[p].rows && b[p].schema == (SSchema { kids: b[p].schema.kids, ..a[p].schema })
}

pub proof fn lemma_adopted(db: SDb, ls: Seq<SLink>, n: Name)
    requires
        forall|k: int| 0 <= k < ls.len() ==> db.dom().contains((#[trigger] ls[k]).table),
    ensures
        ({
            let d = adopted(db, ls, n);
            &&& but_kids(db, d)
            &&& forall|p: Name| #[trigger]
                db.dom().contains(p) ==> d[p].schema.kids == if names_table(ls, p) && !db[p].schema.kids.contains(n) {
                    db[p].schema.kids.push(n)
                } else {
                    db[p].schema.kids
                }
        }),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let t = ls.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies db.dom().contains((#[trigger] t[k]).table) by {
            assert(t[k] == ls[k]);
        }
        lemma_adopted(db, t, n);
        let c = adopted(db, t, n);
        let d = adopted(db, ls, n);
        let q = ls.last().table;
        assert(db.dom().contains(ls[ls.len() - 1].table));
        assert(d.dom() =~= db.dom());
        assert forall|p: Name| #[trigger] db.dom().contains(p) implies names_table(ls, p) == (names_table(t, p) || p == q) by {
            if names_table(ls, p) {
                let k = choose|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).table == p;
                if k < t.len() {
                    assert(t[k].table == p);
                }
            }
            if names_table(t, p) {
                let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).table == p;
                assert(ls[k].table == p);
            }
            if p == q {
                assert(ls[ls.len() - 1].table == p);
            }
        }
        let ks = db[q].schema.kids;
        assert(ks.push(n).contains(n)) by {
            assert(ks.push(n)[ks.len() as int] == n);
        }
    }
}

/// If all of `a` is in `b`, and there is as much of both, all of `b` is in `a`.
pub proof fn lemma_same_back(a: Seq<usize>, b: Seq<usize>)
    requires
        same_cols(a, b),
        a.no_duplicates(),
    ensures
        forall|x: usize| b.contains(x) ==> #[trigger] a.contains(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    a.unique_seq_to_set();
    b.lemma_cardinality_of_set();
    assert(a.to_set().subset_of(b.to_set())) by {
        assert forall|x: usize| #[trigger] a.to_set().contains(x) implies b.to_set().contains(x) by {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert(b.contains(a[i]));
        }
    }
    vstd::set_lib::lemma_len_subset(a.to_set(), b.to_set());
    vstd::set_lib::lemma_subset_equality(a.to_set(), b.to_set());
    assert forall|x: usize| b.contains(x) implies #[trigger] a.contains(x) by {
        assert(b.to_set().contains(x));
        assert(a.to_set().contains(x));
    }
}

/// The foreign keys that CREATE TABLE makes.
pub proof fn lemma_add_links(sc: SSchema, name: Name, fs: Seq<(Seq<Name>, SFk)>, db: SDb)
    requires
        sc.links.len() == 0,
        schema_wf(sc),
        db_wf(db),
    ensures
        add_links(sc, name, fs, db) matches Ok(s) ==> {
            &&& s == (SSchema { links: s.links, ..sc })
            &&& links_wf(s.links, sc.cols.len())
            &&& forall|k: int|
                0 <= k < s.links.len() ==> {
                    let l = #[trigger] s.links[k];
                    (l.table == name || db.dom().contains(l.table)) && link_fits(l, sc, if l.table == name {
                        sc
                    } else {
                        db[l.table].schema
                    })
                }
        },
    decreases fs.len(),
{
    reveal(db_wf);
    if fs.len() > 0 {
        lemma_add_links(sc, name, fs.drop_last(), db);
        if let Ok(s) = add_links(sc, name, fs.drop_last(), db) {
            let (ns, f) = fs.last();
            if let Ok(l) = make_link(sc, name, ns, f, db) {
                let p = if f.table == name {
                    sc
                } else {
                    db[f.table].schema
                };
                assert(schema_wf(p)) by {
                    if f.table != name {
                        assert(table_wf(db[f.table]));
                    }
                }
                let cs = bind_cols(scope_of(name, sc.cols), ns)->Ok_0;
                let ps = parent_cols(p, f)->Ok_0;
                lemma_bind_cols_ok(scope_of(name, sc.cols), ns);
                lemma_bind_cols_ok(scope_of(f.table, p.cols), f.cols);
                lemma_same_back(ps, p.pk);
                assert forall|k: int| 0 <= k < l.cols.len() implies #[trigger] l.cols[k] < sc.cols.len() by {
                    assert(p.pk.contains(p.pk[k]));
                    lemma_pos_of(ps, p.pk[k]);
                    assert(l.cols[k] == cs[pos_of(ps, p.pk[k])]);
                }
                let t = s.links.push(l);
                assert forall|i: int, k: int| 0 <= i < t.len() && 0 <= k < t[i].cols.len() implies #[trigger] t[i].cols[k] < sc.cols.len() by {
                    if i < s.links.len() {
                        assert(t[i] == s.links[i]);
                    }
                }
            }
        }
    }
}

/// `kids` is no part of what makes a table well formed.
pub proof fn lemma_but_kids(a: SDb, b: SDb)
    requires
        db_wf(a),
        but_kids(a, b),
    ensures
        db_wf(b),
{
    reveal(db_wf);
    assert forall|n: Name| #[trigger] b.dom().contains(n) implies table_wf(b[n]) && n.len() <= MAX_NAME by {
        assert(a.dom().contains(n));
        lemma_kids_wf(a[n], b[n].schema.kids);
    }
}

pub proof fn lemma_kids_wf(t: STable, kids: Seq<Name>)
    requires
        table_wf(t),
    ensures
        table_wf(STable { schema: SSchema { kids, ..t.schema }, rows: t.rows }),
{
    hide(check_new);
    let sc = SSchema { kids, ..t.schema };
    assert forall|i: int| 0 <= i < t.rows.len() implies row_ok(sc, #[trigger] t.rows[i]) by {
        assert(row_ok(t.schema, t.rows[i]));
        reveal(check_new);
    }
    assert forall|i: int, j: int| 0 <= i < j < t.rows.len() implies row_lt(key_of(sc, #[trigger] t.rows[i]), key_of(sc, #[trigger] t.rows[j])) by {
        assert(row_lt(key_of(t.schema, t.rows[i]), key_of(t.schema, t.rows[j])));
    }
}

/// The other tables' kids do not matter to a row's parents.
proof fn lemma_kids_parent(l: SLink, r: SRow, p: STable, q: STable)
    requires
        q.rows == p.rows,
        q.schema.pk == p.schema.pk,
    ensures
        has_parent(l, r, p) == has_parent(l, r, q),
{
}

/// CREATE TABLE.
pub proof fn lemma_tied_create(db: SDb, name: Name, sc: SSchema)
    requires
        tied(db),
        !db.dom().contains(name),
        sc.kids.len() == 0,
        forall|k: int|
            0 <= k < sc.links.len() ==> {
                let l = #[trigger] sc.links[k];
                (l.table == name || db.dom().contains(l.table)) && link_fits(l, sc, if l.table == name {
                    sc
                } else {
                    db[l.table].schema
                })
            },
    ensures
        tied(adopted(db.insert(name, STable { schema: sc, rows: Seq::empty() }), sc.links, name)),
{
    reveal(tied);
    let c = db.insert(name, STable { schema: sc, rows: Seq::empty() });
    let d = adopted(c, sc.links, name);
    lemma_adopted(c, sc.links, name);
    assert forall|n: Name, k: int| #[trigger] link_at(d, n, k) implies {
        let l = d[n].schema.links[k];
        d.dom().contains(l.table) && link_fits(l, d[n].schema, d[l.table].schema) && d[l.table].schema.kids.contains(n)
    } by {
        assert(c.dom().contains(n));
        let l = c[n].schema.links[k];
        if n == name {
            assert(names_table(sc.links, l.table));
            assert(c.dom().contains(l.table));
            let ks = c[l.table].schema.kids;
            assert(ks.push(name)[ks.len() as int] == name);
        } else {
            assert(link_at(db, n, k));
            assert(c.dom().contains(l.table));
            let ks = c[l.table].schema.kids;
            let j = choose|j: int| 0 <= j < ks.len() && ks[j] == n;
            assert(ks.push(name)[j] == n);
        }
    }
    assert forall|p: Name, j: int| d.dom().contains(p) && 0 <= j < d[p].schema.kids.len() implies d.dom().contains(
        #[trigger] d[p].schema.kids[j],
    ) && links_to(d[d[p].schema.kids[j]].schema, p) by {
        assert(c.dom().contains(p));
        let x = d[p].schema.kids[j];
        if j < c[p].schema.kids.len() {
            assert(x == db[p].schema.kids[j]);
            assert(db.dom().contains(x));
            assert(c.dom().contains(x));
            let k = choose|k: int| 0 <= k < db[x].schema.links.len() && (#[trigger] db[x].schema.links[k]).table == p;
            assert(d[x].schema.links[k].table == p);
        } else {
            assert(x == name);
            assert(c.dom().contains(name));
            let k = choose|k: int| 0 <= k < sc.links.len() && (#[trigger] sc.links[k]).table == p;
            assert(d[x].schema.links[k].table == p);
        }
    }
    assert forall|p: Name| #[trigger] d.dom().contains(p) implies d[p].schema.kids.no_duplicates() by {
        assert(c.dom().contains(p));
    }
    assert(refs_ok(d)) by {
        reveal(refs_ok);
        assert forall|n: Name, k: int, i: int| #[trigger] link_at(d, n, k) && 0 <= i < d[n].rows.len() implies has_parent(
            d[n].schema.links[k],
            #[trigger] d[n].rows[i],
            d[d[n].schema.links[k].table],
        ) by {
            assert(c.dom().contains(n));
            assert(link_at(db, n, k));
            let l = db[n].schema.links[k];
            assert(has_parent(l, db[n].rows[i], db[l.table]));
            assert(c.dom().contains(l.table));
            lemma_kids_parent(l, db[n].rows[i], db[l.table], d[l.table]);
        }
    }
}

// ==== DROP TABLE ====

pub proof fn lemma_without(ns: Seq<Name>, n: Name)
    ensures
        !without(ns, n).contains(n),
        forall|x: Name| x != n ==> #[trigger] without(ns, n).contains(x) == ns.contains(x),
        ns.no_duplicates() ==> without(ns, n).no_duplicates(),
        !ns.contains(n) ==> without(ns, n) == ns,
    decreases ns.len(),
{
    let s = without(ns, n);
    if ns.len() > 0 {
        let d = ns.drop_last();
        let t = without(d, n);
        lemma_without(d, n);
        assert(ns =~= d.push(ns.last()));
        assert forall|x: Name| ns.contains(x) == (d.contains(x) || x == ns.last()) by {
            if d.contains(x) {
                let i = choose|i: int| 0 <= i < d.len() && d[i] == x;
                assert(ns[i] == x);
            }
            assert(ns[ns.len() - 1] == ns.last());
            if ns.contains(x) && x != ns.last() {
                let i = choose|i: int| 0 <= i < ns.len() && ns[i] == x;
                assert(d[i] == x);
            }
        }
        if ns.last() != n {
            assert forall|x: Name| s.contains(x) == (t.contains(x) || x == ns.last()) by {
                if t.contains(x) {
                    let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
                    assert(s[i] == x);
                }
                assert(s[t.len() as int] == ns.last());
                if s.contains(x) && x != ns.last() {
                    let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                    assert(t[i] == x);
                }
            }
            if ns.no_duplicates() {
                assert(d.no_duplicates());
                assert(!d.contains(ns.last())) by {
                    if d.contains(ns.last()) {
                        let i = choose|i: int| 0 <= i < d.len() && d[i] == ns.last();
                        assert(ns[i] == ns[ns.len() - 1]);
                    }
                }
                assert(!t.contains(ns.last()));
            }
        }
    } else {
        assert(s =~= ns);
    }
}

pub proof fn lemma_disowned(db: SDb, ls: Seq<SLink>, n: Name)
    requires
        forall|k: int| 0 <= k < ls.len() ==> db.dom().contains((#[trigger] ls[k]).table),
    ensures
        ({
            let d = disowned(db, ls, n);
            &&& but_kids(db, d)
            &&& forall|p: Name| #[trigger]
                db.dom().contains(p) ==> d[p].schema.kids == if names_table(ls, p) {
                    without(db[p].schema.kids, n)
                } else {
                    db[p].schema.kids
                }
        }),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let t = ls.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies db.dom().contains((#[trigger] t[k]).table) by {
            assert(t[k] == ls[k]);
        }
        lemma_disowned(db, t, n);
        let d = disowned(db, ls, n);
        let q = ls.last().table;
        assert(db.dom().contains(ls[ls.len() - 1].table));
        assert(d.dom() =~= db.dom());
        lemma_without(db[q].schema.kids, n);
        assert forall|p: Name| #[trigger] db.dom().contains(p) implies names_table(ls, p) == (names_table(t, p) || p == q) by {
            if names_table(ls, p) {
                let k = choose|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).table == p;
                if k < t.len() {
                    assert(t[k].table == p);
                }
            }
            if names_table(t, p) {
                let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).table == p;
                assert(ls[k].table == p);
            }
            if p == q {
                assert(ls[ls.len() - 1].table == p);
            }
        }
    }
}

/// DROP TABLE of one that no other has a foreign key to.
pub proof fn lemma_tied_drop(db: SDb, name: Name)
    requires
        tied(db),
        db.dom().contains(name),
        without(db[name].schema.kids, name).len() == 0,
    ensures
        tied(disowned(db, db[name].schema.links, name).remove(name)),
        but_kids(db, disowned(db, db[name].schema.links, name)),
{
    reveal(tied);
    let ls = db[name].schema.links;
    let c = disowned(db, ls, name);
    let d = c.remove(name);
    assert forall|k: int| 0 <= k < ls.len() implies db.dom().contains((#[trigger] ls[k]).table) by {
        assert(link_at(db, name, k));
    }
    lemma_disowned(db, ls, name);
    lemma_without(db[name].schema.kids, name);
    assert forall|n: Name, k: int| #[trigger] link_at(d, n, k) implies link_at(db, n, k) && db[n].schema.links[k].table != name && d[n].schema.links
        == db[n].schema.links by {
        assert(db.dom().contains(n));
        assert(link_at(db, n, k));
        if db[n].schema.links[k].table == name {
            assert(db[name].schema.kids.contains(n));
            assert(without(db[name].schema.kids, name).contains(n));
        }
    }
    assert forall|n: Name, k: int| #[trigger] link_at(d, n, k) implies {
        let l = d[n].schema.links[k];
        d.dom().contains(l.table) && link_fits(l, d[n].schema, d[l.table].schema) && d[l.table].schema.kids.contains(n)
    } by {
        assert(link_at(db, n, k));
        let l = db[n].schema.links[k];
        assert(db.dom().contains(l.table));
        lemma_without(db[l.table].schema.kids, name);
    }
    assert forall|p: Name, j: int| d.dom().contains(p) && 0 <= j < d[p].schema.kids.len() implies d.dom().contains(
        #[trigger] d[p].schema.kids[j],
    ) && links_to(d[d[p].schema.kids[j]].schema, p) by {
        assert(db.dom().contains(p));
        lemma_without(db[p].schema.kids, name);
        let x = d[p].schema.kids[j];
        assert(d[p].schema.kids.contains(x));
        if x == name {
            let i = choose|i: int| 0 <= i < db[p].schema.kids.len() && db[p].schema.kids[i] == x;
            assert(links_to(db[db[p].schema.kids[i]].schema, p));
            let k = choose|k: int| 0 <= k < db[x].schema.links.len() && (#[trigger] db[x].schema.links[k]).table == p;
            assert(ls[k].table == p);
            assert(names_table(ls, p));
        }
        assert(db[p].schema.kids.contains(x));
        let i = choose|i: int| 0 <= i < db[p].schema.kids.len() && db[p].schema.kids[i] == x;
        assert(db.dom().contains(db[p].schema.kids[i]));
        let k = choose|k: int| 0 <= k < db[x].schema.links.len() && (#[trigger] db[x].schema.links[k]).table == p;
        assert(d[x].schema.links[k].table == p);
    }
    assert forall|p: Name| #[trigger] d.dom().contains(p) implies d[p].schema.kids.no_duplicates() by {
        assert(db.dom().contains(p));
        lemma_without(db[p].schema.kids, name);
    }
    assert(refs_ok(d)) by {
        reveal(refs_ok);
        assert forall|n: Name, k: int, i: int| #[trigger] link_at(d, n, k) && 0 <= i < d[n].rows.len() implies has_parent(
            d[n].schema.links[k],
            #[trigger] d[n].rows[i],
            d[d[n].schema.links[k].table],
        ) by {
            assert(link_at(db, n, k));
            assert(db.dom().contains(n));
            let l = db[n].schema.links[k];
            assert(has_parent(l, db[n].rows[i], db[l.table]));
            assert(db.dom().contains(l.table));
            lemma_kids_parent(l, db[n].rows[i], db[l.table], d[l.table]);
        }
    }
}

/// Nothing is left of a table that can be dropped but its rows and its own foreign keys.
pub proof fn lemma_no_kids(db: SDb, name: Name)
    requires
        tied(db),
        db.dom().contains(name),
        without(db[name].schema.kids, name).len() == 0,
    ensures
        disowned(db, db[name].schema.links, name)[name].schema.kids == Seq::<Name>::empty(),
{
    reveal(tied);
    let ls = db[name].schema.links;
    let ks = db[name].schema.kids;
    assert forall|k: int| 0 <= k < ls.len() implies db.dom().contains((#[trigger] ls[k]).table) by {
        assert(link_at(db, name, k));
    }
    lemma_disowned(db, ls, name);
    lemma_without(ks, name);
    if !names_table(ls, name) && ks.len() > 0 {
        assert(ks.contains(ks[0]));
        if ks[0] == name {
            assert(links_to(db[db[name].schema.kids[0]].schema, name));
            let k = choose|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).table == name;
            assert(names_table(ls, name));
        } else {
            assert(without(ks, name).contains(ks[0]));
        }
    }
    assert(disowned(db, ls, name)[name].schema.kids =~= Seq::<Name>::empty());
}

} // verus!
