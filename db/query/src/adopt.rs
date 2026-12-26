//! CREATE TABLE and DROP TABLE with foreign keys: how a FOREIGN KEY clause binds to its parent (`sem::make_link`), and how each parent learns
//! that it has one (`sem::adopted`) or has no longer (`sem::disowned`).
use crate::ast::*;
use crate::change::DbErr;
#[cfg(verus_only)]
use crate::entries::*;
#[cfg(verus_only)]
use crate::exec::lemma_bind_cols_ok;
#[cfg(verus_only)]
use crate::layout::*;
use crate::lex::same;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::nest::same_db;
use crate::schema::*;
use crate::sem::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::ties::*;
use crate::upsert::same_cols_exec;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// `sem::link_fits`
fn link_fits_exec(cs: &Vec<usize>, sc: &Schema, p: &Schema, Ghost(l): Ghost<SLink>) -> (r: bool)
    requires
        l.cols == cs@,
        schema_wf(p@),
        forall|k: int| 0 <= k < cs@.len() ==> #[trigger] cs@[k] < sc@.cols.len(),
    ensures
        r == link_fits(l, sc@, p@),
{
    if cs.len() != p.pk.len() {
        return false;
    }
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            l.cols == cs@,
            schema_wf(p@),
            cs@.len() == p@.pk.len(),
            forall|k: int| 0 <= k < cs@.len() ==> #[trigger] cs@[k] < sc@.cols.len(),
            forall|k: int| 0 <= k < i ==> sc@.cols[#[trigger] l.cols[k] as int].ty == p@.cols[p@.pk[k] as int].ty,
        decreases cs@.len() - i,
    {
        assert(p@.pk[i as int] < p@.cols.len());
        assert(cs@[i as int] < sc@.cols.len());
        assert(sc@.cols[cs@[i as int] as int] == sc.cols@[cs@[i as int] as int]@);
        assert(p@.cols[p@.pk[i as int] as int] == p.cols@[p@.pk[i as int] as int]@);
        if !same_type(sc.cols[cs[i]].ty, p.cols[p.pk[i]].ty) {
            assert(sc@.cols[l.cols[i as int] as int].ty != p@.cols[p@.pk[i as int] as int].ty);
            return false;
        }
        i += 1;
    }
    true
}

fn same_type(a: Ty, b: Ty) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Ty::Bool, Ty::Bool) | (Ty::Int, Ty::Int) | (Ty::Text, Ty::Text) => true,
        _ => false,
    }
}

/// `sem::make_link`, once there is a parent.
fn fit_link(sc: &Schema, name: &Vec<u8>, ns: &Vec<&Vec<u8>>, f: &Fk, p: &Schema, Ghost(db): Ghost<SDb>) -> (r: Result<Link, SqlErr>)
    requires
        schema_wf(sc@),
        schema_wf(p@),
        !(act_of(f@.act) is SetNull),
        f@.table == name@ || db.dom().contains(f@.table),
        p@.cols == (if f@.table == name@ { sc@ } else { db[f@.table].schema }).cols,
        p@.pk == (if f@.table == name@ { sc@ } else { db[f@.table].schema }).pk,
    ensures
        match r {
            Ok(l) => make_link(sc@, name@, rnames(ns@), f@, db) == Ok::<SLink, SqlErr>(l@),
            Err(e) => make_link(sc@, name@, rnames(ns@), f@, db) == Err::<SLink, SqlErr>(e),
        },
{
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, name, &sc.cols);
    assert(scopev(scope@) =~= scope_of(name@, sc@.cols));
    let cs = match bind_cols_exec(&scope, ns) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let own: Vec<usize>;
    let ps: &Vec<usize> = if f.cols.len() == 0 {
        assert(names(f.cols@).len() == 0);
        &p.pk
    } else {
        assert(names(f.cols@).len() > 0);
        let mut scope: Vec<ScopeCol> = Vec::new();
        push_scope(&mut scope, &f.table, &p.cols);
        assert(scopev(scope@) =~= scope_of(f@.table, p@.cols));
        let refs = crate::dml::name_refs(&f.cols);
        assert(rnames(refs@) =~= names(f.cols@));
        own = match bind_cols_exec(&scope, &refs) {
            Err(e) => return Err(e),
            Ok(v) => v,
        };
        &own
    };
    assert(parent_cols(p@, f@) == Ok::<Seq<usize>, SqlErr>(ps@));
    assert(parent_cols(p@, f@) == parent_cols(if f@.table == name@ { sc@ } else { db[f@.table].schema }, f@));
    if !same_cols_exec(ps, &p.pk) {
        return Err(SqlErr::NoSuchIndex);
    }
    if cs.len() != ps.len() {
        return Err(SqlErr::WrongCount);
    }
    proof {
        if f.cols@.len() > 0 {
            lemma_bind_cols_ok(scope_of(f@.table, p@.cols), f@.cols);
        }
        lemma_same_back(ps@, p@.pk);
    }
    let mut cols: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < p.pk.len()
        invariant
            i <= p.pk@.len(),
            cols@.len() == i,
            cs@.len() == ps@.len(),
            scope@.len() == sc@.cols.len(),
            forall|x: usize| p@.pk.contains(x) ==> #[trigger] ps@.contains(x),
            forall|k: int| 0 <= k < cs@.len() ==> #[trigger] cs@[k] < scope@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] cols@[k] == cs@[pos_of(ps@, p@.pk[k])] && cols@[k] < sc@.cols.len(),
        decreases p.pk@.len() - i,
    {
        let at = pos_of_exec(ps, p.pk[i]);
        proof {
            assert(p@.pk.contains(p@.pk[i as int]));
            lemma_pos_of(ps@, p@.pk[i as int]);
        }
        cols.push(cs[at]);
        i += 1;
    }
    let ghost l = SLink { table: f@.table, cols: Seq::new(p@.pk.len(), |k: int| cs@[pos_of(ps@, p@.pk[k])]), act: act_of(f@.act) };
    assert(l.cols =~= cols@);
    let ghost q = if f@.table == name@ { sc@ } else { db[f@.table].schema };
    assert(link_fits(l, sc@, p@) == link_fits(l, sc@, q));
    if link_fits_exec(&cols, sc, p, Ghost(l)) {
        let act = match f.act {
            Some(x) => x,
            None => FkAct::Keep,
        };
        Ok(Link { table: copy_bytes(f.table.as_slice()), cols, act })
    } else {
        Err(SqlErr::WrongType)
    }
}

/// `sem::make_link`; the schema of the parent is read, if it is another table.
#[verifier::spinoff_prover]
fn one_link<M: OrderedMap>(m: &mut Meter<M>, sc: &Schema, name: &Vec<u8>, ns: &Vec<&Vec<u8>>, f: &Fk, Ghost(db): Ghost<SDb>) -> (r: Result<
    Link,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        schema_wf(sc@),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: 1, ..free_of_charge() }, 0, !(r matches Err(DbErr::Store(_)))),
        match r {
            Ok(l) => same_db(*old(m), *final(m), db) && make_link(sc@, name@, rnames(ns@), f@, db) == Ok::<SLink, SqlErr>(l@),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && make_link(sc@, name@, rnames(ns@), f@, db) == Err::<SLink, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    if let Some(FkAct::SetNull) = f.act {
        return Err(DbErr::Sql(SqlErr::Syntax));
    }
    let l = if same(f.table.as_slice(), name.as_slice()) {
        fit_link(sc, name, ns, f, sc, Ghost(db))
    } else {
        match load_schema(m, &f.table, Ghost(db)) {
            Err(e) => return Err(DbErr::Store(e)),
            Ok(None) => Err(SqlErr::NoSuchTable),
            Ok(Some(p)) => fit_link(sc, name, ns, f, &p, Ghost(db)),
        }
    };
    match l {
        Ok(l) => Ok(l),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

proof fn lemma_add_links_err(sc: SSchema, name: Name, fs: Seq<(Seq<Name>, SFk)>, db: SDb, i: int)
    requires
        0 <= i <= fs.len(),
        add_links(sc, name, fs.take(i), db) is Err,
    ensures
        add_links(sc, name, fs, db) == add_links(sc, name, fs.take(i), db),
    decreases fs.len() - i,
{
    if i == fs.len() {
        assert(fs.take(i) =~= fs);
    } else {
        assert(fs.take(i + 1).drop_last() =~= fs.take(i));
        lemma_add_links_err(sc, name, fs, db, i + 1);
    }
}

/// `sem::add_links`; the schema of each parent is read.
#[verifier::spinoff_prover]
pub fn add_links_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    sc: Schema,
    name: &Vec<u8>,
    fs: &Vec<(Vec<&Vec<u8>>, &Fk)>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Schema, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        schema_wf(sc@),
        sc@.links.len() == 0,
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: fs@.len(), ..free_of_charge() }, 0, !(r matches Err(DbErr::Store(_)))),
        match r {
            Ok(s) => same_db(*old(m), *final(m), db) && add_links(sc@, name@, crate::links::fksv(fs@), db) == Ok::<SSchema, SqlErr>(s@),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && add_links(sc@, name@, crate::links::fksv(fs@), db) == Err::<SSchema, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    let ghost w = crate::links::fksv(fs@);
    let mut links: Vec<Link> = Vec::new();
    let mut i = 0;
    proof {
        assert(w.take(0) =~= Seq::empty());
        assert(linksv(links@) =~= sc@.links);
    }
    while i < fs.len()
        invariant
            i <= fs@.len(),
            w == crate::links::fksv(fs@),
            schema_wf(sc@),
            m.base() == old(m).base(),
            same_db(*old(m), *m, db),
            spent(old(m).work(), m.work(), Cost { reads: i as nat, ..free_of_charge() }, 0, true),
            add_links(sc@, name@, w.take(i as int), db) == Ok::<SSchema, SqlErr>(SSchema { links: linksv(links@), ..sc@ }),
        decreases fs@.len() - i,
    {
        let (ns, f) = &fs[i];
        let f: &Fk = f;
        proof {
            assert(w.take(i + 1).drop_last() =~= w.take(i as int));
            assert(w.take(i + 1).last() == (rnames(ns@), f@));
            assert(names(f.cols@) == f@.cols);
        }
        match one_link(m, &sc, name, ns, f, Ghost(db)) {
            Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
            Err(DbErr::Sql(e)) => {
                proof {
                    lemma_add_links_err(sc@, name@, w, db, i + 1);
                }
                return Err(DbErr::Sql(e));
            },
            Ok(l) => {
                let ghost was = linksv(links@);
                links.push(l);
                assert(linksv(links@) =~= was.push(l@));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    let Schema { cols, pk, idx, checks, links: _, kids } = sc;
    Ok(Schema { cols, pk, idx, checks, links, kids })
}

// ==== the parents ====

fn without_exec(ns: &Vec<Vec<u8>>, n: &Vec<u8>) -> (r: Vec<Vec<u8>>)
    ensures
        names(r@) == without(names(ns@), n@),
{
    let ghost w = names(ns@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(names(out@) =~= without(w.take(0), n@));
    while i < ns.len()
        invariant
            i <= ns@.len(),
            w == names(ns@),
            names(out@) == without(w.take(i as int), n@),
        decreases ns@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == ns@[i as int]@);
        if !same(ns[i].as_slice(), n.as_slice()) {
            let ghost was = names(out@);
            out.push(copy_bytes(ns[i].as_slice()));
            assert(names(out@) =~= was.push(ns@[i as int]@));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

fn has_name(ns: &Vec<Vec<u8>>, n: &Vec<u8>) -> (r: bool)
    ensures
        r == names(ns@).contains(n@),
{
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] names(ns@)[j] != n@,
        decreases ns@.len() - i,
    {
        assert(names(ns@)[i as int] == ns@[i as int]@);
        if same(ns[i].as_slice(), n.as_slice()) {
            return true;
        }
        i += 1;
    }
    false
}

/// `sem::adopted` or `sem::disowned` by one parent.
pub open spec fn related(d: SDb, p: Name, n: Name, add: bool) -> SDb {
    if d[p].schema.kids.contains(n) == add {
        d
    } else if add {
        with_kids(d, p, d[p].schema.kids.push(n))
    } else {
        with_kids(d, p, without(d[p].schema.kids, n))
    }
}

#[verifier::spinoff_prover]
fn relate_one<M: OrderedMap>(m: &mut Meter<M>, p: &Vec<u8>, n: &Vec<u8>, add: bool, Ghost(d): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), d),
        db_wf(d),
        d.dom().contains(p@),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: 1, writes: 1, ..free_of_charge() }, 0, r is Ok),
        match r {
            Ok(_) => ready(*final(m), related(d, p@, n@, add)),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        reveal(db_wf);
    }
    let sc = match load_schema(m, p, Ghost(d)) {
        Err(e) => return Err(e),
        Ok(None) => return Ok(()),
        Ok(Some(sc)) => sc,
    };
    if has_name(&sc.kids, n) == add {
        return Ok(());
    }
    let Schema { cols, pk, idx, checks, links, kids } = sc;
    let ghost was = names(kids@);
    let kids = if add {
        let mut kids = kids;
        kids.push(copy_bytes(n.as_slice()));
        assert(names(kids@) =~= was.push(n@));
        kids
    } else {
        without_exec(&kids, n)
    };
    let sc = Schema { cols, pk, idx, checks, links, kids };
    proof {
        let k2 = names(kids@);
        assert(table_wf(d[p@]));
        lemma_kids_wf(d[p@], k2);
        assert(sc@ == (SSchema { kids: k2, ..d[p@].schema }));
        lemma_store_schema(m.view(), d, p@, sc@);
    }
    let key = head_exec(false, p);
    let val = encode_schema(&sc);
    m.put(key.as_slice(), val.as_slice())
}

/// `sem::adopted` (`add`) or `sem::disowned`: each parent's schema is read and written again.
#[verifier::spinoff_prover]
pub fn relate<M: OrderedMap>(m: &mut Meter<M>, ls: &Vec<Link>, n: &Vec<u8>, add: bool, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        db_wf(db),
        forall|k: int| 0 <= k < ls@.len() ==> db.dom().contains((#[trigger] linksv(ls@)[k]).table),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), Cost { reads: ls@.len(), writes: ls@.len(), ..free_of_charge() }, 0, r is Ok),
        match r {
            Ok(_) => ready(*final(m), if add { adopted(db, linksv(ls@), n@) } else { disowned(db, linksv(ls@), n@) }),
            Err(_) => broken(*final(m)),
        },
{
    let ghost w = linksv(ls@);
    let ghost mut d = db;
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    while i < ls.len()
        invariant
            i <= ls@.len(),
            w == linksv(ls@),
            db_wf(db),
            forall|k: int| 0 <= k < ls@.len() ==> db.dom().contains((#[trigger] w[k]).table),
            m.base() == old(m).base(),
            ready(*m, d),
            d == if add { adopted(db, w.take(i as int), n@) } else { disowned(db, w.take(i as int), n@) },
            spent(old(m).work(), m.work(), Cost { reads: i as nat, writes: i as nat, ..free_of_charge() }, 0, true),
        decreases ls@.len() - i,
    {
        let ghost a = w.take(i as int);
        proof {
            assert forall|k: int| 0 <= k < a.len() implies db.dom().contains((#[trigger] a[k]).table) by {
                assert(a[k] == w[k]);
            }
            if add {
                lemma_adopted(db, a, n@);
            } else {
                lemma_disowned(db, a, n@);
            }
            lemma_but_kids(db, d);
            assert(w[i as int] == ls@[i as int]@);
            assert(db.dom().contains(w[i as int].table));
            assert(w.take(i + 1).drop_last() =~= a);
            assert(w.take(i + 1).last() == w[i as int]);
        }
        if let Err(e) = relate_one(m, &ls[i].table, n, add, Ghost(d)) {
            return Err(e);
        }
        proof {
            d = related(d, w[i as int].table, n@, add);
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(())
}

/// One of `ns` is not `n`.
pub fn others(ns: &Vec<Vec<u8>>, n: &Vec<u8>) -> (r: bool)
    ensures
        r == (without(names(ns@), n@).len() > 0),
{
    let v = without_exec(ns, n);
    assert(names(v@).len() == v@.len());
    v.len() > 0
}

} // verus!
