//! A file that nobody vouches for as a SQL database. `Sql::open` asks for one that `Sql::create` made, since nothing it reads could tell it that all rows, schemas and
//! index entries of a file are what the query layer would have made. Here that is found out without a proof about reading them: the caller reads the entries as
//! he likes, tells a new, empty SQL database (the model) to make the same tables with ordinary statements, and `adopt` compares the two, entry by entry. If they are the
//! same, the file holds tables, because the model does. Whoever makes the model is not trusted: a wrong one is not the same.
//! `db_cli::adopt` does it for files.
use super::*;
use crate::api::Database;
#[cfg(verus_only)]
use crate::copy::*;

verus! {

/// Why `adopt` gave nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Strange {
    /// The two do not hold the same entries.
    Differs,
    /// One of the databases failed, before or in this call, or is lent out for a flush, or all transaction numbers are used.
    Store(DbError),
}

/// The entries of `a` before `next` are entries of `b`.
spec fn inside(a: KvMap, b: KvMap, next: Option<Bytes>) -> bool {
    forall|k: Bytes| #[trigger] a.contains_key(k) && before(k, next) ==> b.contains_pair(k, a[k])
}

/// Between two calls that only read: nothing that `over` asks for has changed.
spec fn still<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat) -> bool {
    &&& b.inv()
    &&& !b.dead()
    &&& b.active(t)
    &&& b.seen(t) == a.seen(t)
    &&& b.state() == a.state()
    &&& b.waiting() == a.waiting()
    &&& b.lent() == a.lent()
    &&& b.hist() == a.hist()
    &&& b.faulty() == a.faulty()
}

/// The entries `s` that a chunk of `a` has are in `b`, and so is all before the place where it goes on.
proof fn lemma_inside(a: KvMap, b: KvMap, s: Seq<(Bytes, Bytes)>, from: Bytes, next: Option<Bytes>)
    requires
        is_scan(s, a, from, next),
        inside(a, b, Some(from)),
        forall|i: int| 0 <= i < s.len() ==> b.contains_pair((#[trigger] s[i]).0, s[i].1),
    ensures
        inside(a, b, next),
{
    assert forall|k: Bytes| #[trigger] a.contains_key(k) && before(k, next) implies b.contains_pair(k, a[k]) by {
        lemma_lex_total(k, from);
        if !lex_lt(k, from) {
            assert(in_range(k, from, next));
            let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
            assert(a.contains_pair(s[j].0, s[j].1));
        }
    }
}

/// Whether each entry that `t` sees in `a` is one that `u` sees in `b`.
fn has_all<D: Disk, E: Disk>(a: &mut Db<D>, t: u64, b: &mut Db<E>, u: u64) -> (r: Result<bool, DbError>)
    requires
        old(a).inv(),
        !old(a).dead(),
        old(a).active(t as nat),
        old(b).inv(),
        !old(b).dead(),
        old(b).active(u as nat),
    ensures
        still(old(a), final(a), t as nat),
        still(old(b), final(b), u as nat),
        r matches Ok(x) ==> x ==> inside(old(a).seen(t as nat), old(b).seen(u as nat), None),
        r is Err ==> old(a).faulty() || old(a).lent() is Some || old(b).faulty() || old(b).lent() is Some,
{
    let ghost (m, n) = (a.seen(t as nat), b.seen(u as nat));
    let mut from: Vec<u8> = Vec::new();
    proof {
        assert forall|k: Bytes| before(k, Some(from@)) implies false by {
            lemma_lex_total(k, from@);
        }
    }
    loop
        invariant
            still(old(a), a, t as nat),
            still(old(b), b, u as nat),
            m == old(a).seen(t as nat),
            n == old(b).seen(u as nat),
            inside(m, n, Some(from@)),
        decreases todo(m, Some(from@)),
    {
        let c = a.chunk(t, from.as_slice(), None, 256)?;
        let ghost s = pairs_view(c.rows@);
        let ghost hi = ends(c.next, None);
        let mut i = 0;
        while i < c.rows.len()
            invariant
                still(old(a), a, t as nat),
                still(old(b), b, u as nat),
                m == old(a).seen(t as nat),
                n == old(b).seen(u as nat),
                s == pairs_view(c.rows@),
                i <= c.rows@.len(),
                forall|j: int| 0 <= j < i ==> n.contains_pair((#[trigger] s[j]).0, s[j].1),
            decreases c.rows@.len() - i,
        {
            let (k, v) = &c.rows[i];
            match b.get(u, k.as_slice())? {
                Some(w) => {
                    if !same_bytes(v, &w) {
                        return Ok(false);
                    }
                },
                None => return Ok(false),
            }
            i += 1;
        }
        proof {
            lemma_inside(m, n, s, from@, hi);
        }
        match c.next {
            None => return Ok(true),
            Some(next) => {
                proof {
                    assert(in_range(s[0].0, from@, hi));
                    lemma_lex_irrefl(from@);
                    if lex_lt(s[0].0, from@) {
                        lemma_lex_trans(s[0].0, from@, s[0].0);
                        lemma_lex_irrefl(s[0].0);
                    }
                    assert forall|j: Bytes| #[trigger] before(j, Some(from@)) implies before(j, Some(next@)) by {
                        lemma_lex_trans(j, from@, next@);
                    }
                    lemma_todo(m, Some(from@), Some(next@), s[0].0);
                }
                from = next;
            },
        }
    }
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
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// Whether the committed contents of the two are the same.
fn same<D: Disk, E: Disk>(a: &mut Db<D>, b: &mut Db<E>) -> (r: Result<bool, DbError>)
    requires
        old(a).inv(),
        !old(a).dead(),
        old(b).inv(),
        !old(b).dead(),
    ensures
        final(a).inv(),
        !final(a).dead(),
        final(a).state() == old(a).state(),
        final(a).waiting() == old(a).waiting(),
        final(a).lent() == old(a).lent(),
        final(a).hist() == old(a).hist(),
        r matches Ok(x) ==> x ==> old(a).state() == old(b).state(),
{
    let t = a.begin()?;
    let u = b.begin()?;
    let r = match has_all(a, t, b, u) {
        Ok(true) => has_all(b, u, a, t),
        r => r,
    };
    a.abort(t);
    proof {
        let (m, n) = (old(a).state(), old(b).state());
        if inside(m, n, None) && inside(n, m, None) {
            assert(m =~= n);
        }
    }
    r
}

impl<D: Disk> Sql<D> {
    /// The database `db`, whatever it is, as a SQL database, if `model` has the same entries. It takes any commits of `db` that still wait to the drive first. Its
    /// open transactions are left as they are and nobody can end them, so there should be none.
    pub fn adopt<E: Disk>(db: Database<D>, model: Sql<E>) -> (r: Result<Self, Strange>)
        requires
            model.inv(),
        ensures
            r matches Ok(s) ==> {
                &&& s.inv()
                &&& !s.dead()
                &&& s.conns() == 0
                &&& db.whole() && s.db().state() == db.db().state()
                &&& s.tables() == model.tables()
                &&& s.log() == (Log { first: model.tables(), done: Seq::empty(), others: Seq::empty() })
            },
    {
        let (mut db, mut model) = (db, model);
        let mut a = match db.take() {
            Some(a) => a,
            None => return Err(Strange::Store(DbError::Io)),
        };
        if a.is_dead() || a.is_lent() || model.db.is_dead() {
            return Err(Strange::Store(DbError::Io));
        }
        if a.sync().is_err() {
            return Err(Strange::Store(DbError::Io));
        }
        match same(&mut a, &mut model.db) {
            Ok(true) => Ok(Sql::over(*a)),
            Ok(false) => Err(Strange::Differs),
            Err(e) => Err(Strange::Store(e)),
        }
    }
}

} // verus!
