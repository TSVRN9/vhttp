//! The rounds of ON DELETE CASCADE (`fall` says what they come to, `toll` what they cost), then the check of the foreign keys, and the way
//! back if it fails.
use crate::ast::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::eval::*;
use crate::exec::*;
use crate::fall::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::lex::same;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::nest::same_db;
use crate::pile::*;
#[cfg(verus_only)]
use crate::query::lemma_steps_last;
use crate::query::pick;
use crate::refs::*;
use crate::reshape::copy_schema;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::without_rows;
#[cfg(verus_only)]
use crate::toll::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// A note: these rows of a table have gone.
pub struct Fallen {
    pub name: Vec<u8>,
    pub hd: Vec<u8>,
    pub sc: Schema,
    pub rows: Pile<Row>,
}

impl View for Fallen {
    type V = SGone;

    open spec fn view(&self) -> SGone {
        SGone { n: self.name@, rows: rows(self.rows@) }
    }
}

pub open spec fn seen(l: Seq<Fallen>) -> Seq<SGone> {
    l.map_values(|x: Fallen| x@)
}

pub open spec fn note_ok(x: Fallen, db: SDb) -> bool {
    &&& db.dom().contains(x.name@)
    &&& x.sc@ == db[x.name@].schema
    &&& x.hd@ == head(true, x.name@)
    &&& schema_wf(x.sc@)
    &&& wide(x.rows@, x.sc@.cols.len())
    &&& x.rows@.len() > 0
}

pub open spec fn notes_ok(l: Seq<Fallen>, db: SDb) -> bool {
    forall|i: int| 0 <= i < l.len() ==> note_ok(#[trigger] l[i], db)
}

/// What is set aside while the rows that need a row of the `e`-th note are looked for: `owed` for that note, and all that comes after.
pub open spec fn aside(d: SDb, c: SDb, lg: Seq<SGone>, e: int, owed: Cost) -> Cost {
    plus(owed, plus(sum_asks(d, lg, e + 1), plus(plus(sum_asks(d, lg, 0), sum_back(d, lg, lg.len() as int)), sum_doomed(d, c, d.dom()))))
}

/// No more rows, and the same tables.
pub open spec fn fewer(a: SDb, b: SDb) -> bool {
    &&& a.dom() == b.dom()
    &&& forall|n: Name| #[trigger] a.dom().contains(n) ==> a[n].schema == b[n].schema
    &&& forall|n: Name, r: SRow| #[trigger] row_in(a, n, r) ==> row_in(b, n, r)
}

/// `b` are the notes `a` and maybe more.
pub open spec fn longer(a: Seq<Fallen>, b: Seq<Fallen>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// The state between two searches.
pub open spec fn rounds<M: OrderedMap>(
    m: Meter<M>,
    b0: Work,
    tot: Cost,
    was: SDb,
    d: SDb,
    c: SDb,
    l: Seq<Fallen>,
    e: int,
    j: int,
    owed: Cost,
) -> bool {
    &&& ready(m, c)
    &&& falling(was, d, c, seen(l), e, j)
    &&& notes_ok(l, d)
    &&& billed(b0, m.work(), tot, aside(d, c, seen(l), e, owed), sum_len(seen(l)))
}

// ==== one search ====

proof fn lemma_none_fewer(a: SDb, b: SDb, t: Name, i: int, p: Name, k: SRow)
    requires
        fewer(a, b),
        none_falls(b, t, i, p, k),
    ensures
        none_falls(a, t, i, p, k),
{
    assert forall|x: int, r: SRow| #[trigger] needs(a, t, x, r) && x < i && a[t].schema.links[x].act is Cascade && a[t].schema.links[x].table == p implies link_key(
        a[t].schema.links[x],
        r,
    ) != k by {
        assert(row_in(a, t, r));
        assert(needs(b, t, x, r));
    }
}

/// Each row can be compared, so the search gives no error.
proof fn lemma_picks(cs: Seq<usize>, k: SRow, rs: Seq<SRow>)
    requires
        forall|i: int| 0 <= i < rs.len() ==> like_key(cs, #[trigger] rs[i], k),
    ensures
        collect(SStage { pred: at_key(cs, k), out: Seq::empty(), cap: None }, rs) is Ok,
    decreases rs.len(),
{
    let q = SStage { pred: at_key(cs, k), out: Seq::empty(), cap: None };
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies like_key(cs, #[trigger] d[i], k) by {
            assert(d[i] == rs[i]);
        }
        lemma_picks(cs, k, d);
        lemma_steps_last(q, Ok(Seq::empty()), rs);
        assert(rs.last() == rs[rs.len() - 1]);
        lemma_at_key(cs, rs.last(), k);
    }
}

/// What it finds.
proof fn lemma_picked(cs: Seq<usize>, k: SRow, rs: Seq<SRow>)
    requires
        forall|i: int| 0 <= i < rs.len() ==> like_key(cs, #[trigger] rs[i], k),
    ensures
        within(hits(at_key(cs, k), rs), rs),
        forall|r: SRow| #[trigger] hits(at_key(cs, k), rs).contains(r) <==> rs.contains(r) && cs.map_values(|c: usize| r[c as int]) == k,
{
    let p = at_key(cs, k);
    let f = |r: SRow| is_hit(p, r);
    crate::returning::lemma_hits_filter(p, rs);
    lemma_filter_within(rs, f);
    assert forall|r: SRow| #[trigger] hits(p, rs).contains(r) <==> rs.contains(r) && cs.map_values(|c: usize| r[c as int]) == k by {
        lemma_filter_has(rs, f, r);
        if rs.contains(r) {
            let i = choose|i: int| 0 <= i < rs.len() && rs[i] == r;
            assert(like_key(cs, rs[i], k));
            lemma_at_key(cs, r, k);
        }
    }
}

/// The columns of a foreign key can be compared with the key of a row noted.
proof fn lemma_like_noted(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, x0: int, y0: int, e: int, j: int, n: Name, i: int)
    requires
        falling(was, d, c, lg, x0, y0),
        noted(lg, e, j),
        link_at(c, n, i),
        c[n].schema.links[i].table == lg[e].n,
    ensures
        ({
            let l = c[n].schema.links[i];
            let k = key_of(d[lg[e].n].schema, lg[e].rows[j]);
            &&& table_wf(c[n])
            &&& c[l.table].schema == d[l.table].schema
            &&& c.dom().contains(l.table)
            &&& l.cols.len() == k.len()
            &&& forall|x: int| 0 <= x < c[n].rows.len() ==> like_key(l.cols, #[trigger] c[n].rows[x], k)
        }),
{
    hide(row_ok);
    hide(schema_wf);
    hide(like_key);
    hide(served);
    reveal(falling);
    let l = c[n].schema.links[i];
    let p = l.table;
    assert(c.dom().contains(n) && c.dom().contains(p));
    assert(d.dom().contains(p));
    assert(table_wf(c[n]) && table_wf(c[p])) by {
        reveal(db_wf);
    }
    assert(c[n].schema.links.contains(l));
    assert forall|x: int| 0 <= x < c[n].rows.len() implies like_key(l.cols, #[trigger] c[n].rows[x], key_of(d[p].schema, lg[e].rows[j])) by {
        assert(row_ok(c[n].schema, c[n].rows[x]));
        lemma_like(l, c[n].schema, c[p].schema, c[n].rows[x], lg[e].rows[j]);
    }
}

/// The money of one search: `s` for it, `n` rows were found and have gone.
#[verifier::spinoff_prover]
proof fn lemma_link_bill(
    b0: Work,
    w0: Work,
    w1: Work,
    w2: Work,
    w3: Work,
    tot: Cost,
    d: SDb,
    c: SDb,
    lg: Seq<SGone>,
    g: SGone,
    e: int,
    s: Cost,
    left: Cost,
    n: nat,
)
    requires
        db_wf(c),
        kin(c),
        c.dom() == d.dom(),
        c.dom().contains(g.n),
        within(g.rows, c[g.n].rows),
        forall|y: int| 0 <= y < g.rows.len() ==> doomed(d, g.n, #[trigger] g.rows[y]),
        0 <= e < lg.len(),
        n == g.rows.len(),
        billed(b0, w0, tot, aside(d, c, lg, e, plus(s, left)), sum_len(lg)),
        spent(w0, w1, s, 2 * n, true),
        w1.held >= n,
        w2 == (Work { held: (w1.held - n) as nat, ..w1 }),
    ensures
        spent(w2, w3, move_cost(d[g.n].schema, n), 0, false) ==> spent(b0, w3, tot, 0, false),
        spent(w2, w3, move_cost(d[g.n].schema, n), 0, true) ==> billed(b0, w3, tot, aside(d, less(c, g), lg.push(g), e, left), sum_len(lg.push(g))),
{
    hide(move_cost);
    hide(sum_rows);
    hide(sum_asks);
    hide(sum_back);
    hide(sum_doomed);
    lemma_set_free(d, c, g);
    lemma_asks_push(d, lg, g, e + 1);
    lemma_asks_push(d, lg, g, 0);
    lemma_back_push(d, lg, g);
    lemma_sum_tolls(d, g.n, g.rows, 0);
    assert(lg.push(g).drop_last() =~= lg);
    assert(move_cost(d[g.n].schema, n).peak == 0) by {
        reveal(move_cost);
    }
}

/// Every row whose foreign key `l`, with CASCADE, names the row `j` of the note `e` goes, and is noted.
#[verifier::spinoff_prover]
fn fall_link<M: OrderedMap>(
    m: &mut Meter<M>,
    t: &Vec<Tab>,
    kid: &Vec<u8>,
    cols: &Vec<usize>,
    key: &Vec<Value>,
    log: &mut Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
    Ghost(c): Ghost<SDb>,
    Ghost(e): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(i): Ghost<int>,
    Ghost(left): Ghost<Cost>,
) -> (r: Result<Ghost<SDb>, M::Error>)
    requires
        rounds(*old(m), b0, tot, was, d, c, old(log)@, e, j, plus(seek_cost(d[kid@], cols@, vals(key@)), left)),
        noted(seen(old(log)@), e, j),
        kid_ok(*t, kid@, c),
        link_at(c, kid@, i),
        c[kid@].schema.links[i].act is Cascade,
        c[kid@].schema.links[i].table == seen(old(log)@)[e].n,
        c[kid@].schema.links[i].cols == cols@,
        vals(key@) == key_of(d[seen(old(log)@)[e].n].schema, seen(old(log)@)[e].rows[j]),
        none_falls(c, kid@, i, seen(old(log)@)[e].n, vals(key@)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(c1) => {
                &&& rounds(*final(m), b0, tot, was, d, c1@, final(log)@, e, j, left)
                &&& longer(old(log)@, final(log)@)
                &&& fewer(c1@, c)
                &&& none_falls(c1@, kid@, i + 1, seen(old(log)@)[e].n, vals(key@))
            },
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(hits);
    hide(collect);
    hide(table_wf);
    hide(seek_cost);
    hide(like_key);
    hide(doomed);
    hide(within);
    hide(sum_asks);
    hide(sum_back);
    hide(sum_doomed);
    let ghost l0 = log@;
    let ghost lg = seen(l0);
    let ghost n = kid@;
    let ghost k = vals(key@);
    let ghost rs = c[n].rows;
    let ghost s = seek_cost(d[n], cols@, k);
    let ghost w0 = m.work();
    let none: Vec<XExpr> = Vec::new();
    assert(rvs(none@) =~= Seq::empty());
    proof {
        lemma_like_noted(was, d, c, lg, e, j, e, j, n, i);
        lemma_picks(cols@, k, rs);
        lemma_picked(cols@, k, rs);
        assert(shrunk(c, d) && db_wf(c) && kin(c)) by {
            reveal(falling);
        }
        assert(d.dom().contains(n));
        lemma_shrunk_within(c, d, n);
        lemma_seek_less(c[n], d[n], cols@, k);
        let st = pick_stage(at_key(cols@, k), Seq::empty(), c[n].schema.cols.len());
        lemma_seek(st, c[n], cols@, k);
        assert(tab_ok(t@[0], c));
    }
    let r = pick(m, t, at_key_exec(cols, key), none, Ghost(c));
    let ghost w1 = m.work();
    let (new, got) = match r {
        Ok(x) => x,
        Err(DbErr::Store(x)) => {
            return Err(x);
        },
        Err(DbErr::Sql(_)) => {
            assert(false);
            loop
                invariant
                    false,
                decreases 0int,
            {
            }
        },
    };
    m.give(new.free());
    let ghost w2 = m.work();
    let ghost g = SGone { n, rows: rows(got@) };
    let ghost h = g.rows;
    assert(h == hits(at_key(cols@, k), rs));
    if got.len() == 0 {
        proof {
            assert(h =~= Seq::empty());
            assert(none_falls(c, n, i + 1, lg[e].n, k)) by {
                assert forall|x: int, r: SRow| #[trigger] needs(c, n, x, r) && x < i + 1 && c[n].schema.links[x].act is Cascade && c[n].schema.links[x].table
                    == lg[e].n implies link_key(c[n].schema.links[x], r) != k by {
                    if x == i && link_key(c[n].schema.links[x], r) == k {
                        assert(row_in(c, n, r));
                        assert(h.contains(r));
                    }
                }
            }
        }
        return Ok(Ghost(c));
    }
    let ghost base = without_rows(rs, h);
    proof {
        assert(tbl(c[n].schema, rs) == c[n]);
        lemma_split_rows(c[n].schema, rs, h);
        assert(schema_wf(c[n].schema)) by {
            reveal(table_wf);
        }
        assert forall|y: int| 0 <= y < h.len() implies link_key(c[n].schema.links[i], #[trigger] h[y]) == key_of(d[lg[e].n].schema, lg[e].rows[j]) by {
            assert(h.contains(h[y]));
        }
        lemma_more_fall(was, d, c, lg, e, j, g, i);
        lemma_gone_doomed(was, d, c, lg, e, j, g, i);
    }
    let r = remove_rows(m, &t[0].head, &t[0].schema, got.all(), Ghost(base), Ghost(n), Ghost(c));
    let ghost w3 = m.work();
    proof {
        assert(c[n].schema == d[n].schema);
        lemma_link_bill(b0, w0, w1, w2, w3, tot, d, c, lg, g, e, s, left, h.len());
    }
    if let Err(x) = r {
        return Err(x);
    }
    let ghost c1 = less(c, g);
    log.push(Fallen { name: copy_bytes(kid.as_slice()), hd: copy_bytes(t[0].head.as_slice()), sc: copy_schema(&t[0].schema), rows: got });
    proof {
        assert(seen(log@) =~= lg.push(g));
        lemma_less(c, g);
        assert(note_ok(log@.last(), d));
        assert(notes_ok(log@, d));
        assert(none_falls(c1, n, i + 1, lg[e].n, k)) by {
            assert forall|x: int, r: SRow| #[trigger] needs(c1, n, x, r) && x < i + 1 && c1[n].schema.links[x].act is Cascade && c1[n].schema.links[x].table
                == lg[e].n implies link_key(c1[n].schema.links[x], r) != k by {
                assert(row_in(c1, n, r));
                assert(row_in(c, n, r));
                if x == i {
                    assert(!h.contains(r));
                } else {
                    assert(needs(c, n, x, r));
                }
            }
        }
    }
    Ok(Ghost(c1))
}

/// Less is set aside than there is.
proof fn lemma_ease(b0: Work, b: Work, tot: Cost, d: SDb, c: SDb, lg: Seq<SGone>, e: int, a: Cost, o: Cost, h: nat)
    requires
        billed(b0, b, tot, aside(d, c, lg, e, a), h),
        at_most(o, a),
    ensures
        billed(b0, b, tot, aside(d, c, lg, e, o), h),
        spent(b0, b, tot, 0, false),
{
}

/// The state does not know which row of the note it is, until that is done with.
proof fn lemma_row_there(l0: Seq<Fallen>, l1: Seq<Fallen>, e: int, j: int)
    requires
        longer(l0, l1),
        noted(seen(l0), e, j),
    ensures
        noted(seen(l1), e, j),
        seen(l1)[e] == seen(l0)[e],
{
    assert(l1[e] == l0[e]);
}

/// The same for all foreign keys of a table to that of the note.
#[verifier::spinoff_prover]
fn fall_links<M: OrderedMap>(
    m: &mut Meter<M>,
    t: &Vec<Tab>,
    kid: &Vec<u8>,
    p: &Vec<u8>,
    key: &Vec<Value>,
    log: &mut Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
    Ghost(c): Ghost<SDb>,
    Ghost(e): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(left): Ghost<Cost>,
) -> (r: Result<Ghost<SDb>, M::Error>)
    requires
        rounds(*old(m), b0, tot, was, d, c, old(log)@, e, j, plus(links_toll(d[kid@], 0, p@, vals(key@)), left)),
        noted(seen(old(log)@), e, j),
        kid_ok(*t, kid@, c),
        p@ == seen(old(log)@)[e].n,
        vals(key@) == key_of(d[p@].schema, seen(old(log)@)[e].rows[j]),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(c1) => {
                &&& rounds(*final(m), b0, tot, was, d, c1@, final(log)@, e, j, left)
                &&& longer(old(log)@, final(log)@)
                &&& fewer(c1@, c)
                &&& none_falls(c1@, kid@, c[kid@].schema.links.len() as int, p@, vals(key@))
            },
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(seek_cost);
    hide(doomed);
    hide(sum_asks);
    hide(sum_back);
    hide(sum_doomed);
    let ghost l0 = log@;
    let ghost n = kid@;
    let ghost k = vals(key@);
    let ghost ls = c[n].schema.links;
    let links = &t[0].schema.links;
    let ghost mut c0 = c;
    proof {
        lemma_falling_dom(was, d, c, seen(l0), e, j);
        assert(linksv(links@) == ls);
        assert(d[n].schema.links == ls);
    }
    let mut i = 0;
    while i < links.len()
        invariant
            i <= links@.len(),
            linksv(links@) == ls,
            ls == c[n].schema.links,
            d[n].schema.links == ls,
            n == kid@,
            k == vals(key@),
            noted(seen(l0), e, j),
            p@ == seen(l0)[e].n,
            k == key_of(d[p@].schema, seen(l0)[e].rows[j]),
            m.base() == old(m).base(),
            c.dom().contains(n),
            kid_ok(*t, n, c),
            longer(l0, log@),
            fewer(c0, c),
            none_falls(c0, n, i as int, p@, k),
            rounds(*m, b0, tot, was, d, c0, log@, e, j, plus(links_toll(d[n], i as int, p@, k), left)),
        decreases links@.len() - i,
    {
        let l = &links[i];
        assert(ls[i as int] == l@);
        let act = match l.act {
            FkAct::Cascade => true,
            _ => false,
        };
        let ghost rest = links_toll(d[n], i as int + 1, p@, k);
        proof {
            lemma_row_there(l0, log@, e, j);
            assert(c0[n].schema == c[n].schema);
            lemma_plus_right(if l@.table == p@ { seek_cost(d[n], l@.cols, k) } else { free_of_charge() }, rest, left);
        }
        if act && same(l.table.as_slice(), p.as_slice()) {
            assert(tab_ok(t@[0], c0));
            match fall_link(
                m,
                t,
                kid,
                &l.cols,
                key,
                log,
                Ghost(b0),
                Ghost(tot),
                Ghost(was),
                Ghost(d),
                Ghost(c0),
                Ghost(e),
                Ghost(j),
                Ghost(i as int),
                Ghost(plus(rest, left)),
            ) {
                Err(x) => return Err(x),
                Ok(c1) => {
                    proof {
                        c0 = c1@;
                    }
                },
            }
        } else {
            proof {
                lemma_ease(b0, m.work(), tot, d, c0, seen(log@), e, plus(links_toll(d[n], i as int, p@, k), left), plus(rest, left), sum_len(seen(log@)));
                assert(none_falls(c0, n, i + 1, p@, k));
            }
        }
        i += 1;
    }
    proof {
        lemma_ease(b0, m.work(), tot, d, c0, seen(log@), e, plus(links_toll(d[n], i as int, p@, k), left), left, sum_len(seen(log@)));
    }
    Ok(Ghost(c0))
}

proof fn lemma_plus_right(a: Cost, b: Cost, c: Cost)
    ensures
        plus(plus(a, b), c) == plus(a, plus(b, c)),
{
}

proof fn lemma_falling_dom(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int)
    requires
        falling(was, d, c, lg, e, j),
    ensures
        db_wf(c),
        kin(c),
        c.dom() == d.dom(),
        forall|n: Name| #[trigger] c.dom().contains(n) ==> c[n].schema == d[n].schema,
{
    reveal(falling);
    assert forall|n: Name| #[trigger] c.dom().contains(n) implies c[n].schema == d[n].schema by {
        assert(d.dom().contains(n));
    }
}

/// And in all tables with a foreign key to that of the note: then the row is done with.
#[verifier::spinoff_prover]
fn fall_kids<M: OrderedMap>(
    m: &mut Meter<M>,
    kids: &Vec<Vec<Tab>>,
    ns: &Vec<Vec<u8>>,
    p: &Vec<u8>,
    key: &Vec<Value>,
    log: &mut Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
    Ghost(c): Ghost<SDb>,
    Ghost(e): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(left): Ghost<Cost>,
) -> (r: Result<Ghost<SDb>, M::Error>)
    requires
        rounds(*old(m), b0, tot, was, d, c, old(log)@, e, j, plus(kids_toll(d, names(ns@), 0, p@, vals(key@)), left)),
        noted(seen(old(log)@), e, j),
        kids_ok(kids@, names(ns@), c),
        p@ == seen(old(log)@)[e].n,
        names(ns@) == d[p@].schema.kids,
        vals(key@) == key_of(d[p@].schema, seen(old(log)@)[e].rows[j]),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(c1) => {
                &&& rounds(*final(m), b0, tot, was, d, c1@, final(log)@, e, j + 1, left)
                &&& longer(old(log)@, final(log)@)
                &&& fewer(c1@, c)
            },
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(links_toll);
    hide(doomed);
    hide(sum_asks);
    hide(sum_back);
    hide(sum_doomed);
    let ghost l0 = log@;
    let ghost k = vals(key@);
    let ghost sn = names(ns@);
    let ghost mut c0 = c;
    proof {
        lemma_falling_dom(was, d, c, seen(l0), e, j);
    }
    let mut x = 0;
    while x < kids.len()
        invariant
            x <= kids@.len(),
            kids@.len() == ns@.len(),
            sn == names(ns@),
            sn == d[p@].schema.kids,
            k == vals(key@),
            noted(seen(l0), e, j),
            p@ == seen(l0)[e].n,
            k == key_of(d[p@].schema, seen(l0)[e].rows[j]),
            m.base() == old(m).base(),
            kids_ok(kids@, sn, c),
            forall|n: Name| #[trigger] c.dom().contains(n) ==> c[n].schema == d[n].schema,
            longer(l0, log@),
            fewer(c0, c),
            forall|y: int| 0 <= y < x ==> none_falls(c0, #[trigger] sn[y], c[sn[y]].schema.links.len() as int, p@, k),
            rounds(*m, b0, tot, was, d, c0, log@, e, j, plus(kids_toll(d, sn, x as int, p@, k), left)),
        decreases kids@.len() - x,
    {
        let ghost n = sn[x as int];
        let ghost rest = kids_toll(d, sn, x as int + 1, p@, k);
        proof {
            assert(n == ns@[x as int]@);
            assert(kid_ok(kids@[x as int], n, c));
            assert(tab_ok(kids@[x as int]@[0], c));
            assert(tab_ok(kids@[x as int]@[0], c0));
            assert(kid_ok(kids@[x as int], n, c0));
            lemma_row_there(l0, log@, e, j);
            lemma_plus_right(links_toll(d[n], 0, p@, k), rest, left);
        }
        match fall_links(
            m,
            &kids[x],
            &ns[x],
            p,
            key,
            log,
            Ghost(b0),
            Ghost(tot),
            Ghost(was),
            Ghost(d),
            Ghost(c0),
            Ghost(e),
            Ghost(j),
            Ghost(plus(rest, left)),
        ) {
            Err(z) => return Err(z),
            Ok(c1) => {
                proof {
                    assert forall|y: int| 0 <= y < x + 1 implies none_falls(c1@, #[trigger] sn[y], c[sn[y]].schema.links.len() as int, p@, k) by {
                        if y < x {
                            lemma_none_fewer(c1@, c0, sn[y], c[sn[y]].schema.links.len() as int, p@, k);
                        }
                    }
                    c0 = c1@;
                }
            },
        }
        x += 1;
    }
    proof {
        lemma_row_there(l0, log@, e, j);
        lemma_ease(b0, m.work(), tot, d, c0, seen(log@), e, plus(kids_toll(d, sn, x as int, p@, k), left), left, sum_len(seen(log@)));
        lemma_falling_dom(was, d, c0, seen(log@), e, j);
        assert(c0.dom().contains(p@)) by {
            lemma_note_dom(was, d, c0, seen(log@), e, j, e, j);
        }
        lemma_fall_next(was, d, c0, seen(log@), e, j);
    }
    Ok(Ghost(c0))
}

/// The table of a note is there, and its rows are good.
proof fn lemma_note_dom(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, e: int, j: int, x: int, y: int)
    requires
        falling(was, d, c, lg, e, j),
        noted(lg, x, y),
    ensures
        d.dom().contains(lg[x].n),
        c.dom().contains(lg[x].n),
        c[lg[x].n].schema == d[lg[x].n].schema,
        row_ok(d[lg[x].n].schema, lg[x].rows[y]),
        forall|i: int| 0 <= i < d[lg[x].n].schema.kids.len() ==> c.dom().contains(#[trigger] d[lg[x].n].schema.kids[i]),
{
    hide(row_ok);
    hide(served);
    reveal(falling);
    let n = lg[x].n;
    assert(d.dom().contains(n));
    assert forall|i: int| 0 <= i < d[n].schema.kids.len() implies c.dom().contains(#[trigger] d[n].schema.kids[i]) by {
        assert(c.dom().contains(c[n].schema.kids[i]));
    }
}

/// All rows of one note.
#[verifier::spinoff_prover]
fn fall_rows<M: OrderedMap>(
    m: &mut Meter<M>,
    log: &mut Vec<Fallen>,
    e: usize,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
    Ghost(c): Ghost<SDb>,
) -> (r: Result<Ghost<SDb>, M::Error>)
    requires
        e < old(log)@.len(),
        rounds(*old(m), b0, tot, was, d, c, old(log)@, e as int, 0, sum_rows(|r: SRow| asks(d, old(log)@[e as int].name@, r), rows(old(log)@[e as int].rows@), 0)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(c1) => {
                &&& rounds(*final(m), b0, tot, was, d, c1@, final(log)@, e + 1, 0, sum_note(d, final(log)@, e + 1))
                &&& longer(old(log)@, final(log)@)
            },
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(doomed);
    hide(sum_back);
    hide(sum_doomed);
    hide(schema_wf);
    hide(kids_toll);
    let ghost l0 = log@;
    let ghost h = rows(l0[e as int].rows@);
    let ghost n = l0[e as int].name@;
    let ghost f = |r: SRow| asks(d, n, r);
    let ghost ei = e as int;
    assert(note_ok(log@[e as int], d));
    let p = copy_bytes(log[e].name.as_slice());
    let sc = copy_schema(&log[e].sc);
    let ghost w0 = m.work();
    proof {
        assert(noted(seen(l0), ei, 0));
        lemma_note_dom(was, d, c, seen(l0), ei, 0, ei, 0);
        lemma_falling_dom(was, d, c, seen(l0), ei, 0);
        assert forall|i: int| 0 <= i < names(sc.kids@).len() implies c.dom().contains(#[trigger] names(sc.kids@)[i]) by {
            assert(c.dom().contains(d[n].schema.kids[i]));
        }
    }
    let kids = match load_kids(m, &sc.kids, Ghost(c)) {
        Err(x) => {
            proof {
                reveal(asks);
                lemma_ease(b0, w0, tot, d, c, seen(l0), ei, sum_rows(f, h, 0), sum_rows(f, h, 0), sum_len(seen(l0)));
                assert(m.work().reads <= b0.reads + tot.reads);
            }
            return Err(x);
        },
        Ok(ks) => ks,
    };
    let ghost sn = sc@.kids;
    let ghost mut c0 = c;
    let ghost k0 = key_of(sc@, h[0]);
    proof {
        reveal(asks);
        let toll = kids_toll(d, sn, 0, n, k0);
        lemma_plus_right(toll, sum_rows(f, h, 1), sum_asks(d, seen(l0), ei + 1));
        assert(billed(b0, m.work(), tot, aside(d, c, seen(l0), ei, sum_rows(f, h, 1)), sum_len(seen(l0))));
        assert(billed(b0, m.work(), tot, aside(d, c, seen(l0), ei, plus(toll, sum_rows(f, h, 1))), sum_len(seen(l0))));
    }
    let k = log[e].rows.len();
    let mut j = 0;
    while j < k
        invariant
            j <= k,
            k == h.len(),
            k > 0,
            ei == e,
            e < l0.len(),
            n == l0[ei].name@,
            p@ == n,
            h == rows(l0[ei].rows@),
            sc@ == d[n].schema,
            schema_wf(sc@),
            sn == sc@.kids,
            f == |r: SRow| asks(d, n, r),
            m.base() == old(m).base(),
            wide(l0[ei].rows@, sc@.cols.len()),
            kids_ok(kids@, sn, c),
            fewer(c0, c),
            longer(l0, log@),
            j < k ==> rounds(*m, b0, tot, was, d, c0, log@, ei, j as int, plus(kids_toll(d, sn, 0, n, key_of(sc@, h[j as int])), sum_rows(f, h, j + 1))),
            j == k ==> rounds(*m, b0, tot, was, d, c0, log@, ei, j as int, free_of_charge()),
        decreases k - j,
    {
        let ghost gv = h[j as int];
        proof {
            assert(log@[ei] == l0[ei]);
            assert(l0[ei].rows@[j as int]@.len() == sc@.cols.len());
            assert(noted(seen(log@), ei, j as int));
            assert(names(sc.kids@) == sn);
            lemma_kids_same(kids@, sn, c0, c);
            lemma_pk_in(sc@);
        }
        let key = key_vals(&sc.pk, log[e].rows.at(j));
        assert(vals(key@) =~= key_of(sc@, gv));
        match fall_kids(
            m,
            &kids,
            &sc.kids,
            &p,
            &key,
            log,
            Ghost(b0),
            Ghost(tot),
            Ghost(was),
            Ghost(d),
            Ghost(c0),
            Ghost(ei),
            Ghost(j as int),
            Ghost(sum_rows(f, h, j + 1)),
        ) {
            Err(x) => return Err(x),
            Ok(c1) => {
                proof {
                    c0 = c1@;
                    if j + 1 < k {
                        reveal(asks);
                        lemma_ease(
                            b0,
                            m.work(),
                            tot,
                            d,
                            c0,
                            seen(log@),
                            ei,
                            sum_rows(f, h, j + 1),
                            plus(kids_toll(d, sn, 0, n, key_of(sc@, h[j + 1])), sum_rows(f, h, j + 2)),
                            sum_len(seen(log@)),
                        );
                    }
                }
            },
        }
        j += 1;
    }
    proof {
        assert(log@[ei] == l0[ei]);
        lemma_fall_on(was, d, c0, seen(log@), ei, j as int);
        lemma_aside_next(d, c0, log@, ei);
    }
    Ok(Ghost(c0))
}

/// What is set aside for the searches for one note.
pub open spec fn sum_note(d: SDb, l: Seq<Fallen>, e: int) -> Cost {
    if 0 <= e < l.len() {
        sum_rows(|r: SRow| asks(d, l[e].name@, r), rows(l[e].rows@), 0)
    } else {
        free_of_charge()
    }
}

proof fn lemma_aside_next(d: SDb, c: SDb, l: Seq<Fallen>, e: int)
    requires
        0 <= e < l.len(),
    ensures
        aside(d, c, seen(l), e, free_of_charge()) == aside(d, c, seen(l), e + 1, sum_note(d, l, e + 1)),
{
    hide(sum_rows);
    hide(sum_back);
    hide(sum_doomed);
    let lg = seen(l);
    if e + 1 < l.len() {
        assert(lg[e + 1] == l[e + 1]@);
    } else {
        assert(sum_asks(d, lg, e + 2) == free_of_charge());
    }
}

proof fn lemma_pk_in(sc: SSchema)
    requires
        schema_wf(sc),
    ensures
        forall|j: int| 0 <= j < sc.pk.len() ==> #[trigger] sc.pk[j] < sc.cols.len(),
{
}

proof fn lemma_kids_same(ks: Seq<Vec<Tab>>, ns: Seq<Name>, a: SDb, b: SDb)
    requires
        kids_ok(ks, ns, b),
        fewer(a, b),
    ensures
        kids_ok(ks, ns, a),
{
    assert forall|j: int| 0 <= j < ks.len() implies kid_ok(#[trigger] ks[j], ns[j], a) by {
        assert(kid_ok(ks[j], ns[j], b));
        assert(tab_ok(ks[j]@[0], b));
        assert(tab_ok(ks[j]@[0], a));
    }
}

proof fn lemma_len_notes(l: Seq<Fallen>, d: SDb)
    requires
        notes_ok(l, d),
    ensures
        l.len() <= sum_len(seen(l)),
    decreases l.len(),
{
    if l.len() > 0 {
        let t = l.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies note_ok(#[trigger] t[i], d) by {
            assert(t[i] == l[i]);
        }
        lemma_len_notes(t, d);
        assert(seen(l).drop_last() =~= seen(t));
        assert(note_ok(l[l.len() - 1], d));
    }
}

/// Until no note is left.
#[verifier::spinoff_prover]
fn fall_all<M: OrderedMap>(
    m: &mut Meter<M>,
    log: &mut Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
) -> (r: Result<(), M::Error>)
    requires
        rounds(*old(m), b0, tot, was, d, d, old(log)@, 0, 0, sum_note(d, old(log)@, 0)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                let lg = seen(final(log)@);
                &&& ready(*final(m), cut_down(d))
                &&& falling(was, d, cut_down(d), lg, lg.len() as int, 0)
                &&& notes_ok(final(log)@, d)
                &&& billed(b0, final(m).work(), tot, plus(sum_asks(d, lg, 0), sum_back(d, lg, lg.len() as int)), sum_len(lg))
            },
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(sum_asks);
    hide(sum_back);
    hide(sum_doomed);
    let ghost mut c0 = d;
    let mut e = 0;
    while e < log.len()
        invariant
            e <= log@.len(),
            m.base() == old(m).base(),
            rounds(*m, b0, tot, was, d, c0, log@, e as int, 0, sum_note(d, log@, e as int)),
        decreases tot.peak - e,
    {
        proof {
            lemma_len_notes(log@, d);
        }
        match fall_rows(m, log, e, Ghost(b0), Ghost(tot), Ghost(was), Ghost(d), Ghost(c0)) {
            Err(x) => return Err(x),
            Ok(c1) => {
                proof {
                    c0 = c1@;
                }
            },
        }
        e += 1;
    }
    proof {
        lemma_fallen(was, d, c0, seen(log@));
    }
    Ok(())
}

// ==== the check ====

/// The searches of the check cost no more than was set aside for them.
proof fn lemma_kid_toll(t: STable, u: STable, cs: Seq<usize>, k: SRow)
    requires
        t.schema == u.schema,
        within(t.rows, u.rows),
        forall|i: int| 0 <= i < t.rows.len() ==> like_key(cs, #[trigger] t.rows[i], k),
    ensures
        at_most(kid_cost(t, cs, k), seek_cost(u, cs, k)),
{
    hide(collect_cost);
    hide(like_key);
    hide(seek_cost);
    let st = kid_stage(cs, k);
    lemma_seek(st, t, cs, k);
    lemma_seek_less(t, u, cs, k);
    lemma_kid_stage(cs, t.rows, k);
    lemma_one_kept(st, Ok(Seq::empty()), t.rows);
    lemma_cross_one(t.rows);
    assert(rows_of_one(t));
}

spec fn rows_of_one(t: STable) -> bool {
    crate::reach::rows_of(seq![t]) =~= seq![t.rows]
}

proof fn lemma_one_kept(q: SStage, acc: Acc, rs: Seq<SRow>)
    requires
        q.cap == Some(1nat),
        acc matches Ok(v) ==> v.len() <= 1,
    ensures
        steps(q, acc, rs) matches Ok(v) ==> v.len() <= 1,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_one_kept(q, step(q, acc, rs[0]), rs.skip(1));
    }
}

proof fn lemma_links_paid(t: STable, u: STable, i: nat, p: Name, k: SRow)
    requires
        t.schema == u.schema,
        within(t.rows, u.rows),
        like_all(t, p, k),
        i <= t.schema.links.len(),
    ensures
        at_most(plus(links_cost(t, i, p, k), links_toll(u, i as int, p, k)), links_toll(u, 0, p, k)),
    decreases i,
{
    hide(kid_cost);
    hide(seek_cost);
    hide(like_key);
    hide(within);
    if i > 0 {
        lemma_links_paid(t, u, (i - 1) as nat, p, k);
        let l = t.schema.links[i - 1];
        if l.table == p {
            assert forall|x: int| 0 <= x < t.rows.len() implies like_key(l.cols, #[trigger] t.rows[x], k) by {
                assert(like_key(t.schema.links[i - 1].cols, t.rows[x], k));
            }
            lemma_kid_toll(t, u, l.cols, k);
        }
    }
}

proof fn lemma_kids_paid(c: SDb, d: SDb, kids: Seq<Name>, x: int, p: Name, k: SRow)
    requires
        shrunk(c, d),
        like_kids(c, kids, p, k),
        0 <= x <= kids.len(),
        forall|y: int| 0 <= y < kids.len() ==> d.dom().contains(#[trigger] kids[y]),
    ensures
        at_most(plus(kids_cost(c, kids.take(x), p, k), kids_toll(d, kids, x, p, k)), kids_toll(d, kids, 0, p, k)),
    decreases x,
{
    hide(links_cost);
    hide(links_toll);
    hide(like_all);
    if x > 0 {
        lemma_kids_paid(c, d, kids, x - 1, p, k);
        let n = kids[x - 1];
        assert(kids.take(x).drop_last() =~= kids.take(x - 1));
        assert(kids.take(x).last() == n);
        assert(d.dom().contains(kids[x - 1]));
        lemma_shrunk_within(c, d, n);
        lemma_links_paid(c[n], d[n], c[n].schema.links.len(), p, k);
    } else {
        assert(kids.take(0) =~= Seq::empty());
    }
}

/// `j` rows of a note are checked; the schemas were read for the first.
proof fn lemma_gone_paid(c: SDb, d: SDb, p: Name, h: Seq<SRow>, j: int)
    requires
        shrunk(c, d),
        d.dom().contains(p),
        forall|y: int| 0 <= y < h.len() ==> like_kids(c, d[p].schema.kids, p, key_of(d[p].schema, #[trigger] h[y])),
        0 <= j <= h.len(),
        forall|y: int| 0 <= y < d[p].schema.kids.len() ==> d.dom().contains(#[trigger] d[p].schema.kids[y]),
    ensures
        ({
            let f = |r: SRow| asks(d, p, r);
            let a = gone_cost(c, p, h.take(j));
            at_most(plus(after(if j > 0 { d[p].schema.kids.len() } else { 0 }, a), sum_rows(f, h, j)), sum_rows(f, h, 0))
        }),
    decreases j,
{
    hide(kids_cost);
    hide(kids_toll);
    hide(like_kids);
    hide(has_key);
    if j > 0 {
        lemma_gone_paid(c, d, p, h, j - 1);
        let sc = d[p].schema;
        let k = key_of(sc, h[j - 1]);
        assert(h.take(j).drop_last() =~= h.take(j - 1));
        assert(h.take(j).last() == h[j - 1]);
        assert(like_kids(c, sc.kids, p, key_of(sc, h[j - 1])));
        lemma_kids_paid(c, d, sc.kids, sc.kids.len() as int, p, k);
        assert(sc.kids.take(sc.kids.len() as int) =~= sc.kids);
        reveal(asks);
    } else {
        assert(h.take(0) =~= Seq::empty());
    }
}

/// The searches of the check compare values of the same type.
proof fn lemma_like_note(was: SDb, d: SDb, c: SDb, lg: Seq<SGone>, x0: int, y0: int, x: int, y: int)
    requires
        falling(was, d, c, lg, x0, y0),
        noted(lg, x, y),
    ensures
        like_kids(c, d[lg[x].n].schema.kids, lg[x].n, key_of(d[lg[x].n].schema, lg[x].rows[y])),
{
    hide(like_key);
    let p = lg[x].n;
    let kids = d[p].schema.kids;
    let k = key_of(d[p].schema, lg[x].rows[y]);
    lemma_note_dom(was, d, c, lg, x0, y0, x, y);
    assert forall|z: int| 0 <= z < kids.len() implies {
        let t = c[#[trigger] kids[z]];
        &&& like_all(t, p, k)
        &&& forall|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == p ==> t.schema.links[j].cols.len() == k.len()
    } by {
        let n = kids[z];
        let t = c[n];
        assert(c.dom().contains(d[p].schema.kids[z]));
        assert forall|j: int, i: int| 0 <= j < t.schema.links.len() && 0 <= i < t.rows.len() && t.schema.links[j].table == p implies like_key(
            (#[trigger] t.schema.links[j]).cols,
            #[trigger] t.rows[i],
            k,
        ) by {
            assert(link_at(c, n, j));
            lemma_like_noted(was, d, c, lg, x0, y0, x, y, n, j);
        }
        assert forall|j: int| 0 <= j < t.schema.links.len() && (#[trigger] t.schema.links[j]).table == p implies t.schema.links[j].cols.len() == k.len() by {
            assert(link_at(c, n, j));
            lemma_like_noted(was, d, c, lg, x0, y0, x, y, n, j);
        }
    }
}

/// No row needs one of the note `x`.
#[verifier::spinoff_prover]
fn check_note<M: OrderedMap>(m: &mut Meter<M>, log: &Vec<Fallen>, x: usize, Ghost(was): Ghost<SDb>, Ghost(d): Ghost<SDb>, Ghost(c): Ghost<SDb>) -> (r:
    Result<bool, M::Error>)
    requires
        ready(*old(m), c),
        x < log@.len(),
        notes_ok(log@, d),
        falling(was, d, c, seen(log@), log@.len() as int, 0),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), sum_note(d, log@, x as int), 0, r is Ok),
        match r {
            Ok(b) => ready(*final(m), c) && b == none_needed(c, log@[x as int].name@, rows(log@[x as int].rows@)),
            Err(_) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(like_kids);
    hide(gone_cost);
    hide(none_needed);
    let ghost lg = seen(log@);
    let ghost (xi, z) = (x as int, log@.len() as int);
    let ghost h = rows(log@[xi].rows@);
    let ghost p = log@[xi].name@;
    let g = &log[x];
    assert(note_ok(log@[xi], d));
    assert(lg[xi] == log@[xi]@);
    proof {
        assert(noted(lg, xi, 0));
        lemma_note_dom(was, d, c, lg, z, 0, xi, 0);
        lemma_falling_dom(was, d, c, lg, z, 0);
        assert forall|i: int| 0 <= i < names(g.sc.kids@).len() implies c.dom().contains(#[trigger] names(g.sc.kids@)[i]) by {
            assert(c.dom().contains(d[p].schema.kids[i]));
        }
        assert forall|y: int| 0 <= y < h.len() implies like_kids(c, d[p].schema.kids, p, key_of(d[p].schema, #[trigger] h[y])) by {
            assert(noted(lg, xi, y));
            lemma_like_note(was, d, c, lg, z, 0, xi, y);
        }
        assert(shrunk(c, d)) by {
            reveal(falling);
        }
        lemma_gone_paid(c, d, p, h, h.len() as int);
        assert(h.take(h.len() as int) =~= h);
    }
    let kids = match load_kids(m, &g.sc.kids, Ghost(c)) {
        Err(e) => return Err(e),
        Ok(ks) => ks,
    };
    proof {
        assert(names(g.sc.kids@) == g.sc@.kids);
        assert forall|i: int| 0 <= i < g.rows@.len() implies like_kids(c, g.sc@.kids, p, key_of(g.sc@, vals((#[trigger] g.rows@[i])@))) by {
            assert(h[i] == vals(g.rows@[i]@));
        }
    }
    none_needed_exec(m, &g.hd, &g.sc, &kids, &g.name, g.rows.all(), Ghost(c))
}

/// `none_missed`.
#[verifier::spinoff_prover]
fn check_all<M: OrderedMap>(
    m: &mut Meter<M>,
    log: &Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
    Ghost(c): Ghost<SDb>,
    Ghost(back): Ghost<Cost>,
) -> (r: Result<bool, M::Error>)
    requires
        ready(*old(m), c),
        notes_ok(log@, d),
        falling(was, d, c, seen(log@), log@.len() as int, 0),
        billed(b0, old(m).work(), tot, plus(sum_asks(d, seen(log@), 0), back), sum_len(seen(log@))),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(b) => ready(*final(m), c) && b == none_missed(c, seen(log@)) && billed(b0, final(m).work(), tot, back, sum_len(seen(log@))),
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(none_needed);
    hide(sum_rows);
    let ghost lg = seen(log@);
    let ghost h = sum_len(lg);
    let mut x = 0;
    while x < log.len()
        invariant
            x <= log@.len(),
            lg == seen(log@),
            h == sum_len(lg),
            m.base() == old(m).base(),
            ready(*m, c),
            notes_ok(log@, d),
            falling(was, d, c, lg, log@.len() as int, 0),
            billed(b0, m.work(), tot, plus(sum_asks(d, lg, x as int), back), h),
            forall|y: int| 0 <= y < x ==> none_needed(c, (#[trigger] lg[y]).n, lg[y].rows),
        decreases log@.len() - x,
    {
        let ghost w = m.work();
        let r = check_note(m, log, x, Ghost(was), Ghost(d), Ghost(c));
        proof {
            assert(lg[x as int] == log@[x as int]@);
            let s = sum_note(d, log@, x as int);
            let rest = plus(sum_asks(d, lg, x as int), back);
            let left = plus(sum_asks(d, lg, x + 1), back);
            assert(sum_asks(d, lg, x as int) == plus(s, sum_asks(d, lg, x + 1)));
            lemma_pay(b0, w, m.work(), tot, rest, h, s, 0, left, r is Ok);
        }
        match r {
            Err(e) => return Err(e),
            Ok(false) => {
                assert(!none_needed(c, lg[x as int].n, lg[x as int].rows));
                return Ok(false);
            },
            Ok(true) => {},
        }
        x += 1;
    }
    Ok(true)
}

// ==== the way back ====

/// What `after_gone` keeps.
proof fn lemma_chain(was: SDb, lg: Seq<SGone>)
    requires
        db_wf(was),
        kin(was),
        were_there(was, lg),
    ensures
        db_wf(after_gone(was, lg)),
        kin(after_gone(was, lg)),
        after_gone(was, lg).dom() == was.dom(),
        forall|n: Name| #[trigger] was.dom().contains(n) ==> after_gone(was, lg)[n].schema == was[n].schema,
    decreases lg.len(),
{
    hide(within);
    if lg.len() > 0 {
        let t = lg.drop_last();
        lemma_chain(was, t);
        lemma_less(after_gone(was, t), lg.last());
        assert forall|n: Name| #[trigger] was.dom().contains(n) implies after_gone(was, lg)[n].schema == was[n].schema by {
            assert(after_gone(was, t).dom().contains(n));
        }
    }
}

proof fn lemma_there_take(was: SDb, lg: Seq<SGone>, x: int)
    requires
        were_there(was, lg),
        0 <= x <= lg.len(),
    ensures
        were_there(was, lg.take(x)),
    decreases lg.len() - x,
{
    if x < lg.len() {
        lemma_there_take(was, lg, x + 1);
        assert(lg.take(x + 1).drop_last() =~= lg.take(x));
    } else {
        assert(lg.take(x) =~= lg);
    }
}

/// Puts all rows noted back, the last ones first.
#[verifier::spinoff_prover]
fn put_back<M: OrderedMap>(
    m: &mut Meter<M>,
    log: &Vec<Fallen>,
    Ghost(b0): Ghost<Work>,
    Ghost(tot): Ghost<Cost>,
    Ghost(was): Ghost<SDb>,
    Ghost(d): Ghost<SDb>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), after_gone(was, seen(log@))),
        notes_ok(log@, d),
        db_wf(was),
        kin(was),
        were_there(was, seen(log@)),
        d.dom() == was.dom(),
        forall|n: Name| #[trigger] was.dom().contains(n) ==> d[n].schema == was[n].schema,
        billed(b0, old(m).work(), tot, sum_back(d, seen(log@), log@.len() as int), sum_len(seen(log@))),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), was) && billed(b0, final(m).work(), tot, free_of_charge(), sum_len(seen(log@))),
            Err(_) => broken(*final(m)) && spent(b0, final(m).work(), tot, 0, false),
        },
{
    hide(within);
    hide(table_wf);
    hide(schema_wf);
    hide(grow);
    hide(fresh);
    hide(move_cost);
    let ghost lg = seen(log@);
    let ghost h = sum_len(lg);
    let mut x = log.len();
    assert(lg.take(x as int) =~= lg);
    while x > 0
        invariant
            x <= log@.len(),
            lg == seen(log@),
            h == sum_len(lg),
            m.base() == old(m).base(),
            notes_ok(log@, d),
            db_wf(was),
            kin(was),
            were_there(was, lg),
            d.dom() == was.dom(),
            forall|n: Name| #[trigger] was.dom().contains(n) ==> d[n].schema == was[n].schema,
            ready(*m, after_gone(was, lg.take(x as int))),
            billed(b0, m.work(), tot, sum_back(d, lg, x as int), h),
        decreases x,
    {
        x -= 1;
        let g = &log[x];
        let ghost xi = x as int;
        let ghost a = after_gone(was, lg.take(xi));
        let ghost n = g.name@;
        let ghost rs = a[n].rows;
        let ghost gr = rows(g.rows@);
        let ghost base = without_rows(rs, gr);
        let ghost w = m.work();
        proof {
            assert(note_ok(log@[xi], d));
            assert(lg[xi] == g@);
            assert(lg.take(xi + 1).drop_last() =~= lg.take(xi));
            assert(lg.take(xi + 1).last() == g@);
            lemma_there_take(was, lg, xi + 1);
            lemma_there_take(was, lg, xi);
            lemma_chain(was, lg.take(xi));
            assert(table_wf(a[n])) by {
                reveal(db_wf);
            }
            assert(tbl(a[n].schema, rs) == a[n]);
            lemma_split_rows(a[n].schema, rs, gr);
            lemma_with_same(a, n);
        }
        let r = put_rows(m, &g.hd, &g.sc, g.rows.all(), Ghost(n), Ghost(a), Ghost(base));
        proof {
            let c = move_cost(d[n].schema, gr.len());
            assert(sum_back(d, lg, xi + 1) == plus(sum_back(d, lg, xi), c));
            lemma_pay(b0, w, m.work(), tot, sum_back(d, lg, xi + 1), h, c, 0, sum_back(d, lg, xi), r is Ok);
        }
        if let Err(e) = r {
            return Err(e);
        }
    }
    assert(lg.take(0) =~= Seq::empty());
    Ok(())
}

/// The notes are not needed any more: their places in memory are given back.
fn let_go<M: OrderedMap>(m: &mut Meter<M>, log: Vec<Fallen>)
    requires
        old(m).work().held >= sum_len(seen(log@)),
    ensures
        same_map(*old(m), *final(m)),
        final(m).work() == (Work { held: (old(m).work().held - sum_len(seen(log@))) as nat, ..old(m).work() }),
{
    let ghost w = m.work();
    let ghost all = sum_len(seen(log@));
    let mut log = log;
    while log.len() > 0
        invariant
            same_map(*old(m), *m),
            sum_len(seen(log@)) <= all <= w.held,
            m.work() == (Work { held: (w.held - all + sum_len(seen(log@))) as nat, ..w }),
        decreases log@.len(),
    {
        assert(seen(log@).drop_last() =~= seen(log@.drop_last()));
        if let Some(x) = log.pop() {
            m.give(x.rows.free());
        }
    }
}

// ==== the end of a DELETE ====

/// Whether a foreign key with CASCADE names the table.
fn cascaded_exec(kids: &Vec<Vec<Tab>>, p: &Vec<u8>, Ghost(ns): Ghost<Seq<Name>>, Ghost(db): Ghost<SDb>) -> (r: bool)
    requires
        kids_ok(kids@, ns, db),
    ensures
        r == cascaded(db, ns, p@),
{
    let mut x = 0;
    while x < kids.len()
        invariant
            x <= kids@.len(),
            kids_ok(kids@, ns, db),
            forall|y: int, i: int| 0 <= y < x ==> !#[trigger] cascades(db[ns[y]].schema.links, i, p@),
        decreases kids@.len() - x,
    {
        assert(kid_ok(kids@[x as int], ns[x as int], db));
        let links = &kids[x][0].schema.links;
        let ghost ls = db[ns[x as int]].schema.links;
        assert(linksv(links@) == ls);
        let mut i = 0;
        while i < links.len()
            invariant
                i <= links@.len(),
                linksv(links@) == ls,
                x < kids@.len(),
                kids@.len() == ns.len(),
                ls == db[ns[x as int]].schema.links,
                forall|j: int| 0 <= j < i ==> !#[trigger] cascades(ls, j, p@),
            decreases links@.len() - i,
        {
            assert(ls[i as int] == links@[i as int]@);
            if let FkAct::Cascade = links[i].act {
                if same(links[i].table.as_slice(), p.as_slice()) {
                    assert(cascades(db[ns[x as int]].schema.links, i as int, p@));
                    return true;
                }
            }
            i += 1;
        }
        x += 1;
    }
    false
}

/// Without one nothing goes but the rows deleted.
#[verifier::spinoff_prover]
proof fn lemma_no_fall(was: SDb, g: SGone)
    requires
        tied(was),
        db_wf(was),
        was.dom().contains(g.n),
        within(g.rows, was[g.n].rows),
        !cascaded(less(was, g), was[g.n].schema.kids, g.n) || g.rows.len() == 0,
    ensures
        cut_down(less(was, g)) == less(was, g),
{
    hide(within);
    hide(has_key);
    let d = less(was, g);
    let lg = seq![g];
    lemma_fall_start(was, g);
    assert(falling(was, d, d, lg, 1, 0)) by {
        reveal(falling);
        assert forall|n: Name, i: int, r: SRow| #[trigger] needs(d, n, i, r) && d[n].schema.links[i].act is Cascade implies {
            let l = d[n].schema.links[i];
            has_key(d[l.table].schema, d[l.table].rows, link_key(l, r))
        } by {
            let l = d[n].schema.links[i];
            assert(link_at(d, n, i));
            if due(d, lg, 0, 0, l.table, link_key(l, r)) {
                let kids = d[l.table].schema.kids;
                assert(kids.contains(n));
                let z = choose|z: int| 0 <= z < kids.len() && kids[z] == n;
                assert(cascades(d[kids[z]].schema.links, i, g.n));
            }
        }
    }
    lemma_fallen(was, d, d, lg);
}

proof fn lemma_first_bill(w: Work, d: SDb, g: SGone)
    requires
        w.held >= g.rows.len(),
    ensures
        ({
            let n = g.rows.len();
            let f = fall_cost(d, g.n, g.rows);
            billed(
                Work { held: (w.held - n) as nat, ..w },
                w,
                Cost { peak: f.peak + n, ..f },
                aside(d, d, seq![g], 0, sum_rows(|r: SRow| asks(d, g.n, r), g.rows, 0)),
                n,
            )
        }),
{
    hide(sum_rows);
    hide(sum_doomed);
    hide(move_cost);
    reveal(fall_cost);
    let none = Seq::<SGone>::empty();
    let lg = seq![g];
    assert(none.push(g) =~= lg);
    lemma_asks_push(d, none, g, 0);
    lemma_back_push(d, none, g);
    lemma_sum_tolls(d, g.n, g.rows, 0);
    assert(sum_asks(d, lg, 1) == free_of_charge());
}

/// The end of a DELETE that took the rows `gone` out of the table `p`: those go too that need them by a foreign key with CASCADE; and if
/// another one is without a parent then, all is put back. The places of `gone` in memory are given back.
#[verifier::spinoff_prover]
pub fn settle_gone<M: OrderedMap>(m: &mut Meter<M>, hd: Vec<u8>, sc: Schema, p: &Vec<u8>, gone: Pile<Row>, Ghost(was): Ghost<SDb>) -> (r: Result<
    (),
    DbErr<M::Error>,
>)
    requires
        tied(was),
        at_table(was, p@, sc@, hd@),
        wide(gone@, sc@.cols.len()),
        within(rows(gone@), was[p@].rows),
        ready(*old(m), less(was, SGone { n: p@, rows: rows(gone@) })),
        old(m).work().held >= gone@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let d = less(was, SGone { n: p@, rows: rows(gone@) });
            &&& spent(
                old(m).work(),
                Work { held: final(m).work().held + gone@.len(), ..final(m).work() },
                leave_cost(d, p@, rows(gone@)),
                0,
                !(r matches Err(DbErr::Store(_))),
            )
            &&& match r {
                Ok(_) => refs_ok(cut_down(d)) && ready(*final(m), cut_down(d)),
                Err(DbErr::Sql(e)) => !refs_ok(cut_down(d)) && e == SqlErr::ForeignKey && ready(*final(m), was),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(table_wf);
    hide(schema_wf);
    hide(within);
    hide(grow);
    hide(fresh);
    hide(sum_rows);
    let ghost n = p@;
    let ghost g = SGone { n, rows: rows(gone@) };
    let ghost d = less(was, g);
    let ghost base = without_rows(was[n].rows, g.rows);
    let ghost w0 = m.work();
    let ghost ln = gone@.len();
    let ghost kn = sc@.kids;
    proof {
        reveal(leave_cost);
        reveal(tied);
        assert(table_wf(was[n])) by {
            reveal(db_wf);
        }
        assert(tbl(sc@, was[n].rows) == was[n]);
        lemma_split_rows(sc@, was[n].rows, g.rows);
        assert(insert_all(sc@, base, Seq::empty()) == Ok::<Seq<SRow>, SqlErr>(base)) by {
            reveal(insert_all);
        }
        lemma_less(was, g);
        assert forall|i: int| 0 <= i < names(sc.kids@).len() implies d.dom().contains(#[trigger] names(sc.kids@)[i]) by {
            assert(was.dom().contains(was[n].schema.kids[i]));
        }
    }
    let mut falls = false;
    if gone.len() > 0 && sc.kids.len() > 0 {
        let kids = match load_kids(m, &sc.kids, Ghost(d)) {
            Err(e) => return Err(DbErr::Store(e)),
            Ok(ks) => ks,
        };
        assert(names(sc.kids@) == kn);
        falls = cascaded_exec(&kids, p, Ghost(kn), Ghost(d));
    }
    assert(falls == (g.rows.len() > 0 && cascaded(d, kn, n)));
    let ghost w1 = m.work();
    if !falls {
        proof {
            lemma_no_fall(was, g);
        }
        let empty = nothing();
        assert(rows(empty@) =~= Seq::empty());
        let r = settle(m, &hd, &sc, p, &empty, gone.all(), true, Ghost(was), Ghost(base));
        if let Err(DbErr::Store(e)) = r {
            return Err(DbErr::Store(e));
        }
        m.give(gone.free());
        return r;
    }
    let ghost b0 = Work { held: (w1.held - ln) as nat, ..w1 };
    let ghost f = fall_cost(d, n, g.rows);
    let ghost tot = Cost { peak: f.peak + ln, ..f };
    let mut log: Vec<Fallen> = Vec::new();
    log.push(Fallen { name: copy_bytes(p.as_slice()), hd, sc, rows: gone });
    proof {
        assert(seen(log@) =~= seq![g]);
        assert(seq![g].drop_last() =~= Seq::empty());
        assert(sum_len(Seq::<SGone>::empty()) == 0);
        assert(sum_len(seq![g]) == ln);
        lemma_first_bill(w1, d, g);
        lemma_fall_start(was, g);
    }
    if let Err(e) = fall_all(m, &mut log, Ghost(b0), Ghost(tot), Ghost(was), Ghost(d)) {
        return Err(DbErr::Store(e));
    }
    let ghost lg = seen(log@);
    let ghost c = cut_down(d);
    let ghost back = sum_back(d, lg, lg.len() as int);
    let ok = match check_all(m, &log, Ghost(b0), Ghost(tot), Ghost(was), Ghost(d), Ghost(c), Ghost(back)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(b) => b,
    };
    proof {
        lemma_none_missed(was, d, c, lg, lg.len() as int, 0);
        assert(c == after_gone(was, lg) && were_there(was, lg)) by {
            reveal(falling);
        }
    }
    if ok {
        let_go(m, log);
        return Ok(());
    }
    if let Err(e) = put_back(m, &log, Ghost(b0), Ghost(tot), Ghost(was), Ghost(d)) {
        return Err(DbErr::Store(e));
    }
    let_go(m, log);
    Err(DbErr::Sql(SqlErr::ForeignKey))
}

} // verus!
