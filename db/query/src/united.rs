//! One SELECT or several joined by UNION, proved equal to `sub::comp_rows`. The SELECTs are run from the left; without ALL the rows
//! so far are sorted and each kept once, by the code of DISTINCT. ORDER BY and LIMIT are the end of a query over those rows.
#[cfg(verus_only)]
use crate::agg::*;
use crate::ast::*;
use crate::bind::*;
#[cfg(verus_only)]
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::entries::*;
#[cfg(verus_only)]
use crate::exec::lemma_steps_width;
#[cfg(verus_only)]
use crate::join::*;
use crate::change::DbErr;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::nest::*;
use crate::pile::*;
use crate::query::*;
#[cfg(verus_only)]
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::*;
#[cfg(verus_only)]
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

// ---- every row of a query has all its columns ----

pub open spec fn all_wide(rs: Seq<SRow>, w: nat) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == w
}

proof fn lemma_insert_row_wide(s: Seq<SRow>, r: SRow, desc: Seq<bool>, w: nat)
    requires
        all_wide(s, w),
        r.len() == w,
    ensures
        all_wide(insert_row(s, r, desc), w),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(all_wide(s.drop_last(), w)) by {
            assert forall|i: int| 0 <= i < s.drop_last().len() implies (#[trigger] s.drop_last()[i]).len() == w by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        assert(s.last() == s[s.len() - 1]);
        lemma_insert_row_wide(s.drop_last(), r, desc, w);
    }
}

proof fn lemma_sort_wide(s: Seq<SRow>, desc: Seq<bool>, w: nat)
    requires
        all_wide(s, w),
    ensures
        all_wide(sort(s, desc), w),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(all_wide(s.drop_last(), w)) by {
            assert forall|i: int| 0 <= i < s.drop_last().len() implies (#[trigger] s.drop_last()[i]).len() == w by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        assert(s.last() == s[s.len() - 1]);
        lemma_sort_wide(s.drop_last(), desc, w);
        lemma_insert_row_wide(sort(s.drop_last(), desc), s.last(), desc, w);
    }
}

proof fn lemma_agg_cols_len(key: SRow, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>)
    ensures
        agg_cols(key, rs, ng, fns) matches Ok(v) ==> v.len() == key.len() + fns.len(),
    decreases fns.len(),
{
    if fns.len() > 0 {
        lemma_agg_cols_len(key, rs, ng, fns.drop_last());
    }
}

proof fn lemma_groups_wide(acc: Seq<SRow>, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>, w: nat)
    requires
        0 <= ng <= w,
        all_wide(rs, w),
        all_wide(acc, ng as nat + fns.len()),
    ensures
        groups(acc, rs, ng, fns) matches Ok(v) ==> all_wide(v, ng as nat + fns.len()),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let key = rs[0].take(ng);
        let n = 1 + run_len(rs.skip(1), key, ng);
        lemma_run_len(rs.skip(1), key, ng);
        lemma_agg_cols_len(key, rs.take(n as int), ng, fns);
        if let Ok(r) = agg_cols(key, rs.take(n as int), ng, fns) {
            assert(all_wide(rs.skip(n as int), w)) by {
                assert forall|i: int| 0 <= i < rs.skip(n as int).len() implies (#[trigger] rs.skip(n as int)[i]).len() == w by {
                    assert(rs.skip(n as int)[i] == rs[i + n]);
                }
            }
            lemma_groups_wide(acc.push(r), rs.skip(n as int), ng, fns, w);
        }
    }
}

proof fn lemma_group_rows_wide(rs: Seq<SRow>, ng: int, fns: Seq<AggFn>, w: nat)
    requires
        0 <= ng <= w,
        all_wide(rs, w),
    ensures
        group_rows(rs, ng, fns) matches Ok(v) ==> all_wide(v, ng as nat + fns.len()),
{
    if ng == 0 {
        lemma_agg_cols_len(Seq::empty(), rs, 0, fns);
    } else {
        let d = Seq::new(ng as nat, |i: int| false);
        lemma_sort_wide(rs, d, w);
        lemma_groups_wide(Seq::empty(), sort(rs, d), ng, fns, w);
    }
}

proof fn lemma_end_wide(rs: Seq<SRow>, q: SQuery)
    requires
        all_wide(rs, first_stage(q).out.len()),
        q.desc.len() <= q.out.len(),
    ensures
        end_query(rs, q) matches Ok(v) ==> all_wide(v, (q.out.len() - q.desc.len()) as nat),
{
    hide(group_rows);
    hide(sort);
    hide(collect);
    if let Some((g, aggs)) = q.group {
        let fns = aggs.map_values(|a: SAgg| a.f);
        lemma_group_rows_wide(rs, g.len() as int, fns, first_stage(q).out.len());
        if let Ok(gs) = group_rows(rs, g.len() as int, fns) {
            assert(collect(SStage { pred: q.having, out: q.out, cap: cap_of(q) }, gs) == steps(
                SStage { pred: q.having, out: q.out, cap: cap_of(q) },
                Ok(Seq::empty()),
                gs,
            )) by {
                reveal(collect);
            }
            lemma_steps_width(SStage { pred: q.having, out: q.out, cap: cap_of(q) }, Ok(Seq::empty()), gs);
        }
    }
    if let Ok(a) = grouped(rs, q) {
        assert(all_wide(a, q.out.len()));
        lemma_group_rows_wide(a, q.out.len() as int, Seq::empty(), q.out.len());
        if let Ok(b) = unrepeated(a, q) {
            assert(all_wide(b, q.out.len()));
            lemma_sort_wide(b, q.desc, q.out.len());
            let c = cut(sort(b, q.desc), q.win);
            assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i]).len() == q.out.len() by {
                lemma_cut_from(sort(b, q.desc), q.win, i);
            }
        }
    }
}

proof fn lemma_cut_from(s: Seq<SRow>, win: SWindow, i: int)
    requires
        0 <= i < cut(s, win).len(),
    ensures
        exists|j: int| 0 <= j < s.len() && #[trigger] s[j] == cut(s, win)[i],
{
    assert(s[i + win.skip] == cut(s, win)[i]);
}

/// The first pass over any rows, and the end.
proof fn lemma_widened_wide(q: SQuery, src: Seq<SRow>)
    requires
        q.desc.len() <= q.out.len(),
    ensures
        after_widen(q, src) matches Ok(v) ==> all_wide(v, (q.out.len() - q.desc.len()) as nat),
{
    hide(end_query);
    hide(first_stage);
    lemma_steps_width(first_stage(q), Ok(Seq::empty()), src);
    if let Ok(rs) = collect(first_stage(q), src) {
        lemma_end_wide(rs, q);
    }
}

proof fn lemma_bind_order_len(o: Seq<SOrderItem>, items: Seq<SItem>, cx: Cx, l: SOutList)
    ensures
        bind_order(o, items, cx, l) matches Ok(r) ==> r.es.len() == l.es.len() + o.len() && r.tys == l.tys,
    decreases o.len(),
{
    hide(order_key);
    if o.len() > 0 {
        if let Ok(b) = order_key(o[0].e, items, cx, l.aggs) {
            lemma_bind_order_len(o.skip(1), items, cx, SOutList { es: l.es.push(b.e), aggs: b.aggs, ..l });
        }
    }
}

proof fn lemma_bind_items_len(items: Seq<SItem>, cx: Cx, l: SOutList)
    ensures
        bind_items(items, cx, l) matches Ok(r) ==> r.es.len() == l.es.len() + items.len() && r.tys.len() == l.tys.len() + items.len(),
    decreases items.len(),
{
    hide(bind);
    if items.len() > 0 {
        if let Ok(b) = bind(items[0].e, cx, l.aggs) {
            lemma_bind_items_len(
                items.skip(1),
                cx,
                SOutList { es: l.es.push(b.e), tys: l.tys.push(b.ty), names: l.names.push(item_name(items[0])), aggs: b.aggs },
            );
        }
    }
}

proof fn lemma_bound_len(q: SSelect, args: SArgs, cols: Seq<Hidden>, db: SDb)
    ensures
        bind_select(q, args, cols, db) matches Ok(b) ==> b.out.len() == b.desc.len() + b.tys.len(),
{
    hide(bind_from);
    hide(bind_cond);
    hide(bind_group);
    hide(is_grouped);
    hide(bind_order);
    hide(bind_items);
    hide(bind_limit);
    hide(order_listed);
    hide(early);
    if let Ok(f) = bind_from(q, args, db) {
        if let Ok(g) = bind_group(q.group, f.scope) {
            let cx = Cx { scope: f.scope, args, group: if is_grouped(q) { Some(g) } else { None }, cols };
            if let Ok(h) = bind_cond(q.having, cx, Seq::empty()) {
                let l0 = SOutList { es: Seq::empty(), tys: Seq::empty(), names: Seq::empty(), aggs: h.aggs };
                lemma_bind_order_len(q.order, q.items, cx, l0);
                if let Ok(l) = bind_order(q.order, q.items, cx, l0) {
                    lemma_bind_items_len(q.items, cx, l);
                }
            }
        }
    }
}

/// The rows of one SELECT.
pub proof fn lemma_select_wide(q: SSelect, u: Option<Use>, args: SArgs, db: SDb)
    ensures
        select_rows(q, u, args, db) matches Ok((b, rs)) ==> all_wide(rs, b.tys.len()),
{
    hide(bind_from);
    hide(bind_sel);
    hide(select_rows);
    hide(hidden_cols);
    hide(bind_select);
    hide(each_rows);
    hide(run_query);
    hide(first_rows);
    hide(widen);
    hide(after_widen);
    lemma_select_rows(q, u, args, db);
    if let Ok((sc, b0)) = bind_sel(q, args, db) {
        lemma_bind_sel(q, args, db);
        let f = bind_from(q, args, db)->Ok_0;
        let cols = hidden_cols(args.subs, args.params, args.outer.push(level(f.scope, nulls(f.scope.len()))), f.scope.len(), db)->Ok_0;
        lemma_bound_len(q, args, cols, db);
        let b = used_as(b0, u);
        assert(b.out.len() == b.desc.len() + b.tys.len());
        if any_waits(args.subs) {
            lemma_each_rows(b, sc, args, db);
            if let Ok(ws) = first_rows(before(b, sc.len()), db) {
                if let Ok(src) = widen(ws, args, sc, db) {
                    lemma_widened_wide(b, src);
                }
            }
        } else {
            lemma_run_wide(b, db);
        }
    }
}

proof fn lemma_run_wide(b: SQuery, db: SDb)
    requires
        b.desc.len() <= b.out.len(),
    ensures
        run_query(b, db) matches Ok(v) ==> all_wide(v, (b.out.len() - b.desc.len()) as nat),
{
    hide(source);
    hide(collect);
    hide(end_query);
    hide(first_stage);
    if let Ok(src) = source(b, db) {
        lemma_widened_wide(b, src);
    }
}

// ---- binding ----

fn sel_at(c: &Comp, i: usize) -> (r: (&Select, bool))
    requires
        i <= c.arms@.len(),
    ensures
        parts(c@)[i as int] == (SArm { q: r.0@, all: r.1 }),
{
    let ghost ps = parts(c@);
    assert(i > 0 ==> c@.arms[i - 1] == c.arms@[i - 1]@);
    let all = i == 0 || c.arms[i - 1].all;
    if i < c.arms.len() {
        assert(c@.arms[i as int] == c.arms@[i as int]@);
        (&c.arms[i].q, all)
    } else {
        (&c.q, all)
    }
}

/// The types so far with those of one SELECT more.
fn both_exec(a: &mut Vec<OTy>, b: &Vec<OTy>) -> (r: bool)
    requires
        old(a)@.len() == b@.len(),
    ensures
        r == same_tys(old(a)@, b@),
        r ==> final(a)@ == Seq::new(b@.len(), |i: int| both_ty(old(a)@[i], b@[i])),
{
    let ghost a0 = a@;
    let mut i = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
            a0 == old(a)@,
            a@.len() == b@.len(),
            a0.len() == b@.len(),
            forall|j: int| i <= j < a0.len() ==> a@[j] == a0[j],
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == both_ty(a0[j], b@[j]),
            forall|j: int| 0 <= j < i ==> (#[trigger] a0[j]) is None || b@[j] is None || a0[j] == b@[j],
        decreases b@.len() - i,
    {
        let (x, y) = (a[i], b[i]);
        let ok = match (x, y) {
            (Some(s), Some(t)) => s == t,
            _ => true,
        };
        if !ok {
            assert(!(a0[i as int] is None || b@[i as int] is None || a0[i as int] == b@[i as int]));
            return false;
        }
        if x.is_none() {
            a.set(i, y);
        }
        i += 1;
    }
    assert(a@ =~= Seq::new(b@.len(), |i: int| both_ty(a0[i], b@[i])));
    true
}

/// What an error so far means for all, and that no more is read than for all.
proof fn lemma_parts_next(ps: Seq<SArm>, i: int, args: SArgs, db: SDb)
    requires
        0 <= i < ps.len(),
    ensures
        i == 0 ==> bind_parts(ps.take(1), args, db) == match bind_sel(ps[0].q, args, db) {
            Err(e) => Err(e),
            Ok((_, b)) => Ok((b.tys, b.names)),
        },
        i > 0 ==> bind_parts(ps.take(i + 1), args, db) == match bind_parts(ps.take(i), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => match bind_sel(ps[i].q, args, db) {
                Err(e) => Err(e),
                Ok((_, b)) => if b.tys.len() != tys.len() {
                    Err(SqlErr::WrongCount)
                } else if !same_tys(tys, b.tys) {
                    Err(SqlErr::WrongType)
                } else {
                    Ok((Seq::new(tys.len(), |i: int| both_ty(tys[i], b.tys[i])), names))
                },
            },
        },
        bind_parts(ps.take(i + 1), args, db) matches Err(e) ==> bind_parts(ps, args, db) == Err::<(Seq<OTy>, Seq<Name>), SqlErr>(e),
        parts_reads(ps.take(i), args.subs) + bind_reads(ps[i].q, args.subs) == parts_reads(ps.take(i + 1), args.subs) <= parts_reads(
            ps,
            args.subs,
        ),
    decreases ps.len() - i,
{
    hide(bind_parts);
    hide(bind_sel);
    hide(bind_reads);
    hide(parts_reads);
    hide(same_tys);
    let t = ps.take(i + 1);
    assert(t.drop_last() =~= ps.take(i));
    assert(t.last() == ps[i]);
    assert(t[0] == ps[0]);
    lemma_parts_last(t, args, db);
    if i + 1 < ps.len() {
        lemma_parts_next(ps, i + 1, args, db);
    } else {
        assert(t =~= ps);
    }
}

/// `sub::bind_parts` for all of `c`.
#[verifier::spinoff_prover]
fn parts_exec<M: OrderedMap>(m: &mut Meter<M>, c: &Comp, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<OTy>, Vec<Vec<u8>>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(parts_reads(parts(c@), args@.subs)), 0, true),
        ({
            let want = bind_parts(parts(c@), args@, db);
            match r {
                Ok((tys, cols)) => same_db(*old(m), *final(m), db) && want == Ok::<(Seq<OTy>, Seq<Name>), SqlErr>((tys@, names(cols@))),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<(Seq<OTy>, Seq<Name>), SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases args.subs, 2nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_parts);
    hide(bind_sel);
    hide(bind_reads);
    hide(parts_reads);
    hide(parts);
    hide(same_tys);
    let ghost ps = parts(c@);
    let ghost av = args@;
    assert(ps.len() == c.arms@.len() + 1) by {
        reveal(parts);
    }
    proof {
        lemma_parts_next(ps, 0, av, db);
        assert(ps.take(0) =~= Seq::empty());
        assert(parts_reads(ps.take(0), av.subs) == 0) by {
            reveal(parts_reads);
        }
    }
    let (mut tys, cols) = match bind_sel_exec(m, sel_at(c, 0).0, args, Ghost(db)) {
        Ok(x) => (x.b.tys, x.b.names),
        Err(e) => return Err(e),
    };
    let mut i: usize = 0;
    while i < c.arms.len()
        invariant
            i <= c.arms@.len(),
            ps == parts(c@),
            ps.len() == c.arms@.len() + 1,
            av == args@,
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            bind_parts(ps.take(i + 1), av, db) == Ok::<(Seq<OTy>, Seq<Name>), SqlErr>((tys@, names(cols@))),
            spent(old(m).work(), m.work(), reading(parts_reads(ps.take(i + 1), av.subs)), 0, true),
        decreases c.arms@.len() - i,
    {
        i += 1;
        proof {
            lemma_parts_next(ps, i as int, av, db);
        }
        let b = match bind_sel_exec(m, sel_at(c, i).0, args, Ghost(db)) {
            Ok(x) => x.b,
            Err(e) => return Err(e),
        };
        if b.tys.len() != tys.len() {
            return Err(DbErr::Sql(SqlErr::WrongCount));
        }
        if !both_exec(&mut tys, &b.tys) {
            return Err(DbErr::Sql(SqlErr::WrongType));
        }
    }
    assert(ps.take(i + 1) =~= ps);
    Ok((tys, cols))
}

/// A query that is bound: one SELECT, or what is done with the rows of a UNION.
pub enum Whole<'a> {
    One(Ready<'a>),
    Union(Query<'a>),
}

impl<'a> Whole<'a> {
    pub open spec fn tys(&self) -> Seq<OTy> {
        match self {
            Whole::One(x) => x.b.tys@,
            Whole::Union(b) => b.tys@,
        }
    }

    pub open spec fn of(&self, c: SComp, args: SArgs, db: SDb) -> bool {
        match self {
            Whole::One(x) => c.arms.len() == 0 && x.ok(db) && bind_sel(c.q, args, db) == Ok::<(Scope, SQuery), SqlErr>((scopev(x.scope@), x.b@)),
            Whole::Union(b) => c.arms.len() > 0 && b.desc@.len() <= b.out@.len(),
        }
    }

    pub open spec fn query(&self) -> SQuery {
        match self {
            Whole::One(x) => x.b@,
            Whole::Union(b) => b@,
        }
    }

    pub fn tys_exec(&self) -> (r: &Vec<OTy>)
        ensures
            r@ == self.tys(),
            r@ == self.query().tys,
    {
        match self {
            Whole::One(x) => &x.b.tys,
            Whole::Union(b) => &b.tys,
        }
    }
}

/// `sub::bind_comp`
#[verifier::spinoff_prover]
pub fn bind_comp_exec<'a, M: OrderedMap>(m: &mut Meter<M>, c: &Comp, args: Args<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<Whole<'a>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(comp_reads(c@, args@.subs)), 0, true),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(c@, args@, db) && bind_comp(c@, args@, db) == Ok::<SQuery, SqlErr>(x.query()),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && bind_comp(c@, args@, db) == Err::<SQuery, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 3nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_comp);
    hide(bind_parts);
    hide(bind_sel);
    hide(bind_reads);
    hide(comp_reads);
    hide(parts_reads);
    hide(bind_ending);
    hide(parts);
    if c.arms.len() == 0 {
        proof {
            lemma_one_comp(c@, None, args@, db);
        }
        match bind_sel_exec(m, &c.q, args, Ghost(db)) {
            Ok(x) => Ok(Whole::One(x)),
            Err(e) => Err(e),
        }
    } else {
        proof {
            lemma_union(c@, None, args@, db);
        }
        let (tys, cols) = match parts_exec(m, c, args, Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        match bind_ending_exec(&c.order, &c.limit, tys, cols, args) {
            Ok(b) => Ok(Whole::Union(b)),
            Err(e) => Err(DbErr::Sql(e)),
        }
    }
}

// ---- running ----

proof fn lemma_united_next(ps: Seq<SArm>, i: int, args: SArgs, db: SDb)
    requires
        0 <= i < ps.len(),
    ensures
        ({
            let c = united_cost(ps.take(i), args, db);
            let r = select_rows(ps[i].q, None, args, db);
            united(ps.take(i), args, db) matches Ok(a) ==> {
                &&& united(ps.take(i + 1), args, db) == match r {
                    Err(e) => Err(e),
                    Ok((b, rs)) => union_with(a, rs, ps[i].all, b.tys.len()),
                }
                &&& united_cost(ps.take(i + 1), args, db) == part_cost(c, select_cost(ps[i].q, None, args, db), a.len(), r, ps[i].all)
            }
        }),
        united(ps.take(i + 1), args, db) matches Err(e) ==> united(ps, args, db) == Err::<Seq<SRow>, SqlErr>(e) && united_cost(ps, args, db)
            == united_cost(ps.take(i + 1), args, db),
    decreases ps.len() - i,
{
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(union_with);
    hide(part_cost);
    let t = ps.take(i + 1);
    assert(t.drop_last() =~= ps.take(i));
    assert(t.last() == ps[i]);
    lemma_united_last(t, args, db);
    if i + 1 < ps.len() {
        let v = ps.take(i + 2);
        assert(v.drop_last() =~= t);
        lemma_united_last(v, args, db);
        lemma_united_next(ps, i + 1, args, db);
    } else {
        assert(t =~= ps);
    }
}

/// `sem::union_with`. Both lists go.
#[verifier::spinoff_prover]
fn with_exec<M: OrderedMap>(m: &mut Meter<M>, a: Pile<Row>, b: Pile<Row>, all: bool, w: usize) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        all_wide(rows(a@), w as nat) || all || w == 0,
        all_wide(rows(b@), w as nat),
        old(m).work().held >= a@.len() + b@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1, k) = (old(m).work(), final(m).work(), a@.len() + b@.len());
            &&& w1.reads == w0.reads
            &&& w1.writes == w0.writes
            &&& w0.cmps <= w1.cmps <= w0.cmps + if all || w == 0 { 0 } else { group_cost(k, w as int) }
            &&& w1.held == w0.held - k + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, w0.held + if all || w == 0 { 0 } else { k })
        }),
        match r {
            Ok(v) => union_with(rows(a@), rows(b@), all, w as nat) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && (all_wide(rows(a@), w as nat)
                ==> all_wide(rows(v@), w as nat)) && v@.len() <= a@.len() + b@.len(),
            Err(e) => union_with(rows(a@), rows(b@), all, w as nat) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(group_rows);
    hide(group_cost);
    let ghost (x, y) = (rows(a@), rows(b@));
    let mut a = a;
    a.append(b);
    assert(rows(a@) =~= x + y);
    if all || w == 0 {
        return Ok(a);
    }
    let ghost k = a@.len();
    assert forall|i: int| 0 <= i < a@.len() implies (#[trigger] a@[i])@.len() == w by {
        assert(rows(a@)[i] == vals(a@[i]@));
        if i < x.len() {
            assert(x[i].len() == w);
        } else {
            assert(y[i - x.len()].len() == w);
        }
    }
    let mut c = Tally::new();
    let Tracked(mut places) = m.take(Ghost(k));
    let r = distinct_exec(&mut c, a, true, w, Tracked(&mut places));
    m.compared(Ghost(c.n()));
    m.give(Tracked(places));
    proof {
        if r is Ok {
            let v = r->Ok_0;
            assert forall|i: int| 0 <= i < rows(v@).len() implies (#[trigger] rows(v@)[i]).len() == w by {
                assert(v@[i]@.len() == w);
            }
        }
    }
    r
}

proof fn lemma_part_spent(w0: Work, w1: Work, w2: Work, c: Cost, d: Cost, n: nat, r: Res<(SQuery, Seq<SRow>)>, all: bool)
    requires
        spent(w0, w1, c, n, true),
        spent(w1, w2, d, rows_given(r), true),
    ensures
        ({
            let e = part_cost(c, d, n, r, all);
            &&& w2.held == w0.held + n + rows_given(r)
            &&& w0.reads <= w2.reads <= w0.reads + e.reads
            &&& w0.writes <= w2.writes <= w0.writes + e.writes
            &&& w0.cmps <= w2.cmps <= w0.cmps + c.cmps + d.cmps
            &&& w0.peak <= w2.peak <= most(w0.peak, w0.held + e.peak)
            &&& r is Err ==> spent(w0, Work { held: w0.held, ..w2 }, e, 0, true)
        }),
{
    hide(group_cost);
}

/// All SELECTs of a UNION have as many columns.
#[verifier::spinoff_prover]
proof fn lemma_last_width(ps: Seq<SArm>, args: SArgs, db: SDb)
    requires
        ps.len() > 0,
        bind_parts(ps, args, db) is Ok,
    ensures
        bind_sel(ps.last().q, args, db) matches Ok((_, b)) && b.tys.len() == (bind_parts(ps, args, db)->Ok_0).0.len(),
        ps.len() > 1 ==> bind_parts(ps.drop_last(), args, db) is Ok && (bind_parts(ps.drop_last(), args, db)->Ok_0).0.len() == (
        bind_parts(ps, args, db)->Ok_0).0.len(),
{
    hide(bind_parts);
    hide(bind_sel);
    hide(same_tys);
    hide(parts_reads);
    lemma_parts_last(ps, args, db);
}

#[verifier::spinoff_prover]
proof fn lemma_given_width(q: SSelect, args: SArgs, db: SDb)
    requires
        bind_sel(q, args, db) is Ok,
    ensures
        select_rows(q, None, args, db) matches Ok((b, rs)) ==> b.tys.len() == (bind_sel(q, args, db)->Ok_0).1.tys.len(),
{
    hide(bind_sel);
    hide(select_rows);
    hide(select_cost);
    hide(each_rows);
    hide(each_cost);
    hide(run_query);
    hide(query_cost);
    lemma_select_rows(q, None, args, db);
}

proof fn lemma_same_width(ps: Seq<SArm>, i: int, args: SArgs, db: SDb)
    requires
        0 <= i < ps.len(),
        bind_parts(ps, args, db) is Ok,
    ensures
        select_rows(ps[i].q, None, args, db) matches Ok((b, rs)) ==> b.tys.len() == (bind_parts(ps, args, db)->Ok_0).0.len() && all_wide(
            rs,
            b.tys.len(),
        ),
    decreases ps.len(),
{
    hide(bind_parts);
    hide(bind_sel);
    hide(select_rows);
    lemma_last_width(ps, args, db);
    if i < ps.len() - 1 {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_same_width(ps.drop_last(), i, args, db);
    } else {
        lemma_given_width(ps[i].q, args, db);
        lemma_select_wide(ps[i].q, None, args, db);
    }
}

proof fn lemma_united_none(args: SArgs, db: SDb)
    ensures
        united(Seq::empty(), args, db) == Ok::<Seq<SRow>, SqlErr>(Seq::empty()),
        united_cost(Seq::empty(), args, db) == free_of_charge(),
{
}

/// The cost of the SELECTs up to some is no more than that of all.
proof fn lemma_united_cost_up(ps: Seq<SArm>, i: int, args: SArgs, db: SDb)
    requires
        0 <= i <= ps.len(),
    ensures
        no_more(united_cost(ps.take(i), args, db), united_cost(ps, args, db)),
    decreases ps.len() - i,
{
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(union_with);
    hide(group_cost);
    if i < ps.len() {
        let t = ps.take(i + 1);
        assert(t.drop_last() =~= ps.take(i));
        lemma_united_last(t, args, db);
        lemma_united_cost_up(ps, i + 1, args, db);
    } else {
        assert(ps.take(i) =~= ps);
    }
}

/// The store failed while the `i`-th SELECT was run.
proof fn lemma_part_broken(w0: Work, w1: Work, w2: Work, ps: Seq<SArm>, i: int, args: SArgs, db: SDb)
    requires
        0 <= i < ps.len(),
        united(ps.take(i), args, db) is Ok,
        spent(w0, w1, united_cost(ps.take(i), args, db), (united(ps.take(i), args, db)->Ok_0).len(), true),
        spent(w1, w2, select_cost(ps[i].q, None, args, db), 0, false),
    ensures
        spent(w0, w2, united_cost(ps, args, db), 0, false),
{
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(union_with);
    hide(group_cost);
    lemma_united_next(ps, i, args, db);
    lemma_united_cost_up(ps, i + 1, args, db);
}

/// After `with_exec`.
proof fn lemma_with_spent(w0: Work, w1: Work, w2: Work, w3: Work, c: Cost, d: Cost, n: nat, r: Res<(SQuery, Seq<SRow>)>, all: bool, kept: nat)
    requires
        spent(w0, w1, c, n, true),
        spent(w1, w2, d, rows_given(r), true),
        r is Ok,
        ({
            let k = n + rows_given(r);
            let w = (r->Ok_0).0.tys.len();
            &&& w3.reads == w2.reads
            &&& w3.writes == w2.writes
            &&& w2.cmps <= w3.cmps <= w2.cmps + if all || w == 0 { 0 } else { group_cost(k, w as int) }
            &&& w3.held == w2.held - k + kept
            &&& w2.peak <= w3.peak <= most(w2.peak, w2.held + if all || w == 0 { 0 } else { k })
        }),
    ensures
        spent(w0, w3, part_cost(c, d, n, r, all), kept, true),
{
    hide(group_cost);
}

/// The first `i` SELECTs have been run since `w0`, and gave `out`.
spec fn so_far(ps: Seq<SArm>, i: int, args: SArgs, db: SDb, w0: Work, w1: Work, out: Seq<Row>) -> bool {
    &&& bind_parts(ps, args, db) is Ok
    &&& all_wide(rows(out), (bind_parts(ps, args, db)->Ok_0).0.len())
    &&& united(ps.take(i), args, db) == Ok::<Seq<SRow>, SqlErr>(rows(out))
    &&& spent(w0, w1, united_cost(ps.take(i), args, db), out.len(), true)
}

proof fn lemma_so_far_starts(ps: Seq<SArm>, args: SArgs, db: SDb, w0: Work, out: Seq<Row>)
    requires
        bind_parts(ps, args, db) is Ok,
        out.len() == 0,
    ensures
        so_far(ps, 0, args, db, w0, w0, out),
{
    hide(bind_parts);
    hide(united);
    hide(united_cost);
    assert(ps.take(0) =~= Seq::empty());
    assert(rows(out) =~= Seq::empty());
    lemma_united_none(args, db);
}

proof fn lemma_so_far_ends(ps: Seq<SArm>, args: SArgs, db: SDb, w0: Work, w1: Work, out: Seq<Row>)
    requires
        so_far(ps, ps.len() as int, args, db, w0, w1, out),
    ensures
        united(ps, args, db) == Ok::<Seq<SRow>, SqlErr>(rows(out)),
        spent(w0, w1, united_cost(ps, args, db), out.len(), true),
{
    hide(bind_parts);
    hide(united);
    hide(united_cost);
    assert(ps.take(ps.len() as int) =~= ps);
}

/// The `i`-th SELECT of `c`, after the rows `out` of those before. `w0`: the work before the first.
#[verifier::spinoff_prover]
fn part_exec<M: OrderedMap>(m: &mut Meter<M>, c: &Comp, i: usize, out: Pile<Row>, args: Args, Ghost(w0): Ghost<Work>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Pile<Row>,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        i <= c.arms@.len(),
        so_far(parts(c@), i as int, args@, db, w0, old(m).work(), out@),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && so_far(parts(c@), i + 1, args@, db, w0, final(m).work(), v@),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && united(parts(c@), args@, db) == Err::<Seq<SRow>, SqlErr>(e) && spent(
                w0,
                final(m).work(),
                united_cost(parts(c@), args@, db),
                0,
                true,
            ),
            Err(DbErr::Store(_)) => broken(*final(m)) && spent(w0, final(m).work(), united_cost(parts(c@), args@, db), 0, false),
        },
    decreases args.subs, 3nat, 1nat,
{
    hide(stores);
    hide(db_wf);
    hide(parts);
    hide(bind_parts);
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(part_cost);
    hide(union_with);
    let ghost ps = parts(c@);
    let ghost av = args@;
    assert(ps.len() == c.arms@.len() + 1) by {
        reveal(parts);
    }
    let ghost c0 = united_cost(ps.take(i as int), av, db);
    let ghost d = select_cost(ps[i as int].q, None, av, db);
    let ghost r = select_rows(ps[i as int].q, None, av, db);
    let ghost n = out@.len();
    let ghost w1 = m.work();
    proof {
        lemma_united_next(ps, i as int, av, db);
        lemma_same_width(ps, i as int, av, db);
        assert(rows(out@).len() == n);
    }
    let (q, all) = sel_at(c, i);
    let g = match rows_exec(m, q, None, args, Ghost(db)) {
        Ok(x) => x,
        Err(DbErr::Sql(e)) => {
            proof {
                lemma_part_spent(w0, w1, m.work(), c0, d, n, r, all);
            }
            m.give(out.free());
            return Err(DbErr::Sql(e));
        },
        Err(e) => {
            proof {
                lemma_part_broken(w0, w1, m.work(), ps, i as int, av, db);
            }
            return Err(e);
        },
    };
    let ghost w2 = m.work();
    assert(rows(g.rows@).len() == g.rows@.len());
    proof {
        lemma_part_spent(w0, w1, w2, c0, d, n, r, all);
    }
    let out = match with_exec(m, out, g.rows, all, g.width) {
        Ok(x) => x,
        Err(e) => {
            proof {
                lemma_with_spent(w0, w1, w2, m.work(), c0, d, n, r, all, 0);
            }
            return Err(DbErr::Sql(e));
        },
    };
    proof {
        lemma_with_spent(w0, w1, w2, m.work(), c0, d, n, r, all, out@.len());
    }
    Ok(out)
}

/// `sub::united` for the SELECTs of `c`.
#[verifier::spinoff_prover]
fn united_exec<M: OrderedMap>(m: &mut Meter<M>, c: &Comp, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        bind_parts(parts(c@), args@, db) is Ok,
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            united_cost(parts(c@), args@, db),
            if r is Ok { r->Ok_0@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        ({
            let want = united(parts(c@), args@, db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<Seq<SRow>, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases args.subs, 4nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(parts);
    hide(so_far);
    hide(bind_parts);
    hide(united);
    hide(united_cost);
    let ghost w0 = m.work();
    assert(parts(c@).len() == c.arms@.len() + 1) by {
        reveal(parts);
    }
    let mut out: Pile<Row> = Pile::new();
    let mut i: usize = 0;
    proof {
        lemma_so_far_starts(parts(c@), args@, db, w0, out@);
    }
    loop
        invariant
            i <= c.arms@.len(),
            w0 == old(m).work(),
            parts(c@).len() == c.arms@.len() + 1,
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            so_far(parts(c@), i as int, args@, db, w0, m.work(), out@),
        decreases c.arms@.len() - i,
    {
        out = match part_exec(m, c, i, out, args, Ghost(w0), Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        if i == c.arms.len() {
            proof {
                lemma_so_far_ends(parts(c@), args@, db, w0, m.work(), out@);
            }
            return Ok(out);
        }
        i += 1;
    }
}

/// The work of the end of a UNION, of which the rows `src` go and `kept` come.
spec fn ended(b: SQuery, src: Seq<SRow>, w1: Work, w2: Work, kept: nat) -> bool {
    let n = acc_len(collect(first_stage(b), src));
    &&& w2.reads == w1.reads
    &&& w2.writes == w1.writes
    &&& w1.cmps <= w2.cmps <= w1.cmps + end_cmps(b, n)
    &&& w2.held == w1.held - src.len() + kept
    &&& w1.peak <= w2.peak <= most(w1.peak, w1.held + src.len() + end_peak(b, n))
}

/// The end of a UNION, after its rows, which cost `c`.
proof fn lemma_ending_spent(w0: Work, w1: Work, w2: Work, b: SQuery, src: Acc, c: Cost, kept: nat, ok: bool)
    requires
        spent(w0, w1, c, acc_len(src), ok),
        src is Err ==> w2 == w1 && kept == 0,
        !ok ==> w2 == w1,
        ok ==> (src matches Ok(src) ==> ended(b, src, w1, w2, kept)),
    ensures
        spent(w0, w2, ending_cost(b, src, c), kept, ok),
{
    hide(end_cmps);
    hide(end_peak);
    hide(collect);
    hide(first_stage);
}

/// The rows of a UNION, `src`, which go, as a query over them ends.
#[verifier::spinoff_prover]
fn ending_exec<M: OrderedMap>(m: &mut Meter<M>, b: Query, src: Pile<Row>) -> (r: Result<Given, SqlErr>)
    requires
        b.desc@.len() <= b.out@.len(),
        old(m).work().held >= src@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ended(b@, rows(src@), old(m).work(), final(m).work(), if r is Ok { r->Ok_0.rows@.len() } else { 0 }),
        match r {
            Ok(x) => after_widen(b@, rows(src@)) matches Ok(rs) && x.of(Ok((b@, rs))),
            Err(e) => after_widen(b@, rows(src@)) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(after_widen);
    hide(end_cmps);
    hide(end_peak);
    hide(collect);
    hide(first_stage);
    let ghost sq = b@;
    let width = b.tys.len();
    let ty = if b.tys.len() > 0 {
        b.tys[0]
    } else {
        None
    };
    assert(rows(src@).len() == src@.len());
    let (begin, end, cols) = stages(b);
    match widened_exec(m, src, &begin.first, end, Ghost(sq)) {
        Ok(rows) => Ok(Given { cols, width, ty, rows }),
        Err(e) => Err(e),
    }
}

/// `sub::used_as`
fn used_exec<'a>(b: Query<'a>, u: Option<Use>) -> (r: Query<'a>)
    ensures
        r@ == used_as(b@, u),
        r.desc == b.desc,
        r.out == b.out,
{
    let win = match u {
        Some(u) => limited_exec(b.win, u),
        None => b.win,
    };
    Query { win, ..b }
}

/// All the work for a UNION: `w1` when it was bound, `w2` after its SELECTs.
#[verifier::spinoff_prover]
proof fn lemma_union_spent(c: SComp, u: Option<Use>, args: SArgs, db: SDb, b: SQuery, w0: Work, w1: Work, w2: Work, w3: Work, kept: nat, ok: bool)
    requires
        c.arms.len() > 0,
        bind_comp(c, args, db) == Ok::<SQuery, SqlErr>(b),
        spent(w0, w1, reading(comp_reads(c, args.subs)), 0, true),
        spent(w1, w2, united_cost(parts(c), args, db), acc_len(united(parts(c), args, db)), ok),
        united(parts(c), args, db) is Err ==> w3 == w2 && kept == 0,
        !ok ==> w3 == w2,
        ok ==> (united(parts(c), args, db) matches Ok(src) ==> ended(used_as(b, u), src, w2, w3, kept)),
    ensures
        spent(w0, w3, comp_cost(c, u, args, db), kept, ok),
{
    hide(after);
    hide(after_widen);
    hide(bind_comp);
    hide(comp_cost);
    hide(comp_reads);
    hide(comp_rows);
    hide(ended);
    hide(ending_cost);
    hide(parts);
    hide(united);
    hide(united_cost);
    hide(used_as);
    lemma_union_cost(c, u, args, db);
    let (r, d) = (united(parts(c), args, db), united_cost(parts(c), args, db));
    lemma_ending_spent(w1, w2, w3, used_as(b, u), r, d, kept, ok);
    lemma_after(w0, w1, w3, comp_reads(c, args.subs), ending_cost(used_as(b, u), r, d), kept, ok);
}

proof fn lemma_union_bound(c: SComp, args: SArgs, db: SDb)
    requires
        c.arms.len() > 0,
        bind_comp(c, args, db) is Ok,
    ensures
        bind_parts(parts(c), args, db) is Ok,
{
    hide(bind_parts);
    hide(bind_comp);
    hide(bind_ending);
    hide(parts);
    hide(comp_reads);
    hide(parts_reads);
    lemma_union_bind(c, args, db);
}

/// The rest of `comp_rows_exec`, after binding, for a UNION.
#[verifier::spinoff_prover]
fn union_exec<M: OrderedMap>(m: &mut Meter<M>, b: Query, c: &Comp, u: Option<Use>, args: Args, Ghost(w0): Ghost<Work>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Given, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        c.arms@.len() > 0,
        b.desc@.len() <= b.out@.len(),
        bind_comp(c@, args@, db) == Ok::<SQuery, SqlErr>(b@),
        spent(w0, old(m).work(), reading(comp_reads(c@, args@.subs)), 0, true),
    ensures
        final(m).base() == old(m).base(),
        spent(
            w0,
            final(m).work(),
            comp_cost(c@, u, args@, db),
            if r is Ok { r->Ok_0.rows@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(comp_rows(c@, u, args@, db)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && comp_rows(c@, u, args@, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 4nat, 1nat,
{
    hide(stores);
    hide(db_wf);
    hide(parts);
    hide(bind_parts);
    hide(bind_comp);
    hide(comp_reads);
    hide(comp_rows);
    hide(comp_cost);
    hide(united);
    hide(united_cost);
    hide(after_widen);
    hide(ended);
    hide(used_as);
    let ghost w1 = m.work();
    let ghost b0 = b@;
    proof {
        lemma_union_rows(c@, u, args@, db);
        lemma_union_bound(c@, args@, db);
    }
    let b = used_exec(b, u);
    let src = match united_exec(m, c, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => {
            proof {
                lemma_union_spent(c@, u, args@, db, b0, w0, w1, m.work(), m.work(), 0, !(e is Store));
            }
            return Err(e);
        },
    };
    let ghost w2 = m.work();
    assert(rows(src@).len() == src@.len());
    let r = ending_exec(m, b, src);
    proof {
        lemma_union_spent(c@, u, args@, db, b0, w0, w1, w2, m.work(), if r is Ok { r->Ok_0.rows@.len() } else { 0 }, true);
    }
    match r {
        Ok(x) => Ok(x),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

/// The rest of `comp_rows_exec`, after binding.
#[verifier::spinoff_prover]
pub fn bound_comp_exec<M: OrderedMap>(m: &mut Meter<M>, x: Whole, c: &Comp, u: Option<Use>, args: Args, Ghost(w0): Ghost<Work>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Given, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        x.of(c@, args@, db),
        bind_comp(c@, args@, db) == Ok::<SQuery, SqlErr>(x.query()),
        spent(w0, old(m).work(), reading(comp_reads(c@, args@.subs)), 0, true),
    ensures
        final(m).base() == old(m).base(),
        spent(
            w0,
            final(m).work(),
            comp_cost(c@, u, args@, db),
            if r is Ok { r->Ok_0.rows@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(comp_rows(c@, u, args@, db)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && comp_rows(c@, u, args@, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 5nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_comp);
    hide(bind_sel);
    hide(comp_reads);
    hide(comp_rows);
    hide(comp_cost);
    hide(select_rows);
    hide(select_cost);
    match x {
        Whole::One(x) => {
            proof {
                lemma_one_comp(c@, u, args@, db);
            }
            bound_exec(m, x, u, args, Ghost(c@.q), Ghost(w0), Ghost(db))
        },
        Whole::Union(b) => union_exec(m, b, c, u, args, Ghost(w0), Ghost(db)),
    }
}

/// When it does not bind, nothing is run.
pub proof fn lemma_comp(c: SComp, u: Option<Use>, args: SArgs, db: SDb)
    ensures
        bind_comp(c, args, db) matches Err(e) ==> comp_rows(c, u, args, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e) && comp_cost(
            c,
            u,
            args,
            db,
        ) == after(comp_reads(c, args.subs), free_of_charge()),
        comp_cost(c, u, args, db).reads >= comp_reads(c, args.subs),
{
    hide(bind_sel);
    hide(bind_comp);
    hide(comp_reads);
    hide(comp_rows);
    hide(comp_cost);
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(ending_cost);
    if c.arms.len() == 0 {
        lemma_one_comp(c, u, args, db);
        lemma_select_rows(c.q, u, args, db);
    } else {
        lemma_union(c, u, args, db);
    }
}

/// `sub::comp_rows`
#[verifier::spinoff_prover]
pub fn comp_rows_exec<M: OrderedMap>(m: &mut Meter<M>, c: &Comp, u: Option<Use>, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Given, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            comp_cost(c@, u, args@, db),
            if r is Ok { r->Ok_0.rows@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(comp_rows(c@, u, args@, db)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && comp_rows(c@, u, args@, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 6nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_comp);
    hide(bind_sel);
    hide(comp_reads);
    hide(comp_rows);
    hide(comp_cost);
    hide(united);
    hide(united_cost);
    hide(select_rows);
    hide(select_cost);
    hide(ending_cost);
    let ghost w0 = m.work();
    proof {
        lemma_comp(c@, u, args@, db);
    }
    let x = match bind_comp_exec(m, c, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    bound_comp_exec(m, x, c, u, args, Ghost(w0), Ghost(db))
}
}
