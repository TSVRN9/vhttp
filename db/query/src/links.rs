//! Foreign keys: how a schema's row has them, how CREATE TABLE makes them, and what a statement does to find out that every row still has its
//! parents (`sem::refs_ok`).
use crate::ast::*;
use crate::checks::{int_at, push_val_of};
use crate::dml::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::reshape::less_col_exec;
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::syn::lemma_assoc;
use crate::val::*;
use vstd::prelude::*;

verus! {

// ==== the schema's row ====

pub proof fn lemma_links_first(s: Seq<SLink>)
    ensures
        s.len() == 0 ==> links_row(s).len() == 0,
        s.len() > 0 ==> links_row(s) == link_row(s[0]) + links_row(s.skip(1)) && links_row(s).len() > 0 && links_row(s)[0] == Val::<
            Seq<u8>,
        >::Bool(false),
{
}

pub proof fn lemma_kids_first(s: Seq<Name>)
    ensures
        s.len() == 0 ==> kids_row(s).len() == 0,
        s.len() > 0 ==> kids_row(s) == seq![Val::<Seq<u8>>::Null, Val::Text(s[0])] + kids_row(s.skip(1)) && kids_row(s).len() > 0 && kids_row(s)[0]
            == Val::<Seq<u8>>::Null,
{
}

fn push_link(v: &mut Vec<Value>, x: &Link)
    requires
        x.cols@.len() <= MAX_COLS,
    ensures
        vals(final(v)@) == vals(old(v)@) + link_row(x@),
{
    let ghost o = vals(v@);
    let ghost w = link_row(x@);
    push_val_of(v, Val::Bool(false));
    push_val_of(v, Val::Text(copy_bytes(x.table.as_slice())));
    push_val_of(v, Val::Int(x.cols.len() as i64));
    let mut i = 0;
    assert(vals(v@) =~= o + w.take(3));
    while i < x.cols.len()
        invariant
            i <= x.cols@.len(),
            w == link_row(x@),
            w.len() == 3 + x.cols@.len() + act_row(x.act).len(),
            vals(v@) == o + w.take(3 + i),
        decreases x.cols@.len() - i,
    {
        push_val_of(v, Val::Int(x.cols[i] as i64));
        assert(w[3 + i] == Val::<Seq<u8>>::Int(x.cols@[i as int] as i64));
        assert(vals(v@) =~= o + w.take(4 + i));
        i += 1;
    }
    let ghost a = act_row(x.act);
    let ghost q = 3 + i as int;
    assert(w =~= w.take(q) + a);
    match x.act {
        FkAct::Keep => {},
        FkAct::Cascade => push_val_of(v, Val::Int(1)),
        FkAct::SetNull => push_val_of(v, Val::Int(2)),
    }
    assert(vals(v@) =~= o + w);
}

pub fn push_links(v: &mut Vec<Value>, ls: &Vec<Link>)
    requires
        forall|i: int| 0 <= i < ls@.len() ==> (#[trigger] linksv(ls@)[i]).cols.len() <= MAX_COLS,
    ensures
        vals(final(v)@) == vals(old(v)@) + links_row(linksv(ls@)),
{
    hide(link_row);
    let ghost o = vals(v@);
    let ghost w = linksv(ls@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < ls.len()
        invariant
            i <= ls@.len(),
            w == linksv(ls@),
            forall|i: int| 0 <= i < w.len() ==> (#[trigger] w[i]).cols.len() <= MAX_COLS,
            vals(v@) + links_row(w.skip(i as int)) == o + links_row(w),
        decreases ls@.len() - i,
    {
        let ghost p = vals(v@);
        let ghost s = w.skip(i as int);
        proof {
            assert(s[0] == ls@[i as int]@ && w[i as int] == ls@[i as int]@);
            assert(s.skip(1) =~= w.skip(i + 1));
            lemma_links_first(s);
        }
        push_link(v, &ls[i]);
        assert(vals(v@) + links_row(w.skip(i + 1)) =~= p + links_row(s));
        i += 1;
    }
    assert(vals(v@) + links_row(w.skip(i as int)) =~= vals(v@));
}

pub fn push_kids(v: &mut Vec<Value>, ks: &Vec<Vec<u8>>)
    ensures
        vals(final(v)@) == vals(old(v)@) + kids_row(names(ks@)),
{
    let ghost o = vals(v@);
    let ghost w = names(ks@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < ks.len()
        invariant
            i <= ks@.len(),
            w == names(ks@),
            vals(v@) + kids_row(w.skip(i as int)) == o + kids_row(w),
        decreases ks@.len() - i,
    {
        let ghost p = vals(v@);
        let ghost s = w.skip(i as int);
        proof {
            assert(s[0] == ks@[i as int]@);
            assert(s.skip(1) =~= w.skip(i + 1));
        }
        push_val_of(v, Val::Null);
        push_val_of(v, Val::Text(copy_bytes(ks[i].as_slice())));
        assert(vals(v@) + kids_row(w.skip(i + 1)) =~= p + kids_row(s));
        i += 1;
    }
    assert(vals(v@) + kids_row(w.skip(i as int)) =~= vals(v@));
}

/// The name at `p`.
fn text_at(v: &Vec<Value>, p: usize, Ghost(n): Ghost<Name>, Ghost(z): Ghost<SRow>) -> (r: Vec<u8>)
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == seq![Val::<Seq<u8>>::Text(n)] + z,
    ensures
        r@ == n,
        p < v@.len(),
        vals(v@).skip(p + 1) == z,
{
    let ghost s = vals(v@).skip(p as int);
    assert(s.len() > 0 && s[0] == Val::<Seq<u8>>::Text(n));
    assert(s[0] == v@[p as int]@);
    assert(vals(v@).skip(p + 1) =~= s.skip(1));
    assert(s.skip(1) =~= z);
    match &v[p] {
        Val::Text(t) => copy_bytes(t.as_slice()),
        _ => Vec::new(),
    }
}

fn decode_act(v: &Vec<Value>, p: usize, Ghost(a): Ghost<FkAct>, Ghost(z): Ghost<SRow>) -> (r: (FkAct, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == act_row(a) + z,
        z.len() > 0 ==> !(z[0] is Int),
    ensures
        r.0 == a,
        p <= r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
{
    let ghost s = vals(v@).skip(p as int);
    if p < v.len() {
        assert(s[0] == v@[p as int]@);
        if let Val::Int(n) = &v[p] {
            assert(a !is Keep) by {
                if a is Keep {
                    assert(s =~= z);
                }
            }
            assert(s[0] == act_row(a)[0]);
            assert(vals(v@).skip(p + 1) =~= s.skip(1));
            assert(s.skip(1) =~= z);
            return (if *n == 1 { FkAct::Cascade } else { FkAct::SetNull }, p + 1);
        }
    }
    assert(a is Keep) by {
        if a !is Keep {
            assert(s[0] == act_row(a)[0]);
        }
    }
    assert(s =~= z);
    (FkAct::Keep, p)
}

fn decode_link(v: &Vec<Value>, p: usize, Ghost(x): Ghost<SLink>, Ghost(z): Ghost<SRow>) -> (r: (Link, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == link_row(x) + z,
        x.cols.len() <= MAX_COLS,
        forall|k: int| 0 <= k < x.cols.len() ==> #[trigger] x.cols[k] < MAX_COLS,
        z.len() > 0 ==> !(z[0] is Int),
    ensures
        r.0@ == x,
        p < r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
{
    let ghost w = vals(v@);
    let ghost y = z;
    let ghost z = act_row(x.act) + y;
    let ghost cs = x.cols.map_values(|c: usize| Val::<Seq<u8>>::Int(c as i64));
    let ghost n = Val::<Seq<u8>>::Int(x.cols.len() as i64);
    let _len = v.len();
    assert(w.skip(p as int).len() == link_row(x).len() + y.len());
    assert(w.skip(p + 1) =~= w.skip(p as int).skip(1));
    assert(w.skip(p + 1) =~= seq![Val::<Seq<u8>>::Text(x.table)] + (seq![n] + (cs + z)));
    let table = text_at(v, p + 1, Ghost(x.table), Ghost(seq![n] + (cs + z)));
    let n = int_at(v, p + 2, Ghost(x.cols.len() as i64), Ghost(cs + z)) as usize;
    let mut cols: Vec<usize> = Vec::new();
    let mut q = p + 3;
    assert(cs.skip(0) =~= cs);
    while cols.len() < n
        invariant
            n == x.cols.len(),
            cs == x.cols.map_values(|c: usize| Val::<Seq<u8>>::Int(c as i64)),
            forall|k: int| 0 <= k < x.cols.len() ==> #[trigger] x.cols[k] < MAX_COLS,
            cols@.len() <= n,
            p < q <= v@.len() <= usize::MAX,
            forall|k: int| 0 <= k < cols@.len() ==> cols@[k] == x.cols[k],
            vals(v@).skip(q as int) == cs.skip(cols@.len() as int) + z,
        decreases n - cols@.len(),
    {
        let ghost k = cols@.len() as int;
        assert(cs.skip(k) + z =~= seq![Val::<Seq<u8>>::Int(x.cols[k] as i64)] + (cs.skip(k + 1) + z));
        assert(x.cols[k] < MAX_COLS);
        let c = int_at(v, q, Ghost(x.cols[k] as i64), Ghost(cs.skip(k + 1) + z));
        cols.push(c as usize);
        q += 1;
    }
    assert(cols@ =~= x.cols);
    assert(cs.skip(n as int) + z =~= z);
    let (act, q) = decode_act(v, q, Ghost(x.act), Ghost(y));
    (Link { table, cols, act }, q)
}

/// The foreign keys, from the value `p` on.
pub fn decode_links(v: &Vec<Value>, p: usize, Ghost(ls): Ghost<Seq<SLink>>, Ghost(n): Ghost<nat>, Ghost(z): Ghost<SRow>) -> (r: (Vec<Link>, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == links_row(ls) + z,
        z.len() > 0 ==> z[0] is Null,
        links_wf(ls, n),
        n <= MAX_COLS,
    ensures
        linksv(r.0@) == ls,
        r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
{
    hide(links_row);
    hide(link_row);
    let ghost w = vals(v@);
    let mut out: Vec<Link> = Vec::new();
    let mut p = p;
    assert(ls.skip(0) =~= ls);
    while p < v.len() && matches!(&v[p], Val::Bool(_))
        invariant
            z.len() > 0 ==> z[0] is Null,
            p <= v@.len(),
            w == vals(v@),
            links_wf(ls, n),
            n <= MAX_COLS,
            out@.len() <= ls.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i]@ == ls[i],
            w.skip(p as int) == links_row(ls.skip(out@.len() as int)) + z,
        decreases v@.len() - p,
    {
        let ghost s = ls.skip(out@.len() as int);
        let ghost t = w.skip(p as int);
        let ghost x = ls[out@.len() as int];
        proof {
            lemma_links_first(s);
            if s.len() > 0 {
                lemma_assoc(link_row(s[0]), links_row(s.skip(1)), z);
            }
        }
        assert(t[0] == w[p as int]);
        assert(s.len() == 0 ==> t =~= z);
        assert(s[0] == x);
        assert(s.skip(1) =~= ls.skip(out@.len() + 1int));
        proof {
            let u = links_row(s.skip(1));
            lemma_links_first(s.skip(1));
            assert(u.len() > 0 ==> (u + z)[0] == u[0]);
            assert(u.len() == 0 ==> u + z =~= z);
        }
        let (y, q) = decode_link(v, p, Ghost(x), Ghost(links_row(s.skip(1)) + z));
        out.push(y);
        p = q;
    }
    proof {
        let s = ls.skip(out@.len() as int);
        lemma_links_first(s);
        let t = w.skip(p as int);
        if s.len() > 0 {
            assert(t[0] == links_row(s)[0]);
            assert(t[0] == w[p as int]);
        }
        assert(links_row(s) + z =~= z);
        assert(linksv(out@) =~= ls);
    }
    (out, p)
}

pub fn decode_kids(v: &Vec<Value>, p: usize, Ghost(ks): Ghost<Seq<Name>>) -> (r: Vec<Vec<u8>>)
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == kids_row(ks),
    ensures
        names(r@) == ks,
{
    hide(kids_row);
    let ghost w = vals(v@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut p = p;
    assert(ks.skip(0) =~= ks);
    while p < v.len()
        invariant
            p <= v@.len(),
            w == vals(v@),
            out@.len() <= ks.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i]@ == ks[i],
            w.skip(p as int) == kids_row(ks.skip(out@.len() as int)),
        decreases v@.len() - p,
    {
        let ghost s = ks.skip(out@.len() as int);
        let ghost z = kids_row(s.skip(1));
        proof {
            lemma_kids_first(s);
            assert(s[0] == ks[out@.len() as int]);
            assert(s.skip(1) =~= ks.skip(out@.len() + 1int));
            assert(w.skip(p + 1) =~= w.skip(p as int).skip(1));
            assert(w.skip(p + 1) =~= seq![Val::<Seq<u8>>::Text(s[0])] + z);
        }
        out.push(text_at(v, p + 1, Ghost(s[0]), Ghost(z)));
        p = p + 2;
    }
    proof {
        lemma_kids_first(ks.skip(out@.len() as int));
        assert(names(out@) =~= ks);
    }
    out
}

// ==== FOREIGN KEY in the text ====

pub open spec fn fksv(s: Seq<(Vec<&Vec<u8>>, &Fk)>) -> Seq<(Seq<Name>, SFk)> {
    s.map_values(|x: (Vec<&Vec<u8>>, &Fk)| (rnames(x.0@), x.1@))
}

fn push_item_fks<'a>(out: &mut Vec<(Vec<&'a Vec<u8>>, &'a Fk)>, n: &'a Vec<u8>, cs: &'a Vec<ColItem>)
    ensures
        fksv(final(out)@) == fksv(old(out)@) + item_fks(n@, items(cs@)),
{
    let ghost o = fksv(out@);
    let ghost w = items(cs@);
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(fksv(out@) =~= o + item_fks(n@, w.take(0)));
    while i < cs.len()
        invariant
            i <= cs@.len(),
            w == items(cs@),
            fksv(out@) == o + item_fks(n@, w.take(i as int)),
        decreases cs@.len() - i,
    {
        proof {
            assert(w.take(i + 1).drop_last() =~= w.take(i as int));
            assert(w.take(i + 1).last() == cs@[i as int]@);
        }
        if let ColItem::Refs(f) = &cs[i] {
            let ghost p = fksv(out@);
            let mut ns: Vec<&Vec<u8>> = Vec::new();
            ns.push(n);
            assert(rnames(ns@) =~= seq![n@]);
            out.push((ns, f));
            assert(fksv(out@) =~= p.push((seq![n@], f@)));
            assert(fksv(out@) =~= o + item_fks(n@, w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
}

fn push_def_fks<'a>(out: &mut Vec<(Vec<&'a Vec<u8>>, &'a Fk)>, c: &'a ColDef)
    ensures
        fksv(final(out)@) == fksv(old(out)@) + def_fks(c@),
{
    let ghost o = fksv(out@);
    push_item_fks(out, &c.name, &c.cons);
    if let Some(d) = &c.def {
        push_item_fks(out, &c.name, &d.cons);
    }
    assert(fksv(out@) =~= o + def_fks(c@));
}

/// The column has a foreign key.
pub fn has_fk(c: &ColDef) -> (r: bool)
    ensures
        r == (def_fks(c@).len() > 0),
{
    let mut out: Vec<(Vec<&Vec<u8>>, &Fk)> = Vec::new();
    push_def_fks(&mut out, c);
    assert(fksv(out@).len() == out@.len());
    out.len() > 0
}

/// All of them: those of the columns, then the FOREIGN KEY clauses.
pub fn fks_of<'a>(cols: &'a Vec<ColDef>, cons: &'a Vec<TabCon>) -> (r: Vec<(Vec<&'a Vec<u8>>, &'a Fk)>)
    ensures
        fksv(r@) == col_fks(defsv(cols@)) + tab_fks(consv(cons@)),
{
    let ghost a = defsv(cols@);
    let ghost b = consv(cons@);
    let mut out: Vec<(Vec<&Vec<u8>>, &Fk)> = Vec::new();
    let mut i = 0;
    assert(a.take(0) =~= Seq::empty());
    assert(fksv(out@) =~= col_fks(a.take(0)));
    while i < cols.len()
        invariant
            i <= cols@.len(),
            a == defsv(cols@),
            fksv(out@) == col_fks(a.take(i as int)),
        decreases cols@.len() - i,
    {
        proof {
            assert(a.take(i + 1).drop_last() =~= a.take(i as int));
            assert(a.take(i + 1).last() == cols@[i as int]@);
        }
        push_def_fks(&mut out, &cols[i]);
        i += 1;
    }
    assert(a.take(i as int) =~= a);
    let mut i = 0;
    assert(b.take(0) =~= Seq::empty());
    assert(fksv(out@) =~= col_fks(a) + tab_fks(b.take(0)));
    while i < cons.len()
        invariant
            i <= cons@.len(),
            b == consv(cons@),
            fksv(out@) == col_fks(a) + tab_fks(b.take(i as int)),
        decreases cons@.len() - i,
    {
        proof {
            assert(b.take(i + 1).drop_last() =~= b.take(i as int));
            assert(b.take(i + 1).last() == cons@[i as int]@);
        }
        if let TabCon::Refs(ns, f) = &cons[i] {
            let ghost p = fksv(out@);
            let ns = name_refs(ns);
            out.push((ns, f));
            assert(fksv(out@) =~= p.push((rnames(ns@), f@)));
            assert(fksv(out@) =~= col_fks(a) + tab_fks(b.take(i + 1)));
        }
        i += 1;
    }
    assert(b.take(i as int) =~= b);
    out
}

/// `sem::linked`
pub fn linked_exec(ls: &Vec<Link>, p: usize) -> (r: bool)
    ensures
        r == linked(linksv(ls@), p),
{
    let mut i = 0;
    while i < ls.len()
        invariant
            i <= ls@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] linksv(ls@)[j]).cols.contains(p),
        decreases ls@.len() - i,
    {
        let ghost cs = ls@[i as int].cols@;
        assert(linksv(ls@)[i as int].cols == cs);
        let mut k = 0;
        while k < ls[i].cols.len()
            invariant
                i < ls@.len(),
                cs == ls@[i as int].cols@,
                linksv(ls@)[i as int].cols == cs,
                k <= cs.len(),
                forall|j: int| 0 <= j < k ==> cs[j] != p,
            decreases cs.len() - k,
        {
            if ls[i].cols[k] == p {
                assert(cs.contains(p));
                return true;
            }
            k += 1;
        }
        i += 1;
    }
    false
}

/// `sem::less_links`
pub fn less_links_exec(ls: &Vec<Link>, p: usize) -> (r: Vec<Link>)
    ensures
        linksv(r@) == less_links(linksv(ls@), p as int),
{
    let mut out: Vec<Link> = Vec::new();
    let mut i = 0;
    while i < ls.len()
        invariant
            i <= ls@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == (SLink { table: ls@[j].table@, cols: less_col(ls@[j].cols@, p as int), act: ls@[j].act }),
        decreases ls@.len() - i,
    {
        out.push(Link { table: copy_bytes(ls[i].table.as_slice()), cols: less_col_exec(&ls[i].cols, p), act: ls[i].act });
        i += 1;
    }
    assert(linksv(out@) =~= less_links(linksv(ls@), p as int));
    out
}

pub fn copy_names(ns: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures
        names(r@) == names(ns@),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == ns@[j]@,
        decreases ns@.len() - i,
    {
        out.push(copy_bytes(ns[i].as_slice()));
        i += 1;
    }
    assert(names(out@) =~= names(ns@));
    out
}

} // verus!
