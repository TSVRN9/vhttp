//! One update (a put or a delete) of a tree in place. Both go down one path; on the way back each node is written out by
//! `emit` as one page or, when overfull, two, and an underfull child is joined with a neighbour and written out again the
//! same way. A node that needs no change is not written.
use crate::node::*;
use crate::order::*;
use crate::store::*;
use crate::tree::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// How a node went out: in its own page, or cut in two at cell `m`, the right part in page `id` with least key `k`.
pub enum Out {
    /// `Some`: the contents, when they are under `MIN_FILL`.
    One(Option<Cells>),
    Two { k: Vec<u8>, id: u64, m: Ghost<int> },
}

pub open spec fn owner(id: u64, spare: Option<u64>, kids: Seq<Tree>) -> spec_fn(u64) -> bool {
    |x: u64| x == id || spare == Some(x) || fhas(kids, x)
}

pub open spec fn emitted(p0: Pages, p1: Pages, id: u64, spare: Option<u64>, leaf: bool, c: Seq<CellV>, out: Out) -> bool {
    match out {
        Out::One(u) => {
            &&& size(c) <= CAP
            &&& p1 == match spare {
                Some(s) => p0.insert(id, enc(leaf, c)).remove(s),
                None => p0.insert(id, enc(leaf, c)),
            }
            &&& u is Some <==> size(c) < MIN_FILL
            &&& u matches Some(x) ==> x@ == c
        },
        Out::Two { k, id: id2, m } => {
            &&& 0 < m@ < c.len()
            &&& MIN_FILL <= size(c.take(m@)) <= CAP
            &&& MIN_FILL <= size(c.skip(m@)) <= CAP
            &&& k@ == c[m@].k
            &&& id2 != id
            &&& match spare {
                Some(s) => id2 == s,
                None => !p0.contains_key(id2),
            }
            &&& p1 == p0.insert(id, enc(leaf, c.take(m@))).insert(id2, enc(leaf, c.skip(m@)))
        },
    }
}

/// Writes a node of up to one cell too many to page `id` and, if it must be cut, a second page: `spare`, or a fresh one. An
/// unused `spare` is freed.
pub fn emit<S: PageTxn>(store: &mut S, id: u64, spare: Option<u64>, leaf: bool, mut c: Cells) -> (r: Result<Out, S::Err>)
    requires
        old(store).wf(),
        old(store).pages().contains_key(id),
        spare matches Some(s) ==> s != id && old(store).pages().contains_key(s),
        size(c@) <= CAP + MAX_CELL,
        forall|i: int| 0 <= i < c@.len() ==> csz(#[trigger] c@[i]) <= MAX_CELL,
    ensures
        final(store).wf(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + (if spare is Some { 2int } else { 3 }),
        r matches Ok(out) ==> emitted(old(store).pages(), final(store).pages(), id, spare, leaf, c@, out),
        r is Err ==> kept(old(store).pages(), final(store).pages(), owner(id, spare, Seq::empty())),
{
    let ghost p0 = store.pages();
    let ghost c0 = c@;
    let n = c.total();
    if n <= CAP {
        let b = encode(leaf, &c);
        match store.write(id, b) {
            Err(e) => {
                proof {
                    lemma_kept_but(p0, store.pages(), id, owner(id, spare, Seq::empty()));
                }
                return Err(e);
            },
            Ok(_) => {},
        }
        let ghost p1 = store.pages();
        if let Some(s) = spare {
            match store.free(s) {
                Err(e) => {
                    proof {
                        assert(p1.remove(id) =~= p0.remove(id));
                        lemma_kept_but2(p0, p1, store.pages(), id, s, owner(id, spare, Seq::empty()));
                    }
                    return Err(e);
                },
                Ok(_) => {},
            }
        }
        if n < MIN_FILL {
            Ok(Out::One(Some(c)))
        } else {
            Ok(Out::One(None))
        }
    } else {
        let m = c.split_at(n);
        let right = c.split_off(m);
        let id2 = match spare {
            Some(s) => s,
            None => match store.alloc() {
                Err(e) => return Err(e),
                Ok(x) => x,
            },
        };
        let ghost p1 = store.pages();
        let k = copy(right.v[0].k.as_slice());
        proof {
            assert(right@[0] == right.v@[0]@);
            assert(right@[0] == c0[m as int]);
        }
        let b = encode(leaf, &c);
        match store.write(id, b) {
            Err(e) => {
                proof {
                    let a = |x: u64| x == id || x == id2;
                    lemma_kept_but(p1, store.pages(), id, a);
                    lemma_kept_via(p0, p1, store.pages(), owner(id, spare, Seq::empty()), a);
                }
                return Err(e);
            },
            Ok(_) => {},
        }
        let ghost p2 = store.pages();
        let b2 = encode(leaf, &right);
        match store.write(id2, b2) {
            Err(e) => {
                proof {
                    let a = |x: u64| x == id || x == id2;
                    assert(p2.remove(id) =~= p1.remove(id));
                    lemma_kept_but2(p1, p2, store.pages(), id, id2, a);
                    lemma_kept_via(p0, p1, store.pages(), owner(id, spare, Seq::empty()), a);
                }
                return Err(e);
            },
            Ok(_) => {},
        }
        assert(store.pages() =~= p0.insert(id, enc(leaf, c0.take(m as int))).insert(id2, enc(leaf, c0.skip(m as int))));
        Ok(Out::Two { k, id: id2, m: Ghost(m as int) })
    }
}

/// Only page `id` was touched.
pub proof fn lemma_kept_but(p0: Pages, p1: Pages, id: u64, a: spec_fn(u64) -> bool)
    requires
        a(id),
        p1.remove(id) == p0.remove(id),
    ensures
        kept(p0, p1, a),
{
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) implies same(p0, p1, x) by {
        assert(p0.remove(id).contains_key(x));
        assert(p0.remove(id)[x] == p0[x] && p1.remove(id)[x] == p1[x]);
    }
}

/// From `p0` to `p1` pages were only added.
pub proof fn lemma_kept_via(p0: Pages, p1: Pages, p2: Pages, a: spec_fn(u64) -> bool, b: spec_fn(u64) -> bool)
    requires
        forall|x: u64| #[trigger] p0.contains_key(x) ==> same(p0, p1, x) && (b(x) ==> a(x)),
        kept(p1, p2, b),
    ensures
        kept(p0, p2, a),
{
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) implies same(p0, p2, x) by {
        assert(same(p0, p1, x));
        assert(same(p1, p2, x));
    }
}

pub proof fn lemma_kept_but2(p0: Pages, p1: Pages, p2: Pages, id: u64, id2: u64, a: spec_fn(u64) -> bool)
    requires
        a(id),
        a(id2),
        p1.remove(id) == p0.remove(id),
        p2.remove(id2) == p1.remove(id2),
    ensures
        kept(p0, p2, a),
{
    lemma_kept_but(p0, p1, id, a);
    lemma_kept_but(p1, p2, id2, a);
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) implies same(p0, p2, x) by {
        assert(same(p0, p1, x));
        assert(same(p1, p2, x));
    }
}

/// The trees now standing for a node with contents `c`, `kids`.
pub open spec fn trees(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out) -> Seq<Tree> {
    match out {
        Out::One(_) => seq![Tree { id, leaf, cells: c, kids }],
        Out::Two { k, id: id2, m } => seq![
            Tree { id, leaf, cells: c.take(m@), kids: if leaf { kids } else { kids.take(m@) } },
            Tree { id: id2, leaf, cells: c.skip(m@), kids: if leaf { kids } else { kids.skip(m@) } },
        ],
    }
}

/// `ts` stand where the tree at page `id` of range `[lo, hi)` stood.
pub open spec fn grown(ts: Seq<Tree>, id: u64, out: Out, h: nat, lo: Bytes, hi: Option<Bytes>) -> bool {
    match out {
        Out::One(_) => ts.len() == 1 && ts[0].id == id && wf(ts[0], h, lo, hi, false),
        Out::Two { k, id: id2, m } => {
            &&& ts.len() == 2
            &&& ts[0].id == id
            &&& ts[1].id == id2
            &&& wf(ts[0], h, lo, Some(k@), true)
            &&& wf(ts[1], h, k@, hi, true)
            &&& lex_lt(lo, k@)
            &&& hi matches Some(x) ==> lex_lt(k@, x)
            &&& k@.len() <= MAX_KEY
        },
    }
}

proof fn lemma_emit_shape(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, h: nat, lo: Bytes, hi: Option<Bytes>, p0: Pages, p1: Pages, spare: Option<u64>)
    requires
        nwf(leaf, c, kids, h, lo, hi),
        emitted(p0, p1, id, spare, leaf, c, out),
    ensures
        grown(trees(id, leaf, c, kids, out), id, out, h, lo, hi),
{
    let ts = trees(id, leaf, c, kids, out);
    match out {
        Out::One(_) => {
            lemma_wf(ts[0], h, lo, hi, false);
        },
        Out::Two { k, id: id2, m } => {
            lemma_cut(leaf, c, kids, h, lo, hi, m@);
            lemma_wf(ts[0], h, lo, Some(k@), true);
            lemma_wf(ts[1], h, k@, hi, true);
        },
    }
}

proof fn lemma_emit_kv(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, k: Bytes, v: Bytes)
    requires
        out matches Out::Two { k, id, m } ==> 0 < m@ < c.len() && (!leaf ==> kids.len() == c.len()),
    ensures
        fhas_kv(trees(id, leaf, c, kids, out), k, v) <==> nhas_kv(leaf, c, kids, k, v),
{
    let ts = trees(id, leaf, c, kids, out);
    match out {
        Out::One(_) => {
            assert(ts[0].cells == c && ts[0].kids == kids);
            assert(has_kv(ts[0], k, v) <==> nhas_kv(leaf, c, kids, k, v));
            if nhas_kv(leaf, c, kids, k, v) {
                assert(has_kv(ts[0], k, v));
            }
        },
        Out::Two { k: _, id: id2, m } => {
            let m = m@;
            let (a, b) = (ts[0], ts[1]);
            if fhas_kv(ts, k, v) {
                if has_kv(a, k, v) {
                    if leaf {
                        let i = choose|i: int| 0 <= i < a.cells.len() && #[trigger] a.cells[i] == (CellV { k, v });
                        assert(c[i] == (CellV { k, v }));
                    } else {
                        let i = choose|i: int| 0 <= i < a.kids.len() && has_kv(#[trigger] a.kids[i], k, v);
                        assert(has_kv(kids[i], k, v));
                    }
                } else {
                    assert(has_kv(b, k, v));
                    if leaf {
                        let i = choose|i: int| 0 <= i < b.cells.len() && #[trigger] b.cells[i] == (CellV { k, v });
                        assert(c[i + m] == (CellV { k, v }));
                    } else {
                        let i = choose|i: int| 0 <= i < b.kids.len() && has_kv(#[trigger] b.kids[i], k, v);
                        assert(has_kv(kids[i + m], k, v));
                    }
                }
            }
            if nhas_kv(leaf, c, kids, k, v) {
                if leaf {
                    let i = choose|i: int| 0 <= i < c.len() && #[trigger] c[i] == (CellV { k, v });
                    if i < m {
                        assert(a.cells[i] == c[i]);
                        assert(has_kv(ts[0], k, v));
                    } else {
                        assert(b.cells[i - m] == c[i]);
                        assert(has_kv(ts[1], k, v));
                    }
                } else {
                    let i = choose|i: int| 0 <= i < kids.len() && has_kv(#[trigger] kids[i], k, v);
                    if i < m {
                        assert(a.kids[i] == kids[i]);
                        assert(has_kv(ts[0], k, v));
                    } else {
                        assert(b.kids[i - m] == kids[i]);
                        assert(has_kv(ts[1], k, v));
                    }
                }
            }
        },
    }
}

/// Part of a stored list, its pages untouched, is stored.
proof fn lemma_part_stored(kids: Seq<Tree>, i: int, j: int, p0: Pages, p1: Pages)
    requires
        0 <= i <= j <= kids.len(),
        fstored(kids, p0),
        forall|x: u64| #[trigger] fhas(kids, x) ==> same(p0, p1, x),
    ensures
        fstored(kids.subrange(i, j), p1),
{
    let w = kids.subrange(i, j);
    assert forall|m: int| 0 <= m < w.len() implies stored(#[trigger] w[m], p1) by {
        assert(w[m] == kids[m + i]);
        assert forall|x: u64| #[trigger] has(w[m], x) implies same(p0, p1, x) by {
            assert(has(kids[m + i], x));
            assert(fhas(kids, x));
        }
        lemma_stored_frame(w[m], p0, p1);
    }
    assert forall|a: int, b: int, x: u64| #![trigger has(w[a], x), has(w[b], x)] 0 <= a < b < w.len() implies !(has(w[a], x)
        && has(w[b], x)) by {
        assert(w[a] == kids[a + i] && w[b] == kids[b + i]);
        assert(!(has(kids[a + i], x) && has(kids[b + i], x)));
    }
}

proof fn lemma_fowned(kids: Seq<Tree>, p: Pages, x: u64)
    requires
        fstored(kids, p),
        fhas(kids, x),
    ensures
        p.contains_key(x),
{
    let i = choose|i: int| 0 <= i < kids.len() && has(#[trigger] kids[i], x);
    lemma_owned(kids[i], p, x);
}

/// The owned pages of a list cut in two.
pub proof fn lemma_fhas_cut(a: Seq<Tree>, b: Seq<Tree>, x: u64)
    ensures
        fhas(a + b, x) <==> fhas(a, x) || fhas(b, x),
        disjoint(a + b) ==> !(fhas(a, x) && fhas(b, x)),
{
    let c = a + b;
    if fhas(c, x) {
        let i = choose|i: int| 0 <= i < c.len() && has(#[trigger] c[i], x);
        if i < a.len() {
            assert(has(a[i], x));
        } else {
            assert(has(b[i - a.len()], x));
        }
    }
    if fhas(a, x) {
        let i = choose|i: int| 0 <= i < a.len() && has(#[trigger] a[i], x);
        assert(has(c[i], x));
    }
    if fhas(b, x) {
        let i = choose|i: int| 0 <= i < b.len() && has(#[trigger] b[i], x);
        assert(has(c[i + a.len()], x));
    }
    if disjoint(c) && fhas(a, x) && fhas(b, x) {
        let i = choose|i: int| 0 <= i < a.len() && has(#[trigger] a[i], x);
        let j = choose|j: int| 0 <= j < b.len() && has(#[trigger] b[j], x);
        assert(has(c[i], x) && has(c[j + a.len()], x));
    }
}

pub proof fn lemma_has(t: Tree, x: u64)
    ensures
        has(t, x) <==> x == t.id || fhas(t.kids, x),
{
}

pub proof fn lemma_fhas2(ts: Seq<Tree>, x: u64)
    requires
        ts.len() == 2,
    ensures
        fhas(ts, x) <==> has(ts[0], x) || has(ts[1], x),
{
    if has(ts[0], x) {
        assert(fhas(ts, x));
    }
    if has(ts[1], x) {
        assert(fhas(ts, x));
    }
}

/// Two nodes share out the children `a + b`.
proof fn lemma_two_stored(ts: Seq<Tree>, p: Pages)
    requires
        ts.len() == 2,
        fstored(ts[0].kids, p),
        fstored(ts[1].kids, p),
        disjoint(ts[0].kids + ts[1].kids),
        ts[0].id != ts[1].id,
        !fhas(ts[0].kids + ts[1].kids, ts[0].id),
        !fhas(ts[0].kids + ts[1].kids, ts[1].id),
        p.contains_key(ts[0].id),
        p.contains_key(ts[1].id),
        p[ts[0].id] == enc(ts[0].leaf, ts[0].cells),
        p[ts[1].id] == enc(ts[1].leaf, ts[1].cells),
    ensures
        fstored(ts, p),
        forall|x: u64| #[trigger] fhas(ts, x) <==> x == ts[0].id || x == ts[1].id || fhas(ts[0].kids + ts[1].kids, x),
{
    let (t, u) = (ts[0], ts[1]);
    lemma_fhas_cut(t.kids, u.kids, t.id);
    lemma_fhas_cut(t.kids, u.kids, u.id);
    assert(stored(t, p));
    assert(stored(u, p));
    assert forall|i: int| 0 <= i < ts.len() implies stored(#[trigger] ts[i], p) by {
        assert(i == 0 || i == 1);
    }
    assert forall|i: int, j: int, x: u64| #![trigger has(ts[i], x), has(ts[j], x)] 0 <= i < j < ts.len() implies !(has(
        ts[i],
        x,
    ) && has(ts[j], x)) by {
        assert(i == 0 && j == 1);
        lemma_has(t, x);
        lemma_has(u, x);
        lemma_fhas_cut(t.kids, u.kids, x);
    }
    assert forall|x: u64| #[trigger] fhas(ts, x) <==> x == ts[0].id || x == ts[1].id || fhas(ts[0].kids + ts[1].kids, x) by {
        lemma_fhas2(ts, x);
        lemma_has(t, x);
        lemma_has(u, x);
        lemma_fhas_cut(t.kids, u.kids, x);
    }
}

proof fn lemma_emit_stored(id: u64, spare: Option<u64>, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, p0: Pages, p1: Pages)
    requires
        emitted(p0, p1, id, spare, leaf, c, out),
        if leaf { kids.len() == 0 } else { kids.len() == c.len() },
        p0.contains_key(id),
        !fhas(kids, id),
        spare matches Some(s) ==> s != id && p0.contains_key(s) && !fhas(kids, s),
        fstored(kids, p0),
    ensures
        fstored(trees(id, leaf, c, kids, out), p1),
        step(p0, p1, owner(id, spare, kids), fof(trees(id, leaf, c, kids, out))),
{
    let ts = trees(id, leaf, c, kids, out);
    let (a, b) = (owner(id, spare, kids), fof(ts));
    assert forall|x: u64| #[trigger] fhas(kids, x) implies same(p0, p1, x) by {
        lemma_fowned(kids, p0, x);
    }
    match out {
        Out::One(_) => {
            let t = ts[0];
            assert(kids.subrange(0, kids.len() as int) =~= kids);
            lemma_part_stored(kids, 0, kids.len() as int, p0, p1);
            assert(stored(t, p1));
            assert forall|x: u64| #[trigger] b(x) <==> x == id || fhas(kids, x) by {
                lemma_has(t, x);
                if has(t, x) {
                    assert(has(ts[0], x));
                }
            }
        },
        Out::Two { k, id: id2, m } => {
            let n = kids.len() as int;
            let q = if leaf { 0 } else { m@ };
            assert(ts[0].kids =~= kids.subrange(0, q));
            assert(ts[1].kids =~= kids.subrange(q, n));
            assert(ts[0].kids + ts[1].kids =~= kids);
            lemma_part_stored(kids, 0, q, p0, p1);
            lemma_part_stored(kids, q, n, p0, p1);
            if fhas(kids, id2) {
                lemma_fowned(kids, p0, id2);
            }
            lemma_two_stored(ts, p1);
        },
    }
}

} // verus!
