//! One update (a put or a delete) of a tree in place. Both go down one path; on the way back each node is written out by
//! `emit` as one page or, when overfull, two, and an underfull child is joined with a neighbour and written out again the
//! same way. A node that needs no change is not written.
use crate::node::*;
use crate::order::*;
use crate::page::*;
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
/// unused `spare` is freed. `last` is for `Cells::split_for`.
pub fn emit<S: PageStore>(store: &mut S, id: u64, spare: Option<u64>, leaf: bool, mut c: Cells, last: bool) -> (r: Result<Out, S::Err>)
    requires
        old(store).wf(),
        old(store).pages().contains_key(id),
        spare matches Some(s) ==> s != id && old(store).pages().contains_key(s),
        size(c@) <= CAP + MAX_CELL,
        forall|i: int| 0 <= i < c@.len() ==> csz(#[trigger] c@[i]) <= MAX_CELL,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + (if spare is Some { 2int } else { 3 }),
        r matches Ok(out) ==> emitted(old(store).pages(), final(store).pages(), id, spare, leaf, c@, out),
        r is Err ==> kept(old(store).pages(), final(store).pages(), owner(id, spare, Seq::empty())),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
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
        let m = c.split_for(n, last);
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

pub proof fn lemma_emit_shape(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, h: nat, lo: Bytes, hi: Option<Bytes>, p0: Pages, p1: Pages, spare: Option<u64>)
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

pub proof fn lemma_emit_kv(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, k: Bytes, v: Bytes)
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
pub proof fn lemma_part_stored(kids: Seq<Tree>, i: int, j: int, p0: Pages, p1: Pages)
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

pub proof fn lemma_fowned(kids: Seq<Tree>, p: Pages, x: u64)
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
pub proof fn lemma_two_stored(ts: Seq<Tree>, p: Pages)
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

pub proof fn lemma_emit_stored(id: u64, spare: Option<u64>, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, p0: Pages, p1: Pages)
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

// The update.

/// One update of one subtree: the tree, its height and range, the pages before, the key and its new value (`None`: delete).
pub ghost struct Job {
    pub t: Tree,
    pub h: nat,
    pub lo: Bytes,
    pub hi: Option<Bytes>,
    pub p: Pages,
    pub key: Bytes,
    pub val: Option<Bytes>,
}

impl Job {
    pub open spec fn ok(self) -> bool {
        &&& stored(self.t, self.p)
        &&& wf(self.t, self.h, self.lo, self.hi, false)
        &&& !self.t.leaf ==> self.t.cells.len() >= 2
        &&& self.lo.len() <= MAX_KEY
        &&& in_range(self.key, self.lo, self.hi)
        &&& self.val matches Some(v) ==> self.key.len() <= MAX_KEY && self.key.len() + v.len() <= MAX_ENTRY
    }

    /// The entries afterwards.
    pub open spec fn after(self, k: Bytes, v: Bytes) -> bool {
        if k == self.key {
            self.val == Some(v)
        } else {
            has_kv(self.t, k, v)
        }
    }

    /// `prev` is the key's value before.
    pub open spec fn was(self, prev: Option<Vec<u8>>) -> bool {
        match prev {
            Some(o) => has_kv(self.t, self.key, o@),
            None => forall|v: Bytes| !#[trigger] has_kv(self.t, self.key, v),
        }
    }

    pub open spec fn done(self, p1: Pages, up: Up) -> bool {
        let ts = up.ts@;
        &&& grown(ts, self.t.id, up.out, self.h, self.lo, self.hi)
        &&& fstored(ts, p1)
        &&& step(self.p, p1, of(self.t), fof(ts))
        &&& forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> self.after(k, v)
        &&& self.was(up.prev)
        &&& up.leaf == self.t.leaf
        &&& up.out matches Out::One(Some(c)) ==> c@ == ts[0].cells && size(c@) < MIN_FILL
        &&& up.out matches Out::One(None) ==> size(ts[0].cells) >= MIN_FILL || ts[0].cells == self.t.cells
    }
}

pub struct Up {
    pub prev: Option<Vec<u8>>,
    pub leaf: bool,
    pub out: Out,
    /// What stands in the tree's place.
    pub ts: Ghost<Seq<Tree>>,
}

pub proof fn lemma_step_ext(
    p0: Pages,
    p1: Pages,
    a: spec_fn(u64) -> bool,
    b: spec_fn(u64) -> bool,
    a2: spec_fn(u64) -> bool,
    b2: spec_fn(u64) -> bool,
)
    requires
        step(p0, p1, a, b),
        forall|x: u64| #[trigger] a2(x) <==> a(x),
        forall|x: u64| #[trigger] b2(x) <==> b(x),
    ensures
        step(p0, p1, a2, b2),
{
}

/// The children went through a step; the node owns its own page beside.
pub proof fn lemma_step_node(t: Tree, kids: Seq<Tree>, p0: Pages, p1: Pages)
    requires
        stored(t, p0),
        step(p0, p1, fof(t.kids), fof(kids)),
    ensures
        step(p0, p1, of(t), owner(t.id, None, kids)),
        same(p0, p1, t.id),
        !fhas(kids, t.id),
{
    let (a, b) = (fof(t.kids), fof(kids));
    let (a2, b2) = (of(t), owner(t.id, None, kids));
    assert(!a(t.id));
    assert(p0.contains_key(t.id));
    assert(!b(t.id));
    assert forall|x: u64| #[trigger] a2(x) <==> x == t.id || a(x) by {
        lemma_has(t, x);
    }
    assert forall|x: u64| #[trigger] b2(x) implies p1.contains_key(x) && (a2(x) || !p0.contains_key(x)) by {
        if x != t.id {
            assert(b(x));
        }
    }
    assert forall|x: u64| #[trigger] p1.contains_key(x) implies b2(x) || (p0.contains_key(x) && !a2(x)) by {
        assert(b(x) || (p0.contains_key(x) && !a(x)));
    }
}

pub proof fn lemma_kept_trans(p0: Pages, p1: Pages, p2: Pages, a: spec_fn(u64) -> bool, b: spec_fn(u64) -> bool, c: spec_fn(u64) -> bool)
    requires
        step(p0, p1, a, b),
        kept(p1, p2, c),
        forall|x: u64| #[trigger] c(x) ==> b(x),
    ensures
        kept(p0, p2, a),
{
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) implies same(p0, p2, x) by {
        assert(same(p0, p1, x));
        assert(!b(x));
        assert(same(p1, p2, x));
    }
}

/// The node of the job's tree was written out with the contents `c`.
proof fn lemma_finish(leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, x: Job, p1: Pages, p2: Pages, up: Up)
    requires
        x.ok(),
        leaf == x.t.leaf,
        fstored(kids, p1),
        step(x.p, p1, fof(x.t.kids), fof(kids)),
        nwf(leaf, c, kids, x.h, x.lo, x.hi),
        size(c) <= CAP + MAX_CELL,
        forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(leaf, c, kids, k, v) <==> x.after(k, v),
        x.was(up.prev),
        up.leaf == leaf,
        up.ts@ == trees(x.t.id, leaf, c, kids, up.out),
        emitted(p1, p2, x.t.id, None, leaf, c, up.out),
    ensures
        x.done(p2, up),
{
    let (id, out, ts) = (x.t.id, up.out, up.ts@);
    lemma_step_node(x.t, kids, x.p, p1);
    lemma_emit_shape(id, leaf, c, kids, out, x.h, x.lo, x.hi, p1, p2, None);
    lemma_emit_stored(id, None, leaf, c, kids, out, p1, p2);
    lemma_step_trans(x.p, p1, p2, of(x.t), owner(id, None, kids), fof(ts));
    assert forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> x.after(k, v) by {
        lemma_emit_kv(id, leaf, c, kids, out, k, v);
        assert(nhas_kv(leaf, c, kids, k, v) <==> x.after(k, v));
    }
}

/// Writes the node of the job's tree out with its new contents; `last`: what is new is at the end (`Cells::split_for`).
pub fn finish<S: PageStore>(store: &mut S, id: u64, leaf: bool, c: Cells, last: bool, prev: Option<Vec<u8>>, Ghost(x): Ghost<Job>, Ghost(kids): Ghost<Seq<Tree>>) -> (r:
    Result<Up, S::Err>)
    requires
        old(store).wf(),
        x.ok(),
        id == x.t.id,
        leaf == x.t.leaf,
        fstored(kids, old(store).pages()),
        step(x.p, old(store).pages(), fof(x.t.kids), fof(kids)),
        nwf(leaf, c@, kids, x.h, x.lo, x.hi),
        size(c@) <= CAP + MAX_CELL,
        forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(leaf, c@, kids, k, v) <==> x.after(k, v),
        x.was(prev),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 3,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p1 = store.pages();
    let ghost c0 = c@;
    proof {
        lemma_step_node(x.t, kids, x.p, p1);
        assert forall|i: int| 0 <= i < c0.len() implies csz(#[trigger] c0[i]) <= MAX_CELL by {
            assert(cell_ok(leaf, c0[i]));
        }
    }
    match emit(store, id, None, leaf, c, last) {
        Err(e) => {
            proof {
                lemma_kept_trans(x.p, p1, store.pages(), of(x.t), owner(id, None, kids), owner(id, None, Seq::empty()));
            }
            Err(e)
        },
        Ok(out) => {
            let ghost ts = trees(id, leaf, c0, kids, out);
            let up = Up { prev, leaf, out, ts: Ghost(ts) };
            proof {
                lemma_finish(leaf, c0, kids, x, p1, store.pages(), up);
            }
            Ok(up)
        },
    }
}

/// `i..j` is the key's place in a sorted list: its entry, or empty where one would go.
pub open spec fn place(c: Seq<CellV>, i: int, j: int, key: Bytes) -> bool {
    &&& 0 <= i <= j <= c.len()
    &&& j == i || (j == i + 1 && c[i].k == key)
    &&& forall|m: int| 0 <= m < i ==> lex_lt((#[trigger] c[m]).k, key)
    &&& forall|m: int| j <= m < c.len() ==> lex_lt(key, (#[trigger] c[m]).k)
}

pub open spec fn entry(key: Bytes, val: Option<Bytes>) -> Seq<CellV> {
    match val {
        Some(v) => seq![CellV { k: key, v }],
        None => Seq::empty(),
    }
}

pub proof fn lemma_leaf_cells(c: Seq<CellV>, i: int, j: int, key: Bytes, val: Option<Bytes>, lo: Bytes, hi: Option<Bytes>)
    requires
        cells_ok(true, c, lo, hi),
        place(c, i, j, key),
        in_range(key, lo, hi),
        val matches Some(v) ==> key.len() <= MAX_KEY && key.len() + v.len() <= MAX_ENTRY,
    ensures
        cells_ok(true, splice(c, i, j, entry(key, val)), lo, hi),
{
    let g = entry(key, val);
    let s = splice(c, i, j, g);
    let n = g.len() as int;
    lemma_splice_index(c, i, j, g);
    assert forall|m: int| 0 <= m < s.len() implies in_range((#[trigger] s[m]).k, lo, hi) && cell_ok(true, s[m]) by {
        if !(i <= m < i + n) {
            let q = if m < i { m } else { m - n + j - i };
            assert(in_range(c[q].k, lo, hi) && cell_ok(true, c[q]));
        }
    }
    assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < b < s.len() implies lex_lt(s[a].k, s[b].k) by {
        let qa = if a < i { a } else { a - n + j - i };
        let qb = if b < i { b } else { b - n + j - i };
        if i <= a < i + n {
            assert(s[a].k == key);
            assert(lex_lt(key, c[qb].k));
        } else if i <= b < i + n {
            assert(s[b].k == key);
            assert(lex_lt(c[qa].k, key));
        } else {
            assert(lex_lt(c[qa].k, c[qb].k));
        }
    }
}

pub proof fn lemma_leaf_kv(c: Seq<CellV>, i: int, j: int, key: Bytes, val: Option<Bytes>, k: Bytes, v: Bytes)
    requires
        place(c, i, j, key),
    ensures
        has_cell(splice(c, i, j, entry(key, val)), k, v) <==> if k == key {
            val == Some(v)
        } else {
            has_cell(c, k, v)
        },
{
    broadcast use lt_asym;

    lemma_lex_irrefl(key);
    let g = entry(key, val);
    let s = splice(c, i, j, g);
    let n = g.len() as int;
    lemma_splice_index(c, i, j, g);
    if has_cell(s, k, v) {
        let m = choose|m: int| 0 <= m < s.len() && #[trigger] s[m] == (CellV { k, v });
        if !(i <= m < i + n) {
            let q = if m < i { m } else { m - n + j - i };
            assert(c[q] == (CellV { k, v }));
        }
    }
    if k == key && val == Some(v) {
        assert(s[i] == (CellV { k, v }));
    }
    if k != key && has_cell(c, k, v) {
        let m = choose|m: int| 0 <= m < c.len() && #[trigger] c[m] == (CellV { k, v });
        assert(s[moved(m, i, j, n)] == c[m]);
    }
}

pub proof fn lemma_leaf(i: int, j: int, x: Job)
    requires
        x.ok(),
        x.t.leaf,
        place(x.t.cells, i, j, x.key),
    ensures
        ({
            let s = splice(x.t.cells, i, j, entry(x.key, x.val));
            &&& nwf(true, s, x.t.kids, x.h, x.lo, x.hi)
            &&& size(s) <= CAP + MAX_CELL
            &&& forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(true, s, x.t.kids, k, v) <==> x.after(k, v)
        }),
{
    let c = x.t.cells;
    let g = entry(x.key, x.val);
    let s = splice(c, i, j, g);
    lemma_wf(x.t, x.h, x.lo, x.hi, false);
    lemma_leaf_cells(c, i, j, x.key, x.val, x.lo, x.hi);
    lemma_size_splice(c, i, j, g);
    if x.val is Some {
        lemma_size_one(g[0]);
    }
    assert(size(Seq::<CellV>::empty()) == 0);
    assert forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(true, s, x.t.kids, k, v) <==> x.after(k, v) by {
        lemma_leaf_kv(c, i, j, x.key, x.val, k, v);
    }
}

/// The key's place: where, and whether its entry is there.
pub fn locate(c: &Cells, key: &[u8]) -> (r: (usize, bool))
    requires
        sorted(c@),
    ensures
        place(c@, r.0 as int, r.0 + (if r.1 { 1int } else { 0 }), key@),
{
    let n = c.find(key);
    if n > 0 {
        assert(c@[n - 1] == c.v@[n - 1]@);
        if !less(c.v[n - 1].k.as_slice(), key) {
            proof {
                let a = c@[n - 1].k;
                if a != key@ {
                    lemma_lex_trans(a, key@, a);
                    lemma_lex_irrefl(a);
                }
            }
            return (n - 1, true);
        }
        proof {
            assert forall|m: int| 0 <= m < n implies lex_lt((#[trigger] c@[m]).k, key@) by {
                if m < n - 1 {
                    lemma_lex_trans(c@[m].k, c@[n - 1].k, key@);
                }
            }
        }
    }
    (n, false)
}

/// Nothing to delete: the tree stands as it is.
pub proof fn lemma_miss(x: Job, up: Up)
    requires
        x.ok(),
        x.t.leaf,
        x.val is None,
        up.prev is None,
        x.was(None),
        up.leaf,
        up.out == Out::One(None),
        up.ts@ == seq![x.t],
    ensures
        x.done(x.p, up),
{
    let ts = up.ts@;
    assert forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> x.after(k, v) by {
        if has_kv(x.t, k, v) {
            assert(has_kv(ts[0], k, v));
        }
    }
    let (a, b) = (of(x.t), fof(ts));
    assert forall|y: u64| #[trigger] b(y) <==> a(y) by {
        if has(x.t, y) {
            assert(has(ts[0], y));
        }
    }
    assert forall|y: u64| #[trigger] b(y) implies x.p.contains_key(y) by {
        lemma_owned(x.t, x.p, y);
    }
}

/// What a leaf's cells weigh after the job.
proof fn lemma_leaf_size(c: Seq<CellV>, i: int, j: int, key: Bytes, val: Option<Bytes>)
    requires
        place(c, i, j, key),
    ensures
        size(splice(c, i, j, entry(key, val))) == size(c) - (size(c.take(j)) - size(c.take(i))) + (match val {
            Some(v) => 4 + key.len() + v.len(),
            None => 0,
        }),
        size(c.take(i)) <= size(c.take(j)) <= size(c),
{
    let g = entry(key, val);
    lemma_size_splice(c, i, j, g);
    if j > i {
        assert(c.subrange(i, j) =~= seq![c[i]]);
        lemma_size_one(c[i]);
        lemma_size_take(c, i);
    } else {
        assert(c.subrange(i, j) =~= Seq::empty());
    }
    lemma_size_add(c.take(j), c.skip(j));
    assert(c =~= c.take(j) + c.skip(j));
    if val is Some {
        lemma_size_one(g[0]);
    }
}

/// `b` is the job's leaf with its new cells `s`, neither too many nor too few.
fn write_leaf<S: PageStore>(store: &mut S, id: u64, b: Vec<u8>, prev: Option<Vec<u8>>, Ghost(x): Ghost<Job>, Ghost(s): Ghost<Seq<CellV>>) -> (r: Result<Up, S::Err>)
    requires
        old(store).wf(),
        x.ok(),
        x.t.leaf,
        id == x.t.id,
        x.p == old(store).pages(),
        b@ == enc(true, s),
        b@.len() == PAGE,
        MIN_FILL <= size(s) <= CAP,
        nwf(true, s, x.t.kids, x.h, x.lo, x.hi),
        forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(true, s, x.t.kids, k, v) <==> x.after(k, v),
        forall|y: u64| #[trigger] fof(x.t.kids)(y) ==> x.p.contains_key(y),
        x.was(prev),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 1,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    match store.write(id, b) {
        Err(e) => {
            proof {
                lemma_kept_but(x.p, store.pages(), id, of(x.t));
            }
            Err(e)
        },
        Ok(_) => {
            let ghost ts = trees(id, true, s, x.t.kids, Out::One(None));
            let up = Up { prev, leaf: true, out: Out::One(None), ts: Ghost(ts) };
            proof {
                lemma_finish(true, s, x.t.kids, x, x.p, store.pages(), up);
            }
            Ok(up)
        },
    }
}

/// The job at a leaf that is to be cut or joined with a neighbour.
fn rewrite_leaf<S: PageStore>(store: &mut S, id: u64, c: &Node, key: &[u8], val: Option<Vec<u8>>, i: usize, hit: bool, prev: Option<Vec<u8>>, Ghost(x): Ghost<Job>) -> (r: Result<
    Up,
    S::Err,
>)
    requires
        old(store).wf(),
        x.ok(),
        x.t.leaf,
        id == x.t.id,
        x.p == old(store).pages(),
        c.ok(),
        c.leaf,
        c.c@ == x.t.cells,
        x.key == key@,
        x.val == opt(val),
        place(c.c@, i as int, i + (if hit { 1int } else { 0 }), key@),
        x.was(prev),
        forall|y: u64| #[trigger] fof(x.t.kids)(y) ==> x.p.contains_key(y),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 3,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost c0 = c.c@;
    let ghost j = i + (if hit { 1int } else { 0 });
    proof {
        lemma_wf(x.t, x.h, x.lo, x.hi, false);
        lemma_leaf(i as int, j, x);
    }
    let mut d = c.cells();
    if hit {
        let _ = d.remove(i);
    }
    let mut last = false;
    if let Some(v) = val {
        last = i == d.v.len();
        d.insert(i, Cell { k: copy(key), v });
    }
    assert(d@ =~= splice(c0, i as int, j, entry(x.key, x.val)));
    finish(store, id, true, d, last, prev, Ghost(x), Ghost(x.t.kids))
}

/// The job at a leaf. As long as the page is neither too full nor too empty afterwards its bytes are moved as they are, and nothing is decoded.
pub fn update_leaf<S: PageStore>(store: &mut S, id: u64, c: &Node, key: &[u8], val: Option<Vec<u8>>, Ghost(x): Ghost<Job>) -> (r: Result<
    Up,
    S::Err,
>)
    requires
        old(store).wf(),
        x.ok(),
        x.t.leaf,
        id == x.t.id,
        x.p == old(store).pages(),
        c.ok(),
        c.leaf,
        c.c@ == x.t.cells,
        x.key == key@,
        x.val == opt(val),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 3,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost c0 = c.c@;
    proof {
        lemma_wf(x.t, x.h, x.lo, x.hi, false);
    }
    let (i, hit, at, at2) = c.place(key);
    let ghost j = if hit { i + 1 } else { i as int };
    let prev = if hit {
        let (k, v) = c.lens(at, Ghost(i as int));
        let p = copy(c.val(at, k, v, Ghost(i as int)));
        assert(c0[i as int] == (CellV { k: key@, v: p@ }));
        Some(p)
    } else {
        assert forall|v: Bytes| !#[trigger] has_kv(x.t, x.key, v) by {
            lemma_lex_irrefl(key@);
            if has_cell(c0, x.key, v) {
                let m = choose|m: int| 0 <= m < c0.len() && #[trigger] c0[m] == (CellV { k: x.key, v });
                assert(m < i || lex_lt(key@, c0[m].k));
            }
        }
        if val.is_none() {
            let ghost ts = seq![x.t];
            let up = Up { prev: None, leaf: true, out: Out::One(None), ts: Ghost(ts) };
            proof {
                lemma_miss(x, up);
            }
            return Ok(up);
        }
        None
    };
    let end = c.end(i, at);
    let ghost s = splice(c0, i as int, j, entry(x.key, x.val));
    proof {
        lemma_leaf(i as int, j, x);
        let a = fof(x.t.kids);
        assert forall|y: u64| #[trigger] a(y) implies x.p.contains_key(y) by {
            lemma_fowned(x.t.kids, x.p, y);
        }
        lemma_leaf_size(c0, i as int, j, x.key, x.val);
    }
    let new = match &val {
        Some(v) => 4 + key.len() + v.len(),
        None => 0,
    };
    let n = end - 4 - (at2 - at) + new;
    assert(n == size(s));
    if MIN_FILL <= n && n <= CAP {
        let b = c.spliced(key, &val, hit, at, at2, end, Ghost(i as int), Ghost(j));
        write_leaf(store, id, b, prev, Ghost(x), Ghost(s))
    } else {
        rewrite_leaf(store, id, c, key, val, i, hit, prev, Ghost(x))
    }
}

// Children of an inner node.

/// The parent's cells for the trees that stand in one child's place.
pub open spec fn cells_for(id: u64, out: Out, lo: Bytes) -> Seq<CellV> {
    match out {
        Out::One(_) => seq![CellV { k: lo, v: ptr(id) }],
        Out::Two { k, id: id2, m } => seq![CellV { k: lo, v: ptr(id) }, CellV { k: k@, v: ptr(id2) }],
    }
}

pub proof fn lemma_grown_fwf(ts: Seq<Tree>, id: u64, out: Out, h: nat, lo: Bytes, hi: Option<Bytes>)
    requires
        grown(ts, id, out, h, lo, hi),
        out is One ==> size(ts[0].cells) >= MIN_FILL,
        lo.len() <= MAX_KEY,
        hi matches Some(x) ==> lex_lt(lo, x),
    ensures
        fwf(cells_for(id, out, lo), ts, h, lo, hi),
{
    let g = cells_for(id, out, lo);
    lemma_le_len(id as nat, 8);
    match out {
        Out::One(_) => {
            lemma_wf(ts[0], h, lo, hi, false);
            lemma_wf(ts[0], h, lo, hi, true);
            assert(kid_ok(g, ts, 0, h, hi));
        },
        Out::Two { k, id: id2, m } => {
            lemma_le_len(id2 as nat, 8);
            assert(kid_ok(g, ts, 0, h, hi));
            assert(kid_ok(g, ts, 1, h, hi));
            assert forall|i: int| 0 <= i < g.len() implies #[trigger] kid_ok(g, ts, i, h, hi) by {
                assert(i == 0 || i == 1);
            }
        },
    }
}

/// The job of child `i`.
pub open spec fn kid_job(x: Job, i: int) -> Job {
    Job { t: x.t.kids[i], h: (x.h - 1) as nat, lo: x.t.cells[i].k, hi: end(x.t.cells, i, x.hi), ..x }
}

pub proof fn lemma_kid_job(x: Job, i: int)
    requires
        x.ok(),
        !x.t.leaf,
        0 <= i < x.t.cells.len(),
        lex_le(x.t.cells[i].k, x.key),
        i + 1 < x.t.cells.len() ==> lex_lt(x.key, x.t.cells[i + 1].k),
    ensures
        x.h > 0,
        x.t.kids.len() == x.t.cells.len(),
        fwf(x.t.cells, x.t.kids, (x.h - 1) as nat, x.lo, x.hi),
        kid_job(x, i).ok(),
        wf(x.t.kids[i], (x.h - 1) as nat, x.t.cells[i].k, end(x.t.cells, i, x.hi), true),
        x.t.cells[i].v == ptr(x.t.kids[i].id),
        kid_job(x, i).hi matches Some(e) ==> lex_lt(x.t.cells[i].k, e),
{
    let (c, kids, g) = (x.t.cells, x.t.kids, (x.h - 1) as nat);
    lemma_wf(x.t, x.h, x.lo, x.hi, false);
    assert(kid_ok(c, kids, i, g, x.hi));
    assert(cell_ok(false, c[i]));
    let t = kids[i];
    lemma_wf(t, g, c[i].k, end(c, i, x.hi), true);
    lemma_wf(t, g, c[i].k, end(c, i, x.hi), false);
    assert(stored(t, x.p));
    if !t.leaf && t.cells.len() < 2 {
        assert(cell_ok(false, t.cells[0]));
        assert(t.cells =~= seq![t.cells[0]]);
        lemma_size_one(t.cells[0]);
    }
    if c[i].k != x.key {
        if let Some(e) = end(c, i, x.hi) {
            lemma_lex_trans(c[i].k, x.key, e);
        }
    }
}

/// Child `i` went through its job: what that means for the parent.
pub proof fn lemma_kid_done(x: Job, i: int, p1: Pages, up: Up)
    requires
        x.ok(),
        !x.t.leaf,
        0 <= i < x.t.cells.len(),
        lex_le(x.t.cells[i].k, x.key),
        i + 1 < x.t.cells.len() ==> lex_lt(x.key, x.t.cells[i + 1].k),
        kid_job(x, i).done(p1, up),
    ensures
        ({
            let kids = splice(x.t.kids, i, i + 1, up.ts@);
            &&& fstored(kids, p1)
            &&& step(x.p, p1, fof(x.t.kids), fof(kids))
            &&& forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(kids, k, v) <==> x.after(k, v)
            &&& x.was(up.prev)
        }),
{
    let y = kid_job(x, i);
    let (c, kids, g) = (x.t.cells, x.t.kids, (x.h - 1) as nat);
    let ts = up.ts@;
    let n = splice(kids, i, i + 1, ts);
    lemma_kid_job(x, i);
    let w = kids.subrange(i, i + 1);
    assert(w =~= seq![kids[i]]);
    let (a, b) = (of(kids[i]), fof(w));
    assert forall|q: u64| #[trigger] b(q) <==> a(q) by {
        if a(q) {
            assert(has(w[0], q));
        }
    }
    lemma_step_ext(x.p, p1, a, fof(ts), b, fof(ts));
    lemma_splice_stored(kids, i, i + 1, ts, x.p, p1);
    assert forall|m: int, v: Bytes| 0 <= m < kids.len() && #[trigger] has_kv(kids[m], x.key, v) implies m == i by {
        lemma_kid_only(c, kids, g, x.lo, x.hi, i, m, x.key, v);
    }
    assert forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(n, k, v) <==> x.after(k, v) by {
        lemma_splice_kv(kids, i, i + 1, ts, k, v);
        assert(fhas_kv(ts, k, v) <==> y.after(k, v));
        if k != x.key && has_kv(x.t, k, v) {
            let m = choose|m: int| 0 <= m < kids.len() && has_kv(#[trigger] kids[m], k, v);
            assert(m == i || !(i <= m < i + 1));
        }
        if k != x.key && fhas_kv(n, k, v) {
            if fhas_kv(ts, k, v) {
                assert(has_kv(kids[i], k, v));
            }
        }
    }
    match up.prev {
        Some(o) => {
            assert(has_kv(kids[i], x.key, o@));
        },
        None => {
            assert forall|v: Bytes| !#[trigger] has_kv(x.t, x.key, v) by {
                if has_kv(x.t, x.key, v) {
                    let m = choose|m: int| 0 <= m < kids.len() && has_kv(#[trigger] kids[m], x.key, v);
                    assert(has_kv(kids[m], x.key, v));
                    assert(!has_kv(y.t, y.key, v));
                }
            }
        },
    }
}

/// Neighbours `l` and `l + 1` as one node's contents with two pages.
pub proof fn lemma_pair_stored(kids: Seq<Tree>, l: int, p: Pages)
    requires
        fstored(kids, p),
        0 <= l,
        l + 1 < kids.len(),
    ensures
        ({
            let (a, b) = (kids[l], kids[l + 1]);
            let j = a.kids + b.kids;
            &&& fstored(j, p)
            &&& a.id != b.id
            &&& !fhas(j, a.id)
            &&& !fhas(j, b.id)
            &&& p.contains_key(a.id)
            &&& p.contains_key(b.id)
            &&& stored(a, p)
            &&& stored(b, p)
            &&& fof(kids)(a.id)
            &&& fof(kids)(b.id)
            &&& forall|x: u64| fof(kids.subrange(l, l + 2))(x) <==> #[trigger] owner(a.id, Some(b.id), j)(x)
        }),
{
    let (a, b) = (kids[l], kids[l + 1]);
    let j = a.kids + b.kids;
    let n = a.kids.len() as int;
    assert(stored(a, p) && stored(b, p));
    assert forall|x: u64| !(#[trigger] has(a, x) && has(b, x)) by {
        assert(!(has(kids[l], x) && has(kids[l + 1], x)));
    }
    lemma_has(a, a.id);
    lemma_has(b, b.id);
    assert(has(kids[l], a.id));
    assert(has(kids[l + 1], b.id));
    lemma_has(a, b.id);
    lemma_has(b, a.id);
    lemma_fhas_cut(a.kids, b.kids, a.id);
    lemma_fhas_cut(a.kids, b.kids, b.id);
    assert forall|i: int| 0 <= i < j.len() implies stored(#[trigger] j[i], p) by {
        if i < n {
            assert(stored(a.kids[i], p));
        } else {
            assert(stored(b.kids[i - n], p));
        }
    }
    assert forall|i: int, m: int, x: u64| #![trigger has(j[i], x), has(j[m], x)] 0 <= i < m < j.len() implies !(has(j[i], x)
        && has(j[m], x)) by {
        if has(j[i], x) && has(j[m], x) {
            if m < n {
                assert(has(a.kids[i], x) && has(a.kids[m], x));
            } else if i >= n {
                assert(has(b.kids[i - n], x) && has(b.kids[m - n], x));
            } else {
                assert(has(a.kids[i], x) && has(b.kids[m - n], x));
                assert(has(a, x) && has(b, x));
            }
        }
    }
    let w = kids.subrange(l, l + 2);
    assert forall|x: u64| fof(w)(x) <==> #[trigger] owner(a.id, Some(b.id), j)(x) by {
        lemma_fhas2(w, x);
        lemma_has(a, x);
        lemma_has(b, x);
        lemma_fhas_cut(a.kids, b.kids, x);
    }
}

pub proof fn lemma_pair_kv(w: Seq<Tree>, k: Bytes, v: Bytes)
    requires
        w.len() == 2,
        w[0].leaf == w[1].leaf,
    ensures
        fhas_kv(w, k, v) <==> nhas_kv(w[0].leaf, w[0].cells + w[1].cells, w[0].kids + w[1].kids, k, v),
{
    let (a, b) = (w[0], w[1]);
    if a.leaf {
        let c = a.cells + b.cells;
        let n = a.cells.len() as int;
        if fhas_kv(w, k, v) {
            let q = choose|q: int| 0 <= q < w.len() && has_kv(#[trigger] w[q], k, v);
            let i = choose|i: int| 0 <= i < w[q].cells.len() && #[trigger] w[q].cells[i] == (CellV { k, v });
            assert(c[if q == 0 { i } else { i + n }] == (CellV { k, v }));
        }
        if has_cell(c, k, v) {
            let i = choose|i: int| 0 <= i < c.len() && #[trigger] c[i] == (CellV { k, v });
            if i < n {
                assert(a.cells[i] == c[i]);
                assert(has_kv(w[0], k, v));
            } else {
                assert(b.cells[i - n] == c[i]);
                assert(has_kv(w[1], k, v));
            }
        }
    } else {
        let c = a.kids + b.kids;
        let n = a.kids.len() as int;
        if fhas_kv(w, k, v) {
            let q = choose|q: int| 0 <= q < w.len() && has_kv(#[trigger] w[q], k, v);
            let i = choose|i: int| 0 <= i < w[q].kids.len() && has_kv(#[trigger] w[q].kids[i], k, v);
            let m = if q == 0 { i } else { i + n };
            assert(c[m] == w[q].kids[i]);
        }
        if fhas_kv(c, k, v) {
            let i = choose|i: int| 0 <= i < c.len() && has_kv(#[trigger] c[i], k, v);
            if i < n {
                assert(a.kids[i] == c[i]);
                assert(has_kv(w[0], k, v));
            } else {
                assert(b.kids[i - n] == c[i]);
                assert(has_kv(w[1], k, v));
            }
        }
    }
}

pub proof fn lemma_pair_done_kv(kids: Seq<Tree>, l: int, out: Out, k: Bytes, v: Bytes)
    requires
        0 <= l,
        l + 1 < kids.len(),
        kids[l].leaf == kids[l + 1].leaf,
        ({
            let (a, b) = (kids[l], kids[l + 1]);
            &&& !a.leaf ==> a.kids.len() == a.cells.len() && b.kids.len() == b.cells.len()
            &&& out matches Out::Two { k, id, m } ==> 0 < m@ < a.cells.len() + b.cells.len()
        }),
    ensures
        ({
            let (a, b) = (kids[l], kids[l + 1]);
            let ts = trees(a.id, a.leaf, a.cells + b.cells, a.kids + b.kids, out);
            fhas_kv(splice(kids, l, l + 2, ts), k, v) <==> fhas_kv(kids, k, v)
        }),
{
    let (a, b) = (kids[l], kids[l + 1]);
    let (c, j) = (a.cells + b.cells, a.kids + b.kids);
    let ts = trees(a.id, a.leaf, c, j, out);
    let w = kids.subrange(l, l + 2);
    assert(splice(kids, l, l + 2, w) =~= kids);
    lemma_splice_kv(kids, l, l + 2, ts, k, v);
    lemma_splice_kv(kids, l, l + 2, w, k, v);
    lemma_pair_kv(w, k, v);
    lemma_emit_kv(a.id, a.leaf, c, j, out, k, v);
}

/// The pair `l`, `l + 1` of `kids` went out as `out`: pages and meaning.
pub proof fn lemma_pair_done(kids: Seq<Tree>, l: int, out: Out, p1: Pages, p2: Pages)
    requires
        fstored(kids, p1),
        0 <= l,
        l + 1 < kids.len(),
        kids[l].leaf == kids[l + 1].leaf,
        ({
            let (a, b) = (kids[l], kids[l + 1]);
            &&& if a.leaf { a.kids.len() == 0 && b.kids.len() == 0 } else {
                a.kids.len() == a.cells.len() && b.kids.len() == b.cells.len()
            }
            &&& emitted(p1, p2, a.id, Some(b.id), a.leaf, a.cells + b.cells, out)
        }),
    ensures
        ({
            let (a, b) = (kids[l], kids[l + 1]);
            let ts = trees(a.id, a.leaf, a.cells + b.cells, a.kids + b.kids, out);
            let new = splice(kids, l, l + 2, ts);
            &&& fstored(new, p2)
            &&& step(p1, p2, fof(kids), fof(new))
            &&& forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(new, k, v) <==> fhas_kv(kids, k, v)
        }),
{
    let (a, b) = (kids[l], kids[l + 1]);
    let (c, j) = (a.cells + b.cells, a.kids + b.kids);
    let ts = trees(a.id, a.leaf, c, j, out);
    let w = kids.subrange(l, l + 2);
    let new = splice(kids, l, l + 2, ts);
    lemma_pair_stored(kids, l, p1);
    lemma_emit_stored(a.id, Some(b.id), a.leaf, c, j, out, p1, p2);
    let o = owner(a.id, Some(b.id), j);
    let f = fof(w);
    assert forall|x: u64| #[trigger] f(x) <==> o(x) by {}
    lemma_step_ext(p1, p2, o, fof(ts), f, fof(ts));
    lemma_splice_stored(kids, l, l + 2, ts, p1, p2);
    assert forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(new, k, v) <==> fhas_kv(kids, k, v) by {
        lemma_pair_done_kv(kids, l, out, k, v);
    }
}

/// The pair's joined contents, and what they become in the parent.
pub proof fn lemma_pair_join(c: Seq<CellV>, kids0: Seq<Tree>, i: int, u: Tree, l: int, h: nat, lo: Bytes, hi: Option<Bytes>)
    requires
        fwf(c, kids0, h, lo, hi),
        0 <= i < c.len(),
        l == i || l + 1 == i,
        0 <= l,
        l + 1 < c.len(),
        u.id == kids0[i].id,
        wf(u, h, c[i].k, end(c, i, hi), false),
        size(u.cells) < MIN_FILL,
    ensures
        ({
            let kids = splice(kids0, i, i + 1, seq![u]);
            let (a, b) = (kids[l], kids[l + 1]);
            &&& kids.len() == c.len()
            &&& kids0.len() == c.len()
            &&& size(a.cells) <= CAP
            &&& size(b.cells) <= CAP
            &&& MIN_FILL <= size(a.cells + b.cells) <= CAP + MAX_CELL
            &&& forall|m: int| 0 <= m < (a.cells + b.cells).len() ==> csz(#[trigger] (a.cells + b.cells)[m]) <= MAX_CELL
            &&& i == l ==> a == u
            &&& i == l + 1 ==> b == u
            &&& a.leaf == (h == 0)
            &&& b.leaf == (h == 0)
            &&& c[l].v == ptr(a.id)
            &&& c[l + 1].v == ptr(b.id)
            &&& nwf(a.leaf, a.cells + b.cells, a.kids + b.kids, h, c[l].k, end(c, l + 1, hi))
            &&& size(a.cells + b.cells) == size(a.cells) + size(b.cells)
            &&& c[l].k.len() <= MAX_KEY
            &&& end(c, l + 1, hi) matches Some(e) ==> lex_lt(c[l].k, e)
            &&& if a.leaf { a.kids.len() == 0 && b.kids.len() == 0 } else {
                a.kids.len() == a.cells.len() && b.kids.len() == b.cells.len()
            }
        }),
{
    let kids = splice(kids0, i, i + 1, seq![u]);
    lemma_splice_index(kids0, i, i + 1, seq![u]);
    let (a, b) = (kids[l], kids[l + 1]);
    let e = end(c, l + 1, hi);
    assert(kid_ok(c, kids0, l, h, hi));
    assert(kid_ok(c, kids0, l + 1, h, hi));
    let r = l + 1;
    lemma_wf(a, h, c[l].k, Some(c[r].k), l != i);
    lemma_wf(b, h, c[r].k, e, r != i);
    assert(cell_ok(false, c[l]));
    assert(lex_lt(c[l].k, c[r].k));
    assert(in_range(c[r].k, lo, hi));
    if l + 2 < c.len() {
        assert(lex_lt(c[r].k, c[l + 2].k));
        lemma_lex_trans(c[l].k, c[r].k, c[l + 2].k);
    } else if let Some(x) = hi {
        lemma_lex_trans(c[l].k, c[r].k, x);
    }
    lemma_join(a.leaf, a.cells, a.kids, b.cells, b.kids, h, c[l].k, c[r].k, e);
    lemma_size_add(a.cells, b.cells);
    let j = a.cells + b.cells;
    assert forall|m: int| 0 <= m < j.len() implies csz(#[trigger] j[m]) <= MAX_CELL by {
        assert(cell_ok(a.leaf, j[m]));
    }
}

/// The pair went out: the parent's cells and children.
pub proof fn lemma_pair_parent(c: Seq<CellV>, kids0: Seq<Tree>, i: int, u: Tree, l: int, h: nat, lo: Bytes, hi: Option<Bytes>, out: Out, p1: Pages, p2: Pages)
    requires
        fwf(c, kids0, h, lo, hi),
        0 <= i < c.len(),
        l == i || l + 1 == i,
        0 <= l,
        l + 1 < c.len(),
        u.id == kids0[i].id,
        wf(u, h, c[i].k, end(c, i, hi), false),
        size(u.cells) < MIN_FILL,
        ({
            let kids = splice(kids0, i, i + 1, seq![u]);
            let (a, b) = (kids[l], kids[l + 1]);
            emitted(p1, p2, a.id, Some(b.id), a.leaf, a.cells + b.cells, out)
        }),
    ensures
        ({
            let kids = splice(kids0, i, i + 1, seq![u]);
            let (a, b) = (kids[l], kids[l + 1]);
            let ts = trees(a.id, a.leaf, a.cells + b.cells, a.kids + b.kids, out);
            fwf(splice(c, l, l + 2, cells_for(a.id, out, c[l].k)), splice(kids, l, l + 2, ts), h, lo, hi)
        }),
{
    hide(fwf);
    hide(nwf);
    hide(wf);
    hide(emitted);
    let kids = splice(kids0, i, i + 1, seq![u]);
    let (a, b) = (kids[l], kids[l + 1]);
    let (j, k) = (a.cells + b.cells, a.kids + b.kids);
    let ts = trees(a.id, a.leaf, j, k, out);
    let e = end(c, l + 1, hi);
    lemma_pair_join(c, kids0, i, u, l, h, lo, hi);
    lemma_emit_shape(a.id, a.leaf, j, k, out, h, c[l].k, e, p1, p2, Some(b.id));
    lemma_grown_fwf(ts, a.id, out, h, c[l].k, e);
    lemma_splice_fwf(c, kids0, l, l + 2, cells_for(a.id, out, c[l].k), ts, h, lo, hi);
    lemma_splice_index(kids0, i, i + 1, seq![u]);
    assert(splice(kids0, l, l + 2, ts) =~= splice(kids, l, l + 2, ts));
}

pub proof fn lemma_two_key(id: u64, leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, out: Out, h: nat, lo: Bytes, hi: Option<Bytes>, p0: Pages, p1: Pages, spare: u64)
    requires
        nwf(leaf, c, kids, h, lo, hi),
        emitted(p0, p1, id, Some(spare), leaf, c, out),
    ensures
        out matches Out::Two { k, id: id2, m } ==> id2 == spare && k@.len() <= MAX_KEY,
{
    if out is Two {
        assert(cell_ok(leaf, c[out->m@]));
    }
}

/// The parent's cells `l`, `l + 1` after their children went out as `out`.
pub fn relink(c: &mut Cells, l: usize, out: Out, Ghost(idl): Ghost<u64>, Ghost(idr): Ghost<u64>)
    requires
        l + 1 < old(c)@.len(),
        old(c)@[l as int].v == ptr(idl),
        old(c)@[l + 1].v == ptr(idr),
        out matches Out::Two { k, id, m } ==> id == idr && k@.len() <= MAX_KEY,
    ensures
        final(c)@ == splice(old(c)@, l as int, l + 2, cells_for(idl, out, old(c)@[l as int].k)),
        size(final(c)@) <= size(old(c)@) + MAX_CELL,
{
    let ghost c0 = c@;
    let ghost g = cells_for(idl, out, c0[l as int].k);
    let ghost (x, y) = (c0[l as int], c0[l + 1]);
    proof {
        lemma_size_splice(c0, l as int, l + 2, g);
        assert(c0.subrange(l as int, l + 2) =~= seq![x] + seq![y]);
        lemma_size_add(seq![x], seq![y]);
        lemma_size_one(x);
        lemma_size_one(y);
        assert(g[0] == x);
    }
    assert(l + 1 < c.v.len());
    let cell = c.remove(l + 1);
    match out {
        Out::One(_) => {
            assert(g =~= seq![x]);
            assert(c@ =~= splice(c0, l as int, l + 2, g));
        },
        Out::Two { k, id: _, m: _ } => {
            let cell = Cell { k, v: cell.v };
            proof {
                lemma_le_len(idr as nat, 8);
                assert(cell@ == g[1]);
                assert(g =~= seq![x] + seq![g[1]]);
                lemma_size_add(seq![x], seq![g[1]]);
                lemma_size_one(g[1]);
            }
            c.insert(l + 1, cell);
            assert(c@ =~= splice(c0, l as int, l + 2, g));
        },
    }
}

/// Reads page `id`, which holds `s`, and puts its cells before (`left`) or after `cc`.
pub fn read_join<S: PageStore>(store: &mut S, id: u64, left: bool, cc: Cells, Ghost(s): Ghost<Tree>) -> (r: Result<Cells, S::Err>)
    requires
        old(store).wf(),
        stored(s, old(store).pages()),
        size(s.cells) <= CAP,
        id == s.id,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).reads() == old(store).reads() + 1,
        final(store).writes() == old(store).writes(),
        r matches Ok(j) ==> j@ == if left { s.cells + cc@ } else { cc@ + s.cells },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let page = store.read(id)?;
    let (_, mut x) = decode(&page, Ghost(s.leaf), Ghost(s.cells));
    if left {
        x.append(cc);
        Ok(x)
    } else {
        let mut y = cc;
        y.append(x);
        Ok(y)
    }
}

/// Joins the underfull child `i` (contents `cc`) with a neighbour, and writes the result out as one page or two.
pub fn rebalance<S: PageStore>(
    store: &mut S,
    c: &mut Cells,
    i: usize,
    cc: Cells,
    leaf: bool,
    Ghost(kids0): Ghost<Seq<Tree>>,
    Ghost(u): Ghost<Tree>,
    Ghost(h): Ghost<nat>,
    Ghost(lo): Ghost<Bytes>,
    Ghost(hi): Ghost<Option<Bytes>>,
) -> (r: Result<Ghost<Seq<Tree>>, S::Err>)
    requires
        old(store).wf(),
        fwf(old(c)@, kids0, h, lo, hi),
        i < old(c)@.len(),
        old(c)@.len() >= 2,
        u.id == kids0[i as int].id,
        wf(u, h, old(c)@[i as int].k, end(old(c)@, i as int, hi), false),
        cc@ == u.cells,
        size(cc@) < MIN_FILL,
        leaf == (h == 0),
        fstored(splice(kids0, i as int, i + 1, seq![u]), old(store).pages()),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 1,
        final(store).writes() <= old(store).writes() + 2,
        r is Err ==> kept(old(store).pages(), final(store).pages(), fof(splice(kids0, i as int, i + 1, seq![u]))),
        r matches Ok(kids) ==> {
            let k1 = splice(kids0, i as int, i + 1, seq![u]);
            &&& fwf(final(c)@, kids@, h, lo, hi)
            &&& size(final(c)@) <= size(old(c)@) + MAX_CELL
            &&& fstored(kids@, final(store).pages())
            &&& step(old(store).pages(), final(store).pages(), fof(k1), fof(kids@))
            &&& forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(kids@, k, v) <==> fhas_kv(k1, k, v)
        },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    hide(fwf);
    hide(nwf);
    hide(wf);
    hide(emitted);
    hide(stored);
    hide(fstored);
    hide(step);
    hide(has);
    hide(has_kv);
    let ghost p1 = store.pages();
    let ghost c0 = c@;
    let ghost kids = splice(kids0, i as int, i + 1, seq![u]);
    let l: usize = if i > 0 { i - 1 } else { 0 };
    let r = l + 1;
    let ghost (a, b) = (kids[l as int], kids[r as int]);
    let ghost j = a.cells + b.cells;
    proof {
        lemma_pair_join(c0, kids0, i as int, u, l as int, h, lo, hi);
        lemma_pair_stored(kids, l as int, p1);
        assert(c0[l as int] == c.v@[l as int]@);
        assert(c0[r as int] == c.v@[r as int]@);
    }
    let idl = ptr_get(&c.v[l].v, Ghost(a.id));
    let idr = ptr_get(&c.v[r].v, Ghost(b.id));
    let joined = if i > 0 {
        read_join(store, idl, true, cc, Ghost(a))?
    } else {
        read_join(store, idr, false, cc, Ghost(b))?
    };
    let out = match emit(store, idl, Some(idr), leaf, joined, false) {
        Err(e) => {
            proof {
                let (f, g) = (owner(idl, Some(idr), Seq::empty()), fof(kids));
                assert forall|x: u64| #[trigger] f(x) implies g(x) by {}
            }
            return Err(e);
        },
        Ok(out) => out,
    };
    let ghost new = splice(kids, l as int, l + 2, trees(a.id, a.leaf, j, a.kids + b.kids, out));
    proof {
        lemma_pair_done(kids, l as int, out, p1, store.pages());
        lemma_pair_parent(c0, kids0, i as int, u, l as int, h, lo, hi, out, p1, store.pages());
        lemma_two_key(a.id, a.leaf, j, a.kids + b.kids, out, h, c0[l as int].k, end(c0, l + 1, hi), p1, store.pages(), b.id);
    }
    relink(c, l, out, Ghost(a.id), Ghost(b.id));
    Ok(Ghost(new))
}

pub proof fn lemma_in_place_wf(x: Job, i: int, p1: Pages, kup: Up)
    requires
        x.ok(),
        !x.t.leaf,
        0 <= i < x.t.cells.len(),
        lex_le(x.t.cells[i].k, x.key),
        i + 1 < x.t.cells.len() ==> lex_lt(x.key, x.t.cells[i + 1].k),
        kid_job(x, i).done(p1, kup),
        kup.out == Out::One(None),
    ensures
        wf(Tree { kids: splice(x.t.kids, i, i + 1, kup.ts@), ..x.t }, x.h, x.lo, x.hi, false),
{
    hide(stored);
    let (c, g) = (x.t.cells, (x.h - 1) as nat);
    let t = Tree { kids: splice(x.t.kids, i, i + 1, kup.ts@), ..x.t };
    let u = kup.ts@[0];
    let (lo, hi) = (c[i].k, end(c, i, x.hi));
    let gc = cells_for(u.id, kup.out, lo);
    lemma_kid_job(x, i);
    lemma_wf(x.t.kids[i], g, lo, hi, true);
    lemma_grown_fwf(kup.ts@, u.id, kup.out, g, lo, hi);
    lemma_splice_fwf(c, x.t.kids, i, i + 1, gc, kup.ts@, g, x.lo, x.hi);
    assert(gc[0] == c[i]);
    assert(splice(c, i, i + 1, gc) =~= c);
    lemma_wf(x.t, x.h, x.lo, x.hi, false);
    lemma_wf(t, x.h, x.lo, x.hi, false);
}

pub proof fn lemma_in_place_stored(x: Job, kids: Seq<Tree>, p1: Pages)
    requires
        stored(x.t, x.p),
        fstored(kids, p1),
        step(x.p, p1, fof(x.t.kids), fof(kids)),
    ensures
        ({
            let ts = seq![Tree { kids, ..x.t }];
            fstored(ts, p1) && step(x.p, p1, of(x.t), fof(ts))
        }),
{
    let t = Tree { kids, ..x.t };
    let ts = seq![t];
    lemma_step_node(x.t, kids, x.p, p1);
    assert(stored(t, p1));
    let (a, b) = (owner(x.t.id, None, kids), fof(ts));
    assert forall|q: u64| #[trigger] b(q) <==> a(q) by {
        lemma_has(t, q);
        if has(t, q) {
            assert(has(ts[0], q));
        }
    }
    lemma_step_ext(x.p, p1, of(x.t), a, of(x.t), b);
}

/// The child was rewritten in its own page, and is full: the node's page stands.
pub proof fn lemma_kid_in_place(x: Job, i: int, p1: Pages, kup: Up, up: Up)
    requires
        x.ok(),
        !x.t.leaf,
        0 <= i < x.t.cells.len(),
        lex_le(x.t.cells[i].k, x.key),
        i + 1 < x.t.cells.len() ==> lex_lt(x.key, x.t.cells[i + 1].k),
        kid_job(x, i).done(p1, kup),
        kup.out == Out::One(None),
        up.prev == kup.prev,
        !up.leaf,
        up.out == Out::One(None),
        up.ts@ == seq![Tree { kids: splice(x.t.kids, i, i + 1, kup.ts@), ..x.t }],
    ensures
        x.done(p1, up),
{
    let kids = splice(x.t.kids, i, i + 1, kup.ts@);
    let t = up.ts@[0];
    lemma_kid_done(x, i, p1, kup);
    lemma_in_place_wf(x, i, p1, kup);
    lemma_in_place_stored(x, kids, p1);
    let ts = up.ts@;
    assert(ts =~= seq![t]);
    assert forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> x.after(k, v) by {
        assert(fhas_kv(kids, k, v) <==> x.after(k, v));
        assert(has_kv(t, k, v) <==> fhas_kv(kids, k, v));
        if has_kv(t, k, v) {
            assert(has_kv(ts[0], k, v));
        }
    }
}

/// Where the update of an inner node stands once child `i` is done.
pub open spec fn mid(x: Job, i: int, p1: Pages, kup: Up) -> bool {
    &&& x.ok()
    &&& !x.t.leaf
    &&& 0 <= i < x.t.cells.len()
    &&& lex_le(x.t.cells[i].k, x.key)
    &&& i + 1 < x.t.cells.len() ==> lex_lt(x.key, x.t.cells[i + 1].k)
    &&& kid_job(x, i).done(p1, kup)
}

/// The child is underfull: join it with a neighbour, then write this node.
#[allow(unused_variables)]
pub fn kid_under<S: PageStore>(
    store: &mut S,
    id: u64,
    mut c: Cells,
    i: usize,
    prev: Option<Vec<u8>>,
    kleaf: bool,
    cc: Cells,
    Ghost(x): Ghost<Job>,
    Ghost(kup): Ghost<Up>,
) -> (r: Result<Up, S::Err>)
    requires
        old(store).wf(),
        mid(x, i as int, old(store).pages(), kup),
        id == x.t.id,
        c@ == x.t.cells,
        kup.out == Out::One(Some(cc)),
        kup.prev == prev,
        kup.leaf == kleaf,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 1,
        final(store).writes() <= old(store).writes() + 5,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p1 = store.pages();
    let ghost g = (x.h - 1) as nat;
    let ghost u = kup.ts@[0];
    let ghost kids0 = x.t.kids;
    let ghost kids1 = splice(kids0, i as int, i + 1, seq![u]);
    let ghost y = kid_job(x, i as int);
    proof {
        assert(kup.ts@ =~= seq![u]);
        lemma_wf(x.t, x.h, x.lo, x.hi, false);
        lemma_kid_job(x, i as int);
        lemma_kid_done(x, i as int, p1, kup);
        lemma_wf(kids0[i as int], g, y.lo, y.hi, true);
    }
    match rebalance(store, &mut c, i, cc, kleaf, Ghost(kids0), Ghost(u), Ghost(g), Ghost(x.lo), Ghost(x.hi)) {
        Err(e) => {
            proof {
                lemma_step_node(x.t, kids1, x.p, p1);
                lemma_kept_trans(x.p, p1, store.pages(), of(x.t), owner(x.t.id, None, kids1), fof(kids1));
            }
            Err(e)
        },
        Ok(k2) => {
            let ghost kids2 = k2@;
            proof {
                lemma_step_trans(x.p, p1, store.pages(), fof(kids0), fof(kids1), fof(kids2));
                assert forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(false, c@, kids2, k, v) <==> x.after(k, v) by {
                    assert(fhas_kv(kids2, k, v) <==> fhas_kv(kids1, k, v));
                }
            }
            finish(store, id, false, c, false, prev, Ghost(x), Ghost(kids2))
        },
    }
}

pub proof fn lemma_cut_parent(x: Job, i: int, p1: Pages, kup: Up, cell: CellV)
    requires
        mid(x, i, p1, kup),
        kup.out matches Out::Two { k, id, m } && cell == (CellV { k: k@, v: ptr(id) }),
    ensures
        nwf(false, x.t.cells.insert(i + 1, cell), splice(x.t.kids, i, i + 1, kup.ts@), x.h, x.lo, x.hi),
        size(x.t.cells.insert(i + 1, cell)) <= CAP + MAX_CELL,
{
    hide(stored);
    hide(has_kv);
    let g = (x.h - 1) as nat;
    let c = x.t.cells;
    let kids = x.t.kids;
    let ts = kup.ts@;
    let y = kid_job(x, i);
    let gc = cells_for(y.t.id, kup.out, y.lo);
    lemma_wf(x.t, x.h, x.lo, x.hi, false);
    lemma_kid_job(x, i);
    assert(cell_ok(false, c[i]));
    lemma_grown_fwf(ts, y.t.id, kup.out, g, y.lo, y.hi);
    assert(cell_ok(false, gc[1]));
    lemma_splice_fwf(c, kids, i, i + 1, gc, ts, g, x.lo, x.hi);
    assert(gc[0] == c[i]);
    assert(gc[1] == cell);
    assert(gc =~= seq![c[i]] + seq![cell]);
    lemma_size_splice(c, i, i + 1, gc);
    assert(c.subrange(i, i + 1) =~= seq![c[i]]);
    lemma_size_add(seq![c[i]], seq![cell]);
    lemma_size_one(cell);
    assert(c.insert(i + 1, cell) =~= splice(c, i, i + 1, gc));
}

/// The child was cut in two: a cell for the new page, then write this node.
pub fn kid_cut<S: PageStore>(
    store: &mut S,
    id: u64,
    mut c: Cells,
    i: usize,
    prev: Option<Vec<u8>>,
    k: Vec<u8>,
    id2: u64,
    Ghost(x): Ghost<Job>,
    Ghost(kup): Ghost<Up>,
) -> (r: Result<Up, S::Err>)
    requires
        old(store).wf(),
        mid(x, i as int, old(store).pages(), kup),
        id == x.t.id,
        c@ == x.t.cells,
        kup.out matches Out::Two { k: k1, id: id1, m } && k1 == k && id1 == id2,
        kup.prev == prev,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 1,
        final(store).writes() <= old(store).writes() + 5,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p1 = store.pages();
    let ghost kids1 = splice(x.t.kids, i as int, i + 1, kup.ts@);
    let cell = Cell { k, v: ptr_of(id2) };
    proof {
        lemma_kid_done(x, i as int, p1, kup);
        lemma_cut_parent(x, i as int, p1, kup, cell@);
    }
    assert(i < c.v.len());
    let last = i + 1 == c.v.len();
    c.insert(i + 1, cell);
    proof {
        assert forall|k: Bytes, v: Bytes| #[trigger] nhas_kv(false, c@, kids1, k, v) <==> x.after(k, v) by {
            assert(fhas_kv(kids1, k, v) <==> x.after(k, v));
        }
    }
    finish(store, id, false, c, last, prev, Ghost(x), Ghost(kids1))
}

/// Puts (`Some`) or deletes (`None`) `key` in the tree at page `id`.
pub fn update<S: PageStore>(store: &mut S, id: u64, key: &[u8], val: Option<Vec<u8>>, Ghost(x): Ghost<Job>) -> (r: Result<
    Up,
    S::Err,
>)
    requires
        old(store).wf(),
        x.ok(),
        id == x.t.id,
        x.p == old(store).pages(),
        x.key == key@,
        x.val == opt(val),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 2 * x.h + 1,
        final(store).writes() <= old(store).writes() + 5 * x.h + 3,
        r matches Ok(up) ==> x.done(final(store).pages(), up),
        r is Err ==> kept(x.p, final(store).pages(), of(x.t)),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    decreases x.h,
{
    let ghost c0 = x.t.cells;
    proof {
        lemma_wf(x.t, x.h, x.lo, x.hi, false);
    }
    let page = store.read(id)?;
    let c = Node::new(page, Ghost(x.t.leaf), Ghost(c0));
    if c.leaf {
        return update_leaf(store, id, &c, key, val, Ghost(x));
    }
    let (n, at, _) = c.find(key);
    proof {
        assert(c0[0].k == x.lo);
        if n == 0 {
            lemma_lex_irrefl(x.key);
            if x.lo != x.key {
                lemma_lex_trans(x.key, x.lo, x.key);
            }
        }
    }
    let i = n - 1;
    let ghost kids0 = x.t.kids;
    let ghost g = (x.h - 1) as nat;
    let ghost y = kid_job(x, i as int);
    proof {
        lemma_kid_job(x, i as int);
    }
    let kid = c.kid(at, Ghost(i as int), Ghost(kids0[i as int].id));
    let up = match update(store, kid, key, val, Ghost(y)) {
        Err(e) => {
            proof {
                let (a, b) = (of(y.t), of(x.t));
                assert forall|q: u64| #[trigger] a(q) implies b(q) by {
                    assert(has(kids0[i as int], q));
                }
            }
            return Err(e);
        },
        Ok(up) => up,
    };
    let ghost p1 = store.pages();
    let ghost kup = up;
    let ghost kids1 = splice(kids0, i as int, i + 1, kup.ts@);
    let (prev, kleaf) = (up.prev, up.leaf);
    match up.out {
        Out::One(None) => {
            let ghost nt = seq![Tree { kids: kids1, ..x.t }];
            let up = Up { prev, leaf: false, out: Out::One(None), ts: Ghost(nt) };
            proof {
                lemma_kid_in_place(x, i as int, p1, kup, up);
            }
            Ok(up)
        },
        Out::One(Some(cc)) => {
            kid_under(store, id, c.cells(), i, prev, kleaf, cc, Ghost(x), Ghost(kup))
        },
        Out::Two { k, id: id2, m: _ } => {
            kid_cut(store, id, c.cells(), i, prev, k, id2, Ghost(x), Ghost(kup))
        },
    }
}

pub open spec fn opt(v: Option<Vec<u8>>) -> Option<Bytes> {
    match v {
        Some(b) => Some(b@),
        None => None,
    }
}

} // verus!
