//! A value too long for a leaf, on pages of its own: each holds the id of the next (0 in the last) and `DATA` bytes of the value,
//! the last one what is left and zeros. The length and the first page's id are kept elsewhere (`big`).
use crate::check::*;
use crate::node::*;
use crate::store::*;
use crate::tree::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// Bytes of the value in a page.
pub const DATA: usize = 4084;

/// The page of a chain with the bytes `d`, followed by page `next`.
pub open spec fn cpage(next: u64, d: Bytes) -> Bytes {
    ptr(next) + d + Seq::new((DATA - d.len()) as nat, |i: int| 0u8)
}

/// Pages a value of `n` bytes takes.
pub open spec fn pages_for(n: nat) -> nat {
    (n + DATA - 1) as nat / DATA as nat
}

/// The part of `v` in page `i`.
pub open spec fn piece(v: Bytes, i: int) -> Bytes {
    v.subrange(i * DATA, if (i + 1) * DATA <= v.len() { (i + 1) * DATA } else { v.len() as int })
}

pub open spec fn linked(p: Pages, ids: Seq<u64>, v: Bytes, i: int) -> bool {
    p.contains_key(ids[i]) && p[ids[i]] == cpage(if i + 1 < ids.len() { ids[i + 1] } else { 0 }, piece(v, i))
}

/// The pages `ids`, each once, hold `v`.
pub open spec fn chain(p: Pages, ids: Seq<u64>, v: Bytes) -> bool {
    &&& v.len() > 0
    &&& ids.len() == pages_for(v.len())
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> #[trigger] linked(p, ids, v, i)
}

pub open spec fn among(ids: Seq<u64>) -> spec_fn(u64) -> bool {
    |x: u64| ids.contains(x)
}

pub open spec fn nothing() -> spec_fn(u64) -> bool {
    |x: u64| false
}

pub proof fn lemma_cpage(next: u64, d: Bytes)
    requires
        d.len() <= DATA,
    ensures
        cpage(next, d).len() == PAGE,
        cpage(next, d).subrange(0, 8) == ptr(next),
        cpage(next, d).subrange(8, 8 + d.len() as int) == d,
        forall|i: int| 8 + d.len() <= i < PAGE ==> #[trigger] cpage(next, d)[i] == 0,
{
    lemma_le_len(next as nat, 8);
    let b = cpage(next, d);
    assert(b.subrange(0, 8) =~= ptr(next));
    assert(b.subrange(8, 8 + d.len() as int) =~= d);
}

proof fn lemma_ptr_inj(x: u64, y: u64)
    requires
        ptr(x) == ptr(y),
    ensures
        x == y,
{
    lemma_p256();
    lemma_le_inj(x as nat, y as nat, 8);
}

pub proof fn lemma_chain_owned(p: Pages, ids: Seq<u64>, v: Bytes)
    requires
        chain(p, ids, v),
    ensures
        forall|x: u64| #[trigger] ids.contains(x) ==> p.contains_key(x),
        ids.len() > 0,
{
    assert forall|x: u64| #[trigger] ids.contains(x) implies p.contains_key(x) by {
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
        assert(linked(p, ids, v, i));
    }
}

pub proof fn lemma_chain_frame(p: Pages, q: Pages, ids: Seq<u64>, v: Bytes)
    requires
        chain(p, ids, v),
        forall|x: u64| #[trigger] ids.contains(x) ==> same(p, q, x),
    ensures
        chain(q, ids, v),
{
    assert forall|i: int| 0 <= i < ids.len() implies #[trigger] linked(q, ids, v, i) by {
        assert(linked(p, ids, v, i));
        assert(ids.contains(ids[i]));
    }
}

/// The first page and the length determine the chain and the value.
pub proof fn lemma_chain_unique(p: Pages, a: Seq<u64>, b: Seq<u64>, v: Bytes, w: Bytes)
    requires
        chain(p, a, v),
        chain(p, b, w),
        a[0] == b[0],
        v.len() == w.len(),
    ensures
        a == b,
        v == w,
{
    assert(a.len() == b.len());
    lemma_chain_same(p, a, b, v, w, a.len() as int);
    assert(a =~= b);
    assert forall|j: int| 0 <= j < v.len() implies v[j] == w[j] by {
        let i = j / DATA as int;
        assert(linked(p, a, v, i) && linked(p, b, w, i));
        lemma_cpage(if i + 1 < a.len() { a[i + 1] } else { 0 }, piece(v, i));
        lemma_cpage(if i + 1 < b.len() { b[i + 1] } else { 0 }, piece(w, i));
        assert(piece(v, i) == piece(w, i));
        assert(piece(v, i)[j - i * DATA] == v[j]);
        assert(piece(w, i)[j - i * DATA] == w[j]);
    }
    assert(v =~= w);
}

proof fn lemma_chain_same(p: Pages, a: Seq<u64>, b: Seq<u64>, v: Bytes, w: Bytes, n: int)
    requires
        chain(p, a, v),
        chain(p, b, w),
        a[0] == b[0],
        v.len() == w.len(),
        0 <= n <= a.len(),
    ensures
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    decreases n,
{
    if n > 1 {
        lemma_chain_same(p, a, b, v, w, n - 1);
        assert(linked(p, a, v, n - 2) && linked(p, b, w, n - 2));
        lemma_cpage(a[n - 1], piece(v, n - 2));
        lemma_cpage(b[n - 1], piece(w, n - 2));
        lemma_ptr_inj(a[n - 1], b[n - 1]);
    }
}

// --- pages in bytes ---

/// A chain's page with `v[at..at + n]`.
fn page_of(next: u64, v: &Vec<u8>, at: usize, n: usize) -> (r: Vec<u8>)
    requires
        at + n <= v@.len(),
        n <= DATA,
    ensures
        r@ == cpage(next, v@.subrange(at as int, at + n)),
        r@.len() == PAGE,
{
    let ghost d = v@.subrange(at as int, at + n);
    let ghost want = cpage(next, d);
    let mut r = ptr_of(next);
    proof {
        lemma_cpage(next, d);
        lemma_le_len(next as nat, 8);
    }
    let len = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= DATA,
            at + n <= len == v@.len(),
            r@.len() == 8 + i,
            ptr(next).len() == 8,
            r@ == ptr(next) + v@.subrange(at as int, at + i),
        decreases n - i,
    {
        r.push(v[at + i]);
        i += 1;
        assert(r@ =~= ptr(next) + v@.subrange(at as int, at + i));
    }
    let ghost full = r@;
    while r.len() < PAGE
        invariant
            8 + n <= r@.len() <= PAGE,
            n <= DATA,
            full.len() == 8 + n,
            r@ == full + Seq::new((r@.len() - 8 - n) as nat, |i: int| 0u8),
        decreases PAGE - r@.len(),
    {
        let ghost r0 = r@;
        r.push(0);
        assert(r@ =~= full + Seq::new((r@.len() - 8 - n) as nat, |i: int| 0u8));
    }
    assert(r@ =~= want);
    r
}

/// The next page's id in a page of a chain.
fn next_of(b: &Vec<u8>, Ghost(next): Ghost<u64>, Ghost(d): Ghost<Bytes>) -> (r: u64)
    requires
        b@ == cpage(next, d),
        d.len() <= DATA,
    ensures
        r == next,
{
    proof {
        lemma_cpage(next, d);
    }
    let r = get_num(b, 0, 8).0;
    proof {
        lemma_ptr_inj(r, next);
    }
    r
}

/// Is this a page of a chain with `n` bytes of the value? And which page comes next.
fn parse_page(b: &Vec<u8>, n: usize) -> (r: Option<u64>)
    requires
        n <= DATA,
    ensures
        r matches Some(next) ==> b@.len() == PAGE && b@ == cpage(next, b@.subrange(8, 8 + n)),
        r is None ==> forall|next: u64, d: Bytes| d.len() == n ==> b@ != #[trigger] cpage(next, d),
{
    proof {
        assert forall|next: u64, d: Bytes| d.len() == n && b@ == #[trigger] cpage(next, d) implies b@.len() == PAGE && forall|i: int|
            8 + n <= i < PAGE ==> b@[i] == 0 by {
            lemma_cpage(next, d);
        }
    }
    if b.len() != PAGE {
        return None;
    }
    let mut i = 8 + n;
    while i < PAGE
        invariant
            8 + n <= i <= PAGE,
            b@.len() == PAGE,
            forall|j: int| 8 + n <= j < i ==> b@[j] == 0,
            forall|next: u64, d: Bytes| d.len() == n && b@ == #[trigger] cpage(next, d) ==> forall|i: int| 8 + n <= i < PAGE ==> b@[i] == 0,
        decreases PAGE - i,
    {
        if b[i] != 0 {
            return None;
        }
        i += 1;
    }
    let next = get_num(b, 0, 8).0;
    proof {
        let d = b@.subrange(8, 8 + n);
        lemma_cpage(next, d);
        lemma_le_len(next as nat, 8);
        assert forall|j: int| 0 <= j < PAGE implies b@[j] == cpage(next, d)[j] by {
            if j < 8 {
                assert(b@.subrange(0, 8)[j] == b@[j]);
                assert(cpage(next, d).subrange(0, 8)[j] == cpage(next, d)[j]);
            }
        }
        assert(b@ =~= cpage(next, d));
    }
    Some(next)
}

// --- chains ---

/// Pages `0..i` of a chain are there, and page `i` comes next.
spec fn led(p: Pages, ids: Seq<u64>, v: Bytes, i: int) -> bool {
    &&& ids.len() == i + 1
    &&& ids.no_duplicates()
    &&& forall|j: int| 0 <= j < i ==> #[trigger] linked(p, ids, v, j)
}

/// Writes `v` to fresh pages. An error leaves some of them allocated.
pub fn write_chain<S: PageStore>(store: &mut S, v: &Vec<u8>) -> (r: Result<(u64, Ghost<Seq<u64>>), S::Err>)
    requires
        old(store).wf(),
        v@.len() > 0,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 2 * pages_for(v@.len()),
        kept(old(store).pages(), final(store).pages(), nothing()),
        r matches Ok((at, ids)) ==> {
            &&& chain(final(store).pages(), ids@, v@)
            &&& ids@[0] == at
            &&& step(old(store).pages(), final(store).pages(), nothing(), among(ids@))
        },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p0 = store.pages();
    let ghost w0 = store.writes();
    let ghost all = pages_for(v@.len());
    let len = v.len();
    let first = store.alloc()?;
    let mut cur = first;
    let mut at: usize = 0;
    let ghost mut ids: Seq<u64> = seq![first];
    let ghost mut i: int = 0;
    proof {
        assert forall|x: u64| #[trigger] ids.contains(x) <==> x == first by {
            assert(ids[0] == first);
        }
    }
    while len - at > DATA
        invariant
            at == i * DATA,
            0 <= i,
            at < len,
            len == v@.len(),
            store.wf(),
            store.base() == old(store).base(),
            store.reads() == old(store).reads(),
            store.writes() == w0 + 2 * i + 1,
            w0 == old(store).writes(),
            p0 == old(store).pages(),
            all == pages_for(v@.len()),
            led(store.pages(), ids, v@, i),
            ids[0] == first,
            ids[i] == cur,
            step(p0, store.pages(), nothing(), among(ids)),
        decreases len - at,
    {
        let ghost p1 = store.pages();
        assert(among(ids)(cur));
        assert(kept(p0, store.pages(), nothing()));
        assert(i + 2 <= all);
        let next = match store.alloc() {
            Ok(x) => x,
            Err(e) => {
                return Err(e);
            },
        };
        let ghost p2 = store.pages();
        assert(!p1.contains_key(next));
        let b = page_of(next, v, at, DATA);
        let w = store.write(cur, b);
        let ghost p3 = store.pages();
        proof {
            assert(piece(v@, i) =~= v@.subrange(at as int, at + DATA));
            assert forall|x: u64| #[trigger] p0.contains_key(x) implies same(p0, p3, x) by {
                assert(same(p0, p1, x));
                assert(!among(ids)(x));
                assert(p2.remove(cur).contains_key(x) && p3.remove(cur)[x] == p2.remove(cur)[x]);
                assert(p3.remove(cur).contains_key(x));
            }
        }
        if let Err(e) = w {
            return Err(e);
        }
        proof {
            let ids2 = ids.push(next);
            assert forall|x: u64| #[trigger] ids2.contains(x) <==> ids.contains(x) || x == next by {
                if ids.contains(x) {
                    let j = choose|j: int| 0 <= j < ids.len() && ids[j] == x;
                    assert(ids2[j] == x);
                }
                assert(ids2[i + 1] == next);
            }
            assert(!ids.contains(next)) by {
                if ids.contains(next) {
                    assert(among(ids)(next));
                }
            }
            assert(ids2.no_duplicates()) by {
                assert forall|a: int, b: int| 0 <= a < b < ids2.len() implies ids2[a] != ids2[b] by {
                    if b == ids.len() {
                        assert(ids.contains(ids[a]));
                    }
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] linked(p3, ids2, v@, j) by {
                if j < i {
                    assert(linked(p1, ids, v@, j));
                    assert(ids[j] != ids[i]);
                }
            }
            assert forall|x: u64| #[trigger] among(ids2)(x) implies p3.contains_key(x) && !p0.contains_key(x) by {
                if ids.contains(x) {
                    assert(among(ids)(x));
                } else {
                    assert(p1.contains_key(x) || !p0.contains_key(x)) by {
                        if p0.contains_key(x) {
                            assert(same(p0, p1, x));
                        }
                    }
                }
            }
            assert forall|x: u64| #[trigger] p3.contains_key(x) implies among(ids2)(x) || p0.contains_key(x) by {
                if x != next {
                    assert(p1.contains_key(x));
                    assert(among(ids)(x) || p0.contains_key(x));
                }
            }
            ids = ids2;
            i = i + 1;
        }
        at += DATA;
        cur = next;
    }
    let ghost p1 = store.pages();
    let b = page_of(0, v, at, len - at);
    proof {
        assert(among(ids)(cur));
    }
    let w = store.write(cur, b);
    let ghost p3 = store.pages();
    proof {
        assert(all == i + 1);
        assert forall|x: u64| #[trigger] p0.contains_key(x) implies same(p0, p3, x) by {
            assert(same(p0, p1, x));
            assert(!among(ids)(x));
            assert(p1.remove(cur).contains_key(x) && p3.remove(cur)[x] == p1.remove(cur)[x]);
            assert(p3.remove(cur).contains_key(x));
        }
    }
    w?;
    proof {
        assert(piece(v@, i) =~= v@.subrange(at as int, len as int));
        assert forall|j: int| 0 <= j < ids.len() implies #[trigger] linked(p3, ids, v@, j) by {
            if j < i {
                assert(linked(p1, ids, v@, j));
                assert(ids[j] != ids[i]);
            }
        }
        assert forall|x: u64| #[trigger] among(ids)(x) implies p3.contains_key(x) && !p0.contains_key(x) by {}
        assert forall|x: u64| #[trigger] p3.contains_key(x) implies among(ids)(x) || p0.contains_key(x) by {
            assert(p1.contains_key(x));
        }
    }
    Ok((first, Ghost(ids)))
}

/// The value of `len` bytes that starts at page `at`.
pub fn read_chain<S: PageStore>(store: &mut S, at: u64, len: usize, Ghost(ids): Ghost<Seq<u64>>, Ghost(v): Ghost<Bytes>) -> (r: Result<Vec<u8>, S::Err>)
    requires
        old(store).wf(),
        chain(old(store).pages(), ids, v),
        ids[0] == at,
        v.len() == len,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).reads() <= old(store).reads() + pages_for(len as nat),
        final(store).writes() == old(store).writes(),
        r matches Ok(b) ==> b@ == v,
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let ghost r0 = store.reads();
    let mut out: Vec<u8> = Vec::new();
    let mut cur = at;
    let ghost mut i: int = 0;
    while out.len() < len
        invariant
            out@.len() == if i * DATA <= len { i * DATA } else { len as int },
            0 <= i <= ids.len(),
            i < ids.len() ==> cur == ids[i],
            out@ == v.take(out@.len() as int),
            v.len() == len,
            chain(p, ids, v),
            store.wf(),
            store.base() == old(store).base(),
            store.pages() == p,
            p == old(store).pages(),
            r0 == old(store).reads(),
            store.reads() == r0 + i,
            store.writes() == old(store).writes(),
        decreases len - out@.len(),
    {
        let have = out.len();
        let n = if len - have < DATA {
            len - have
        } else {
            DATA
        };
        proof {
            assert(linked(p, ids, v, i));
            assert(piece(v, i) =~= v.subrange(have as int, have + n));
        }
        let ghost next = if i + 1 < ids.len() { ids[i + 1] } else { 0 };
        let b = store.read(cur)?;
        proof {
            lemma_cpage(next, piece(v, i));
        }
        cur = next_of(&b, Ghost(next), Ghost(piece(v, i)));
        add_slice(&mut out, &b, 8, n);
        assert(out@ =~= v.take(have + n));
        proof {
            i = i + 1;
        }
    }
    assert(out@ =~= v);
    Ok(out)
}

/// Frees the pages of the value of `len` bytes that starts at page `at`, and gives back the value: each page is read once.
pub fn free_chain<S: PageStore>(store: &mut S, at: u64, len: usize, Ghost(ids): Ghost<Seq<u64>>, Ghost(v): Ghost<Bytes>) -> (r: Result<Vec<u8>, S::Err>)
    requires
        old(store).wf(),
        chain(old(store).pages(), ids, v),
        ids[0] == at,
        v.len() == len,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + pages_for(len as nat),
        final(store).writes() <= old(store).writes() + pages_for(len as nat),
        kept(old(store).pages(), final(store).pages(), among(ids)),
        r matches Ok(b) ==> b@ == v && step(old(store).pages(), final(store).pages(), among(ids), nothing()),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p0 = store.pages();
    let ghost (r0, w0) = (store.reads(), store.writes());
    let mut cur = at;
    let mut left = len;
    let mut out: Vec<u8> = Vec::new();
    let ghost mut i: int = 0;
    proof {
        lemma_chain_owned(p0, ids, v);
        assert forall|j: int| 0 <= j < ids.len() implies same(p0, p0, #[trigger] ids[j]) by {
            assert(ids.contains(ids[j]));
        }
    }
    while left > 0
        invariant
            left == if i * DATA <= len { len - i * DATA } else { 0 },
            0 <= i <= ids.len(),
            out@.len() == len - left,
            out@ == v.take(out@.len() as int),
            i < ids.len() ==> cur == ids[i],
            v.len() == len,
            chain(p0, ids, v),
            store.wf(),
            store.base() == old(store).base(),
            store.reads() == r0 + i,
            store.writes() == w0 + i,
            p0 == old(store).pages(),
            r0 == old(store).reads(),
            w0 == old(store).writes(),
            kept(p0, store.pages(), among(ids)),
            forall|j: int| i <= j < ids.len() ==> same(p0, store.pages(), #[trigger] ids[j]),
            forall|j: int| 0 <= j < i ==> !store.pages().contains_key(#[trigger] ids[j]),
            forall|x: u64| #[trigger] store.pages().contains_key(x) ==> p0.contains_key(x),
        decreases left,
    {
        let ghost p1 = store.pages();
        let ghost next = if i + 1 < ids.len() { ids[i + 1] } else { 0 };
        proof {
            assert(linked(p0, ids, v, i));
            assert(same(p0, p1, ids[i]));
            assert(ids.contains(cur));
        }
        let b = store.read(cur)?;
        let ghost follows = next;
        let next = next_of(&b, Ghost(next), Ghost(piece(v, i)));
        let n = if left < DATA {
            left
        } else {
            DATA
        };
        let ghost have = out@.len() as int;
        proof {
            assert(piece(v, i) =~= v.subrange(have, have + n));
            lemma_cpage(follows, piece(v, i));
        }
        add_slice(&mut out, &b, 8, n);
        assert(out@ =~= v.take(have + n));
        let f = store.free(cur);
        let ghost p2 = store.pages();
        proof {
            assert forall|x: u64| #[trigger] p1.contains_key(x) && x != cur implies same(p1, p2, x) by {
                assert(p1.remove(cur).contains_key(x));
                assert(p2.remove(cur).contains_key(x) && p2.remove(cur)[x] == p1.remove(cur)[x]);
            }
            assert forall|x: u64| #[trigger] p0.contains_key(x) && !among(ids)(x) implies same(p0, p2, x) by {
                assert(same(p0, p1, x));
            }
        }
        f?;
        proof {
            assert forall|j: int| i + 1 <= j < ids.len() implies same(p0, p2, #[trigger] ids[j]) by {
                assert(same(p0, p1, ids[j]));
                assert(ids[j] != ids[i]);
            }
            i = i + 1;
        }
        cur = next;
        left = if left > DATA {
            left - DATA
        } else {
            0
        };
    }
    proof {
        let q = store.pages();
        assert(i == ids.len());
        assert forall|x: u64| #[trigger] q.contains_key(x) implies p0.contains_key(x) && !among(ids)(x) by {
            if ids.contains(x) {
                let j = choose|j: int| 0 <= j < ids.len() && ids[j] == x;
                assert(!q.contains_key(ids[j]));
            }
        }
    }
    assert(v.take(len as int) =~= v);
    Ok(out)
}

/// The first pages of a chain, found on pages `a` offered; `cur` is next.
spec fn found(p: Pages, a: Seq<bool>, b: Seq<bool>, ids: Seq<u64>, v: Bytes, cur: u64) -> bool {
    &&& ids.no_duplicates()
    &&& taken(a, b, among(ids))
    &&& forall|j: int| #![trigger ids[j]]
        0 <= j < ids.len() ==> p.contains_key(ids[j]) && p[ids[j]] == cpage(if j + 1 < ids.len() { ids[j + 1] } else { cur }, piece(v, j))
}

proof fn lemma_found(p: Pages, a: Seq<bool>, b: Seq<bool>, ids: Seq<u64>, v: Bytes, cur: u64, next: u64, d: Bytes)
    requires
        found(p, a, b, ids, v, cur),
        v.len() == ids.len() * DATA,
        0 < d.len() <= DATA,
        yes(b, cur),
        p.contains_key(cur),
        p[cur] == cpage(next, d),
    ensures
        found(p, a, b.update(cur as int, false), ids.push(cur), v + d, next),
{
    let i = ids.len() as int;
    let (v2, ids2, b2) = (v + d, ids.push(cur), b.update(cur as int, false));
    assert(piece(v2, i) =~= d);
    assert forall|j: int| 0 <= j < i implies piece(v2, j) == piece(v, j) by {
        assert(piece(v2, j) =~= piece(v, j));
    }
    assert(!ids.contains(cur)) by {
        assert(!among(ids)(cur));
    }
    assert forall|x: u64| #[trigger] ids2.contains(x) <==> ids.contains(x) || x == cur by {
        if ids.contains(x) {
            let j = choose|j: int| 0 <= j < ids.len() && ids[j] == x;
            assert(ids2[j] == x);
        }
        assert(ids2[i] == cur);
    }
    assert(ids2.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < b < ids2.len() implies ids2[a] != ids2[b] by {
            if b == ids.len() {
                assert(ids.contains(ids[a]));
            }
        }
    }
    assert forall|j: int| #![trigger ids2[j]] 0 <= j < ids2.len() implies p.contains_key(ids2[j]) && p[ids2[j]] == cpage(
        if j + 1 < ids2.len() { ids2[j + 1] } else { next },
        piece(v2, j),
    ) by {
        if j < i {
            assert(ids2[j] == ids[j]);
        }
    }
    assert forall|x: u64| among(ids2)(x) implies #[trigger] yes(a, x) by {
        if x != cur {
            assert(among(ids)(x));
        }
    }
    assert forall|x: u64| #[trigger] yes(b2, x) <==> yes(a, x) && !among(ids2)(x) by {
        assert(yes(b, x) <==> yes(a, x) && !among(ids)(x));
    }
}

/// `w` is a chain for `u` from page `at` on, on pages `a` offers.
spec fn there(p: Pages, a: Seq<bool>, at: u64, len: nat, w: Seq<u64>, u: Bytes) -> bool {
    &&& chain(p, w, u)
    &&& w[0] == at
    &&& u.len() == len
    &&& forall|x: u64| #[trigger] w.contains(x) ==> yes(a, x)
}

/// Its page `i`, after the ones before it.
proof fn lemma_there(p: Pages, a: Seq<bool>, b: Seq<bool>, at: u64, len: nat, w: Seq<u64>, u: Bytes, i: int)
    requires
        there(p, a, at, len, w, u),
        0 <= i < w.len(),
        taken(a, b, among(w.take(i))),
    ensures
        yes(b, w[i]),
        linked(p, w, u, i),
        i * DATA < len,
        piece(u, i).len() == if len - i * DATA > DATA { DATA as int } else { len - i * DATA },
        (i + 1 < w.len()) == (len - i * DATA > DATA),
{
    assert(linked(p, w, u, i));
    assert(w.contains(w[i]));
    assert(yes(a, w[i]));
    if w.take(i).contains(w[i]) {
        let j = choose|j: int| 0 <= j < i && w.take(i)[j] == w[i];
        assert(w[j] == w[i]);
    }
    assert(!among(w.take(i))(w[i]));
}

/// Is there a value of `len` bytes from page `at` on, on pages `av` offers? They are taken out of `av`. `(w, u)` is it, if so.
pub fn check_chain<S: PageStore>(store: &mut S, at: u64, len: usize, av: &mut Vec<bool>, Ghost(w): Ghost<Seq<u64>>, Ghost(u): Ghost<Bytes>) -> (r:
    Result<Option<(Ghost<Seq<u64>>, Ghost<Bytes>)>, S::Err>)
    requires
        old(store).wf(),
        len > 0,
        forall|x: u64| #[trigger] yes(old(av)@, x) ==> old(store).pages().contains_key(x),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).writes() == old(store).writes(),
        final(av)@.len() == old(av)@.len(),
        r matches Ok(Some((ids, v))) ==> {
            &&& chain(old(store).pages(), ids@, v@)
            &&& ids@[0] == at
            &&& v@.len() == len
            &&& taken(old(av)@, final(av)@, among(ids@))
        },
        r is Ok && chain(old(store).pages(), w, u) && w[0] == at && u.len() == len && (forall|x: u64| #[trigger] w.contains(x) ==> yes(old(av)@, x))
            ==> r->Ok_0 is Some,
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let ghost a = av@;
    let ghost th = there(p, a, at, len as nat, w, u);
    let mut cur = at;
    let mut left = len;
    let ghost mut ids: Seq<u64> = Seq::empty();
    let ghost mut v: Bytes = Seq::empty();
    proof {
        assert(w.take(0) =~= ids);
    }
    while left > 0
        invariant
            left == if ids.len() * DATA <= len { len - ids.len() * DATA } else { 0 },
            ids.len() > 0 ==> (ids.len() - 1) * DATA < len,
            v.len() + left == len,
            store.wf(),
            store.base() == old(store).base(),
            store.pages() == p,
            p == old(store).pages(),
            a == old(av)@,
            av@.len() == a.len(),
            store.writes() == old(store).writes(),
            forall|x: u64| #[trigger] yes(a, x) ==> p.contains_key(x),
            ids.len() > 0 ==> ids[0] == at,
            ids.len() == 0 ==> cur == at,
            left == 0 ==> cur == 0 && ids.len() > 0,
            len > 0,
            found(p, a, av@, ids, v, cur),
            th == there(p, a, at, len as nat, w, u),
            th ==> ids == w.take(ids.len() as int) && ids.len() <= w.len() && (left > 0 ==> ids.len() < w.len() && cur == w[ids.len() as int]),
        decreases left,
    {
        let ghost b0 = av@;
        let ghost i = ids.len() as int;
        proof {
            if th {
                lemma_there(p, a, b0, at, len as nat, w, u, i);
            }
        }
        if cur >= av.len() as u64 {
            return Ok(None);
        }
        if !av[cur as usize] {
            return Ok(None);
        }
        assert(yes(b0, cur));
        let b = store.read(cur)?;
        av.set(cur as usize, false);
        let n = if left > DATA {
            DATA
        } else {
            left
        };
        let ghost wn = if i + 1 < w.len() { w[i + 1] } else { 0 };
        assert(th ==> b@ == cpage(wn, piece(u, i)) && piece(u, i).len() == n);
        let next = match parse_page(&b, n) {
            Some(x) => x,
            None => return Ok(None),
        };
        let ghost d = b@.subrange(8, 8 + n);
        proof {
            if th {
                lemma_cpage(next, d);
                lemma_cpage(wn, piece(u, i));
                lemma_ptr_inj(next, wn);
            }
        }
        if left <= DATA && next != 0 {
            return Ok(None);
        }
        proof {
            lemma_found(p, a, b0, ids, v, cur, next, d);
            if th {
                assert(ids.push(cur) =~= w.take(i + 1));
            }
            v = v + d;
            ids = ids.push(cur);
        }
        cur = next;
        left -= n;
    }
    proof {
        assert forall|j: int| 0 <= j < ids.len() implies #[trigger] linked(p, ids, v, j) by {
            assert(p.contains_key(ids[j]));
        }
    }
    Ok(Some((Ghost(ids), Ghost(v))))
}

} // verus!
