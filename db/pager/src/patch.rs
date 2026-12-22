//! What makes one page into the next, when that is shorter than the page: a list of pieces, each some bytes of the old page or new bytes.
//! The log has it in place of the page (`redo`).
use db_disk::crc::*;
use db_disk::page::PAGE;
#[cfg(verus_only)]
use crate::redo::{lemma_word, word};
use vstd::prelude::*;

verus! {

/// In place of where a piece begins in the old page: its bytes follow.
pub const NEW: u32 = 0xffff;

/// The first piece of `p`: where it is in the old page or `NEW`, and its length.
pub open spec fn piece(p: Seq<u8>) -> (int, int) {
    let w = word(p.subrange(0, 4)) as int;
    (w / 0x1_0000, w % 0x1_0000)
}

/// Bytes of `p` the first piece takes, if they are all there.
pub open spec fn taken(p: Seq<u8>) -> int {
    let (a, n) = piece(p);
    if a == NEW {
        4 + n
    } else {
        4
    }
}

/// The pieces of `p` one after the other. What is not there, in `p` or in `old`, is nothing.
pub open spec fn patched(old: Seq<u8>, p: Seq<u8>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() < 4 || p.len() < taken(p) {
        Seq::empty()
    } else {
        first(old, p) + patched(old, p.skip(taken(p)))
    }
}

/// The first piece of `p`.
pub open spec fn first(old: Seq<u8>, p: Seq<u8>) -> Seq<u8> {
    let (a, n) = piece(p);
    if a == NEW {
        p.subrange(4, 4 + n)
    } else if a + n <= old.len() {
        old.subrange(a, a + n)
    } else {
        Seq::empty()
    }
}

/// Where decoding is when it has `r` and `q` is left: one piece on.
proof fn lemma_on(old: Seq<u8>, r: Seq<u8>, q: Seq<u8>, all: Seq<u8>)
    requires
        r + patched(old, q) == all,
    ensures
        q.len() < 4 || q.len() < taken(q) ==> r == all,
        q.len() >= 4 && q.len() >= taken(q) ==> (r + first(old, q)) + patched(old, q.skip(taken(q))) == all,
{
    if q.len() < 4 || q.len() < taken(q) {
        assert(r + patched(old, q) =~= r);
    } else {
        assert((r + first(old, q)) + patched(old, q.skip(taken(q))) =~= r + patched(old, q));
    }
}

/// With the next piece it is too long, and so is the whole.
proof fn lemma_long(old: Seq<u8>, r: Seq<u8>, q: Seq<u8>, all: Seq<u8>)
    requires
        r + patched(old, q) == all,
        q.len() >= 4,
        q.len() >= taken(q),
        r.len() + first(old, q).len() > PAGE,
    ensures
        all.len() > PAGE,
{
}

/// `p` has whole pieces only.
spec fn pieces(p: Seq<u8>) -> bool
    decreases p.len(),
{
    p.len() == 0 || p.len() >= 4 && p.len() >= taken(p) && pieces(p.skip(taken(p)))
}

/// One more piece, `q`.
proof fn lemma_more(old: Seq<u8>, p: Seq<u8>, q: Seq<u8>)
    requires
        pieces(p),
    ensures
        patched(old, p + q) == patched(old, p) + patched(old, q),
        pieces(q) ==> pieces(p + q),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + q =~= q);
        assert(patched(old, p) + patched(old, q) =~= patched(old, q));
    } else {
        let t = taken(p);
        assert((p + q).subrange(0, 4) =~= p.subrange(0, 4));
        assert((p + q).skip(t) =~= p.skip(t) + q);
        lemma_more(old, p.skip(t), q);
        if piece(p).0 == NEW {
            assert((p + q).subrange(4, t) =~= p.subrange(4, t));
        }
        assert(patched(old, p + q) =~= patched(old, p) + patched(old, q));
    }
}

/// The page `p` makes of `old`; `None` if that is no page. It stops once it has too much, so whatever `p` says, it takes at most the room of three pages
/// and a run of new bytes that `p` itself has.
pub fn apply(old: &Vec<u8>, p: &[u8]) -> (r: Option<Vec<u8>>)
    requires
        old@.len() <= PAGE,
    ensures
        r matches Some(d) ==> d@ == patched(old@, p@) && d@.len() == PAGE,
        r is None ==> patched(old@, p@).len() != PAGE,
{
    hide(patched);
    let ghost all = patched(old@, p@);
    let mut r: Vec<u8> = Vec::with_capacity(PAGE);
    let mut i: usize = 0;
    assert(p@.skip(0) =~= p@);
    assert(r@ + all =~= all);
    while p.len() - i >= 4
        invariant
            old@.len() <= PAGE,
            r@.len() <= PAGE,
            i <= p@.len(),
            all == patched(old@, p@),
            r@ + patched(old@, p@.skip(i as int)) == all,
        decreases p@.len() - i,
    {
        let ghost (q, r0) = (p@.skip(i as int), r@);
        let w = read_le32(p, i);
        proof {
            assert(q.subrange(0, 4) =~= p@.subrange(i as int, i + 4));
            lemma_word(w);
            lemma_on(old@, r0, q, all);
        }
        let (a, n) = ((w / 0x1_0000) as usize, (w % 0x1_0000) as usize);
        assert(piece(q) == (a as int, n as int));
        i += 4;
        if a == NEW as usize {
            if p.len() - i < n {
                return if r.len() == PAGE { Some(r) } else { None };
            }
            if n > PAGE - r.len() {
                proof {
                    lemma_long(old@, r0, q, all);
                }
                return None;
            }
            r.extend_from_slice(vstd::slice::slice_subrange(p, i, i + n));
            assert(q.subrange(4, 4 + n) =~= p@.subrange(i as int, i + n));
            i += n;
        } else if a + n <= old.len() {
            if n > PAGE - r.len() {
                proof {
                    lemma_long(old@, r0, q, all);
                }
                return None;
            }
            r.extend_from_slice(vstd::slice::slice_subrange(old.as_slice(), a, a + n));
        }
        proof {
            assert(q.skip(taken(q)) =~= p@.skip(i as int));
            assert(r@ =~= r0 + first(old@, q));
        }
    }
    proof {
        lemma_on(old@, r@, p@.skip(i as int), all);
    }
    if r.len() == PAGE {
        Some(r)
    } else {
        None
    }
}

/// How many bytes of `new` from `i` on are those of `old` from `j` on.
fn alike(old: &Vec<u8>, new: &Vec<u8>, j: usize, i: usize) -> (n: usize)
    requires
        i <= new@.len(),
    ensures
        i + n <= new@.len(),
        n > 0 ==> j + n <= old@.len() && new@.subrange(i as int, i + n) == old@.subrange(j as int, j + n),
{
    if j >= old.len() {
        return 0;
    }
    let most = if new.len() - i < old.len() - j {
        new.len() - i
    } else {
        old.len() - j
    };
    let (c, d) = (old.len(), new.len());
    let mut n: usize = 0;
    while n < most && old[j + n] == new[i + n]
        invariant
            j < old@.len(),
            i <= new@.len(),
            n <= most <= new@.len() - i,
            most <= old@.len() - j,
            c == old@.len(),
            d == new@.len(),
            forall|k: int| 0 <= k < n ==> old@[j + k] == #[trigger] new@[i + k],
        decreases most - n,
    {
        n += 1;
    }
    proof {
        let (a, b) = (new@.subrange(i as int, i + n), old@.subrange(j as int, j + n));
        assert forall|k: int| 0 <= k < n implies a[k] == b[k] by {
            assert(new@[i + k] == old@[j + k]);
        }
        assert(a =~= b);
    }
    n
}

/// Bytes before the zeros at the end.
fn used(d: &Vec<u8>) -> (n: usize)
    ensures
        n <= d@.len(),
{
    let mut n = d.len();
    while n > 0 && d[n - 1] == 0
        invariant
            n <= d@.len(),
        decreases n,
    {
        n -= 1;
    }
    n
}

/// Adds the piece `a`, `n` to `p`, with the bytes `x` if they are new.
fn push_piece(p: &mut Vec<u8>, was: &Vec<u8>, a: usize, n: usize, x: &[u8])
    requires
        pieces(old(p)@),
        n <= PAGE,
        a == NEW ==> x@.len() == n,
        a != NEW ==> a + n <= was@.len() && a < NEW && x@.len() == 0,
    ensures
        pieces(final(p)@),
        final(p)@.len() == old(p)@.len() + 4 + x@.len(),
        patched(was@, final(p)@) == patched(was@, old(p)@) + if a == NEW {
            x@
        } else {
            was@.subrange(a as int, a + n)
        },
{
    let ghost p0 = p@;
    let w = a as u32 * 0x1_0000 + n as u32;
    push_le32(p, w);
    p.extend_from_slice(x);
    proof {
        let q = le32(w) + x@;
        assert(p@ =~= p0 + q);
        assert(q.subrange(0, 4) =~= le32(w));
        lemma_word(w);
        assert(piece(q) == (a as int, n as int));
        assert(taken(q) == q.len());
        assert(q.skip(taken(q)) =~= Seq::empty());
        assert(q.subrange(4, q.len() as int) =~= x@);
        reveal_with_fuel(pieces, 2);
        reveal_with_fuel(patched, 2);
        lemma_more(was@, p0, q);
        assert(patched(was@, q) =~= if a == NEW {
            x@
        } else {
            was@.subrange(a as int, a + n)
        });
    }
}

/// Fewer bytes than this alike are not worth a piece.
const WORTH: usize = 8;

/// What makes `new` of `old`, if it is found and shorter than a page. It looks for what is where it was, and for what moved because the used part of
/// the page grew or shrank before it: that is what one entry put in, taken out or changed does to a node of the tree.
pub fn diff(old: &Vec<u8>, new: &Vec<u8>) -> (r: Option<Vec<u8>>)
    requires
        old@.len() == PAGE,
        new@.len() == PAGE,
    ensures
        r matches Some(p) ==> p@.len() < PAGE && patched(old@, p@) == new@,
{
    let (u, v) = (used(old), used(new));
    let mut p: Vec<u8> = Vec::new();
    // what `p` makes, and from there what is new up to `i`
    let mut l: usize = 0;
    let mut i: usize = 0;
    assert(new@.take(0) =~= Seq::<u8>::empty());
    while i < PAGE
        invariant
            old@.len() == PAGE,
            new@.len() == PAGE,
            u <= PAGE,
            v <= PAGE,
            l <= i <= PAGE,
            pieces(p@),
            p@.len() < PAGE,
            patched(old@, p@) == new@.take(l as int),
        decreases PAGE - i,
    {
        let mut j = i;
        let mut n = alike(old, new, i, i);
        if u != v && i + u >= v {
            let k = i + u - v;
            let m = alike(old, new, k, i);
            if m > n {
                j = k;
                n = m;
            }
        }
        if n > 0 && (n >= WORTH || i + n == PAGE) {
            if p.len() + (i - l) + 8 >= PAGE {
                return None;
            }
            if l < i {
                push_piece(&mut p, old, NEW as usize, i - l, vstd::slice::slice_subrange(new.as_slice(), l, i));
                assert(new@.take(l as int) + new@.subrange(l as int, i as int) =~= new@.take(i as int));
            }
            push_piece(&mut p, old, j, n, &[]);
            assert(new@.take(i as int) + new@.subrange(i as int, i + n) =~= new@.take(i + n));
            i += n;
            l = i;
        } else {
            i += 1;
        }
    }
    if l < PAGE {
        if p.len() + (PAGE - l) + 4 >= PAGE {
            return None;
        }
        push_piece(&mut p, old, NEW as usize, PAGE - l, vstd::slice::slice_subrange(new.as_slice(), l, PAGE));
        assert(new@.take(l as int) + new@.subrange(l as int, PAGE as int) =~= new@);
    }
    assert(new@.take(PAGE as int) =~= new@);
    Some(p)
}

} // verus!
