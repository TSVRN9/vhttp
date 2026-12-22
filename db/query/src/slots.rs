//! Entries of any length under keys that the map takes. What an index says of a row, `e`, is a key itself when it has at most `CUT`
//! bytes. A longer one goes where SQLite has overflow pages: its first `CUT` bytes and a hash make the key, its other bytes, the
//! `tail`, are in the value, with the tails of all entries that have the same key. So nothing depends on the hash but how long a
//! value gets, and the keys keep the order of the entries up to the cut.
use crate::codec::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::sort::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// How much of an entry is in its key. With the names of the table and the index (`sem::MAX_NAME`) and the hash a key stays under the
/// 511 bytes that `db/btree` takes.
pub const CUT: usize = 232;

/// Where an entry is: the key, and the tail in the list that the value is.
pub type Spot = (Bytes, Bytes);

pub open spec fn mix(h: u64, b: u8) -> u64 {
    vstd::wrapping::u64_specs::wrapping_mul(h ^ (b as u64), 0x100_0000_01b3)
}

/// FNV-1a.
pub open spec fn digest(s: Bytes) -> u64
    decreases s.len(),
{
    if s.len() == 0 {
        0xcbf2_9ce4_8422_2325
    } else {
        mix(digest(s.drop_last()), s.last())
    }
}

/// The part of an entry that is in the key.
pub open spec fn front(e: Bytes) -> Bytes {
    if e.len() <= CUT {
        e
    } else {
        e.take(CUT as int)
    }
}

/// Where the entry `e` under the head `h` is, if `by` is what is hashed.
pub open spec fn spot(h: Bytes, e: Bytes, by: Bytes) -> Spot {
    if e.len() <= CUT {
        (h + e, Seq::empty())
    } else {
        (h + (e.take(CUT as int) + enc_val(Val::Int(digest(by) as i64))), e.skip(CUT as int))
    }
}

pub open spec fn rising_tails(ts: Seq<Bytes>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ts.len() ==> bytes_lt(#[trigger] ts[i], #[trigger] ts[j])
}

pub open spec fn texts(ts: Seq<Bytes>) -> SRow {
    ts.map_values(|t: Bytes| Val::Text(t))
}

/// The value for the tails `ts`: nothing for an entry that is all in its key.
pub open spec fn enc_tails(ts: Seq<Bytes>) -> Bytes {
    if ts == seq![Seq::<u8>::empty()] {
        Seq::empty()
    } else {
        enc_vals(texts(ts))
    }
}

/// The value `v` lists the tails that `has` puts under the key `b`, in order.
pub open spec fn lists(v: Bytes, b: Bytes, has: spec_fn(Spot) -> bool, ts: Seq<Bytes>) -> bool {
    &&& ts.len() > 0
    &&& rising_tails(ts)
    &&& v == enc_tails(ts)
    &&& forall|t: Bytes| #[trigger] ts.contains(t) <==> has((b, t))
}

/// `m` has the entries of `has`, and nothing else.
pub open spec fn holds_spots(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool) -> bool {
    &&& forall|b: Bytes| #[trigger] m.dom().contains(b) ==> exists|ts: Seq<Bytes>| #[trigger] lists(m[b], b, has, ts)
    &&& forall|b: Bytes, t: Bytes| #[trigger] has((b, t)) ==> m.dom().contains(b)
}

/// Under one key there are only entries with a tail, or one without.
pub open spec fn apart(has: spec_fn(Spot) -> bool, s: Spot) -> bool {
    forall|t: Bytes| #[trigger] has((s.0, t)) ==> (t.len() == 0 <==> s.1.len() == 0)
}

pub open spec fn with_spot(has: spec_fn(Spot) -> bool, s: Spot) -> spec_fn(Spot) -> bool {
    |x: Spot| has(x) || x == s
}

pub open spec fn but_spot(has: spec_fn(Spot) -> bool, s: Spot) -> spec_fn(Spot) -> bool {
    |x: Spot| has(x) && x != s
}

// ---- spots ----

pub proof fn lemma_int_len(i: i64)
    ensures
        enc_val(Val::Int(i)).len() == 9,
{
    lemma_be_len(off(i), 8);
}

/// The key and the tail together tell the entry.
pub proof fn lemma_spot_back(h: Bytes, e: Bytes, by: Bytes, f: Bytes, by2: Bytes)
    requires
        spot(h, e, by) == spot(h, f, by2),
    ensures
        e == f,
{
    let (a, b) = (spot(h, e, by), spot(h, f, by2));
    lemma_int_len(digest(by) as i64);
    lemma_int_len(digest(by2) as i64);
    assert(a.0.skip(h.len() as int) =~= if e.len() <= CUT { e } else { e.take(CUT as int) + enc_val(Val::Int(digest(by) as i64)) });
    assert(b.0.skip(h.len() as int) =~= if f.len() <= CUT { f } else { f.take(CUT as int) + enc_val(Val::Int(digest(by2) as i64)) });
    assert(e.len() <= CUT <==> f.len() <= CUT);
    if e.len() > CUT {
        let (x, y) = (a.0.skip(h.len() as int), b.0.skip(h.len() as int));
        assert(x.take(CUT as int) =~= e.take(CUT as int));
        assert(y.take(CUT as int) =~= f.take(CUT as int));
        assert(e =~= e.take(CUT as int) + e.skip(CUT as int));
        assert(f =~= f.take(CUT as int) + f.skip(CUT as int));
    }
}

/// What a key under the head `h` says of its entry.
pub proof fn lemma_spot_key(h: Bytes, e: Bytes, by: Bytes)
    ensures
        ({
            let (k, t) = spot(h, e, by);
            let s = k.skip(h.len() as int);
            &&& k == h + s
            &&& k.len() <= h.len() + CUT + 9
            &&& e.len() <= CUT <==> t.len() == 0
            &&& e.len() <= CUT <==> s.len() <= CUT
            &&& s.len() <= CUT ==> e == s
            &&& s.len() > CUT ==> e == s.take(CUT as int) + t
            &&& front(s) == front(e)
        }),
{
    let (k, t) = spot(h, e, by);
    let s = k.skip(h.len() as int);
    lemma_int_len(digest(by) as i64);
    assert(k =~= h + s);
    if e.len() <= CUT {
        assert(s =~= e);
    } else {
        assert(s =~= e.take(CUT as int) + enc_val(Val::Int(digest(by) as i64)));
        assert(s.take(CUT as int) =~= e.take(CUT as int));
        assert(e =~= s.take(CUT as int) + t);
    }
}

// ---- order up to the cut ----

/// Every string that starts with `c` is before `s`.
pub open spec fn before(c: Bytes, s: Bytes) -> bool
    decreases c.len(),
{
    c.len() > 0 && s.len() > 0 && (c[0] < s[0] || (c[0] == s[0] && before(c.skip(1), s.skip(1))))
}

pub proof fn lemma_before_lt(c: Bytes, z: Bytes, s: Bytes)
    requires
        before(c, s),
    ensures
        bytes_lt(c + z, s),
    decreases c.len(),
{
    assert((c + z)[0] == c[0]);
    assert((c + z).skip(1) =~= c.skip(1) + z);
    if c[0] == s[0] {
        lemma_before_lt(c.skip(1), z, s.skip(1));
    }
}

pub proof fn lemma_not_before(c: Bytes, s: Bytes) -> (z: Bytes)
    requires
        !before(c, s),
    ensures
        !bytes_lt(c + z, s),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(c + s =~= s);
        lemma_bytes_eq(s, s);
        s
    } else if s.len() == 0 || c[0] > s[0] {
        assert((c + s)[0] == c[0]);
        s
    } else {
        let z = lemma_not_before(c.skip(1), s.skip(1));
        assert((c + z)[0] == c[0]);
        assert((c + z).skip(1) =~= c.skip(1) + z);
        z
    }
}

pub proof fn lemma_before_mono(c: Bytes, s: Bytes, t: Bytes)
    requires
        before(c, s),
        bytes_cmp(s, t) != Ordering::Greater,
    ensures
        before(c, t),
{
    if !before(c, t) {
        let z = lemma_not_before(c, t);
        lemma_before_lt(c, z, s);
        lemma_bytes_trans(c + z, s, t);
    }
}

/// A string of at most `n` bytes is compared with `n` bytes at most.
proof fn lemma_take_cmp(c: Bytes, s: Bytes, n: nat)
    requires
        c.len() <= n <= s.len(),
    ensures
        before(c, s) <==> before(c, s.take(n as int)),
        bytes_cmp(c, s) != Ordering::Greater <==> bytes_cmp(c, s.take(n as int)) != Ordering::Greater,
    decreases c.len(),
{
    if c.len() > 0 {
        let t = s.take(n as int);
        assert(t[0] == s[0]);
        assert(t.skip(1) =~= s.skip(1).take(n - 1));
        lemma_take_cmp(c.skip(1), s.skip(1), (n - 1) as nat);
    }
}

/// What has been cut does not see the difference between an entry and its key.
pub proof fn lemma_cut_cmp(c: Bytes, s: Bytes, e: Bytes)
    requires
        c.len() <= CUT,
        front(s) == front(e),
    ensures
        before(c, s) <==> before(c, e),
        bytes_cmp(c, s) != Ordering::Greater <==> bytes_cmp(c, e) != Ordering::Greater,
{
    if s.len() > CUT {
        lemma_take_cmp(c, s, CUT as nat);
    }
    if e.len() > CUT {
        lemma_take_cmp(c, e, CUT as nat);
    }
}

pub proof fn lemma_cut_first(e: Bytes)
    ensures
        front(e).len() <= CUT,
        bytes_cmp(front(e), e) != Ordering::Greater,
        exists|z: Bytes| e == #[trigger] (front(e) + z),
{
    let c = front(e);
    let z = e.skip(c.len() as int);
    assert(e =~= c + z);
    lemma_prefix(c, Seq::empty(), z);
    assert(c + Seq::<u8>::empty() =~= c);
}

pub fn before_exec(c: &Vec<u8>, s: &Vec<u8>, p: usize) -> (r: bool)
    requires
        p <= s@.len(),
    ensures
        r == before(c@, s@.skip(p as int)),
{
    let ghost t = s@.skip(p as int);
    let mut i = 0;
    assert(c@.skip(0) =~= c@);
    assert(t.skip(0) =~= t);
    while i < c.len()
        invariant
            i <= c@.len(),
            p + i <= s@.len(),
            t == s@.skip(p as int),
            before(c@, t) == before(c@.skip(i as int), t.skip(i as int)),
        decreases c@.len() - i,
    {
        if i >= s.len() - p {
            return false;
        }
        let (a, b) = (c[i], s[p + i]);
        assert(c@.skip(i as int)[0] == a && t.skip(i as int)[0] == b);
        if a != b {
            return a < b;
        }
        assert(c@.skip(i as int).skip(1) =~= c@.skip(i + 1));
        assert(t.skip(i as int).skip(1) =~= t.skip(i + 1));
        i += 1;
    }
    false
}

/// The entry with the tail `t` under the key `k`, whose head has `p` bytes.
pub fn whole_exec(k: &Vec<u8>, p: usize, t: &Vec<u8>) -> (r: Vec<u8>)
    requires
        p + CUT <= k@.len(),
    ensures
        r@ == k@.skip(p as int).take(CUT as int) + t@,
{
    let _n = k.len();  // brings in `k.len() <= usize::MAX`
    let mut out: Vec<u8> = Vec::new();
    let mut i = p;
    while i < p + CUT
        invariant
            p <= i <= p + CUT <= k@.len() <= usize::MAX,
            out@ == k@.subrange(p as int, i as int),
        decreases p + CUT - i,
    {
        out.push(k[i]);
        i += 1;
        assert(k@.subrange(p as int, i as int) =~= k@.subrange(p as int, i - 1).push(k@[i - 1]));
    }
    let mut j = 0;
    let ghost a = out@;
    assert(a + t@.take(0) =~= a);
    while j < t.len()
        invariant
            j <= t@.len(),
            out@ == a + t@.take(j as int),
        decreases t@.len() - j,
    {
        out.push(t[j]);
        j += 1;
        assert(a + t@.take(j as int) =~= (a + t@.take(j - 1)).push(t@[j - 1]));
    }
    assert(t@.take(j as int) =~= t@);
    assert(a =~= k@.skip(p as int).take(CUT as int));
    out
}

// ---- lists of tails ----

proof fn lemma_texts(a: Seq<Bytes>, b: Seq<Bytes>)
    requires
        a.len() > 0,
        b.len() > 0,
        enc_tails(a) == enc_tails(b),
    ensures
        a == b,
{
    let one = seq![Seq::<u8>::empty()];
    assert forall|s: Seq<Bytes>| s.len() > 0 implies #[trigger] enc_vals(texts(s)).len() > 0 by {
        assert(texts(s)[0] == Val::<Bytes>::Text(s[0]));
    }
    if a != one && b != one {
        lemma_enc_cmp(texts(a), texts(b));
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(texts(a)[i] == texts(b)[i]);
        }
        assert(texts(a).len() == texts(b).len());
        assert(a =~= b);
    }
}

/// Lists in order with the same tails are one list.
proof fn lemma_same_tails(a: Seq<Bytes>, b: Seq<Bytes>)
    requires
        rising_tails(a),
        rising_tails(b),
        forall|t: Bytes| #[trigger] a.contains(t) <==> b.contains(t),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.contains(b[0]) && a.contains(b[0]));
        }
        assert(a =~= b);
    } else if b.len() == 0 {
        assert(a.contains(a[0]));
    } else {
        let (x, y) = (a.last(), b.last());
        assert(a.contains(a[a.len() - 1]) && b.contains(b[b.len() - 1]));
        assert(b.contains(x) && a.contains(y));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        let j = choose|j: int| 0 <= j < a.len() && a[j] == y;
        lemma_bytes_eq(x, y);
        lemma_bytes_flip(x, y);
        if x != y {
            assert(bytes_lt(b[i], b[b.len() - 1]));
            assert(bytes_lt(a[j], a[a.len() - 1]));
        }
        let (c, d) = (a.drop_last(), b.drop_last());
        lemma_drop_tail(a);
        lemma_drop_tail(b);
        assert forall|t: Bytes| #[trigger] c.contains(t) <==> d.contains(t) by {
            assert(a.contains(t) <==> b.contains(t));
        }
        lemma_same_tails(c, d);
        assert(a =~= c.push(x));
        assert(b =~= d.push(y));
    }
}

proof fn lemma_drop_tail(a: Seq<Bytes>)
    requires
        a.len() > 0,
        rising_tails(a),
    ensures
        rising_tails(a.drop_last()),
        forall|t: Bytes| #[trigger] a.drop_last().contains(t) <==> a.contains(t) && t != a.last(),
{
    let c = a.drop_last();
    assert forall|t: Bytes| #[trigger] c.contains(t) <==> a.contains(t) && t != a.last() by {
        if c.contains(t) {
            let i = choose|i: int| 0 <= i < c.len() && c[i] == t;
            assert(a[i] == t);
            assert(bytes_lt(a[i], a[a.len() - 1]));
            lemma_bytes_eq(t, t);
        }
        if a.contains(t) && t != a.last() {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == t;
            assert(c[i] == t);
        }
    }
}

/// The entries and the map determine each other.
pub proof fn lemma_spots_map(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool)
    requires
        holds_spots(m, has),
        holds_spots(w, has),
    ensures
        m == w,
{
    assert forall|b: Bytes| #[trigger] m.dom().contains(b) implies w.dom().contains(b) && m[b] == w[b] by {
        let ts = choose|ts: Seq<Bytes>| #[trigger] lists(m[b], b, has, ts);
        assert(ts.contains(ts[0]));
        let us = choose|us: Seq<Bytes>| #[trigger] lists(w[b], b, has, us);
        lemma_same_tails(ts, us);
    }
    assert forall|b: Bytes| #[trigger] w.dom().contains(b) implies m.dom().contains(b) by {
        let ts = choose|ts: Seq<Bytes>| #[trigger] lists(w[b], b, has, ts);
        assert(ts.contains(ts[0]));
    }
    assert(m =~= w);
}

/// The same entries, said otherwise.
pub proof fn lemma_spots_ext(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool, h2: spec_fn(Spot) -> bool)
    requires
        holds_spots(m, has),
        forall|s: Spot| #[trigger] has(s) <==> h2(s),
    ensures
        holds_spots(m, h2),
{
    assert(has =~= h2);
}

/// Another list under one key.
proof fn lemma_set_list(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool, h2: spec_fn(Spot) -> bool, b: Bytes, ts: Seq<Bytes>)
    requires
        holds_spots(m, has),
        forall|c: Bytes, t: Bytes| c != b ==> (#[trigger] has((c, t)) <==> h2((c, t))),
        rising_tails(ts),
        forall|t: Bytes| #[trigger] ts.contains(t) <==> h2((b, t)),
    ensures
        ts.len() > 0 ==> holds_spots(m.insert(b, enc_tails(ts)), h2),
        ts.len() == 0 ==> holds_spots(m.remove(b), h2),
{
    let m2 = if ts.len() > 0 { m.insert(b, enc_tails(ts)) } else { m.remove(b) };
    assert forall|c: Bytes| #[trigger] m2.dom().contains(c) implies exists|us: Seq<Bytes>| #[trigger] lists(m2[c], c, h2, us) by {
        if c == b {
            assert(lists(m2[c], c, h2, ts));
        } else {
            assert(m.dom().contains(c));
            let us = choose|us: Seq<Bytes>| #[trigger] lists(m[c], c, has, us);
            assert forall|t: Bytes| #[trigger] us.contains(t) <==> h2((c, t)) by {
                assert(has((c, t)) <==> h2((c, t)));
            }
            assert(lists(m2[c], c, h2, us));
        }
    }
    assert forall|c: Bytes, t: Bytes| #[trigger] h2((c, t)) implies m2.dom().contains(c) by {
        if c == b {
            assert(ts.contains(t));
        } else {
            assert(has((c, t)));
        }
    }
}

/// An entry that is all in its key.
proof fn lemma_short_list(m: Map<Bytes, Bytes>, has: spec_fn(Spot) -> bool, b: Bytes)
    requires
        holds_spots(m, has),
        apart(has, (b, Seq::empty())),
    ensures
        holds_spots(m.insert(b, Seq::empty()), with_spot(has, (b, Seq::empty()))),
        holds_spots(m.remove(b), but_spot(has, (b, Seq::empty()))),
{
    let e = Seq::<u8>::empty();
    let one = seq![e];
    assert(one[0] == e);
    assert forall|t: Bytes| #[trigger] has((b, t)) implies t == e by {
        let s = (b, e);
        assert(has((s.0, t)));
        assert(t =~= e);
    }
    lemma_set_list(m, has, with_spot(has, (b, e)), b, one);
    lemma_set_list(m, has, but_spot(has, (b, e)), b, Seq::empty());
}

// ---- code ----

pub fn digest_exec(s: &Vec<u8>, p: usize) -> (r: u64)
    requires
        p <= s@.len(),
    ensures
        r == digest(s@.skip(p as int)),
{
    let ghost w = s@.skip(p as int);
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = p;
    assert(w.take(0) =~= Seq::empty());
    while i < s.len()
        invariant
            p <= i <= s@.len(),
            w == s@.skip(p as int),
            h == digest(w.take(i - p)),
        decreases s@.len() - i,
    {
        let ghost u = w.take(i - p + 1);
        assert(u.drop_last() =~= w.take(i - p));
        assert(u.last() == s@[i as int]);
        h = (h ^ (s[i] as u64)).wrapping_mul(0x100_0000_01b3);
        i += 1;
    }
    assert(w.take(i - p) =~= w);
    h
}

/// The head, then the first `CUT` bytes of `e` from `p` on.
pub fn cut_exec(e: &Vec<u8>, p: usize) -> (r: Vec<u8>)
    requires
        p <= e@.len(),
    ensures
        r@ == e@.take(p as int) + front(e@.skip(p as int)),
{
    let mut out: Vec<u8> = Vec::new();
    let n = if e.len() - p <= CUT {
        e.len()
    } else {
        p + CUT
    };
    let mut i = 0;
    while i < n
        invariant
            i <= n <= e@.len(),
            out@ == e@.take(i as int),
        decreases n - i,
    {
        out.push(e[i]);
        i += 1;
        assert(e@.take(i as int) =~= e@.take(i - 1).push(e@[i - 1]));
    }
    assert(out@ =~= e@.take(p as int) + front(e@.skip(p as int)));
    out
}

pub open spec fn spotv(s: (Vec<u8>, Vec<u8>)) -> Spot {
    (s.0@, s.1@)
}

pub open spec fn spotsv(s: Seq<(Vec<u8>, Vec<u8>)>) -> Seq<Spot> {
    s.map_values(|x: (Vec<u8>, Vec<u8>)| spotv(x))
}

/// The spot of the entry `h + e`, whose head has `p` bytes; hashed is what `by` has after the head.
pub fn spot_exec(k: Vec<u8>, p: usize, by: &Vec<u8>) -> (r: (Vec<u8>, Vec<u8>))
    requires
        p <= k@.len(),
        p <= by@.len(),
    ensures
        spotv(r) == spot(k@.take(p as int), k@.skip(p as int), by@.skip(p as int)),
{
    let ghost (h, e) = (k@.take(p as int), k@.skip(p as int));
    if k.len() - p <= CUT {
        assert(k@ =~= h + e);
        return (k, Vec::new());
    }
    let mut a = cut_exec(&k, p);
    let mut t: Vec<u8> = Vec::new();
    let mut i = p + CUT;
    while i < k.len()
        invariant
            p + CUT <= i <= k@.len(),
            t@ == k@.subrange(p + CUT, i as int),
        decreases k@.len() - i,
    {
        t.push(k[i]);
        i += 1;
        assert(k@.subrange(p + CUT, i as int) =~= k@.subrange(p + CUT, i - 1).push(k@[i - 1]));
    }
    assert(t@ =~= e.skip(CUT as int));
    let d = digest_exec(by, p);
    push_val(&mut a, &Val::Int(d as i64));
    assert(a@ =~= h + (e.take(CUT as int) + enc_val(Val::Int(d as i64))));
    (a, t)
}

pub open spec fn tailsv(ts: Seq<Value>) -> Seq<Bytes> {
    Seq::new(ts.len(), |i: int| vals(ts)[i]->Text_0)
}

pub open spec fn all_texts(ts: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> #[trigger] vals(ts)[i] is Text
}

/// The tails in the value `v`, which are not only the empty one.
pub fn read_tails(v: &Vec<u8>, Ghost(ts): Ghost<Seq<Bytes>>) -> (r: Vec<Value>)
    requires
        v@ == enc_vals(texts(ts)),
    ensures
        all_texts(r@),
        tailsv(r@) == ts,
        r@.len() == ts.len(),
{
    let r = decode(v.as_slice(), Ghost(texts(ts)));
    assert(tailsv(r@) =~= ts);
    r
}

fn write_tails(ts: &Vec<Value>) -> (r: Vec<u8>)
    requires
        all_texts(ts@),
    ensures
        r@ == enc_vals(texts(tailsv(ts@))),
{
    assert(texts(tailsv(ts@)) =~= vals(ts@)) by {
        assert forall|i: int| 0 <= i < ts@.len() implies texts(tailsv(ts@))[i] == vals(ts@)[i] by {
            assert(vals(ts@)[i] is Text);
        }
    }
    encode(ts)
}

proof fn lemma_push_tail(a: Seq<Bytes>, t: Bytes)
    requires
        rising_tails(a),
        a.len() > 0 ==> bytes_lt(a.last(), t),
    ensures
        rising_tails(a.push(t)),
        forall|x: Bytes| #[trigger] a.push(t).contains(x) <==> a.contains(x) || x == t,
{
    let b = a.push(t);
    assert forall|i: int, j: int| 0 <= i < j < b.len() implies bytes_lt(#[trigger] b[i], #[trigger] b[j]) by {
        if j == a.len() && i < a.len() - 1 {
            assert(bytes_lt(a[i], a[a.len() - 1]));
            lemma_bytes_trans(a[i], a.last(), t);
        }
    }
    assert(b[a.len() as int] == t);
    assert forall|x: Bytes| a.contains(x) implies b.contains(x) by {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(b[i] == x);
    }
}

proof fn lemma_take_tails(ts: Seq<Bytes>, i: int)
    requires
        0 <= i < ts.len(),
        rising_tails(ts),
    ensures
        rising_tails(ts.take(i)),
        ts.take(i + 1) == ts.take(i).push(ts[i]),
        forall|x: Bytes| #[trigger] ts.take(i + 1).contains(x) <==> ts.take(i).contains(x) || x == ts[i],
        i > 0 ==> bytes_lt(ts.take(i).last(), ts[i]),
{
    let a = ts.take(i);
    assert(ts.take(i + 1) =~= a.push(ts[i]));
    assert forall|j: int, k: int| 0 <= j < k < a.len() implies bytes_lt(#[trigger] a[j], #[trigger] a[k]) by {
        assert(a[j] == ts[j] && a[k] == ts[k]);
    }
    if i > 0 {
        assert(a.last() == ts[i - 1]);
        assert(bytes_lt(ts[i - 1], ts[i]));
    }
    lemma_push_tail(a, ts[i]);
}

fn push_text(out: &mut Vec<Value>, t: &Vec<u8>)
    requires
        all_texts(old(out)@),
    ensures
        all_texts(final(out)@),
        tailsv(final(out)@) == tailsv(old(out)@).push(t@),
{
    let ghost a = vals(out@);
    out.push(Val::Text(copy_bytes(t.as_slice())));
    let ghost b = vals(out@);
    assert(b =~= a.push(Val::Text(t@)));
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] is Text by {
        if i < a.len() {
            assert(a[i] is Text);
        }
    }
    assert(tailsv(out@) =~= tailsv(old(out)@).push(t@));
}

/// The list with `t` (`put`) or without it.
fn edit_tails(old: &Vec<Value>, t: &Vec<u8>, put: bool) -> (r: Vec<Value>)
    requires
        all_texts(old@),
        rising_tails(tailsv(old@)),
    ensures
        all_texts(r@),
        rising_tails(tailsv(r@)),
        put ==> forall|x: Bytes| #[trigger] tailsv(r@).contains(x) <==> tailsv(old@).contains(x) || x == t@,
        !put ==> forall|x: Bytes| #[trigger] tailsv(r@).contains(x) <==> tailsv(old@).contains(x) && x != t@,
{
    let ghost ts = tailsv(old@);
    let mut out: Vec<Value> = Vec::new();
    let mut todo = put;
    let mut i = 0;
    assert(tailsv(out@) =~= Seq::empty());
    assert(ts.take(0) =~= Seq::empty());
    while i < old.len()
        invariant
            i <= old@.len(),
            all_texts(old@),
            ts == tailsv(old@),
            rising_tails(ts),
            all_texts(out@),
            rising_tails(tailsv(out@)),
            todo ==> put,
            todo ==> tailsv(out@) == ts.take(i as int) && (i > 0 ==> bytes_lt(ts[i - 1], t@)),
            !todo && put ==> forall|x: Bytes| #[trigger] tailsv(out@).contains(x) <==> ts.take(i as int).contains(x) || x == t@,
            !put ==> forall|x: Bytes| #[trigger] tailsv(out@).contains(x) <==> ts.take(i as int).contains(x) && x != t@,
            !todo ==> out@.len() > 0 && i < ts.len() ==> bytes_lt(tailsv(out@).last(), ts[i as int]),
        decreases old@.len() - i,
    {
        let ghost u = tailsv(out@);
        let ghost ti = ts[i as int];
        assert(vals(old@)[i as int] is Text);
        proof {
            lemma_take_tails(ts, i as int);
            if i + 1 < ts.len() {
                assert(bytes_lt(ts[i as int], ts[i + 1]));
            }
        }
        if let Val::Text(x) = &old[i] {
            assert(x@ == ti);
            let c = bytes_cmp_exec(x.as_slice(), t.as_slice());
            proof {
                if i + 1 < ts.len() && u.len() > 0 && !todo {
                    lemma_bytes_trans(u.last(), ti, ts[i + 1]);
                }
                lemma_bytes_eq(ti, t@);
                lemma_bytes_flip(ti, t@);
            }
            if todo && !matches!(c, core::cmp::Ordering::Less) {
                proof {
                    lemma_push_tail(u, t@);
                }
                push_text(&mut out, t);
                todo = false;
            }
            if !matches!(c, core::cmp::Ordering::Equal) {
                let ghost v = tailsv(out@);
                proof {
                    lemma_push_tail(v, ti);
                }
                push_text(&mut out, x);
            }
        }
        i += 1;
    }
    assert(ts.take(i as int) =~= ts);
    if todo {
        let ghost u = tailsv(out@);
        proof {
            lemma_push_tail(u, t@);
        }
        push_text(&mut out, t);
    }
    out
}

/// What one entry in or out costs: a long one is read first.
pub open spec fn spot_cost() -> Cost {
    Cost { reads: 1, writes: 1, ..free_of_charge() }
}

/// The part of the map that `stores_idx` speaks of.
pub open spec fn ones(m: Map<Bytes, Bytes>) -> Map<Bytes, Bytes> {
    crate::layout::part(m, 1)
}

/// A change under the key `k`, of an entry.
proof fn lemma_ones(m: Map<Bytes, Bytes>, k: Bytes, v: Bytes)
    requires
        k.len() > 0,
        k[0] == 1,
    ensures
        ones(m.insert(k, v)) == ones(m).insert(k, v),
        ones(m.remove(k)) == ones(m).remove(k),
        crate::layout::part(m.insert(k, v), 2) == crate::layout::part(m, 2),
        crate::layout::part(m.remove(k), 2) == crate::layout::part(m, 2),
        ones(m).dom().contains(k) <==> m.dom().contains(k),
        m.dom().contains(k) ==> ones(m)[k] == m[k],
{
    use crate::layout::part;
    assert(ones(m.insert(k, v)) =~= ones(m).insert(k, v));
    assert(ones(m.remove(k)) =~= ones(m).remove(k));
    assert(part(m.insert(k, v), 2) =~= part(m, 2));
    assert(part(m.remove(k), 2) =~= part(m, 2));
}

/// Every key is of one part or the other.
pub open spec fn two_parts(m: Map<Bytes, Bytes>) -> bool {
    forall|b: Bytes| #[trigger] m.dom().contains(b) ==> b.len() > 0 && (b[0] == 2 || b[0] == 1)
}

/// Puts the entry `s` in, or takes it out.
pub fn set_spot<M: OrderedMap>(m: &mut Meter<M>, s: &(Vec<u8>, Vec<u8>), put: bool, Ghost(has): Ghost<spec_fn(Spot) -> bool>) -> (r: Result<
    (),
    M::Error,
>)
    requires
        old(m).inv(),
        !old(m).failed(),
        two_parts(old(m).view()),
        holds_spots(ones(old(m).view()), has),
        apart(has, spotv(*s)),
        s.0@.len() > 0,
        s.0@[0] == 1,
    ensures
        final(m).inv(),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        final(m).failed() <==> r is Err,
        spent(old(m).work(), final(m).work(), spot_cost(), 0, r is Ok),
        r is Ok ==> {
            &&& two_parts(final(m).view())
            &&& crate::layout::part(final(m).view(), 2) == crate::layout::part(old(m).view(), 2)
            &&& holds_spots(ones(final(m).view()), if put { with_spot(has, spotv(*s)) } else { but_spot(has, spotv(*s)) })
        },
{
    let ghost (k, t) = spotv(*s);
    let ghost m0 = m.view();
    let ghost h2 = if put { with_spot(has, (k, t)) } else { but_spot(has, (k, t)) };
    if s.1.len() == 0 {
        proof {
            assert(t =~= Seq::empty());
            lemma_short_list(ones(m0), has, k);
            lemma_ones(m0, k, Seq::empty());
        }
        if put {
            let none: Vec<u8> = Vec::new();
            assert(none@ =~= Seq::empty());
            return m.put(s.0.as_slice(), none.as_slice());
        } else {
            return m.delete(s.0.as_slice());
        }
    }
    proof {
        lemma_ones(m0, k, Seq::empty());
    }
    let mut ts: Vec<Value> = Vec::new();
    match m.get(s.0.as_slice()) {
        Err(e) => return Err(e),
        Ok(None) => {
            assert(tailsv(ts@) =~= Seq::empty());
        },
        Ok(Some(v)) => {
            let ghost w = choose|w: Seq<Bytes>| #[trigger] lists(ones(m0)[k], k, has, w);
            proof {
                assert(ones(m0).dom().contains(k));
                assert(w.contains(w[0]));
                assert(has((k, w[0])));
            }
            ts = read_tails(&v, Ghost(w));
        },
    }
    let ts2 = edit_tails(&ts, &s.1, put);
    let ghost w2 = tailsv(ts2@);
    proof {
        assert forall|x: Bytes| #[trigger] w2.contains(x) <==> h2((k, x)) by {
            assert(tailsv(ts@).contains(x) <==> has((k, x)));
        }
        lemma_set_list(ones(m0), has, h2, k, w2);
    }
    if ts2.len() == 0 {
        m.delete(s.0.as_slice())
    } else {
        let v = write_tails(&ts2);
        proof {
            lemma_ones(m0, k, v@);
            assert(w2.contains(w2[0]));
            assert(h2((k, w2[0])));
            assert(w2 != seq![Seq::<u8>::empty()]);
        }
        m.put(s.0.as_slice(), v.as_slice())
    }
}

/// `has` with all of `ss`, or without them.
pub open spec fn changed(has: spec_fn(Spot) -> bool, ss: Seq<Spot>, put: bool) -> spec_fn(Spot) -> bool {
    |x: Spot| if put { has(x) || ss.contains(x) } else { has(x) && !ss.contains(x) }
}

/// Spots of entries: `apart` from those of `has` and from each other.
pub open spec fn all_apart(has: spec_fn(Spot) -> bool, ss: Seq<Spot>) -> bool {
    &&& forall|i: int| 0 <= i < ss.len() ==> (#[trigger] ss[i]).0.len() > 0 && ss[i].0[0] == 1 && apart(has, ss[i])
    &&& forall|i: int, j: int| 0 <= i < ss.len() && 0 <= j < ss.len() && (#[trigger] ss[i]).0 == (#[trigger] ss[j]).0 ==> (ss[i].1.len() == 0
        <==> ss[j].1.len() == 0)
}

/// Puts the entries `ss` in, or takes them out.
pub fn set_spots<M: OrderedMap>(m: &mut Meter<M>, ss: &Vec<(Vec<u8>, Vec<u8>)>, put: bool, Ghost(has): Ghost<spec_fn(Spot) -> bool>) -> (r:
    Result<(), M::Error>)
    requires
        old(m).inv(),
        !old(m).failed(),
        two_parts(old(m).view()),
        holds_spots(ones(old(m).view()), has),
        all_apart(has, spotsv(ss@)),
    ensures
        final(m).inv(),
        final(m).base() == old(m).base(),
        final(m).asks() == old(m).asks(),
        final(m).failed() <==> r is Err,
        spent(old(m).work(), final(m).work(), Cost { reads: ss@.len(), writes: ss@.len(), ..free_of_charge() }, 0, r is Ok),
        r is Ok ==> {
            &&& two_parts(final(m).view())
            &&& crate::layout::part(final(m).view(), 2) == crate::layout::part(old(m).view(), 2)
            &&& holds_spots(ones(final(m).view()), changed(has, spotsv(ss@), put))
        },
{
    let ghost w = spotsv(ss@);
    let ghost b0 = m.work();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(changed(has, w.take(0), put) =~= has);
    while i < ss.len()
        invariant
            i <= ss@.len(),
            w == spotsv(ss@),
            b0 == old(m).work(),
            m.inv(),
            !m.failed(),
            m.base() == old(m).base(),
            m.asks() == old(m).asks(),
            two_parts(m.view()),
            crate::layout::part(m.view(), 2) == crate::layout::part(old(m).view(), 2),
            holds_spots(ones(m.view()), changed(has, w.take(i as int), put)),
            all_apart(has, w),
            b0.reads <= m.work().reads <= b0.reads + i,
            b0.writes <= m.work().writes <= b0.writes + i,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
        decreases ss@.len() - i,
    {
        let ghost now = changed(has, w.take(i as int), put);
        proof {
            assert(w[i as int] == spotv(ss@[i as int]));
            assert forall|t: Bytes| #[trigger] now((w[i as int].0, t)) implies (t.len() == 0 <==> w[i as int].1.len() == 0) by {
                if has((w[i as int].0, t)) {
                } else {
                    let j = choose|j: int| 0 <= j < i && w.take(i as int)[j] == (w[i as int].0, t);
                    assert(w[j] == (w[i as int].0, t));
                }
            }
            let a = w.take(i as int);
            let b = w.take(i + 1);
            assert(b =~= a.push(w[i as int]));
            assert forall|x: Spot| #[trigger] b.contains(x) <==> a.contains(x) || x == w[i as int] by {
                if a.contains(x) {
                    let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
                    assert(b[j] == x);
                }
                assert(b[i as int] == w[i as int]);
            }
            assert(changed(has, b, put) =~= if put { with_spot(now, w[i as int]) } else { but_spot(now, w[i as int]) });
        }
        set_spot(m, &ss[i], put, Ghost(now))?;
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(())
}

} // verus!
