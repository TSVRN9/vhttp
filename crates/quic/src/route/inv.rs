//! `RouteTable`'s invariant (QR-1, QR-2): each trie tied to the view's lists, and the lemmas that carry it across
//! each update of one list.
//! - `cidx`: our connection IDs, keyed `enc_cid`, to their connection (`cid_idx`);
//! - `tidx`: the peers' reset tokens, keyed `crypto::siphash::token_key` (SipHash under the boot key, then the token's words masked by keyed SipHashes), to their connection (`tok_idx`);
//! - `tbc`: the same tokens keyed `(connection, masked words)`, so a connection's tokens can be drained (`tbc_idx`);
//! - `conns`: the admitted connections, each with its own CIDs keyed `enc_cid` (`conns_ok`, `set_ok`).
use vstd::prelude::*;

use super::*;
use super::key::*;
use super::map::*;
use super::seqs::*;
use super::trie::*;
use byteq::avl::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crypto::siphash::{lemma_token_key_inj, token_key_spec};

verus! {

/// An admitted connection: its CIDs (each key's bytes kept as a ghost value), and their number.
pub struct ConnEntry {
    pub cids: T3<Ghost<Seq<u8>>>,
    pub n: usize,
}

/// The entry under connection ID `k`.
pub open spec fn gc<V>(t: T3<V>, k: Seq<u8>) -> Option<V> {
    g3(t, enc_cid(k).0, enc_cid(k).1, enc_cid(k).2)
}

/// A reset token's key in the SipHash-keyed index.
pub open spec fn tkey(key: Seq<u8>, x: Seq<u8>) -> (u64, u64, u64) {
    token_key_spec(key, x)
}

pub open spec fn gt(t: T3<ConnId>, key: Seq<u8>, x: Seq<u8>) -> Option<ConnId> {
    g3(t, tkey(key, x).0, tkey(key, x).1, tkey(key, x).2)
}

pub open spec fn gb(t: T3<[u8; 16]>, key: Seq<u8>, c: ConnId, x: Seq<u8>) -> Option<[u8; 16]> {
    g3(t, c, tkey(key, x).1, tkey(key, x).2)
}

#[verifier::opaque]
pub open spec fn cid_idx(t: T3<ConnId>, s: Seq<(Seq<u8>, ConnId)>) -> bool {
    &&& ok3(t)
    &&& cnt3(t) == s.len()
    &&& forall|k: Seq<u8>| k.len() <= MAX_CID_LEN ==> #[trigger] gc(t, k) == find_key(s, k)
}

#[verifier::opaque]
pub open spec fn tok_idx(t: T3<ConnId>, key: Seq<u8>, s: Seq<(Seq<u8>, ConnId)>) -> bool {
    &&& ok3(t)
    &&& cnt3(t) == s.len()
    &&& forall|x: Seq<u8>| x.len() == 16 ==> #[trigger] gt(t, key, x) == find_key(s, x)
}

#[verifier::opaque]
pub open spec fn tbc_idx(t: T3<[u8; 16]>, key: Seq<u8>, s: Seq<(Seq<u8>, ConnId)>) -> bool {
    &&& ok3(t)
    &&& cnt3(t) == s.len()
    &&& forall|c: u64, a: u64, b: u64| #[trigger]
        g3(t, c, a, b) matches Some(arr) ==> tkey(key, arr@).1 == a && tkey(key, arr@).2 == b && find_key(s, arr@) == Some(c)
    &&& forall|c: u64, x: Seq<u8>| x.len() == 16 && find_key(s, x) == Some(c) ==> #[trigger] gb(t, key, c, x) is Some
    &&& forall|c: u64| #[trigger] c3at(t, c) == count_of(s, c)
}

/// Connection `c`'s own CID set.
#[verifier::opaque]
pub open spec fn set_ok(t: T3<Ghost<Seq<u8>>>, c: ConnId, s: Seq<(Seq<u8>, ConnId)>) -> bool {
    &&& ok3(t)
    &&& cnt3(t) == count_of(s, c)
    &&& forall|x: u64, y: u64, z: u64| #[trigger]
        g3(t, x, y, z) matches Some(g) ==> (x, y, z) == enc_cid(g@) && g@.len() <= MAX_CID_LEN && find_key(s, g@)
            == Some(c)
    &&& forall|k: Seq<u8>| k.len() <= MAX_CID_LEN && find_key(s, k) == Some(c) ==> #[trigger] gc(t, k) is Some
}

#[verifier::opaque]
pub open spec fn conns_ok(t: Tree<ConnEntry>, s: Seq<(Seq<u8>, ConnId)>, conns: Seq<ConnId>) -> bool {
    &&& small(t)
    &&& seq(t).len() == conns.len()
    &&& forall|c: u64| #[trigger] mget(t, c) is Some <==> member(conns, c)
    &&& forall|c: u64| #[trigger]
        mget(t, c) matches Some(e) ==> e.n == count_of(s, c) && set_ok(e.cids, c, s)
}

/// `s2` gives connection `c` the same keys and count as `s`.
pub open spec fn same_owner(s: Seq<(Seq<u8>, ConnId)>, s2: Seq<(Seq<u8>, ConnId)>, c: ConnId) -> bool {
    &&& count_of(s2, c) == count_of(s, c)
    &&& forall|k: Seq<u8>| (#[trigger] find_key(s2, k) == Some(c)) == (find_key(s, k) == Some(c))
}

// =====================================================================================================================
// The CID index
// =====================================================================================================================

pub proof fn lemma_cid_push(t: T3<ConnId>, t2: T3<ConnId>, s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>, c: ConnId)
    requires
        cid_idx(t, s),
        find_key(s, k) is None,
        k.len() <= MAX_CID_LEN,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { Some(c) } else { g3(t, x, y, z) },
    ensures
        cid_idx(t2, s.push((k, c))),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    assert forall|k2: Seq<u8>| k2.len() <= MAX_CID_LEN implies #[trigger] gc(t2, k2) == find_key(s.push((k, c)), k2) by {
        lemma_find_push(s, (k, c), k2);
        if enc_cid(k2) == enc_cid(k) {
            lemma_enc_cid_inj(k2, k);
        }
        assert(gc(t, k2) == find_key(s, k2));
    }
}

pub proof fn lemma_cid_remove(t: T3<ConnId>, t2: T3<ConnId>, s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>, i: int)
    requires
        cid_idx(t, s),
        keys_unique(s),
        0 <= i < s.len(),
        s[i].0 == k,
        forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).0 != k,
        k.len() <= MAX_CID_LEN,
        ok3(t2),
        cnt3(t2) + 1 == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { None } else { g3(t, x, y, z) },
    ensures
        cid_idx(t2, s.remove(i)),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    lemma_remove_first(s, k, i);
    assert forall|k2: Seq<u8>| k2.len() <= MAX_CID_LEN implies #[trigger] gc(t2, k2) == find_key(s.remove(i), k2) by {
        if enc_cid(k2) == enc_cid(k) {
            lemma_enc_cid_inj(k2, k);
        }
        assert(gc(t, k2) == find_key(s, k2));
    }
}

// =====================================================================================================================
// The token indexes
// =====================================================================================================================

/// Tokens with the same index key are the same token.
pub proof fn lemma_tkey_inj(key: Seq<u8>, x1: Seq<u8>, x2: Seq<u8>)
    requires
        x1.len() == 16,
        x2.len() == 16,
        tkey(key, x1).1 == tkey(key, x2).1,
        tkey(key, x1).2 == tkey(key, x2).2,
    ensures
        x1 == x2,
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    lemma_token_key_inj(key, x1, x2);
}

pub proof fn lemma_tok_push(
    t: T3<ConnId>,
    t2: T3<ConnId>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    x0: Seq<u8>,
    c: ConnId,
)
    requires
        tok_idx(t, key, s),
        find_key(s, x0) is None,
        x0.len() == 16,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == tkey(key, x0).0 && y == tkey(key, x0).1
            && z == tkey(key, x0).2 { Some(c) } else { g3(t, x, y, z) },
    ensures
        tok_idx(t2, key, s.push((x0, c))),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    assert forall|x: Seq<u8>| x.len() == 16 implies #[trigger] gt(t2, key, x) == find_key(s.push((x0, c)), x) by {
        lemma_find_push(s, (x0, c), x);
        if tkey(key, x) == tkey(key, x0) {
            lemma_tkey_inj(key, x, x0);
        }
        assert(gt(t, key, x) == find_key(s, x));
    }
}

pub proof fn lemma_tok_remove(
    t: T3<ConnId>,
    t2: T3<ConnId>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    x0: Seq<u8>,
    i: int,
)
    requires
        tok_idx(t, key, s),
        keys_unique(s),
        0 <= i < s.len(),
        s[i].0 == x0,
        forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).0 != x0,
        x0.len() == 16,
        ok3(t2),
        cnt3(t2) + 1 == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == tkey(key, x0).0 && y == tkey(key, x0).1
            && z == tkey(key, x0).2 { None } else { g3(t, x, y, z) },
    ensures
        tok_idx(t2, key, s.remove(i)),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    lemma_remove_first(s, x0, i);
    assert forall|x: Seq<u8>| x.len() == 16 implies #[trigger] gt(t2, key, x) == find_key(s.remove(i), x) by {
        if tkey(key, x) == tkey(key, x0) {
            lemma_tkey_inj(key, x, x0);
        }
        assert(gt(t, key, x) == find_key(s, x));
    }
}

/// `lemma_tbc_push`'s entries: each of `t2` is at its key's place and is the list's.
#[verifier::spinoff_prover]
proof fn lemma_tbc_push_at(
    t: T3<[u8; 16]>,
    t2: T3<[u8; 16]>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    arr: [u8; 16],
    c: ConnId,
)
    requires
        tbc_idx(t, key, s),
        find_key(s, arr@) is None,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == c && y == tkey(key, arr@).1 && z == tkey(key, arr@).2 {
            Some(arr)
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(t2, x) == c3at(t, x) + if x == c { 1nat } else { 0 },
    ensures
        forall|c2: u64, a: u64, b: u64| #[trigger]
            g3(t2, c2, a, b) matches Some(arr2) ==> tkey(key, arr2@).1 == a && tkey(key, arr2@).2 == b && find_key(
                s.push((arr@, c)),
                arr2@,
            ) == Some(c2),
{
    reveal(tbc_idx);
    let s2 = s.push((arr@, c));
    assert forall|c2: u64, a: u64, b: u64| #[trigger]
        g3(t2, c2, a, b) matches Some(arr2) ==> tkey(key, arr2@).1 == a && tkey(key, arr2@).2 == b && find_key(s2, arr2@) == Some(
        c2,
    ) by {
        if let Some(arr2) = g3(t2, c2, a, b) {
            lemma_find_push(s, (arr@, c), arr2@);
            if !(c2 == c && a == tkey(key, arr@).1 && b == tkey(key, arr@).2) {
                assert(g3(t, c2, a, b) == Some(arr2));
            }
        }
    }
}

/// `lemma_tbc_push`'s keys: each of the list has its entry in `t2`.
#[verifier::spinoff_prover]
proof fn lemma_tbc_push_has(
    t: T3<[u8; 16]>,
    t2: T3<[u8; 16]>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    arr: [u8; 16],
    c: ConnId,
)
    requires
        tbc_idx(t, key, s),
        find_key(s, arr@) is None,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == c && y == tkey(key, arr@).1 && z == tkey(key, arr@).2 {
            Some(arr)
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(t2, x) == c3at(t, x) + if x == c { 1nat } else { 0 },
    ensures
        forall|c2: u64, x: Seq<u8>| x.len() == 16 && find_key(s.push((arr@, c)), x) == Some(c2) ==> #[trigger] gb(t2, key, c2, x) is Some,
{
    reveal(tbc_idx);
    let s2 = s.push((arr@, c));
    assert forall|c2: u64, x: Seq<u8>| x.len() == 16 && find_key(s2, x) == Some(c2) implies #[trigger] gb(t2, key, c2, x) is Some by {
        lemma_find_push(s, (arr@, c), x);
        if find_key(s, x) is Some {
            assert(gb(t, key, c2, x) is Some);
        }
    }
}

pub proof fn lemma_tbc_push(
    t: T3<[u8; 16]>,
    t2: T3<[u8; 16]>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    arr: [u8; 16],
    c: ConnId,
)
    requires
        tbc_idx(t, key, s),
        find_key(s, arr@) is None,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == c && y == tkey(key, arr@).1 && z == tkey(key, arr@).2 {
            Some(arr)
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(t2, x) == c3at(t, x) + if x == c { 1nat } else { 0 },
    ensures
        tbc_idx(t2, key, s.push((arr@, c))),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    let s2 = s.push((arr@, c));
    lemma_tbc_push_at(t, t2, key, s, arr, c);
    lemma_tbc_push_has(t, t2, key, s, arr, c);
    assert forall|c2: u64| #[trigger] c3at(t2, c2) == count_of(s2, c2) by {
        lemma_count_push(s, (arr@, c), c2);
        assert(c3at(t, c2) == count_of(s, c2));
    }
}

pub proof fn lemma_tbc_remove(
    t: T3<[u8; 16]>,
    t2: T3<[u8; 16]>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    x0: Seq<u8>,
    c: ConnId,
    i: int,
)
    requires
        tbc_idx(t, key, s),
        keys_unique(s),
        0 <= i < s.len(),
        s[i] == (x0, c),
        forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).0 != x0,
        x0.len() == 16,
        ok3(t2),
        cnt3(t2) + 1 == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == c && y == tkey(key, x0).1 && z == tkey(key, x0).2 {
            None
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(t2, x) + (if x == c { 1int } else { 0 }) == c3at(t, x),
    ensures
        tbc_idx(t2, key, s.remove(i)),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    let s2 = s.remove(i);
    lemma_remove_first(s, x0, i);
    assert(find_key(s, x0) == Some(c)) by {
        lemma_find_scan(s, x0, i);
        assert(s.skip(i)[0] == s[i]);
    }
    assert forall|c2: u64, a: u64, b: u64| #[trigger]
        g3(t2, c2, a, b) matches Some(arr2) ==> tkey(key, arr2@).1 == a && tkey(key, arr2@).2 == b && find_key(s2, arr2@) == Some(
        c2,
    ) by {
        if let Some(arr2) = g3(t2, c2, a, b) {
            assert(g3(t, c2, a, b) == Some(arr2));
            if arr2@ == x0 {
                assert(c2 == c);
            }
        }
    }
    assert forall|c2: u64, x: Seq<u8>| x.len() == 16 && find_key(s2, x) == Some(c2) implies #[trigger] gb(t2, key, c2, x) is Some by {
        assert(x != x0);
        assert(gb(t, key, c2, x) is Some);
        if c2 == c && tkey(key, x).1 == tkey(key, x0).1 && tkey(key, x).2 == tkey(key, x0).2 {
            lemma_tkey_inj(key, x, x0);
        }
    }
    assert forall|c2: u64| #[trigger] c3at(t2, c2) == count_of(s2, c2) by {
        lemma_count_remove(s, i, c2);
        assert(c3at(t, c2) == count_of(s, c2));
    }
}

// =====================================================================================================================
// The connections
// =====================================================================================================================

pub proof fn lemma_set_transfer(t: T3<Ghost<Seq<u8>>>, c: ConnId, s: Seq<(Seq<u8>, ConnId)>, s2: Seq<(Seq<u8>, ConnId)>)
    requires
        set_ok(t, c, s),
        same_owner(s, s2, c),
    ensures
        set_ok(t, c, s2),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    assert forall|x: u64, y: u64, z: u64| #[trigger]
        g3(t, x, y, z) matches Some(g) ==> (x, y, z) == enc_cid(g@) && g@.len() <= MAX_CID_LEN && find_key(s2, g@)
        == Some(c) by {
        if let Some(g) = g3(t, x, y, z) {
            assert(find_key(s2, g@) == Some(c) <==> find_key(s, g@) == Some(c));
        }
    }
    assert forall|k: Seq<u8>| k.len() <= MAX_CID_LEN && find_key(s2, k) == Some(c) implies #[trigger] gc(t, k) is Some by {
        assert(find_key(s2, k) == Some(c) <==> find_key(s, k) == Some(c));
    }
}

/// A set (possibly a new, empty one) gains connection `c`'s new key `k`.
pub proof fn lemma_set_push(
    t: T3<Ghost<Seq<u8>>>,
    t2: T3<Ghost<Seq<u8>>>,
    s: Seq<(Seq<u8>, ConnId)>,
    k: Seq<u8>,
    gk: Ghost<Seq<u8>>,
    c: ConnId,
)
    requires
        set_ok(t, c, s),
        find_key(s, k) is None,
        k.len() <= MAX_CID_LEN,
        gk@ == k,
        ok3(t2),
        cnt3(t2) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { Some(gk) } else { g3(t, x, y, z) },
    ensures
        set_ok(t2, c, s.push((k, c))),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    let s2 = s.push((k, c));
    lemma_count_push(s, (k, c), c);
    assert forall|x: u64, y: u64, z: u64| #[trigger]
        g3(t2, x, y, z) matches Some(g) ==> (x, y, z) == enc_cid(g@) && g@.len() <= MAX_CID_LEN && find_key(s2, g@)
        == Some(c) by {
        if let Some(g) = g3(t2, x, y, z) {
            lemma_find_push(s, (k, c), g@);
            if !(x == enc_cid(k).0 && y == enc_cid(k).1 && z == enc_cid(k).2) {
                assert(g3(t, x, y, z) == Some(g));
            }
        }
    }
    assert forall|k2: Seq<u8>| k2.len() <= MAX_CID_LEN && find_key(s2, k2) == Some(c) implies #[trigger] gc(
        t2,
        k2,
    ) is Some by {
        lemma_find_push(s, (k, c), k2);
        if find_key(s, k2) is Some {
            assert(gc(t, k2) is Some);
        }
    }
}

/// Connection `c`'s set loses `c`'s key `k`, the list's `i`-th entry.
pub proof fn lemma_set_remove(
    t: T3<Ghost<Seq<u8>>>,
    t2: T3<Ghost<Seq<u8>>>,
    s: Seq<(Seq<u8>, ConnId)>,
    k: Seq<u8>,
    c: ConnId,
    i: int,
)
    requires
        set_ok(t, c, s),
        keys_unique(s),
        0 <= i < s.len(),
        s[i] == (k, c),
        forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).0 != k,
        k.len() <= MAX_CID_LEN,
        ok3(t2),
        cnt3(t2) + 1 == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { None } else { g3(t, x, y, z) },
    ensures
        set_ok(t2, c, s.remove(i)),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    let s2 = s.remove(i);
    lemma_remove_first(s, k, i);
    lemma_count_remove(s, i, c);
    assert forall|x: u64, y: u64, z: u64| #[trigger]
        g3(t2, x, y, z) matches Some(g) ==> (x, y, z) == enc_cid(g@) && g@.len() <= MAX_CID_LEN && find_key(s2, g@)
        == Some(c) by {
        if let Some(g) = g3(t2, x, y, z) {
            assert(g3(t, x, y, z) == Some(g));
            if g@ == k {
                assert(enc_cid(g@) == enc_cid(k));
            }
        }
    }
    assert forall|k2: Seq<u8>| k2.len() <= MAX_CID_LEN && find_key(s2, k2) == Some(c) implies #[trigger] gc(
        t2,
        k2,
    ) is Some by {
        assert(k2 != k);
        assert(gc(t, k2) is Some);
        if enc_cid(k2) == enc_cid(k) {
            lemma_enc_cid_inj(k2, k);
        }
    }
}

/// The connections' tree after an update of connection `c`'s entry (to `e2`, `None` for none) and of the lists.
pub proof fn lemma_conns_step(
    t: Tree<ConnEntry>,
    t2: Tree<ConnEntry>,
    s: Seq<(Seq<u8>, ConnId)>,
    s2: Seq<(Seq<u8>, ConnId)>,
    conns: Seq<ConnId>,
    conns2: Seq<ConnId>,
    c: ConnId,
    e2: Option<ConnEntry>,
)
    requires
        conns_ok(t, s, conns),
        small(t2),
        seq(t2).len() == conns2.len(),
        forall|x: u64| #[trigger] mget(t2, x) == if x == c { e2 } else { mget(t, x) },
        forall|x: u64| x != c ==> #[trigger] member(conns2, x) == member(conns, x),
        member(conns2, c) == e2 is Some,
        e2 matches Some(e) ==> e.n == count_of(s2, c) && set_ok(e.cids, c, s2),
        forall|x: u64| x != c ==> #[trigger] same_owner(s, s2, x),
    ensures
        conns_ok(t2, s2, conns2),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    assert forall|x: u64| #[trigger] mget(t2, x) is Some <==> member(conns2, x) by {
        if x != c {
            assert(mget(t, x) is Some <==> member(conns, x));
        }
    }
    assert forall|x: u64| #[trigger]
        mget(t2, x) matches Some(e) ==> e.n == count_of(s2, x) && set_ok(e.cids, x, s2) by {
        if x != c {
            if let Some(e) = mget(t, x) {
                assert(same_owner(s, s2, x));
                lemma_set_transfer(e.cids, x, s, s2);
            }
        }
    }
}

/// The empty set of a connection without CIDs.
pub proof fn lemma_set_empty(c: ConnId, s: Seq<(Seq<u8>, ConnId)>)
    requires
        count_of(s, c) == 0,
    ensures
        set_ok(None::<Box<Node<T2<Ghost<Seq<u8>>>>>>, c, s),
{
    reveal(cid_idx);
    reveal(tok_idx);
    reveal(tbc_idx);
    reveal(set_ok);
    reveal(conns_ok);
    lemma_ok3_empty::<Ghost<Seq<u8>>>();
    assert forall|k: Seq<u8>| k.len() <= MAX_CID_LEN && find_key(s, k) == Some(c) implies #[trigger] gc(
        None::<Box<Node<T2<Ghost<Seq<u8>>>>>>,
        k,
    ) is Some by {
        lemma_owned_count(s, k, c);
    }
}

// =====================================================================================================================
// Reading the invariant (its pieces are opaque)
// =====================================================================================================================

pub proof fn lemma_cid_get(t: T3<ConnId>, s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>)
    requires
        cid_idx(t, s),
    ensures
        ok3(t),
        cnt3(t) == s.len(),
        k.len() <= MAX_CID_LEN ==> gc(t, k) == find_key(s, k),
{
    reveal(cid_idx);
}

pub proof fn lemma_tok_get(t: T3<ConnId>, key: Seq<u8>, s: Seq<(Seq<u8>, ConnId)>, x: Seq<u8>)
    requires
        tok_idx(t, key, s),
    ensures
        ok3(t),
        cnt3(t) == s.len(),
        x.len() == 16 ==> gt(t, key, x) == find_key(s, x),
{
    reveal(tok_idx);
}

pub proof fn lemma_tbc_get(t: T3<[u8; 16]>, key: Seq<u8>, s: Seq<(Seq<u8>, ConnId)>, c: ConnId, x: Seq<u8>)
    requires
        tbc_idx(t, key, s),
    ensures
        ok3(t),
        cnt3(t) == s.len(),
        x.len() == 16 ==> ((gb(t, key, c, x) is Some) == (find_key(s, x) == Some(c))),
{
    reveal(tbc_idx);
    if x.len() == 16 {
        if let Some(arr) = gb(t, key, c, x) {
            lemma_tkey_inj(key, arr@, x);
        }
    }
}

pub proof fn lemma_set_get(t: T3<Ghost<Seq<u8>>>, c: ConnId, s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>)
    requires
        set_ok(t, c, s),
    ensures
        ok3(t),
        cnt3(t) == count_of(s, c),
        k.len() <= MAX_CID_LEN ==> ((gc(t, k) is Some) == (find_key(s, k) == Some(c))),
{
    reveal(set_ok);
    if k.len() <= MAX_CID_LEN {
        if let Some(g) = gc(t, k) {
            lemma_enc_cid_inj(g@, k);
        }
    }
}

pub proof fn lemma_set_sound(t: T3<Ghost<Seq<u8>>>, c: ConnId, s: Seq<(Seq<u8>, ConnId)>, x: u64, y: u64, z: u64)
    requires
        set_ok(t, c, s),
        g3(t, x, y, z) is Some,
    ensures
        ({
            let g = g3(t, x, y, z)->0;
            &&& (x, y, z) == enc_cid(g@)
            &&& g@.len() <= MAX_CID_LEN
            &&& find_key(s, g@) == Some(c)
        }),
{
    reveal(set_ok);
}

pub proof fn lemma_conns_get(t: Tree<ConnEntry>, s: Seq<(Seq<u8>, ConnId)>, conns: Seq<ConnId>, c: ConnId)
    requires
        conns_ok(t, s, conns),
    ensures
        small(t),
        seq(t).len() == conns.len(),
        (mget(t, c) is Some) == member(conns, c),
        mget(t, c) matches Some(e) ==> e.n == count_of(s, c) && set_ok(e.cids, c, s),
{
    reveal(conns_ok);
}

} // verus!
