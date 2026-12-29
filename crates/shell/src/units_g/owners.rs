//! Which slot takes a reset token at an address (RFC 9000 §10.3.1; row reset-token-addr): the keys (address, token, slot)
//! of every connection in the slot table, in `quic::route::owners`' set. A slot's keys leave the set when the slot is taken
//! out (`UnitsG::take_slot`) and go in when it is put back (`set_slot`), so the set says what the table's slots take
//! (`owners_ok`) with no hole, and the first slot that takes a token at an address is one lookup (`first_owner`).
use vstd::prelude::*;

use super::costs::X_OWN;
use super::needs::QsNeeds;
use super::state::SlotG;
use crate::theorem::Addr;
use byteq::budget::{tick, Budget};
use quic::cid::TokenMarks;
#[cfg(verus_keep_ghost)]
use quic::cid::{marked_at, sent_on, slot_bit};
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
use quic::route::owners;
use quic::route::owners::Trie;
use quic::route::MAX_CONNS;

verus! {

/// Marks of a connection's entries (`token_marks`) times its paths: the keys of one slot.
pub const SLOT_KEYS: usize = 128;

// ---- the key ----
pub open spec fn be64(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> u64 {
    (b0 as u64) << 56 | (b1 as u64) << 48 | (b2 as u64) << 40 | (b3 as u64) << 32 | (b4 as u64) << 24 | (b5 as u64) << 16
        | (b6 as u64) << 8 | (b7 as u64)
}

pub open spec fn word(s: Seq<u8>, i: int) -> u64 {
    be64(s[i], s[i + 1], s[i + 2], s[i + 3], s[i + 4], s[i + 5], s[i + 6], s[i + 7])
}

/// An address as 40 bytes: its 39 and a zero.
pub open spec fn addr_bytes(a: Addr) -> Seq<u8> {
    Seq::new(
        40,
        |i: int|
            if i < 19 {
                a.b@[i]
            } else if i < 35 {
                a.local@[i - 19]
            } else if i < 39 {
                a.link@[i - 35]
            } else {
                0u8
            },
    )
}

/// The key of token `t` at address `a` for slot `c`: the slot is the last word, so `first_under` finds the least.
pub open spec fn key_words(a: Addr, t: Seq<u8>, c: u64) -> Seq<u64> {
    let s = addr_bytes(a);
    seq![word(s, 0), word(s, 8), word(s, 16), word(s, 24), word(s, 32), word(t, 0), word(t, 8), 0u64, c]
}

proof fn lemma_word(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        word(a, i) == word(b, i),
    ensures
        forall|j: int| i <= j < i + 8 ==> #[trigger] a[j] == b[j],
{
    let (a0, a1, a2, a3, a4, a5, a6, a7) = (a[i], a[i + 1], a[i + 2], a[i + 3], a[i + 4], a[i + 5], a[i + 6], a[i + 7]);
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (b[i], b[i + 1], b[i + 2], b[i + 3], b[i + 4], b[i + 5], b[i + 6], b[i + 7]);
    assert(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7) by (bit_vector)
        requires
            (a0 as u64) << 56 | (a1 as u64) << 48 | (a2 as u64) << 40 | (a3 as u64) << 32 | (a4 as u64) << 24 | (a5 as u64) << 16
                | (a6 as u64) << 8 | (a7 as u64) == (b0 as u64) << 56 | (b1 as u64) << 48 | (b2 as u64) << 40 | (b3 as u64) << 32
                | (b4 as u64) << 24 | (b5 as u64) << 16 | (b6 as u64) << 8 | (b7 as u64),
    ;
}

/// A key is of one address, token and slot.
pub proof fn lemma_key_inj(a: Addr, t: Seq<u8>, c: u64, x: Addr, u: Seq<u8>, e: u64)
    requires
        key_words(a, t, c) == key_words(x, u, e),
        t.len() == 16,
        u.len() == 16,
    ensures
        a == x,
        t == u,
        c == e,
{
    let (k, l) = (key_words(a, t, c), key_words(x, u, e));
    let (s, r) = (addr_bytes(a), addr_bytes(x));
    assert(k[0] == l[0] && k[1] == l[1] && k[2] == l[2] && k[3] == l[3] && k[4] == l[4]);
    assert(k[5] == l[5] && k[6] == l[6] && k[8] == l[8]);
    lemma_word(s, r, 0);
    lemma_word(s, r, 8);
    lemma_word(s, r, 16);
    lemma_word(s, r, 24);
    lemma_word(s, r, 32);
    lemma_word(t, u, 0);
    lemma_word(t, u, 8);
    assert(t =~= u);
    assert forall|i: int| 0 <= i < 19 implies a.b@[i] == x.b@[i] by {
        assert(s[i] == r[i]);
    }
    assert forall|i: int| 0 <= i < 16 implies a.local@[i] == x.local@[i] by {
        assert(s[i + 19] == r[i + 19]);
    }
    assert forall|i: int| 0 <= i < 4 implies a.link@[i] == x.link@[i] by {
        assert(s[i + 35] == r[i + 35]);
    }
    assert(a.b =~= x.b);
    assert(a.local =~= x.local);
    assert(a.link =~= x.link);
}

fn word_of<const N: usize>(s: &[u8; N], i: usize) -> (r: u64)
    requires
        i + 8 <= N,
    ensures
        r == word(s@, i as int),
{
    (s[i] as u64) << 56 | (s[i + 1] as u64) << 48 | (s[i + 2] as u64) << 40 | (s[i + 3] as u64) << 32 | (s[i + 4] as u64) << 24
        | (s[i + 5] as u64) << 16 | (s[i + 6] as u64) << 8 | (s[i + 7] as u64)
}

fn key_of(a: &Addr, t: &[u8; 16], c: u64, Tracked(b): Tracked<&mut Budget>) -> (r: [u64; 9])
    requires
        old(b).n() >= 39,
    ensures
        r@ == key_words(*a, t@, c),
        old(b).n() - final(b).n() == 39,
        final(b).asked() == old(b).asked(),
{
    let mut s = [0u8; 40];
    let mut i: usize = 0;
    while i < 39
        invariant
            i <= 39,
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == addr_bytes(*a)[j],
            forall|j: int| i <= j < 40 ==> #[trigger] s@[j] == 0,
            old(b).n() >= 39,
            old(b).n() - b.n() == i,
            b.asked() == old(b).asked(),
        decreases 39 - i,
    {
        tick(Tracked(b), 1);
        s[i] = if i < 19 {
            a.b[i]
        } else if i < 35 {
            a.local[i - 19]
        } else {
            a.link[i - 35]
        };
        i += 1;
    }
    assert(s@ =~= addr_bytes(*a));
    let r = [word_of(&s, 0), word_of(&s, 8), word_of(&s, 16), word_of(&s, 24), word_of(&s, 32), word_of(t, 0), word_of(t, 8), 0, c];
    assert(r@ =~= key_words(*a, t@, c));
    r
}

// ---- what a slot's keys are ----
/// `m` says which token counts on which path of connection `q`, as `token_marks` gives it.
pub open spec fn says<'a, S: QsNeeds<'a>>(m: Seq<Option<([u8; 16], u16)>>, q: S) -> bool {
    &&& m.len() == 8
    &&& forall|t: Seq<u8>, p: PathId|
        #[trigger] q.view().h3s.conn.v_reset_matches_on(t, p) <==> exists|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p)
}

pub open spec fn marks_of<'a, S: QsNeeds<'a>>(q: S) -> Seq<Option<([u8; 16], u16)>> {
    choose|m: Seq<Option<([u8; 16], u16)>>| says(m, q)
}

/// Entry `j / 16` of the marks went on path `j % 16`, and the slot has that path's address.
pub open spec fn present(m: Seq<Option<([u8; 16], u16)>>, a: Seq<Option<Addr>>, j: int) -> bool {
    &&& m[j / 16] matches Some(x) && sent_on(x.1, (j % 16) as u64)
    &&& a[j % 16] is Some
}

pub open spec fn key_at(m: Seq<Option<([u8; 16], u16)>>, a: Seq<Option<Addr>>, c: u64, j: int) -> Seq<u64> {
    key_words(a[j % 16]->0, (m[j / 16]->0).0@, c)
}

/// The keys of the first `n` entry-path pairs.
pub open spec fn keys_upto(m: Seq<Option<([u8; 16], u16)>>, a: Seq<Option<Addr>>, c: u64, n: nat) -> Set<Seq<u64>>
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        let s = keys_upto(m, a, c, (n - 1) as nat);
        if present(m, a, n - 1) {
            s.insert(key_at(m, a, c, n - 1))
        } else {
            s
        }
    }
}

proof fn lemma_upto(m: Seq<Option<([u8; 16], u16)>>, a: Seq<Option<Addr>>, c: u64, n: nat)
    ensures
        keys_upto(m, a, c, n).len() <= n,
        forall|k: Seq<u64>| #[trigger]
            keys_upto(m, a, c, n).contains(k) <==> exists|j: int| 0 <= j < n && #[trigger] present(m, a, j) && k == key_at(m, a, c, j),
    decreases n,
{
    if n > 0 {
        lemma_upto(m, a, c, (n - 1) as nat);
        let s = keys_upto(m, a, c, (n - 1) as nat);
        assert forall|k: Seq<u64>| #[trigger]
            keys_upto(m, a, c, n).contains(k) <==> exists|j: int| 0 <= j < n && #[trigger] present(m, a, j) && k == key_at(m, a, c, j) by {
            if keys_upto(m, a, c, n).contains(k) {
                if s.contains(k) {
                    let j = choose|j: int| 0 <= j < n - 1 && #[trigger] present(m, a, j) && k == key_at(m, a, c, j);
                    assert(present(m, a, j));
                } else {
                    assert(present(m, a, n - 1));
                }
            }
            if exists|j: int| 0 <= j < n && #[trigger] present(m, a, j) && k == key_at(m, a, c, j) {
                let j = choose|j: int| 0 <= j < n && #[trigger] present(m, a, j) && k == key_at(m, a, c, j);
                if j < n - 1 {
                    assert(s.contains(k));
                }
            }
        }
    }
}

/// `k` is a key that slot `c` holding `g` takes: of a token its connection takes on a path, at that path's address.
pub open spec fn takes_key<'a, S: QsNeeds<'a>>(g: SlotG<S>, c: u64, k: Seq<u64>) -> bool {
    exists|p: PathId, t: Seq<u8>|
        p < MAX_PATHS && g.addrs@[p as int] is Some && t.len() == 16 && #[trigger] g.q.view().h3s.conn.v_reset_matches_on(t, p)
            && k == #[trigger] key_words(g.addrs@[p as int]->0, t, c)
}

/// The keys of slot `c` holding `x`.
pub open spec fn slot_keys<'a, S: QsNeeds<'a>>(x: Option<SlotG<S>>, c: u64) -> Set<Seq<u64>> {
    match x {
        Some(g) => keys_upto(marks_of(g.q), g.addrs@, c, SLOT_KEYS as nat),
        None => Set::empty(),
    }
}

/// Any marks that say what the connection takes give the slot's keys.
proof fn lemma_marks_keys<'a, S: QsNeeds<'a>>(g: SlotG<S>, c: u64, m: Seq<Option<([u8; 16], u16)>>)
    requires
        says(m, g.q),
    ensures
        forall|k: Seq<u64>| #[trigger] keys_upto(m, g.addrs@, c, 128).contains(k) <==> takes_key(g, c, k),
{
    lemma_upto(m, g.addrs@, c, 128);
    let a = g.addrs@;
    assert forall|k: Seq<u64>| #[trigger] keys_upto(m, a, c, 128).contains(k) <==> takes_key(g, c, k) by {
        if keys_upto(m, a, c, 128).contains(k) {
            let j = choose|j: int| 0 <= j < 128 && #[trigger] present(m, a, j) && k == key_at(m, a, c, j);
            let (i, p) = (j / 16, (j % 16) as u64);
            let t = (m[i]->0).0@;
            assert(marked_at(m, i, t, p));
            assert(g.q.view().h3s.conn.v_reset_matches_on(t, p));
            assert(k == key_words(a[p as int]->0, t, c));
        }
        if takes_key(g, c, k) {
            let (p, t) = choose|p: PathId, t: Seq<u8>|
                p < MAX_PATHS && a[p as int] is Some && t.len() == 16 && #[trigger] g.q.view().h3s.conn.v_reset_matches_on(t, p)
                    && k == #[trigger] key_words(a[p as int]->0, t, c);
            let i = choose|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p);
            let j = i * 16 + p as int;
            assert(j / 16 == i && j % 16 == p as int);
            assert(present(m, a, j));
            assert(k == key_at(m, a, c, j));
        }
    }
}

/// The keys of the first `n` slots, counted.
pub open spec fn total<'a, S: QsNeeds<'a>>(slots: Seq<Option<SlotG<S>>>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        total(slots, (n - 1) as nat) + slot_keys(slots[n - 1], (n - 1) as u64).len()
    }
}

/// Slot `c`'s connection has marks that say what it takes.
pub open spec fn marked<'a, S: QsNeeds<'a>>(x: Option<SlotG<S>>) -> bool {
    x matches Some(g) ==> says(marks_of(g.q), g.q)
}

proof fn lemma_total_bound<'a, S: QsNeeds<'a>>(slots: Seq<Option<SlotG<S>>>, n: nat, c: int)
    requires
        n <= slots.len(),
        0 <= c < n,
        slots[c] is None,
    ensures
        total(slots, n) <= (n - 1) * 128,
    decreases n,
{
    let last = slots[n - 1];
    let l = (n - 1) as nat;
    if let Some(g) = last {
        lemma_upto(marks_of(g.q), g.addrs@, l as u64, 128);
    }
    assert(slot_keys(last, l as u64).len() <= 128);
    if c == n - 1 {
        assert(slot_keys(last, l as u64) =~= Set::<Seq<u64>>::empty());
        lemma_total_cap(slots, l);
    } else {
        lemma_total_bound(slots, l, c);
    }
}

proof fn lemma_total_cap<'a, S: QsNeeds<'a>>(slots: Seq<Option<SlotG<S>>>, n: nat)
    requires
        n <= slots.len(),
    ensures
        total(slots, n) <= n * 128,
    decreases n,
{
    if n > 0 {
        let l = (n - 1) as nat;
        if let Some(g) = slots[l as int] {
            lemma_upto(marks_of(g.q), g.addrs@, l as u64, 128);
        }
        assert(slot_keys(slots[l as int], l as u64).len() <= 128);
        lemma_total_cap(slots, l);
    }
}

proof fn lemma_total_update<'a, S: QsNeeds<'a>>(slots: Seq<Option<SlotG<S>>>, c: int, x: Option<SlotG<S>>, n: nat)
    requires
        n <= slots.len(),
        0 <= c < slots.len(),
    ensures
        total(slots.update(c, x), n) + (if c < n { slot_keys(slots[c], c as u64).len() } else { 0 }) == total(slots, n) + (if c
            < n {
            slot_keys(x, c as u64).len()
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_total_update(slots, c, x, (n - 1) as nat);
    }
}

/// The set is the table's: each slot's keys and no other, and it counts them.
pub open spec fn owners_ok<'a, S: QsNeeds<'a>>(t: Trie, slots: Seq<Option<SlotG<S>>>) -> bool {
    &&& slots.len() == MAX_CONNS
    &&& owners::ok(t, 9)
    &&& owners::cnt(t, 9) == total(slots, MAX_CONNS as nat)
    &&& forall|c: int| 0 <= c < MAX_CONNS ==> marked(#[trigger] slots[c])
    &&& forall|k: Seq<u64>|
        k.len() == 9 ==> (#[trigger] owners::holds(t, k) <==> exists|c: int|
            0 <= c < MAX_CONNS && #[trigger] slot_keys(slots[c], c as u64).contains(k))
}

/// The server's set, there between units, is the table's.
#[verifier::opaque]
pub open spec fn held_ok<'a, S: QsNeeds<'a>>(o: Option<Trie>, slots: Seq<Option<SlotG<S>>>) -> bool {
    o matches Some(t) && owners_ok(t, slots)
}

/// The set holds what it was made with, under a million bytes (`quic::route::owners::lemma_mem`).
pub proof fn lemma_held_mem<'a, S: QsNeeds<'a>>(o: Option<Trie>, slots: Seq<Option<SlotG<S>>>)
    requires
        held_ok(o, slots),
    ensures
        o->0.mem_len() == owners::mem_owners(),
        owners::mem_owners() == 992_384,
{
    reveal(held_ok);
    owners::lemma_mem(o->0, 9);
}

/// The empty table's set is the empty one.
pub proof fn lemma_owners_new<'a, S: QsNeeds<'a>>(t: Trie, slots: Seq<Option<SlotG<S>>>)
    requires
        slots.len() == MAX_CONNS,
        forall|c: int| 0 <= c < MAX_CONNS ==> #[trigger] slots[c] is None,
        owners::ok(t, 9),
        owners::cnt(t, 9) == 0,
        forall|k: Seq<u64>| !#[trigger] owners::holds(t, k),
    ensures
        owners_ok(t, slots),
{
    lemma_total_none(slots, MAX_CONNS as nat);
}

proof fn lemma_total_none<'a, S: QsNeeds<'a>>(slots: Seq<Option<SlotG<S>>>, n: nat)
    requires
        n <= slots.len(),
        forall|c: int| 0 <= c < n ==> #[trigger] slots[c] is None,
    ensures
        total(slots, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_total_none(slots, (n - 1) as nat);
        assert(slot_keys(slots[n - 1], (n - 1) as u64) =~= Set::<Seq<u64>>::empty());
    }
}

/// Every key of a slot has nine words, the last the slot.
proof fn lemma_slot_key<'a, S: QsNeeds<'a>>(x: Option<SlotG<S>>, c: u64, k: Seq<u64>)
    requires
        slot_keys(x, c).contains(k),
    ensures
        k.len() == 9,
        k[8] == c,
{
    let g = x->0;
    lemma_upto(marks_of(g.q), g.addrs@, c, 128);
}

/// The set less every key of slot `c` is the table's with that slot empty.
#[verifier::spinoff_prover]
proof fn lemma_dropped<'a, S: QsNeeds<'a>>(t0: Trie, t: Trie, g: SlotG<S>, c: int, slots: Seq<Option<SlotG<S>>>)
    requires
        owners_ok(t0, slots),
        0 <= c < MAX_CONNS,
        slots[c] == Some(g),
        owners::ok(t, 9),
        owners::cnt(t, 9) + slot_keys(slots[c], c as u64).len() == owners::cnt(t0, 9),
        forall|k: Seq<u64>|
            k.len() == 9 ==> #[trigger] owners::holds(t, k) == (owners::holds(t0, k) && !slot_keys(slots[c], c as u64).contains(k)),
    ensures
        owners_ok(t, slots.update(c, None)),
{
    let cc = c as u64;
    let own = slot_keys(slots[c], cc);
    let z = slots.update(c, None);
    lemma_total_update(slots, c, None, MAX_CONNS as nat);
    assert(slot_keys(None::<SlotG<S>>, cc) =~= Set::<Seq<u64>>::empty());
    assert forall|d: int| 0 <= d < MAX_CONNS implies marked(#[trigger] z[d]) by {
        assert(marked(slots[d]) || d == c);
    }
    assert forall|k: Seq<u64>| k.len() == 9 implies (#[trigger] owners::holds(t, k) <==> exists|d: int|
        0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k)) by {
        if owners::holds(t, k) {
            let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(slots[d], d as u64).contains(k);
            assert(d != c);
            assert(z[d] == slots[d]);
            assert(slot_keys(z[d], d as u64).contains(k));
        }
        if exists|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k) {
            let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k);
            assert(d != c);
            assert(z[d] == slots[d]);
            assert(slot_keys(slots[d], d as u64).contains(k));
            assert(owners::holds(t0, k));
            lemma_slot_key(slots[d], d as u64, k);
            if own.contains(k) {
                lemma_slot_key(slots[c], cc, k);
            }
        }
    }
}

/// ... and with every key of the slot put there, the table's with it full.
#[verifier::spinoff_prover]
proof fn lemma_added<'a, S: QsNeeds<'a>>(t0: Trie, t: Trie, g: SlotG<S>, c: int, slots: Seq<Option<SlotG<S>>>)
    requires
        owners_ok(t0, slots),
        0 <= c < MAX_CONNS,
        slots[c] is None,
        marked(Some(g)),
        owners::ok(t, 9),
        owners::cnt(t, 9) == owners::cnt(t0, 9) + slot_keys(Some(g), c as u64).len(),
        forall|k: Seq<u64>|
            k.len() == 9 ==> #[trigger] owners::holds(t, k) == (owners::holds(t0, k) || slot_keys(Some(g), c as u64).contains(k)),
    ensures
        owners_ok(t, slots.update(c, Some(g))),
{
    let cc = c as u64;
    let z = slots.update(c, Some(g));
    lemma_total_update(slots, c, Some(g), MAX_CONNS as nat);
    assert(slot_keys(slots[c], cc) =~= Set::<Seq<u64>>::empty());
    assert forall|d: int| 0 <= d < MAX_CONNS implies marked(#[trigger] z[d]) by {
        assert(marked(slots[d]) || d == c);
    }
    assert forall|k: Seq<u64>| k.len() == 9 implies (#[trigger] owners::holds(t, k) <==> exists|d: int|
        0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k)) by {
        if owners::holds(t, k) {
            if owners::holds(t0, k) {
                let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(slots[d], d as u64).contains(k);
                assert(d != c);
                assert(z[d] == slots[d]);
                assert(slot_keys(z[d], d as u64).contains(k));
            } else {
                assert(slot_keys(z[c], cc).contains(k));
            }
        }
        if exists|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k) {
            let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(z[d], d as u64).contains(k);
            if d != c {
                assert(z[d] == slots[d]);
                assert(slot_keys(slots[d], d as u64).contains(k));
                assert(owners::holds(t0, k));
            }
        }
    }
}

/// Every key of slot `c` of `g` out of the set (`take_slot`).
#[verifier::spinoff_prover]
pub(crate) fn drop_keys<'a, S: QsNeeds<'a>>(t: Trie, g: &SlotG<S>, c: usize, Ghost(slots): Ghost<Seq<Option<SlotG<S>>>>, Tracked(b): Tracked<&mut Budget>) -> (r: Trie)
    requires
        owners_ok(t, slots),
        c < MAX_CONNS,
        slots[c as int] == Some(*g),
        g.q.wf(),
        old(b).n() >= X_OWN,
    ensures
        owners_ok(r, slots.update(c as int, None)),
        r.mem_len() == t.mem_len(),
        old(b).n() - final(b).n() <= X_OWN,
        final(b).asked() <= old(b).asked(),
{
    let ghost t0 = t;
    let ghost cc = c as u64;
    let marks = g.q.token_marks(Tracked(b));
    let ghost m = marks@;
    let ghost a = g.addrs@;
    let ghost own = slot_keys(slots[c as int], cc);
    proof {
        assert(says(m, g.q));
        assert(marked(slots[c as int]));
        lemma_marks_keys(*g, cc, m);
        lemma_marks_keys(*g, cc, marks_of(g.q));
        lemma_upto(m, a, cc, 128);
        lemma_upto(marks_of(g.q), a, cc, 128);
        assert(own =~= keys_upto(m, a, cc, 128));
    }
    let mut t = t;
    let mut j: usize = 0;
    while j < SLOT_KEYS
        invariant
            j <= 128,
            c < MAX_CONNS,
            cc == c as u64,
            m == marks@,
            m.len() == 8,
            a == g.addrs@,
            own == keys_upto(m, a, cc, 128),
            forall|k: Seq<u64>| k.len() == 9 && #[trigger] own.contains(k) ==> owners::holds(t0, k),
            owners::ok(t, 9),
            t.mem_len() == t0.mem_len(),
            owners::cnt(t, 9) + keys_upto(m, a, cc, j as nat).len() == owners::cnt(t0, 9),
            forall|k: Seq<u64>|
                k.len() == 9 ==> #[trigger] owners::holds(t, k) == (owners::holds(t0, k) && !keys_upto(m, a, cc, j as nat).contains(k)),
            old(b).n() >= X_OWN,
            old(b).n() - b.n() <= quic::api::conn::X_TAKES + j * 11740,
            b.asked() <= old(b).asked(),
        decreases 128 - j,
    {
        tick(Tracked(b), 1);
        let (i, p) = (j / 16, j % 16);
        let ghost gone = keys_upto(m, a, cc, j as nat);
        if let Some(x) = marks[i] {
            if x.1 & (1u16 << (p as u16)) != 0 {
                if let Some(addr) = &g.addrs[p] {
                    proof {
                        assert(slot_bit(p as u64) == 1u16 << (p as u16));
                        assert(present(m, a, j as int));
                        lemma_upto(m, a, cc, (j + 1) as nat);
                    }
                    let k = key_of(addr, &x.0, c as u64, Tracked(b));
                    proof {
                        assert(k@ == key_at(m, a, cc, j as int));
                        assert(own.contains(k@)) by {
                            lemma_upto(m, a, cc, 128);
                            assert(present(m, a, j as int));
                        }
                        assert(k@.skip(0) =~= k@);
                    }
                    let ghost t1 = t;
                    t = owners::del(t, &k, 0, Tracked(b));
                    proof {
                        let next = keys_upto(m, a, cc, (j + 1) as nat);
                        assert(next == gone.insert(k@));
                        assert(owners::holds(t1, k@) == !gone.contains(k@));
                        assert(next.len() == gone.len() + (if gone.contains(k@) { 0int } else { 1 }));
                    }
                }
            }
        }
        proof {
            assert(slot_bit(p as u64) == 1u16 << (p as u16));
            if !present(m, a, j as int) {
                assert(keys_upto(m, a, cc, (j + 1) as nat) == gone);
            }
        }
        j += 1;
    }
    proof {
        lemma_dropped(t0, t, *g, c as int, slots);
    }
    t
}

/// Slot `c`'s keys into the set (`set_slot`), the slot empty before.
#[verifier::spinoff_prover]
pub(crate) fn add_keys<'a, S: QsNeeds<'a>>(t: Trie, g: &SlotG<S>, c: usize, Ghost(slots): Ghost<Seq<Option<SlotG<S>>>>, Tracked(b): Tracked<&mut Budget>) -> (r: Trie)
    requires
        owners_ok(t, slots),
        c < MAX_CONNS,
        slots[c as int] is None,
        g.q.wf(),
        old(b).n() >= X_OWN,
    ensures
        owners_ok(r, slots.update(c as int, Some(*g))),
        r.mem_len() == t.mem_len(),
        old(b).n() - final(b).n() <= X_OWN,
        final(b).asked() <= old(b).asked(),
{
    let ghost t0 = t;
    let ghost cc = c as u64;
    let marks = g.q.token_marks(Tracked(b));
    let ghost m = marks@;
    let ghost a = g.addrs@;
    proof {
        assert(says(m, g.q));
        lemma_total_bound(slots, MAX_CONNS as nat, c as int);
        assert forall|k: Seq<u64>| k.len() == 9 && k[8] == cc implies !#[trigger] owners::holds(t, k) by {
            if owners::holds(t, k) {
                let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(slots[d], d as u64).contains(k);
                lemma_slot_key(slots[d], d as u64, k);
                assert(d == c);
                assert(slot_keys(slots[d], d as u64) =~= Set::<Seq<u64>>::empty());
            }
        }
    }
    let mut t = t;
    let mut j: usize = 0;
    while j < SLOT_KEYS
        invariant
            j <= 128,
            c < MAX_CONNS,
            cc == c as u64,
            m == marks@,
            m.len() == 8,
            a == g.addrs@,
            owners::cnt(t0, 9) <= 101 * 128,
            forall|k: Seq<u64>| k.len() == 9 && k[8] == cc ==> !#[trigger] owners::holds(t0, k),
            owners::ok(t, 9),
            t.mem_len() == t0.mem_len(),
            owners::cnt(t, 9) == owners::cnt(t0, 9) + keys_upto(m, a, cc, j as nat).len(),
            forall|k: Seq<u64>|
                k.len() == 9 ==> #[trigger] owners::holds(t, k) == (owners::holds(t0, k) || keys_upto(m, a, cc, j as nat).contains(k)),
            old(b).n() >= X_OWN,
            old(b).n() - b.n() <= quic::api::conn::X_TAKES + j * 11740,
            b.asked() <= old(b).asked(),
        decreases 128 - j,
    {
        tick(Tracked(b), 1);
        let (i, p) = (j / 16, j % 16);
        let ghost put = keys_upto(m, a, cc, j as nat);
        if let Some(x) = marks[i] {
            if x.1 & (1u16 << (p as u16)) != 0 {
                if let Some(addr) = &g.addrs[p] {
                    proof {
                        assert(slot_bit(p as u64) == 1u16 << (p as u16));
                        assert(present(m, a, j as int));
                        lemma_upto(m, a, cc, j as nat);
                    }
                    let k = key_of(addr, &x.0, c as u64, Tracked(b));
                    proof {
                        assert(k@ == key_at(m, a, cc, j as int));
                        assert(k@.skip(0) =~= k@);
                        assert(k@[8] == cc);
                    }
                    let ghost t1 = t;
                    assert(owners::cnt(t, 9) < owners::cap());
                    t = owners::put(t, &k, 0, Tracked(b));
                    proof {
                        let next = keys_upto(m, a, cc, (j + 1) as nat);
                        assert(next == put.insert(k@));
                        assert(owners::holds(t1, k@) == put.contains(k@));
                        assert(next.len() == put.len() + (if put.contains(k@) { 0int } else { 1 }));
                    }
                }
            }
        }
        proof {
            assert(slot_bit(p as u64) == 1u16 << (p as u16));
            if !present(m, a, j as int) {
                assert(keys_upto(m, a, cc, (j + 1) as nat) == put);
            }
        }
        j += 1;
    }
    proof {
        lemma_marks_keys(*g, cc, m);
        let mo = marks_of(g.q);
        assert(says(mo, g.q));
        lemma_marks_keys(*g, cc, mo);
        lemma_upto(m, a, cc, 128);
        lemma_upto(mo, a, cc, 128);
        assert(slot_keys(Some(*g), cc) =~= keys_upto(m, a, cc, 128));
        lemma_added(t0, t, *g, c as int, slots);
    }
    t
}

/// The least slot that takes `tail` at `from`, if one does.
#[verifier::spinoff_prover]
pub(crate) fn first_owner<'a, S: QsNeeds<'a>>(t: &Trie, from: &Addr, tail: &[u8; 16], Ghost(slots): Ghost<Seq<Option<SlotG<S>>>>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        owners_ok(*t, slots),
        old(b).n() >= 39 + 9 * 1300,
    ensures
        r is None ==> forall|c: int| 0 <= c < MAX_CONNS ==> !(#[trigger] slots[c] matches Some(g) && takes_key(g, c as u64, key_words(*from, tail@, c as u64))),
        r matches Some(c) ==> c < MAX_CONNS && (slots[c as int] matches Some(g) && takes_key(g, c, key_words(*from, tail@, c))) && forall|d: int|
            0 <= d < c ==> !(#[trigger] slots[d] matches Some(g) && takes_key(g, d as u64, key_words(*from, tail@, d as u64))),
        old(b).n() - final(b).n() <= 39 + 9 * 1300,
        final(b).asked() <= old(b).asked(),
{
    let k = key_of(from, tail, 0, Tracked(b));
    let r = owners::first_under(t, &k, 0, Tracked(b));
    proof {
        let at = |w: u64| key_words(*from, tail@, w);
        assert forall|w: u64| #[trigger] k@.subrange(0, 8).push(w) == at(w) by {
            assert(k@.subrange(0, 8).push(w) =~= at(w));
        }
        assert forall|d: int| 0 <= d < MAX_CONNS && (#[trigger] slots[d] matches Some(g) && takes_key(g, d as u64, at(d as u64))) implies owners::holds(*t, at(d as u64)) by {
            let g = slots[d]->0;
            assert(marked(slots[d]));
            lemma_marks_keys(g, d as u64, marks_of(g.q));
            assert(slot_keys(slots[d], d as u64).contains(at(d as u64)));
        }
        if let Some(c) = r {
            let kc = at(c);
            assert(k@.subrange(0, 8).push(c) == kc);
            let d = choose|d: int| 0 <= d < MAX_CONNS && #[trigger] slot_keys(slots[d], d as u64).contains(kc);
            lemma_slot_key(slots[d], d as u64, kc);
            assert(d == c);
            let g = slots[d]->0;
            assert(marked(slots[d]));
            lemma_marks_keys(g, c, marks_of(g.q));
            assert forall|d: int| 0 <= d < c implies !(#[trigger] slots[d] matches Some(g) && takes_key(g, d as u64, at(d as u64))) by {
                if slots[d] matches Some(g) && takes_key(g, d as u64, at(d as u64)) {
                    assert(owners::holds(*t, at(d as u64)));
                    assert(k@.subrange(0, 8).push(d as u64) == at(d as u64));
                }
            }
        } else {
            assert forall|d: int| 0 <= d < MAX_CONNS implies !(#[trigger] slots[d] matches Some(g) && takes_key(g, d as u64, at(d as u64))) by {
                if slots[d] matches Some(g) && takes_key(g, d as u64, at(d as u64)) {
                    assert(owners::holds(*t, at(d as u64)));
                    assert(k@.subrange(0, 8).push(d as u64) == at(d as u64));
                }
            }
        }
    }
    r
}

} // verus!
