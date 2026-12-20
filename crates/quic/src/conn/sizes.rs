//! bind-sent-size (docs/rca/2026-12-20-sent-size-before-padding.md): each recovery record's `size` against the length
//! of the packet that carries its number, in the log (`parts::wf_size`, a part of `wf_pn`) and in a datagram being
//! built (`built_sizes`). A record only joins a store when its packet is built, and a store only loses records or keeps
//! their sizes (`ents_sub`) until the datagram is logged, so `built_sizes` at `commit_datagram` keeps `wf_size`.
use vstd::prelude::*;

use super::*;

verus! {

pub type Ents = Seq<(u64, SentRecord)>;

/// Every record of `e`, space `k`'s store, whose number a kind-`k` packet of `s` carries has that packet's length.
#[verifier::opaque]
pub(crate) open spec fn sizes_k(s: Seq<SpecOutPacket>, k: PacketKind, e: Ents) -> bool {
    forall|j: int, m: int|
        #![trigger s[j], e[m]]
        0 <= j < s.len() && 0 <= m < e.len() && s[j].kind == k && s[j].pn == e[m].0 ==> e[m].1.size == out_packet_len(
            s[j],
        )
}

/// `sizes_k` on `r`'s three stores: the datagram being built (`s`) against the records `rs` holds.
#[verifier::opaque]
pub(crate) open spec fn built_sizes(r: RecSpaces, s: Seq<SpecOutPacket>) -> bool {
    &&& sizes_k(s, PacketKind::Initial, r.store(PacketKind::Initial).ents())
    &&& sizes_k(s, PacketKind::Handshake, r.store(PacketKind::Handshake).ents())
    &&& sizes_k(s, PacketKind::OneRtt, r.store(PacketKind::OneRtt).ents())
}

/// Every record of `e1` is one of `e0`'s with its number and size: an ACK, a loss, an eviction or a discard only
/// removes records (an ACK marks one, `mark_first`, size kept). Not a prefix: an ACK range cuts the middle.
#[verifier::opaque]
pub open spec fn ents_sub(e0: Ents, e1: Ents) -> bool {
    forall|m: int| #![trigger e1[m]] 0 <= m < e1.len() ==> has_rec(e0, e1[m])
}

/// `e0` holds a record with `x`'s number and size.
pub open spec fn has_rec(e0: Ents, x: (u64, SentRecord)) -> bool {
    exists|m0: int| #![trigger e0[m0]] 0 <= m0 < e0.len() && e0[m0].0 == x.0 && e0[m0].1.size == x.1.size
}

/// `ents_sub` on every store of `rs`.
#[verifier::opaque]
pub open spec fn rs_sub(a: RecSpaces, b: RecSpaces) -> bool {
    &&& ents_sub(a.store(PacketKind::Initial).ents(), b.store(PacketKind::Initial).ents())
    &&& ents_sub(a.store(PacketKind::Handshake).ents(), b.store(PacketKind::Handshake).ents())
    &&& ents_sub(a.store(PacketKind::OneRtt).ents(), b.store(PacketKind::OneRtt).ents())
}

pub(crate) proof fn lemma_sub_refl(e: Ents)
    ensures
        ents_sub(e, e),
{
    reveal(ents_sub);
    assert forall|m: int| #![trigger e[m]] 0 <= m < e.len() implies has_rec(e, e[m]) by {
        assert(e[m] == e[m]);
    }
}

pub(crate) proof fn lemma_sub_trans(a: Ents, b: Ents, c: Ents)
    requires
        ents_sub(a, b),
        ents_sub(b, c),
    ensures
        ents_sub(a, c),
{
    reveal(ents_sub);
    assert forall|m: int| #![trigger c[m]] 0 <= m < c.len() implies has_rec(a, c[m]) by {
        let m1 = choose|m1: int| 0 <= m1 < b.len() && b[m1].0 == c[m].0 && b[m1].1.size == c[m].1.size;
        assert(0 <= m1 < b.len() && b[m1] == b[m1]);
        let m0 = choose|m0: int| 0 <= m0 < a.len() && a[m0].0 == b[m1].0 && a[m0].1.size == b[m1].1.size;
        assert(a[m0] == a[m0]);
    }
}

/// A loss or an eviction: the oldest `n` records go.
pub(crate) proof fn lemma_sub_skip(e: Ents, n: int)
    requires
        0 <= n <= e.len(),
    ensures
        ents_sub(e, e.skip(n)),
{
    reveal(ents_sub);
    let f = e.skip(n);
    assert forall|m: int| #![trigger f[m]] 0 <= m < f.len() implies has_rec(e, f[m]) by {
        assert(f[m] == e[m + n]);
    }
}

/// An ACK range: records `i..j` go, and the next is marked.
pub(crate) proof fn lemma_sub_cut(e: Ents, i: int, j: int)
    requires
        0 <= i <= j <= e.len(),
    ensures
        ents_sub(e, e.subrange(0, i) + crate::sent_store::mark_first(e.subrange(j, e.len() as int))),
{
    reveal(ents_sub);
    let t = e.subrange(j, e.len() as int);
    let f = e.subrange(0, i) + crate::sent_store::mark_first(t);
    assert forall|m: int| #![trigger f[m]] 0 <= m < f.len() implies has_rec(e, f[m]) by {
        if m < i {
            assert(f[m] == e[m]);
        } else {
            let x = m - i;
            assert(f[m] == crate::sent_store::mark_first(t)[x]);
            if x == 0 {
                assert(crate::sent_store::mark_first(t)[0] == crate::sent_store::marked(t[0]));
            } else {
                assert(crate::sent_store::mark_first(t)[x] == t[x]);
            }
            assert(t[x] == e[j + x]);
        }
    }
}

/// A discard: no record left.
pub(crate) proof fn lemma_sub_empty(e0: Ents, e1: Ents)
    requires
        e1.len() == 0,
    ensures
        ents_sub(e0, e1),
{
    reveal(ents_sub);
}

pub(crate) proof fn lemma_rs_sub_refl(a: RecSpaces)
    ensures
        rs_sub(a, a),
{
    reveal(rs_sub);
    lemma_sub_refl(a.store(PacketKind::Initial).ents());
    lemma_sub_refl(a.store(PacketKind::Handshake).ents());
    lemma_sub_refl(a.store(PacketKind::OneRtt).ents());
}

pub(crate) proof fn lemma_rs_sub_trans(a: RecSpaces, b: RecSpaces, c: RecSpaces)
    requires
        rs_sub(a, b),
        rs_sub(b, c),
    ensures
        rs_sub(a, c),
{
    reveal(rs_sub);
    lemma_sub_trans(a.store(PacketKind::Initial).ents(), b.store(PacketKind::Initial).ents(), c.store(PacketKind::Initial).ents());
    lemma_sub_trans(a.store(PacketKind::Handshake).ents(), b.store(PacketKind::Handshake).ents(), c.store(PacketKind::Handshake).ents());
    lemma_sub_trans(a.store(PacketKind::OneRtt).ents(), b.store(PacketKind::OneRtt).ents(), c.store(PacketKind::OneRtt).ents());
}

/// A step on space `k`'s store alone (`others_same`).
pub(crate) proof fn lemma_rs_sub_step(a: RecSpaces, b: RecSpaces, k: PacketKind)
    requires
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] b.store(k2) == a.store(k2),
        ents_sub(a.store(k).ents(), b.store(k).ents()),
    ensures
        rs_sub(a, b),
{
    reveal(rs_sub);
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => {
            assert(b.store(h) == a.store(h) && b.store(o) == a.store(o));
        },
        PacketKind::Handshake => {
            assert(b.store(i) == a.store(i) && b.store(o) == a.store(o));
        },
        PacketKind::OneRtt => {
            assert(b.store(i) == a.store(i) && b.store(h) == a.store(h));
        },
    }
    lemma_rs_sub_refl(a);
}

/// A step that keeps every store.
pub(crate) proof fn lemma_rs_sub_eq(a: RecSpaces, b: RecSpaces)
    requires
        forall|k2: PacketKind| #[trigger] b.store(k2) == a.store(k2),
    ensures
        rs_sub(a, b),
{
    reveal(rs_sub);
    assert(b.store(PacketKind::Initial) == a.store(PacketKind::Initial));
    assert(b.store(PacketKind::Handshake) == a.store(PacketKind::Handshake));
    assert(b.store(PacketKind::OneRtt) == a.store(PacketKind::OneRtt));
    lemma_rs_sub_refl(a);
}

pub(crate) proof fn lemma_sizes_sub(s: Seq<SpecOutPacket>, k: PacketKind, e0: Ents, e1: Ents)
    requires
        sizes_k(s, k, e0),
        ents_sub(e0, e1),
    ensures
        sizes_k(s, k, e1),
{
    reveal(sizes_k);
    reveal(ents_sub);
    assert forall|j: int, m: int|
        #![trigger s[j], e1[m]]
        0 <= j < s.len() && 0 <= m < e1.len() && s[j].kind == k && s[j].pn == e1[m].0 implies e1[m].1.size
        == out_packet_len(s[j]) by {
        let m0 = choose|m0: int| 0 <= m0 < e0.len() && e0[m0].0 == e1[m].0 && e0[m0].1.size == e1[m].1.size;
        assert(e0[m0] == e0[m0]);
    }
}

pub(crate) proof fn lemma_built_sub(s: Seq<SpecOutPacket>, a: RecSpaces, b: RecSpaces)
    requires
        built_sizes(a, s),
        rs_sub(a, b),
    ensures
        built_sizes(b, s),
{
    reveal(built_sizes);
    reveal(rs_sub);
    lemma_sizes_sub(s, PacketKind::Initial, a.store(PacketKind::Initial).ents(), b.store(PacketKind::Initial).ents());
    lemma_sizes_sub(s, PacketKind::Handshake, a.store(PacketKind::Handshake).ents(), b.store(PacketKind::Handshake).ents());
    lemma_sizes_sub(s, PacketKind::OneRtt, a.store(PacketKind::OneRtt).ents(), b.store(PacketKind::OneRtt).ents());
}

/// A record `x` whose number no kind-`k` packet of `s` carries.
pub(crate) proof fn lemma_sizes_push(s: Seq<SpecOutPacket>, k: PacketKind, e: Ents, x: (u64, SentRecord))
    requires
        sizes_k(s, k, e),
        forall|j: int| 0 <= j < s.len() && #[trigger] s[j].kind == k ==> s[j].pn != x.0,
    ensures
        sizes_k(s, k, e.push(x)),
{
    reveal(sizes_k);
    let f = e.push(x);
    assert forall|j: int, m: int|
        #![trigger s[j], f[m]]
        0 <= j < s.len() && 0 <= m < f.len() && s[j].kind == k && s[j].pn == f[m].0 implies f[m].1.size
        == out_packet_len(s[j]) by {
        assert(m < e.len());
        assert(f[m] == e[m]);
    }
}

/// `s` with packet `v` pushed, `v`'s record `x` pushed on its store: `x` has `v`'s length and no packet of `s` has
/// `v`'s number.
pub(crate) proof fn lemma_sizes_both(s: Seq<SpecOutPacket>, k: PacketKind, e: Ents, v: SpecOutPacket, x: (u64, SentRecord))
    requires
        sizes_k(s, k, e),
        forall|j: int| 0 <= j < s.len() && #[trigger] s[j].kind == k ==> s[j].pn != x.0,
        forall|m: int| 0 <= m < e.len() ==> (#[trigger] e[m]).0 != v.pn,
        v.pn == x.0,
        x.1.size == out_packet_len(v),
    ensures
        sizes_k(s.push(v), k, e.push(x)),
{
    reveal(sizes_k);
    let (t, f) = (s.push(v), e.push(x));
    assert forall|j: int, m: int|
        #![trigger t[j], f[m]]
        0 <= j < t.len() && 0 <= m < f.len() && t[j].kind == k && t[j].pn == f[m].0 implies f[m].1.size
        == out_packet_len(t[j]) by {
        if j < s.len() {
            assert(t[j] == s[j]);
            assert(m < e.len());
            assert(f[m] == e[m]);
        } else {
            assert(t[j] == v);
            if m < e.len() {
                assert(f[m] == e[m]);
            }
        }
    }
}

/// `s` with packet `v` pushed, no record of `e` carrying `v`'s number.
pub(crate) proof fn lemma_sizes_new(s: Seq<SpecOutPacket>, k: PacketKind, e: Ents, v: SpecOutPacket)
    requires
        sizes_k(s, k, e),
        v.kind == k ==> forall|m: int| 0 <= m < e.len() ==> (#[trigger] e[m]).0 != v.pn,
    ensures
        sizes_k(s.push(v), k, e),
{
    reveal(sizes_k);
    let t = s.push(v);
    assert forall|j: int, m: int|
        #![trigger t[j], e[m]]
        0 <= j < t.len() && 0 <= m < e.len() && t[j].kind == k && t[j].pn == e[m].0 implies e[m].1.size
        == out_packet_len(t[j]) by {
        if j < s.len() {
            assert(t[j] == s[j]);
        }
    }
}

pub(crate) proof fn lemma_sizes_empty(k: PacketKind, e: Ents)
    ensures
        sizes_k(Seq::<SpecOutPacket>::empty(), k, e),
{
    reveal(sizes_k);
}

/// Packet 0 of `s` grew by `x` (`pad_first`) and so did its record, `e`'s at `i`; no other kind-`k` packet of `s`
/// carries its number.
pub(crate) proof fn lemma_sizes_grown(s: Seq<SpecOutPacket>, k: PacketKind, e: Ents, i: int, x: nat)
    requires
        sizes_k(s, k, e),
        s.len() >= 1,
        s[0].kind == k,
        0 <= i < e.len(),
        e[i].0 == s[0].pn,
        forall|j: int| 0 < j < s.len() && #[trigger] s[j].kind == k ==> s[j].pn != s[0].pn,
        forall|m: int| 0 <= m < e.len() && m != i ==> (#[trigger] e[m]).0 != s[0].pn,
        e[i].1.size + x <= u64::MAX,
    ensures
        ({
            let t = s.update(0, padded(s[0], x));
            let f = e.update(i, (e[i].0, SentRecord { size: (e[i].1.size + x) as u64, ..e[i].1 }));
            out_packet_len(t[0]) == out_packet_len(s[0]) + x ==> sizes_k(t, k, f)
        }),
{
    reveal(sizes_k);
    let t = s.update(0, padded(s[0], x));
    let f = e.update(i, (e[i].0, SentRecord { size: (e[i].1.size + x) as u64, ..e[i].1 }));
    if out_packet_len(t[0]) == out_packet_len(s[0]) + x {
        assert(padded(s[0], x).kind == s[0].kind && padded(s[0], x).pn == s[0].pn);
        assert forall|j: int, m: int|
            #![trigger t[j], f[m]]
            0 <= j < t.len() && 0 <= m < f.len() && t[j].kind == k && t[j].pn == f[m].0 implies f[m].1.size
            == out_packet_len(t[j]) by {
            if j == 0 {
                assert(m == i);
                assert(s[0].pn == e[i].0);
            } else {
                assert(t[j] == s[j]);
                assert(m != i);
                assert(f[m] == e[m]);
            }
        }
    }
}

/// `parts::wf_size` across a store that only lost records.
pub(crate) proof fn lemma_wf_size_sub(log: Seq<SpecOutDatagram>, k: PacketKind, e0: Ents, e1: Ents)
    requires
        parts::wf_size(log, k, e0),
        ents_sub(e0, e1),
    ensures
        parts::wf_size(log, k, e1),
{
    reveal(parts::wf_size);
    assert forall|i: int| 0 <= i < log.len() implies sizes_k(#[trigger] log[i].packets, k, e1) by {
        lemma_sizes_sub(log[i].packets, k, e0, e1);
    }
}

pub(crate) proof fn lemma_sizes_ok_sub(log: Seq<SpecOutDatagram>, a: RecSpaces, b: RecSpaces)
    requires
        parts::sizes_ok(log, a),
        rs_sub(a, b),
    ensures
        parts::sizes_ok(log, b),
{
    reveal(rs_sub);
    lemma_wf_size_sub(log, PacketKind::Initial, a.store(PacketKind::Initial).ents(), b.store(PacketKind::Initial).ents());
    lemma_wf_size_sub(log, PacketKind::Handshake, a.store(PacketKind::Handshake).ents(), b.store(PacketKind::Handshake).ents());
    lemma_wf_size_sub(log, PacketKind::OneRtt, a.store(PacketKind::OneRtt).ents(), b.store(PacketKind::OneRtt).ents());
}

/// A space's records discarded (`RecSpaces::discard_b`): `wf_size` kept.
pub(crate) proof fn lemma_sizes_ok_drop(log: Seq<SpecOutDatagram>, a: RecSpaces, b: RecSpaces, k: PacketKind)
    requires
        parts::sizes_ok(log, a),
        b.others_same(a, k),
        b.store(k).ents().len() == 0,
    ensures
        parts::sizes_ok(log, b),
{
    lemma_sub_empty(a.store(k).ents(), b.store(k).ents());
    lemma_rs_sub_step(a, b, k);
    lemma_sizes_ok_sub(log, a, b);
}

/// The log's kind-`k` packet numbers hold each of its kind-`k` packets'.
pub(crate) proof fn lemma_pkts_in(s: Seq<SpecOutPacket>, k: PacketKind, j: int)
    requires
        0 <= j < s.len(),
        s[j].kind == k,
    ensures
        packets_pns(s, k).contains(s[j].pn),
    decreases s.len(),
{
    if j == s.len() - 1 {
        assert(packets_pns(s, k) == packets_pns(s.drop_last(), k).push(s[j].pn));
        assert(packets_pns(s, k)[packets_pns(s, k).len() - 1] == s[j].pn);
    } else {
        assert(s.drop_last()[j] == s[j]);
        lemma_pkts_in(s.drop_last(), k, j);
        let a = packets_pns(s.drop_last(), k);
        let n = choose|n: int| 0 <= n < a.len() && a[n] == s[j].pn;
        if s.last().kind == k {
            assert(packets_pns(s, k)[n] == a.push(s.last().pn)[n]);
        } else {
            assert(packets_pns(s, k) == a);
        }
    }
}

pub(crate) proof fn lemma_log_in(log: Seq<SpecOutDatagram>, k: PacketKind, i: int, j: int)
    requires
        0 <= i < log.len(),
        0 <= j < log[i].packets.len(),
        log[i].packets[j].kind == k,
    ensures
        log_pns(log, k).contains(log[i].packets[j].pn),
    decreases log.len(),
{
    let a = log_pns(log.drop_last(), k);
    let b = packets_pns(log.last().packets, k);
    assert(log_pns(log, k) == a + b);
    if i == log.len() - 1 {
        lemma_pkts_in(log.last().packets, k, j);
        let n = choose|n: int| 0 <= n < b.len() && b[n] == log[i].packets[j].pn;
        assert((a + b)[a.len() + n] == b[n]);
    } else {
        assert(log.drop_last()[i] == log[i]);
        lemma_log_in(log.drop_last(), k, i, j);
        let n = choose|n: int| 0 <= n < a.len() && a[n] == log[i].packets[j].pn;
        assert((a + b)[n] == a[n]);
    }
}

/// A record whose number is at least `n`, above every logged one of its space, joins store `k`.
pub(crate) proof fn lemma_wf_size_push(log: Seq<SpecOutDatagram>, k: PacketKind, e: Ents, x: (u64, SentRecord), n: u64)
    requires
        parts::wf_size(log, k, e),
        pns_ok(log_pns(log, k), n),
        n <= x.0,
    ensures
        parts::wf_size(log, k, e.push(x)),
{
    reveal(parts::wf_size);
    assert forall|i: int| 0 <= i < log.len() implies sizes_k(#[trigger] log[i].packets, k, e.push(x)) by {
        let s = log[i].packets;
        assert forall|j: int| 0 <= j < s.len() && #[trigger] s[j].kind == k implies s[j].pn != x.0 by {
            lemma_log_in(log, k, i, j);
        }
        lemma_sizes_push(s, k, e, x);
    }
}

/// Record `i` of store `k`, whose number no logged packet of its space carries, changed its size.
pub(crate) proof fn lemma_wf_size_set(log: Seq<SpecOutDatagram>, k: PacketKind, e: Ents, i: int, x: (u64, SentRecord), n: u64)
    requires
        parts::wf_size(log, k, e),
        0 <= i < e.len(),
        e[i].0 == x.0,
        pns_ok(log_pns(log, k), n),
        n <= x.0,
    ensures
        parts::wf_size(log, k, e.update(i, x)),
{
    reveal(parts::wf_size);
    let f = e.update(i, x);
    assert forall|l: int| 0 <= l < log.len() implies sizes_k(#[trigger] log[l].packets, k, f) by {
        let s = log[l].packets;
        reveal(sizes_k);
        assert(sizes_k(s, k, e));
        assert forall|j: int, m: int|
            #![trigger s[j], f[m]]
            0 <= j < s.len() && 0 <= m < f.len() && s[j].kind == k && s[j].pn == f[m].0 implies f[m].1.size
            == out_packet_len(s[j]) by {
            if m == i {
                lemma_log_in(log, k, l, j);
            } else {
                assert(f[m] == e[m]);
            }
        }
    }
}

/// The log grew by `d`, whose packets' records have their lengths.
pub(crate) proof fn lemma_wf_size_log(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, k: PacketKind, e: Ents)
    requires
        parts::wf_size(log, k, e),
        sizes_k(d.packets, k, e),
    ensures
        parts::wf_size(log.push(d), k, e),
{
    reveal(parts::wf_size);
    let l = log.push(d);
    assert forall|i: int| 0 <= i < l.len() implies sizes_k(#[trigger] l[i].packets, k, e) by {
        if i < log.len() {
            assert(l[i] == log[i]);
        }
    }
}

pub(crate) proof fn lemma_sizes_ok_log(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, r: RecSpaces)
    requires
        parts::sizes_ok(log, r),
        built_sizes(r, d.packets),
    ensures
        parts::sizes_ok(log.push(d), r),
{
    reveal(built_sizes);
    lemma_wf_size_log(log, d, PacketKind::Initial, r.store(PacketKind::Initial).ents());
    lemma_wf_size_log(log, d, PacketKind::Handshake, r.store(PacketKind::Handshake).ents());
    lemma_wf_size_log(log, d, PacketKind::OneRtt, r.store(PacketKind::OneRtt).ents());
}

/// A new connection: nothing logged.
pub(crate) proof fn lemma_sizes_ok_new(r: RecSpaces)
    ensures
        parts::sizes_ok(Seq::<SpecOutDatagram>::empty(), r),
{
    reveal(parts::wf_size);
}

/// A datagram no packet of which `rs` records: every packet's number is at least its space's next number in `r0`,
/// above all of `r0`'s records, and `r` holds `r0`'s records or fewer.
pub(crate) proof fn lemma_built_none(r0: RecSpaces, r: RecSpaces, s: Seq<SpecOutPacket>)
    requires
        forall|k: PacketKind, m: int|
            0 <= m < r0.store(k).ents().len() ==> (#[trigger] r0.store(k).ents()[m]).0 < r0.store(k).next_pn_spec(),
        forall|j: int| 0 <= j < s.len() ==> r0.store(s[j].kind).next_pn_spec() <= (#[trigger] s[j]).pn,
        rs_sub(r0, r),
    ensures
        built_sizes(r, s),
{
    reveal(built_sizes);
    reveal(sizes_k);
    assert forall|k: PacketKind| sizes_k(s, k, #[trigger] r0.store(k).ents()) by {
        let e = r0.store(k).ents();
        assert forall|j: int, m: int|
            #![trigger s[j], e[m]]
            0 <= j < s.len() && 0 <= m < e.len() && s[j].kind == k && s[j].pn == e[m].0 implies e[m].1.size
            == out_packet_len(s[j]) by {
            assert(r0.store(s[j].kind).next_pn_spec() <= s[j].pn);
        }
    }
    assert(built_sizes(r0, s)) by {
        assert(sizes_k(s, PacketKind::Initial, r0.store(PacketKind::Initial).ents()));
        assert(sizes_k(s, PacketKind::Handshake, r0.store(PacketKind::Handshake).ents()));
        assert(sizes_k(s, PacketKind::OneRtt, r0.store(PacketKind::OneRtt).ents()));
    }
    lemma_built_sub(s, r0, r);
}

/// `built_sizes` with no record of `s`'s packets: the datagram's start.
pub(crate) proof fn lemma_built_empty(r: RecSpaces)
    ensures
        built_sizes(r, Seq::<SpecOutPacket>::empty()),
{
    reveal(built_sizes);
    lemma_sizes_empty(PacketKind::Initial, r.store(PacketKind::Initial).ents());
    lemma_sizes_empty(PacketKind::Handshake, r.store(PacketKind::Handshake).ents());
    lemma_sizes_empty(PacketKind::OneRtt, r.store(PacketKind::OneRtt).ents());
}

/// A packet number taken on space `k` (`take_pn_at`): every store's records kept.
pub(crate) proof fn lemma_built_pn(r0: RecSpaces, r1: RecSpaces, s: Seq<SpecOutPacket>, k: PacketKind)
    requires
        built_sizes(r0, s),
        r1.store(k).ents() == r0.store(k).ents(),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] r1.store(j) == r0.store(j),
    ensures
        built_sizes(r1, s),
{
    reveal(built_sizes);
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => { assert(r1.store(h) == r0.store(h) && r1.store(o) == r0.store(o)); },
        PacketKind::Handshake => { assert(r1.store(i) == r0.store(i) && r1.store(o) == r0.store(o)); },
        PacketKind::OneRtt => { assert(r1.store(i) == r0.store(i) && r1.store(h) == r0.store(h)); },
    }
}

/// Packet `v` joins the datagram unrecorded (not ack-eliciting): no record of its space has its number.
pub(crate) proof fn lemma_built_new(r: RecSpaces, s: Seq<SpecOutPacket>, v: SpecOutPacket)
    requires
        built_sizes(r, s),
        forall|m: int| 0 <= m < r.store(v.kind).ents().len() ==> (#[trigger] r.store(v.kind).ents()[m]).0 != v.pn,
    ensures
        built_sizes(r, s.push(v)),
{
    reveal(built_sizes);
    lemma_sizes_new(s, PacketKind::Initial, r.store(PacketKind::Initial).ents(), v);
    lemma_sizes_new(s, PacketKind::Handshake, r.store(PacketKind::Handshake).ents(), v);
    lemma_sizes_new(s, PacketKind::OneRtt, r.store(PacketKind::OneRtt).ents(), v);
}

/// Packet `v` joins the datagram with its record `x`, pushed on store `k`.
pub(crate) proof fn lemma_built_rec(r0: RecSpaces, r1: RecSpaces, s: Seq<SpecOutPacket>, v: SpecOutPacket, k: PacketKind)
    requires
        built_sizes(r0, s),
        v.kind == k,
        r1.store(k).ents() == r0.store(k).ents().push(r1.store(k).ents().last()),
        r1.store(k).ents().last().0 == v.pn,
        r1.store(k).ents().last().1.size == out_packet_len(v),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] r1.store(j) == r0.store(j),
        pns_below(s, k, v.pn),
        forall|m: int| 0 <= m < r0.store(k).ents().len() ==> (#[trigger] r0.store(k).ents()[m]).0 != v.pn,
    ensures
        built_sizes(r1, s.push(v)),
{
    reveal(built_sizes);
    reveal(pns_below);
    let x = r1.store(k).ents().last();
    lemma_sizes_both(s, k, r0.store(k).ents(), v, x);
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => {
            assert(r1.store(h) == r0.store(h) && r1.store(o) == r0.store(o));
            lemma_sizes_new(s, h, r0.store(h).ents(), v);
            lemma_sizes_new(s, o, r0.store(o).ents(), v);
        },
        PacketKind::Handshake => {
            assert(r1.store(i) == r0.store(i) && r1.store(o) == r0.store(o));
            lemma_sizes_new(s, i, r0.store(i).ents(), v);
            lemma_sizes_new(s, o, r0.store(o).ents(), v);
        },
        PacketKind::OneRtt => {
            assert(r1.store(i) == r0.store(i) && r1.store(h) == r0.store(h));
            lemma_sizes_new(s, i, r0.store(i).ents(), v);
            lemma_sizes_new(s, h, r0.store(h).ents(), v);
        },
    }
}

/// Space `k`'s logged packet numbers are increasing and below `n` (`pns_ok`, named so callers carry it as one fact).
#[verifier::opaque]
pub(crate) open spec fn log_below(log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> bool {
    pns_ok(log_pns(log, k), n)
}

/// A packet number taken on store `k` (`commit_pn`, which keeps the records, all below `v`'s number): `built_sizes`
/// for the datagram so far, and with `v` joining it unrecorded.
pub(crate) proof fn lemma_built_step(r0: RecSpaces, r1: RecSpaces, s: Seq<SpecOutPacket>, v: SpecOutPacket, k: PacketKind)
    requires
        built_sizes(r0, s),
        v.kind == k,
        r1.others_same(r0, k),
        r1.store(k).ents() == r0.store(k).ents(),
        forall|m: int| 0 <= m < r1.store(k).ents().len() ==> (#[trigger] r1.store(k).ents()[m]).0 < v.pn,
    ensures
        built_sizes(r1, s),
        built_sizes(r1, s.push(v)),
{
    lemma_built_pn(r0, r1, s, k);
    lemma_built_new(r1, s, v);
}

/// `wf_size` once record `x` joins store `k`, its number above every logged one of its space.
pub(crate) proof fn lemma_sizes_ok_rec(log: Seq<SpecOutDatagram>, r0: RecSpaces, r1: RecSpaces, k: PacketKind, n: u64)
    requires
        parts::sizes_ok(log, r0),
        r1.store(k).ents() == r0.store(k).ents().push(r1.store(k).ents().last()),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] r1.store(j) == r0.store(j),
        log_below(log, k, n),
        n <= r1.store(k).ents().last().0,
    ensures
        parts::sizes_ok(log, r1),
{
    reveal(log_below);
    lemma_wf_size_push(log, k, r0.store(k).ents(), r1.store(k).ents().last(), n);
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => { assert(r1.store(h) == r0.store(h) && r1.store(o) == r0.store(o)); },
        PacketKind::Handshake => { assert(r1.store(i) == r0.store(i) && r1.store(o) == r0.store(o)); },
        PacketKind::OneRtt => { assert(r1.store(i) == r0.store(i) && r1.store(h) == r0.store(h)); },
    }
}

/// The kind-`k` packets of `s` are below `n`.
#[verifier::opaque]
pub(crate) open spec fn pns_below(s: Seq<SpecOutPacket>, k: PacketKind, n: u64) -> bool {
    forall|j: int| 0 <= j < s.len() && #[trigger] s[j].kind == k ==> s[j].pn < n
}

/// The kind-`k` packets of `s` are below `n` when their numbers are.
pub(crate) proof fn lemma_pkts_below(s: Seq<SpecOutPacket>, k: PacketKind, n: u64)
    requires
        pns_ok(packets_pns(s, k), n),
    ensures
        pns_below(s, k, n),
{
    reveal(pns_below);
    assert forall|j: int| 0 <= j < s.len() && #[trigger] s[j].kind == k implies s[j].pn < n by {
        lemma_pkts_in(s, k, j);
    }
}

/// A step that keeps every store's records (`take_pn_at`).
pub(crate) proof fn lemma_rs_sub_ents(a: RecSpaces, b: RecSpaces)
    requires
        forall|k2: PacketKind| #[trigger] b.store(k2).ents() == a.store(k2).ents(),
    ensures
        rs_sub(a, b),
{
    reveal(rs_sub);
    assert(b.store(PacketKind::Initial).ents() == a.store(PacketKind::Initial).ents());
    assert(b.store(PacketKind::Handshake).ents() == a.store(PacketKind::Handshake).ents());
    assert(b.store(PacketKind::OneRtt).ents() == a.store(PacketKind::OneRtt).ents());
    lemma_rs_sub_refl(a);
}

/// A step on store `k` that keeps its records (`commit_pn`) keeps every store's.
pub(crate) proof fn lemma_ents_kept(a: RecSpaces, b: RecSpaces, k: PacketKind)
    requires
        b.others_same(a, k),
        b.store(k).ents() == a.store(k).ents(),
    ensures
        forall|k2: PacketKind| #[trigger] b.store(k2).ents() == a.store(k2).ents(),
{
    assert forall|k2: PacketKind| #[trigger] b.store(k2).ents() == a.store(k2).ents() by {
        match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
}

/// Every record of a store is below its next number.
pub(crate) proof fn lemma_ents_below(r: RecSpaces)
    requires
        r.wf(),
    ensures
        forall|k: PacketKind, m: int|
            0 <= m < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[m]).0 < r.store(k).next_pn_spec(),
{
    r.lemma_wf();
    assert forall|k: PacketKind, m: int| 0 <= m < r.store(k).ents().len() implies (#[trigger] r.store(k).ents()[m]).0
        < r.store(k).next_pn_spec() by {
        r.store(k).lemma_wf();
        assert(crate::sent_store::ent_ok(r.store(k).ents()[m], r.store(k).next_pn_spec(), r.store(k).t_last_spec()));
    }
}

impl Connection {
    /// A datagram built from snapshot `o` (`built_ok`) none of whose packets `rs` recorded (a close, a path probe):
    /// every packet's number is at least its space's next in `o`, above all of `o`'s records.
    pub(super) proof fn lemma_built_unrec(c: Connection, o: Connection, s: Seq<SpecOutPacket>)
        requires
            o.wf(),
            c.built_ok(o, s),
            rs_sub(o.rs, c.rs),
        ensures
            built_sizes(c.rs, s),
    {
        reveal(parts::wf_pn);
        reveal(Connection::sent);
        assert(o.wf_pn());
        lemma_ents_below(o.rs);
        assert forall|j: int| 0 <= j < s.len() implies o.rs.store(s[j].kind).next_pn_spec() <= (#[trigger] s[j]).pn by {
            let k = s[j].kind;
            lemma_pkts_in(s, k, j);
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec()));
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        lemma_built_none(o.rs, c.rs, s);
    }

    /// Every logged packet of space `k` is below its next number.
    pub(super) proof fn lemma_log_below(c: Connection, k: PacketKind)
        requires
            c.wf(),
        ensures
            log_below(c.out_log@, k, c.sent(k).next_pn_spec()),
    {
        reveal(log_below);
        reveal(parts::wf_pn);
        reveal(Connection::sent);
        assert(c.wf_pn());
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

} // verus!
