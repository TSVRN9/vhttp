//! The second pass over a datagram, once TLS completed on it, breaks no order that `master::in_order_at` asks for. It opens 1-RTT packets alone, and a
//! 1-RTT packet has no Length (RFC 9000 §12.2), so it is the last of its datagram: what the first pass dropped stands in front of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::theorem::*;
use quic::cid::LOCAL_CID_LEN;
use quic::datagram::SpecPlain;
use quic::header::*;
use quic::payload::PacketKind;

verus! {

/// Where packets begin rises, and nothing begins behind the end.
proof fn lemma_off_rises(d: Seq<u8>, m: nat, n: nat)
    requires
        m <= n,
        d.len() <= 65535,
    ensures
        nth_off(d, m) <= nth_off(d, n) <= d.len(),
    decreases n,
{
    if n > 0 {
        lemma_off_rises(d, if m < n { m } else { (n - 1) as nat }, (n - 1) as nat);
        let b = d.skip(nth_off(d, (n - 1) as nat) as int);
        lemma_end_within(b);
    }
}

/// A packet ends within its datagram.
proof fn lemma_end_within(b: Seq<u8>)
    ensures
        rfc_header(b, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { packet_end, .. }) ==> packet_end <= b.len(),
{
}

/// A 1-RTT packet is the last of its datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_app_last(d: Seq<u8>, o: nat, off: nat)
    requires
        d.len() <= 65535,
        packet_at(d, o),
        packet_at(d, off),
        rfc_header(d.skip(o as int), LOCAL_CID_LEN as nat) is Some,
        rfc_header(d.skip(o as int), LOCAL_CID_LEN as nat)->0 is Short,
    ensures
        off <= o,
{
    let n = choose|n: nat| #[trigger] nth_off(d, n) == o;
    let m = choose|m: nat| #[trigger] nth_off(d, m) == off;
    if m <= n {
        lemma_off_rises(d, m, n);
    } else {
        assert(nth_off(d, n + 1) == packet_after(d, nth_off(d, n)));
        lemma_off_rises(d, n + 1, m);
    }
}

/// A packet that `opened_ok` takes for a 1-RTT one has a short header.
#[verifier::spinoff_prover]
proof fn lemma_app_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, o: nat, gen: nat, seen: nat, q: SpecPlain)
    requires
        opened_ok(h, cfg, l, a, at, o, gen, seen, q),
        q.kind is OneRtt,
    ensures
        packet_at(ev_data(h[at]), o),
        rfc_header(ev_data(h[at]).skip(o as int), LOCAL_CID_LEN as nat) is Some,
        rfc_header(ev_data(h[at]).skip(o as int), LOCAL_CID_LEN as nat)->0 is Short,
{
    hide(keys_of);
    hide(quic::protect::rfc_open);
}

/// Acts `n`.. of `b` are of a second pass: what they opened of `h[at]` are 1-RTT packets.
pub open spec fn app_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, n: int, at: int) -> bool {
    forall|i: int| n <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: m, off, gen, seen, p } ==> m == at && p.kind is OneRtt && opened_ok(
        h,
        cfg,
        l,
        b.take(i),
        m,
        off,
        gen,
        seen,
        p,
    ))
}

/// It was feared that the second pass breaks the order; it does not. A packet that the first pass dropped, when the acts were `b.take(n)`, had its turn there still (`master::in_order_at`): the second pass opens
/// nothing in front of it, and the clause refuses no lawful drop for it.
#[verifier::spinoff_prover]
pub proof fn lemma_second_pass_breaks_order_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, n: int, k: int, at: int, off: nat)
    requires
        0 <= n <= k <= b.len(),
        ev_data(h[at]).len() <= 65535,
        packet_at(ev_data(h[at]), off),
        // the first pass, to `k`, was in order
        in_order_at(b.take(k), n, at, off),
        app_from(h, cfg, l, b, k, at),
    ensures
        in_order_at(b, n, at, off),
{
    let a = b.take(k);
    assert forall|i: int| 0 <= i < n implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m < at || m == at && o < off) by {
        assert(a[i] == b[i]);
    }
    assert forall|i: int| n <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m > at || m == at && o >= off) by {
        if i < k {
            assert(a[i] == b[i]);
        } else if let Act::Opened { at: m, off: o, gen, seen, p } = b[i] {
            lemma_app_short(h, cfg, l, b.take(i), m, o, gen, seen, p);
            lemma_app_last(ev_data(h[at]), o, off);
        }
    }
}

} // verus!
