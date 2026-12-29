//! RFC 9001 §6.4 over one datagram: a datagram holds at most one 1-RTT packet, for a short header has no Length
//! (`lemma_short_once`). So the keys the walk opens it with have one number (`short_gen`); a packet opened with newer keys
//! before it is numbered above it (`lemma_walk_rises`); and once opened, it is in the key phase's record (`lemma_walk_rx`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::opened::*;
use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use crate::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::conn::space_idx;
use crate::datagram::*;
use crate::header::*;
use crate::payload::PacketKind;
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a length, so it can only
//# be the last packet included in a UDP datagram.
/// The packet at `off` of `d` has a short header, a 1-RTT packet's.
pub open spec fn short_at(d: Seq<u8>, off: nat) -> bool {
    packet_at(d, off) && rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { .. })
}

/// The number of the keys that `d`'s 1-RTT packet is opened with in the key phase `k`.
pub open spec fn short_gen(k: SpecKeyPhase, d: Seq<u8>, lg: Option<u64>) -> nat {
    gen_sel(k.gen, sel_at(k, d, choose|off: nat| short_at(d, off), lg))
}

/// `pn` is below each number opened with keys newer than those of `g`.
pub open spec fn rx_below(rx: Seq<(u64, nat)>, g: nat, pn: u64) -> bool {
    forall|i: int| 0 <= i < rx.len() && (#[trigger] rx[i]).1 > g ==> pn < rx[i].0
}

/// No packet begins after a short header's.
proof fn lemma_short_last(d: Seq<u8>, i: nat, j: nat)
    requires
        i < j,
        short_at(d, nth_off(d, i)),
    ensures
        nth_off(d, j) == d.len(),
    decreases j,
{
    let m = (j - 1) as nat;
    let off = nth_off(d, m);
    if m > i {
        lemma_short_last(d, i, m);
        lemma_header_bounds(d.skip(off as int));
    }
    assert(nth_off(d, j) == packet_after(d, off));
}

/// No packet lies behind one with a short header.
pub proof fn lemma_short_is_last(d: Seq<u8>, a: nat, x: nat)
    requires
        short_at(d, a),
        packet_at(d, x),
    ensures
        x <= a,
{
    lemma_header_bounds(d.skip(a as int));
    crate::api_spec::walk_order::lemma_none_behind(d, a, x);
}

/// A datagram has one packet with a short header, or none.
pub proof fn lemma_short_once(d: Seq<u8>, a: nat, b: nat)
    requires
        short_at(d, a),
        short_at(d, b),
    ensures
        a == b,
{
    let i = choose|n: nat| #[trigger] nth_off(d, n) == a;
    let j = choose|n: nat| #[trigger] nth_off(d, n) == b;
    if i < j {
        lemma_short_last(d, i, j);
    }
    if j < i {
        lemma_short_last(d, j, i);
    }
}

/// A packet that opens, or is refused, as a 1-RTT packet has a short header, and the number `kp_pn` reads.
#[verifier::spinoff_prover]
proof fn lemma_one_rtt_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, lg: Option<u64>)
    requires
        packet_at(d, off),
    ensures
        ({
            let r = unprotected_at(d, off, PacketKind::OneRtt, keys_at(keys, Some(k), d, off, PacketKind::OneRtt, lg), lg);
            let n = kp_pn(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, k.cur.rx.hp, lg);
            &&& r matches Ok((Some(p), _)) ==> short_at(d, off) && p.pn == n
            &&& r matches Err((_, h)) ==> short_at(d, off) && h.pn == n
        }),
{
    hide(rfc_open);
    hide(kp_pn);
    hide(kp_bit);
    hide(packet_at);
    let b = d.skip(off as int);
    let o = 1 + LOCAL_CID_LEN as nat;
    lemma_header_bounds(b);
    lemma_open_pn(b, PacketKind::OneRtt, o, sel_keys(k, sel_at(k, d, off, lg)), lg);
}

/// A packet that opens as a 1-RTT one has a short header, whatever the key phase.
#[verifier::spinoff_prover]
pub proof fn lemma_opened_short(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, p: SpecPlain)
    requires
        p.kind is OneRtt,
        opened_at(d, off, keys, kp, largest, p),
    ensures
        short_at(d, off),
{
    hide(packet_at);
    hide(sel_at);
    hide(kp_pn);
    hide(kp_bit);
    lemma_header_bounds(d.skip(off as int));
}

/// The same of one refused.
pub proof fn lemma_refused_short(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, c: u64, h: SpecPlain)
    requires
        h.kind is OneRtt,
        refused_at(d, off, keys, kp, largest, c, h),
    ensures
        short_at(d, off),
{
    hide(packet_at);
    hide(sel_at);
    hide(kp_pn);
    hide(kp_bit);
    lemma_header_bounds(d.skip(off as int));
}

/// Of the packets opened before, those opened with newer keys than `sel` names are numbered above `pn`.
proof fn lemma_sel_below(k: SpecKeyPhase, bit: bool, pn: u64)
    requires
        kp_inv(k),
    ensures
        rx_below(k.rx, gen_sel(k.gen, key_sel(k, bit, pn)), pn),
{
    reveal(kp_history);
}

/// The 1-RTT packet handed over, and the one refused, at one offset.
proof fn lemma_rises_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>, c: u64, p: SpecPlain)
    requires
        kp_inv(k),
        p.kind is OneRtt,
        opened_at(d, off, keys, Some(k), largest, p) || refused_at(d, off, keys, Some(k), largest, c, p),
    ensures
        rx_below(k.rx, short_gen(k, d, largest[2]), p.pn),
        short_at(d, off),
{
    hide(unprotected_at);
    hide(kp_pn);
    hide(kp_bit);
    hide(key_sel);
    hide(kp_inv);
    let lg = largest[2];
    let (b, o, hp) = (d.skip(off as int), 1 + LOCAL_CID_LEN as nat, k.cur.rx.hp);
    lemma_one_rtt_at(d, off, keys, k, lg);
    lemma_short_once(d, off, choose|x: nat| short_at(d, x));
    lemma_sel_below(k, kp_bit(b, o, hp), kp_pn(b, o, hp, lg));
}

/// Where a 1-RTT packet opened or was refused, the keys tried have the datagram's number.
pub proof fn lemma_short_gen(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>, c: u64, p: SpecPlain)
    requires
        p.kind is OneRtt,
        opened_at(d, off, keys, Some(k), largest, p) || refused_at(d, off, keys, Some(k), largest, c, p),
    ensures
        gen_sel(k.gen, sel_at(k, d, off, largest[2])) == short_gen(k, d, largest[2]),
{
    hide(unprotected_at);
    hide(sel_at);
    lemma_one_rtt_at(d, off, keys, k, largest[2]);
    lemma_short_once(d, off, choose|x: nat| short_at(d, x));
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// `d`'s 1-RTT packet, handed over or refused, is numbered below each packet opened before it with newer keys.
pub proof fn lemma_walk_rises(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>)
    requires
        kp_inv(k),
        walk_ok(d, keys, Some(k), largest, ps, e),
    ensures
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> rx_below(k.rx, short_gen(k, d, largest[2]), ps[i].pn),
        e matches Some((_, h)) ==> h.kind is OneRtt ==> rx_below(k.rx, short_gen(k, d, largest[2]), h.pn),
{
    hide(opened_at);
    hide(refused_at);
    hide(kp_inv);
    hide(rx_below);
    hide(short_gen);
    reveal(walk_ok);
    assert forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt implies rx_below(k.rx, short_gen(k, d, largest[2]), ps[i].pn) by {
        assert(opened_in(d, keys, Some(k), largest, ps[i]));
        let off = choose|off: nat| opened_at(d, off, keys, Some(k), largest, ps[i]);
        lemma_rises_at(d, off, keys, k, largest, 0, ps[i]);
    }
    if let Some((c, h)) = e {
        if h.kind is OneRtt {
            let off = choose|off: nat| refused_at(d, off, keys, Some(k), largest, c, h);
            lemma_rises_at(d, off, keys, k, largest, c, h);
        }
    }
}

/// The walk's 1-RTT packets are in the key phase's record after it, with the number of their keys.
#[verifier::opaque]
pub open spec fn rx_has(kp: Option<SpecKeyPhase>, g: nat, ps: Seq<SpecPlain>) -> bool {
    kp matches Some(k) && forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> k.rx.contains((ps[i].pn, g))
}

/// One packet's step: a 1-RTT packet handed over is recorded and ends the datagram; any other leaves the key phase.
#[verifier::spinoff_prover]
proof fn lemma_step_rx(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, Some(k), f, largest, nn, now, pto);
            &&& u.1 is Some
            &&& u.0 matches Ok((Some(p), n)) ==> p.kind is OneRtt ==> off + n >= d.len() && u.1->Some_0.rx.contains(
                (p.pn, short_gen(k, d, largest[2])),
            )
            &&& u.0 matches Ok((_, n)) ==> n > 0 && off + n < d.len() ==> u.1 == Some(k)
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(key_sel);
    hide(packet_at);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, Some(k), f, largest, nn, now, pto);
    lemma_header_bounds(b);
    if let Ok((Some(p), n)) = u.0 {
        if p.kind is OneRtt {
            assert(short_at(d, off));
            lemma_short_once(d, off, choose|x: nat| short_at(d, x));
            let r = u.1->Some_0.rx;
            assert(r[r.len() - 1] == (p.pn, short_gen(k, d, largest[2])));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_walk_rx_from(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() ==> packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = open_from_kp(d, off, keys, Some(k), f, largest, nn, now, pto);
            rx_has(r.2, short_gen(k, d, largest[2]), r.0)
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(short_gen);
    hide(packet_at);
    reveal(rx_has);
    let r0 = open_from_kp(d, off, keys, Some(k), f, largest, nn, now, pto);
    let g = short_gen(k, d, largest[2]);
    if off < d.len() && !rx_over(Some(k), f) {
        lemma_step_rx(d, off, keys, k, f, largest, nn, now, pto);
        lemma_unprotect_at(d, off, keys, Some(k), f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, Some(k), f, largest, nn, now, pto);
        let (p, n, e) = walk_own(d, walk_step(d.skip(off as int), u.0));
        if n > 0 && off + n <= d.len() && e is None {
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if off + n < d.len() {
                lemma_walk_rx_from(d, off + n, keys, k, u.2, largest, nn, now, pto);
            } else {
                assert(r.0.len() == 0 && r.2 == u.1);
            }
            assert forall|i: int| 0 <= i < r0.0.len() && (#[trigger] r0.0[i]).kind is OneRtt implies r0.2->Some_0.rx.contains(
                (r0.0[i].pn, g),
            ) by {
                if p is Some {
                    assert(r0.0 == seq![p->Some_0] + r.0);
                    if i > 0 {
                        assert(r0.0[i] == r.0[i - 1]);
                    }
                }
            }
        }
    }
}

/// `d`'s 1-RTT packet, handed over, is in the key phase's record after it, with the number of its keys.
pub proof fn lemma_walk_rx(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    requires
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = rfc_open_datagram_kp(d, keys, Some(k), f, largest, nn, now, pto);
            rx_has(r.1, short_gen(k, d, largest[2]), r.0.packets)
        }),
{
    hide(rfc_unprotect_kp);
    if d.len() <= MAX_UDP_PAYLOAD {
        if 0 < d.len() {
            assert(nth_off(d, 0) == 0);
        }
        lemma_walk_rx_from(d, 0, keys, k, f, largest, nn, now, pto);
    } else {
        reveal(rx_has);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a length, so it can only
//# be the last packet included in a UDP datagram.
/// Only the last of `ps` may be a 1-RTT packet.
pub open spec fn short_ends(ps: Seq<SpecPlain>) -> bool {
    forall|i: int| 0 <= i < ps.len() - 1 ==> !((#[trigger] ps[i]).kind is OneRtt)
}

/// A 1-RTT packet handed over reaches the datagram's end.
#[verifier::spinoff_prover]
proof fn lemma_step_ends(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    requires
        b.len() <= MAX_UDP_PAYLOAD,
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), n)) ==> p.kind is OneRtt ==> n >= b.len(),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(key_sel);
    lemma_header_bounds(b);
}

proof fn lemma_walk_ends_from(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        short_ends(open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).0),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    let r0 = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
    if off < d.len() && !rx_over(kp, f) {
        lemma_step_ends(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let (p, n, e) = walk_own(d, walk_step(d.skip(off as int), u.0));
        if n > 0 && off + n <= d.len() && e is None {
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            lemma_walk_ends_from(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if p is Some {
                assert(r0.0 == seq![p->Some_0] + r.0);
                assert forall|i: int| 0 <= i < r0.0.len() - 1 implies !((#[trigger] r0.0[i]).kind is OneRtt) by {
                    if i > 0 {
                        assert(r0.0[i] == r.0[i - 1]);
                    }
                }
            }
        }
    }
}

/// Of the packets a datagram's walk hands over, only the last may be a 1-RTT packet.
pub proof fn lemma_walk_ends(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    ensures
        short_ends(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_walk_ends_from(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

} // verus!
