//! Where the packets that the walk over a datagram opens lie in it (RFC 9000 §12.2): each at an offset of its own, in the datagram's order, a 1-RTT
//! packet last; and every packet of the datagram that opens lies at one of those offsets, but the first that is a connection error itself, which ends the
//! walk, those behind it, which a further pass opens (`passes`), and those after the integrity limit was passed (RFC 9001 §6.6). `opened::walk_whole` says that none is left out; this says which one it is.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::opened::*;
use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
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

/// Packet `i` of `ps` lies at `offs[i]` of `d`, from `from` on and in this order; only the last may be a 1-RTT packet.
#[verifier::opaque]
pub open spec fn placed(d: Seq<u8>, from: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    offs: Seq<nat>) -> bool {
    &&& offs.len() == ps.len()
    &&& forall|i: int, j: int| 0 <= i < j < offs.len() ==> #[trigger] offs[i] < #[trigger] offs[j]
    &&& forall|i: int| 0 <= i < offs.len() ==> from <= #[trigger] offs[i]
    &&& forall|i: int| 0 <= i < ps.len() ==> opened_at(d, offs[i], keys, kp, largest, #[trigger] ps[i])
    &&& forall|i: int| 0 <= i < ps.len() - 1 ==> !((#[trigger] ps[i]).kind is OneRtt)
}

/// The packet in error `e` lies at `stop`, behind all of `offs`; without one, `stop` is the datagram's end or past it.
#[verifier::opaque]
pub open spec fn stops_at(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, offs: Seq<nat>, e: Option<(u64, SpecPlain)>,
    stop: nat) -> bool {
    &&& forall|i: int| 0 <= i < offs.len() ==> #[trigger] offs[i] < d.len() && offs[i] < stop
    &&& match e {
        Some((c, h)) => refused_at(d, stop, keys, kp, largest, c, h),
        None => stop >= d.len(),
    }
}

/// Each packet from `from` on that opens lies at one of `offs`, or it is to another connection ID than the first of `d`, or it is the one in error at `stop` (`bad`) or behind it.
#[verifier::opaque]
pub open spec fn none_missed(d: Seq<u8>, from: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, offs: Seq<nat>, bad: bool, stop: nat) -> bool {
    forall|off: nat, k: PacketKind| from <= off && #[trigger] opens_at(d, off, keys, kp, largest, k) ==> offs.contains(off) || passed_by(d, off) || bad && stop <= off
}

/// All three, of a walk over the whole of `d` whose packets are `ps` and error `e`.
#[verifier::opaque]
pub open spec fn walk_placed(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, over: bool, offs: Seq<nat>, stop: nat) -> bool {
    &&& placed(d, 0, keys, kp, largest, ps, offs)
    &&& stops_at(d, keys, kp, largest, offs, e, stop)
    &&& over || none_missed(d, 0, keys, kp, largest, offs, e is Some, stop)
}

/// A 1-RTT packet is the rest of its datagram: its header has no Length field (RFC 9000 §17.3.1).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_short_last(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), n)) ==> (p.kind is OneRtt ==> n == b.len()),
{
    hide(rfc_open_1rtt);
    hide(rfc_open);
}

/// One packet more in front.
proof fn lemma_placed_more(d: Seq<u8>, off: nat, next: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, p: SpecPlain,
    ps: Seq<SpecPlain>, offs: Seq<nat>)
    requires
        placed(d, next, keys, kp, largest, ps, offs),
        off < next,
        opened_at(d, off, keys, kp, largest, p),
        p.kind is OneRtt ==> ps.len() == 0,
    ensures
        placed(d, off, keys, kp, largest, seq![p] + ps, seq![off] + offs),
{
    hide(opened_at);
    reveal(placed);
    let (qs, os) = (seq![p] + ps, seq![off] + offs);
    assert forall|i: int, j: int| 0 <= i < j < os.len() implies #[trigger] os[i] < #[trigger] os[j] by {
        assert(os[j] == offs[j - 1]);
        if i > 0 {
            assert(os[i] == offs[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < os.len() implies off <= #[trigger] os[i] by {
        if i > 0 {
            assert(os[i] == offs[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < qs.len() implies opened_at(d, os[i], keys, kp, largest, #[trigger] qs[i]) by {
        if i > 0 {
            assert(qs[i] == ps[i - 1] && os[i] == offs[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < qs.len() - 1 implies !((#[trigger] qs[i]).kind is OneRtt) by {
        if i > 0 {
            assert(qs[i] == ps[i - 1]);
        }
    }
}

proof fn lemma_placed_from(d: Seq<u8>, off: nat, next: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>,
    ps: Seq<SpecPlain>, offs: Seq<nat>)
    requires
        placed(d, next, keys, kp, largest, ps, offs),
        off <= next,
    ensures
        placed(d, off, keys, kp, largest, ps, offs),
{
    hide(opened_at);
    reveal(placed);
}

proof fn lemma_placed_none(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>)
    ensures
        placed(d, off, keys, kp, largest, Seq::empty(), Seq::empty()),
{
    reveal(placed);
}

/// What the walk's own step at `off` says of the packet there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_here(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        off < d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& u.0 matches Err((c, h)) ==> refused_at(d, off, keys, kp, largest, c, h)
            &&& ({
                let n = walk_step(d.skip(off as int), u.0).1;
                n > 0 && off + n == packet_after(d, off) && off + n <= d.len() && (off + n < d.len() ==> u.1 == kp && packet_at(d, off + n))
            })
            &&& u.0 matches Ok((Some(p), n)) ==> opened_at(d, off, keys, kp, largest, p) && (p.kind is OneRtt ==> off + n == d.len())
            &&& u.0 matches Ok((Some(p), _)) ==> passed_by(d, off) == !first_id(d, p.dcid)
            &&& u.0 matches Err((_, h)) ==> passed_by(d, off) == !first_id(d, h.dcid)
            &&& u.0 matches Ok((None, _)) ==> forall|k: PacketKind| !#[trigger] opens_at(d, off, keys, kp, largest, k)
        }),
{
    hide(rfc_unprotect_kp);
    hide(opened_at);
    hide(refused_at);
    hide(opens_at);
    let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
    lemma_unprotect_is(d, off, keys, kp, f, largest, nn, now, pto);
    lemma_short_last(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
    lemma_after_bounds(d, off);
    lemma_opened_here(d, off, keys, kp, f, largest, nn, now, pto);
    match u.0 {
        Ok((Some(p), _)) => lemma_passed(d, off, keys, kp, largest, 0, p),
        Err((c, h)) => lemma_passed(d, off, keys, kp, largest, c, h),
        _ => {},
    }
    if u.0 matches Ok((None, _)) {
        assert forall|k: PacketKind| !#[trigger] opens_at(d, off, keys, kp, largest, k) by {
            if opens_at(d, off, keys, kp, largest, k) {
                lemma_step_opens(d, off, keys, kp, f, largest, nn, now, pto, k);
            }
        }
    }
}

/// The packet the step at `off` hands over is the one there.
#[verifier::spinoff_prover]
proof fn lemma_opened_here(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), _)) ==> opened_at(d, off, keys, kp, largest, p),
{
    hide(rfc_open);
    hide(kp_rx_next);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
}

/// The walk from `off` on.
#[verifier::spinoff_prover]
proof fn lemma_placed_walk(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64) -> (r: (Seq<nat>, nat))
    requires
        off <= d.len(),
        off < d.len() ==> packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let w = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            &&& placed(d, off, keys, kp, largest, w.0, r.0)
            &&& stops_at(d, keys, kp, largest, r.0, w.1, r.1)
            &&& off <= r.1
            &&& w.4 == if w.1 is Some {
                packet_after(d, r.1)
            } else {
                d.len()
            }
            &&& w.4 < d.len() ==> packet_at(d, w.4) && w.2 == kp
            &&& rx_over(w.2, w.3) || none_missed(d, off, keys, kp, largest, r.0, w.1 is Some, r.1)
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opened_at);
    hide(refused_at);
    hide(opens_at);
    hide(rx_over);
    let w = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
    lemma_placed_none(d, off, keys, kp, largest);
    if off >= d.len() || rx_over(kp, f) {
        reveal(stops_at);
        assert(off >= d.len() ==> none_missed(d, off, keys, kp, largest, Seq::empty(), false, d.len())) by {
            reveal(none_missed);
            reveal(opens_at);
        }
        return (Seq::empty(), d.len());
    }
    lemma_here(d, off, keys, kp, f, largest, nn, now, pto);
    let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
    let (p, n, x) = walk_own(d, walk_step(d.skip(off as int), u.0));
    let next = (off + n) as nat;
    if x is Some {
        lemma_placed_none(d, off, keys, kp, largest);
        assert(stops_at(d, keys, kp, largest, Seq::empty(), w.1, off)) by {
            reveal(stops_at);
        }
        assert(none_missed(d, off, keys, kp, largest, Seq::empty(), true, off)) by {
            reveal(none_missed);
        }
        return (Seq::empty(), off);
    }
    let r = if next < d.len() {
        lemma_placed_walk(d, next, keys, kp, u.2, largest, nn, now, pto)
    } else {
        lemma_placed_none(d, next, keys, kp, largest);
        reveal(stops_at);
        assert(none_missed(d, next, keys, kp, largest, Seq::empty(), false, d.len())) by {
            reveal(none_missed);
            reveal(opens_at);
        }
        (Seq::empty(), d.len())
    };
    let v = open_from_kp(d, next, keys, u.1, u.2, largest, nn, now, pto);
    let offs = match p {
        Some(q) => {
            lemma_placed_more(d, off, next, keys, kp, largest, q, v.0, r.0);
            seq![off] + r.0
        },
        None => {
            lemma_placed_from(d, off, next, keys, kp, largest, v.0, r.0);
            r.0
        },
    };
    let stop = r.1;
    assert(stops_at(d, keys, kp, largest, offs, w.1, stop)) by {
        reveal(stops_at);
        assert(forall|i: int| 0 <= i < r.0.len() ==> next <= #[trigger] r.0[i]) by {
            reveal(placed);
        }
        assert forall|i: int| 0 <= i < offs.len() implies #[trigger] offs[i] < d.len() && offs[i] < stop by {
            if p is Some && i > 0 {
                assert(offs[i] == r.0[i - 1]);
            }
        }
    }
    if !rx_over(w.2, w.3) {
        lemma_missed_more(d, off, next, keys, kp, largest, r.0, offs, w.1 is Some, stop);
    }
    (offs, stop)
}

/// The list with `off` in front, or the list alone, has what the list has.
proof fn lemma_has_too(offs: Seq<nat>, os: Seq<nat>, off: nat, at: nat)
    requires
        offs.contains(at),
        os == offs || os == seq![off] + offs,
    ensures
        os.contains(at),
{
    let i = choose|i: int| 0 <= i < offs.len() && offs[i] == at;
    if os != offs {
        assert(os[i + 1] == at);
    }
}

/// Of a packet behind the one at `off`: the list from `next` on has it.
proof fn lemma_missed_behind(d: Seq<u8>, off: nat, next: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, offs: Seq<nat>,
    bad: bool, stop: nat, at: nat, k: PacketKind)
    requires
        none_missed(d, next, keys, kp, largest, offs, bad, stop),
        packet_at(d, off),
        next == packet_after(d, off),
        off < at,
        opens_at(d, at, keys, kp, largest, k),
        packet_at(d, at),
    ensures
        offs.contains(at) || passed_by(d, at) || bad && stop <= at,
{
    hide(opens_at);
    lemma_next_at(d, off, at);
    reveal(none_missed);
}

/// Nothing lies between a packet and the next.
proof fn lemma_missed_more(d: Seq<u8>, off: nat, next: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, offs: Seq<nat>,
    os: Seq<nat>, bad: bool, stop: nat)
    requires
        none_missed(d, next, keys, kp, largest, offs, bad, stop),
        packet_at(d, off),
        next == packet_after(d, off),
        os == offs && ((forall|k: PacketKind| !#[trigger] opens_at(d, off, keys, kp, largest, k)) || passed_by(d, off))
            || os == seq![off] + offs,
    ensures
        none_missed(d, off, keys, kp, largest, os, bad, stop),
{
    hide(opens_at);
    assert forall|at: nat, k: PacketKind| off <= at && #[trigger] opens_at(d, at, keys, kp, largest, k) implies os.contains(at) || passed_by(d, at) || bad && stop <= at by {
        if at == off {
            if os != offs {
                assert(os[0] == off);
            }
        } else {
            lemma_opens_is_packet(d, at, keys, kp, largest, k);
            lemma_missed_behind(d, off, next, keys, kp, largest, offs, bad, stop, at, k);
            if offs.contains(at) {
                lemma_has_too(offs, os, off, at);
            }
        }
    }
    reveal(none_missed);
}

/// What opens is one of the datagram's packets.
pub(super) proof fn lemma_opens_is_packet(d: Seq<u8>, at: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, k: PacketKind)
    requires
        opens_at(d, at, keys, kp, largest, k),
    ensures
        packet_at(d, at),
{
}

/// The walk over a whole datagram: where its packets lie, where the one lies whose error ended it, and that it missed none in front of that one. Behind it the
/// next packet begins, where a further pass opens it, with the key phase as it was.
pub proof fn lemma_walk_placed(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64) -> (r: (Seq<nat>, nat))
    requires
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let w = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto);
            walk_placed(d, keys, kp, largest, w.0.packets, w.0.error, rx_over(w.1, w.2), r.0, r.1)
                && w.0.end == if w.0.error is Some { packet_after(d, r.1) } else { d.len() }
                && (w.0.end < d.len() ==> packet_at(d, w.0.end) && w.1 == kp)
        }),
{
    if 0 < d.len() {
        assert(nth_off(d, 0) == 0);
    }
    let r = lemma_placed_walk(d, 0, keys, kp, f, largest, nn, now, pto);
    reveal(walk_placed);
    r
}

/// Behind the last packet of a datagram there is none.
pub proof fn lemma_none_behind(d: Seq<u8>, off: nat, x: nat)
    requires
        packet_at(d, off),
        packet_at(d, x),
        packet_after(d, off) >= d.len(),
    ensures
        x <= off,
{
    let i = choose|n: nat| #[trigger] nth_off(d, n) == off;
    let j = choose|n: nat| #[trigger] nth_off(d, n) == x;
    if i < j {
        lemma_end_stays(d, i, j);
    } else {
        lemma_offs_rise(d, j, i);
    }
}

proof fn lemma_offs_rise(d: Seq<u8>, i: nat, j: nat)
    requires
        i <= j,
    ensures
        nth_off(d, i) <= nth_off(d, j),
        nth_off(d, j) <= d.len(),
    decreases j,
{
    if j > 0 {
        let y = (j - 1) as nat;
        lemma_offs_rise(d, if i < j { i } else { y }, y);
        lemma_after_bounds(d, nth_off(d, y));
    }
}

proof fn lemma_end_stays(d: Seq<u8>, i: nat, j: nat)
    requires
        i < j,
        packet_after(d, nth_off(d, i)) >= d.len(),
    ensures
        nth_off(d, j) >= d.len(),
    decreases j,
{
    let y = (j - 1) as nat;
    if i < y {
        lemma_end_stays(d, i, y);
        lemma_header_bounds(d.skip(nth_off(d, y) as int));
    }
}

/// A 1-RTT packet is such a last one.
#[verifier::spinoff_prover]
pub proof fn lemma_short_ends(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, c: u64, h: SpecPlain, x: nat)
    requires
        refused_at(d, off, keys, kp, largest, c, h),
        h.kind is OneRtt,
        packet_at(d, x),
    ensures
        x <= off,
{
    hide(rfc_open);
    hide(keys_at);
    hide(nth_off);
    lemma_none_behind(d, off, x);
}

} // verus!
