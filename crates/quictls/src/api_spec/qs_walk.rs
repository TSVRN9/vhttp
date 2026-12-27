//! What one datagram does to the key phase (RFC 9001 §6.2, §6.3). Its walk (`open_from_kp`) leaves the phase as it was, but for the
//! packet numbers it notes, or turns it by one, for a 1-RTT packet that opens under the next keys, whether the connection then takes
//! that packet or not (`walked`); and no packet opens under keys newer than those the walk leaves (`opened_by`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::walk_own::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::gen_sel;
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::header::*;
use quic::payload::PacketKind;
use quic::protect::*;

verus! {

/// The key phase `b` is `a` but for what it noted of the packets received.
pub open spec fn kp_same(a: SpecKeyPhase, b: SpecKeyPhase) -> bool {
    b.gen == a.gen && b.first_tx == a.first_tx && b.unacked_update == a.unacked_update
}

/// The client's update took `a` to `b`: the last one had been acknowledged, this one is not yet, and nothing was sent since.
pub open spec fn kp_turned(a: SpecKeyPhase, b: SpecKeyPhase) -> bool {
    b.gen == a.gen + 1 && b.first_tx is None && a.unacked_update is None && b.unacked_update is Some
}

/// The 1-RTT packet at `off` of `d` is one of the phase after `k`: its keys open it.
pub open spec fn turns(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>) -> bool {
    let lg = largest[space_idx(PacketKind::OneRtt)];
    &&& packet_at(d, off)
    &&& keys[space_idx(PacketKind::OneRtt)] is Some
    &&& sel_at(k, d, off, lg) is Next
    &&& unprotected_at(d, off, PacketKind::OneRtt, keys_at(keys, Some(k), d, off, PacketKind::OneRtt, lg), lg) matches Ok((p, _)) ==> p is Some
}

/// The packet at `off` of `d` is the last of the record `y`, which is `x`'s but for it.
pub open spec fn notes_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>, y: Seq<(u64, nat)>) -> bool {
    let lg = largest[space_idx(PacketKind::OneRtt)];
    &&& packet_at(d, off)
    &&& keys[space_idx(PacketKind::OneRtt)] is Some
    &&& y.len() > 0 && y == k.rx.push(y.last())
    &&& y.last().1 == gen_sel(k.gen, sel_at(k, d, off, lg))
    &&& super::qs_taken::numbered(unprotected_at(d, off, PacketKind::OneRtt, keys_at(keys, Some(k), d, off, PacketKind::OneRtt, lg), lg), y.last().0)
}

/// What the walk of `d` noted.
pub open spec fn noted(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, largest: Seq<Option<u64>>, y: Seq<(u64, nat)>) -> bool {
    y == k.rx || exists|off: nat| #[trigger] notes_at(d, off, keys, k, largest, y)
}

/// The datagram `d` took the key phase from `kp` to `kp2`.
#[verifier::opaque]
pub open spec fn walked(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, kp2: Option<SpecKeyPhase>) -> bool {
    match (kp, kp2) {
        (None, None) => true,
        (Some(a), Some(b)) => (kp_same(a, b) || kp_turned(a, b) && exists|off: nat| #[trigger] turns(d, off, keys, a, largest)) && noted(d, keys, a, largest,
            b.rx),
        _ => false,
    }
}

/// The generation `sel` names from `g`, if there is one, is at most `top`.
pub open spec fn gen_upto(g: nat, sel: KeySel, top: nat) -> bool {
    sel is Prev && g == 0 || gen_sel(g, sel) <= top
}

/// `p` is the packet at `off` of `d`, opened under keys that are not newer than those of `kp2`.
pub open spec fn opened_under(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>,
    kp2: Option<SpecKeyPhase>, p: SpecPlain) -> bool {
    &&& opened_at(d, off, keys, kp, largest, p)
    &&& p.kind is OneRtt ==> (kp matches Some(a) ==> kp2 matches Some(b) && gen_upto(a.gen, sel_at(a, d, off, largest[space_idx(PacketKind::OneRtt)]), b.gen))
}

pub open spec fn opened_to(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, kp2: Option<SpecKeyPhase>,
    p: SpecPlain) -> bool {
    exists|off: nat| opened_under(d, off, keys, kp, largest, kp2, p)
}

#[verifier::opaque]
pub open spec fn opened_by(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>,
    kp2: Option<SpecKeyPhase>, ps: Seq<SpecPlain>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> opened_to(d, keys, kp, largest, kp2, #[trigger] ps[i])
}

/// One packet.
#[verifier::spinoff_prover]
proof fn lemma_one_walked(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& walked(d, keys, kp, largest, u.1)
            &&& u.0 matches Ok((Some(p), n)) ==> opened_under(d, off, keys, kp, largest, u.1, p) && (p.kind is OneRtt ==> off + n >= d.len())
            &&& ({
                let n = walk_step(d.skip(off as int), u.0).1;
                n > 0 && off + n < d.len() ==> u.1 == kp && packet_at(d, off + n)
            })
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
    reveal(walked);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
    lemma_header_bounds(b);
    let j = choose|n: nat| #[trigger] nth_off(d, n) == off;
    let n = walk_step(b, u.0).1;
    if n > 0 && off + n < d.len() {
        reveal_with_fuel(nth_off, 2);
        assert(nth_off(d, j + 1) == packet_after(d, off));
        assert(rfc_header(b, LOCAL_CID_LEN as nat) is Some);
    }
    if let (Some(x), Some(y)) = (kp, u.1) {
        if !kp_same(x, y) {
            assert(kp_turned(x, y));
            assert(turns(d, off, keys, x, largest));
        }
        assert(noted(d, keys, x, largest, y.rx)) by {
            if y.rx != x.rx {
                assert(x.rx.push(y.rx.last()) =~= y.rx);
                assert(notes_at(d, off, keys, x, largest, y.rx));
            }
        }
    }
    assert(walked(d, keys, kp, largest, u.1));
    if let Ok((Some(p), n)) = u.0 {
        assert(opened_at(d, off, keys, kp, largest, p));
        assert(p.kind is OneRtt ==> off + n >= d.len());
        assert(opened_under(d, off, keys, kp, largest, u.1, p));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_walked_from(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() ==> packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            walked(d, keys, kp, largest, r.2) && opened_by(d, keys, kp, largest, r.2, r.0)
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opened_at);
    hide(packet_at);
    reveal(opened_by);
    let r0 = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
    assert(walked(d, keys, kp, largest, kp)) by {
        reveal(walked);
    }
    if off < d.len() && !rx_over(kp, f) {
        lemma_one_walked(d, off, keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let (p, n, _) = walk_own(d, walk_step(d.skip(off as int), u.0));
        if n > 0 && off + n <= d.len() {
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if off + n < d.len() {
                lemma_walked_from(d, off + n, keys, kp, u.2, largest, nn, now, pto);
            } else {
                assert(r.0.len() == 0 && r.2 == u.1);
            }
            assert forall|i: int| 0 <= i < r0.0.len() implies opened_to(d, keys, kp, largest, r0.2, #[trigger] r0.0[i]) by {
                if p is Some {
                    assert(r0.0 == seq![p->Some_0] + r.0);
                    if i > 0 {
                        assert(r0.0[i] == r.0[i - 1]);
                    } else {
                        assert(opened_under(d, off, keys, kp, largest, r0.2, r0.0[0]));
                    }
                }
            }
        }
    }
}

/// The walk of a datagram.
pub proof fn lemma_walked(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    requires
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto);
            walked(d, keys, kp, largest, r.1) && opened_by(d, keys, kp, largest, r.1, r.0.packets)
        }),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        if 0 < d.len() {
            assert(nth_off(d, 0) == 0);
        }
        lemma_walked_from(d, 0, keys, kp, f, largest, nn, now, pto);
    } else {
        reveal(walked);
        reveal(opened_by);
    }
}

} // verus!
