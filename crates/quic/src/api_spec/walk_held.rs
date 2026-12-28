//! RFC 9001 §6.1, §6.5: how long the receive keys of the phase before are held. No packet takes them away: a packet opened under the current
//! keys, the first to be, sets the time until which they stay to three probe timeouts after it came (`held_on`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::conn_view::SpecConn;
use super::p4d::*;
use super::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use super::pipe_step::{largest3, opens_1rtt};
use crate::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use crate::cid::LOCAL_CID_LEN;
use crate::datagram::*;
use crate::header::*;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::pipeline::rx_keys;
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::recovery::sat_add;
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;

verus! {

/// A packet opened under the current keys of `k`.
pub open spec fn shown_under(k: SpecKeyPhase) -> bool {
    exists|pn: u64| #[trigger] k.rx.contains((pn, k.gen))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.  An endpoint SHOULD
//# retain old keys for some time after unprotecting a packet sent using
//# the new keys.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
/// From the key phase `a` to `b`, at the time `now`, nothing took the keys before the current ones away. An update leaves the replaced keys
/// held. The time until which they are held stands, or is set now, to at least three times `w` from now, with a packet opened under the
/// current keys.
pub open spec fn held_on(a: SpecKeyPhase, b: SpecKeyPhase, now: u64, w: u64) -> bool {
    &&& b.gen >= a.gen
    &&& forall|z: (u64, nat)| #[trigger] a.rx.contains(z) ==> b.rx.contains(z)
    &&& if b.gen == a.gen { a.prev_rx is Some ==> b.prev_rx is Some } else { b.prev_rx is Some }
    &&& b.gen == a.gen && a.first_rx is Some ==> b.first_rx is Some && b.prev_until == a.prev_until
    &&& b.first_rx is Some && !(b.gen == a.gen && a.first_rx is Some) ==> shown_under(b) && b.prev_until >= pto3_after(now, w)
}

pub proof fn lemma_held_refl(a: SpecKeyPhase, now: u64, w: u64)
    ensures
        held_on(a, a, now, w),
{
}

pub proof fn lemma_held_trans(a: SpecKeyPhase, b: SpecKeyPhase, c: SpecKeyPhase, now: u64, w: u64)
    requires
        held_on(a, b, now, w),
        held_on(b, c, now, w),
    ensures
        held_on(a, c, now, w),
{
    if shown_under(b) && c.gen == b.gen {
        let pn = choose|pn: u64| #[trigger] b.rx.contains((pn, b.gen));
        assert(c.rx.contains((pn, c.gen)));
    }
}

/// Of a longer probe timeout, so of a shorter one.
pub proof fn lemma_held_less(a: SpecKeyPhase, b: SpecKeyPhase, now: u64, w: u64, v: u64)
    requires
        held_on(a, b, now, w),
        v <= w,
    ensures
        held_on(a, b, now, v),
{
}

/// One packet's.
#[verifier::spinoff_prover]
proof fn lemma_next_held(k: SpecKeyPhase, r: Option<(u64, Result<Seq<crate::frame::SpecFrame>, u64>, KeySel)>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        held_on(k, kp_rx_next(k, r, nn, now, pto), now, pto),
{
    let n = kp_rx_next(k, r, nn, now, pto);
    if let Some((pn, res, sel)) = r {
        if !kp_refused(k, sel, pn) {
            assert(n.rx.len() == k.rx.len() + 1);
        }
    }
    if n.rx.len() > k.rx.len() {
        let z = n.rx.last();
        assert(n.rx == k.rx.push(z));
        assert(n.rx[k.rx.len() as int] == z);
        assert forall|y: (u64, nat)| #[trigger] k.rx.contains(y) implies n.rx.contains(y) by {
            let i = choose|i: int| 0 <= i < k.rx.len() && k.rx[i] == y;
            assert(n.rx[i] == y);
        }
        if z.1 == n.gen {
            assert(n.rx.contains((z.0, n.gen)));
        }
    }
}

/// One packet of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_one_held(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    ensures
        rfc_unprotect_kp(b, keys, Some(k), f, largest, nn, now, pto).1 matches Some(n) && held_on(k, n, now, pto),
{
    hide(rfc_open);
    hide(rfc_open_1rtt);
    hide(kp_rx_next);
    hide(held_on);
    lemma_held_refl(k, now, pto);
    if let Some(p) = keys[2] {
        if let Some(SpecHeader::Short { pn_offset, .. }) = rfc_header(b, LOCAL_CID_LEN as nat) {
            lemma_next_held(k, rfc_open_1rtt(b, pn_offset, k, largest[2]), nn, now, pto);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_walk_held(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        open_from_kp(d, off, keys, Some(k), f, largest, nn, now, pto).2 matches Some(n) && held_on(k, n, now, pto),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(held_on);
    hide(rx_over);
    lemma_held_refl(k, now, pto);
    if off < d.len() && !rx_over(Some(k), f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, Some(k), f, largest, nn, now, pto);
        lemma_one_held(b, keys, k, f, largest, nn, now, pto);
        let n = walk_own(d, walk_step(b, u.0)).1;
        if n > 0 && off + n <= d.len() {
            lemma_walk_held(d, off + n, keys, u.1->Some_0, u.2, largest, nn, now, pto);
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            lemma_held_trans(k, u.1->Some_0, r.2->Some_0, now, pto);
        }
    }
}

/// What the datagram `d` does to the key phase of the connection `c`, whose probe timeout is `c.v_pto_spec()`.
pub proof fn lemma_rx_held(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, nn: SpecKeyPair, d: Seq<u8>, now: u64)
    ensures
        rx_of_kp(c, keys, Some(k), f, nn, d, now).1 matches Some(n) && held_on(k, n, now, c.v_pto_spec()),
{
    hide(open_from_kp);
    hide(rfc_unprotect_kp);
    hide(held_on);
    let (ks, lg, pto) = (rx_keys(keys, opens_1rtt(c)), largest3(c), c.v_pto_spec());
    lemma_held_refl(k, now, pto);
    lemma_walk_held(d, 0, ks, k, f, lg, nn, now, pto);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO period MUST be at least kGranularity to avoid the timer
//# expiring immediately.
/// A connection's probe timeout is no less than the timer's granularity.
pub proof fn lemma_pto_floor(c: SpecConn)
    requires
        crate::api::conn::conn_inv(c),
    ensures
        c.v_pto_spec() >= crate::api::recovery::K_GRANULARITY_US,
{
    super::conn_vocab::unfold::lemma_unfold_v_pto_spec(c);
    let ps = c.paths.paths;
    ps.lemma_wf();
    let ids = super::evict::slots(ps.ids());
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == ps.active_spec();
    crate::conn::lemma_pto_max_ge(c.rs->0, ids, c.v_peer_mad_spec(), i);
}

} // verus!
