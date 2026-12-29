//! RFC 9000 §12.2: the receiver of coalesced packets processes each one individually. The walk over a datagram stops at the first
//! packet in error (`open_from_kp`), which `on_datagram` judges behind the packets in front of it. If that packet did not end the connection
//! (the gate dropped it, `refusals::dropped_for`), the packets behind it are processed too: one further pass each (`pass_at`), packet or error, until the
//! datagram ends, the connection does, or the integrity limit is passed (RFC 9001 §6.6). Each pass reads what the first read: the datagram, the
//! keys, the largest packet numbers, the probe timeout, the first packet's connection ID (`PassCx`). `lemma_passes_cover`: no packet that opens is left
//! out; `lemma_pass_error`: one in error ends the connection with its code or was dropped for a reason of the RFCs; `lemma_passes_ended`: nothing is
//! processed once the connection ended.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::SpecConn;
use super::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::trans::v_crypto_room;
use super::opened::*;
use super::p4d::*;
use super::p4d_pipe::*;
use super::refusals::*;
use crate::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
use crate::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::conn::*;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::frame::SpecFrame;
use crate::header::*;
use crate::payload::PacketKind;
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_took_logged, rx_time};
#[cfg(verus_keep_ghost)]
use crate::streams::{lemma_core_trans, lemma_turn_trans};
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;

verus! {

/// What every pass over the datagram `d` reads: as the connection was when it came.
#[verifier::ext_equal]
pub ghost struct PassCx {
    pub d: Seq<u8>,
    pub path: PathId,
    pub keys: Seq<Option<SpecKeyPair>>,
    pub largest: Seq<Option<u64>>,
    pub nn: SpecKeyPair,
    pub now: u64,
    pub pto: u64,
    pub rand: Seq<u8>,
}

/// The one packet at `off`: opened, in error, or neither; the key phase and the failure count after it, and where the next begins.
pub open spec fn open_next_kp(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> (Seq<SpecPlain>, Option<(u64, SpecPlain)>, Option<SpecKeyPhase>, nat, nat) {
    let b = w.d.skip(off as int);
    let u = rfc_unprotect_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let (p, n, e) = walk_own(w.d, walk_step(b, u.0));
    if n == 0 || off + n > w.d.len() {
        (Seq::empty(), e, u.1, u.2, w.d.len())
    } else {
        (
            match p {
                Some(q) => seq![q],
                None => Seq::empty(),
            },
            e,
            u.1,
            u.2,
            off + n,
        )
    }
}

/// A further pass runs at `off`: the connection is open, a packet begins there, and the failures are within the integrity limit.
pub open spec fn pass_due(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> bool {
    m.v_phase_spec() is Open && off < w.d.len() && !rx_over(kp, f)
}

/// One further pass, from `a` to `b`: the packet at `off`, or its error, to the connection. The datagram is not counted again (RFC 9000 §8.1).
pub open spec fn pass_at(w: PassCx, a: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, b: SpecConn) -> bool {
    let r = open_next_kp(w, off, kp, f);
    &&& pass_due(w, a, off, kp, f)
    &&& r.0.len() > 0 || r.1 is Some
    &&& conn_step_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false)
    &&& conn_inv(b)
}

/// The passes from `off` on, from `m` to `n`, with the key phase and the failure count before and after them.
pub open spec fn passes(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> bool
    decreases w.d.len() - off,
{
    if !pass_due(w, m, off, kp, f) {
        n == m && kp1 == kp && f1 == f
    } else {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            passes(w, m, r.4, r.2, r.3, n, kp1, f1)
        } else {
            exists|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1)
        }
    }
}

/// The packet at `off` done, a pass if it opens or is in error: from `m` to `n`, where the next begins at `end`.
#[verifier::opaque]
pub open spec fn passes_on(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, end: nat, kp1: Option<SpecKeyPhase>, f1: nat) -> bool {
    let r = open_next_kp(w, off, kp, f);
    &&& pass_due(w, m, off, kp, f)
    &&& end == r.4 && kp1 == r.2 && f1 == r.3
    &&& if r.0.len() == 0 && r.1 is None {
        n == m
    } else {
        pass_at(w, m, off, kp, f, n)
    }
}

/// What was opened at `off`: `open_next_kp`, for the code that needs only its bounds.
#[verifier::opaque]
pub open spec fn next_is(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, kp1: Option<SpecKeyPhase>, f1: nat, end: nat) -> bool {
    (ps, e, kp1, f1, end) == open_next_kp(w, off, kp, f)
}

/// The connection was handed `ps` and `e` by a further pass, for the code that needs only that.
#[verifier::opaque]
pub open spec fn handed(w: PassCx, a: SpecConn, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, b: SpecConn) -> bool {
    conn_step_pass(a, b, w.path, w.d.len() as usize, ps, e, w.now, w.rand, false) && conn_inv(b)
}

/// `passes_on` of what was opened and, if anything was, handed on.
pub proof fn lemma_on(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: SpecConn, end: nat, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        next_is(w, off, kp, f, ps, e, kp1, f1, end),
        m.v_phase_spec() is Open && off < w.d.len() && !rx_over(kp, f),
        if ps.len() == 0 && e is None {
            n == m
        } else {
            handed(w, m, ps, e, n)
        },
    ensures
        passes_on(w, m, off, kp, f, n, end, kp1, f1),
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    reveal(next_is);
    reveal(handed);
    reveal(passes_on);
}

/// The passes from `off` on begin with some that led from `m` to `n`, the next at `end`.
#[verifier::opaque]
pub open spec fn leads(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, end: nat, kp1: Option<SpecKeyPhase>, f1: nat) -> bool {
    forall|x: SpecConn, k: Option<SpecKeyPhase>, g: nat| #[trigger] passes(w, n, end, kp1, f1, x, k, g) ==> passes(w, m, off, kp, f, x, k, g)
}

pub proof fn lemma_leads_start(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        leads(w, m, off, kp, f, m, off, kp, f),
{
    reveal(leads);
}

pub proof fn lemma_leads_on(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, n: SpecConn, end: nat,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        leads(w, m, off, kp, f, a, z, k, g),
        passes_on(w, a, z, k, g, n, end, kp1, f1),
    ensures
        leads(w, m, off, kp, f, n, end, kp1, f1),
{
    hide(open_next_kp);
    hide(pass_at);
    reveal(passes_on);
    reveal(leads);
    assert forall|x: SpecConn, q: Option<SpecKeyPhase>, h: nat| #[trigger] passes(w, n, end, kp1, f1, x, q, h) implies passes(w, m, off, kp, f, x, q, h) by {
        assert(passes(w, a, z, k, g, x, q, h));
    }
}

pub proof fn lemma_leads_end(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, end: nat, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        leads(w, m, off, kp, f, n, end, kp1, f1),
        !pass_due(w, n, end, kp1, f1),
    ensures
        passes(w, m, off, kp, f, n, kp1, f1),
{
    reveal(leads);
    assert(passes(w, n, end, kp1, f1, n, kp1, f1));
}

/// What each pass keeps, all keep.
pub proof fn lemma_passes_keep(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat, inv: spec_fn(SpecConn) -> bool)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        inv(m),
        forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) ==> inv(b),
    ensures
        inv(n),
    decreases w.d.len() - off,
{
    hide(pass_at);
    hide(rfc_unprotect_kp);
    if pass_due(w, m, off, kp, f) {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_keep(w, m, r.4, r.2, r.3, n, kp1, f1, inv);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_keep(w, b, r.4, r.2, r.3, n, kp1, f1, inv);
        }
    }
}

/// E4: once the connection ended, nothing behind matters.
pub proof fn lemma_passes_ended(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        !(m.v_phase_spec() is Open) || off >= w.d.len(),
    ensures
        n == m && kp1 == kp && f1 == f,
{
}

/// What the packet at `off` carries is within its bytes; only a 1-RTT packet, the datagram's last, moves the key phase.
#[verifier::spinoff_prover]
pub proof fn lemma_open_next(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        off < w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let r = open_next_kp(w, off, kp, f);
            &&& off < r.4 <= w.d.len()
            &&& r.0.len() <= 1
            &&& r.1 is Some ==> r.0.len() == 0
            &&& plains_load(r.0) <= r.4 - off
            &&& plains_crypto(r.0) <= r.4 - off
            &&& has_short(r.0) ==> r.4 == w.d.len()
            &&& r.3 <= f + 1
            &&& packet_at(w.d, off) && r.4 < w.d.len() ==> packet_at(w.d, r.4) && r.2 == kp
        }),
{
    hide(rfc_unprotect_kp);
    let b = w.d.skip(off as int);
    let u = rfc_unprotect_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let r = open_next_kp(w, off, kp, f);
    lemma_unprotect_kp_bounds(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    super::walk_order::lemma_short_last(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    if packet_at(w.d, off) {
        lemma_unprotect_is(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    }
    if r.0.len() > 0 {
        let q = r.0[0];
        lemma_plains_crypto_prepend(q, Seq::empty());
        lemma_plains_load_prepend(q, Seq::empty());
        assert(seq![q] + Seq::<SpecPlain>::empty() =~= r.0);
        assert(plains_load(Seq::<SpecPlain>::empty()) == 0 && plains_crypto(Seq::<SpecPlain>::empty()) == 0);
        if has_short(r.0) {
            assert(q.kind is OneRtt);
        }
    }
}

/// Each pass counts one failure at most, and takes a byte at least.
pub proof fn lemma_passes_failed(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        off <= w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        f1 <= f + (w.d.len() - off),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(pass_at);
    if pass_due(w, m, off, kp, f) {
        lemma_open_next(w, off, kp, f);
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_failed(w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_failed(w, b, r.4, r.2, r.3, n, kp1, f1);
        }
    }
}

/// The packet at `off` that a pass hands on, or its error, is the one there, opened under a key held.
#[verifier::spinoff_prover]
pub proof fn lemma_next_opened(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        packet_at(w.d, off),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let r = open_next_kp(w, off, kp, f);
            &&& r.0.len() > 0 ==> opened_at(w.d, off, w.keys, kp, w.largest, r.0[0]) && first_id(w.d, r.0[0].dcid)
            &&& r.1 matches Some((c, h)) ==> refused_at(w.d, off, w.keys, kp, w.largest, c, h) && first_id(w.d, h.dcid)
            &&& walk_ok(w.d, w.keys, kp, w.largest, r.0, r.1)
        }),
{
    hide(rfc_unprotect_kp);
    hide(opened_at);
    hide(refused_at);
    super::walk_order::lemma_here(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    reveal(walk_ok);
}

/// E1 for the packets behind the first in error: each that opens, or is in error itself, is the packet of a pass of its own (from `a` to `b`), unless
/// the connection ended before it, or the integrity limit was passed (RFC 9001 §6.6).
#[verifier::spinoff_prover]
pub proof fn lemma_passes_cover(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat, at: nat, k: PacketKind)
    -> (r: (SpecConn, nat, SpecConn))
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        packet_at(w.d, off),
        off <= at,
        opens_at(w.d, at, w.keys, kp, w.largest, k),
        !passed_by(w.d, at),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
        n.v_phase_spec() is Open,
        !rx_over(kp1, f1),
    ensures
        pass_at(w, r.0, at, kp, r.1, r.2),
        ({
            let o = open_next_kp(w, at, kp, r.1);
            passes(w, r.2, o.4, o.2, o.3, n, kp1, f1)
        }),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opens_at);
    hide(opened_at);
    hide(refused_at);
    hide(pass_at);
    hide(rx_over);
    lemma_open_next(w, off, kp, f);
    super::walk_order::lemma_opens_is_packet(w.d, at, w.keys, kp, w.largest, k);
    assert(pass_due(w, m, off, kp, f));
    let r = open_next_kp(w, off, kp, f);
    if at == off {
        super::walk_order::lemma_here(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        assert(r.0.len() > 0 || r.1 is Some);
        let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
        (m, f, b)
    } else {
        lemma_unprotect_is(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        lemma_next_at(w.d, off, at);
        lemma_after_bounds(w.d, off);
        assert(r.4 == packet_after(w.d, off));
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_cover(w, m, r.4, r.2, r.3, n, kp1, f1, at, k)
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_cover(w, b, r.4, r.2, r.3, n, kp1, f1, at, k)
        }
    }
}

// ---- The first pass: where it ended.

/// The walk that met a 1-RTT packet ended with it.
proof fn lemma_from_short(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        ({
            let r = open_from_kp(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            has_short(r.0) ==> r.4 == w.d.len()
        }),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < w.d.len() && !rx_over(kp, f) {
        let b = w.d.skip(off as int);
        let u = rfc_unprotect_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        let (p, n, e) = walk_own(w.d, walk_step(b, u.0));
        if !(n == 0 || off + n > w.d.len()) && e is None {
            lemma_from_short(w, off + n, u.1, u.2);
            super::walk_order::lemma_short_last(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            let r0 = open_from_kp(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            let r = open_from_kp(w.d, off + n, w.keys, u.1, u.2, w.largest, w.nn, w.now, w.pto);
            if has_short(r0.0) {
                let i = choose|i: int| 0 <= i < r0.0.len() && (#[trigger] r0.0[i]).kind is OneRtt;
                if let Some(q) = p {
                    assert(r0.0 == seq![q] + r.0);
                    if i > 0 {
                        assert(r.0[i - 1] == r0.0[i]);
                    } else {
                        assert(q.kind is OneRtt);
                        assert(off + n == w.d.len());
                    }
                } else {
                    assert(r.0[i] == r0.0[i]);
                }
            }
        }
    }
}

/// What the first pass opened, `rx`, is within the bytes up to where it ended; if anything is left, it ended with an error, a packet begins there, and none of
/// its own was a 1-RTT packet.
pub open spec fn first_ok(d: Seq<u8>, rx: SpecRx) -> bool {
    &&& rx.end <= d.len()
    &&& plains_load(rx.packets) <= rx.end
    &&& plains_crypto(rx.packets) <= rx.end
    &&& d.len() > MAX_UDP_PAYLOAD ==> plains_crypto(rx.packets) == 0
    &&& rx.end < d.len() ==> d.len() <= MAX_UDP_PAYLOAD && rx.error is Some && packet_at(d, rx.end) && !has_short(rx.packets)
}

/// Only a walk that reached the datagram's end has a 1-RTT packet, whatever the keys (RFC 9000 §12.2).
pub proof fn lemma_first_short(w: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        ({
            let o = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            o.0.end < w.d.len() ==> !has_short(o.0.packets)
        }),
{
    lemma_from_short(w, 0, kp, f);
}

/// So of a further pass.
pub proof fn lemma_next_short(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        ({
            let r = open_next_kp(w, off, kp, f);
            has_short(r.0) ==> r.4 == w.d.len()
        }),
{
    hide(rfc_unprotect_kp);
    let b = w.d.skip(off as int);
    super::walk_order::lemma_short_last(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let r = open_next_kp(w, off, kp, f);
    if has_short(r.0) {
        let i = choose|i: int| 0 <= i < r.0.len() && (#[trigger] r.0[i]).kind is OneRtt;
    }
}

/// Only the last of the packets of `ps` may be a 1-RTT one.
pub open spec fn short_last(ps: Seq<SpecPlain>) -> bool {
    forall|i: int| 0 <= i < ps.len() - 1 ==> !((#[trigger] ps[i]).kind is OneRtt)
}

/// ... as of those a walk opens (RFC 9000 §12.2: a short header's packet takes the rest of the datagram).
pub proof fn lemma_from_short_last(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        short_last(open_from_kp(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto).0),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < w.d.len() && !rx_over(kp, f) {
        let b = w.d.skip(off as int);
        let u = rfc_unprotect_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        let (p, n, e) = walk_own(w.d, walk_step(b, u.0));
        if !(n == 0 || off + n > w.d.len()) && e is None {
            lemma_from_short_last(w, off + n, u.1, u.2);
            super::walk_order::lemma_short_last(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            let r0 = open_from_kp(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            let r = open_from_kp(w.d, off + n, w.keys, u.1, u.2, w.largest, w.nn, w.now, w.pto);
            if let Some(q) = p {
                assert(r0.0 == seq![q] + r.0);
                if q.kind is OneRtt {
                    assert(off + n == w.d.len());
                    assert(r.0.len() == 0);
                }
                assert forall|i: int| 0 <= i < r0.0.len() - 1 implies !((#[trigger] r0.0[i]).kind is OneRtt) by {
                    if i > 0 {
                        assert(r0.0[i] == r.0[i - 1]);
                    }
                }
            } else {
                assert(r0.0 == r.0);
            }
        }
    }
}

/// ... of the whole walk.
pub proof fn lemma_first_short_last(w: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        short_last(rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto).0.packets),
{
    lemma_from_short_last(w, 0, kp, f);
}

/// With no key phase.
pub proof fn lemma_first_none(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    requires
        keys.len() == 3,
        largest.len() == 3,
    ensures
        first_ok(d, rfc_open_datagram(d, keys, largest)),
{
    let nn = arbitrary::<SpecKeyPair>();
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_first_pass(PassCx { d, path: 0, keys, largest, nn, now: 0, pto: 0, rand: Seq::empty() }, None, 0);
        lemma_open_datagram_kp_none(d, keys, 0, largest, nn, 0, 0);
    }
}

/// And then the key phase is as it was.
pub proof fn lemma_first_pass(w: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    requires
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let o = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            &&& first_ok(w.d, o.0)
            &&& o.0.end < w.d.len() ==> o.1 == kp
        }),
{
    if w.d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_from_kp_bounds(w.d, 0, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        lemma_from_short(w, 0, kp, f);
        let r = super::walk_order::lemma_walk_placed(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    }
}

/// Each pass's CRYPTO bytes take from the room of those behind it.
pub proof fn lemma_room_after(a: SpecConn, b: SpecConn, g1: nat, g2: nat)
    requires
        v_crypto_room(a, g1 + g2),
        b.v_crypto_kept_g(a, g1),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
    ensures
        v_crypto_room(b, g2),
{
    unfold::lemma_unfold_v_crypto_kept_g(b, a, g1);
    unfold::lemma_unfold_v_crypto_kept_bg(b, a, None, g1);
    unfold::lemma_unfold_v_crypto_recv_kept(b, a, None, g1);
    assert forall|k: PacketKind| b.v_phase_spec() is Open implies #[trigger] b.v_crypto_held(k) + g2 <= crate::crypto_stream::MAX_CRYPTO_HELD by {
        unfold::lemma_unfold_v_crypto_held(b, k);
        unfold::lemma_unfold_v_crypto_held(a, k);
        unfold::lemma_unfold_v_crx_spec(b, k);
        unfold::lemma_unfold_v_crx_spec(a, k);
        assert(a.v_crypto_held(k) + (g1 + g2) <= crate::crypto_stream::MAX_CRYPTO_HELD);
    }
}

/// With no key phase no pass reads the keys of the phase after next or the probe timeout, and none begins a key phase.
pub proof fn lemma_passes_none(w: PassCx, w2: PassCx, m: SpecConn, off: nat, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, None, f, n, kp1, f1),
        w2 == (PassCx { nn: w2.nn, pto: w2.pto, ..w }),
    ensures
        passes(w2, m, off, None, f, n, kp1, f1),
        kp1 is None,
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    if pass_due(w, m, off, None, f) {
        lemma_unprotect_kp_none(w.d.skip(off as int), w.keys, f, w.largest, w.nn, w.now, w.pto, w2.nn, w2.now, w2.pto);
        let r = open_next_kp(w, off, None, f);
        assert(open_next_kp(w2, off, None, f) == r);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_none(w, w2, m, r.4, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, None, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_none(w, w2, b, r.4, r.3, n, kp1, f1);
            assert(pass_at(w2, m, off, None, f, b));
        }
    }
}

/// Behind the last packet nothing is left to do.
pub proof fn lemma_passes_over(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        off >= w.d.len(),
    ensures
        passes(w, m, off, kp, f, m, kp, f),
{
}

/// The room for a UDP payload's CRYPTO bytes holds the first pass's and those behind it.
pub proof fn lemma_first_fits(c: SpecConn, d: Seq<u8>, rx: SpecRx)
    requires
        first_ok(d, rx),
        v_crypto_room(c, MAX_UDP_PAYLOAD as nat),
    ensures
        v_crypto_room(c, plains_crypto(rx.packets)),
        v_crypto_room(c, plains_crypto(rx.packets) + (d.len() - rx.end) as nat),
{
}

/// `lemma_room_after` of a pass.
pub proof fn lemma_pass_room(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, first: bool, left: nat)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        v_crypto_room(a, plains_crypto(ps) + left),
    ensures
        v_crypto_room(b, left),
{
    lemma_room_after(a, b, plains_crypto(ps), left);
}

// ---- What one pass, the first too, does with its packets and its error.

/// The packets a pass took, by the connection's own log.
pub proof fn lemma_pass_took(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    -> (took: Seq<bool>)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
    ensures
        took.len() == ps.len(),
        conn_took_logged(a, b, path, len, now, ps, e, took),
        conn_marked(a, b, path, len, ps, e, took),
{
    reveal(conn_took_logged);
    choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.v_dgram_in(a, ps, took, e) && (b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, ps, took))
        && conn_took_logged(a, b, path, len, now, ps, e, took)
}

/// E3: every packet of a pass was processed or dropped for a reason of the RFCs (`dropped_for`; one is that the connection had ended before it), and its
/// error closed the connection with its own code, or was dropped for such a reason.
pub proof fn lemma_pass_error(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    -> (took: Seq<bool>)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        conn_inv(a),
        a.v_phase_spec() is Open,
        forall|i: int| 0 <= i < ps.len() ==> plain_wf(#[trigger] ps[i]),
    ensures
        took.len() == ps.len(),
        conn_took_logged(a, b, path, len, now, ps, e, took),
        forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] ==> dropped_for(a, b, path, len, rx_time(a, now), ps, took, i),
        e matches Some((c, h)) ==> ended_by(b, Some(c)) || dropped_for(a, b, path, len, rx_time(a, now), ps.push(h), took.push(false), ps.len() as int),
{
    let took = lemma_pass_took(a, b, path, len, ps, e, now, rand, first);
    let t = rx_time(a, now);
    assert(rec_tied(a));
    assert forall|i: int| 0 <= i < ps.len() implies crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind) by {
        assert(plain_wf(ps[i]));
    }
    assert forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] implies dropped_for(a, b, path, len, t, ps, took, i) by {
        lemma_dropped_why(a, b, path, len, t, ps, e, took, i);
    }
    if let Some((c, h)) = e {
        if b.v_phase_spec() is Open {
            lemma_error_why(a, b, path, len, t, ps, c, h, took);
        } else if ps.len() == 0 {
            reveal(conn_frames_judged);
        } else if !ended_by(b, Some(c)) {
            lemma_ended_front(a, b, path, len, t, ps, c, h, took);
        }
    }
    took
}

/// The connection ended, but not by the packet in error `h`: a packet in front of it ended it.
proof fn lemma_ended_front(a: SpecConn, b: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, c: u64, h: SpecPlain, took: Seq<bool>)
    requires
        a.v_phase_spec() is Open,
        ps.len() > 0,
        took.len() == ps.len(),
        conn_marked(a, b, path, len, ps, Some((c, h)), took),
        !(b.v_phase_spec() is Open),
        !ended_by(b, Some(c)),
    ensures
        dropped_for(a, b, path, len, t, ps.push(h), took.push(false), ps.len() as int),
{
    reveal(conn_marked);
    reveal(dropped_for);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(a, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, b, Some((c, h)), took);
    let tk = took.push(false);
    assert(took.len() == ps.len() && n < ps.len());
    assert(took[n] && tk[n]);
    assert forall|m: int| n < m < tk.len() implies !#[trigger] tk[m] by {
        if m < ps.len() {
            assert(!took[m]);
        }
    }
    assert(ended_before(b, tk, ps.len() as int));
}

// ---- All passes together, for what composes.

/// What the streams, the log and the handshake of a connection do over the passes: one op's step.
pub open spec fn passes_moved(a: SpecConn, b: SpecConn) -> bool {
    &&& conn_peer_step(a, b)
    &&& conn_limits_kept(a, b)
    &&& exists|src: ISet<SpecFrame>| #[trigger] conn_hist_step(a, b, src, None)
    &&& conn_turn(a, b)
    &&& a.streams.streams is None ==> b.streams.streams is None
    &&& b.out_log == a.out_log
    &&& b.hs == a.hs
    &&& b.live.complete == a.live.complete
}

pub proof fn lemma_pass_moved(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
    ensures
        passes_moved(a, b),
{
    assert(conn_hist_step(a, b, packets_frames(ps), None));
}

#[verifier::spinoff_prover]
pub proof fn lemma_moved_then(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        passes_moved(a, b),
        passes_moved(b, c),
    ensures
        passes_moved(a, c),
{
    lemma_conn_peer_step_trans(a, b, c);
    assert(conn_limits_kept(a, c)) by {
        if let (Some(s0), Some(s1), Some(s2)) = (a.streams.streams, b.streams.streams, c.streams.streams) {
            crate::streams::lemma_tidy_after(s0, s1, s2);
        }
    }
    let x = choose|src: ISet<SpecFrame>| #[trigger] conn_hist_step(a, b, src, None);
    let y = choose|src: ISet<SpecFrame>| #[trigger] conn_hist_step(b, c, src, None);
    let z = x.union(y);
    if let (Some(s0), Some(s2)) = (a.streams.streams, c.streams.streams) {
        let s1 = b.streams.streams->0;
        let e = ISet::<SpecFrame>::empty();
        assert(e.union(e) =~= e);
        lemma_core_trans(s0, s1, s2, x, y, z, None, None, e, e);
        lemma_turn_trans(s0, s1, s2);
    }
    assert(conn_hist_step(a, c, z, None));
}

/// The first pass and all behind it, as one step.
pub proof fn lemma_passes_moved(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes_moved(c0, m),
        conn_inv(m),
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        passes_moved(c0, n),
        conn_inv(n),
{
    let inv = |x: SpecConn| passes_moved(c0, x) && conn_inv(x);
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        lemma_pass_moved(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_moved_then(c0, a, b);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

} // verus!
