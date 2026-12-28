//! RFC 9000 §13.3: with no CRYPTO data of the Handshake space to send and none in flight, every byte TLS wrote there was in a packet the
//! client acknowledged (`lemma_hs_got`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_crypt::*;
#[cfg(verus_keep_ghost)]
use super::conn_flown::flown;
use super::conn_view::SpecConn;
use super::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use super::ld_held::bears;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::rec_has_backlog;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::riding::{piece_in, rides};
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::desc_piece;
use crate::sent::RecFrame;

verus! {

/// `g` is a CRYPTO frame with bytes.
pub open spec fn says_crypto(g: RecFrame) -> bool {
    g matches RecFrame::Crypto { len, .. } && len > 0
}

/// Record `y` in flight in the Handshake space is of a packet with CRYPTO data.
pub open spec fn flies_crypto(r: LdRun, y: int) -> bool {
    0 <= y < r.now_state().fl[1].len() && exists|g: RecFrame| #[trigger] r.now_state().fl[1][y].frames.contains(g) && says_crypto(g)
}

/// Byte `o` was in the frame `g` of record `y`, which step `t` acknowledged.
pub open spec fn got_low(r: LdRun, t: int, y: int, g: RecFrame, o: nat) -> bool {
    &&& 0 <= t < r.steps.len() && acks_low(r, t, 1, y) && r.at(t).fl[1][y].frames.contains(g)
    &&& g matches RecFrame::Crypto { off, len } && off <= o < off + len
}

proof fn lemma_flies(r: LdRun, p: (u64, u64)) -> (y: int)
    requires
        rides(r.now_state(), 1, (None, p)),
        !rec_has_backlog(r.now_state().v),
    ensures
        flies_crypto(r, y),
{
    reveal(rides);
    let s = r.now_state();
    let y = choose|y: int| 0 <= y < s.fl[1].len() && piece_in(#[trigger] s.fl[1][y], (None, p));
    let fs = s.fl[1][y].frames;
    let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some((None::<u64>, p));
    assert(fs.contains(fs[i]) && says_crypto(fs[i]));
    y
}

/// A step acknowledged byte `o`, or a packet in flight has CRYPTO data.
pub proof fn lemma_hs_got(v: SpecConn, o: nat) -> (r: (int, int, RecFrame))
    requires
        conn_crypt(v),
        ctx_sound(v),
        flown(v),
        v.live.live_h,
        !v.v_crypto_due(PacketKind::Handshake),
        !rec_has_backlog(v.ld.now_state().v),
        o < v.v_crypto_written_spec(PacketKind::Handshake).len(),
    ensures
        flies_crypto(v.ld, r.1) || got_low(v.ld, r.0, r.1, r.2, o),
{
    let (c, r, k) = (v.crypto.ctx_h, v.ld, PacketKind::Handshake);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, k);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_written_spec(v, k);
    if exists|p: (u64, u64)| #[trigger] c.flight_spec().contains(p) {
        let p = choose|p: (u64, u64)| #[trigger] c.flight_spec().contains(p);
        c.lemma_flight_low(p);
        assert(rides(r.now_state(), 1, (None, p))) by {
            reveal(flown);
        }
        (0, lemma_flies(r, p), RecFrame::HandshakeDone)
    } else {
        assert(c.flight_spec() =~= Set::<(u64, u64)>::empty());
        c.lemma_all_got();
        assert(c.ackd(o));
        assert(took_low(r, r.steps.len() as int, 1, o)) by {
            reveal(crypt);
        }
        reveal(took_low);
        let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, 1, y) && bears(r.at(t).fl[1][y].frames, Claim::Crypto { at: o as int });
        let fs = r.at(t).fl[1][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
        assert(fs.contains(fs[i]));
        (t, y, fs[i])
    }
}

/// Byte `o` is in the frame `g` of record `y`, which is in flight in the Handshake space.
pub open spec fn flies_low(r: LdRun, y: int, g: RecFrame, o: nat) -> bool {
    &&& 0 <= y < r.now_state().fl[1].len() && r.now_state().fl[1][y].frames.contains(g)
    &&& g matches RecFrame::Crypto { off, len } && off <= o < off + len
}

/// RFC 9000 §13.3: a byte already sent, with nothing due to send again, was acknowledged or is in a packet in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_hs_sent(v: SpecConn, o: nat) -> (r: (int, int, RecFrame))
    requires
        conn_crypt(v),
        ctx_sound(v),
        flown(v),
        v.live.live_h,
        !v.v_crypto_due(PacketKind::Handshake),
        o < v.crypto.ctx_h.sent_end_spec(),
        !rec_has_backlog(v.ld.now_state().v),
    ensures
        flies_low(v.ld, r.1, r.2, o) || got_low(v.ld, r.0, r.1, r.2, o),
{
    let (c, r, k) = (v.crypto.ctx_h, v.ld, PacketKind::Handshake);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, k);
    c.lemma_wf();
    c.lemma_byte_at(o);
    if c.ackd(o) {
        assert(took_low(r, r.steps.len() as int, 1, o)) by {
            reveal(crypt);
        }
        reveal(took_low);
        let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, 1, y) && bears(r.at(t).fl[1][y].frames, Claim::Crypto { at: o as int });
        let fs = r.at(t).fl[1][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
        assert(fs.contains(fs[i]));
        (t, y, fs[i])
    } else {
        let p = choose|p: (u64, u64)| #[trigger] c.flight_spec().contains(p) && p.0 <= o < p.1;
        assert(rides(r.now_state(), 1, (None, p))) by {
            reveal(flown);
        }
        reveal(rides);
        let s = r.now_state();
        let y = choose|y: int| 0 <= y < s.fl[1].len() && piece_in(#[trigger] s.fl[1][y], (None, p));
        let fs = s.fl[1][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some((None::<u64>, p));
        assert(fs.contains(fs[i]));
        (0, y, fs[i])
    }
}

/// RFC 9000 §13: with nothing due, at least `FLOOR` bytes that were never sent wait only while the record of the ranges acknowledged is full
/// (`SendStream::lemma_new_held`), so the client acknowledged some byte (`r.3`).
#[verifier::spinoff_prover]
pub proof fn lemma_hs_fresh(v: SpecConn) -> (r: (int, int, RecFrame, nat))
    requires
        conn_crypt(v),
        ctx_sound(v),
        v.live.live_h,
        !v.v_crypto_due(PacketKind::Handshake),
        v.crypto.ctx_h.sent_end_spec() + crate::ranges::FLOOR <= v.v_crypto_written_spec(PacketKind::Handshake).len(),
    ensures
        got_low(v.ld, r.0, r.1, r.2, r.3),
{
    let (c, r) = (v.crypto.ctx_h, v.ld);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, PacketKind::Handshake);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_written_spec(v, PacketKind::Handshake);
    let av = crate::ranges::FLOOR;
    assert(!c.dat_goes(av));
    let s = c.lemma_new_held(av);
    assert(c.gaps_full(s));
    let o = s[0];
    assert(c.ackd(o));
    assert(took_low(r, r.steps.len() as int, 1, o)) by {
        reveal(crypt);
    }
    reveal(took_low);
    let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, 1, y) && bears(r.at(t).fl[1][y].frames, Claim::Crypto { at: o as int });
    let fs = r.at(t).fl[1][y].frames;
    let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
    assert(fs.contains(fs[i]));
    (t, y, fs[i], o)
}

} // verus!
