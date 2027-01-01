//! RFC 9000 §13.3: with no CRYPTO data of a handshake level to send and none in flight, every byte TLS wrote there was in a packet the
//! client acknowledged (`lemma_hs_got`). `s` is the level's space, 0 for Initial and 1 for Handshake (`sp`), and `hs_ctx` its send context.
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
use crate::api::recovery::{lost_pending, rec_has_backlog, rec_inv, sp};
#[cfg(verus_keep_ghost)]
use super::conn_api::SpecRecBatch;
#[cfg(verus_keep_ghost)]
use super::ld_fold::{detects, fates, lemma_queue_step, takes, waiting, Fate};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::riding::{piece_in, rides};
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::desc_piece;
#[cfg(verus_keep_ghost)]
use crate::send_stream::SendStream;
use crate::sent::RecFrame;

verus! {

/// `g` is a CRYPTO frame with bytes.
pub open spec fn says_crypto(g: RecFrame) -> bool {
    g matches RecFrame::Crypto { len, .. } && len > 0
}

/// The CRYPTO send context of a level of the handshake.
pub open spec fn hs_ctx(v: SpecConn, k: PacketKind) -> SendStream {
    if k is Initial { v.crypto.ctx_i } else { v.crypto.ctx_h }
}

/// Record `y` in flight in space `s` is of a packet with CRYPTO data.
pub open spec fn flies_crypto(r: LdRun, s: int, y: int) -> bool {
    0 <= y < r.now_state().fl[s].len() && exists|g: RecFrame| #[trigger] r.now_state().fl[s][y].frames.contains(g) && says_crypto(g)
}

/// Byte `o` was in the frame `g` of record `y`, which step `t` acknowledged.
pub open spec fn got_low(r: LdRun, s: int, t: int, y: int, g: RecFrame, o: nat) -> bool {
    &&& 0 <= t < r.steps.len() && acks_low(r, t, s, y) && r.at(t).fl[s][y].frames.contains(g)
    &&& g matches RecFrame::Crypto { off, len } && off <= o < off + len
}

proof fn lemma_flies(r: LdRun, sd: int, p: (u64, u64)) -> (y: int)
    requires
        0 <= sd < 2,
        rides(r.now_state(), sd, (None, p)),
        !rec_has_backlog(r.now_state().v),
    ensures
        flies_crypto(r, sd, y),
{
    reveal(rides);
    let s = r.now_state();
    let y = choose|y: int| 0 <= y < s.fl[sd].len() && piece_in(#[trigger] s.fl[sd][y], (None, p));
    let fs = s.fl[sd][y].frames;
    let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some((None::<u64>, p));
    assert(fs.contains(fs[i]) && says_crypto(fs[i]));
    y
}

/// One of the first `m` steps acknowledged the packet `f` in flight.
spec fn acked_by(r: LdRun, m: int, f: Fate) -> bool {
    exists|t: int, x: int| 0 <= t < m && 0 <= x < r.at(t).fl[f.space as int].len() && #[trigger] acks_low(r, t, f.space as int, x) && r.at(t).fl[f.space as int][x]
        == f.r
}

/// What a step detects and does not call lost it acknowledged.
proof fn lemma_detects_acked(r: LdRun, m: int, n: int)
    requires
        ld_ok(r),
        0 <= m < r.steps.len(),
        0 <= n < detects(r.at(m), r.steps[m].act).len(),
        !detects(r.at(m), r.steps[m].act)[n].lost,
    ensures
        acked_by(r, m + 1, detects(r.at(m), r.steps[m].act)[n]),
{
    super::ld_thm::lemma_at(r, m);
    let f = detects(r.at(m), r.steps[m].act)[n];
    match r.steps[m].act {
        LdAct::Acked { k, i, j, .. } => {
            assert(f.space == sp(k));
            assert(acks_low(r, m, f.space as int, i + n));
        },
        _ => {},
    }
}

/// RFC 9002 §7.4: a packet that waits in loss recovery's queue and is not lost was acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_queue_acked(r: LdRun, m: int, n: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= n < waiting(r.at(m).v.backlog).len(),
        !waiting(r.at(m).v.backlog)[n].lost,
    ensures
        acked_by(r, m, waiting(r.at(m).v.backlog)[n]),
    decreases m,
{
    let f = waiting(r.at(m).v.backlog)[n];
    if m > 0 {
        let i = m - 1;
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(m));
        super::ld_thm::lemma_at(r, i);
        super::ld_fate::lemma_fit(r, i);
        lemma_queue_step(a, act, b);
        let (w, d, p) = (waiting(a.v.backlog), detects(a, act), takes(a, act));
        let e = p.len() + n;
        assert((p + waiting(b.v.backlog))[e] == f);
        assert((w + d)[e] == f);
        if e < w.len() {
            lemma_queue_acked(r, i, e as int);
            let (t, x) = choose|t: int, x: int| 0 <= t < i && 0 <= x < r.at(t).fl[f.space as int].len() && #[trigger] acks_low(r, t, f.space as int, x) && r.at(
                t,
            ).fl[f.space as int][x] == f.r;
            assert(acks_low(r, t, f.space as int, x));
        } else {
            assert(d[e - w.len()] == f);
            lemma_detects_acked(r, i, e - w.len());
        }
    } else {
        assert(waiting(r.at(0).v.backlog).len() == 0);
    }
}

/// Record `j` of batch `b` waits, if it is not processed yet.
proof fn lemma_batch_waits(bs: Seq<SpecRecBatch>, b: int, j: int) -> (n: int)
    requires
        0 <= b < bs.len(),
        0 <= bs[b].next <= j < bs[b].records.len(),
    ensures
        0 <= n < waiting(bs).len(),
        waiting(bs)[n] == (Fate { lost: bs[b].lost, space: bs[b].space, gen: bs[b].gen, r: bs[b].records[j] }),
    decreases bs.len(),
{
    let (d, l) = (bs.drop_last(), bs.last());
    let fs = fates(l.lost, l.space, l.gen, l.records.skip(l.next as int));
    if b < d.len() {
        let n = lemma_batch_waits(d, b, j);
        assert(waiting(bs)[n] == waiting(d)[n]);
        n
    } else {
        let n = waiting(d).len() + (j - l.next);
        assert(waiting(bs)[n] == fs[j - l.next]);
        n
    }
}

/// Loss recovery's queue has no packet of the space `s` that was lost, and the space's keys are there.
pub open spec fn hs_unlost(r: LdRun, s: int) -> bool {
    ld_ok(r) && !lost_pending(r.now_state().v) && r.now_state().v.space_gen[s] == 0
}

/// The packet that carried a piece is in flight, or a step acknowledged it, though its report waits.
#[verifier::spinoff_prover]
proof fn lemma_rides_on(r: LdRun, sd: int, p: (u64, u64)) -> (z: (int, int, RecFrame))
    requires
        0 <= sd < 2,
        rides(r.now_state(), sd, (None, p)),
        hs_unlost(r, sd),
    ensures
        desc_piece(z.2) == Some((None::<u64>, p)),
        0 <= z.1 < r.now_state().fl[sd].len() && r.now_state().fl[sd][z.1].frames.contains(z.2) || 0 <= z.0 < r.steps.len() && acks_low(r, z.0, sd, z.1)
            && r.at(z.0).fl[sd][z.1].frames.contains(z.2),
{
    reveal(rides);
    let s = r.now_state();
    if exists|y: int| 0 <= y < s.fl[sd].len() && piece_in(#[trigger] s.fl[sd][y], (None, p)) {
        let y = choose|y: int| 0 <= y < s.fl[sd].len() && piece_in(#[trigger] s.fl[sd][y], (None, p));
        let fs = s.fl[sd][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some((None::<u64>, p));
        assert(fs.contains(fs[i]));
        (0, y, fs[i])
    } else {
        let bs = s.v.backlog;
        let (b, j) = choose|b: int, j: int|
            0 <= b < bs.len() && bs[b].space == sd && bs[b].next <= j < bs[b].records.len() && piece_in(#[trigger] bs[b].records[j], (None, p));
        assert(rec_inv(s.v)) by {
            super::ld_fate::lemma_fit(r, r.steps.len() - 1);
        }
        assert(bs[b].gen == 0 && !bs[b].lost) by {
            reveal(rec_inv);
        }
        let n = lemma_batch_waits(bs, b, j);
        lemma_queue_acked(r, r.steps.len() as int, n);
        let f = waiting(bs)[n];
        let (t, x) = choose|t: int, x: int| 0 <= t < r.steps.len() && 0 <= x < r.at(t).fl[f.space as int].len() && #[trigger] acks_low(r, t, f.space as int, x)
            && r.at(t).fl[f.space as int][x] == f.r;
        let fs = f.r.frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some((None::<u64>, p));
        assert(fs.contains(fs[i]));
        (t, x, fs[i])
    }
}

/// A step acknowledged byte `o`, or a packet in flight has CRYPTO data.
pub proof fn lemma_hs_got(v: SpecConn, k: PacketKind, o: nat) -> (r: (int, int, RecFrame))
    requires
        !(k is OneRtt),
        conn_crypt(v),
        ctx_sound(v),
        flown(v),
        (if k is Initial { v.live.live_i } else { v.live.live_h }),
        !v.v_crypto_due(k),
        !rec_has_backlog(v.ld.now_state().v),
        o < v.v_crypto_written_spec(k).len(),
    ensures
        flies_crypto(v.ld, sp(k), r.1) || got_low(v.ld, sp(k), r.0, r.1, r.2, o),
{
    let (c, r) = (hs_ctx(v, k), v.ld);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, k);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_written_spec(v, k);
    if exists|p: (u64, u64)| #[trigger] c.flight_spec().contains(p) {
        let p = choose|p: (u64, u64)| #[trigger] c.flight_spec().contains(p);
        c.lemma_flight_low(p);
        assert(rides(r.now_state(), sp(k), (None, p))) by {
            reveal(flown);
        }
        (0, lemma_flies(r, sp(k), p), RecFrame::HandshakeDone)
    } else {
        assert(c.flight_spec() =~= Set::<(u64, u64)>::empty());
        c.lemma_all_got();
        assert(c.ackd(o));
        assert(took_low(r, r.steps.len() as int, sp(k), o)) by {
            reveal(crypt);
        }
        reveal(took_low);
        let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, sp(k), y) && bears(r.at(t).fl[sp(k)][y].frames, Claim::Crypto { at: o as int });
        let fs = r.at(t).fl[sp(k)][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
        assert(fs.contains(fs[i]));
        (t, y, fs[i])
    }
}

/// Byte `o` is in the frame `g` of record `y`, which is in flight in the space `s`.
pub open spec fn flies_low(r: LdRun, s: int, y: int, g: RecFrame, o: nat) -> bool {
    &&& 0 <= y < r.now_state().fl[s].len() && r.now_state().fl[s][y].frames.contains(g)
    &&& g matches RecFrame::Crypto { off, len } && off <= o < off + len
}

/// RFC 9000 §13.3: a byte already sent, with nothing due to send again, was acknowledged or is in a packet in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_hs_sent(v: SpecConn, k: PacketKind, o: nat) -> (r: (int, int, RecFrame))
    requires
        !(k is OneRtt),
        conn_crypt(v),
        ctx_sound(v),
        flown(v),
        (if k is Initial { v.live.live_i } else { v.live.live_h }),
        !v.v_crypto_due(k),
        o < hs_ctx(v, k).sent_end_spec(),
        hs_unlost(v.ld, sp(k)),
    ensures
        flies_low(v.ld, sp(k), r.1, r.2, o) || got_low(v.ld, sp(k), r.0, r.1, r.2, o),
{
    let (c, r) = (hs_ctx(v, k), v.ld);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, k);
    c.lemma_wf();
    c.lemma_byte_at(o);
    if c.ackd(o) {
        assert(took_low(r, r.steps.len() as int, sp(k), o)) by {
            reveal(crypt);
        }
        reveal(took_low);
        let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, sp(k), y) && bears(r.at(t).fl[sp(k)][y].frames, Claim::Crypto { at: o as int });
        let fs = r.at(t).fl[sp(k)][y].frames;
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
        assert(fs.contains(fs[i]));
        (t, y, fs[i])
    } else {
        let p = choose|p: (u64, u64)| #[trigger] c.flight_spec().contains(p) && p.0 <= o < p.1;
        assert(rides(r.now_state(), sp(k), (None, p))) by {
            reveal(flown);
        }
        lemma_rides_on(r, sp(k), p)
    }
}

/// RFC 9000 §13: with nothing due, at least `FLOOR` bytes that were never sent wait only while the record of the ranges acknowledged is full
/// (`SendStream::lemma_new_held`), so the client acknowledged some byte (`r.3`).
#[verifier::spinoff_prover]
pub proof fn lemma_hs_fresh(v: SpecConn, k: PacketKind) -> (r: (int, int, RecFrame, nat))
    requires
        !(k is OneRtt),
        conn_crypt(v),
        ctx_sound(v),
        (if k is Initial { v.live.live_i } else { v.live.live_h }),
        !v.v_crypto_due(k),
        hs_ctx(v, k).sent_end_spec() + crate::ranges::FLOOR <= v.v_crypto_written_spec(k).len(),
    ensures
        got_low(v.ld, sp(k), r.0, r.1, r.2, r.3),
{
    let (c, r) = (hs_ctx(v, k), v.ld);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_due(v, k);
    super::conn_vocab::unfold::lemma_unfold_v_crypto_written_spec(v, k);
    let av = crate::ranges::FLOOR;
    assert(!c.dat_goes(av));
    let s = c.lemma_new_held(av);
    assert(c.gaps_full(s));
    let o = s[0];
    assert(c.ackd(o));
    assert(took_low(r, r.steps.len() as int, sp(k), o)) by {
        reveal(crypt);
    }
    reveal(took_low);
    let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_low(r, t, sp(k), y) && bears(r.at(t).fl[sp(k)][y].frames, Claim::Crypto { at: o as int });
    let fs = r.at(t).fl[sp(k)][y].frames;
    let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= o < off + len);
    assert(fs.contains(fs[i]));
    (t, y, fs[i], o)
}

} // verus!
