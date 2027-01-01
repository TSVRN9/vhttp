//! RFC 9000 §13.3: every byte of the handshake's CRYPTO data that a connection counts as acknowledged was in an Initial or a Handshake packet
//! that the client acknowledged (`crypt`). Each call keeps it (`Connection::written_same`); `ld_held` says the like of 1-RTT.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
use super::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use super::ld_held::{bears, lemma_at_shape};
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_heard::{did_one, ld_ack};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{pump_report, rec_inv, sp};
use crate::ack::SpecAck;
use crate::payload::PacketKind;
use crate::send_stream::SendStream;
use crate::sent::RecFrame;

verus! {

/// Step `t` acknowledged the packet of record `x` of the space `s`.
pub open spec fn acks_low(r: LdRun, t: int, s: int, x: int) -> bool {
    r.steps[t].act matches LdAct::Acked { k, i, j, .. } && sp(k) == s && i <= x < j
}

/// The client acknowledged a packet of the space `s` that carried byte `o` of its CRYPTO data, among the first `m` steps.
#[verifier::opaque]
pub open spec fn took_low(r: LdRun, m: int, s: int, o: nat) -> bool {
    exists|t: int, x: int| 0 <= t < m && #[trigger] acks_low(r, t, s, x) && bears(r.at(t).fl[s][x].frames, Claim::Crypto { at: o as int })
}

pub open spec fn low_heard(r: LdRun, s: int, c: SendStream) -> bool {
    forall|o: nat| #[trigger] c.ackd(o) ==> took_low(r, r.steps.len() as int, s, o)
}

/// What the CRYPTO contexts of the Initial and the Handshake space count as acknowledged was.
#[verifier::opaque]
pub open spec fn crypt(i: SendStream, h: SendStream, r: LdRun) -> bool {
    low_heard(r, 0, i) && low_heard(r, 1, h)
}

pub open spec fn conn_crypt(v: SpecConn) -> bool {
    crypt(v.crypto.ctx_i, v.crypto.ctx_h, v.ld)
}

/// A handshake level's CRYPTO bytes are held in a stream that ends in no reset and no end (RFC 9000 §19.6), and while its space is live
/// all that was written may go, with no flow control (§7.5), and it is at most the queue's capacity.
pub open spec fn level_sound(c: SendStream, live: bool) -> bool {
    c.wf() && (live ==> {
        &&& c.reset_spec() is None && !c.fin_written_spec()
        &&& c.flush_point() == c.all_written().len() && c.max_spec() == wire::varint::VARINT_MAX
        &&& c.all_written().len() <= crate::send_stream::CRYPTO_SEND_CAP
    })
}

/// ... so of both levels of the handshake; and the Handshake level's context holds what TLS wrote there, by which its keys are told
/// (`v_hs_keyed`).
pub open spec fn ctx_sound(v: SpecConn) -> bool {
    level_sound(v.crypto.ctx_i, v.live.live_i) && level_sound(v.crypto.ctx_h, v.live.live_h) && v.tls_out.h == v.crypto.ctx_h.all_written()
}

/// Each byte of the CRYPTO frames `fs` is acknowledged in space `s`.
#[verifier::opaque]
pub open spec fn rec_heard(r: LdRun, s: int, fs: Seq<RecFrame>) -> bool {
    forall|o: nat| bears(fs, Claim::Crypto { at: o as int }) ==> #[trigger] took_low(r, r.steps.len() as int, s, o)
}

/// Each byte of `d`, a CRYPTO frame, is.
#[verifier::opaque]
pub open spec fn piece_heard(r: LdRun, s: int, d: RecFrame) -> bool {
    d matches RecFrame::Crypto { off, len } ==> forall|o: nat| off <= o < off + len ==> #[trigger] took_low(r, r.steps.len() as int, s, o)
}

/// Nothing is acknowledged.
pub proof fn lemma_crypt_none(i: SendStream, h: SendStream, r: LdRun)
    requires
        forall|o: nat| !#[trigger] i.ackd(o),
        forall|o: nat| !#[trigger] h.ackd(o),
    ensures
        crypt(i, h, r),
{
    reveal(crypt);
}

/// No more counts as acknowledged, and the history goes on.
pub proof fn lemma_crypt_on(i: SendStream, h: SendStream, r: LdRun, i2: SendStream, h2: SendStream, r2: LdRun)
    requires
        crypt(i, h, r),
        r2.grew(r),
        forall|o: nat| #[trigger] i2.ackd(o) ==> i.ackd(o),
        forall|o: nat| #[trigger] h2.ackd(o) ==> h.ackd(o),
    ensures
        crypt(i2, h2, r2),
{
    reveal(crypt);
    assert forall|o: nat| #[trigger] i2.ackd(o) implies took_low(r2, r2.steps.len() as int, 0, o) by {
        assert(i.ackd(o));
        lemma_took_more(r, r2, 0, o);
    }
    assert forall|o: nat| #[trigger] h2.ackd(o) implies took_low(r2, r2.steps.len() as int, 1, o) by {
        assert(h.ackd(o));
        lemma_took_more(r, r2, 1, o);
    }
}

/// ... said of a step: it keeps `crypt`.
pub proof fn lemma_crypt_step(i: SendStream, h: SendStream, r: LdRun, i2: SendStream, h2: SendStream, r2: LdRun)
    requires
        r2.grew(r),
        forall|o: nat| #[trigger] i2.ackd(o) ==> i.ackd(o),
        forall|o: nat| #[trigger] h2.ackd(o) ==> h.ackd(o),
    ensures
        crypt(i, h, r) ==> crypt(i2, h2, r2),
{
    if crypt(i, h, r) {
        lemma_crypt_on(i, h, r, i2, h2, r2);
    }
}

/// ... of steps of loss recovery alone, as each of its relations says them.
pub proof fn lemma_crypt_ran(i: SendStream, h: SendStream, r: LdRun, r2: LdRun)
    requires
        r2.grew(r) || ld_dry(r, r2) || ld_unloaded(r, r2) || (exists|mad: u64| #[trigger] ld_sent(r, r2, mad)) || (exists|c: LdCause| #[trigger] ld_by(r, r2, c))
            || ld_marked(r, r2),
    ensures
        crypt(i, h, r) ==> crypt(i, h, r2),
{
    reveal(ld_dry);
    reveal(ld_unloaded);
    reveal(ld_sent);
    reveal(ld_by);
    reveal(ld_marked);
    lemma_crypt_step(i, h, r, i, h, r2);
}

/// ... of an ACK frame.
pub proof fn lemma_crypt_ack(i: SendStream, h: SendStream, r: LdRun, r2: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64)
    requires
        ld_ack(r, r2, k, a, now, mad),
    ensures
        crypt(i, h, r) ==> crypt(i, h, r2),
{
    reveal(ld_ack);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, r2, LdCause::Ack { k, a, now, q, mad }) && did_one(r, m, LdAct::Named { k, largest: a.largest });
    lemma_crypt_did(i, h, r, m, LdAct::Named { k, largest: a.largest });
    lemma_crypt_ran(i, h, m, r2);
}

/// ... of one step.
pub proof fn lemma_crypt_did(i: SendStream, h: SendStream, r: LdRun, r2: LdRun, act: LdAct)
    requires
        did_one(r, r2, act),
    ensures
        crypt(i, h, r) ==> crypt(i, h, r2),
{
    assert(r2.grew(r)) by {
        reveal(LdRun::grew);
        assert(r2.steps.subrange(0, r.steps.len() as int) =~= r.steps);
    }
    lemma_crypt_step(i, h, r, i, h, r2);
}

/// A piece acknowledged in space `s`.
pub proof fn lemma_crypt_took(i: SendStream, h: SendStream, r: LdRun, i2: SendStream, h2: SendStream, s: int, off: nat, end: nat)
    requires
        crypt(i, h, r),
        forall|o: nat| #[trigger] i2.ackd(o) ==> i.ackd(o) || s == 0 && off <= o < end,
        forall|o: nat| #[trigger] h2.ackd(o) ==> h.ackd(o) || s == 1 && off <= o < end,
        forall|o: nat| off <= o < end ==> #[trigger] took_low(r, r.steps.len() as int, s, o),
    ensures
        crypt(i2, h2, r),
{
    reveal(crypt);
}

/// Frame `j` of a record whose bytes are acknowledged.
pub proof fn lemma_rec_piece(r: LdRun, s: int, fs: Seq<RecFrame>, j: int)
    requires
        rec_heard(r, s, fs),
        0 <= j < fs.len(),
    ensures
        piece_heard(r, s, fs[j]),
{
    reveal(piece_heard);
    reveal(rec_heard);
}

pub proof fn lemma_took_more(o: LdRun, n: LdRun, s: int, b: nat)
    requires
        n.grew(o),
        took_low(o, o.steps.len() as int, s, b),
    ensures
        took_low(n, n.steps.len() as int, s, b),
{
    reveal(took_low);
    reveal(LdRun::grew);
    let m = o.steps.len() as int;
    let f = Claim::Crypto { at: b as int };
    let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_low(o, t, s, x) && bears(o.at(t).fl[s][x].frames, f);
    assert forall|i: int| 0 <= i < m implies n.steps[i] == o.steps[i] by {
        assert(n.steps.subrange(0, m)[i] == n.steps[i]);
    }
    assert(n.at(t) == o.at(t));
    assert(acks_low(n, t, s, x));
}

/// Of the acknowledged records in the backlog after `m` steps, each was acknowledged by one of them (`ld_held::lemma_backlog_acked`, of any
/// space).
#[verifier::spinoff_prover]
proof fn lemma_backlog_took(r: LdRun, m: int, i: int, j: int, b: nat)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= i < r.at(m).v.backlog.len(),
        !r.at(m).v.backlog[i].lost,
        0 <= j < r.at(m).v.backlog[i].records.len(),
        bears(r.at(m).v.backlog[i].records[j].frames, Claim::Crypto { at: b as int }),
    ensures
        took_low(r, m, r.at(m).v.backlog[i].space as int, b),
    decreases m,
{
    if m > 0 {
        let (a, act, w) = (r.at(m - 1), r.steps[m - 1].act, r.at(m).v);
        let s = w.backlog[i].space as int;
        lemma_at_shape(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        let v = a.v;
        // the batch in the step before
        let i0 = if act is Pump && w.backlog.len() < v.backlog.len() { i + 1 } else { i };
        if i0 < v.backlog.len() {
            assert(w.backlog[i].records == v.backlog[i0].records && w.backlog[i].lost == v.backlog[i0].lost && w.backlog[i].space
                == v.backlog[i0].space);
            lemma_backlog_took(r, m - 1, i0, j, b);
            reveal(took_low);
            let (t, x) = choose|t: int, x: int| 0 <= t < m - 1 && #[trigger] acks_low(r, t, s, x)
                && bears(r.at(t).fl[s][x].frames, Claim::Crypto { at: b as int });
            assert(acks_low(r, t, s, x));
        } else {
            assert(act is Acked);
            let (k, x0) = (act->Acked_k, act->Acked_i);
            assert(sp(k) == s);
            assert(w.backlog[i].records[j] == a.fl[s][x0 + j]);
            assert(acks_low(r, m - 1, s, x0 + j));
            reveal(took_low);
        }
    } else {
        lemma_at_shape(r, 0);
    }
}

/// What a report says is acknowledged is, by the history with the report in it too.
pub proof fn lemma_report_took(o: LdRun, n: LdRun, act: LdAct)
    requires
        ld_ok(o),
        did_one(o, n, act),
        act is Pump,
    ensures
        n.grew(o),
        pump_report(o.now_state().v) matches Some((lost, r)) ==> !lost ==> rec_heard(n, o.now_state().v.backlog[0].space as int, r.frames),
{
    let m = o.steps.len() as int;
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_at_shape(o, m);
    if let Some((lost, r)) = pump_report(o.now_state().v) {
        if !lost {
            let b = o.now_state().v.backlog[0];
            reveal(rec_heard);
            assert forall|p: nat| bears(r.frames, Claim::Crypto { at: p as int }) implies #[trigger] took_low(n, n.steps.len() as int, b.space as int, p) by {
                assert(b.next < b.records.len());
                lemma_backlog_took(o, m, 0, b.next as int, p);
                lemma_took_more(o, n, b.space as int, p);
            }
        }
    }
}

/// What the invariant refuses: a connection that counts a byte of its Initial flight as acknowledged though no packet that carried it was.
pub proof fn lemma_uncrypt_rejects(v: SpecConn, o: nat)
    requires
        v.crypto.ctx_i.ackd(o),
        !took_low(v.ld, v.ld.steps.len() as int, 0, o),
    ensures
        !conn_crypt(v),
{
    reveal(crypt);
}

} // verus!
