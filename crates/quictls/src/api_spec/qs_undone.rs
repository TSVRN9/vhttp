//! Before the handshake completes the packets of a log carry no STREAM frame: only 1-RTT packets do (RFC 9000 §12.5), and none of
//! those is opened until then (RFC 9001 §5.7). Nor a PATH_RESPONSE frame, for the same reason.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_late::lemma_done_stays;
use super::qs_taken::*;
use super::qs_tls::*;
use crate::glue::*;
use quic::api_spec::opened::*;
use quic::frame::{lemma_stream_type_bits, spec_frame_type, SpecFrame};
#[cfg(verus_keep_ghost)]
use quic::payload::{frame_permitted, frames_received, rfc_payload, theorem_payload_received_wf};
use quic::payload::PacketKind;
use quic::aead::SpecKeyPair;
use quic::aead::SpecKeys;
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::header::rfc_header;
use quic::protect::*;
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in, rst_in};
use tls::config::SpecCertChain;

verus! {

/// No frame of `fs` is a STREAM or RESET_STREAM frame.
pub open spec fn no_data(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is Stream) && !(fs[i] is ResetStream)
}

/// The frames of a packet that opens are those its payload parses to.
#[verifier::spinoff_prover]
proof fn lemma_open_frames(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>)
    ensures
        rfc_open(pkt, kind, o, k, largest) matches Some((_, Ok(fs))) ==> frames_received(fs, kind),
{
    hide(rfc_payload);
    hide(frames_received);
    assert forall|pt: Seq<u8>| (#[trigger] rfc_payload(pt, kind)) is Ok implies frames_received(rfc_payload(pt, kind)->Ok_0, kind) by {
        theorem_payload_received_wf(pt, kind);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_opened_frames(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, p: SpecPlain)
    requires
        rfc_unprotect(b, keys, largest) matches Ok((Some(q), _)) && q == p,
    ensures
        frames_received(p.frames, p.kind),
{
    hide(rfc_open);
    hide(rfc_header);
    hide(frames_received);
    assert forall|pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, l: Option<u64>|
        ({
            let r = #[trigger] rfc_open(pkt, kind, o, k, l);
            r is Some && r->Some_0.1 is Ok
        }) implies frames_received(rfc_open(pkt, kind, o, k, l)->Some_0.1->Ok_0, kind) by {
        lemma_open_frames(pkt, kind, o, k, l);
    }
}

/// What opens under Initial or Handshake keys holds none.
#[verifier::spinoff_prover]
proof fn lemma_long_frames(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>, p: SpecPlain)
    requires
        unprotected_at(d, off, k, key, lg) matches Ok((Some(q), _)) && q == p,
        !(p.kind is OneRtt),
    ensures
        no_data(p.frames),
{
    hide(rfc_unprotect);
    lemma_opened_frames(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == space_idx(k) { Some(key) } else { None }),
        Seq::new(3, |i: int| lg),
        p,
    );
    assert forall|i: int| 0 <= i < p.frames.len() implies !(#[trigger] p.frames[i] is Stream) && !(p.frames[i] is ResetStream) by {
        assert(frame_permitted(spec_frame_type(p.frames[i]), p.kind));
        if let SpecFrame::Stream { offset, fin, .. } = p.frames[i] {
            lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_undone_frames(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int)
    requires
        0 <= n <= log.len(),
        acts_ok(cfg, tp, log),
        tls_fold(cfg, tp, log).2 is None,
        !done_at(cfg, tp, log),
    ensures
        no_data(got_frames(log.take(n), 0)),
    decreases n,
{
    hide(tls_fold);
    hide(unprotected_at);
    if n > 0 {
        let a = log.take(n - 1);
        lemma_undone_frames(cfg, tp, log, n - 1);
        assert(log.take(n).drop_last() =~= a);
        assert(log.take(n).last() == log[n - 1]);
        if let TlsCall::Got { d, off, gen, seen, p } = log[n - 1] {
            assert(got_ok(cfg, tp, a, d, off, gen, seen, p)) by {
                reveal(acts_ok);
                assert(may_follow(cfg, tp, log.take(n - 1), log[n - 1]));
            }
            reveal(got_ok);
            let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && (removed(a, d, off, seen, p.kind, key) matches Ok(
                (Some(q), _),
            ) && q == p);
            if p.kind is OneRtt {
                assert(done_at(cfg, tp, a)) by { reveal(may_take) }
                lemma_done_stays(cfg, tp, log, n - 1);
            }
            lemma_long_frames(d, off, p.kind, key, largest_got(a.take(seen as int), p.kind), p);
        }
    }
}

/// No packet of the log answers a challenge.
pub open spec fn no_answers(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() && (#[trigger] log[i]) is Got ==> unanswering(log[i]->Got_p.frames)
}

pub open spec fn unanswering(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is PathResponse)
}

#[verifier::spinoff_prover]
proof fn lemma_long_answers(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>, p: SpecPlain)
    requires
        unprotected_at(d, off, k, key, lg) matches Ok((Some(q), _)) && q == p,
        !(p.kind is OneRtt),
    ensures
        unanswering(p.frames),
{
    hide(rfc_unprotect);
    lemma_opened_frames(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == space_idx(k) { Some(key) } else { None }),
        Seq::new(3, |i: int| lg),
        p,
    );
    assert forall|i: int| 0 <= i < p.frames.len() implies !((#[trigger] p.frames[i]) is PathResponse) by {
        assert(frame_permitted(spec_frame_type(p.frames[i]), p.kind));
    }
}

/// Nor does a packet opened before the handshake is complete answer a PATH_CHALLENGE.
#[verifier::spinoff_prover]
pub proof fn lemma_undone_answers(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    requires
        acts_ok(cfg, tp, log),
        tls_fold(cfg, tp, log).2 is None,
        !done_at(cfg, tp, log),
    ensures
        no_answers(log),
{
    hide(tls_fold);
    hide(unprotected_at);
    assert forall|n: int| 0 <= n < log.len() && (#[trigger] log[n]) is Got implies unanswering(log[n]->Got_p.frames) by {
        if let TlsCall::Got { d, off, gen, seen, p } = log[n] {
            let a = log.take(n);
            assert(got_ok(cfg, tp, a, d, off, gen, seen, p)) by {
                reveal(acts_ok);
                assert(may_follow(cfg, tp, log.take(n), log[n]));
            }
            reveal(got_ok);
            let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && (removed(a, d, off, seen, p.kind, key) matches Ok(
                (Some(q), _),
            ) && q == p);
            if p.kind is OneRtt {
                assert(done_at(cfg, tp, a)) by { reveal(may_take) }
                lemma_done_stays(cfg, tp, log, n);
            }
            lemma_long_answers(d, off, p.kind, key, largest_got(a.take(seen as int), p.kind), p);
        }
    }
}

/// So nothing of a stream came.
pub proof fn lemma_no_chunks(fs: Seq<SpecFrame>, x: u64)
    requires
        no_data(fs),
    ensures
        chunks_in(fs, x) =~= Seq::empty(),
        forall|n: nat| !fin_in(fs, x, n),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let e = fs.drop_last();
        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i] is Stream) && !(e[i] is ResetStream) by {
            assert(e[i] == fs[i]);
        }
        lemma_no_chunks(e, x);
        assert(!(fs[fs.len() - 1] is Stream));
    }
}

} // verus!
