//! Of the packets recovery's history sent: each is one datagram at most, so its frames' lengths fit their descriptors; and one that had a
//! STREAM frame is 1-RTT (RFC 9000 §12.4).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_caught::{all_low, sent_it};
#[cfg(verus_keep_ghost)]
use super::ld_fate::lemma_fit;
use super::ld_held::*;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_thm::{lemma_at, lemma_shaped};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
use crate::api_spec::conn_api::SpecRecord;
#[cfg(verus_keep_ghost)]
use crate::datagram::{out_packet_len, MAX_DATAGRAM};
use crate::datagram::SpecOutPacket;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{desc_spec, descs, frame_fits, lemma_frames_fit};
use crate::sent::RecFrame;

verus! {

/// What step `t` sent is among the packets sent, and no longer than a datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_in(r: LdRun, t: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= t < r.steps.len(),
        r.steps[t].act is Sent,
    ensures
        0 <= x < sents(r.steps).len(),
        sents(r.steps)[x] == (r.steps[t].act->Sent_k, r.steps[t].act->Sent_r),
        r.steps[t].act->Sent_r.size <= MAX_DATAGRAM,
{
    let n = r.steps.len() as int;
    let (k, p) = (r.steps[t].act->Sent_k, r.steps[t].act->Sent_r);
    let x = lemma_sent_at(r, t, 0, n);
    assert(r.steps.take(n) =~= r.steps);
    lemma_at(r, t);
    lemma_shaped(r, t);
    let b = r.at(t + 1);
    let fl = b.fl[sp(k)];
    assert(ld_fit(b)) by {
        reveal(ld_ok);
        assert(ld_fit(r.steps[t].to));
    }
    assert(fl[fl.len() - 1] == p);
    assert(p.size <= MAX_DATAGRAM) by {
        reveal(ld_fit);
        assert(crate::rec_link::store_link(b.v, k, fl));
    }
    x
}

/// So for each packet sent; and an Initial or Handshake one is of CRYPTO alone.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_of(r: LdRun, x: int)
    requires
        ld_ok(r),
        all_low(r),
        0 <= x < sents(r.steps).len(),
    ensures
        sents(r.steps)[x].1.size <= MAX_DATAGRAM,
        sents(r.steps)[x].0 is OneRtt || low_ok(sents(r.steps)[x].1),
{
    let n = r.steps.len() as int;
    assert(r.steps.take(n) =~= r.steps);
    assert(r.steps.take(0) =~= Seq::empty());
    assert(sents(r.steps.take(0)).len() == 0) by {
        reveal_with_fuel(sents, 1);
    }
    let t = lemma_sent_when(r, n, 0, x);
    let _ = lemma_sent_in(r, t);
    assert(sends_low(r.steps[t].act)) by {
        reveal(all_low);
    }
}

/// The descriptor of a frame of `fs` is among theirs.
pub proof fn lemma_desc_in(fs: Seq<SpecFrame>, i: int, g: RecFrame)
    requires
        0 <= i < fs.len(),
        desc_spec(fs[i]) == Some(g),
    ensures
        descs(fs).contains(g),
    decreases fs.len(),
{
    let (d, e) = (descs(fs), descs(fs.drop_last()));
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_desc_in(fs.drop_last(), i, g);
        let j = choose|j: int| 0 <= j < e.len() && e[j] == g;
        assert(d[j] == g);
    } else {
        assert(d[e.len() as int] == g);
    }
}

/// The frames of a packet no longer than a datagram fit their descriptors.
pub proof fn lemma_packet_fits(p: SpecOutPacket)
    requires
        out_packet_len(p) <= MAX_DATAGRAM,
    ensures
        forall|i: int| 0 <= i < p.frames.len() ==> frame_fits(#[trigger] p.frames[i]),
{
    lemma_frames_fit(p.frames);
}

} // verus!
