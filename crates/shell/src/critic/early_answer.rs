//! A PATH_RESPONSE got before its PATH_CHALLENGE was sent answers nothing (RFC 9000 §8.2.3, "sent in a previous PATH_CHALLENGE
//! frame"; docs/rca/2026-12-30-an-answer-before-its-challenge.md). The statement once counted it.
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use crate::theorem::Addr;
use vstd::prelude::*;

verus! {

/// Act `n` sent `x` one frame, a PATH_CHALLENGE with `d`. All the responses with `d` came before it: the challenge waits, however
/// many they were. One that comes after it answers it.
pub proof fn lemma_answer_before_challenge_rejects(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>)
    requires
        a[n] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == x && frames_of(0, x, ps).len() == 1 && frames_of(0, x, ps)[0].f
            == SpecFrame::PathChallenge(d),
    ensures
        times_in(frames_in(h, a), SpecFrame::PathResponse(d)) == times_in(frames_in(h, a.take(n)), SpecFrame::PathResponse(d))
            ==> !challenged(h, a, n, x, true) && challenged(h, a, n, x, false),
        times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > times_in(frames_in(h, a.take(n)), SpecFrame::PathResponse(d))
            ==> challenged(h, a, n, x, true),
{
    let ps = a[n]->Sent_ps;
    assert(frames_of(0, x, ps)[0].f == SpecFrame::PathChallenge(d));
}

}
