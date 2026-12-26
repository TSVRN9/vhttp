//! `master::echoes_kept` is what `frame_ok` asks of each PATH_RESPONSE frame, read over the whole life: a life that is `life_ok` has it. It
//! refuses a response with no challenge from its address left to answer (RFC 9000 §8.2.2).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_ok_echo(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is PathResponse,
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
    ensures
        times_at(s, f, to) < times_at(frames_in(h, a), SpecFrame::PathChallenge(f->PathResponse_0), to),
{
}

#[verifier::spinoff_prover]
proof fn lemma_one_echo(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ps[j].frames[i] matches SpecFrame::PathResponse(y) ==> times_at(
            sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
            SpecFrame::PathResponse(y),
            ev_peer(h[at]),
        ) < times_at(frames_in(h, a), SpecFrame::PathChallenge(y), ev_peer(h[at])),
{
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
    if f is PathResponse {
        lemma_ok_echo(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f);
    }
}

/// A life that is `life_ok` answered each challenge once at most, and where it came from.
pub proof fn lemma_life_echoes(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        echoes_kept(h, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies echoes_ok(h, l.acts.take(n), #[trigger] l.acts[n]) by {
        reveal(echoes_ok);
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies ((#[trigger] ps[j].frames[i]) matches
                SpecFrame::PathResponse(y) ==> times_at(sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), SpecFrame::PathResponse(y),
                ev_peer(h[at])) < times_at(frames_in(h, a), SpecFrame::PathChallenge(y), ev_peer(h[at]))) by {
                lemma_one_echo(h, cfg, l, a, at, ps, gens, j, i);
            }
        }
    }
}

/// A response that nothing from its address asks for, or whose challenges were all answered there, is refused.
pub proof fn lemma_echo_again_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches
            SpecFrame::PathResponse(y) && times_at(sent_before(h, ls[k].acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i),
            SpecFrame::PathResponse(y), ev_peer(h[at])) >= times_at(frames_in(h, ls[k].acts.take(n)), SpecFrame::PathChallenge(y), ev_peer(h[at]))),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if echoes_kept(h, ls[k]) {
        reveal(echoes_ok);
        assert(echoes_ok(h, ls[k].acts.take(n), ls[k].acts[n]));
    }
}

} // verus!
