//! `master::causes_kept` is what `frame_ok` asks of ACK and RETIRE_CONNECTION_ID frames but for a 1-RTT ACK's delay, read over the whole
//! life: a life that is `life_ok` has it. It refuses an ACK of a packet not opened, a life that leaves the packet out, and a made-up
//! RETIRE_CONNECTION_ID.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_ok_caused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is Ack || f is RetireConnectionId,
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
    ensures
        frame_caused(a, frames_in(h, a), k, f),
{
}

#[verifier::spinoff_prover]
proof fn lemma_one_caused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        frame_caused(a, frames_in(h, a), ps[j].kind, ps[j].frames[i]),
{
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
    if f is Ack || f is RetireConnectionId {
        lemma_ok_caused(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f);
    }
}

/// A life that is `life_ok` has the causes of its frames.
pub proof fn lemma_life_causes(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        causes_kept(h, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_caused(h, l.acts.take(n), ps)) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies frame_caused(
                a,
                frames_in(h, a),
                ps[j].kind,
                #[trigger] ps[j].frames[i],
            ) by {
                lemma_one_caused(h, cfg, l, a, at, ps, gens, j, i);
            }
        }
    }
}

/// An ACK of a packet that no act before it opened, whether it never came or its act was left out, is refused.
pub proof fn lemma_ack_of_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, pn: u64)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches SpecFrame::Ack(x)
            && ack_contains(x, pn)) && !was_opened(ls[k].acts.take(n), ps[j].kind, pn),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if causes_kept(h, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_caused(h, ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(frame_caused(ls[k].acts.take(n), frames_in(h, ls[k].acts.take(n)), ps[j].kind, f));
    }
}

/// A connection ID retired that the client neither gave nor told us to retire is refused.
pub proof fn lemma_retire_of_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, q: u64)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        q != 0,
        forall|x: int| 0 <= x < frames_in(h, ls[k].acts.take(n)).len() ==> !((#[trigger] frames_in(h, ls[k].acts.take(n))[x]).f is NewConnectionId),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && ps[j].frames[i]
            == SpecFrame::RetireConnectionId(q),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if causes_kept(h, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_caused(h, ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(frame_caused(ls[k].acts.take(n), frames_in(h, ls[k].acts.take(n)), ps[j].kind, f));
    }
}

} // verus!
