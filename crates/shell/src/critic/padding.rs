//! PADDING puts a packet in flight (RFC 9002 §2). `master::pkt_of` counts what `SpecOutPacket::padding` says, so a PADDING entry among a packet's
//! frames went uncounted: a packet of an ACK and PADDING so written passed the window (§7), the burst limit (§7.7) and every sum of the bytes in
//! flight. `frame_ok` refuses that entry now, and `pads_counted` has it of the server's own lives.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::in_flight;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// (fixed) A datagram with PADDING among the frames of a packet.
pub proof fn lemma_padding_frame_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] is Padding,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
        assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
        assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, ps[j].frames[i]));
    }
}

/// A packet in flight that the statement does not count has PADDING among its frames.
proof fn lemma_uncounted_pads(p: SpecOutPacket, t: u64, to: Addr) -> (i: int)
    requires
        in_flight(p),
        !pkt_of(t, to, p).counts,
    ensures
        0 <= i < p.frames.len(),
        p.frames[i] is Padding,
{
    assert(quic::api_spec::ld_sent::elic(p) == eliciting(p.frames));
    choose|i: int| 0 <= i < p.frames.len() && #[trigger] p.frames[i] is Padding
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-2
//# Packets are considered in flight when they are ack-eliciting or
//# contain a PADDING frame
/// (fixed) So no packet may go that is in flight and that `pkts`, `ps_flight` and `flight_bytes` do not count.
pub proof fn lemma_flight_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        in_flight(ps[j]),
        !pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[j]).counts,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    let i = lemma_uncounted_pads(ps[j], ev_now(h[at]), ev_peer(h[at]));
    lemma_padding_frame_rejects(h, cfg, l, a, at, ps, gens, j, i);
}

proof fn lemma_one_pads(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        no_pad_frame(ps),
{
    assert(sent_allowed(h, cfg, l, a, at, ps, gens));
    assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies !((#[trigger] ps[j].frames[i]) is Padding) by {
        if ps[j].frames[i] is Padding {
            lemma_padding_frame_rejects(h, cfg, l, a, at, ps, gens, j, i);
        }
    }
}

/// A life that is `life_ok` has it.
pub proof fn lemma_life_pads(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        pads_counted(l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> no_pad_frame(ps)) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            assert(act_ok(h, cfg, l, l.acts.take(n), l.acts[n]));
            lemma_one_pads(h, cfg, l, l.acts.take(n), at, ps, gens);
        }
    }
}

/// (fixed) What is proved of the server refuses it too: a life that sent a packet in flight and not counted.
pub proof fn lemma_flight_unproved_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, ps, .. } && 0 <= j < ps.len() && in_flight(ps[j]) && !pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[j]).counts,
    ensures
        !accounts_proved(h, cfg, ls),
{
    if pads_counted(ls[k]) {
        let (at, ps) = (ls[k].acts[n]->Sent_at, ls[k].acts[n]->Sent_ps);
        let i = lemma_uncounted_pads(ps[j], ev_now(h[at]), ev_peer(h[at]));
        assert(no_pad_frame(ps));
        assert(!(ps[j].frames[i] is Padding));
    }
}

} // verus!
