//! `fits_run::all_fits`, the clause of `recovery_proved` for the congestion window (RFC 9002 §7): `life_ok` asks no less, so it adds nothing
//! to the master theorem, and it refuses a datagram that goes past the window with no probe owed.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::act_ok::act_fine;
#[cfg(verus_keep_ghost)]
use crate::fits_run::all_fits;
#[cfg(verus_keep_ghost)]
use crate::home_fits::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::stay_sent::windows_fit;
use crate::theorem::*;
use quic::api::recovery::BURST;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// `losses_counted` has no packet lost left out of the window.
#[verifier::spinoff_prover]
proof fn lemma_counted_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        losses_counted(h, cfg, l, a),
    ensures
        none_kept(h, cfg, l, a),
{
    hide(persistent_seen);
    hide(persisted);
    hide(uncounted);
    hide(pkts);
    hide(is_lost);
}

/// Of one datagram: its window, and the burst limit.
#[verifier::opaque]
spec fn window_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    losses_counted(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd && burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST
        || probes(h, a) > 0 && can_probe(ps)
}

#[verifier::spinoff_prover]
proof fn lemma_let_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        weighs_any(h, at, ps) ==> window_let(h, cfg, l, a, ev_peer(h[at]), ps),
{
    reveal(window_let);
}

#[verifier::spinoff_prover]
proof fn lemma_window_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, at: int, ps: Seq<SpecOutPacket>)
    requires
        window_let(h, cfg, l, a, to, ps),
    ensures
        fits_in(h, cfg, l, to, a, at, ps),
{
    hide(losses_counted);
    hide(none_kept);
    reveal(window_let);
    if losses_counted(h, cfg, l, a) {
        lemma_counted_kept(h, cfg, l, a);
    }
}

/// ... and that it goes to an address a packet came from.
#[verifier::spinoff_prover]
proof fn lemma_let_peer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        exists|i: int| 0 <= i < a.len() && came_from(h, #[trigger] a[i], ev_peer(h[at])),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == ev_peer(h[at]) || a[i] is Refused
        && ev_peer(h[a[i]->Refused_at]) == ev_peer(h[at]));
    assert(came_from(h, a[i], ev_peer(h[at])));
}

/// ... and that it says no stream data again.
#[verifier::spinoff_prover]
proof fn lemma_let_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len(),
    ensures
        crate::hushed::says_new(h, a, ps[j].frames[i]),
{
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    lemma_packet_new(h, cfg, l, a, now, to, ps, gens_at(gens, j), j, i);
}

/// A frame of a packet allowed says no stream data again.
#[verifier::spinoff_prover]
proof fn lemma_packet_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, g: Seq<nat>, j: int, i: int)
    requires
        packet_allowed(h, cfg, l, a, now, to, ps, g, j),
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len(),
    ensures
        crate::hushed::says_new(h, a, ps[j].frames[i]),
{
    let s = sent_before(h, a, now, to, ps, j, i);
    assert(frame_ok(h, cfg, l, a, s, ps[j].kind, ps[j].pn, to, ps[j].frames[i]));
    assert(crate::master::frames_out(h, a).is_prefix_of(s));
    lemma_frame_new(h, cfg, l, a, s, ps[j].kind, ps[j].pn, to, ps[j].frames[i]);
}

/// A frame allowed after the frames `s` says no stream data again.
#[verifier::spinoff_prover]
proof fn lemma_frame_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<crate::master::Fr>, k: quic::payload::PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
        crate::master::frames_out(h, a).is_prefix_of(s),
    ensures
        crate::hushed::says_new(h, a, f),
{
    if let SpecFrame::ResetStream { stream_id, final_size, .. } = f {
        if crate::hushed::through_told(h, a, stream_id, final_size as nat) {
            crate::cut_let::lemma_told_through(h, a, s, stream_id, final_size as nat);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_let_hushed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        crate::hushed::hushed(h, a, ps),
{
    assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies crate::hushed::says_new(h, a, #[trigger] ps[j].frames[i]) by {
        lemma_let_new(h, cfg, l, a, at, ps, gens, j, i);
    }
    reveal(crate::hushed::hushed);
}

/// The packet of act `y` came from `to`.
spec fn came_from(h: Seq<Ev>, y: Act, to: Addr) -> bool {
    match y {
        Act::Opened { at, .. } | Act::Refused { at, .. } => ev_peer(h[at]) == to,
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, i: int)
    requires
        act_fine(h, cfg, l, i),
        one_address(h, l, x),
        0 <= i < l.acts.len(),
    ensures
        act_fits(h, cfg, l, x, l.acts.take(i), l.acts[i]),
{
    hide(act_ok);
    reveal(act_fine);
    reveal(act_fits);
    let a = l.acts.take(i);
    if let Act::Sent { at, ps, gens } = l.acts[i] {
        lemma_let_window(h, cfg, l, a, at, ps, gens);
        if weighs_any(h, at, ps) {
            lemma_window_fits(h, cfg, l, a, ev_peer(h[at]), at, ps);
        }
        lemma_let_hushed(h, cfg, l, a, at, ps, gens);
        lemma_let_peer(h, cfg, l, a, at, ps, gens);
        let m = choose|m: int| 0 <= m < a.len() && came_from(h, #[trigger] a[m], ev_peer(h[at]));
        assert(a[m] == l.acts[m]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_each_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        forall|n: int| 0 <= n < l.acts.len() ==> #[trigger] act_fine(h, cfg, l, n),
{
    hide(act_ok);
    reveal(act_fine);
    assert forall|n: int| 0 <= n < l.acts.len() implies #[trigger] act_fine(h, cfg, l, n) by {
        assert(act_ok(h, cfg, l, l.acts.take(n), l.acts[n]));
    }
}

/// The clause asks nothing `life_ok` does not.
#[verifier::spinoff_prover]
pub proof fn lemma_life_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        windows_fit(h, cfg, l),
{
    hide(life_ok);
    hide(one_address);
    lemma_each_fine(h, cfg, l);
    reveal(windows_fit);
    reveal(all_fits);
    assert forall|x: Addr, i: int| #[trigger] one_address(h, l, x) && 0 <= i < l.acts.len() implies act_fits(h, cfg, l, x, l.acts.take(i), #[trigger] l.acts[i]) by {
        lemma_one_fits(h, cfg, l, x, i);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// A datagram that goes past the window while no probe may go is refused, of a client that stayed at one address.
pub proof fn lemma_past_window_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps) && flight_bytes(h, cfg, ls[j], ls[j].acts.take(m), x) + ps_flight(ps)
            > cc(h, ls[j].acts.take(m), x).cwnd,
        probes(h, ls[j].acts.take(m)) == 0,
    ensures
        !recovery_proved(h, cfg, ls),
{
    if all_fits(h, cfg, ls[j], x, ls[j].acts) {
        reveal(all_fits);
        reveal(act_fits);
        assert(act_fits(h, cfg, ls[j], x, ls[j].acts.take(m), ls[j].acts[m]));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// So is one that goes past the burst limit, the window however wide.
pub proof fn lemma_past_burst_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps) && burst(h, cfg, ls[j], ls[j].acts.take(m), false) + ps_flight(ps) > BURST,
        probes(h, ls[j].acts.take(m)) == 0,
    ensures
        !recovery_proved(h, cfg, ls),
{
    if all_fits(h, cfg, ls[j], x, ls[j].acts) {
        reveal(all_fits);
        reveal(act_fits);
        assert(act_fits(h, cfg, ls[j], x, ls[j].acts.take(m), ls[j].acts[m]));
    }
}

} // verus!
