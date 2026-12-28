//! What of `master::sent_allowed` a datagram has because the connection behind it (`stand::stood`) gave it by one `poll_transmit`
//! (`quictls::polled`): when, how large, one packet a level under one connection ID, each a packet that can be protected, and
//! HANDSHAKE_DONE only of a handshake that is complete. `act_ok::sent_left` is what is left (docs/areas/cl-actok.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::master::*;
use crate::outs::*;
use crate::stand::*;
use crate::exact::lives_are;
use crate::strip::{is_rec, same_life};
use crate::theorem::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::*;
use quic::payload::{ack_eliciting, PacketKind};
use quic::protect::protect_ok;
use quictls::api_spec::qs_gone::timer_told;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

// =====================================================================================================================
// The clauses
// =====================================================================================================================

/// Of the frame `f` in a packet of kind `k`, sent after the acts `a`.
pub open spec fn frame_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, f: SpecFrame) -> bool {
    f is HandshakeDone ==> k is OneRtt && hs_complete(h, cfg, l, a)
}

/// The datagram `h[at]` holding `ps`, sent after the acts `a`.
#[verifier::opaque]
pub open spec fn dgram_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let d = ev_data(h[at]);
    &&& 0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a)
    &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    &&& d.len() <= MAX_DATAGRAM && d.len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size
    &&& (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> d.len()
        >= MIN_INITIAL_DATAGRAM
    &&& forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j])
    &&& forall|i: int, j: int| 0 <= i < j < ps.len() ==> (#[trigger] ps[i]).kind != (#[trigger] ps[j]).kind && ps[i].dcid == ps[j].dcid
    &&& forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() ==> frame_known(h, cfg, l, a, ps[j].kind, #[trigger] ps[j].frames[x])
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_known(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_known(h, cfg, l, l.acts.take(n), at, ps))
}

// =====================================================================================================================
// From the poll
// =====================================================================================================================

/// What quic ensures of the datagram polled, as far as this file needs it.
#[verifier::opaque]
spec fn poll_known(o: SpecConn, c: SpecConn, d: SpecOutDatagram) -> bool {
    &&& forall|j: int| 0 <= j < d.packets.len() ==> protect_ok(#[trigger] d.packets[j])
    &&& forall|i: int, j: int| 0 <= i < j < d.packets.len() ==> (#[trigger] d.packets[i]).kind != (#[trigger] d.packets[j]).kind && d.packets[i].dcid
        == d.packets[j].dcid
    &&& forall|j: int, x: int| 0 <= j < d.packets.len() && 0 <= x < d.packets[j].frames.len() ==> (#[trigger] d.packets[j].frames[x] is HandshakeDone
        ==> d.packets[j].kind is OneRtt && o.v_live(PacketKind::OneRtt) && !(o.v_phase_spec() is Closing))
    &&& has_eliciting_initial(d.packets) ==> out_datagram_len(d) == 1200
}

#[verifier::spinoff_prover]
proof fn lemma_poll_known(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_gave(o, c, now, d),
    ensures
        poll_known(o, c, d),
{
    hide(protect_ok);
    hide(out_packet_wf);
    reveal(poll_gave);
    lemma_poll_parts(o, c, now, d);
    lemma_unfold_v_transmit_ok(o, c, d);
    reveal(one_a_level);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    assert forall|j: int| 0 <= j < d.packets.len() implies protect_ok(#[trigger] d.packets[j]) by {
        assert(d.packets[j].pn < pn_end(d.packets[j].kind));
        quic::protect::lemma_wf_protect_ok(d.packets[j], c.v_sent(d.packets[j].kind).largest_acked_spec());
    }
    assert forall|j: int, x: int| 0 <= j < d.packets.len() && 0 <= x < d.packets[j].frames.len() implies (#[trigger] d.packets[j].frames[x] is HandshakeDone
        ==> d.packets[j].kind is OneRtt && o.v_live(PacketKind::OneRtt) && !(o.v_phase_spec() is Closing)) by {
        if d.packets[j].frames[x] is HandshakeDone {
            lemma_done_kind(d.packets[j], c.v_sent(d.packets[j].kind).largest_acked_spec(), x);
        }
    }
    reveal(poll_known);
}

proof fn lemma_done_kind(p: SpecOutPacket, la: Option<u64>, x: int)
    requires
        out_packet_wf(p, la),
        0 <= x < p.frames.len(),
        p.frames[x] is HandshakeDone,
    ensures
        p.kind is OneRtt,
{
    assert(quic::payload::frame_permitted(spec_frame_type(p.frames[x]), p.kind));
}

/// The conjuncts of the poll that this file reads.
#[verifier::spinoff_prover]
proof fn lemma_poll_parts(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, c, now, Some(d)),
    ensures
        v_transmit_ok(o, c, d),
        initial_padded(d),
        o.v_phase_spec() is Closing ==> only_close(d),
        v_same_dcid(d),
        forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).pn < pn_end(d.packets[i].kind),
        c.live == o.live,
{
    hide(v_transmit_ok);
    hide(initial_padded);
    hide(only_close);
    hide(v_same_dcid);
}

/// The step that sent `out` sent all its packets, bytes and all.
#[verifier::spinoff_prover]
pub proof fn lemma_step_len(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        out.len() == out_datagram_len(last_dgram(new)),
        timer_told(old),
{
    reveal(transmit_step);
    reveal(quictls::api_spec::qs_sealed::tx_sealed);
}

/// A connection that polled out a HANDSHAKE_DONE was open with its handshake complete.
#[verifier::spinoff_prover]
proof fn lemma_live_done(old: SpecQuicServer, o: SpecConn, now: u64)
    requires
        poll_from(old.h3s.conn, o, now),
        timer_told(old),
        o.v_live(PacketKind::OneRtt),
        !(o.v_phase_spec() is Closing),
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
    ensures
        old.tls.hs.phase is Complete,
{
    reveal(poll_from);
    reveal(timer_told);
}

// =====================================================================================================================
// One datagram of a life
// =====================================================================================================================

/// What the peer lets us send is no less than 1200 bytes a datagram.
proof fn lemma_their_max(ev: Seq<tls::flight::SpecTlsEvent>)
    ensures
        their_tp(ev).max_udp_payload_size >= 1200,
{
    if let Some(b) = peer_params(ev) {
        quic::tp::theorem_peer_tp_wf(b);
    }
}

/// The padding clause, in the master's words.
proof fn lemma_padded_said(ps: Seq<SpecOutPacket>)
    ensures
        (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> has_eliciting_initial(ps),
{
    if exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames);
        let j = choose|j: int| 0 <= j < ps[i].frames.len() && ack_eliciting(spec_frame_type(#[trigger] ps[i].frames[j]));
        assert(ack_eliciting(spec_frame_type(ps[i].frames[j])));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_dgram_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
    ensures
        dgram_known(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps),
{
    hide(tls);
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    reveal(stood);
    let (now, d) = (ev_now(h[at]), last_dgram(q));
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    lemma_step_len(o, now, q, p, ev_data(h[at]));
    lemma_poll_known(c, q.h3s.conn, now, d);
    reveal(poll_known);
    lemma_their_max(tls(h, cfg, l, a).1);
    lemma_padded_said(ps);
    assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_known(h, cfg, l, a, ps[j].kind, #[trigger] ps[j].frames[x]) by {
        if ps[j].frames[x] is HandshakeDone {
            lemma_polls_phase(c, q.h3s.conn, now, d);
            lemma_live_done(o, c, now);
            crate::heard_fold::lemma_hs_done(h, cfg, l, a, o);
        }
    }
    reveal(dgram_known);
}

/// Only a connection open or closing sends.
#[verifier::spinoff_prover]
proof fn lemma_polls_phase(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_gave(o, c, now, d),
    ensures
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
{
    reveal(poll_gave);
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

/// Of packet `j`, and of its frame `x`.
pub proof fn lemma_known_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, j: int)
    requires
        dgram_known(h, cfg, l, a, at, ps),
        0 <= j < ps.len(),
    ensures
        protect_ok(ps[j]),
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind && ps[i].dcid == ps[j].dcid,
{
    hide(protect_ok);
    reveal(dgram_known);
}

pub proof fn lemma_known_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, j: int, x: int)
    requires
        dgram_known(h, cfg, l, a, at, ps),
        0 <= j < ps.len(),
        0 <= x < ps[j].frames.len(),
    ensures
        frame_known(h, cfg, l, a, ps[j].kind, ps[j].frames[x]),
{
    hide(protect_ok);
    reveal(dgram_known);
}

#[verifier::spinoff_prover]
pub proof fn lemma_before_blind(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        alike(l, m, a, b),
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at),
    ensures
        forall|i: int| 0 <= i < b.len() ==> before(#[trigger] b[i], at),
{
    assert forall|i: int| 0 <= i < b.len() implies before(#[trigger] b[i], at) by {
        if !is_rec(b[i]) {
            let n = lemma_act_in(b, a, i);
            assert(before(a[n], at));
        }
    }
}

/// The clauses read none of loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_known_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        alike(l, m, a, b),
        dgram_known(h, cfg, l, a, at, ps),
    ensures
        dgram_known(h, cfg, m, b, at, ps),
{
    hide(protect_ok);
    hide(tls);
    hide(before);
    hide(alike);
    reveal(dgram_known);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_before_blind(l, m, a, b, at);
    assert(hs_complete(h, cfg, l, a) == hs_complete(h, cfg, m, b));
    assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_known(h, cfg, m, b, ps[j].kind, #[trigger] ps[j].frames[x]) by {
        assert(frame_known(h, cfg, l, a, ps[j].kind, ps[j].frames[x]));
    }
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        dgrams_known(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_known(h, cfg, l, l.acts.take(n), at, ps)) by {
        if l.acts[n] is Sent {
            let (s, o, q, p) = lemma_stood(h, cfg, run, units, ls, j, n);
            lemma_dgram_known(h, cfg, l, n, s, o, q, p);
        }
    }
    reveal(dgrams_known);
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_known(h, cfg, l),
    ensures
        dgrams_known(h, cfg, m),
{
    reveal(dgrams_known);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_known(h, cfg, m, m.acts.take(i), at, ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_known_blind(h, cfg, l, m, l.acts.take(n), m.acts.take(i), at, ps);
        }
    }
}

} // verus!
