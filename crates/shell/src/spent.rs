//! No datagram leaves a connection of which some packet number space in use can number or seal no packet more (master clause D4, the part
//! that `master::room_kept` leaves: a space the datagram has no packet of). RFC 9001 §6.6: such a connection stops, and gives no reason.
//! quictls says it of each transmit by the connection's log (`qs_nums::nums_told`); a life sent and received what the log has. `sealed`
//! carries it over the run with the bytes.
//!
//! And of each such space the next number is told in four bytes at most (`size_left`, RFC 9000 §17.1): the largest number that loss recovery
//! has as acknowledged is the one the ACK frames received name. One case is left out by name (`late_ack`, row `cl-spent-ack`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::outs::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::pn_inv;
use quic::codes::PN_MAX;
#[cfg(verus_keep_ghost)]
use quic::conn::{log_pns, pn_end, pns_ok};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_nums::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::last_dgram;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
/// The connection is done with space `k`: its keys are `discarded`, or TLS said that the handshake was complete, which discards those of
/// Initial and Handshake for good, also where TLS refused a later message (`discarded` reads TLS's state now).
pub open spec fn space_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    discarded(h, cfg, l, a, k) || !(k is OneRtt) && tls(h, cfg, l, a).1.contains(SpecTlsEvent::Complete)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// After the acts `a`: the key of each space the connection is not done with, if it has no update, may seal one packet more, and a 1-RTT
/// packet number is left.
pub open spec fn unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& space_done(h, cfg, l, a, PacketKind::Initial) || sealed(a, PacketKind::Initial, 0) < conf_limit()
    &&& space_done(h, cfg, l, a, PacketKind::Handshake) || sealed(a, PacketKind::Handshake, 0) < conf_limit()
    &&& count_of(pkts(h, a), PacketKind::OneRtt) < PN_MAX
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint that is closing is not required to process any received
//# frame.
/// The datagram `ps` closes the connection after an ACK frame of space `k` that recovery need not have read, for it came with or after what
/// the connection closed for. `past_four_bytes` counts it; without it the next number is still whole in four bytes.
pub open spec fn late_ack(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>, k: PacketKind) -> bool {
    &&& only_closes(ps)
    &&& top_named(frames_in(h, a), k) is Some
    &&& count_of(pkts(h, a), k) < pow2(32)
}

/// After the acts `a`, when the datagram `ps` goes: four bytes tell the next packet number of each space the connection is not done with.
#[verifier::opaque]
pub open spec fn size_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|k: PacketKind| #[trigger] past_four_bytes(h, a, k) ==> space_done(h, cfg, l, a, k) || late_ack(h, a, ps, k)
}

/// Each datagram went from a connection that was so.
pub open spec fn dgrams_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> unspent(h, cfg, l, l.acts.take(i)) && size_left(
        h, cfg, l, l.acts.take(i), ps))
}

/// The packets of a space with a number left are fewer than its numbers.
proof fn lemma_count_left(q: SpecQuicServer, a: Seq<Act>, k: PacketKind)
    requires
        nums_told(q),
        sents(a) == sent_log(q),
        !q.h3s.conn.v_no_pn(k),
    ensures
        said_pns(sents(a), k).len() < pn_end(k),
{
    reveal(nums_told);
    reveal(pn_inv);
    reveal(quic::api_spec::conn_view::SpecConn::v_no_pn);
    let v = q.h3s.conn;
    let next = v.v_sent(k).next_pn_spec();
    lemma_log_nums(v.v_out_log(), k);
    assert(pns_ok(log_pns(v.v_out_log(), k), next));
    quic::conn::lemma_pns_len(log_pns(v.v_out_log(), k), next);
}

/// A space the log has behind it is behind the acts.
proof fn lemma_behind_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, k: PacketKind)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        behind(q, k),
    ensures
        space_done(h, cfg, l, a, k),
{
    hide(tls_fold);
    let m = Life { acts: a, ..l };
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    crate::sealed::lemma_tls_life(h, cfg, m, l, a);
    if quictls::api_spec::qs_acts::gone(q.tls.cfg, q.tls.tp, q.log, k) {
        assert(norm(raw(h, a)) == norm(q.log)) by {
            reveal(told_by);
        }
        crate::heard_fold::lemma_gone_acts(h, cfg, l, a, q.log, k);
    }
}

/// `nums_told` by the acts.
pub proof fn lemma_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        nums_told(q),
        sents(a) == sent_log(q),
    ensures
        unspent(h, cfg, l, a),
{
    hide(space_done);
    let v = q.h3s.conn;
    assert forall|k: PacketKind| #[trigger] v.v_no_pn(k) implies space_done(h, cfg, l, a, k) && !(k is OneRtt) by {
        reveal(nums_told);
        lemma_behind_acts(h, cfg, l, a, q, k);
    }
    let (i, s, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    if !v.v_no_pn(i) {
        lemma_count_left(q, a, i);
        lemma_sealed_said(a, i, 0);
    }
    if !v.v_no_pn(s) {
        lemma_count_left(q, a, s);
        lemma_sealed_said(a, s, 0);
    }
    lemma_count_left(q, a, o);
    lemma_acts_nums(h, a, o);
    lemma_count_nums(pkts(h, a), o);
}

/// The largest number that the ACK frames `fs` of one packet name.
proof fn lemma_top_packet(k: PacketKind, k2: PacketKind, pn: u64, t: u64, p: Addr, fs: Seq<SpecFrame>)
    ensures
        top_named(frs(k, pn, t, p, fs), k2) matches Some(n) ==> k == k2 && exists|a: SpecAck| #[trigger] fs.contains(SpecFrame::Ack(a)) && a.largest == n,
        forall|a: SpecAck| k == k2 && #[trigger] fs.contains(SpecFrame::Ack(a)) ==> (top_named(frs(k, pn, t, p, fs), k2) matches Some(n) && a.largest <= n),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let (gs, x) = (fs.drop_last(), fs.last());
        lemma_top_packet(k, k2, pn, t, p, gs);
        let all = frs(k, pn, t, p, fs);
        assert(all.drop_last() =~= frs(k, pn, t, p, gs));
        assert(all.last().f == x && all.last().k == k);
        assert forall|f: SpecFrame| #[trigger] fs.contains(f) <==> gs.contains(f) || f == x by {
            if fs.contains(f) {
                let i = choose|i: int| 0 <= i < fs.len() && fs[i] == f;
                assert(i < gs.len() ==> gs[i] == f);
            }
            if gs.contains(f) {
                let i = choose|i: int| 0 <= i < gs.len() && gs[i] == f;
                assert(fs[i] == f);
            }
            assert(fs[fs.len() - 1] == x);
        }
        assert(fs.contains(x));
        if let Some(n) = top_named(frs(k, pn, t, p, gs), k2) {
            let a = choose|a: SpecAck| #[trigger] gs.contains(SpecFrame::Ack(a)) && a.largest == n;
            assert(fs.contains(SpecFrame::Ack(a)));
        }
    }
}

/// `top_named` of the acts is the largest of what the packets received name.
proof fn lemma_top_raw(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    ensures
        top_named(frames_in(h, a), k) matches Some(n) ==> largest_in(got_pkts(raw(h, a)), k, n),
        forall|n: u64| #[trigger] largest_in(got_pkts(raw(h, a)), k, n) ==> (top_named(frames_in(h, a), k) matches Some(m) && n <= m),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_top_raw(h, b, k);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
        let (ps, qs) = (got_pkts(raw(h, b)), got_pkts(raw(h, a)));
        let (t, u) = (top_named(frames_in(h, b), k), top_named(frames_in(h, a), k));
        if let Act::Opened { at, p, .. } = a.last() {
            let fs = frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            crate::home_ack::lemma_top_cat(frames_in(h, b), fs, k);
            lemma_top_packet(p.kind, k, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            assert(qs == ps.push(p));
            assert forall|n: u64| #[trigger] largest_in(qs, k, n) implies (u matches Some(m) && n <= m) by {
                let (j, x) = choose|j: int, x: SpecAck| 0 <= j < qs.len() && qs[j].kind == k && #[trigger] qs[j].frames.contains(SpecFrame::Ack(x))
                    && x.largest == n;
                if j < ps.len() {
                    assert(ps[j].frames.contains(SpecFrame::Ack(x)));
                    assert(largest_in(ps, k, n));
                }
            }
            if let Some(n) = u {
                if t == Some(n) {
                    let (j, x) = choose|j: int, x: SpecAck| 0 <= j < ps.len() && ps[j].kind == k && #[trigger] ps[j].frames.contains(SpecFrame::Ack(x))
                        && x.largest == n;
                    assert(qs[j].frames.contains(SpecFrame::Ack(x)));
                } else {
                    let x = choose|x: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(x)) && x.largest == n;
                    assert(qs[ps.len() as int].frames.contains(SpecFrame::Ack(x)));
                }
            }
        } else {
            assert(frames_in(h, a) =~= frames_in(h, b));
            assert(qs == ps);
        }
    }
}

/// Of rising numbers below `next`, those past `n` are no more than there are between.
proof fn lemma_past(s: Seq<Pkt>, k: PacketKind, n: u64, next: u64, f: spec_fn(Pkt) -> bool)
    requires
        pns_ok(nums(s, k), next),
        forall|x: Pkt| #[trigger] f(x) == (x.k == k && x.pn > n),
    ensures
        s.filter(f).len() <= if next > n { next - 1 - n } else { 0 },
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let (t, x) = (s.drop_last(), s.last());
        let v = nums(s, k);
        if x.k == k {
            let u = nums(t, k);
            assert(v == u.push(x.pn));
            assert(v[u.len() as int] == x.pn);
            assert(pns_ok(u, x.pn)) by {
                assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i] < x.pn by {
                    assert(v[i] == u[i]);
                }
                assert forall|i: int, j: int| 0 <= i < j < u.len() implies #[trigger] u[i] < #[trigger] u[j] by {
                    assert(v[i] == u[i] && v[j] == u[j]);
                }
            }
            lemma_past(t, k, n, x.pn, f);
        } else {
            lemma_past(t, k, n, next, f);
        }
    }
}

/// `nums_told` by the acts, of what §17.1 lets a number be past the largest acknowledged one.
#[verifier::spinoff_prover]
pub proof fn lemma_size_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, ps: Seq<SpecOutPacket>)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        nums_told(q),
        sents(a) == sent_log(q),
        q.h3s.conn.v_phase_spec() is Open || only_closes(ps),
    ensures
        size_left(h, cfg, l, a, ps),
{
    hide(space_done);
    reveal(size_left);
    let v = q.h3s.conn;
    assert forall|k: PacketKind| #[trigger] past_four_bytes(h, a, k) implies space_done(h, cfg, l, a, k) || late_ack(h, a, ps, k) by {
        if v.v_no_pn(k) {
            reveal(nums_told);
            lemma_behind_acts(h, cfg, l, a, q, k);
        } else {
            lemma_four_bytes(h, cfg, l, a, q, k);
        }
    }
}

/// A space that can number a packet more.
proof fn lemma_four_bytes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, k: PacketKind)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        nums_told(q),
        sents(a) == sent_log(q),
        !q.h3s.conn.v_no_pn(k),
        past_four_bytes(h, a, k),
    ensures
        !(q.h3s.conn.v_phase_spec() is Open),
        top_named(frames_in(h, a), k) is Some,
        count_of(pkts(h, a), k) < pow2(32),
{
    let v = q.h3s.conn;
    let (next, la, top) = (v.v_sent(k).next_pn_spec(), v.v_sent(k).largest_acked_spec(), top_named(frames_in(h, a), k));
    vstd::arithmetic::power2::lemma2_to64();
    assert(largest_got(q, k)) by {
        reveal(nums_told);
    }
    assert(pns_ok(nums(pkts(h, a), k), next)) by {
        reveal(nums_told);
        reveal(pn_inv);
        lemma_log_nums(v.v_out_log(), k);
        lemma_acts_nums(h, a, k);
    }
    assert(quic::pn::pn_len_ok(next, la, 4)) by {
        reveal(quic::api_spec::conn_view::SpecConn::v_no_pn);
    }
    lemma_top_raw(h, a, k);
    assert(got_pkts(raw(h, a)) == got_pkts(q.log)) by {
        reveal(told_by);
        crate::credit::lemma_pkts_norm(raw(h, a));
        crate::credit::lemma_pkts_norm(q.log);
    }
    if la is Some {
        let n = top->0;
        assert(la->0 <= n);
        lemma_past(pkts(h, a), k, n, next, |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn));
        assert(false);
    } else {
        quic::conn::lemma_pns_len(nums(pkts(h, a), k), next);
        lemma_count_nums(pkts(h, a), k);
    }
}

/// What a connection no longer open sends is its close.
pub proof fn lemma_shut_closes(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        old.h3s.conn.v_phase_spec() is Open || only_closes(last_dgram(new).packets),
{
    if !(old.h3s.conn.v_phase_spec() is Open) {
        quictls::closing::lemma_close_dgram(old, now, new, Some(path), out);
        let ps = last_dgram(new).packets;
        assert forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() implies #[trigger] ps[m].frames[x] is ConnectionClose by {}
    }
}

/// Before datagram `m` of a transmit unit the life had sent what the connection had logged.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, m: int)
    requires
        crate::theorem::sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
        sents(a) == sent_log(old.slots[c].q),
    ensures
        sents(a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, now, new)).take(m))
            == sent_log(chain[m]),
    decreases m,
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, crate::sealed::unit_gens(old, c, now, new));
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_chain_sent(old, c, now, new, chain, paths, a, m - 1);
        crate::sealed::lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let (b, d) = (a + xs.take(m - 1), a + xs.take(m));
        assert(d.drop_last() =~= b);
        assert(d.last() == xs[m - 1]);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        lemma_sent_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), ev_data(new.hist[n + m - 1]));
        assert(sent_log(chain[m]) =~= sent_log(chain[m - 1]).push(last_dgram(chain[m]).packets));
    }
}

} // verus!
