//! No datagram leaves a connection of which some packet number space in use can number or seal no packet more (master clause D4, the part
//! that `master::room_kept` leaves: a space the datagram has no packet of). RFC 9001 §6.6: such a connection stops, and gives no reason.
//! quictls says it of each transmit by the connection's log (`qs_nums::nums_told`); a life sent and received what the log has. `sealed`
//! carries it over the run with the bytes.
//!
//! What `master::spent` has besides, that four bytes tell the next number (`untold`), `sent_from` has.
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
use quic::api_spec::p4d_pipe::pn_inv;
use quic::codes::PN_MAX;
#[cfg(verus_keep_ghost)]
use quic::conn::{log_pns, pn_end, pns_ok};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::payload::PacketKind;
use quic::route::ConnId;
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

verus! {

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

/// Each datagram went from a connection that was so.
pub open spec fn dgrams_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) is Sent ==> unspent(h, cfg, l, l.acts.take(i)))
}

/// The packets of a space with a number left are fewer than its numbers.
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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

/// The 1-RTT space can number a packet more: nothing is ever done with it.
#[verifier::spinoff_prover]
pub proof fn lemma_one_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        nums_told(q),
    ensures
        !q.h3s.conn.v_no_pn(PacketKind::OneRtt),
{
    if q.h3s.conn.v_no_pn(PacketKind::OneRtt) {
        reveal(nums_told);
        lemma_behind_acts(h, cfg, l, a, q, PacketKind::OneRtt);
    }
}

proof fn lemma_filter_count(s: Seq<Pkt>, f: spec_fn(Pkt) -> bool, k: PacketKind)
    requires
        forall|x: Pkt| #[trigger] f(x) ==> x.k == k,
    ensures
        s.filter(f).len() <= count_of(s, k),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_filter_count(s.drop_last(), f, k);
    }
}

/// The Initial and the Handshake space end long before four bytes do not tell the next number (`pn_end`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_early(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        nums(pkts(h, a), k).len() <= conf_limit(),
    ensures
        !untold(h, a, k),
{
    lemma_count_nums(pkts(h, a), k);
    lemma_filter_count(pkts(h, a), |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn), k);
    vstd::arithmetic::power2::lemma2_to64();
}

/// `nums_told` by the acts.
#[verifier::spinoff_prover]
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
