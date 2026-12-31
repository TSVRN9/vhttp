//! Of each datagram a life sent, two clauses of `master::sent_allowed` that ask when and from where the packets before it came
//! (`when_came`): the client has used the address it goes to, and the delay a 1-RTT ACK names is the time since the largest packet it
//! acknowledges was opened, in the units our transport parameters gave (RFC 9000 §13.2.5); and one that asks what those packets said:
//! the length of each packet number, by the largest number they acknowledge (§17.1), and that four bytes tell the next one. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::*;
use crate::blind_rest::*;
use crate::came::*;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::numbers::nums;
use crate::master::*;
use crate::outs::*;
use crate::recovered::chain_of;
use crate::recs::{conn_rec, lemma_chain_grew, recs_told};
use crate::sent_known::frame_known;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use crate::when_came::*;
use crate::wrote::lemma_led_recs;
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use quic::api_spec::ld_told::{lemma_acked_named, named_in, names};
use quic::pn::pn_len_ok;
use quic::ack_track::ack_delay_field;
use quic::api_spec::acks::*;
use quic::api_spec::conn_paths::tp_rest;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::rec_at::rec_at;
use quic::conn::only_close;
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_gone::timer_told;
use quictls::api_spec::qs_step::{both_kept, transmit_step};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

// =====================================================================================================================
// The clauses
// =====================================================================================================================

/// A 1-RTT ACK names the time since its largest packet was opened.
pub open spec fn frame_timed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, k: PacketKind, f: SpecFrame) -> bool {
    f matches SpecFrame::Ack(x) ==> k is OneRtt ==> x.delay == ack_delay_field(
        time_of(h, a),
        opened_time(h, a, k, x.largest),
        cfg.params@.ack_delay_exponent,
    )
}

/// The length of the packet's number covers what the client has not acknowledged.
pub open spec fn numbered(h: Seq<Ev>, a: Seq<Act>, p: SpecOutPacket) -> bool {
    pn_len_ok(p.pn, top_named(frames_in(h, a), p.kind), p.pn_len as nat)
}

/// The datagram `h[at]` holding `ps`, sent after the acts `a`.
#[verifier::opaque]
pub open spec fn dgram_from(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& used(h, a, ev_peer(h[at]))
    // RFC 9000 §8.2.1
    &&& crate::room_told::sized(h, a, at, ps)
    // of every space, whether the datagram has a packet of it or not
    &&& forall|k: PacketKind| !#[trigger] untold(h, a, k)
    &&& forall|j: int| 0 <= j < ps.len() ==> numbered(h, a, #[trigger] ps[j])
    &&& forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() ==> frame_timed(h, cfg, a, ps[j].kind, #[trigger] ps[j].frames[x])
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_from(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_from(h, cfg, l.acts.take(n), at, ps))
}

// =====================================================================================================================
// When a packet was opened
// =====================================================================================================================

/// No number of a space was opened twice.
#[verifier::opaque]
pub open spec fn opened_once(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !was_opened(a.take(i), p.kind, p.pn))
}

proof fn lemma_heard_once(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        acts_heard(h, cfg, l),
    ensures
        opened_once(l.acts),
{
    reveal(acts_heard);
    reveal(opened_once);
}

/// So the last act that opened it is the one that did.
#[verifier::spinoff_prover]
proof fn lemma_when_opened(h: Seq<Ev>, a: Seq<Act>, i: int, k: PacketKind, pn: u64)
    requires
        opened_once(a),
        0 <= i < a.len(),
        a[i] matches Act::Opened { p, .. } && p.kind == k && p.pn == pn,
    ensures
        opened_time(h, a, k, pn) == time_of(h, a.take(i + 1)),
    decreases a.len(),
{
    let b = a.drop_last();
    if i == a.len() - 1 {
        assert(a.take(i + 1) =~= a);
    } else {
        assert(b[i] == a[i]);
        if let Act::Opened { p, .. } = a[a.len() - 1] {
            if p.kind == k && p.pn == pn {
                assert(a.take(a.len() - 1) =~= b);
                assert(was_opened(b, k, pn));
                reveal(opened_once);
                assert(false);
            }
        }
        assert(opened_once(b)) by {
            reveal(opened_once);
            assert forall|m: int| 0 <= m < b.len() implies ((#[trigger] b[m]) matches Act::Opened { p, .. } ==> !was_opened(b.take(m), p.kind, p.pn)) by {
                assert(b[m] == a[m]);
                assert(b.take(m) =~= a.take(m));
            }
        }
        lemma_when_opened(h, b, i, k, pn);
        assert(b.take(i + 1) =~= a.take(i + 1));
    }
}

// =====================================================================================================================
// From the poll
// =====================================================================================================================

/// Each 1-RTT ACK of the datagram `d` that `o` gave at `now`.
#[verifier::opaque]
spec fn delays_told(o: SpecConn, now: u64, d: SpecOutDatagram) -> bool {
    forall|j: int, x: int| 0 <= j < d.packets.len() && 0 <= x < d.packets[j].frames.len() ==> ((#[trigger] d.packets[j].frames[x]) matches SpecFrame::Ack(a)
        ==> !(o.v_phase_spec() is Closing) && (d.packets[j].kind is OneRtt ==> delay_from(
        o.rx_log,
        a.largest,
        if now > o.now { now } else { o.now },
        o.hs.local_tp@.ack_delay_exponent,
        a.delay,
    )))
}

#[verifier::spinoff_prover]
proof fn lemma_delays_told(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_gave(o, c, now, d),
    ensures
        delays_told(o, now, d),
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
{
    reveal(poll_gave);
    lemma_told_parts(o, c, now, d);
    lemma_unfold_v_now_spec(o);
    reveal(conn_acks_told);
    reveal(delays_told);
}

#[verifier::spinoff_prover]
proof fn lemma_told_parts(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, c, now, Some(d)),
    ensures
        conn_acks_told(o, c, Some(d)),
        o.v_phase_spec() is Closing ==> only_close(d),
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
        c.v_now_spec() == quic::api_spec::ld_run::clamped(now, o.v_now_spec()),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(only_close);
}

/// The connection that polled is the slot's own while it is open, and names our transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_own_tp(q: SpecQuicServer, now: u64, q2: SpecQuicServer, p: PathId, out: Seq<u8>, o: SpecConn)
    requires
        transmit_step(q, now, q2, Some(p), out),
        poll_from(q.h3s.conn, o, now),
        o.v_phase_spec() is Open,
    ensures
        o == q.h3s.conn,
        quic::tp::rfc_transport_params(q.tls.tp, false) == Ok::<quic::tp::SpecTp, u64>(o.hs.local_tp@),
{
    assert(timer_told(q)) by {
        reveal(transmit_step);
    }
    reveal(poll_from);
    assert(o == q.h3s.conn) by {
        if o != q.h3s.conn {
            assert(conn_step_close(q.h3s.conn, o, quic::codes::AEAD_LIMIT_REACHED, false, Seq::empty(), now) || conn_step_close(q.h3s.conn, o,
                quic::codes::INTERNAL_ERROR, false, Seq::empty(), now));
        }
    }
    reveal(timer_told);
}

// =====================================================================================================================
// What was acknowledged
// =====================================================================================================================

/// Of the frames `fs` one packet had.
proof fn lemma_top_of_frames(fs: Seq<Fr>, g: Seq<Fr>, k: PacketKind, n: u64)
    requires
        top_named(fs, k) matches Some(y) && y >= n || exists|i: int| 0 <= i < g.len() && (#[trigger] g[i]).k == k && (g[i].f matches SpecFrame::Ack(x)
            && x.largest == n),
    ensures
        top_named(fs + g, k) matches Some(y) && y >= n,
    decreases g.len(),
{
    if g.len() == 0 {
        assert(fs + g =~= fs);
    } else {
        let e = g.drop_last();
        assert((fs + g).drop_last() =~= fs + e);
        assert((fs + g).last() == g.last());
        if !(g.last().k == k && (g.last().f matches SpecFrame::Ack(x) && x.largest == n)) {
            if !(top_named(fs, k) matches Some(y) && y >= n) {
                let i = choose|i: int| 0 <= i < g.len() && (#[trigger] g[i]).k == k && (g[i].f matches SpecFrame::Ack(x) && x.largest == n);
                assert(e[i] == g[i]);
            }
            lemma_top_of_frames(fs, e, k, n);
        }
    }
}

/// A number that an ACK frame of a packet opened names is no larger than the largest named.
#[verifier::spinoff_prover]
proof fn lemma_top_opened(h: Seq<Ev>, a: Seq<Act>, i: int, n: u64)
    requires
        0 <= i < a.len(),
        a[i] matches Act::Opened { p, .. } && exists|x: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(x)) && x.largest == n,
    ensures
        top_named(frames_in(h, a), a[i]->Opened_p.kind) matches Some(y) && y >= n,
    decreases a.len(),
{
    let (b, k) = (a.drop_last(), a[i]->Opened_p.kind);
    let g = match a.last() {
        Act::Opened { at, p, .. } => frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames),
        _ => Seq::empty(),
    };
    assert(frames_in(h, a) == frames_in(h, b) + g);
    if i < a.len() - 1 {
        assert(b[i] == a[i]);
        lemma_top_opened(h, b, i, n);
    } else {
        let p = a[i]->Opened_p;
        let x = choose|x: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(x)) && x.largest == n;
        let m = p.frames.index_of(SpecFrame::Ack(x));
        assert(g[m].k == k && g[m].f == SpecFrame::Ack(x));
    }
    lemma_top_of_frames(frames_in(h, b), g, k, n);
}

/// The numbers of the datagram's packets are as long as what loss recovery has acknowledged asks (`out_packet_wf`), and that is no more than
/// an ACK frame processed names.
#[verifier::spinoff_prover]
proof fn lemma_polled_numbers(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram, j: int)
    requires
        poll_gave(o, c, now, d),
        0 <= j < d.packets.len(),
        quic::api::conn::conn_inv(c),
    ensures
        ({
            let (p, la) = (d.packets[j], c.v_sent(d.packets[j].kind).largest_acked);
            pn_len_ok(p.pn, la, p.pn_len as nat) && (la matches Some(n) ==> named_in(c.rx_log, p.kind, n))
        }),
{
    let k = d.packets[j].kind;
    let la = c.v_sent(k).largest_acked;
    assert(out_packet_wf(d.packets[j], la)) by {
        reveal(poll_gave);
        lemma_transmit_parts(o, c, now, d);
        lemma_unfold_v_transmit_ok(o, c, d);
    }
    if la is Some {
        lemma_acked_named(c, k, la->0);
    }
}

proof fn lemma_transmit_parts(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, c, now, Some(d)),
    ensures
        quic::api_spec::conn_vocab::v_transmit_ok(o, c, d),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
}

/// Packet `p`, of a connection `q` whose log is what the life had opened.
#[verifier::spinoff_prover]
proof fn lemma_numbered(h: Seq<Ev>, a: Seq<Act>, l: Seq<RxPkt>, m: Map<PathId, Addr>, p: SpecOutPacket, la: Option<u64>)
    requires
        forall|k: int| 0 <= k < l.len() ==> has_come(h, a, #[trigger] l[k], m),
        pn_len_ok(p.pn, la, p.pn_len as nat),
        la matches Some(n) ==> named_in(l, p.kind, n),
    ensures
        numbered(h, a, p),
{
    if let Some(n) = la {
        let j = choose|j: int| 0 <= j < l.len() && names(#[trigger] l[j], p.kind, n);
        assert(has_come(h, a, l[j], m));
        let i = choose|i: int| #[trigger] came_as(h, a, l[j], m, i);
        lemma_top_opened(h, a, i, n);
    }
}

/// Of packets with rising numbers below `next`, those from `lo` on are no more than the numbers there.
proof fn lemma_since(s: Seq<Pkt>, k: PacketKind, lo: int, next: int, f: spec_fn(Pkt) -> bool)
    requires
        forall|x: Pkt| #[trigger] f(x) ==> x.k == k && x.pn >= lo,
        crate::numbers::rising(nums(s, k)),
        nums(s, k).len() > 0 ==> nums(s, k).last() < next,
        lo <= next,
    ensures
        s.filter(f).len() <= next - lo,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let (b, x) = (s.drop_last(), s.last());
        if x.k == k {
            assert(nums(s, k) == nums(b, k).push(x.pn));
            assert(nums(s, k).last() == x.pn);
            assert forall|i: int, j: int| 0 <= i < j < nums(b, k).len() implies #[trigger] nums(b, k)[i] < #[trigger] nums(b, k)[j] by {
                assert(nums(s, k)[i] == nums(b, k)[i] && nums(s, k)[j] == nums(b, k)[j]);
            }
            if nums(b, k).len() > 0 {
                let m = nums(b, k).len() - 1;
                assert(nums(s, k)[m] == nums(b, k)[m] && nums(s, k)[m + 1] == x.pn);
            }
            if f(x) {
                lemma_since(b, k, lo, x.pn as int, f);
            } else {
                lemma_since(b, k, lo, next, f);
            }
        } else {
            lemma_since(b, k, lo, next, f);
        }
    }
}

/// The connection `q` can number a 1-RTT packet more, so four bytes tell the next number by the acts, too; those of the
/// other two spaces end long before.
#[verifier::spinoff_prover]
proof fn lemma_told_next(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64, k: PacketKind)
    requires
        come_by(h, a, q, m, now),
        sents(a) == sent_log(q),
        quic::api::conn::conn_inv(q.h3s.conn),
        quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn),
        !q.h3s.conn.v_no_pn(PacketKind::OneRtt),
    ensures
        !untold(h, a, k),
{
    let v = q.h3s.conn;
    let (next, la, t) = (v.v_sent(k).next_pn_spec(), v.v_sent(k).largest_acked, top_named(frames_in(h, a), k));
    vstd::arithmetic::power2::lemma2_to64();
    let s = pkts(h, a);
    assert(nums(s, k) == quic::conn::log_pns(v.v_out_log(), k)) by {
        crate::numbers::lemma_acts_nums(h, a, k);
        crate::numbers::lemma_log_nums(v.v_out_log(), k);
    }
    assert(quic::conn::pns_ok(nums(s, k), next)) by {
        reveal(quic::api_spec::p4d_pipe::pn_inv);
    }
    if !(k is OneRtt) {
        assert(next <= quic::conn::pn_end(k)) by {
            reveal(quic::api_spec::p4d_pipe::pn_inv);
        }
        quic::conn::lemma_pns_len(nums(s, k), next);
        crate::spent::lemma_told_early(h, a, k);
        return;
    }
    assert(pn_len_ok(next, la, 4)) by {
        reveal(SpecConn::v_no_pn);
    }
    if let Some(n) = la {
        lemma_acked_named(v, k, n);
        reveal(come_by);
        let j = choose|j: int| 0 <= j < v.rx_log.len() && names(#[trigger] v.rx_log[j], k, n);
        assert(has_come(h, a, v.rx_log[j], m));
        let i = choose|i: int| #[trigger] came_as(h, a, v.rx_log[j], m, i);
        lemma_top_opened(h, a, i, n);
    }
    let f = |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn);
    assert(sent_since_ack(h, a, k) == s.filter(f).len());
    assert(8 * 4nat == 32nat && pow2(32) == 0x1_0000_0000 && pow2(31) == 0x8000_0000);
    let lo = match t {
        Some(y) => if y < next { y + 1 } else { next as int },
        None => 0,
    };
    lemma_since(s, k, lo, next as int, f);
}

// =====================================================================================================================
// One datagram of a life
// =====================================================================================================================

/// The configuration's exponent is the one the life's transport parameters name.
proof fn lemma_exponent(h: Seq<Ev>, cfg: SpecConfig, l: Life, t: quic::tp::SpecTp)
    requires
        all_came(h, cfg, l),
        quic::tp::rfc_transport_params(l.tp, false) == Ok::<quic::tp::SpecTp, u64>(t),
    ensures
        t.ack_delay_exponent == cfg.params@.ack_delay_exponent,
{
    reveal(all_came);
    assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    reveal(crate::tp_ids::ids_told);
}

/// The packets that `q` processed by the acts `a`, and where its paths are; its clock is no later than `now`.
#[verifier::opaque]
pub open spec fn come_by(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64) -> bool {
    let c = q.h3s.conn;
    &&& forall|k: int| 0 <= k < c.rx_log.len() ==> has_come(h, a, #[trigger] c.rx_log[k], m)
    &&& forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> m.contains_key(p) && used(h, a, m[p])
    &&& c.rs is Some
    &&& c.v_phase_spec() is Open ==> c.now <= now
}

/// Frame `x` of packet `j`, when it is an ACK.
#[verifier::spinoff_prover]
proof fn lemma_ack_timed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64, c: SpecConn, d: SpecOutDatagram, j: int,
    x: int)
    requires
        come_by(h, a, q, m, now),
        time_of(h, a) == now,
        opened_once(a),
        all_came(h, cfg, l),
        delays_told(c, now, d),
        c.v_phase_spec() is Open || c.v_phase_spec() is Closing,
        c.v_phase_spec() is Open ==> c == q.h3s.conn && quic::tp::rfc_transport_params(l.tp, false) == Ok::<quic::tp::SpecTp, u64>(c.hs.local_tp@),
        0 <= j < d.packets.len(),
        0 <= x < d.packets[j].frames.len(),
    ensures
        frame_timed(h, cfg, a, d.packets[j].kind, d.packets[j].frames[x]),
{
    reveal(delays_told);
    if let SpecFrame::Ack(y) = d.packets[j].frames[x] {
        if d.packets[j].kind is OneRtt {
            reveal(come_by);
            lemma_exponent(h, cfg, l, c.hs.local_tp@);
            let e = c.hs.local_tp@.ack_delay_exponent;
            assert(delay_from(c.rx_log, y.largest, now, e, y.delay));
            let v = choose|v: int| 0 <= v < c.rx_log.len() && (#[trigger] c.rx_log[v]).p.kind is OneRtt && c.rx_log[v].p.pn == y.largest && y.delay
                == ack_delay_field(now, c.rx_log[v].now, e);
            assert(has_come(h, a, c.rx_log[v], m));
            let i = choose|i: int| #[trigger] came_as(h, a, c.rx_log[v], m, i);
            lemma_when_opened(h, a, i, PacketKind::OneRtt, y.largest);
        }
    }
}

/// What was given no path logged nothing.
pub proof fn lemma_log_same(a: SpecConn, b: SpecConn)
    requires
        quic::api_spec::conn_fed::conn_fed(a, b, None, 0),
    ensures
        b.rx_log == a.rx_log,
{
    reveal(quic::api_spec::conn_fed::conn_fed);
    if b.rx_log.len() > a.rx_log.len() {
        assert(None == Some(b.rx_log[a.rx_log.len() as int].path));
    }
    assert(b.rx_log.take(a.rx_log.len() as int) =~= b.rx_log);
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        come_by(h, l.acts.take(n), o, s.addrs, ev_now(h[l.acts[n]->Sent_at])),
        all_came(h, cfg, l),
        acts_heard(h, cfg, l),
        0 <= n < l.acts.len(),
        crate::room_told::sized(h, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps),
    ensures
        dgram_from(h, cfg, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    reveal(stood);
    let (now, d) = (ev_now(h[at]), last_dgram(q));
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    lemma_delays_told(c, q.h3s.conn, now, d);
    if c.v_phase_spec() is Open {
        lemma_own_tp(o, now, q, p, ev_data(h[at]), c);
    }
    assert(opened_once(a)) by {
        lemma_heard_once(h, cfg, l);
        reveal(opened_once);
        assert forall|m: int| 0 <= m < a.len() implies ((#[trigger] a[m]) matches Act::Opened { p, .. } ==> !was_opened(a.take(m), p.kind, p.pn)) by {
            assert(a[m] == l.acts[m]);
            assert(a.take(m) =~= l.acts.take(m));
        }
    }
    assert(used(h, a, ev_peer(h[at]))) by {
        reveal(come_by);
        let z = lemma_poll_same(o, now, q, p, ev_data(h[at]));
        assert(o.h3s.conn.paths.paths.ever(p)) by {
            assert(z.paths.paths.ever(p));
            reveal(quic::api_spec::conn_fed::conn_fed);
        }
    }
    assert forall|k: PacketKind| !#[trigger] untold(h, a, k) by {
        assert(quic::api::conn::conn_inv(o.h3s.conn)) by {
            reveal(transmit_step);
            reveal(both_kept);
        }
        quictls::api_spec::qs_step::lemma_step_sealed(o, now, q, p, ev_data(h[at]));
        reveal(quictls::api_spec::qs_nums::nums_told);
        crate::spent::lemma_one_left(h, cfg, l, a, o);
        lemma_told_next(h, a, o, s.addrs, now, k);
    }
    assert forall|j: int| 0 <= j < ps.len() implies numbered(h, a, #[trigger] ps[j]) by {
        reveal(come_by);
        let e = lemma_poll_same(o, now, q, p, ev_data(h[at]));
        assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
            reveal(transmit_step);
            reveal(both_kept);
        }
        lemma_polled_numbers(c, q.h3s.conn, now, d, j);
        assert(q.h3s.conn.rx_log == o.h3s.conn.rx_log) by {
            lemma_log_same(o.h3s.conn, e);
        }
        lemma_numbered(h, a, o.h3s.conn.rx_log, s.addrs, ps[j], q.h3s.conn.v_sent(ps[j].kind).largest_acked);
    }
    assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_timed(h, cfg, a, ps[j].kind, #[trigger] ps[j].frames[x]) by {
        lemma_ack_timed(h, cfg, l, a, o, s.addrs, now, c, d, j, x);
    }
    reveal(dgram_from);
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// The slot `c` at the view `old`, of the life `j` of `w`.
#[verifier::spinoff_prover]
proof fn lemma_come_unit(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, i: int, b: Seq<Act>)
    requires
        sent_ok(old, c, now, new),
        w.who.contains_key(c),
        all_come(h, old, w),
        amps_told(h, old, w),
        recs_told(old, w),
        now == old.last_now,
        0 <= i < new.hist.len() - old.hist.len(),
        w.ls[w.who[c]].acts.is_prefix_of(b),
    ensures
        come_by(h, b, chain_of(old, c, now, new).0[i], old.slots[c].addrs, now),
{
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let (s0, j) = (old.slots[c], w.who[c]);
    let a = w.ls[j].acts;
    assert(slot_came(h, old, w, c)) by {
        reveal(all_come);
    }
    assert(s0.q.h3s.conn.rs is Some) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c));
        reveal(amp_told);
    }
    lemma_chain_come(h, old.hist, w.owner, j, new.hist, old.hist.len() as int, s0, now, paths, chain, new.hist.len() - old.hist.len(), a, i);
    assert(conn_rec(old.hist, a, s0.q.h3s.conn, s0.addrs, old.last_now));
    assert(s0.q.h3s.conn.v_phase_spec() is Open ==> rec_at(s0.q.h3s.conn, now)) by {
        reveal(conn_rec);
    }
    lemma_chain_grew(old, c, now, new, chain, paths, i);
    reveal(came_told);
    reveal(come_by);
    let q = chain[i].h3s.conn;
    assert forall|k: int| 0 <= k < q.rx_log.len() implies has_come(h, b, #[trigger] q.rx_log[k], s0.addrs) by {
        lemma_come_on(h, a, b, q.rx_log[k], s0.addrs, s0.addrs);
    }
    assert forall|p: PathId| #[trigger] q.paths.paths.ever(p) implies s0.addrs.contains_key(p) && used(h, b, s0.addrs[p]) by {
        lemma_used_on(h, a, b, s0.addrs[p]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_from_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
        all_came(h, cfg, ls[j]),
        acts_heard(h, cfg, ls[j]),
    ensures
        dgram_from(h, cfg, ls[j].acts.take(n), ls[j].acts[n]->Sent_at, ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let l = ls[j];
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    reveal(sent_in);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let w = led_of(run, units, k).0;
    lemma_come_upto(h, cfg, run, units, k);
    lemma_amps_upto(h, cfg, run, units, k);
    lemma_led_recs(h, cfg, run, units, k);
    let a = l.acts.take(n);
    assert(w.ls[j].acts.is_prefix_of(a)) by {
        assert(a.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
    }
    assert(unit_ok(run[k], units[k], run[k + 1]));
    lemma_come_unit(h, run[k], c, now, run[k + 1], w, i, a);
    assert(ev_now(h[l.acts[n]->Sent_at]) == now) by {
        lemma_sent_now(h, cfg, run, units, k, l, j, n, i);
    }
    crate::room_told::lemma_lift_sized(h, cfg, run, units, ls, j, n);
    lemma_dgram_from(h, cfg, l, n, s, o, q, p);
}

/// A datagram of a transmit unit is of the unit's time.
#[verifier::spinoff_prover]
proof fn lemma_sent_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, l: Life, j: int, n: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        sent_in(run, units, l, j, n, k, i),
    ensures
        ev_now(h[l.acts[n]->Sent_at]) == units[k]->Transmit_now,
{
    hide(server_ok_run);
    reveal(sent_in);
    let (old, new) = (run[k], run[k + 1]);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    assert(unit_ok(old, units[k], new));
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    let at = old.hist.len() + i;
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i));
    assert(new.hist[at] == h[at]);
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        all_came(h, cfg, ls[j]),
        acts_heard(h, cfg, ls[j]),
    ensures
        dgrams_from(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_from(h, cfg, l.acts.take(n), at, ps)) by {
        if l.acts[n] is Sent {
            lemma_from_at(h, cfg, run, units, ls, j, n);
        }
    }
    reveal(dgrams_from);
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

/// `opened_time` reads none of them.
#[verifier::spinoff_prover]
proof fn lemma_opened_blind(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        starts(a),
    ensures
        opened_time(h, a, k, pn) == opened_time(h, strip(a), k, pn),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_opened_blind(h, b, k, pn);
        lemma_blind(h, a);
        lemma_strip_len(b);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(b));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_untold_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        pkts(h, a) == pkts(h, b),
        frames_in(h, a) == frames_in(h, b),
    ensures
        untold(h, a, k) == untold(h, b, k),
{
    hide(top_named);
    let f = |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn);
    let g = |x: Pkt| x.k == k && !(top_named(frames_in(h, b), k) matches Some(n) && n >= x.pn);
    assert(f =~= g);
}

/// Nor does `untold`.
#[verifier::spinoff_prover]
proof fn lemma_untold_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        forall|k: PacketKind| #[trigger] untold(h, b, k) == untold(h, a, k),
{
    hide(untold);
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert forall|k: PacketKind| #[trigger] untold(h, b, k) == untold(h, a, k) by {
        lemma_untold_same(h, a, b, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_from_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        alike(l, m, a, b),
        dgram_from(h, cfg, a, at, ps),
    ensures
        dgram_from(h, cfg, b, at, ps),
{
    hide(untold);
    reveal(dgram_from);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_untold_blind(h, cfg, l, m, a, b);
    crate::room_told::lemma_sized_blind(h, cfg, l, m, a, b, at, ps);
    let to = ev_peer(h[at]);
    let i = choose|i: int| 0 <= i < a.len() && from_there(h, #[trigger] a[i], to);
    let y = lemma_act_in(a, b, i);
    assert(from_there(h, b[y], to));
    assert forall|j: int| 0 <= j < ps.len() implies numbered(h, b, #[trigger] ps[j]) by {
        assert(numbered(h, a, ps[j]));
    }
    assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_timed(h, cfg, b, ps[j].kind, #[trigger] ps[j].frames[x]) by {
        assert(frame_timed(h, cfg, a, ps[j].kind, ps[j].frames[x]));
        if let SpecFrame::Ack(y) = ps[j].frames[x] {
            lemma_opened_blind(h, a, ps[j].kind, y.largest);
            lemma_opened_blind(h, b, ps[j].kind, y.largest);
        }
    }
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_from_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_from(h, cfg, l),
    ensures
        dgrams_from(h, cfg, m),
{
    reveal(dgrams_from);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_from(h, cfg, m.acts.take(i), at, ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_from_blind(h, cfg, l, m, l.acts.take(n), m.acts.take(i), at, ps);
        }
    }
}

/// Packet `j`.
pub proof fn lemma_from_packet(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, j: int)
    requires
        dgram_from(h, cfg, a, at, ps),
        0 <= j < ps.len(),
    ensures
        numbered(h, a, ps[j]),
{
    reveal(dgram_from);
}

/// Frame `x` of packet `j`.
pub proof fn lemma_from_frame(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, j: int, x: int)
    requires
        dgram_from(h, cfg, a, at, ps),
        0 <= j < ps.len(),
        0 <= x < ps[j].frames.len(),
    ensures
        frame_timed(h, cfg, a, ps[j].kind, ps[j].frames[x]),
{
    reveal(dgram_from);
}

} // verus!
