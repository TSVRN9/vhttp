//! Under which connection ID each packet of a life goes (`master::sent_allowed`; RFC 9000 §5.1.2, §7.2, §19.16): one the client gave; and,
//! but in a datagram that only closes, one neither we nor the client has retired by then, so a RETIRE_CONNECTION_ID in the packet is for
//! another number; and to another address than before only where the client's packets lead there (`one_road.rs`). From quic's
//! `rfc_dcids::lemma_sent_under`. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::came::*;
use crate::credit::{bare, lemma_in_log, lemma_out_log};
use crate::frame_ends::lemma_seqs;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::exact::{led_of, lives_are};
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::one_road::*;
use crate::outs::*;
use crate::phases::{keys_ok, kp_rested, slots_installed};
use crate::recovered::chain_of;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::*;
use quic::conn::only_close;
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::rfc_cids::{gave, told_prior};
use quic::rfc_conn::{log_frames, rx_of};
use quic::rfc_dcids::*;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_credit::plain_frames;
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_rest::rest_ok;
use quictls::api_spec::qs_step::{both_kept, transmit_step};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The client gave the ID of packet `p` as its number `s`, not retired by the acts `a`, nor by `p`.
pub open spec fn held_id(h: Seq<Ev>, a: Seq<Act>, p: SpecOutPacket, s: u64) -> bool {
    &&& is_seq(frames_in(h, a), a, s, p.dcid) && !we_retired(h, a, s)
    &&& forall|x: int| 0 <= x < p.frames.len() ==> #[trigger] p.frames[x] != SpecFrame::RetireConnectionId(s)
}

/// Packet `p`, sent after the acts `a`; `closes` when its datagram has nothing but closes.
pub open spec fn packet_under(h: Seq<Ev>, a: Seq<Act>, p: SpecOutPacket, closes: bool) -> bool {
    &&& crate::master::theirs(frames_in(h, a), a, p.dcid)
    &&& closes || exists|s: u64| #[trigger] held_id(h, a, p, s)
}

#[verifier::opaque]
pub open spec fn dgram_under(h: Seq<Ev>, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> packet_under(h, a, #[trigger] ps[j], only_closes(ps)) && (only_closes(ps) || road_let(h, a, to, ps[j].dcid))
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_under(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_under(h, l.acts.take(n), ev_peer(h[at]), ps))
}

// =====================================================================================================================
// From the poll
// =====================================================================================================================

/// What quic ensures of the datagram polled.
#[verifier::spinoff_prover]
proof fn lemma_poll_under(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram, j: int)
    requires
        poll_gave(o, v, now, d),
        o.v_phase_spec() is Open ==> quic::api::conn::conn_inv(o),
        quic::api::conn::conn_inv(v),
        0 <= j < d.packets.len(),
    ensures
        sent_under(v, d.packets[j]),
        v.v_phase_spec() is Open || only_close(d),
        v.v_out_log() == o.v_out_log().push(d),
{
    reveal(poll_gave);
    lemma_poll_ends(o, v, now, d);
    lemma_sent_under(o, v, now, d, j);
}

#[verifier::spinoff_prover]
pub proof fn lemma_poll_ends(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
    ensures
        o.v_phase_spec() is Open || only_close(d),
        o.v_phase_spec() is Open ==> v.v_phase_spec() is Open,
        v.v_out_log() == o.v_out_log().push(d),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(only_close);
    lemma_unfold_v_send_ends(v, o, true);
}

// =====================================================================================================================
// One datagram of a life
// =====================================================================================================================

/// The connection's packets, as a list of frames.
pub proof fn lemma_rx_frames(l: Seq<RxPkt>)
    ensures
        quic::rfc_conn::frames_of(rx_of(l)) == plain_frames(l.map_values(|x: RxPkt| x.p)),
    decreases l.len(),
{
    let m = l.map_values(|x: RxPkt| x.p);
    if l.len() == 0 {
        assert(quic::rfc_conn::frames_of(rx_of(l)) =~= plain_frames(m));
    } else {
        lemma_rx_frames(l.drop_last());
        assert(m.drop_last() =~= l.drop_last().map_values(|x: RxPkt| x.p));
        assert(quic::rfc_conn::frames_of(rx_of(l)) =~= plain_frames(m));
    }
}

proof fn lemma_no_times(fs: Seq<Fr>, f: SpecFrame)
    requires
        times_in(fs, f) > 0,
    ensures
        bare(fs).contains(f),
    decreases fs.len(),
{
    if fs.last().f == f {
        assert(bare(fs)[fs.len() - 1] == f);
    } else {
        let b = fs.drop_last();
        lemma_no_times(b, f);
        let i = choose|i: int| 0 <= i < bare(b).len() && bare(b)[i] == f;
        assert(bare(fs)[i] == f);
    }
}

pub proof fn lemma_frame_sent(ps: Seq<SpecOutPacket>, j: int, x: int)
    requires
        0 <= j < ps.len(),
        0 <= x < ps[j].frames.len(),
    ensures
        quic::conn::sent_frames(ps).contains(ps[j].frames[x]),
    decreases ps.len(),
{
    let b = quic::conn::sent_frames(ps.drop_last());
    if j == ps.len() - 1 {
        assert(quic::conn::sent_frames(ps)[b.len() + x] == ps[j].frames[x]);
    } else {
        lemma_frame_sent(ps.drop_last(), j, x);
        let i = choose|i: int| 0 <= i < b.len() && b[i] == ps[j].frames[x];
        assert(quic::conn::sent_frames(ps)[i] == b[i]);
    }
}

/// The connection's ID `c`, by its logs, is so by the acts.
#[verifier::spinoff_prover]
proof fn lemma_held(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, out: Seq<SpecOutDatagram>, d: SpecOutDatagram, j: int, s: u64)
    requires
        a.len() > 0,
        unretired(v, s, d.packets[j].dcid),
        v.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == quic::rfc_conn::frames_of(rx_of(v.rx_log)),
        bare(frames_out(h, a)) == log_frames(out),
        v.out_log == out.push(d),
        0 <= j < d.packets.len(),
    ensures
        held_id(h, a, d.packets[j], s),
{
    let (g, p, f) = (frames_in(h, a), d.packets[j], SpecFrame::RetireConnectionId(s));
    let t = choose|t: Option<Seq<u8>>| #[trigger] gave(v.hs.ids@.client_scid, bare(g), s, p.dcid, t);
    if !(s == 0 && p.dcid == first_scid(a)) {
        let i = choose|i: int| 0 <= i < bare(g).len() && t is Some && quic::rfc_cids::gives(#[trigger] bare(g)[i], s, p.dcid, t->0);
        assert(g[i].f == bare(g)[i]);
    }
    assert(v.out_log.drop_last() =~= out);
    let (l0, l1) = (log_frames(out), quic::conn::sent_frames(d.packets));
    assert(log_frames(v.out_log) == l0 + l1);
    assert(!l0.contains(f)) by {
        if l0.contains(f) {
            let i = choose|i: int| 0 <= i < l0.len() && l0[i] == f;
            assert((l0 + l1)[i] == f);
        }
    }
    if times_in(frames_out(h, a), f) > 0 {
        lemma_no_times(frames_out(h, a), f);
    }
    lemma_seqs(g);
    assert(!told_to_retire(g, s));
    assert forall|x: int| 0 <= x < p.frames.len() implies #[trigger] p.frames[x] != f by {
        if p.frames[x] == f {
            lemma_frame_sent(d.packets, j, x);
            let i = choose|i: int| 0 <= i < l1.len() && l1[i] == f;
            assert((l0 + l1)[l0.len() + i] == f);
        }
    }
}

proof fn lemma_theirs_acts(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, c: Seq<u8>)
    requires
        quic::rfc_dcids::theirs(v, c),
        v.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == quic::rfc_conn::frames_of(rx_of(v.rx_log)),
    ensures
        crate::master::theirs(frames_in(h, a), a, c),
{
    if c != first_scid(a) {
        let (s, t) = choose|s: u64, t: Seq<u8>| #[trigger] quic::rfc_tokens::id_told(v.rx_log, s, c, t);
        let (i, x) = choose|i: int, x: int| #[trigger] quic::rfc_tokens::id_at(v.rx_log, i, x, s, c, t);
        let k = lemma_rx_there(v.rx_log, i, x);
        assert(bare(frames_in(h, a))[k] == frames_in(h, a)[k].f);
    }
}

proof fn lemma_rx_there(l: Seq<RxPkt>, i: int, x: int) -> (k: int)
    requires
        0 <= i < l.len(),
        0 <= x < l[i].p.frames.len(),
    ensures
        0 <= k < quic::rfc_conn::frames_of(rx_of(l)).len(),
        quic::rfc_conn::frames_of(rx_of(l))[k] == l[i].p.frames[x],
    decreases l.len(),
{
    let b = l.drop_last();
    if i == l.len() - 1 {
        rx_of(b).len() + x
    } else {
        lemma_rx_there(b, i, x)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_under(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId,
    owner: Map<int, int>, j0: int, n0: int)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        rest_ok(o),
        all_came(h, cfg, l),
        0 <= n < l.acts.len(),
        crate::amps::amp_told(h, owner, j0, n0, l.acts.take(n).push(l.acts[n]), q, s.addrs),
        quic::api_spec::conn_fed::trs_lawful(q.h3s.conn),
    ensures
        dgram_under(h, l.acts.take(n), ev_peer(h[l.acts[n]->Sent_at]), l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let l0 = Life { acts: a, ..l };
    reveal(stood);
    let (now, d, v) = (ev_now(h[at]), last_dgram(q), q.h3s.conn);
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    lemma_step_logs(o, now, q, p, ev_data(h[at]), c);
    assert(n > 0) by {
        reveal(all_came);
        assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
        assert(l.acts.take(0).len() == 0);
    }
    assert(a.is_prefix_of(l.acts)) by {
        assert(l.acts.take(a.len() as int) =~= a);
    }
    crate::rested::lemma_first_scid(h, cfg, l, l0, o);
    lemma_in_log(h, cfg.chains, l0, o.log);
    lemma_rx_frames(v.rx_log);
    lemma_unfold_v_out_log(o.h3s.conn);
    lemma_out_log(h, a, o.h3s.conn.out_log);
    lemma_unfold_v_out_log(c);
    lemma_unfold_v_out_log(v);
    assert forall|j: int| 0 <= j < ps.len() implies packet_under(h, a, #[trigger] ps[j], only_closes(ps)) && (only_closes(ps) || road_let(
        h,
        a,
        ev_peer(h[at]),
        ps[j].dcid,
    )) by {
        lemma_poll_under(c, v, now, d, j);
        lemma_theirs_acts(h, a, v, ps[j].dcid);
        if v.v_phase_spec() is Open {
            let x = choose|x: u64| #[trigger] unretired(v, x, ps[j].dcid);
            lemma_held(h, a, v, o.h3s.conn.out_log, d, j, x);
            lemma_road_let(h, owner, j0, n0, a, l.acts[n], q, s.addrs, d, j);
        }
    }
    reveal(dgram_under);
}

/// The logs before and after the poll.
#[verifier::spinoff_prover]
pub proof fn lemma_step_logs(o: SpecQuicServer, now: u64, q: SpecQuicServer, p: PathId, out: Seq<u8>, c: SpecConn)
    requires
        transmit_step(o, now, q, Some(p), out),
        poll_from(o.h3s.conn, c, now),
        poll_gave(c, q.h3s.conn, now, last_dgram(q)),
    ensures
        quic::api::conn::conn_inv(q.h3s.conn),
        c.v_phase_spec() is Open ==> quic::api::conn::conn_inv(c),
        c.out_log == o.h3s.conn.out_log,
        rx_pkts(q.h3s.conn) == got_pkts(o.log),
        q.h3s.conn.hs.ids@.client_scid == o.h3s.conn.hs.ids@.client_scid,
{
    reveal(transmit_step);
    reveal(both_kept);
    reveal(poll_from);
    reveal(poll_gave);
    let i = quictls::api_spec::qs_kp::qs_updated(o, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] quictls::api_spec::qs_kp::qs_aead_close(i, m, now) && quictls::api_spec::qs_kp::qs_tx_kp(m, now, q, Some(p), out);
    assert(i.log == o.log && m.log == i.log);
    assert(q.log == m.log) by {
        reveal(quictls::api_spec::qs_kp::qs_tx_kp);
    }
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// What the log says of its packets holds in every state a transmit unit passes.
proof fn lemma_chain_rest(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        kp_rested(old.slots[c].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        kp_rested(chain[i]),
    decreases i,
{
    if i > 0 {
        let k = i - 1;
        lemma_chain_rest(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        assert(transmit_step(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k])));
        quictls::rest_run::lemma_rest_step(chain[k], chain[i]);
        quictls::keys_run::lemma_key_step(chain[k], chain[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_under_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        keys_ok(run),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
        all_came(h, cfg, ls[j]),
    ensures
        dgram_under(h, ls[j].acts.take(n), ev_peer(h[ls[j].acts[n]->Sent_at]), ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    reveal(sent_in);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    crate::phases::lemma_rested_at(run, k);
    assert(unit_ok(run[k], units[k], run[k + 1]));
    let (chain, paths) = lemma_chain_is(run[k], c, now, run[k + 1]);
    lemma_led_there(h, cfg, run, units, k, c);
    assert(kp_rested(run[k].slots[c].q));
    lemma_chain_rest(run[k], c, now, run[k + 1], chain, paths, i);
    crate::asks::lemma_amp_after(h, cfg, run, units, ls[j], j, n, k, i);
    lemma_dgram_under(h, cfg, ls[j], n, s, o, q, p, led_of(run, units, k).0.owner, j, run[k].hist.len() as int);
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_under(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        all_came(h, cfg, ls[j]),
    ensures
        dgrams_under(h, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(run_ok(h, cfg, run, units) && keys_ok(run)) by {
        reveal(server_ok_run);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_under(h, l.acts.take(n), ev_peer(h[at]), ps)) by {
        if l.acts[n] is Sent {
            lemma_under_at(h, cfg, run, units, ls, j, n);
        }
    }
    reveal(dgrams_under);
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_under_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_under(h, l),
    ensures
        dgrams_under(h, m),
{
    reveal(dgrams_under);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_under(h, m.acts.take(i), ev_peer(h[at]), ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(dgram_under(h, a, ev_peer(h[at]), ps));
            lemma_folds(h, cfg, l, m, a, b);
            reveal(dgram_under);
            assert forall|j: int| 0 <= j < ps.len() implies packet_under(h, b, #[trigger] ps[j], only_closes(ps)) && (only_closes(ps) || road_let(
                h,
                b,
                ev_peer(h[at]),
                ps[j].dcid,
            )) by {
                assert(packet_under(h, a, ps[j], only_closes(ps)));
                if !only_closes(ps) {
                    let s = choose|s: u64| #[trigger] held_id(h, a, ps[j], s);
                    assert(held_id(h, b, ps[j], s));
                    lemma_road_strip(h, a, b, ev_peer(h[at]), ps[j].dcid);
                }
            }
        }
    }
}

/// Packet `j` of act `n`.
pub proof fn lemma_under_packet(h: Seq<Ev>, l: Life, n: int, j: int)
    requires
        dgrams_under(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
    ensures
        packet_under(h, l.acts.take(n), l.acts[n]->Sent_ps[j], only_closes(l.acts[n]->Sent_ps)),
        only_closes(l.acts[n]->Sent_ps) || road_let(h, l.acts.take(n), ev_peer(h[l.acts[n]->Sent_at]), l.acts[n]->Sent_ps[j].dcid),
{
    reveal(dgrams_under);
    assert(dgram_under(h, l.acts.take(n), ev_peer(h[l.acts[n]->Sent_at]), l.acts[n]->Sent_ps));
    reveal(dgram_under);
}

} // verus!
