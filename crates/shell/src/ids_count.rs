//! How many of our connection IDs a client holds when it is given one more (`master::frame_ok`; RFC 9000 §5.1.1): no more than it allows.
//! From quic's `ids_held::lemma_poll_held`. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::came::*;
use crate::credit::*;
use crate::exact::lives_are;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::phases::keys_ok;
use crate::recovered::chain_of;
use crate::sent_ids::*;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::ids_held::*;
use quic::conn::{only_close, sent_frames};
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::rfc_conn::{log_frames, rx_of};
use quic::route::ConnId;
use quictls::api_spec::qs_credit::plain_frames;
use quictls::api_spec::qs_gone::timer_told;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

/// The client's limit, by the acts `a`.
pub open spec fn their_id_limit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> u64 {
    their_tp(tls(h, cfg, l, a).1).active_connection_id_limit
}

/// Frame `f`, sent after the acts `a` and the frames `s`, leaves the client with no more of our IDs than it allows.
#[verifier::opaque]
pub open spec fn id_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { seq, .. } ==> our_seqs(s, frames_in(h, a)).insert(seq).len() <= their_id_limit(h, cfg, l, a)
}

/// So does each of the datagram `ps`.
#[verifier::opaque]
pub open spec fn dgram_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> id_counted(
        h,
        cfg,
        l,
        a,
        sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
        #[trigger] ps[j].frames[i],
    )
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn ids_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_counted(h, cfg, l, l.acts.take(n), at, ps))
}

// =====================================================================================================================
// The client's limit
// =====================================================================================================================

/// The poll keeps the client's parameters, and the connection was open before it if it is after.
#[verifier::spinoff_prover]
proof fn lemma_limit_poll(o: SpecConn, c: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_from(o, c, now),
        poll_gave(c, v, now, d),
        v.v_phase_spec() is Open,
    ensures
        o == c && o.v_phase_spec() is Open,
        v.hs.peer_tp == o.hs.peer_tp,
        v.v_out_log() == o.v_out_log().push(d),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(only_close);
    reveal(poll_from);
    reveal(poll_gave);
    lemma_unfold_v_send_ends(v, c, true);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
}

/// What the client allows is what the connection goes by, and is 2 at least.
#[verifier::spinoff_prover]
proof fn lemma_limit(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: SpecQuicServer)
    requires
        timer_told(o),
        o.h3s.conn.v_phase_spec() is Open,
        slot_told(h, cfg, l, o),
    ensures
        o.h3s.conn.hs.peer_tp matches Some(t) ==> t@.active_connection_id_limit == their_id_limit(h, cfg, l, l.acts),
        their_id_limit(h, cfg, l, l.acts) >= 2,
{
    hide(quic::tp::rfc_transport_params);
    let ev = tls(h, cfg, l, l.acts).1;
    crate::credit::lemma_tls_log(h, cfg, l, o.log);
    assert(quictls::api_spec::qs_tls::params_ok(o.log, o.tls) && ev == quictls::api_spec::qs_tls::answers(o.log)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
        reveal(quictls::api_spec::qs_tls::answered);
    }
    lemma_params_same(ev);
    reveal(timer_told);
    if let Some(b) = peer_params(ev) {
        quic::tp::theorem_peer_tp_wf(b);
    }
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// A number issued by the frames `s` is the handshake's, or one of them gives it.
proof fn lemma_issued_in(s: Seq<Fr>, q: u64)
    requires
        seqs_issued(s).contains(q),
    ensures
        q == 0 || id_given_in(bare(s), q),
    decreases s.len(),
{
    if s.len() > 0 {
        let b = s.drop_last();
        if seqs_issued(b).contains(q) {
            lemma_issued_in(b, q);
            if q != 0 {
                let i = choose|i: int| 0 <= i < bare(b).len() && (#[trigger] bare(b)[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == q);
                assert(bare(s)[i] == bare(b)[i]);
            }
        } else {
            assert(bare(s)[s.len() - 1] == s.last().f);
        }
    }
}

/// The frames before frame `i` of packet `j`, and it, are those sent before and some of the datagram's.
proof fn lemma_before_in(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int, q: u64)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        id_given_in(bare(sent_before(h, a, now, to, ps, j, i)), q),
    ensures
        id_given_in(bare(frames_out(h, a)), q) || id_given_in(sent_frames(ps), q),
{
    let (o, d, e) = (frames_out(h, a), frames_of(now, to, ps.take(j)), frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i)));
    let s = sent_before(h, a, now, to, ps, j, i);
    let x = choose|x: int| 0 <= x < bare(s).len() && (#[trigger] bare(s)[x] matches SpecFrame::NewConnectionId { seq, .. } && seq == q);
    if x < o.len() {
        assert(bare(o)[x] == bare(s)[x]);
    } else if x < o.len() + d.len() {
        lemma_bare_of(now, to, ps.take(j));
        let y = x - o.len();
        assert(bare(d)[y] == bare(s)[x]);
        lemma_sent_take(ps, j);
        assert(sent_frames(ps)[y] == bare(s)[x]);
    } else {
        let y = x - o.len() - d.len();
        assert(bare(s)[x] == ps[j].frames[y]);
        lemma_frame_sent(ps, j, y);
        let z = choose|z: int| 0 <= z < sent_frames(ps).len() && sent_frames(ps)[z] == ps[j].frames[y];
    }
}

proof fn lemma_sent_take(ps: Seq<SpecOutPacket>, j: int)
    requires
        0 <= j <= ps.len(),
    ensures
        sent_frames(ps.take(j)).is_prefix_of(sent_frames(ps)),
    decreases ps.len(),
{
    if j == ps.len() {
        assert(ps.take(j) =~= ps);
    } else {
        lemma_sent_take(ps.drop_last(), j);
        assert(ps.drop_last().take(j) =~= ps.take(j));
    }
}

/// One frame of a datagram of an open connection, which gives an ID.
#[verifier::spinoff_prover]
proof fn lemma_one_counted(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, o: SpecConn, v: SpecConn, d: SpecOutDatagram, j: int, i: int, lim: u64)
    requires
        poll_gave(o, v, now, d),
        quic::api::conn::conn_inv(v),
        v.v_phase_spec() is Open,
        v.hs.peer_tp matches Some(t) ==> t@.active_connection_id_limit == lim,
        lim >= 2,
        bare(frames_in(h, a)) == quic::rfc_conn::frames_of(rx_of(v.rx_log)),
        bare(frames_out(h, a)) == log_frames(o.out_log),
        0 <= j < d.packets.len(),
        0 <= i < d.packets[j].frames.len(),
        d.packets[j].frames[i] is NewConnectionId,
    ensures
        our_seqs(sent_before(h, a, now, to, d.packets, j, i), frames_in(h, a)).insert(d.packets[j].frames[i]->NewConnectionId_seq).len() <= lim,
{
    reveal(poll_gave);
    let (s, g, x) = (sent_before(h, a, now, to, d.packets, j, i), frames_in(h, a), d.packets[j].frames[i]->NewConnectionId_seq);
    let e = our_seqs(s, g).insert(x);
    let f = sent_frames(d.packets);
    assert forall|q: u64| #[trigger] e.contains(q) implies id_given_in(f, q) || (q == 0 || id_given_in(log_frames(o.out_log), q))
        && !bare(g).contains(SpecFrame::RetireConnectionId(q)) by {
        if q == x {
            lemma_frame_sent(d.packets, j, i);
            let z = choose|z: int| 0 <= z < f.len() && f[z] == d.packets[j].frames[i];
            assert(f[z] matches SpecFrame::NewConnectionId { seq, .. } && seq == q);
        } else {
            lemma_issued_in(s, q);
            if q != 0 {
                lemma_before_in(h, a, now, to, d.packets, j, i, q);
            }
            if bare(g).contains(SpecFrame::RetireConnectionId(q)) {
                let z = choose|z: int| 0 <= z < bare(g).len() && bare(g)[z] == SpecFrame::RetireConnectionId(q);
                assert(g[z].f == SpecFrame::RetireConnectionId(q));
            }
        }
    }
    lemma_poll_held(o, v, now, d, e);
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        0 <= n < l.acts.len(),
    ensures
        dgram_counted(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let l0 = Life { acts: a, ..l };
    reveal(stood);
    reveal(dgram_counted);
    reveal(id_counted);
    let (now, d, v) = (ev_now(h[at]), last_dgram(q), q.h3s.conn);
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    lemma_step_logs(o, now, q, p, ev_data(h[at]), c);
    crate::sent_known::lemma_step_len(o, now, q, p, ev_data(h[at]));
    lemma_in_log(h, cfg.chains, l0, o.log);
    lemma_rx_frames(v.rx_log);
    lemma_unfold_v_out_log(o.h3s.conn);
    lemma_out_log(h, a, o.h3s.conn.out_log);
    if v.v_phase_spec() is Open {
        lemma_limit_poll(o.h3s.conn, c, v, now, d);
        lemma_limit(h, cfg, l0, o);
        crate::sealed::lemma_tls_life(h, cfg, l0, l, a);
        assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && #[trigger] ps[j].frames[i] is NewConnectionId implies our_seqs(
            sent_before(h, a, now, ev_peer(h[at]), ps, j, i),
            frames_in(h, a),
        ).insert(ps[j].frames[i]->NewConnectionId_seq).len() <= their_id_limit(h, cfg, l, a) by {
            lemma_one_counted(h, a, now, ev_peer(h[at]), c, v, d, j, i, their_id_limit(h, cfg, l, a));
        }
    } else {
        lemma_ended_closes(c, v, now, d);
    }
}

/// A connection no longer open sends only its close.
#[verifier::spinoff_prover]
proof fn lemma_ended_closes(c: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_gave(c, v, now, d),
        !(v.v_phase_spec() is Open),
    ensures
        forall|j: int, i: int| 0 <= j < d.packets.len() && 0 <= i < d.packets[j].frames.len() ==> !(#[trigger] d.packets[j].frames[i] is NewConnectionId),
{
    reveal(poll_gave);
    lemma_poll_ends(c, v, now, d);
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_ids_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        ids_counted(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(run_ok(h, cfg, run, units) && keys_ok(run)) by {
        reveal(server_ok_run);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_counted(h, cfg, l, l.acts.take(n), at, ps)) by {
        if l.acts[n] is Sent {
            let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
            let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
            lemma_dgram_counted(h, cfg, l, n, s, o, q, p);
        }
    }
    reveal(ids_counted);
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        ids_counted(h, cfg, l),
    ensures
        ids_counted(h, cfg, m),
{
    hide(tls);
    reveal(ids_counted);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_counted(h, cfg, m, m.acts.take(i), at, ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(dgram_counted(h, cfg, l, a, at, ps));
            lemma_folds(h, cfg, l, m, a, b);
            reveal(dgram_counted);
            reveal(id_counted);
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies id_counted(
                h, cfg, m, b, sent_before(h, b, ev_now(h[at]), ev_peer(h[at]), ps, j, x), #[trigger] ps[j].frames[x]) by {
                assert(id_counted(h, cfg, l, a, sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, x), ps[j].frames[x]));
            }
        }
    }
}

/// Frame `i` of packet `j` of act `n`.
pub proof fn lemma_counted_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        ids_counted(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        l.acts[n] matches Act::Sent { at, ps, .. } ==> id_counted(h, cfg, l, l.acts.take(n), sent_before(h, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i), ps[j].frames[i]),
{
    reveal(ids_counted);
    assert(dgram_counted(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps));
    reveal(dgram_counted);
}

} // verus!
