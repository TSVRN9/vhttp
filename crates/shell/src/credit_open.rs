//! Which streams are given more credit (`master::frame_ok`; RFC 9000 §3.2): those the client opened, by a frame of its own that is on
//! them. From quic's `rfc_close::credit_asked`: a MAX_STREAM_DATA goes only once bytes of the stream were read.
//! docs/areas/cl-actok.md.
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

/// Frame `f`, sent after the acts `a`, gives credit only to a stream that a frame the client sent is on.
#[verifier::opaque]
pub open spec fn credit_opened(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::MaxStreamData { stream_id, .. } ==> exists|i: int| 0 <= i < frames_in(h, a).len() && stream_of((#[trigger] frames_in(h, a)[i]).f) == Some(stream_id)
}

/// So does each frame of the datagram `ps`.
#[verifier::opaque]
pub open spec fn dgram_opened(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> credit_opened(h, a, #[trigger] ps[j].frames[i])
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn credits_opened(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_opened(h, l.acts.take(n), ps))
}

/// One frame of a datagram, of which quic's log speaks.
#[verifier::spinoff_prover]
proof fn lemma_frame_opened(h: Seq<Ev>, a: Seq<Act>, log: Seq<SpecOutDatagram>, d: SpecOutDatagram, j: int, i: int)
    requires
        quic::rfc_close::credit_asked(bare(frames_in(h, a)), log_frames(log.push(d))),
        0 <= j < d.packets.len(),
        0 <= i < d.packets[j].frames.len(),
    ensures
        credit_opened(h, a, d.packets[j].frames[i]),
{
    reveal(credit_opened);
    reveal(quic::rfc_close::credit_asked);
    let g = bare(frames_in(h, a));
    if let SpecFrame::MaxStreamData { stream_id: id, .. } = d.packets[j].frames[i] {
        lemma_frame_sent(d.packets, j, i);
        let f = sent_frames(d.packets);
        let z = choose|z: int| 0 <= z < f.len() && f[z] == d.packets[j].frames[i];
        assert(log.push(d).drop_last() =~= log);
        assert(log_frames(log.push(d))[log_frames(log).len() + z] == f[z]);
        assert(quic::rfc_close::named(g, id));
        let x = choose|x: int| 0 <= x < g.len() && ((#[trigger] g[x]) is Stream || g[x] is ResetStream) && quic::streams::frame_stream_id(g[x]) == Some(id);
        assert(frames_in(h, a)[x].f == g[x]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        0 <= n < l.acts.len(),
    ensures
        dgram_opened(h, l.acts.take(n), l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let l0 = Life { acts: a, ..l };
    reveal(stood);
    reveal(dgram_opened);
    let (now, d, v) = (ev_now(h[at]), last_dgram(q), q.h3s.conn);
    let c = lemma_step_poll(o, now, q, p, ev_data(h[at]));
    lemma_step_logs(o, now, q, p, ev_data(h[at]), c);
    crate::sent_known::lemma_step_len(o, now, q, p, ev_data(h[at]));
    lemma_in_log(h, cfg.chains, l0, o.log);
    lemma_rx_frames(v.rx_log);
    lemma_unfold_v_out_log(v);
    lemma_unfold_v_out_log(c);
    reveal(poll_gave);
    lemma_poll_ends(c, v, now, d);
    if v.v_phase_spec() is Open {
        quic::api_spec::credit::lemma_credit_asked(v);
        assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies credit_opened(h, a, #[trigger] ps[j].frames[i]) by {
            lemma_frame_opened(h, a, c.out_log, d, j, i);
        }
    } else {
        reveal(credit_opened);
    }
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_credits_opened(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        credits_opened(h, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(run_ok(h, cfg, run, units) && keys_ok(run)) by {
        reveal(server_ok_run);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_opened(h, l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
            let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
            lemma_dgram_opened(h, cfg, l, n, s, o, q, p);
        }
    }
    reveal(credits_opened);
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_opened_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        credits_opened(h, l),
    ensures
        credits_opened(h, m),
{
    hide(tls);
    reveal(credits_opened);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_opened(h, m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(dgram_opened(h, a, ps));
            lemma_folds(h, cfg, l, m, a, b);
            reveal(dgram_opened);
            reveal(credit_opened);
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies credit_opened(h, b, #[trigger] ps[j].frames[x]) by {
                assert(credit_opened(h, a, ps[j].frames[x]));
            }
        }
    }
}

/// Frame `i` of packet `j` of act `n`.
pub proof fn lemma_opened_frame(h: Seq<Ev>, l: Life, n: int, j: int, i: int)
    requires
        credits_opened(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        credit_opened(h, l.acts.take(n), l.acts[n]->Sent_ps[j].frames[i]),
{
    reveal(credits_opened);
    assert(dgram_opened(h, l.acts.take(n), l.acts[n]->Sent_ps));
    reveal(dgram_opened);
}

} // verus!
