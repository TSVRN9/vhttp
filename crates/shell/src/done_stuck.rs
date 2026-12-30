//! A HANDSHAKE_DONE that is owed while loss recovery's record of packets is full was lost, every time it went (`done_dropped`).
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::decided::{acked_at_step, ack_stepped, agrees, decided};
#[cfg(verus_keep_ghost)]
use crate::decided::all_there;
#[cfg(verus_keep_ghost)]
use crate::home_ack::apart_all;
use crate::lives::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
use crate::outs::*;
use crate::master::*;
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_flying_sent, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::{acked_once, acks_rec, aloft, bears, Claim};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_once::{lemma_pending_bare, lone_done};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{lemma_flight, same_packet};
use quic::conn::HsDone;
use quic::datagram::{PathId, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::rec_frames::{descs, lemma_descs_done};
#[cfg(verus_keep_ghost)]
use quic::sent::RecFrame;

verus! {

/// A HANDSHAKE_DONE that the acts sent is a frame of a packet in flight that they sent.
proof fn lemma_done_flown(h: Seq<Ev>, a: Seq<Act>, z: int) -> (n: int)
    requires
        0 <= z < frames_out(h, a).len(),
        frames_out(h, a)[z].f is HandshakeDone,
    ensures
        0 <= n < flights(h, a).len(),
        flights(h, a)[n].p.kind == frames_out(h, a)[z].k,
        flights(h, a)[n].p.pn == frames_out(h, a)[z].pn,
        flights(h, a)[n].p.frames.contains(SpecFrame::HandshakeDone),
    decreases a.len(),
{
    let b = a.drop_last();
    let (fs, es) = (frames_out(h, a), frames_out(h, b));
    if z < es.len() {
        assert(fs[z] == es[z]);
        let n = lemma_done_flown(h, b, z);
        assert(flights(h, a)[n] == flights(h, b)[n]);
        n
    } else {
        let (ps, at) = (a.last()->Sent_ps, a.last()->Sent_at);
        let y = z - es.len();
        assert(fs[z] == frames_of(ev_now(h[at]), ev_peer(h[at]), ps)[y]);
        let (m, i) = crate::home_short::lemma_frames_from(ev_now(h[at]), ev_peer(h[at]), ps, y);
        let p = ps[m];
        assert(p.frames[i] == SpecFrame::HandshakeDone);
        assert(elic(p)) by {
            assert(ack_eliciting(spec_frame_type(p.frames[i])));
        }
        let j = crate::home_ack::lemma_flying_at(ps, m);
        let n = flights(h, b).len() + j;
        assert(flights(h, a)[n] == flown(h[at], ps)[j]);
        n
    }
}

/// Loss recovery's history `r` is of the packets in flight that the acts `a` sent, and says of them what `a` says; HANDSHAKE_DONE is
/// owed, so no record has it and none was acknowledged (`lone_done`). Then every packet sent with it was declared lost.
pub proof fn lemma_stuck_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        agrees(a, r, r.steps.len() as int),
        tied(sents(r.steps), flights(h, a), addrs),
        apart_all(pkts(h, a)),
        lone_done(r, HsDone::Pending),
        r.now_state().v.space_gen[2] == 0,
        hs_complete(h, cfg, l, a),
        forall|z: int| 0 <= z < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[z]).f is HandshakeDone ==> frames_out(h, a)[z].k is OneRtt,
    ensures
        done_dropped(h, cfg, l, a),
{
    let out = frames_out(h, a);
    assert forall|z: int| 0 <= z < out.len() && (#[trigger] out[z]).f is HandshakeDone implies is_lost(a, out[z].k, out[z].pn) by {
        let n = lemma_done_flown(h, a, z);
        lemma_done_lost(h, a, r, addrs, n);
    }
    reveal(done_dropped);
}

/// The same of the packet in flight sent `n`th.
#[verifier::spinoff_prover]
proof fn lemma_done_lost(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, n: int)
    requires
        ld_ok(r),
        agrees(a, r, r.steps.len() as int),
        tied(sents(r.steps), flights(h, a), addrs),
        apart_all(pkts(h, a)),
        lone_done(r, HsDone::Pending),
        r.now_state().v.space_gen[2] == 0,
        0 <= n < flights(h, a).len(),
        flights(h, a)[n].p.kind is OneRtt,
        flights(h, a)[n].p.frames.contains(SpecFrame::HandshakeDone),
    ensures
        is_lost(a, PacketKind::OneRtt, flights(h, a)[n].p.pn),
{
    let (k, len, p) = (PacketKind::OneRtt, r.steps.len() as int, flights(h, a)[n].p);
    let pn = p.pn;
    let done = Claim::Is(RecFrame::HandshakeDone);
    assert(sp(k) == 2);
    assert(n < sents(r.steps).len() && crate::recs::recorded(sents(r.steps)[n], flights(h, a)[n], addrs)) by {
        reveal(tied);
    }
    let s = sents(r.steps)[n];
    assert(s.0 == k && s.1.pn == pn && s.1.frames == descs(p.frames));
    lemma_descs_done(p.frames);
    assert(s.1.frames.contains(RecFrame::HandshakeDone));
    assert(sent_in(r, len, k, pn)) by {
        assert(r.steps.take(len) =~= r.steps);
        assert(sents(r.steps.take(len))[n] == s);
    }
    assert(decided(a, k, pn) || holds(r.at(len).fl[sp(k)], pn)) by {
        reveal(agrees);
        reveal(all_there);
        assert(r.at(len) == r.now_state());
    }
    assert(r.at(len) == r.now_state());
    lemma_pending_bare(r, HsDone::Pending);
    if holds(r.at(len).fl[sp(k)], pn) {
        let f = r.at(len).fl[2];
        let w = choose|w: int| 0 <= w < f.len() && (#[trigger] f[w]).pn == pn;
        lemma_record_done(h, a, r, addrs, len, w, n);
        assert(aloft(r.now_state(), done)) by {
            reveal(aloft);
            assert(bears(r.now_state().fl[2][w].frames, done));
        }
        assert(false);
    } else if is_acked(a, k, pn) {
        assert(ack_stepped(r, len, k, pn)) by {
            reveal(agrees);
        }
        let (t, x) = choose|t: int, x: int| 0 <= t < len && #[trigger] acked_at_step(r, t, x, k, pn);
        lemma_record_done(h, a, r, addrs, t, x, n);
        assert(acked_once(r, len, done)) by {
            reveal(acked_once);
            assert(acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, done));
        }
        assert(false);
    }
}

/// A record in flight with the number of the 1-RTT packet sent `n`th is that packet's.
#[verifier::spinoff_prover]
proof fn lemma_record_done(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, m: int, w: int, n: int)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, a), addrs),
        apart_all(pkts(h, a)),
        0 <= m <= r.steps.len(),
        0 <= w < r.at(m).fl[2].len(),
        0 <= n < sents(r.steps).len(),
        sents(r.steps)[n].0 is OneRtt,
        sents(r.steps)[n].1.pn == r.at(m).fl[2][w].pn,
    ensures
        r.at(m).fl[2][w].frames == sents(r.steps)[n].1.frames,
{
    let (k, len, pn) = (PacketKind::OneRtt, r.steps.len() as int, r.at(m).fl[2][w].pn);
    assert(sp(k) == 2);
    assert(holds(r.at(m).fl[sp(k)], pn));
    let x = lemma_flying_sent(r, m, k, pn);
    lemma_tied_at(h, a, r, addrs, n);
    lemma_tied_at(h, a, r, addrs, x);
    crate::home_short::lemma_flown_one(h, a, x, n);
    assert(x == n);
    assert(same_packet(sents(r.steps)[n].1, r.at(m).fl[sp(k)][w]));
    assert(quic::api_spec::ld_run::after_acked(sents(r.steps)[n].1).frames == sents(r.steps)[n].1.frames);
}

/// The packet in flight sent `n`th is the record loss recovery was given.
proof fn lemma_tied_at(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, n: int)
    requires
        tied(sents(r.steps), flights(h, a), addrs),
        0 <= n < sents(r.steps).len(),
    ensures
        n < flights(h, a).len(),
        flights(h, a)[n].p.kind == sents(r.steps)[n].0,
        flights(h, a)[n].p.pn == sents(r.steps)[n].1.pn,
        sents(r.steps)[n].1.frames == descs(flights(h, a)[n].p.frames),
        elic(flights(h, a)[n].p),
{
    reveal(tied);
    assert(crate::recs::recorded(sents(r.steps)[n], flights(h, a)[n], addrs));
}

} // verus!
