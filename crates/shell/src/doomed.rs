//! What each step of a received packet makes of a packet in flight is what the model decides of it (`master::fate`; RFC 9002 A.7, §6.1; master
//! clause B7): acknowledged if a frame named it before anything declared it lost, lost if a frame left it behind. `fated` says which packets are
//! still undecided after the packet's frames; this says of the others, step by step, which way they went.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::holds;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detects, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, lemma_grew_refl, lemma_grew_trans};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_steps_kept;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_verdict::ruled;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// What became of the detected packet `f` is what the first `n` frames of `o`'s packet, or anything before, decided.
pub open spec fn doom(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, f: Fate) -> bool {
    &&& f.space == sp(o->Opened_p.kind)
    &&& forall|j: int| 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == f.r.pn && pkts(h, q)[j].counts
        ==> fate(h, cfg, l, q, o, n, pkts(h, q)[j]) == Some(f.lost)
}

/// So of all that a step detects.
/// A packet that one of the first `n` frames declared lost, with the estimates `rtts` then: those are what that frame left (RFC 9002 A.7 samples
/// before it looks for losses), which is what the statement prices the loss by (`master::lost_rtt`).
pub open spec fn dated(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, rtts: Map<PathId, SpecPathRtt>, f: Fate) -> bool {
    forall|j: int, z: PathId|
        0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == f.r.pn && pkts(h, q)[j].counts
            && #[trigger] rtts.contains_key(z) ==> exists|m: int|
            #[trigger] lost_by_frame(h, cfg, l, q, o, pkts(h, q)[j], m) && m <= n && rtt_acked(h, cfg, l, q, o, m, pkts(h, q)[j].to) == rtts[z]
}

pub open spec fn doom_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, act: LdAct) -> bool {
    &&& forall|m: int| 0 <= m < detects(s, act).len() ==> doom(h, cfg, l, q, o, n, #[trigger] detects(s, act)[m])
    &&& act is Lost ==> act->Lost_mad == their_mad(tls(h, cfg, l, q).1) && forall|m: int|
        0 <= m < detects(s, act).len() ==> dated(h, cfg, l, q, o, n, s.v.rtt, #[trigger] detects(s, act)[m])
}

proof fn lemma_dated_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, rtts: Map<PathId, SpecPathRtt>, f: Fate)
    requires
        dated(h, cfg, l, q, o, n, rtts, f),
    ensures
        dated(h, cfg, l, q, o, n + 1, rtts, f),
{
    assert forall|j: int, z: PathId|
        0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == f.r.pn && pkts(h, q)[j].counts
            && #[trigger] rtts.contains_key(z) implies exists|m: int|
            #[trigger] lost_by_frame(h, cfg, l, q, o, pkts(h, q)[j], m) && m <= n + 1 && rtt_acked(h, cfg, l, q, o, m, pkts(h, q)[j].to) == rtts[z] by {
        let m = choose|m: int| #[trigger] lost_by_frame(h, cfg, l, q, o, pkts(h, q)[j], m) && m <= n && rtt_acked(h, cfg, l, q, o, m, pkts(h, q)[j].to) == rtts[z];
    }
}

/// And of the steps `i` to `j` of `r`.
#[verifier::opaque]
pub open spec fn doomed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, i: int, j: int) -> bool {
    forall|w: int| i <= w < j ==> doom_at(h, cfg, l, q, o, n, r.at(w), (#[trigger] r.steps[w]).act)
}

/// A verdict of the first frames stands after one more.
proof fn lemma_doom_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, f: Fate)
    requires
        doom(h, cfg, l, q, o, n, f),
        0 <= n < o->Opened_p.frames.len(),
    ensures
        doom(h, cfg, l, q, o, n + 1, f),
{
    assert forall|j: int| 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == f.r.pn && pkts(h, q)[j].counts implies
        fate(h, cfg, l, q, o, n + 1, pkts(h, q)[j]) == Some(f.lost) by {
        assert(fate(h, cfg, l, q, o, n, pkts(h, q)[j]) == Some(f.lost));
    }
}

/// Frame `n`, the ACK `x`, whose steps are those of `b` after `a`, and before it steps of no frame since `m`.
#[verifier::spinoff_prover]
pub proof fn lemma_doomed_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: LdRun, a: LdRun, b: LdRun, z: PathId, to: Addr, x: SpecAck)
    requires
        one_home(h, cfg, l, q, o, to),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(x),
        mid(h, cfg, l, q, o, n, a.now_state(), z, to),
        mid(h, cfg, l, q, o, n + 1, b.now_state(), z, to),
        ld_idle(m, a),
        b.grew(a),
        forall|w: int| a.steps.len() <= w < b.steps.len() ==> #[trigger] ruled(a.now_state(), b, w, o->Opened_p.kind, x),
        forall|w: int| a.steps.len() <= w < b.steps.len() && (#[trigger] b.steps[w]).act is Lost ==> b.at(w).v.rtt == b.now_state().v.rtt
            && b.steps[w].act->Lost_mad == their_mad(tls(h, cfg, l, q).1),
    ensures
        doomed(h, cfg, l, q, o, n + 1, b, m.steps.len() as int, b.steps.len() as int),
{
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let (f, g) = (a.now_state().fl[sp(k)], b.now_state().fl[sp(k)]);
    lemma_grew_refl(a);
    lemma_steps_kept(a, a, b);
    assert forall|w: int| m.steps.len() <= w < b.steps.len() implies doom_at(h, cfg, l, q, o, n + 1, b.at(w), (#[trigger] b.steps[w]).act) by {
        let d = detects(b.at(w), b.steps[w].act);
        if w < a.steps.len() {
            assert(no_frames(a.steps[w].act)) by {
                reveal(ld_idle);
            }
            assert(b.steps[w] == a.steps[w]);
        } else {
            assert(ruled(a.now_state(), b, w, k, x));
            if b.steps[w].act is Lost {
                assert forall|v: int| 0 <= v < d.len() implies dated(h, cfg, l, q, o, n + 1, b.at(w).v.rtt, #[trigger] d[v]) by {
                    assert(d[v].lost);
                    assert(b.at(w).v.rtt == b.now_state().v.rtt);
                    let y = choose|y: int| 0 <= y < f.len() && (#[trigger] f[y]).pn == d[v].r.pn;
                    assert forall|j: int, p: PathId|
                        0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == d[v].r.pn && xs[j].counts
                            && #[trigger] b.at(w).v.rtt.contains_key(p) implies exists|i: int|
                            #[trigger] lost_by_frame(h, cfg, l, q, o, xs[j], i) && i <= n + 1 && rtt_acked(h, cfg, l, q, o, i, xs[j].to) == b.at(w).v.rtt[p] by {
                        reveal(mid);
                        assert(p == z);
                        assert(of_pkt(xs, k, a.now_state(), z, y));
                        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(f[y], xs[i], z);
                        assert(i == j);
                        assert(aloft(f, xs[j], z));
                        assert(fate(h, cfg, l, q, o, n, xs[j]) is None);
                        if aloft(g, xs[j], z) {
                            let u = choose|u: int| 0 <= u < g.len() && rec_is(#[trigger] g[u], xs[j], z);
                            assert(holds(g, d[v].r.pn));
                        }
                        assert(fate(h, cfg, l, q, o, n + 1, xs[j]) == Some(true));
                        assert(xs[j].to == to);
                        assert(lost_by_frame(h, cfg, l, q, o, xs[j], n + 1));
                    }
                }
            }
            assert forall|v: int| 0 <= v < d.len() implies doom(h, cfg, l, q, o, n + 1, #[trigger] d[v]) by {
                let y = choose|y: int| 0 <= y < f.len() && (#[trigger] f[y]).pn == d[v].r.pn;
                assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == d[v].r.pn && xs[j].counts implies fate(
                    h,
                    cfg,
                    l,
                    q,
                    o,
                    n + 1,
                    xs[j],
                ) == Some(d[v].lost) by {
                    reveal(mid);
                    assert(of_pkt(xs, k, a.now_state(), z, y));
                    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(f[y], xs[i], z);
                    assert(i == j);
                    assert(aloft(f, xs[j], z));
                    assert(fate(h, cfg, l, q, o, n, xs[j]) is None);
                    if aloft(g, xs[j], z) {
                        let u = choose|u: int| 0 <= u < g.len() && rec_is(#[trigger] g[u], xs[j], z);
                        assert(holds(g, d[v].r.pn));
                    }
                    assert(fate(h, cfg, l, q, o, n + 1, xs[j]) is Some);
                }
            }
        }
    }
    reveal(doomed);
}

/// The steps `i` to those of `m`, after `n` frames, and on to `m2` with one more.
pub proof fn lemma_doomed_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int, m: LdRun, m2: LdRun)
    requires
        0 <= n < o->Opened_p.frames.len(),
        0 <= i <= m.steps.len(),
        doomed(h, cfg, l, q, o, n, m, i, m.steps.len() as int),
        m2 == m || m2.grew(m) && doomed(h, cfg, l, q, o, n + 1, m2, m.steps.len() as int, m2.steps.len() as int),
    ensures
        doomed(h, cfg, l, q, o, n + 1, m2, i, m2.steps.len() as int),
{
    reveal(doomed);
    let u = m.steps.len() as int;
    if m2 != m {
        lemma_grew_refl(m);
        lemma_before(m, m, m2);
        lemma_steps_kept(m, m, m2);
        assert(m2.first == m.first) by {
            reveal(LdRun::grew);
        }
    }
    assert forall|w: int| i <= w < m2.steps.len() implies doom_at(h, cfg, l, q, o, n + 1, m2.at(w), (#[trigger] m2.steps[w]).act) by {
        if w < u {
            assert(m2.steps[w] == m.steps[w]);
            assert(m2.at(w) == m.at(w)) by {
                if w > 0 {
                    assert(m2.steps[w - 1] == m.steps[w - 1]);
                }
            }
            let d = detects(m.at(w), m.steps[w].act);
            assert(doom_at(h, cfg, l, q, o, n, m.at(w), m.steps[w].act));
            assert forall|v: int| 0 <= v < d.len() implies doom(h, cfg, l, q, o, n + 1, #[trigger] d[v]) by {
                lemma_doom_on(h, cfg, l, q, o, n, d[v]);
            }
            if m.steps[w].act is Lost {
                assert forall|v: int| 0 <= v < d.len() implies dated(h, cfg, l, q, o, n + 1, m.at(w).v.rtt, #[trigger] d[v]) by {
                    lemma_dated_on(h, cfg, l, q, o, n, m.at(w).v.rtt, d[v]);
                }
            }
        }
    }
}

/// They are steps of any longer history.
pub proof fn lemma_doomed_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int, m: LdRun, r: LdRun)
    requires
        0 <= i <= m.steps.len(),
        doomed(h, cfg, l, q, o, n, m, i, m.steps.len() as int),
        r.grew(m),
    ensures
        doomed(h, cfg, l, q, o, n, r, i, m.steps.len() as int),
{
    reveal(doomed);
    lemma_grew_refl(m);
    lemma_steps_kept(m, m, r);
    assert(r.first == m.first) by {
        reveal(LdRun::grew);
    }
    assert forall|w: int| i <= w < m.steps.len() implies doom_at(h, cfg, l, q, o, n, r.at(w), (#[trigger] r.steps[w]).act) by {
        assert(r.steps[w] == m.steps[w]);
        assert(r.at(w) == m.at(w)) by {
            if w > 0 {
                assert(r.steps[w - 1] == m.steps[w - 1]);
            }
        }
        assert(doom_at(h, cfg, l, q, o, n, m.at(w), m.steps[w].act));
    }
}

} // verus!
