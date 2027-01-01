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
#[allow(unused_imports)]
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

/// The round trips `est` are the one that the frame left which decided the lost packet `f`.
pub open spec fn doom_est(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, est: Map<PathId, SpecPathRtt>, f: Fate) -> bool {
    forall|p: PathId, j: int| #[trigger] est.contains_key(p) && 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == f.r.pn
        && pkts(h, q)[j].counts ==> est[p] == rtt_upto(h, cfg, l, q, o, n, pkts(h, q)[j], current_path(h, cfg, l, q))
}

/// So of all that a step detects.
pub open spec fn doom_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, act: LdAct) -> bool {
    forall|m: int| 0 <= m < detects(s, act).len() ==> doom(h, cfg, l, q, o, n, #[trigger] detects(s, act)[m]) && (detects(s, act)[m].lost ==> doom_est(
        h,
        cfg,
        l,
        q,
        o,
        n,
        s.v.rtt,
        detects(s, act)[m],
    ))
}

/// And of the steps `i` to `j` of `r`.
#[verifier::opaque]
pub open spec fn doomed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, i: int, j: int) -> bool {
    forall|w: int| i <= w < j ==> doom_at(h, cfg, l, q, o, n, r.at(w), (#[trigger] r.steps[w]).act)
}

/// The first `n` frames, and nothing before, decided none of the packets that a step declares lost.
pub open spec fn unfated(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, act: LdAct) -> bool {
    forall|v: int, j: int| 0 <= v < detects(s, act).len() && 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == (#[trigger] detects(s, act)[v]).r.pn
        && pkts(h, q)[j].counts && detects(s, act)[v].lost ==> fate(h, cfg, l, q, o, n, pkts(h, q)[j]) is None
}

/// Each packet that a step declares lost is one of the packets sent that count.
pub open spec fn named(h: Seq<Ev>, q: Seq<Act>, o: Act, s: LdState, act: LdAct) -> bool {
    forall|v: int| 0 <= v < detects(s, act).len() && (#[trigger] detects(s, act)[v]).lost ==> exists|j: int| 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k
        == o->Opened_p.kind && pkts(h, q)[j].pn == detects(s, act)[v].r.pn && pkts(h, q)[j].counts
}

/// Two loss passes from step `i` to `j` of `r` are of different frames: after some `f` of the first `n`, what the earlier took is decided
/// and what the later takes is not.
#[verifier::opaque]
pub open spec fn parted(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, i: int, j: int) -> bool {
    &&& forall|w: int| i <= w < j && (#[trigger] r.steps[w]).act is Lost ==> named(h, q, o, r.at(w), r.steps[w].act) && unfated(h, cfg, l, q, o, 0, r.at(w), r.steps[w].act)
    &&& forall|u: int, w: int| i <= u < w < j && (#[trigger] r.steps[u]).act is Lost && (#[trigger] r.steps[w]).act is Lost ==> exists|f: int| 0 <= f <= n
        && #[trigger] doom_at(h, cfg, l, q, o, f, r.at(u), r.steps[u].act) && unfated(h, cfg, l, q, o, f, r.at(w), r.steps[w].act)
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

proof fn lemma_est_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, est: Map<PathId, SpecPathRtt>, f: Fate)
    requires
        doom(h, cfg, l, q, o, n, f),
        doom_est(h, cfg, l, q, o, n, est, f),
        0 <= n < o->Opened_p.frames.len(),
    ensures
        doom_est(h, cfg, l, q, o, n + 1, est, f),
{
    assert forall|p: PathId, j: int| #[trigger] est.contains_key(p) && 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn
        == f.r.pn && pkts(h, q)[j].counts implies est[p] == rtt_upto(h, cfg, l, q, o, n + 1, pkts(h, q)[j], current_path(h, cfg, l, q)) by {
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
            assert forall|v: int| 0 <= v < d.len() implies doom(h, cfg, l, q, o, n + 1, #[trigger] d[v]) && (d[v].lost ==> doom_est(
                h,
                cfg,
                l,
                q,
                o,
                n + 1,
                b.at(w).v.rtt,
                d[v],
            )) by {
                let y = choose|y: int| 0 <= y < f.len() && (#[trigger] f[y]).pn == d[v].r.pn;
                assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == d[v].r.pn && xs[j].counts implies fate(
                    h,
                    cfg,
                    l,
                    q,
                    o,
                    n + 1,
                    xs[j],
                ) == Some(d[v].lost) && fate(h, cfg, l, q, o, n, xs[j]) is None by {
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
                if d[v].lost {
                    assert(b.at(w).v.rtt == b.now_state().v.rtt);
                    assert forall|p: PathId, j: int| #[trigger] b.at(w).v.rtt.contains_key(p) && 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == d[v].r.pn
                        && xs[j].counts implies b.at(w).v.rtt[p] == rtt_upto(h, cfg, l, q, o, n + 1, xs[j], current_path(h, cfg, l, q)) by {
                        reveal(mid);
                        assert(fate(h, cfg, l, q, o, n, xs[j]) is None);
                    }
                }
            }
        }
    }
    reveal(doomed);
}

/// What that frame's steps take, the frames before it did not decide: it was in flight after them.
#[verifier::spinoff_prover]
pub proof fn lemma_unfated_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: LdRun, a: LdRun, b: LdRun, z: PathId, to: Addr, x: SpecAck)
    requires
        one_home(h, cfg, l, q, o, to),
        0 <= n < o->Opened_p.frames.len(),
        mid(h, cfg, l, q, o, n, a.now_state(), z, to),
        ld_idle(m, a),
        b.grew(a),
        forall|w: int| a.steps.len() <= w < b.steps.len() ==> #[trigger] ruled(a.now_state(), b, w, o->Opened_p.kind, x),
    ensures
        forall|w: int| m.steps.len() <= w < b.steps.len() ==> unfated(h, cfg, l, q, o, n, b.at(w), (#[trigger] b.steps[w]).act)
            && named(h, q, o, b.at(w), b.steps[w].act),
{
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let f = a.now_state().fl[sp(k)];
    lemma_grew_refl(a);
    lemma_steps_kept(a, a, b);
    assert forall|w: int| m.steps.len() <= w < b.steps.len() implies unfated(h, cfg, l, q, o, n, b.at(w), (#[trigger] b.steps[w]).act)
        && named(h, q, o, b.at(w), b.steps[w].act) by {
        let d = detects(b.at(w), b.steps[w].act);
        if w < a.steps.len() {
            assert(no_frames(a.steps[w].act)) by {
                reveal(ld_idle);
            }
            assert(b.steps[w] == a.steps[w]);
        } else {
            assert(ruled(a.now_state(), b, w, k, x));
            assert forall|v: int, j: int| 0 <= v < d.len() && 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == (#[trigger] d[v]).r.pn && xs[j].counts
                && d[v].lost implies fate(h, cfg, l, q, o, n, xs[j]) is None by {
                assert(holds(f, d[v].r.pn));
                lemma_held_undecided(h, cfg, l, q, o, n, a.now_state(), z, to, j, d[v].r.pn);
            }
            assert forall|v: int| 0 <= v < d.len() && (#[trigger] d[v]).lost implies exists|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].pn == d[v].r.pn
                && xs[j].counts by {
                assert(holds(f, d[v].r.pn));
                lemma_held_named(h, cfg, l, q, o, n, a.now_state(), z, to, d[v].r.pn);
            }
        }
    }
}

/// A number in flight is that of a packet sent that counts.
proof fn lemma_held_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, z: PathId, to: Addr, pn: u64)
    requires
        mid(h, cfg, l, q, o, n, s, z, to),
        holds(s.fl[sp(o->Opened_p.kind)], pn),
    ensures
        exists|j: int| 0 <= j < pkts(h, q).len() && (#[trigger] pkts(h, q)[j]).k == o->Opened_p.kind && pkts(h, q)[j].pn == pn && pkts(h, q)[j].counts,
{
    hide(fate);
    hide(pkts);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let f = s.fl[sp(k)];
    let y = choose|y: int| 0 <= y < f.len() && (#[trigger] f[y]).pn == pn;
    reveal(mid);
    assert(of_pkt(xs, k, s, z, y));
}

/// A number in flight after the first `n` frames: they decided nothing of its packet.
proof fn lemma_held_undecided(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, z: PathId, to: Addr, j: int, pn: u64)
    requires
        one_home(h, cfg, l, q, o, to),
        mid(h, cfg, l, q, o, n, s, z, to),
        holds(s.fl[sp(o->Opened_p.kind)], pn),
        0 <= j < pkts(h, q).len(),
        pkts(h, q)[j].k == o->Opened_p.kind && pkts(h, q)[j].pn == pn && pkts(h, q)[j].counts,
    ensures
        fate(h, cfg, l, q, o, n, pkts(h, q)[j]) is None,
{
    hide(fate);
    hide(pkts);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let f = s.fl[sp(k)];
    let y = choose|y: int| 0 <= y < f.len() && (#[trigger] f[y]).pn == pn;
    reveal(mid);
    assert(of_pkt(xs, k, s, z, y));
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(f[y], xs[i], z);
    assert(i == j) by {
        reveal(one_home);
        if i < j {
            assert(!(xs[i].k == xs[j].k && xs[i].pn == xs[j].pn));
        } else if j < i {
            assert(!(xs[j].k == xs[i].k && xs[j].pn == xs[i].pn));
        }
    }
    assert(aloft(f, xs[j], z));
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
            assert forall|v: int| 0 <= v < d.len() implies doom(h, cfg, l, q, o, n + 1, #[trigger] d[v]) && (d[v].lost ==> doom_est(
                h,
                cfg,
                l,
                q,
                o,
                n + 1,
                m.at(w).v.rtt,
                d[v],
            )) by {
                lemma_doom_on(h, cfg, l, q, o, n, d[v]);
                if d[v].lost {
                    lemma_est_on(h, cfg, l, q, o, n, m.at(w).v.rtt, d[v]);
                }
            }
        }
    }
}

/// What the frames leave undecided, nothing before had decided.
proof fn lemma_unfated_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, act: LdAct)
    requires
        unfated(h, cfg, l, q, o, n, s, act),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        unfated(h, cfg, l, q, o, 0, s, act),
{
    let (d, xs) = (detects(s, act), pkts(h, q));
    assert forall|v: int, j: int| 0 <= v < d.len() && 0 <= j < xs.len() && (#[trigger] xs[j]).k == o->Opened_p.kind && xs[j].pn == (#[trigger] d[v]).r.pn && xs[j].counts
        && d[v].lost implies fate(h, cfg, l, q, o, 0, xs[j]) is None by {
        if fate(h, cfg, l, q, o, 0, xs[j]) is Some {
            crate::home_look::lemma_fate_stays(h, cfg, l, q, o, 0, n, xs[j]);
        }
    }
}

/// Steps `i` to those of `m` after `n` frames, and on to `m2` with the steps of one more, which made at most one loss pass.
pub proof fn lemma_parted_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int, m: LdRun, m2: LdRun)
    requires
        0 <= n < o->Opened_p.frames.len(),
        0 <= i <= m.steps.len(),
        doomed(h, cfg, l, q, o, n, m, i, m.steps.len() as int),
        parted(h, cfg, l, q, o, n, m, i, m.steps.len() as int),
        m2 == m || m2.grew(m) && (forall|w: int| m.steps.len() <= w < m2.steps.len() ==> unfated(h, cfg, l, q, o, n, m2.at(w), (#[trigger] m2.steps[w]).act)
            && named(h, q, o, m2.at(w), m2.steps[w].act))
            && (forall|u: int, w: int| m.steps.len() <= u < w < m2.steps.len() && (#[trigger] m2.steps[u]).act is Lost ==> !((#[trigger] m2.steps[w]).act is Lost)),
    ensures
        parted(h, cfg, l, q, o, n + 1, m2, i, m2.steps.len() as int),
{
    reveal(doomed);
    reveal(parted);
    let c = m.steps.len() as int;
    if m2 != m {
        lemma_grew_refl(m);
        lemma_before(m, m, m2);
        lemma_steps_kept(m, m, m2);
        assert(m2.first == m.first) by {
            reveal(LdRun::grew);
        }
    }
    assert forall|w: int| 0 <= w < c implies #[trigger] m2.steps[w] == m.steps[w] && m2.at(w) == m.at(w) by {
        if w > 0 {
            assert(m2.steps[w - 1] == m.steps[w - 1]);
        }
    }
    assert forall|w: int| i <= w < m2.steps.len() && (#[trigger] m2.steps[w]).act is Lost implies named(h, q, o, m2.at(w), m2.steps[w].act)
        && unfated(h, cfg, l, q, o, 0, m2.at(w), m2.steps[w].act) by {
        if w < c {
            assert(m2.steps[w] == m.steps[w]);
        } else {
            assert(unfated(h, cfg, l, q, o, n, m2.at(w), m2.steps[w].act));
            lemma_unfated_first(h, cfg, l, q, o, n, m2.at(w), m2.steps[w].act);
        }
    }
    assert forall|u: int, w: int| i <= u < w < m2.steps.len() && (#[trigger] m2.steps[u]).act is Lost && (#[trigger] m2.steps[w]).act is Lost implies exists|f: int| 0 <= f <= n + 1
        && #[trigger] doom_at(h, cfg, l, q, o, f, m2.at(u), m2.steps[u].act) && unfated(h, cfg, l, q, o, f, m2.at(w), m2.steps[w].act) by {
        if w < c {
            assert(m2.steps[u] == m.steps[u] && m2.steps[w] == m.steps[w]);
            assert(m.steps[u].act is Lost && m.steps[w].act is Lost);
            let f = choose|f: int| 0 <= f <= n && #[trigger] doom_at(h, cfg, l, q, o, f, m.at(u), m.steps[u].act) && unfated(h, cfg, l, q, o, f, m.at(w), m.steps[w].act);
            assert(doom_at(h, cfg, l, q, o, f, m2.at(u), m2.steps[u].act));
        } else {
            assert(u < c);
            assert(m2.steps[u] == m.steps[u]);
            assert(doom_at(h, cfg, l, q, o, n, m.at(u), m.steps[u].act));
            assert(doom_at(h, cfg, l, q, o, n, m2.at(u), m2.steps[u].act));
            assert(unfated(h, cfg, l, q, o, n, m2.at(w), m2.steps[w].act));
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

/// The passes stay parted in any longer history.
pub proof fn lemma_parted_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int, m: LdRun, r: LdRun)
    requires
        0 <= i <= m.steps.len(),
        parted(h, cfg, l, q, o, n, m, i, m.steps.len() as int),
        r.grew(m),
    ensures
        parted(h, cfg, l, q, o, n, r, i, m.steps.len() as int),
{
    reveal(parted);
    let c = m.steps.len() as int;
    lemma_grew_refl(m);
    lemma_steps_kept(m, m, r);
    assert(r.first == m.first) by {
        reveal(LdRun::grew);
    }
    assert forall|w: int| 0 <= w < c implies #[trigger] r.steps[w] == m.steps[w] && r.at(w) == m.at(w) by {
        if w > 0 {
            assert(r.steps[w - 1] == m.steps[w - 1]);
        }
    }
    assert forall|w: int| i <= w < c && (#[trigger] r.steps[w]).act is Lost implies named(h, q, o, r.at(w), r.steps[w].act)
        && unfated(h, cfg, l, q, o, 0, r.at(w), r.steps[w].act) by {
        assert(r.steps[w] == m.steps[w]);
    }
    assert forall|u: int, w: int| i <= u < w < c && (#[trigger] r.steps[u]).act is Lost && (#[trigger] r.steps[w]).act is Lost implies exists|f: int| 0 <= f <= n
        && #[trigger] doom_at(h, cfg, l, q, o, f, r.at(u), r.steps[u].act) && unfated(h, cfg, l, q, o, f, r.at(w), r.steps[w].act) by {
        assert(r.steps[u] == m.steps[u] && r.steps[w] == m.steps[w]);
        assert(m.steps[u].act is Lost && m.steps[w].act is Lost);
        let f = choose|f: int| 0 <= f <= n && #[trigger] doom_at(h, cfg, l, q, o, f, m.at(u), m.steps[u].act) && unfated(h, cfg, l, q, o, f, m.at(w), m.steps[w].act);
        assert(doom_at(h, cfg, l, q, o, f, r.at(u), r.steps[u].act));
    }
}

} // verus!
