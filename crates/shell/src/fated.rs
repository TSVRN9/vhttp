//! What one packet received decides (master clauses B7 and B8: `fate`, `rtt_acked`), and what loss recovery does with it, are the
//! same, ACK frame by ACK frame: of a connection that hears its client from one address only, so that recovery has one path. The
//! model's three folds read each other, so they are proved together: `mid` is what holds after `n` of the packet's frames.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use crate::home_wait::*;
use crate::home_near::*;
use crate::doomed::*;
#[cfg(verus_keep_ghost)]
use quic::ack::{ack_contains, ack_range};
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{ack_delay_us, loss_delay_spec, rtt_ack_delay, rtt_update, sp, sub0};
use quic::api::recovery::AckTp;
use quic::api_spec::conn_api::SpecRecord;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{acks_new, did_one, ld_acked, sample_due, space_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, rfc_lost};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_verdict::lemma_ruled;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// `r` is recovery's record of the packet `x`, on slot `z`.
pub open spec fn rec_is(r: SpecRecord, x: Pkt, z: PathId) -> bool {
    r.pn == x.pn && r.time == x.time && r.path == z
}

/// `x` is in flight in `fl`.
pub open spec fn aloft(fl: Seq<SpecRecord>, x: Pkt, z: PathId) -> bool {
    exists|y: int| 0 <= y < fl.len() && rec_is(#[trigger] fl[y], x, z)
}

/// The packets `xs` of space `k` that are in flight: they, and no other, are those that `open` says are undecided.
pub open spec fn aloft_all(xs: Seq<Pkt>, k: PacketKind, s: LdState, z: PathId, open: spec_fn(Pkt) -> bool) -> bool {
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts ==> open(xs[i]) == aloft(s.fl[sp(k)], xs[i], z)
    &&& forall|y: int| 0 <= y < s.fl[sp(k)].len() ==> #[trigger] of_pkt(xs, k, s, z, y)
}

/// The packet in flight `y` is one of `xs`, sent in its path's current epoch.
pub open spec fn of_pkt(xs: Seq<Pkt>, k: PacketKind, s: LdState, z: PathId, y: int) -> bool {
    let r = s.fl[sp(k)][y];
    &&& r.time <= s.clock && r.epoch == s.v.cc[z].epoch
    &&& exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(r, xs[i], z)
}

/// The path table has the slot `z` alone.
pub open spec fn alone(s: LdState, z: PathId) -> bool {
    s.v.rtt.contains_key(z) && s.v.cc.contains_key(z) && forall|q: PathId| #[trigger] s.v.rtt.contains_key(q) ==> q == z
}

/// What the lemmas below need of the acts `q` before the packet that `o` opened, for the client's one address `to`.
pub open spec fn one_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, to: Addr) -> bool {
    let xs = pkts(h, q);
    &&& o is Opened
    &&& current_path(h, cfg, l, q) == to
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> xs[i].to == to && !too_old(h, q, xs[i])
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> xs[i].eliciting
    &&& forall|i: int, j: int| 0 <= i < j < xs.len() ==> !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn)
    &&& forall|n: int| 0 <= n <= o->Opened_p.frames.len() ==> !#[trigger] confirms(h, q.push(cut_to(o, n)), to)
}

/// The transport parameters by which an ACK Delay is read.
pub open spec fn tp_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, tp: AckTp) -> bool {
    let ev = tls(h, cfg, l, q).1;
    tp.exp == their_tp(ev).ack_delay_exponent && tp.mad == their_mad(ev)
}

/// The largest that the first `n` frames of `o`, and all before it, named.
pub open spec fn top_after(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int) -> Option<u64> {
    let p = o->Opened_p;
    top_of(top_named(frames_in(h, q), p.kind), top_named(frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n)), p.kind))
}

/// After the first `n` frames of the packet that `o` opened, recovery's state `s` is the model's.
#[verifier::opaque]
pub open spec fn mid(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, z: PathId, to: Addr) -> bool {
    let k = o->Opened_p.kind;
    &&& alone(s, z)
    &&& s.la[sp(k)] == top_after(h, q, o, n)
    &&& s.v.rtt[z] == rtt_acked(h, cfg, l, q, o, n, to)
    &&& aloft_all(pkts(h, q), k, s, z, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None)
}

pub proof fn lemma_find(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(x) ==> x.k == k && x.pn == pn && exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == x,
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].pn == pn ==> find_pkt(xs, k, pn) is Some,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        lemma_find(ys, k, pn);
        assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].pn == pn implies find_pkt(xs, k, pn) is Some by {
            if i < ys.len() {
                assert(ys[i] == xs[i]);
            }
        }
        if let Some(x) = find_pkt(ys, k, pn) {
            let i = choose|i: int| 0 <= i < ys.len() && #[trigger] ys[i] == x;
            assert(xs[i] == ys[i]);
        }
        assert(xs[xs.len() - 1] == xs.last());
    }
}

/// Frame `n`'s part of `top_after`.
pub proof fn lemma_top_step(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int)
    requires
        0 <= n < o->Opened_p.frames.len(),
    ensures
        top_after(h, q, o, n + 1) == (match o->Opened_p.frames[n] {
            SpecFrame::Ack(a) => Some(top(top_after(h, q, o, n), a.largest)),
            _ => top_after(h, q, o, n),
        }),
{
    let p = o->Opened_p;
    let (f, g) = (frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n)), frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n + 1)));
    assert(g.drop_last() =~= f);
    assert(g.last().f == p.frames[n] && g.last().k == p.kind);
}

/// The frame is news when it acknowledges a packet in flight, and then an ack-eliciting one.
proof fn lemma_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, z: PathId, to: Addr, a: SpecAck)
    requires
        one_home(h, cfg, l, q, o, to),
        mid(h, cfg, l, q, o, n, s, z, to),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
    ensures
        news(h, cfg, l, q, o, n) == acks_new(s, o->Opened_p.kind, a),
        news_eliciting(h, cfg, l, q, o, n) == acks_new(s, o->Opened_p.kind, a),
{
    reveal(mid);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let fl = s.fl[sp(k)];
    if acks_new(s, k, a) {
        let y = choose|y: int| 0 <= y < fl.len() && ack_contains(a, (#[trigger] fl[y]).pn);
        assert(of_pkt(xs, k, s, z, y));
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(fl[y], xs[i], z);
        assert(aloft(fl, xs[i], z));
        assert(xs[i].eliciting);
    }
    if news(h, cfg, l, q, o, n) || news_eliciting(h, cfg, l, q, o, n) {
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts && names_pkt(o->Opened_p.frames[n], k, xs[i]) && fate(h, cfg, l, q, o, n, xs[i]) is None;
        let j = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).eliciting && names_pkt(o->Opened_p.frames[n], k, xs[i]) && fate(h, cfg, l, q, o, n, xs[i]) is None;
        lemma_eliciting_counts(h, q);
        let m = if news(h, cfg, l, q, o, n) { i } else { j };
        assert(xs[m].counts && aloft(fl, xs[m], z));
        let y = choose|y: int| 0 <= y < fl.len() && rec_is(#[trigger] fl[y], xs[m], z);
        assert(ack_contains(a, fl[y].pn));
    }
}

/// Ack-eliciting packets are in flight (RFC 9002 §2).
pub proof fn lemma_eliciting_counts(h: Seq<Ev>, a: Seq<Act>)
    ensures
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).eliciting ==> pkts(h, a)[i].counts,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_eliciting_counts(h, b);
        assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).eliciting implies pkts(h, a)[i].counts by {
            if i < pkts(h, b).len() {
                assert(pkts(h, a)[i] == pkts(h, b)[i]);
            }
        }
    }
}

/// The round trip after an ACK frame.
#[verifier::spinoff_prover]
proof fn lemma_rtt_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, z: PathId, w: PathId, to: Addr, a: SpecAck, now: u64, tp: AckTp)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        now == time_of(h, q.push(o)),
        s.clock <= now,
        mid(h, cfg, l, q, o, n, s, z, to),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
        ack_told(s, t, o->Opened_p.kind, a, now, tp, w),
    ensures
        t.v.rtt[z] == rtt_acked(h, cfg, l, q, o, n + 1, to),
        alone(t, z),
{
    lemma_news(h, cfg, l, q, o, n, s, z, to, a);
    reveal(mid);
    reveal(ack_told);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let fl = s.fl[sp(k)];
    lemma_find(xs, k, a.largest);
    assert(!confirms(h, q.push(cut_to(o, n + 1)), to));
    let ev = tls(h, cfg, l, q).1;
    if sample_due(s, k, a) {
        lemma_due_new(s, k, a);
        let y = choose|x: int| 0 <= x < fl.len() && (#[trigger] fl[x]).pn == a.largest && fl[x].epoch == s.v.cc[fl[x].path].epoch;
        assert(of_pkt(xs, k, s, z, y));
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(fl[y], xs[i], z);
        let v = find_pkt(xs, k, a.largest)->0;
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j] == v;
        assert(i == j);
        assert(aloft(fl, xs[i], z));
        assert(fate(h, cfg, l, q, o, n, v) is None);
        assert(sub0(now, fl[y].time) == (now - v.time) as u64);
        let e = their_tp(ev).ack_delay_exponent;
        assert(ack_delay_us(a.delay, tp.exp) == u64_capped((a.delay as nat) * pow2(e as nat)));
        assert(t.v.rtt == s.v.rtt.insert(z, rtt_update(s.v.rtt[z], sub0(now, fl[y].time), rtt_ack_delay(k, ack_delay_us(a.delay, tp.exp), tp.mad), now)));
    } else {
        assert(t.v.rtt == s.v.rtt);
        if let Some(v) = find_pkt(xs, k, a.largest) {
            let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j] == v;
            if v.counts && fate(h, cfg, l, q, o, n, v) is None {
                assert(aloft(fl, xs[j], z));
                let y = choose|y: int| 0 <= y < fl.len() && rec_is(#[trigger] fl[y], xs[j], z);
                assert(of_pkt(xs, k, s, z, y));
                assert(sample_due(s, k, a));
            }
        }
    }
}

/// `t` holds what `s` did, less what leaves.
proof fn lemma_aloft_step(xs: Seq<Pkt>, k: PacketKind, s: LdState, t: LdState, z: PathId, w: PathId, a: SpecAck, now: u64, tp: AckTp, was: spec_fn(Pkt) -> bool, is: spec_fn(Pkt) -> bool, la: u64, d: u64)
    requires
        aloft_all(xs, k, s, z, was),
        ack_told(s, t, k, a, now, tp, w),
        s.v.cc.contains_key(z),
        la == top(s.la[sp(k)], a.largest),
        acks_new(s, k, a) ==> d == loss_delay_spec(t.v.rtt[w]),
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts ==> is(xs[i]) == (was(xs[i]) && !(ack_contains(a, xs[i].pn)
            || acks_new(s, k, a) && overtaken(xs[i], Some(la), now, d))),
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn),
    ensures
        aloft_all(xs, k, t, z, is),
{
    reveal(ack_told);
    let (f, g) = (s.fl[sp(k)], t.fl[sp(k)]);
    assert forall|y: int| 0 <= y < g.len() implies #[trigger] of_pkt(xs, k, t, z, y) by {
        assert(has(f, g[y]));
        let m = choose|m: int| 0 <= m < f.len() && same_pkt(#[trigger] f[m], g[y]);
        assert(of_pkt(xs, k, s, z, m));
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_is(f[m], xs[i], z);
        assert(rec_is(g[y], xs[i], z));
    }
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies is(xs[i]) == aloft(g, xs[i], z) by {
        let x = xs[i];
        if aloft(g, x, z) {
            let y = choose|y: int| 0 <= y < g.len() && rec_is(#[trigger] g[y], x, z);
            assert(has(f, g[y]));
            let m = choose|m: int| 0 <= m < f.len() && same_pkt(#[trigger] f[m], g[y]);
            assert(rec_is(f[m], x, z));
            assert(same_pkt(g[y], f[m]));
            assert(has(g, f[m]));
            assert(!leaves(s, t, k, a, now, w, f[m]));
        } else if was(x) {
            let m = choose|m: int| 0 <= m < f.len() && rec_is(#[trigger] f[m], x, z);
            if has(g, f[m]) {
                let y = choose|y: int| 0 <= y < g.len() && same_pkt(#[trigger] g[y], f[m]);
                assert(rec_is(g[y], x, z));
            }
            assert(leaves(s, t, k, a, now, w, f[m]));
        }
    }
}

/// An ACK frame: the state after it is the model's.
#[verifier::spinoff_prover]
proof fn lemma_mid_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, z: PathId, w: PathId, to: Addr, a: SpecAck, now: u64, tp: AckTp)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        now == time_of(h, q.push(o)),
        s.clock <= now,
        s.la.len() == 3,
        mid(h, cfg, l, q, o, n, s, z, to),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
        ack_told(s, t, o->Opened_p.kind, a, now, tp, w),
    ensures
        mid(h, cfg, l, q, o, n + 1, t, z, to),
        t.clock == s.clock,
{
    lemma_rtt_step(h, cfg, l, q, o, n, s, t, z, w, to, a, now, tp);
    lemma_news(h, cfg, l, q, o, n, s, z, to, a);
    lemma_top_step(h, q, o, n);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let was = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let is = |x: Pkt| fate(h, cfg, l, q, o, n + 1, x) is None;
    let la = top(s.la[sp(k)], a.largest);
    let d = loss_delay_spec(rtt_acked(h, cfg, l, q, o, n + 1, to));
    assert(top_after(h, q, o, n + 1) == Some(la) && aloft_all(xs, k, s, z, was) && s.v.cc.contains_key(z)) by {
        reveal(mid);
    }
    assert(t.la[sp(k)] == Some(la) && t.clock == s.clock && (acks_new(s, k, a) ==> t.v.rtt.contains_key(w))) by {
        reveal(ack_told);
    }
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies is(xs[i]) == (was(xs[i]) && !(ack_contains(
        a, xs[i].pn) || acks_new(s, k, a) && overtaken(xs[i], Some(la), now, d))) by {
        reveal_with_fuel(fate, 1);
    }
    lemma_aloft_step(xs, k, s, t, z, w, a, now, tp, was, is, la, d);
    reveal(mid);
}

/// Another frame decides nothing.
proof fn lemma_mid_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, z: PathId, to: Addr)
    requires
        one_home(h, cfg, l, q, o, to),
        mid(h, cfg, l, q, o, n, s, z, to),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
    ensures
        mid(h, cfg, l, q, o, n + 1, s, z, to),
{
    reveal(mid);
    lemma_top_step(h, q, o, n);
    assert(!confirms(h, q.push(cut_to(o, n + 1)), to));
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    assert forall|x: Pkt| fate(h, cfg, l, q, o, n + 1, x) == #[trigger] fate(h, cfg, l, q, o, n, x) by {
        assert(!news(h, cfg, l, q, o, n));
    }
    let was = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let is = |x: Pkt| fate(h, cfg, l, q, o, n + 1, x) is None;
    assert(forall|x: Pkt| #[trigger] was(x) == is(x));
}

/// Steps that no frame decides leave the state the model's, if the space is not given up.
proof fn lemma_mid_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, z: PathId, to: Addr)
    requires
        mid(h, cfg, l, q, o, n, s, z, to),
        still(s, t, o->Opened_p.kind),
        o->Opened_p.kind is OneRtt || t.v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid(h, cfg, l, q, o, n, t, z, to),
{
    reveal(mid);
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    assert(t.v.cc.contains_key(z)) by {
        assert(t.v.cc.dom().contains(z) == s.v.cc.dom().contains(z));
    }
    assert forall|y: int| 0 <= y < t.fl[sp(k)].len() implies #[trigger] of_pkt(xs, k, t, z, y) by {
        assert(of_pkt(xs, k, s, z, y));
    }
}

/// Frame `n - 1`, an ACK, from `a` to `b`, after `m`, where the frames before it left the model's state.
#[verifier::spinoff_prover]
proof fn lemma_next_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, m: LdRun, a: LdRun, b: LdRun, z: PathId, to: Addr, at: u64, tp: AckTp, x: SpecAck)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        clamped(at, m.now_state().clock) == time_of(h, q.push(o)),
        mid(h, cfg, l, q, o, n - 1, m.now_state(), z, to),
        0 < n <= o->Opened_p.frames.len(),
        ld_ok(a) && ld_ok(b),
        ld_idle(m, a),
        one_path(m, a) && one_path(a, b),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp),
        o->Opened_p.frames[n - 1] == SpecFrame::Ack(x),
        lately(h, cfg, l, q, o, n - 1, m.now_state()),
        set_by(h, cfg, l, q, o, n - 1, c, m.now_state(), z),
    ensures
        b.now_state().clock == m.now_state().clock,
        mid(h, cfg, l, q, o, n, b.now_state(), z, to),
        lately(h, cfg, l, q, o, n, b.now_state()),
        set_by(h, cfg, l, q, o, n, c, b.now_state(), z),
        b.grew(m),
        unspent(b.now_state(), o->Opened_p.kind),
        doomed(h, cfg, l, q, o, n, b, m.steps.len() as int, b.steps.len() as int),
        forall|w: int| m.steps.len() <= w < b.steps.len() ==> unfated(h, cfg, l, q, o, n - 1, b.at(w), (#[trigger] b.steps[w]).act)
            && named(h, q, o, b.at(w), b.steps[w].act),
        forall|u: int, w: int| m.steps.len() <= u < w < b.steps.len() && (#[trigger] b.steps[u]).act is Lost ==> !((#[trigger] b.steps[w]).act is Lost),
{
    hide(one_home);
    hide(tp_is);
    hide(ld_acked);
    let k = o->Opened_p.kind;
    assert(ld_acked(a, b, k, x, at, tp) && space_kept(a, k));
    assert(m.steps.len() <= a.steps.len()) by {
        reveal(ld_idle);
    }
    lemma_still(m, a, k, a.steps.len() as int);
    assert(a.at(a.steps.len() as int) == a.now_state());
    lemma_mid_still(h, cfg, l, q, o, n - 1, m.now_state(), a.now_state(), z, to);
    let t = clamped(at, a.now_state().clock);
    assert(quic::api_spec::ld_heard::ld_ack(a, b, k, x, t, tp.mad) && quic::api_spec::ld_heard::ld_ran(a, b, k, x, t, tp)) by {
        reveal(ld_acked);
    }
    let w = lemma_told(a, b, k, x, t, tp);
    lemma_three(a, a.steps.len() as int);
    lemma_mid_ack(h, cfg, l, q, o, n - 1, a.now_state(), b.now_state(), z, w, to, x, t, tp);
    lemma_news(h, cfg, l, q, o, n - 1, a.now_state(), z, to, x);
    assert(top_after(h, q, o, n) == Some(top(a.now_state().la[sp(k)], x.largest))) by {
        reveal(mid);
        reveal(ack_told);
    }
    lemma_ruled(a, b, k, x, t, tp);
    assert(unspent(b.now_state(), k)) by {
        reveal(ack_told);
    }
    lemma_doomed_ack(h, cfg, l, q, o, n - 1, m, a, b, z, to, x);
    lemma_unfated_ack(h, cfg, l, q, o, n - 1, m, a, b, z, to, x);
    lemma_one_pass(m, a, b, k, x, t, tp);
    lemma_idle_grew(m, a);
    lemma_grew_trans(m, a, b);
    lemma_lately_ack(h, cfg, l, q, o, n - 1, m, a, b, x, t, tp, w);
    assert(forall|p: PathId| #[trigger] b.now_state().v.rtt.contains_key(p) ==> p == z) by {
        reveal(mid);
    }
    lemma_fresh_ack(h, cfg, l, q, o, n - 1, c, m, a, b, z, x, t, tp, w);
}

/// The steps of no frame from `m` to `a`, then those of an ACK frame to `b`: at most one is a loss pass.
proof fn lemma_one_pass(m: LdRun, a: LdRun, b: LdRun, k: PacketKind, x: SpecAck, t: u64, tp: AckTp)
    requires
        ld_idle(m, a),
        quic::api_spec::ld_heard::ld_ack(a, b, k, x, t, tp.mad),
        quic::api_spec::ld_heard::ld_ran(a, b, k, x, t, tp),
    ensures
        forall|u: int, w: int| m.steps.len() <= u < w < b.steps.len() && (#[trigger] b.steps[u]).act is Lost ==> !((#[trigger] b.steps[w]).act is Lost),
{
    reveal(ld_idle);
    reveal(quic::api_spec::ld_heard::ld_ack);
    reveal(quic::api_spec::ld_heard::ld_ran);
    let c = a.steps.len() as int;
    let e = b.steps.len() - quic::api_spec::ld_heard::tail_len(a.now_state(), k, x);
    let (mid, q) = choose|mid: LdRun, q: u64| #[trigger] quic::api_spec::ld_run::ld_by(mid, b, quic::api_spec::ld_run::LdCause::Ack { k, a: x, now: t, q, mad: tp.mad })
        && did_one(a, mid, LdAct::Named { k, largest: x.largest });
    assert(b.grew(mid)) by {
        reveal(quic::api_spec::ld_run::ld_by);
    }
    assert(mid.grew(a) && mid.steps.len() == c + 1 && mid.steps[c].act is Named) by {
        reveal(did_one);
        reveal(LdRun::grew);
    }
    lemma_grew_trans(a, mid, b);
    assert(forall|w: int| 0 <= w < c ==> #[trigger] b.steps[w] == a.steps[w]) by {
        reveal(LdRun::grew);
    }
    assert(b.steps[c] == mid.steps[c]) by {
        reveal(LdRun::grew);
    }
    assert forall|w: int| m.steps.len() <= w < b.steps.len() && (#[trigger] b.steps[w]).act is Lost implies w == b.steps.len() - 2 by {
        if w < c {
            assert(b.steps[w] == a.steps[w]);
            assert(no_frames(a.steps[w].act));
        } else if w > c && w < e {
            assert(b.steps[w].act is Acked);
        } else if w >= e && w != b.steps.len() - 2 {
            assert(quic::api_spec::ld_heard::acks_new(a.now_state(), k, x));
            let q2 = choose|q2: u64| #[trigger] quic::api_spec::ld_heard::ended(b.steps, k, t, q2);
            if quic::api_spec::ld_heard::sample_due(a.now_state(), k, x) && w == b.steps.len() - 4 {
                let p = choose|p: int| 0 <= p < a.now_state().fl[sp(k)].len() && (#[trigger] a.now_state().fl[sp(k)][p]).pn == x.largest
                    && a.now_state().fl[sp(k)][p].epoch == a.now_state().v.cc[a.now_state().fl[sp(k)][p].path].epoch;
                assert(b.steps[w].act is Sample);
            }
        }
    }
}

/// Space `k` is not given up, if a packet may give it up.
pub open spec fn unspent(s: LdState, k: PacketKind) -> bool {
    k is OneRtt || s.v.space_gen[sp(k)] == 0
}

/// Any other.
proof fn lemma_next_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, m: LdRun, a: LdRun, b: LdRun, z: PathId, to: Addr, at: u64, tp: AckTp)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        clamped(at, m.now_state().clock) == time_of(h, q.push(o)),
        mid(h, cfg, l, q, o, n - 1, m.now_state(), z, to),
        0 < n <= o->Opened_p.frames.len(),
        ld_ok(a) && ld_ok(b),
        ld_idle(m, a),
        one_path(m, a) && one_path(a, b),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp),
        !(o->Opened_p.frames[n - 1] is Ack),
        lately(h, cfg, l, q, o, n - 1, m.now_state()),
        set_by(h, cfg, l, q, o, n - 1, c, m.now_state(), z),
    ensures
        b == a,
        mid(h, cfg, l, q, o, n, m.now_state(), z, to),
        lately(h, cfg, l, q, o, n, m.now_state()),
        set_by(h, cfg, l, q, o, n, c, m.now_state(), z),
{
    if b != a {
        let c = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
        assert(b.steps[b.steps.len() - 1].act is Reset);
    }
    lemma_mid_other(h, cfg, l, q, o, n - 1, m.now_state(), z, to);
    lemma_lately_other(h, cfg, l, q, o, n - 1, m.now_state());
    lemma_fresh_other(h, cfg, l, q, o, n - 1, c, m.now_state(), z);
}

/// Either: frame `n - 1`, from `a` to `b`, after `m`, where the frames before it left the model's state.
proof fn lemma_mid_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, m: LdRun, a: LdRun, b: LdRun, z: PathId, to: Addr, at: u64, tp: AckTp) -> (m2: LdRun)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        clamped(at, m.now_state().clock) == time_of(h, q.push(o)),
        mid(h, cfg, l, q, o, n - 1, m.now_state(), z, to),
        0 < n <= o->Opened_p.frames.len(),
        ld_ok(a) && ld_ok(b),
        ld_idle(m, a),
        one_path(m, a) && one_path(a, b),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp),
        lately(h, cfg, l, q, o, n - 1, m.now_state()),
        set_by(h, cfg, l, q, o, n - 1, c, m.now_state(), z),
    ensures
        m2 == m || m2 == b && b.grew(m) && unspent(b.now_state(), o->Opened_p.kind) && doomed(h, cfg, l, q, o, n, b, m.steps.len() as int, b.steps.len() as int)
            && (forall|w: int| m.steps.len() <= w < b.steps.len() ==> unfated(h, cfg, l, q, o, n - 1, b.at(w), (#[trigger] b.steps[w]).act)
                && named(h, q, o, b.at(w), b.steps[w].act))
            && (forall|u: int, w: int| m.steps.len() <= u < w < b.steps.len() && (#[trigger] b.steps[u]).act is Lost ==> !((#[trigger] b.steps[w]).act is Lost)),
        ld_idle(m2, b),
        m2.now_state().clock == m.now_state().clock,
        mid(h, cfg, l, q, o, n, m2.now_state(), z, to),
        lately(h, cfg, l, q, o, n, m2.now_state()),
        set_by(h, cfg, l, q, o, n, c, m2.now_state(), z),
{
    hide(one_home);
    hide(tp_is);
    hide(ld_frame);
    if let SpecFrame::Ack(x) = o->Opened_p.frames[n - 1] {
        lemma_next_ack(h, cfg, l, q, o, n, c, m, a, b, z, to, at, tp, x);
        lemma_idle_refl(b);
        b
    } else {
        lemma_next_other(h, cfg, l, q, o, n, c, m, a, b, z, to, at, tp);
        m
    }
}

/// The first `n` frames of the packet that `o` opened took the history from `r` to `e`: after them, at `m`, it is where the model has it,
/// and from there to `e` no frame decides a step.
#[verifier::spinoff_prover]
pub proof fn lemma_mid_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, e: LdRun, z: PathId, to: Addr, at: u64, tp: AckTp) -> (m: LdRun)
    requires
        one_home(h, cfg, l, q, o, to),
        tp_is(h, cfg, l, q, tp),
        clamped(at, r.now_state().clock) == time_of(h, q.push(o)),
        mid(h, cfg, l, q, o, 0, r.now_state(), z, to),
        0 <= n <= o->Opened_p.frames.len(),
        ld_ok(r) && ld_ok(e),
        e.grew(r),
        one_path(r, e),
        ld_frames(r, e, of_kind(o->Opened_p.kind, o->Opened_p.frames.take(n)), at, tp),
    ensures
        mid(h, cfg, l, q, o, n, m.now_state(), z, to),
        lately(h, cfg, l, q, o, n, m.now_state()),
        set_by(h, cfg, l, q, o, n, r.now_state(), m.now_state(), z),
        m.now_state().clock == r.now_state().clock,
        ld_ok(m),
        m.grew(r) && e.grew(m),
        ld_idle(m, e),
        doomed(h, cfg, l, q, o, n, m, r.steps.len() as int, m.steps.len() as int),
        parted(h, cfg, l, q, o, n, m, r.steps.len() as int, m.steps.len() as int),
        unspent(r.now_state(), o->Opened_p.kind) ==> unspent(m.now_state(), o->Opened_p.kind),
    decreases n,
{
    let (k, fs) = (o->Opened_p.kind, o->Opened_p.frames);
    let xs = of_kind(k, fs.take(n));
    reveal_with_fuel(ld_frames, 1);
    if n == 0 {
        lemma_grew_refl(r);
        lemma_lately_none(h, cfg, l, q, o, r.now_state());
        lemma_fresh_none(h, cfg, l, q, o, r.now_state(), z);
        reveal(doomed);
        reveal(parted);
        r
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(r, a, xs.drop_last(), at, tp) && #[trigger] ld_frame(a, b, xs.last(), at, tp) && ld_idle(b, e);
        assert(xs.drop_last() =~= of_kind(k, fs.take(n - 1)));
        assert(xs.last() == (k, fs[n - 1]));
        lemma_frames_grew(r, a, xs.drop_last(), at, tp);
        lemma_frame_grew(a, b, xs.last(), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_before(r, a, e);
        lemma_before(a, b, e);
        let m = lemma_mid_upto(h, cfg, l, q, o, n - 1, r, a, z, to, at, tp);
        lemma_before(r, m, a);
        let m2 = lemma_mid_next(h, cfg, l, q, o, n, r.now_state(), m, a, b, z, to, at, tp);
        lemma_doomed_on(h, cfg, l, q, o, n - 1, r.steps.len() as int, m, m2);
        lemma_parted_on(h, cfg, l, q, o, n - 1, r.steps.len() as int, m, m2);
        lemma_idle_cat(m2, b, e);
        lemma_idle_grew(m2, e);
        lemma_grew_trans(r, a, b);
        m2
    }
}

} // verus!
