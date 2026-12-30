//! One ACK frame, of a connection that may have several paths (row mm-rec-paths, docs/areas/cl-recpaths.md): what `fated` proves of
//! a client with one address. After `n` of a packet's frames each path `p` of the slot's table `m` has the round trip to `m[p]` that
//! the model gives (`rtt_acked`), and the records in flight are the tracked packets that nothing decided yet (`fate`), each of its
//! path's epoch iff the acts up to frame `n` do not make it too old: a frame that confirms an address starts its path again.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::{lemma_find, lemma_top_step, top_after, tp_is};
use crate::master::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::{ack_contains, ack_range};
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{ack_delay_us, loss_delay_spec, rec_step_validated, rtt_ack_delay, rtt_update, sp, sub0};
use quic::api::recovery::AckTp;
use quic::api_spec::conn_api::SpecRecord;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{acks_new, sample_due};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::rfc_lost;
use quic::api_spec::ld_run::{LdAct, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_step;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// `r` is recovery's record of the packet `x`: on the path of the table that is to where `x` went.
pub open spec fn rec_at(r: SpecRecord, x: Pkt, m: Map<PathId, Addr>) -> bool {
    r.pn == x.pn && r.time == x.time && m.contains_key(r.path) && m[r.path] == x.to
}

/// `x` is in flight in `fl`.
pub open spec fn aloft_at(fl: Seq<SpecRecord>, x: Pkt, m: Map<PathId, Addr>) -> bool {
    exists|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], x, m)
}

/// The packet in flight `y` is one that `q` sent, of its path's current epoch iff by `q` the address has not been confirmed, or its
/// path forgotten, since it left (RFC 9000 §9.4), and of no later one.
#[verifier::opaque]
pub open spec fn of_tab(h: Seq<Ev>, q: Seq<Act>, k: PacketKind, s: LdState, m: Map<PathId, Addr>, y: int) -> bool {
    let (xs, r) = (pkts(h, q), s.fl[sp(k)][y]);
    &&& r.time <= s.clock && s.v.cc.contains_key(r.path) && r.epoch <= s.v.cc[r.path].epoch
    &&& exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m) && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, q, xs[i])
}

/// The packets of space `k` in flight: they, and no other, are those that `open` says are undecided.
pub open spec fn aloft_tab(h: Seq<Ev>, q: Seq<Act>, k: PacketKind, s: LdState, m: Map<PathId, Addr>, open: spec_fn(Pkt) -> bool) -> bool {
    let xs = pkts(h, q);
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts ==> open(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m)
    &&& forall|y: int| 0 <= y < s.fl[sp(k)].len() ==> #[trigger] of_tab(h, q, k, s, m, y)
}

/// Every path of the table has the model's round trip to its address, after the first `n` frames of the packet that `o` opened.
pub open spec fn rtt_tab(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt_acked(h, cfg, l, q, o, n, m[p])
}

/// After the first `n` frames of the packet that `o` opened, recovery's state `s` is the model's, on every path.
#[verifier::opaque]
pub open spec fn mid_tab(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>) -> bool {
    let k = o->Opened_p.kind;
    &&& s.la[sp(k)] == top_after(h, q, o, n)
    &&& rtt_tab(h, cfg, l, q, o, n, s, m)
    &&& aloft_tab(h, q.push(cut_to(o, n)), k, s, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None)
}

/// What the lemmas below need of the acts `q` before the packet that `o` opened, and of the table `m`.
pub open spec fn tab_home(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>) -> bool {
    let xs = pkts(h, q);
    &&& o is Opened
    &&& addrs_apart(m)
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> xs[i].eliciting
    &&& forall|i: int, j: int| 0 <= i < j < xs.len() ==> !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn)
}

/// Frame `n` confirms no address of the table that was not confirmed before it.
pub open spec fn same_confirms(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> confirms(h, q.push(cut_to(o, n + 1)), m[p]) == confirms(h, q.push(cut_to(o, n)), m[p])
}

/// The packet being opened sent nothing.
pub proof fn lemma_cut_pkts(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int)
    requires
        o is Opened,
    ensures
        pkts(h, q.push(cut_to(o, n))) == pkts(h, q),
{
    let a = q.push(cut_to(o, n));
    assert(a.drop_last() =~= q);
    assert(pkts(h, a) =~= pkts(h, q));
}

/// What the first `n` frames made too old: what was so before, and what went to an address that they confirmed (RFC 9000 §9.4).
pub proof fn lemma_cut_old(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        o is Opened,
        find_pkt(pkts(h, q), x.k, x.pn) is Some,
    ensures
        too_old(h, q.push(cut_to(o, n)), x) == (too_old(h, q, x) || confirms(h, q.push(cut_to(o, n)), x.to)),
{
    let a = q.push(cut_to(o, n));
    lemma_cut_pkts(h, q, o, n);
    assert(a.take(a.len() as int) =~= a);
    assert forall|j: int| 0 <= j <= q.len() implies #[trigger] a.take(j) == q.take(j) by {
        assert(a.take(j) =~= q.take(j));
    }
    assert(q.take(q.len() as int) =~= q);
    assert(before_drop(h, a, x) == before_drop(h, q, x)) by {
        if before_drop(h, a, x) {
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] a[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
            assert(a.take(j) == q.take(j));
            assert(q[j] == a[j]);
        }
        if before_drop(h, q, x) {
            let j = choose|j: int| 0 <= j < q.len() && #[trigger] q[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, q.take(j)), x.k, x.pn) is Some;
            assert(a.take(j) == q.take(j));
            assert(a[j] == q[j]);
        }
    }
    if too_old(h, a, x) && !before_drop(h, a, x) {
        let j = choose|j: int| 0 <= j <= a.len() && #[trigger] confirms(h, a.take(j), x.to) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
        if j < a.len() {
            assert(a.take(j) == q.take(j));
            assert(confirms(h, q.take(j), x.to));
        }
    }
    if too_old(h, q, x) && !before_drop(h, q, x) {
        let j = choose|j: int| 0 <= j <= q.len() && #[trigger] confirms(h, q.take(j), x.to) && find_pkt(pkts(h, q.take(j)), x.k, x.pn) is Some;
        assert(a.take(j) == q.take(j));
        assert(confirms(h, a.take(j), x.to));
    }
    if confirms(h, a, x.to) {
        assert(confirms(h, a.take(a.len() as int), x.to));
    }
}

/// `cut_to` of one frame more.
proof fn lemma_cut_more(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, to: Addr)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is PathResponse),
        validated(h, q.push(cut_to(o, n + 1)), to) || validated(h, q.push(cut_to(o, n)), to),
    ensures
        validated(h, q.push(cut_to(o, n + 1)), to),
        validated(h, q.push(cut_to(o, n)), to),
{
    let (a, b) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    assert(a.drop_last() =~= q && b.drop_last() =~= q);
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to)
        == (b[i] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to) by {
        if i < q.len() {
            assert(a[i] == q[i] && b[i] == q[i]);
        }
    }
    let (c, d) = (since_drop(a, to), since_drop(b, to));
    assert(c == since_drop(q, to).push(cut_to(o, n)) && d == since_drop(q, to).push(cut_to(o, n + 1)));
    let e = since_drop(q, to);
    assert(c.drop_last() =~= e && d.drop_last() =~= e);
    assert(frames_out(h, c) =~= frames_out(h, e) && frames_out(h, d) =~= frames_out(h, e));
    let p = o->Opened_p;
    let (f, g) = (frs(p.kind, p.pn, time_of(h, c), ev_peer(h[o->Opened_at]), p.frames.take(n)), frs(p.kind, p.pn, time_of(h, d), ev_peer(h[o->Opened_at]), p.frames.take(n + 1)));
    assert(time_of(h, c) == time_of(h, d));
    assert(frames_in(h, c) == frames_in(h, e) + f);
    assert(frames_in(h, d) == frames_in(h, e) + g);
    assert(g.take(n) =~= f);
    let (u, v) = (frames_in(h, c), frames_in(h, d));
    assert(u =~= v.take(u.len() as int));
    assert forall|j: int| 0 <= j < v.len() && (#[trigger] v[j]).f is PathResponse implies j < u.len() && u[j] == v[j] by {
        if j >= u.len() {
            assert(v[j] == g[n]);
        }
    }
    assert(answered_in(h, c, to, false) == answered_in(h, d, to, false)) by {
        if answered_in(h, c, to, false) {
            let (i, j) = choose|i: int, j: int| #![trigger frames_out(h, c)[i], frames_in(h, c)[j]]
                0 <= i < frames_out(h, c).len() && 0 <= j < frames_in(h, c).len() && frames_out(h, c)[i].peer == to && (frames_out(h, c)[i].f matches
                    SpecFrame::PathChallenge(x) && frames_in(h, c)[j].f == SpecFrame::PathResponse(x));
            assert(frames_out(h, d)[i] == frames_out(h, c)[i] && frames_in(h, d)[j] == frames_in(h, c)[j]);
        }
        if answered_in(h, d, to, false) {
            let (i, j) = choose|i: int, j: int| #![trigger frames_out(h, d)[i], frames_in(h, d)[j]]
                0 <= i < frames_out(h, d).len() && 0 <= j < frames_in(h, d).len() && frames_out(h, d)[i].peer == to && (frames_out(h, d)[i].f matches
                    SpecFrame::PathChallenge(x) && frames_in(h, d)[j].f == SpecFrame::PathResponse(x));
            assert(v[j].f is PathResponse);
            assert(frames_out(h, c)[i] == frames_out(h, d)[i] && frames_in(h, c)[j] == frames_in(h, d)[j]);
        }
    }
}

/// A frame that is no PATH_RESPONSE confirms nothing (RFC 9000 §8.2.3).
pub proof fn lemma_confirms_still(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is PathResponse),
    ensures
        same_confirms(h, q, o, n, m),
{
    let (a, b) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    assert(a.drop_last() =~= q && b.drop_last() =~= q);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies confirms(h, b, m[p]) == confirms(h, a, m[p]) by {
        if validated(h, a, m[p]) || validated(h, b, m[p]) {
            lemma_cut_more(h, q, o, n, m[p]);
        }
    }
}

/// The frame is news when it acknowledges a packet in flight, and then an ack-eliciting one.
#[verifier::spinoff_prover]
proof fn lemma_tab_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>, a: SpecAck)
    requires
        tab_home(h, q, o, m),
        aloft_tab(h, q.push(cut_to(o, n)), o->Opened_p.kind, s, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
    ensures
        news(h, cfg, l, q, o, n) == acks_new(s, o->Opened_p.kind, a),
        news_eliciting(h, cfg, l, q, o, n) == acks_new(s, o->Opened_p.kind, a),
{
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let fl = s.fl[sp(k)];
    let open = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let c = q.push(cut_to(o, n));
    lemma_cut_pkts(h, q, o, n);
    if acks_new(s, k, a) {
        let y = choose|y: int| 0 <= y < fl.len() && ack_contains(a, (#[trigger] fl[y]).pn);
        assert(of_tab(h, c, k, s, m, y));
        reveal(of_tab);
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(fl[y], xs[i], m) && (fl[y].epoch == s.v.cc[fl[y].path].epoch) == !too_old(h, c, xs[i]);
        assert(aloft_at(fl, xs[i], m));
        assert(open(xs[i]));
        assert(xs[i].eliciting);
        assert(names_pkt(o->Opened_p.frames[n], k, xs[i]));
    }
    if news(h, cfg, l, q, o, n) || news_eliciting(h, cfg, l, q, o, n) {
        crate::fated::lemma_eliciting_counts(h, q);
        let i = if news(h, cfg, l, q, o, n) {
            choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts && names_pkt(o->Opened_p.frames[n], k, xs[i]) && fate(h, cfg, l, q, o, n, xs[i]) is None
        } else {
            choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).eliciting && names_pkt(o->Opened_p.frames[n], k, xs[i]) && fate(h, cfg, l, q, o, n, xs[i]) is None
        };
        assert(xs[i].counts && open(xs[i]));
        assert(aloft_at(fl, xs[i], m));
        let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], xs[i], m);
        assert(ack_contains(a, fl[y].pn));
    }
}

/// The sample that is due is of a tracked packet, on the path to where it went.
#[verifier::spinoff_prover]
proof fn lemma_tab_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>, a: SpecAck) -> (y: int)
    requires
        tab_home(h, q, o, m),
        aloft_tab(h, q.push(cut_to(o, n)), o->Opened_p.kind, s, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None),
        sample_due(s, o->Opened_p.kind, a),
    ensures
        0 <= y < s.fl[sp(o->Opened_p.kind)].len(),
        s.fl[sp(o->Opened_p.kind)][y].pn == a.largest,
        find_pkt(pkts(h, q), o->Opened_p.kind, a.largest) matches Some(v) && {
            let r = s.fl[sp(o->Opened_p.kind)][y];
            &&& v.counts && !too_old(h, q, v) && !confirms(h, q.push(cut_to(o, n)), v.to) && fate(h, cfg, l, q, o, n, v) is None
            &&& r.time == v.time && r.time <= s.clock && m.contains_key(r.path) && m[r.path] == v.to
        },
{
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let fl = s.fl[sp(k)];
    let open = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let c = q.push(cut_to(o, n));
    lemma_cut_pkts(h, q, o, n);
    let y = choose|x: int| 0 <= x < fl.len() && (#[trigger] fl[x]).pn == a.largest && fl[x].epoch == s.v.cc[fl[x].path].epoch;
    assert(of_tab(h, c, k, s, m, y));
    reveal(of_tab);
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(fl[y], xs[i], m) && (fl[y].epoch == s.v.cc[fl[y].path].epoch) == !too_old(h, c, xs[i]);
    lemma_find(xs, k, a.largest);
    let v = find_pkt(xs, k, a.largest)->0;
    let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j] == v;
    assert(i == j);
    assert(aloft_at(fl, xs[i], m));
    assert(open(xs[i]));
    lemma_cut_old(h, q, o, n, v);
    y
}

/// With none due, the Largest Acknowledged is of no tracked packet that could be sampled.
#[verifier::spinoff_prover]
proof fn lemma_tab_undue(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>, a: SpecAck)
    requires
        tab_home(h, q, o, m),
        aloft_tab(h, q.push(cut_to(o, n)), o->Opened_p.kind, s, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None),
        !sample_due(s, o->Opened_p.kind, a),
    ensures
        find_pkt(pkts(h, q), o->Opened_p.kind, a.largest) matches Some(v) ==> !(v.counts && !too_old(h, q, v)
            && !confirms(h, q.push(cut_to(o, n)), v.to) && fate(h, cfg, l, q, o, n, v) is None),
{
    let (k, xs) = (o->Opened_p.kind, pkts(h, q));
    let fl = s.fl[sp(k)];
    let open = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let c = q.push(cut_to(o, n));
    lemma_cut_pkts(h, q, o, n);
    lemma_find(xs, k, a.largest);
    if let Some(v) = find_pkt(xs, k, a.largest) {
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j] == v;
        lemma_cut_old(h, q, o, n, v);
        if v.counts && !too_old(h, c, v) && fate(h, cfg, l, q, o, n, v) is None {
            assert(open(xs[j]));
            assert(aloft_at(fl, xs[j], m));
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], xs[j], m);
            assert(of_tab(h, c, k, s, m, y));
            reveal(of_tab);
            let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(fl[y], xs[i], m) && (fl[y].epoch == s.v.cc[fl[y].path].epoch) == !too_old(h, c, xs[i]);
            assert(i == j);
        }
    }
}

/// The round trips after an ACK frame: the sample goes to the path whose address the Largest Acknowledged went to, and to no other.
#[verifier::spinoff_prover]
proof fn lemma_tab_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, m: Map<PathId, Addr>, w: PathId, a: SpecAck, now: u64, tp: AckTp)
    requires
        tab_home(h, q, o, m),
        tp_is(h, cfg, l, q, tp),
        now == time_of(h, q.push(o)),
        s.clock <= now,
        rtt_tab(h, cfg, l, q, o, n, s, m),
        aloft_tab(h, q.push(cut_to(o, n)), o->Opened_p.kind, s, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
        ack_told(s, t, o->Opened_p.kind, a, now, tp, w),
    ensures
        rtt_tab(h, cfg, l, q, o, n + 1, t, m),
{
    lemma_tab_news(h, cfg, l, q, o, n, s, m, a);
    lemma_confirms_still(h, q, o, n, m);
    let k = o->Opened_p.kind;
    assert(rtt_told(s, t.v.rtt, k, a, now, tp) && t.v.cc == s.v.cc) by {
        reveal(ack_told);
    }
    if sample_due(s, k, a) {
        lemma_due_new(s, k, a);
        let y = lemma_tab_due(h, cfg, l, q, o, n, s, m, a);
        let r = s.fl[sp(k)][y];
        let v = find_pkt(pkts(h, q), k, a.largest)->0;
        let e = their_tp(tls(h, cfg, l, q).1).ack_delay_exponent;
        assert(ack_delay_us(a.delay, tp.exp) == u64_capped((a.delay as nat) * pow2(e as nat)));
        assert(sub0(now, r.time) == (now - v.time) as u64);
        assert(t.v.rtt == s.v.rtt.insert(r.path, rtt_update(s.v.rtt[r.path], sub0(now, r.time), rtt_ack_delay(k, ack_delay_us(a.delay, tp.exp), tp.mad), now)));
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.rtt.contains_key(p) && t.v.cc.contains_key(p) && t.v.rtt[p] == rtt_acked(h, cfg, l, q, o, n + 1, m[p]) by {
            assert(confirms(h, q.push(cut_to(o, n + 1)), m[p]) == confirms(h, q.push(cut_to(o, n)), m[p]));
            if p != r.path {
                assert(m[p] != m[r.path]);
            }
        }
    } else {
        lemma_tab_undue(h, cfg, l, q, o, n, s, m, a);
        assert(t.v.rtt == s.v.rtt);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.rtt.contains_key(p) && t.v.cc.contains_key(p) && t.v.rtt[p] == rtt_acked(h, cfg, l, q, o, n + 1, m[p]) by {
            assert(confirms(h, q.push(cut_to(o, n + 1)), m[p]) == confirms(h, q.push(cut_to(o, n)), m[p]));
        }
    }
}

/// `t` holds what `s` did, less what leaves.
#[verifier::spinoff_prover]
proof fn lemma_tab_aloft(h: Seq<Ev>, q: Seq<Act>, q2: Seq<Act>, k: PacketKind, s: LdState, t: LdState, m: Map<PathId, Addr>, w: PathId, a: SpecAck, now: u64, tp: AckTp, was: spec_fn(Pkt) -> bool, is: spec_fn(Pkt) -> bool, la: u64, d: u64)
    requires
        aloft_tab(h, q, k, s, m, was),
        pkts(h, q2) == pkts(h, q),
        forall|i: int, p: PathId| 0 <= i < pkts(h, q).len() && m.contains_key(p) && (#[trigger] pkts(h, q)[i]).to == #[trigger] m[p]
            ==> too_old(h, q2, pkts(h, q)[i]) == too_old(h, q, pkts(h, q)[i]),
        ack_told(s, t, k, a, now, tp, w),
        la == top(s.la[sp(k)], a.largest),
        acks_new(s, k, a) ==> d == loss_delay_spec(t.v.rtt[w]),
        forall|i: int| 0 <= i < pkts(h, q).len() && (#[trigger] pkts(h, q)[i]).k == k && pkts(h, q)[i].counts ==> is(pkts(h, q)[i]) == (was(pkts(h, q)[i]) && !(ack_contains(a, pkts(h, q)[i].pn)
            || acks_new(s, k, a) && overtaken(pkts(h, q)[i], Some(la), now, d))),
        forall|i: int, j: int| 0 <= i < j < pkts(h, q).len() ==> !((#[trigger] pkts(h, q)[i]).k == (#[trigger] pkts(h, q)[j]).k && pkts(h, q)[i].pn == pkts(h, q)[j].pn),
    ensures
        aloft_tab(h, q2, k, t, m, is),
{
    reveal(ack_told);
    let xs = pkts(h, q);
    let (f, g) = (s.fl[sp(k)], t.fl[sp(k)]);
    assert forall|y: int| 0 <= y < g.len() implies #[trigger] of_tab(h, q2, k, t, m, y) by {
        assert(has(f, g[y]));
        let v = choose|v: int| 0 <= v < f.len() && same_pkt(#[trigger] f[v], g[y]);
        assert(of_tab(h, q, k, s, m, v));
        reveal(of_tab);
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(f[v], xs[i], m) && (f[v].epoch == s.v.cc[f[v].path].epoch) == !too_old(h, q, xs[i]);
        assert(rec_at(g[y], xs[i], m));
        assert(m.contains_key(g[y].path) && xs[i].to == m[g[y].path]);
    }
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies is(xs[i]) == aloft_at(g, xs[i], m) by {
        let x = xs[i];
        if aloft_at(g, x, m) {
            let y = choose|y: int| 0 <= y < g.len() && rec_at(#[trigger] g[y], x, m);
            assert(has(f, g[y]));
            let v = choose|v: int| 0 <= v < f.len() && same_pkt(#[trigger] f[v], g[y]);
            assert(rec_at(f[v], x, m));
            assert(same_pkt(g[y], f[v]));
            assert(has(g, f[v]));
            assert(!leaves(s, t, k, a, now, w, f[v]));
        } else if was(x) {
            let v = choose|v: int| 0 <= v < f.len() && rec_at(#[trigger] f[v], x, m);
            if has(g, f[v]) {
                let y = choose|y: int| 0 <= y < g.len() && same_pkt(#[trigger] g[y], f[v]);
                assert(rec_at(g[y], x, m));
            }
            assert(leaves(s, t, k, a, now, w, f[v]));
        }
    }
}

/// An ACK frame: the state after it is the model's, on every path. `w`, the path quic's loss pass takes its time threshold of, is to
/// where the model has the connection (the road hypothesis).
#[verifier::spinoff_prover]
pub proof fn lemma_tab_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, m: Map<PathId, Addr>, w: PathId, a: SpecAck, now: u64, tp: AckTp)
    requires
        tab_home(h, q, o, m),
        tp_is(h, cfg, l, q, tp),
        now == time_of(h, q.push(o)),
        s.clock <= now,
        s.la.len() == 3,
        mid_tab(h, cfg, l, q, o, n, s, m),
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(a),
        ack_told(s, t, o->Opened_p.kind, a, now, tp, w),
        m.contains_key(w) && m[w] == current_path(h, cfg, l, q),
    ensures
        mid_tab(h, cfg, l, q, o, n + 1, t, m),
        t.clock == s.clock,
{
    let k = o->Opened_p.kind;
    let was = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let is = |x: Pkt| fate(h, cfg, l, q, o, n + 1, x) is None;
    let la = top(s.la[sp(k)], a.largest);
    let d = loss_delay_spec(rtt_acked(h, cfg, l, q, o, n + 1, current_path(h, cfg, l, q)));
    let (c, c2) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    assert(s.la[sp(k)] == top_after(h, q, o, n) && rtt_tab(h, cfg, l, q, o, n, s, m) && aloft_tab(h, c, k, s, m, was)) by {
        reveal(mid_tab);
    }
    lemma_cut_pkts(h, q, o, n);
    lemma_cut_pkts(h, q, o, n + 1);
    lemma_confirms_still(h, q, o, n, m);
    lemma_cut_olds(h, q, o, n, m);
    lemma_tab_rtt(h, cfg, l, q, o, n, s, t, m, w, a, now, tp);
    lemma_tab_news(h, cfg, l, q, o, n, s, m, a);
    lemma_top_step(h, q, o, n);
    assert(t.la[sp(k)] == Some(la) && t.clock == s.clock) by {
        reveal(ack_told);
    }
    assert(acks_new(s, k, a) ==> d == loss_delay_spec(t.v.rtt[w])) by {
        assert(t.v.rtt[w] == rtt_acked(h, cfg, l, q, o, n + 1, m[w]));
    }
    let xs = pkts(h, q);
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies is(xs[i]) == (was(xs[i]) && !(ack_contains(
        a, xs[i].pn) || acks_new(s, k, a) && overtaken(xs[i], Some(la), now, d))) by {
        reveal_with_fuel(fate, 1);
    }
    assert forall|i: int, j: int| 0 <= i < j < pkts(h, c).len() implies !((#[trigger] pkts(h, c)[i]).k == (#[trigger] pkts(h, c)[j]).k && pkts(h, c)[i].pn == pkts(h, c)[j].pn) by {}
    lemma_tab_aloft(h, c, c2, k, s, t, m, w, a, now, tp, was, is, la, d);
    reveal(mid_tab);
}

/// What a frame that confirms no address leaves too old.
proof fn lemma_cut_olds(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>)
    requires
        o is Opened,
        same_confirms(h, q, o, n, m),
    ensures
        forall|i: int, p: PathId| 0 <= i < pkts(h, q).len() && m.contains_key(p) && (#[trigger] pkts(h, q)[i]).to == #[trigger] m[p]
            ==> too_old(h, q.push(cut_to(o, n + 1)), pkts(h, q)[i]) == too_old(h, q.push(cut_to(o, n)), pkts(h, q)[i]),
{
    let xs = pkts(h, q);
    assert forall|i: int, p: PathId| 0 <= i < xs.len() && m.contains_key(p) && (#[trigger] xs[i]).to == #[trigger] m[p] implies too_old(
        h, q.push(cut_to(o, n + 1)), xs[i]) == too_old(h, q.push(cut_to(o, n)), xs[i]) by {
        lemma_find(xs, xs[i].k, xs[i].pn);
        lemma_cut_old(h, q, o, n, xs[i]);
        lemma_cut_old(h, q, o, n + 1, xs[i]);
    }
}

/// A frame that is no ACK decides nothing of any packet.
proof fn lemma_tab_fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
    ensures
        forall|x: Pkt| fate(h, cfg, l, q, o, n + 1, x) == #[trigger] fate(h, cfg, l, q, o, n, x),
        top_after(h, q, o, n + 1) == top_after(h, q, o, n),
{
    lemma_top_step(h, q, o, n);
    assert forall|x: Pkt| fate(h, cfg, l, q, o, n + 1, x) == #[trigger] fate(h, cfg, l, q, o, n, x) by {
        assert(!news(h, cfg, l, q, o, n));
    }
}

/// Another frame that confirms no address decides nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        same_confirms(h, q, o, n, m),
        mid_tab(h, cfg, l, q, o, n, s, m),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
    ensures
        mid_tab(h, cfg, l, q, o, n + 1, s, m),
{
    let k = o->Opened_p.kind;
    let was = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let is = |x: Pkt| fate(h, cfg, l, q, o, n + 1, x) is None;
    let (c, c2) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    lemma_tab_fate(h, cfg, l, q, o, n);
    assert(forall|x: Pkt| #[trigger] was(x) == is(x));
    assert(s.la[sp(k)] == top_after(h, q, o, n) && rtt_tab(h, cfg, l, q, o, n, s, m) && aloft_tab(h, c, k, s, m, was)) by {
        reveal(mid_tab);
    }
    assert(rtt_tab(h, cfg, l, q, o, n + 1, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt_acked(h, cfg, l, q, o, n + 1, m[p]) by {
            assert(confirms(h, c2, m[p]) == confirms(h, c, m[p]));
        }
    }
    lemma_cut_pkts(h, q, o, n);
    lemma_cut_pkts(h, q, o, n + 1);
    lemma_cut_olds(h, q, o, n, m);
    let xs = pkts(h, q);
    assert forall|y: int| 0 <= y < s.fl[sp(k)].len() implies #[trigger] of_tab(h, c2, k, s, m, y) by {
        assert(of_tab(h, c, k, s, m, y));
        reveal(of_tab);
        let r = s.fl[sp(k)][y];
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m) && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, c, xs[i]);
        assert(m.contains_key(r.path) && xs[i].to == m[r.path]);
    }
    assert(aloft_tab(h, c2, k, s, m, is));
    reveal(mid_tab);
}

/// The PATH_RESPONSE that confirms the address of path `p`: recovery starts `p`'s estimate and controller again, and what was in
/// flight there is of an epoch before (RFC 9000 §9.4).
#[verifier::spinoff_prover]
pub proof fn lemma_tab_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, m: Map<PathId, Addr>, p: PathId)
    requires
        o is Opened,
        addrs_apart(m),
        mid_tab(h, cfg, l, q, o, n, s, m),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
        m.contains_key(p),
        !confirms(h, q.push(cut_to(o, n)), m[p]),
        confirms(h, q.push(cut_to(o, n + 1)), m[p]),
        forall|p2: PathId| #[trigger] m.contains_key(p2) && p2 != p ==> confirms(h, q.push(cut_to(o, n + 1)), m[p2]) == confirms(h, q.push(cut_to(o, n)), m[p2]),
        s.v.cc.contains_key(p) && s.v.cc[p].epoch < u32::MAX,
        ld_step(s, LdAct::Reset { q: p }, t),
    ensures
        mid_tab(h, cfg, l, q, o, n + 1, t, m),
        t.clock == s.clock,
{
    let k = o->Opened_p.kind;
    let was = |x: Pkt| fate(h, cfg, l, q, o, n, x) is None;
    let is = |x: Pkt| fate(h, cfg, l, q, o, n + 1, x) is None;
    let (c, c2) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    assert(rec_step_validated(s.v, t.v, p) && t.fl == s.fl && t.la == s.la && t.clock == s.clock);
    lemma_tab_fate(h, cfg, l, q, o, n);
    assert(forall|x: Pkt| #[trigger] was(x) == is(x));
    assert(s.la[sp(k)] == top_after(h, q, o, n) && rtt_tab(h, cfg, l, q, o, n, s, m) && aloft_tab(h, c, k, s, m, was)) by {
        reveal(mid_tab);
    }
    assert(rtt_tab(h, cfg, l, q, o, n + 1, t, m)) by {
        assert forall|p2: PathId| #[trigger] m.contains_key(p2) implies t.v.rtt.contains_key(p2) && t.v.cc.contains_key(p2) && t.v.rtt[p2] == rtt_acked(h, cfg, l, q, o, n + 1, m[p2]) by {
            assert(s.v.cc.contains_key(p2));
        }
    }
    lemma_cut_pkts(h, q, o, n);
    lemma_cut_pkts(h, q, o, n + 1);
    let xs = pkts(h, q);
    assert forall|y: int| 0 <= y < t.fl[sp(k)].len() implies #[trigger] of_tab(h, c2, k, t, m, y) by {
        assert(of_tab(h, c, k, s, m, y));
        reveal(of_tab);
        let r = s.fl[sp(k)][y];
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m) && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, c, xs[i]);
        lemma_find(xs, xs[i].k, xs[i].pn);
        lemma_cut_old(h, q, o, n, xs[i]);
        lemma_cut_old(h, q, o, n + 1, xs[i]);
        assert(m.contains_key(r.path) && xs[i].to == m[r.path]);
        if r.path != p {
            assert(t.v.cc[r.path] == s.v.cc[r.path]);
            assert(too_old(h, c2, xs[i]) == too_old(h, c, xs[i]));
        } else {
            assert(t.v.cc[p].epoch == s.v.cc[p].epoch + 1);
            assert(too_old(h, c2, xs[i]));
        }
    }
    assert(aloft_tab(h, c2, k, t, m, is));
    reveal(mid_tab);
}

} // verus!
