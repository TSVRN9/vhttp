//! The two ends of a packet's walk (`paths_walk`), of a connection that may have several paths (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): the facts of a view begin it (`mid_tab` of no frame), and where it ends they hold again of the acts
//! that follow the packet's, which acknowledge and declare lost what its frames decided.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::decided;
use crate::fated::top_after;
use crate::home::{lemma_mute_add, mute_act};
use crate::home_ack::lemma_opened_tops;
use crate::master::*;
use crate::paths_fated::*;
use crate::paths_home::{path_told, paths_told};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
use quic::api_spec::ld_run::LdState;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// What recovery's state `s` and the table `m` say of the acts `a`, between two packets: every path's round trip, the largest
/// number named in space `k`, a space still in use, and in flight what is outstanding.
pub open spec fn view_tab(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p])
    &&& s.la[sp(k)] == top_named(frames_in(h, a), k)
    &&& !discarded(h, cfg, l, a, k)
    &&& aloft_tab(h, a, k, s, m, |x: Pkt| outstanding(h, cfg, l, a, x))
}

/// `paths_told` has the round trips, under the same keys: a table's paths are their own slots.
pub proof fn lemma_view_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        paths_told(h, cfg, l, a, s, m),
    ensures
        addrs_apart(m),
        forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p]),
{
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p]) by {
        assert(p < 16u64);
        assert(p % 16u64 == p) by (bit_vector)
            requires
                p < 16u64,
        ;
        assert(path_told(h, cfg, l, a, s, path_slot(p), m[p]));
    }
}

/// A packet cut to no frame confirms no address.
pub proof fn lemma_confirms_start(h: Seq<Ev>, a: Seq<Act>, o: Act, to: Addr)
    requires
        o is Opened,
    ensures
        !confirms(h, a.push(cut_to(o, 0)), to),
{
    let c = a.push(cut_to(o, 0));
    assert(c.drop_last() =~= a);
    let p = o->Opened_p;
    if p.kind is OneRtt && validated(h, c, to) {
        assert(p.frames.take(0).len() == 0);
        if exists|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to) {
            let i = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
            assert(i < a.len());
            assert(c[i] == a[i]);
        } else {
            let (d, e) = (since_drop(c, to), since_drop(a, to));
            assert(d == e.push(cut_to(o, 0)));
            assert(d.drop_last() =~= e);
            assert(frames_out(h, d) =~= frames_out(h, e));
            assert(frames_in(h, d) =~= frames_in(h, e));
            let (i, j) = choose|i: int, j: int| #![trigger frames_out(h, d)[i], frames_in(h, d)[j]]
                0 <= i < frames_out(h, d).len() && 0 <= j < frames_in(h, d).len() && frames_out(h, d)[i].peer == to && (frames_out(h, d)[i].f matches
                    quic::frame::SpecFrame::PathChallenge(x) && frames_in(h, d)[j].f == quic::frame::SpecFrame::PathResponse(x));
            assert(frames_out(h, e)[i] == frames_out(h, d)[i] && frames_in(h, e)[j] == frames_in(h, d)[j]);
            assert(answered_in(h, e, to));
        }
        assert(validated(h, a, to));
    }
}

/// The walk's start: the facts of a view before the packet that `o` opens.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, s: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        view_tab(h, cfg, l, a, o->Opened_p.kind, s, m),
    ensures
        mid_tab(h, cfg, l, a, o, 0, s, m),
{
    let k = o->Opened_p.kind;
    let c = a.push(cut_to(o, 0));
    let was = |x: Pkt| outstanding(h, cfg, l, a, x);
    let open = |x: Pkt| fate(h, cfg, l, a, o, 0, x) is None;
    assert(s.la[sp(k)] == top_after(h, a, o, 0)) by {
        assert(o->Opened_p.frames.take(0) =~= Seq::<quic::frame::SpecFrame>::empty());
        assert(frs(k, o->Opened_p.pn, 0, arbitrary(), o->Opened_p.frames.take(0)) =~= Seq::<Fr>::empty());
    }
    assert(rtt_tab(h, cfg, l, a, o, 0, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt_acked(h, cfg, l, a, o, 0, m[p]) by {
            lemma_confirms_start(h, a, o, m[p]);
        }
    }
    lemma_cut_pkts(h, a, o, 0);
    let xs = pkts(h, a);
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies open(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m) by {
        assert(was(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m));
        reveal_with_fuel(fate, 1);
    }
    assert forall|y: int| 0 <= y < s.fl[sp(k)].len() implies #[trigger] of_tab(h, c, k, s, m, y) by {
        assert(of_tab(h, a, k, s, m, y));
        reveal(of_tab);
        let r = s.fl[sp(k)][y];
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m) && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, a, xs[i]);
        crate::fated::lemma_find(xs, xs[i].k, xs[i].pn);
        lemma_confirms_start(h, a, o, xs[i].to);
        lemma_cut_old(h, a, o, 0, xs[i]);
    }
    assert(aloft_tab(h, c, k, s, m, open));
    reveal(mid_tab);
}

/// Acts that record what recovery decided: they send, receive and forget nothing.
pub open spec fn decides(y: Act) -> bool {
    y is Acked || y is Lost || y is Counted
}

/// Such acts leave the packets and what they make too old.
pub proof fn lemma_old_after(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> decides(#[trigger] ys[i]),
    ensures
        pkts(h, a + ys) == pkts(h, a),
        forall|x: Pkt| #[trigger] too_old(h, a + ys, x) == too_old(h, a, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies decides(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_old_after(h, a, zs);
        let (b, c) = (a + zs, a + ys);
        assert(c =~= b.push(ys.last()));
        assert(decides(ys[ys.len() - 1]));
        assert forall|x: Pkt| #[trigger] too_old(h, c, x) == too_old(h, b, x) by {
            lemma_old_push(h, b, ys.last(), x);
        }
        assert(c.drop_last() =~= b);
        assert(pkts(h, c) =~= pkts(h, b));
    }
}

proof fn lemma_old_push(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Pkt)
    requires
        decides(y),
    ensures
        too_old(h, a.push(y), x) == too_old(h, a, x),
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert(pkts(h, b) =~= pkts(h, a));
    assert(b.take(b.len() as int) =~= b);
    assert(a.take(a.len() as int) =~= a);
    assert forall|j: int| 0 <= j <= a.len() implies #[trigger] b.take(j) == a.take(j) by {
        assert(b.take(j) =~= a.take(j));
    }
    assert(!confirms(h, b, x.to));
    assert(before_drop(h, b, x) == before_drop(h, a, x)) by {
        if before_drop(h, b, x) {
            let j = choose|j: int| 0 <= j < b.len() && #[trigger] b[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(j)), x.k, x.pn) is Some;
            assert(b.take(j) == a.take(j));
            assert(a[j] == b[j]);
        }
        if before_drop(h, a, x) {
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] a[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
            assert(b.take(j) == a.take(j));
            assert(b[j] == a[j]);
        }
    }
    if too_old(h, b, x) && !before_drop(h, b, x) {
        let j = choose|j: int| 0 <= j <= b.len() && #[trigger] confirms(h, b.take(j), x.to) && find_pkt(pkts(h, b.take(j)), x.k, x.pn) is Some;
        assert(j <= a.len());
        assert(b.take(j) == a.take(j));
        assert(confirms(h, a.take(j), x.to));
    }
    if too_old(h, a, x) && !before_drop(h, a, x) {
        let j = choose|j: int| 0 <= j <= a.len() && #[trigger] confirms(h, a.take(j), x.to) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
        assert(b.take(j) == a.take(j));
        assert(confirms(h, b.take(j), x.to));
    }
}

/// The walk's end: where the frames are all done, the acts `ys` that record their verdicts give a view again. That the verdicts
/// recorded are the frames' (`decided` of a tracked packet iff `fate` has one) is what `decided::agrees` and `recs::tied` say of the
/// records `mid_tab` leaves in flight; here a premise.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, ys: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        mid_tab(h, cfg, l, a, o, o->Opened_p.frames.len() as int, s, m),
        forall|i: int| 0 <= i < ys.len() ==> decides(#[trigger] ys[i]),
        !discarded(h, cfg, l, a.push(o) + ys, o->Opened_p.kind),
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == o->Opened_p.kind && pkts(h, a)[i].counts ==> !decided(a.push(o) + ys, o->Opened_p.kind, pkts(h, a)[i].pn)
            == (fate(h, cfg, l, a, o, o->Opened_p.frames.len() as int, pkts(h, a)[i]) is None),
    ensures
        view_tab(h, cfg, l, a.push(o) + ys, o->Opened_p.kind, s, m),
{
    let (k, n) = (o->Opened_p.kind, o->Opened_p.frames.len() as int);
    let c = a.push(o);
    let b = c + ys;
    assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
    assert(cut_to(o, n) == o);
    let open = |x: Pkt| fate(h, cfg, l, a, o, n, x) is None;
    assert(s.la[sp(k)] == top_after(h, a, o, n) && rtt_tab(h, cfg, l, a, o, n, s, m) && aloft_tab(h, c, k, s, m, open)) by {
        reveal(mid_tab);
    }
    assert(c.drop_last() =~= a);
    assert forall|i: int| 0 <= i < ys.len() implies mute_act(#[trigger] ys[i]) by {
        assert(decides(ys[i]));
    }
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, b, m[p]) by {
        lemma_mute_add(h, cfg, l, c, ys, m[p]);
        assert(rtt(h, cfg, l, c, m[p]) == rtt_acked(h, cfg, l, a, o, n, m[p]));
    }
    assert(s.la[sp(k)] == top_named(frames_in(h, b), k)) by {
        lemma_mute_add(h, cfg, l, c, ys, arbitrary());
        lemma_opened_tops(h, a, o, k);
    }
    lemma_old_after(h, c, ys);
    lemma_cut_pkts(h, a, o, n);
    let is = |x: Pkt| outstanding(h, cfg, l, b, x);
    let xs = pkts(h, a);
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies is(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m) by {
        assert(open(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m));
    }
    assert forall|y: int| 0 <= y < s.fl[sp(k)].len() implies #[trigger] of_tab(h, b, k, s, m, y) by {
        assert(of_tab(h, c, k, s, m, y));
        reveal(of_tab);
    }
    assert(aloft_tab(h, b, k, s, m, is));
}

} // verus!
