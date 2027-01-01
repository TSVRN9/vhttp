//! No packet is acknowledged that no ACK frame received names (master clause B8, in part): the ACK frames of a life's `Opened` acts are
//! those its connection's recovery took (`quictls::qsg::acked`), so each `Acked` act that `woven::whole` puts in stands after the
//! act that brought the frame it is of.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::cut_at;
#[cfg(verus_keep_ghost)]
use quictls::qsg::cuts::lemma_receive_cut;
#[cfg(verus_keep_ghost)]
use crate::h3_told::lemma_told_unit;
use crate::heard::*;
#[cfg(verus_keep_ghost)]
use crate::home_judged::heard_to;
#[cfg(verus_keep_ghost)]
use crate::home_told::{ack_pkt, heard_ack};
use crate::heard_step::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::sealed::unit_gens;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::pathed;
#[cfg(verus_keep_ghost)]
use crate::woven::step_acts;
use crate::wrote::*;
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::of_kind;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acked_by, acks, lemma_named_at, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::names_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdAct, LdRun, LdStep};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{CidUpdate, ConnId};
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::acked::*;

verus! {

pub open spec fn named(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Acked { k, pn } ==> ack_got(h, a, k, pn)
}

/// Each `Acked` act of `a` is of a packet that an ACK frame received before it names.
#[verifier::opaque]
pub open spec fn all_named(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> named(h, a.take(i), #[trigger] a[i])
}

// =====================================================================================================================
// The ACK frames of the acts
// =====================================================================================================================

pub open spec fn acks_by(x: Act) -> Seq<(PacketKind, SpecAck)> {
    match x {
        Act::Opened { p, .. } => acks(of_kind(p.kind, p.frames)),
        _ => Seq::empty(),
    }
}

/// The ACK frames received, in order.
pub open spec fn acks_in(a: Seq<Act>) -> Seq<(PacketKind, SpecAck)>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        acks_in(a.drop_last()) + acks_by(a.last())
    }
}

proof fn lemma_acks_cat(a: Seq<Act>, b: Seq<Act>)
    ensures
        acks_in(a + b) == acks_in(a) + acks_in(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(acks_in(a) + acks_in(b) =~= acks_in(a));
    } else {
        lemma_acks_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(acks_in(a + b) =~= acks_in(a) + acks_in(b));
    }
}

proof fn lemma_acks_strip(a: Seq<Act>)
    ensures
        acks_in(strip(a)) == acks_in(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_acks_strip(a.drop_last());
        let b = strip(a.drop_last());
        assert(b.push(blank(a.last())).drop_last() =~= b);
        if is_rec(a.last()) {
            assert(acks_in(a) =~= acks_in(a.drop_last()));
        }
    } else {
        assert(strip(a) =~= a);
    }
}

/// Recovery's own acts bring none.
proof fn lemma_acks_rec(a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|x: int| 0 <= x < ys.len() ==> is_rec(#[trigger] ys[x]),
    ensures
        acks_in(a + ys) == acks_in(a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert(is_rec(ys[ys.len() - 1]));
        assert forall|x: int| 0 <= x < zs.len() implies is_rec(#[trigger] zs[x]) by {
            assert(zs[x] == ys[x]);
        }
        lemma_acks_rec(a, zs);
        assert((a + ys).drop_last() =~= a + zs);
        assert(acks_in(a + ys) =~= acks_in(a));
    }
}

proof fn lemma_acks_put(a: Seq<Act>, x: Act)
    ensures
        acks_in(put(a, x)) == acks_in(a) + acks_by(x),
{
    if is_rec(x) {
        assert(acks_in(a) + acks_by(x) =~= acks_in(a));
    } else {
        assert(put(a, x).drop_last() =~= a);
    }
}

pub proof fn lemma_acks_count(k: PacketKind, fs: Seq<SpecFrame>)
    ensures
        acks(of_kind(k, fs)).len() == acks_of(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_acks_count(k, fs.drop_last());
        assert(of_kind(k, fs).drop_last() =~= of_kind(k, fs.drop_last()));
        assert(of_kind(k, fs).last() == (k, fs.last()));
    }
}

/// `n` acts of `xs` brought as many ACK frames as they have marks.
proof fn lemma_acks_marks(xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        acks_in(xs.take(n)).len() == marks_in(xs, false, n),
        acks_in(xs.take(n)).is_prefix_of(acks_in(xs)),
        n < xs.len() ==> acks_in(xs.take(n + 1)) == acks_in(xs.take(n)) + acks_by(xs[n]),
    decreases n,
{
    lemma_acks_cat(xs.take(n), xs.skip(n));
    assert(xs.take(n) + xs.skip(n) =~= xs);
    assert((acks_in(xs.take(n)) + acks_in(xs.skip(n))).take(acks_in(xs.take(n)).len() as int) =~= acks_in(xs.take(n)));
    if n < xs.len() {
        assert(xs.take(n + 1).drop_last() =~= xs.take(n));
    }
    if n > 0 {
        lemma_acks_marks(xs, n - 1);
        if let Act::Opened { p, .. } = xs[n - 1] {
            lemma_acks_count(p.kind, p.frames);
        }
    } else {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    }
}

/// The ACK frames of the log are the acts'.
proof fn lemma_acks_norm(x: Seq<TlsCall>)
    ensures
        acks_got(norm(x)) == acks_got(x),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_acks_norm(x.drop_last());
        let y = norm(x.drop_last());
        if kept(x.last()) {
            let e = plain(x.last(), seen_in(x.drop_last(), x.last()));
            assert(y.push(e).drop_last() =~= y);
            assert(acks_at(e) == acks_at(x.last()));
        } else {
            assert(acks_got(x) =~= acks_got(x.drop_last()));
        }
    }
}

proof fn lemma_acks_raw(h: Seq<Ev>, a: Seq<Act>)
    ensures
        acks_got(raw(h, a)) == acks_in(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_acks_raw(h, a.drop_last());
        assert(raw(h, a).drop_last() =~= raw(h, a.drop_last()));
        assert(raw(h, a).last() == raw1(h, a.last()));
    }
}

/// A frame among them is one received.
proof fn lemma_acks_got(h: Seq<Ev>, a: Seq<Act>, x: int, pn: u64)
    requires
        0 <= x < acks_in(a).len(),
        ack_contains(acks_in(a)[x].1, pn),
    ensures
        ack_got(h, a, acks_in(a)[x].0, pn),
    decreases a.len(),
{
    let b = a.drop_last();
    let (fs, gs) = (frames_in(h, b), frames_in(h, a));
    if x < acks_in(b).len() {
        lemma_acks_got(h, b, x, pn);
        let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == acks_in(b)[x].0 && (fs[i].f matches SpecFrame::Ack(y) && ack_contains(y, pn));
        assert(gs[i] == fs[i]);
    } else {
        let p = a.last()->Opened_p;
        let i = lemma_ack_at(p.kind, p.frames, x - acks_in(b).len());
        assert(gs[fs.len() + i].f == p.frames[i] && gs[fs.len() + i].k == p.kind);
    }
}

proof fn lemma_ack_at(k: PacketKind, fs: Seq<SpecFrame>, x: int) -> (i: int)
    requires
        0 <= x < acks(of_kind(k, fs)).len(),
    ensures
        0 <= i < fs.len(),
        acks(of_kind(k, fs))[x].0 == k,
        fs[i] == SpecFrame::Ack(acks(of_kind(k, fs))[x].1),
    decreases fs.len(),
{
    let gs = fs.drop_last();
    assert(of_kind(k, fs).drop_last() =~= of_kind(k, gs));
    assert(of_kind(k, fs).last() == (k, fs.last()));
    if x < acks(of_kind(k, gs)).len() {
        lemma_ack_at(k, gs, x)
    } else {
        fs.len() - 1
    }
}

// =====================================================================================================================
// Where the frames stand
// =====================================================================================================================

/// The acts `a` hold the ACK frames that recovery had taken before step `j`.
#[verifier::opaque]
pub open spec fn placed(a: Seq<Act>, r: LdRun, j: int) -> bool {
    exists|ks: Seq<(PacketKind, SpecAck)>| #[trigger] acked_by(r, ks) && acks_agree(acks_in(a), ks) && nameds(r.steps.take(j)) <= acks_in(a).len()
}

/// One of the two lists of ACK frames begins the other: recovery's history took no more than it did, the acts may hold more.
pub open spec fn acks_agree(a: Seq<(PacketKind, SpecAck)>, ks: Seq<(PacketKind, SpecAck)>) -> bool {
    forall|x: int| 0 <= x < a.len() && x < ks.len() ==> #[trigger] a[x] == ks[x]
}

/// So they name what those steps read as acknowledged.
pub proof fn lemma_placed_heard(a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        placed(a, r, j),
    ensures
        heard_to(a, r, i),
{
    reveal(placed);
    let ks = choose|ks: Seq<(PacketKind, SpecAck)>| #[trigger] acked_by(r, ks) && acks_agree(acks_in(a), ks) && nameds(r.steps.take(j)) <= acks_in(a).len();
    reveal(heard_to);
    assert forall|v: int, k: PacketKind, pn: u64| v < i && #[trigger] names_at(r, v, k, pn) implies heard_ack(a, k, pn) by {
        let x = lemma_named_at(r, ks, v, pn);
        assert(r.steps.take(v) =~= r.steps.take(j).take(v));
        lemma_nameds_on(r.steps, v, j);
        assert(acks_in(a)[x] == ks[x]);
        lemma_acks_opened(a, x, pn);
    }
}

proof fn lemma_acks_opened(a: Seq<Act>, x: int, pn: u64)
    requires
        0 <= x < acks_in(a).len(),
        ack_contains(acks_in(a)[x].1, pn),
    ensures
        heard_ack(a, acks_in(a)[x].0, pn),
    decreases a.len(),
{
    let b = a.drop_last();
    let k = acks_in(a)[x].0;
    if x < acks_in(b).len() {
        lemma_acks_opened(b, x, pn);
        let n = choose|n: int| 0 <= n < b.len() && (#[trigger] b[n] matches Act::Opened { p, .. } && ack_pkt(p, k, pn));
        assert(a[n] == b[n]);
    } else {
        let p = a.last()->Opened_p;
        let i = lemma_ack_at(p.kind, p.frames, x - acks_in(b).len());
        assert(p.frames[i] matches SpecFrame::Ack(y) && ack_contains(y, pn));
        assert(a[a.len() - 1] == a.last());
        assert(ack_pkt(p, k, pn));
    }
}

pub proof fn lemma_placed_less(a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        placed(a, r, j),
        0 <= i <= j <= r.steps.len(),
    ensures
        placed(a, r, i),
{
    reveal(placed);
    assert(r.steps.take(i) =~= r.steps.take(j).take(i));
    lemma_nameds_on(r.steps, i, j);
}

/// ... as the weave of a unit's acts puts them.
pub proof fn lemma_weave_placed(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        begins_at(h, r, tx, o, b, xs),
        0 <= n <= xs.len(),
    ensures
        n == 0 ==> placed(b, r, stop(r, tx, o, xs, 0)),
        n > 0 ==> placed(put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]), r, stop(r, tx, o, xs, n)),
        n == xs.len() ==> placed(weave(r, addrs, tx, o, b, xs, n), r, r.steps.len() as int),
{
    if n == 0 {
        lemma_first_placed(h, r, tx, o, b, xs);
    } else {
        lemma_put_placed(h, r, addrs, tx, o, b, xs, n);
    }
    if n == xs.len() {
        lemma_end_placed(h, r, addrs, tx, o, b, xs);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_first_placed(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        begins_at(h, r, tx, o, b, xs),
    ensures
        placed(b, r, stop(r, tx, o, xs, 0)),
{
    let ks = acks_in(b) + acks_in(xs);
    let got_by = ks.take(nameds(r.steps) as int);
    assert(ld_ok(r) && nameds(r.steps) <= ks.len() && acked_by(r, got_by)) by {
        reveal(begins_at);
    }
    lemma_far_acks(h, r, tx, o, b, xs, 0);
    assert(xs.take(0) =~= Seq::<Act>::empty());
    assert(acks_in(b) + acks_in(xs.take(0)) =~= acks_in(b));
    assert(ks.take(acks_in(b).len() as int) =~= acks_in(b));
    reveal(placed);
}

#[verifier::spinoff_prover]
proof fn lemma_put_placed(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        begins_at(h, r, tx, o, b, xs),
        0 < n <= xs.len(),
    ensures
        placed(put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]), r, stop(r, tx, o, xs, n)),
{
    let ks = acks_in(b) + acks_in(xs);
    let got_by = ks.take(nameds(r.steps) as int);
    assert(ld_ok(r) && nameds(r.steps) <= ks.len() && acked_by(r, got_by)) by {
        reveal(begins_at);
    }
    lemma_far_acks(h, r, tx, o, b, xs, n);
    lemma_acks_marks(xs, n);
    let got = acks_in(b) + acks_in(xs.take(n));
    assert(got.is_prefix_of(ks)) by {
        assert(ks.take(got.len() as int) =~= acks_in(b) + acks_in(xs).take(acks_in(xs.take(n)).len() as int));
    }
    lemma_named_weave(h, r, addrs, tx, o, b, xs, n - 1);
    lemma_acks_marks(xs, n - 1);
    lemma_acks_put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
    assert(acks_in(put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1])) =~= got);
    reveal(placed);
}

#[verifier::spinoff_prover]
proof fn lemma_end_placed(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        begins_at(h, r, tx, o, b, xs),
    ensures
        placed(weave(r, addrs, tx, o, b, xs, xs.len() as int), r, r.steps.len() as int),
{
    let n = xs.len() as int;
    let ks = acks_in(b) + acks_in(xs);
    let got_by = ks.take(nameds(r.steps) as int);
    assert(ld_ok(r) && nameds(r.steps) <= ks.len() && acked_by(r, got_by)) by {
        reveal(begins_at);
    }
    lemma_named_weave(h, r, addrs, tx, o, b, xs, n);
    assert(xs.take(n) =~= xs);
    assert(acks_in(weave(r, addrs, tx, o, b, xs, n)) =~= ks);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    reveal(placed);
}

/// ... of a life that the unit's datagram ended: the history before the ending packet.
pub proof fn lemma_cut_unit_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
            begins_at(h, cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c), false, o, whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_named_upto(h, cfg, run, units, i);
    lemma_named_upto(h, cfg, run, units, i + 1);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_view_heard(h, cfg, run, units, i);
    lemma_view_heard(h, cfg, run, units, i + 1);
    assert(slots_acked(old) && forall|v: int| 0 <= v < fs.len() ==> all_named(h, #[trigger] fs[v])) by {
        reveal(named_at);
    }
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    lemma_cut_begins(h, old, u, new, w, w2, fs, j);
}

/// Where the steps of the slot that a unit leaves open start.
pub proof fn lemma_unit_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (whole_of(run, units, i)[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            &&& begins_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, o, b, w2.ls[j].acts.skip(n))
            &&& !w.who.contains_key(c) ==> j >= w.ls.len() && !old.slots.contains_key(c)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_named_upto(h, cfg, run, units, i);
    lemma_named_upto(h, cfg, run, units, i + 1);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_view_heard(h, cfg, run, units, i);
    lemma_view_heard(h, cfg, run, units, i + 1);
    lemma_unit_heard(h, cfg, run, units, i);
    assert(slots_acked(old) && slots_acked(new) && forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j])) by {
        reveal(named_at);
    }
    assert(u is Transmit ==> unopened(if w2.who[c] < w.ls.len() { w.ls[w2.who[c]].acts } else { Seq::empty() }, w2.ls[w2.who[c]].acts)) by {
        reveal(none_opened);
    }
    lemma_open_begins(h, old, u, new, w, w2, fs, c);
}

/// ... and those of a history that stopped at a view, with no ACK frame after it.
pub proof fn lemma_view_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, r: LdRun, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(r),
        calm(run[i].slots[c].q.h3s.conn.ld, r),
        r.grew(run[i].slots[c].q.h3s.conn.ld),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
    ensures
        begins_at(h, r, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], xs),
{
    hide(server_ok_run);
    let (s, w, fs) = (run[i], led_of(run, units, i).0, whole_of(run, units, i));
    let (j, e) = (w.who[c], s.slots[c].q.h3s.conn.ld);
    lemma_view_heard(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_named_upto(h, cfg, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    let a = w.ls[j].acts;
    assert(ld_ok(e) && acked_by(e, acks_in(a)) && 0 <= j < w.ls.len()) by {
        reveal(named_at);
        reveal(slots_acked);
        lemma_told_last(h, s, w, c);
        lemma_acks_life(s, w, c);
    }
    assert(all_named(h, fs[j])) by {
        reveal(named_at);
        assert(fs.len() == w.ls.len()) by {
            reveal(wholes);
        }
    }
    lemma_whole_acks(w.ls, fs, j);
    assert(acks_in(xs) =~= Seq::<(PacketKind, SpecAck)>::empty()) by {
        lemma_sent_no_acks(xs);
    }
    assert(acks_in(fs[j]) + acks_in(xs) =~= acks_in(fs[j]));
    assert(r.steps.take(e.steps.len() as int) =~= e.steps && e.steps.len() <= r.steps.len() && forall|v: int|
        e.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Named) && !quic::api_spec::ld_named::by_ack(r.steps[v].act)) by {
        reveal(LdRun::grew);
        reveal(calm);
    }
    quic::api_spec::ld_named::lemma_named_quiet(e, r, acks_in(fs[j]));
    assert(e.steps.take(e.steps.len() as int) =~= e.steps);
    assert(nameds(e.steps) == acks_in(fs[j]).len()) by {
        reveal(acked_by);
    }
    assert(nameds(r.steps) == acks_in(fs[j]).len()) by {
        reveal(acked_by);
    }
    assert(acks_in(fs[j]).take(nameds(r.steps) as int) =~= acks_in(fs[j]));
    reveal(begins_at);
}

proof fn lemma_sent_no_acks(xs: Seq<Act>)
    requires
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
    ensures
        acks_in(xs).len() == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies (#[trigger] ys[v]) is Sent by {
            assert(ys[v] == xs[v]);
        }
        lemma_sent_no_acks(ys);
        assert(xs.last() == xs[xs.len() - 1]);
    }
}

// =====================================================================================================================
// Steps and acts
// =====================================================================================================================

/// Before the `c`th ACK frame is taken, `c` are.
proof fn lemma_nth_acks(s: Seq<LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
    ensures
        nameds(s.take(nth_mark(s, false, i, c))) <= nameds(s.take(i)) + c,
    decreases s.len() - i,
{
    if i < s.len() {
        assert(s.take(i + 1).drop_last() =~= s.take(i));
        assert(s.take(i + 1).last() == s[i]);
        if !marks(s[i].act, false) {
            lemma_nth_acks(s, i + 1, c);
        } else if c > 0 {
            lemma_nth_acks(s, i + 1, (c - 1) as nat);
        }
    }
}

/// The acts of step `i`, once the frame it is of was received.
proof fn lemma_step_named(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, ks: Seq<(PacketKind, SpecAck)>, y: int)
    requires
        ld_ok(r),
        nameds(r.steps) <= ks.len(),
        acked_by(r, ks.take(nameds(r.steps) as int)),
        acks_in(a).is_prefix_of(ks),
        0 <= i < r.steps.len(),
        nameds(r.steps.take(i)) <= acks_in(a).len(),
        0 <= y < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs).len(),
    ensures
        named(h, a, step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs)[y]),
{
    let (s, act) = (r.at(i), r.steps[i].act);
    let ys = step_acts(s, act, r.steps[i].to, addrs);
    if let LdAct::Acked { k, lo, hi, i: i2, j: j2 } = act {
        quic::api_spec::ld_thm::lemma_at(r, i);
        let pn = s.fl[sp(k)][i2 + y].pn;
        assert(ys[y] == (Act::Acked { k, pn }));
        assert(lo <= pn <= hi);
        let x = lemma_named_at(r, ks.take(nameds(r.steps) as int), i, pn);
        lemma_nameds_on(r.steps, i, r.steps.len() as int);
        assert(r.steps.take(r.steps.len() as int) =~= r.steps);
        assert(ks.take(nameds(r.steps) as int)[x] == ks[x]);
        assert(acks_in(a)[x] == ks[x]);
        lemma_acks_got(h, a, x, pn);
    } else {
        lemma_no_acked(s, act, r.steps[i].to, addrs, y);
    }
}

/// No other step acknowledges.
proof fn lemma_no_acked(s: quic::api_spec::ld_run::LdState, act: LdAct, t: quic::api_spec::ld_run::LdState, addrs: Map<PathId, Addr>, y: int)
    requires
        !(act is Acked),
        0 <= y < step_acts(s, act, t, addrs).len(),
    ensures
        !(step_acts(s, act, t, addrs)[y] is Acked),
{
    if let LdAct::Pump { mad, .. } = act {
        let b = s.v.backlog[0];
        if y > 0 {
            lemma_persist_kind(t.v, b, addrs, b.next + 1int, y - 1);
        }
    }
}

proof fn lemma_persist_kind(v: quic::api_spec::conn_api::SpecRecovery, b: quic::api_spec::conn_api::SpecRecBatch, addrs: Map<PathId, Addr>, n: int, y: int)
    requires
        0 <= y < persist_acts(v, b, addrs, n).len(),
    ensures
        persist_acts(v, b, addrs, n)[y] is Persist,
    decreases n,
{
    if n > 0 && y < persist_acts(v, b, addrs, n - 1).len() {
        lemma_persist_kind(v, b, addrs, n - 1, y);
    }
}

/// `ys` after `a`, each named by the frames of `a`.
proof fn lemma_named_push(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_named(h, a),
        forall|i: int| 0 <= i < ys.len() ==> named(h, a, #[trigger] ys[i]),
    ensures
        all_named(h, a + ys),
{
    reveal(all_named);
    let b = a + ys;
    assert forall|i: int| 0 <= i < b.len() implies named(h, b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b.take(i) =~= a.take(i));
            assert(b[i] == a[i]);
        } else {
            let c = ys.take(i - a.len());
            assert(b[i] == ys[i - a.len()]);
            assert(b.take(i) =~= a + c);
            if let Act::Acked { k, pn } = b[i] {
                lemma_got_on(h, a, c, k, pn);
            }
        }
    }
}

proof fn lemma_got_on(h: Seq<Ev>, a: Seq<Act>, c: Seq<Act>, k: PacketKind, pn: u64)
    requires
        ack_got(h, a, k, pn),
    ensures
        ack_got(h, a + c, k, pn),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(a + c =~= a);
    } else {
        let b = a + c.drop_last();
        lemma_got_on(h, a, c.drop_last(), k, pn);
        assert((a + c).drop_last() =~= b);
        let (fs, gs) = (frames_in(h, b), frames_in(h, a + c));
        let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == k && (fs[i].f matches SpecFrame::Ack(y) && ack_contains(y, pn));
        assert(gs[i] == fs[i]);
    }
}

/// Steps `i` to `j`.
proof fn lemma_named_range(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, ks: Seq<(PacketKind, SpecAck)>)
    requires
        ld_ok(r),
        nameds(r.steps) <= ks.len(),
        acked_by(r, ks.take(nameds(r.steps) as int)),
        acks_in(a).is_prefix_of(ks),
        0 <= i <= j <= r.steps.len(),
        nameds(r.steps.take(j)) <= acks_in(a).len(),
    ensures
        forall|y: int| 0 <= y < run_acts(r, addrs, i, j).len() ==> named(h, a, #[trigger] run_acts(r, addrs, i, j)[y]),
    decreases j - i,
{
    if i < j {
        lemma_nameds_on(r.steps, j - 1, j);
        lemma_named_range(h, a, r, addrs, i, j - 1, ks);
        let (xs, zs) = (run_acts(r, addrs, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs));
        assert forall|y: int| 0 <= y < run_acts(r, addrs, i, j).len() implies named(h, a, #[trigger] run_acts(r, addrs, i, j)[y]) by {
            if y < xs.len() {
                assert(run_acts(r, addrs, i, j)[y] == xs[y]);
            } else {
                lemma_step_named(h, a, r, addrs, j - 1, ks, y - xs.len());
            }
        }
    }
}

proof fn lemma_named_join(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, ks: Seq<(PacketKind, SpecAck)>)
    requires
        ld_ok(r),
        nameds(r.steps) <= ks.len(),
        acked_by(r, ks.take(nameds(r.steps) as int)),
        acks_in(a).is_prefix_of(ks),
        0 <= i <= j <= r.steps.len(),
        nameds(r.steps.take(j)) <= acks_in(a).len(),
        all_named(h, a),
    ensures
        all_named(h, join(a, run_acts(r, addrs, i, j))),
        acks_in(join(a, run_acts(r, addrs, i, j))) == acks_in(a),
{
    lemma_named_range(h, a, r, addrs, i, j, ks);
    lemma_named_push(h, a, run_acts(r, addrs, i, j));
    lemma_steps_rec(r, addrs, i, j);
    lemma_acks_rec(a, run_acts(r, addrs, i, j));
}

proof fn lemma_named_put(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        all_named(h, a),
    ensures
        all_named(h, put(a, x)),
{
    if !is_rec(x) {
        lemma_named_push(h, a, seq![moved(a, x)]);
        assert(put(a, x) =~= a + seq![moved(a, x)]);
    }
}

proof fn lemma_named_put_all(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_named(h, b),
    ensures
        all_named(h, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_named_put_all(h, b, xs.drop_last());
        lemma_named_put(h, put_all(b, xs.drop_last()), xs.last());
    }
}

/// Where a unit's steps start: `b` brought the ACK frames taken up to step `o`, and `xs` the rest.
#[verifier::opaque]
pub open spec fn begins_at(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= o <= r.steps.len()
    &&& all_named(h, b)
    // recovery's history took the first of those ACK frames, all of them unless the connection ended in the unit
    &&& nameds(r.steps) <= (acks_in(b) + acks_in(xs)).len()
    &&& acked_by(r, (acks_in(b) + acks_in(xs)).take(nameds(r.steps) as int))
    &&& nameds(r.steps.take(o)) <= acks_in(b).len()
    &&& !tx || acks_in(xs).len() == 0
}

/// How far the steps may go once `n` of the acts are in: no further than their ACK frames.
proof fn lemma_far_acks(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        begins_at(h, r, tx, o, b, xs),
        0 <= n <= xs.len(),
    ensures
        o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        n > 0 ==> stop(r, tx, o, xs, n - 1) <= stop(r, tx, o, xs, n),
        nameds(r.steps.take(stop(r, tx, o, xs, n))) <= acks_in(b).len() + acks_in(xs.take(n)).len(),
        nameds(r.steps.take(r.steps.len() as int)) <= acks_in(b).len() + acks_in(xs).len(),
{
    reveal(begins_at);
    let (s, l) = (r.steps, r.steps.len() as int);
    let c = marks_in(xs, tx, n);
    assert(s.take(l) =~= s);
    assert(nameds(s) <= acks_in(b).len() + acks_in(xs).len());
    lemma_nth_mono(s, tx, o, 0, c);
    if n > 0 {
        lemma_nth_mono(s, tx, o, marks_in(xs, tx, n - 1), c);
    }
    lemma_acks_marks(xs, n);
    if tx {
        lemma_nameds_on(s, stop(r, tx, o, xs, n), l);
    } else {
        lemma_nth_acks(s, o, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_named_weave(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        begins_at(h, r, tx, o, b, xs),
        0 <= n <= xs.len(),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n);
            all_named(h, a) && acks_in(a) == acks_in(b) + acks_in(xs.take(n))
        }),
    decreases n,
{
    let ks = acks_in(b) + acks_in(xs);
    let j = stop(r, tx, o, xs, n);
    lemma_far_acks(h, r, tx, o, b, xs, n);
    lemma_acks_marks(xs, n);
    let got = acks_in(b) + acks_in(xs.take(n));
    assert(got.is_prefix_of(ks)) by {
        assert(ks.take(got.len() as int) =~= acks_in(b) + acks_in(xs).take(acks_in(xs.take(n)).len() as int));
    }
    assert(ld_ok(r) && nameds(r.steps) <= ks.len() && acked_by(r, ks.take(nameds(r.steps) as int)) && all_named(h, b) && 0 <= o) by {
        reveal(begins_at);
    }
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(got =~= acks_in(b));
        lemma_named_join(h, b, r, addrs, o, j, ks);
    } else {
        lemma_named_weave(h, r, addrs, tx, o, b, xs, n - 1);
        lemma_far_acks(h, r, tx, o, b, xs, n - 1);
        lemma_acks_marks(xs, n - 1);
        let (a, x) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
        lemma_named_put(h, a, x);
        lemma_acks_put(a, x);
        assert(acks_in(put(a, x)) =~= got);
        lemma_named_join(h, put(a, x), r, addrs, stop(r, tx, o, xs, n - 1), j, ks);
    }
}

proof fn lemma_named_woven(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        begins_at(h, r, tx, o, b, xs),
    ensures
        all_named(h, woven(r, addrs, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_named_weave(h, r, addrs, tx, o, b, xs, n);
    lemma_far_acks(h, r, tx, o, b, xs, n);
    assert(xs.take(n) =~= xs);
    let ks = acks_in(b) + acks_in(xs);
    assert(ks.take(ks.len() as int) =~= ks);
    assert(ld_ok(r) && nameds(r.steps) <= ks.len() && acked_by(r, ks.take(nameds(r.steps) as int))) by {
        reveal(begins_at);
    }
    lemma_named_join(h, weave(r, addrs, tx, o, b, xs, n), r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int, ks);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Every slot's recovery took the ACK frames its log has.
#[verifier::opaque]
pub open spec fn slots_acked(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> acks_told(s.slots[c].q)
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_acked(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        acks_told(old.slots[c].q),
    ensures
        acks_told(new.slots[c].q),
{
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_acks_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_acks_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

proof fn lemma_call_acked(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
        acks_told(a),
    ensures
        acks_told(b),
{
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_acks_cids(a, b, out);
    } else if qs_retire_step(a, b) {
        lemma_acks_retire(a, b);
    } else if quictls::api::qs_count_step(a, b) {
        quictls::qsg::acked::lemma_acks_count(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_acks_respond(a, id, resp, fin, b, ev, r);
    }
}

/// One unit, on a slot there was.
#[verifier::spinoff_prover]
proof fn lemma_slot_acked(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        acks_told(old.slots[c].q),
    ensures
        acks_told(new.slots[c].q),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_acked(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => {
            if e == c {
                let tail = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
                lemma_acks_reset(a, tail, now, b, ev);
            }
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_acks_timeout(a, now, rnd.conn, b, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_acks_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                lemma_sent_acked(old, c, now, new);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_acked(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
                lemma_acks_goaway(a, b, ev);
            } else {
                lemma_acks_end(a, b, now);
            }
        },
        _ => {},
    }
}

proof fn lemma_sent_acked(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        acks_told(old.slots[c].q),
    ensures
        acks_told(new.slots[c].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_acked(old, c, now, new, chain, paths, k);
    if chain[k + 1] != chain[k] {
        lemma_acks_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

proof fn lemma_chain_acked(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        acks_told(old.slots[c].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        acks_told(chain[i]),
    decreases i,
{
    if i > 0 {
        let k = i - 1;
        lemma_chain_acked(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        lemma_acks_transmit(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
    }
}

proof fn lemma_born_acked(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        acks_told(new.slots[c].q),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_acks_accept(d, 0, now, r, tp, new.slots[c].q, ev);
}

/// The whole lives `fs` at the view `s`.
#[verifier::opaque]
pub open spec fn named_at(h: Seq<Ev>, s: SpecServer, fs: Seq<Seq<Act>>) -> bool {
    &&& slots_acked(s)
    &&& forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j])
}

/// While its connection is open, a life brought the ACK frames that its recovery took.
proof fn lemma_acks_life(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        w.who.contains_key(c),
    ensures
        acks_got(s.slots[c].q.log) == acks_in(w.ls[w.who[c]].acts),
{
    let (l, log) = (w.ls[w.who[c]], s.slots[c].q.log);
    assert(slot_told(s.hist, s.cfg, l, s.slots[c].q)) by {
        reveal(heard_ok);
    }
    assert(norm(raw(s.hist, l.acts)) == norm(log)) by {
        reveal(told_by);
    }
    lemma_acks_norm(raw(s.hist, l.acts));
    lemma_acks_norm(log);
    lemma_acks_raw(s.hist, l.acts);
}

proof fn lemma_whole_acks(ls: Seq<Life>, fs: Seq<Seq<Act>>, j: int)
    requires
        wholes(ls, fs),
        0 <= j < ls.len(),
    ensures
        acks_in(fs[j]) == acks_in(ls[j].acts),
{
    reveal(wholes);
    assert(strip(fs[j]) == strip(ls[j].acts));
    lemma_acks_strip(fs[j]);
    lemma_acks_strip(ls[j].acts);
}

/// The acts a transmit adds to a life are no packets opened.
#[verifier::opaque]
pub open spec fn unopened(a: Seq<Act>, b: Seq<Act>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Opened)
}

#[verifier::opaque]
pub open spec fn none_opened(w: World, w2: World) -> bool {
    forall|j: int| 0 <= j < w2.ls.len() ==> unopened(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, (#[trigger] w2.ls[j]).acts)
}

proof fn lemma_no_acks(l2: Seq<Act>, n: int, xs: Seq<Act>)
    requires
        0 <= n && n + xs.len() <= l2.len(),
        forall|i: int| n <= i < l2.len() ==> !(#[trigger] l2[i] is Opened),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] == l2[n + i],
    ensures
        acks_in(xs).len() == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(xs.last() == l2[n + xs.len() - 1]);
        lemma_no_acks(l2, n, xs.drop_last());
    }
}

/// The view after a unit, for the slot `c` still open.
#[verifier::spinoff_prover]
proof fn lemma_open_begins(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        heard_ok(new, w2),
        slots_acked(new),
        slots_acked(old),
        forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j]),
        wholes(w.ls, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        u is Transmit ==> unopened(if w2.who[c] < w.ls.len() { w.ls[w2.who[c]].acts } else { Seq::empty() }, w2.ls[w2.who[c]].acts),
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            &&& begins_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, o, b, w2.ls[j].acts.skip(n))
            &&& !w.who.contains_key(c) ==> j >= w.ls.len() && !old.slots.contains_key(c)
        }),
{
    let (j, r) = (w2.who[c], new.slots[c].q.h3s.conn.ld);
    let l2 = w2.ls[j].acts;
    assert(ld_ok(r) && acked_by(r, acks_in(l2)) && 0 <= j < w2.ls.len() && (w.who.contains_key(c) || j >= w.ls.len() && !old.slots.contains_key(c))) by {
        reveal(unit_at);
        reveal(slots_acked);
        assert(new.slots.dom().contains(c));
        lemma_told_last(h, new, w2, c);
        lemma_acks_life(new, w2, c);
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    lemma_unit_grew(h, old, u, new, w, w2, j);
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    let xs = l2.skip(a.len() as int);
    assert(l2 =~= a + xs);
    lemma_acks_cat(a, xs);
    assert(nameds(r.steps) == acks_in(l2).len()) by {
        reveal(acked_by);
    }
    assert(acks_in(l2).take(nameds(r.steps) as int) =~= acks_in(l2));
    if u is Transmit {
        reveal(unopened);
        lemma_no_acks(l2, a.len() as int, xs);
    }
    if w.who.contains_key(c) {
        lemma_begun_before(h, old, u, new, w, w2, c);
        lemma_whole_acks(w.ls, fs, j);
        assert(all_named(h, fs[j])) by {
            assert(fs.len() == w.ls.len()) by {
                reveal(wholes);
            }
        }
        reveal(begins_at);
    } else {
        assert(all_named(h, Seq::empty())) by {
            reveal(all_named);
        }
        assert(r.steps.take(0).len() == 0);
        reveal(begins_at);
    }
}

/// What the recovery had taken before the unit.
proof fn lemma_begun_before(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        slots_acked(old),
        w2.who.contains_key(c),
        w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (o, r) = (old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].q.h3s.conn.ld);
            &&& old.slots.contains_key(c)
            &&& w.who[c] == w2.who[c] && 0 <= w.who[c] < w.ls.len()
            &&& o <= r.steps.len()
            &&& nameds(r.steps.take(o)) == acks_in(w.ls[w.who[c]].acts).len()
        }),
{
    lemma_unit_before(h, old, u, new, w, w2, c);
    let (o, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    assert(r.steps.take(o.steps.len() as int) =~= o.steps && o.steps.len() <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_acks_life(old, w, c);
    reveal(slots_acked);
    reveal(acked_by);
}

/// A connection that a transmit ended: the history of its last open call took the ACK frames it had, and no more.
#[verifier::spinoff_prover]
proof fn lemma_end_begins(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        slots_acked(old),
        forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j]),
        wholes(w.ls, fs),
        fs.len() == w.ls.len(),
        0 <= j < w2.ls.len(),
        ends_here(old, u, new, w2, j),
        u is Transmit ==> unopened(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts),
    ensures
        ({
            let c = leader(w2, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            &&& j < w.ls.len()
            &&& begins_at(h, end_ld(old, u->Transmit_now, new, c), true, o, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    let c = leader(w2, j);
    lemma_ends_shape(h, old, u, new, w, w2, fs, j);
    lemma_unit_grew(h, old, u, new, w, w2, j);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, end_ld(old, u->Transmit_now, new, c));
    let (a, l2) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = l2.skip(a.len() as int);
    assert(l2 =~= a + xs);
    reveal(unopened);
    lemma_no_acks(l2, a.len() as int, xs);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_acks_life(old, w, c);
    lemma_whole_acks(w.ls, fs, j);
    assert(acked_by(e, acks_in(a))) by {
        reveal(slots_acked);
    }
    assert(acks_in(a) + acks_in(xs) =~= acks_in(a));
    assert forall|i: int| e.steps.len() <= i < r.steps.len() implies !((#[trigger] r.steps[i]).act is Named) && !quic::api_spec::ld_named::by_ack(r.steps[i].act) by {
        reveal(quic::api_spec::ld_fits::polls_on);
    }
    quic::api_spec::ld_named::lemma_named_quiet(e, r, acks_in(a));
    assert(nameds(r.steps) == acks_in(a).len()) by {
        reveal(acked_by);
    }
    assert((acks_in(a) + acks_in(xs)).take(nameds(r.steps) as int) =~= acks_in(a));
    assert(r.steps.take(e.steps.len() as int) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(nameds(e.steps) == acks_in(a).len()) by {
        reveal(acked_by);
    }
    reveal(begins_at);
}

/// The acts of a log's first entries bring the first of its ACK frames.
proof fn lemma_acks_take(b: Seq<TlsCall>, k: int)
    requires
        0 <= k <= b.len(),
    ensures
        acks_got(b.take(k)).is_prefix_of(acks_got(b)),
    decreases b.len(),
{
    let x = acks_got(b.take(k));
    if k == b.len() {
        assert(b.take(k) =~= b);
        assert(x.take(x.len() as int) =~= x);
    } else {
        let c = b.drop_last();
        assert(c.take(k) =~= b.take(k));
        lemma_acks_take(c, k);
        assert(acks_got(b).take(x.len() as int) =~= acks_got(c).take(x.len() as int));
    }
}

/// A datagram that ends a connection only adds to its log.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_logged(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        ending_unit(old, new, c),
        new.slots.contains_key(c),
    ensures
        log_ext(old.slots[c].q.log, new.slots[c].q.log),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let p = old.slots[c].q;
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(new.slots[c] != old.slots[c] ==> {
        ||| delivered(old, c, d, from, now, rnd, new)
        ||| exists|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, d.subrange(d.len() - 16, d.len() as int), now, new.slots[c].q, ev)
    }) by {
        match shell_route(old, d, from) {
            SpecRoute::NewInitial => {
                assert(initial_ok(old, d, from, now, rnd, new));
            },
            _ => {},
        }
    }
    let q = new.slots[c].q;
    if delivered(old, c, d, from, now, rnd, new) {
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
        lemma_receive_cut(p, d, path, now, rnd, q, ev);
    } else {
        let tail = d.subrange(d.len() - 16, d.len() as int);
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
        assert(q.log == p.log) by {
            reveal(qs_reset_step);
        }
        reveal(log_ext);
    }
}

/// A connection that a datagram ended: the history before the ending packet took the ACK frames of the entries in front of it.
#[verifier::spinoff_prover]
proof fn lemma_cut_begins(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        heard_ok(new, w2),
        slots_acked(old),
        forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j]),
        wholes(w.ls, fs),
        fs.len() == w.ls.len(),
        0 <= j < w2.ls.len(),
        cuts_here(old, u, new, w2, j),
    ensures
        ({
            let c = leader(w2, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            &&& j < w.ls.len()
            &&& begins_at(h, cut_ld(old, u->Datagram_now, new, c), false, o, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    let c = leader(w2, j);
    lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    lemma_unit_grew(h, old, u, new, w, w2, j);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let now = u->Datagram_now;
    let t = quic::api_spec::ld_run::clamped(now, p.h3s.conn.now);
    let (e, z) = (p.h3s.conn.ld, cut_ld(old, now, new, c));
    let (a, l2) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = l2.skip(a.len() as int);
    assert(l2 =~= a + xs);
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_acks_life(old, w, c);
    lemma_acks_life(new, w2, c);
    lemma_acks_cat(a, xs);
    lemma_whole_acks(w.ls, fs, j);
    lemma_ending_logged(old, u, new, c);
    assert(cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
    let n = p.log.len() as int;
    assert(cut_at(e, q.h3s.conn.ld, q.log, p.log.len(), t, k, z));
    assert(q.log.take(k).take(n) =~= p.log) by {
        reveal(log_ext);
    }
    assert(acked_by(e, acks_got(p.log))) by {
        reveal(slots_acked);
    }
    quictls::qsg::acked::lemma_log_acks(e, z, q.log.take(k), p.log.len(), t);
    lemma_acks_take(q.log, k);
    let ks = acks_in(a) + acks_in(xs);
    assert(nameds(z.steps) == acks_got(q.log.take(k)).len()) by {
        reveal(acked_by);
    }
    assert(ks.take(nameds(z.steps) as int) =~= acks_got(q.log.take(k)));
    assert(z.steps.take(e.steps.len() as int) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(nameds(e.steps) == acks_in(a).len()) by {
        reveal(acked_by);
    }
    assert(all_named(h, fs[j]));
    reveal(begins_at);
}

#[verifier::spinoff_prover]
proof fn lemma_life_named(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        heard_ok(new, w2),
        slots_acked(new),
        slots_acked(old),
        forall|j: int| 0 <= j < fs.len() ==> all_named(h, #[trigger] fs[j]),
        wholes(w.ls, fs),
        fs.len() == w.ls.len(),
        0 <= j < w2.ls.len(),
        u is Transmit ==> unopened(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts),
    ensures
        all_named(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    reveal(whole_next);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    assert(all_named(h, b)) by {
        reveal(all_named);
    }
    lemma_named_put_all(h, b, xs);
    if ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        assert(!(new.slots[c].q.h3s.conn.v_phase_spec() is Open));
        lemma_end_begins(h, old, u, new, w, w2, fs, j);
        lemma_named_woven(h, end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs);
        lemma_ends_shape(h, old, u, new, w, w2, fs, j);
    } else if cuts_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
        lemma_cut_begins(h, old, u, new, w, w2, fs, j);
        lemma_named_woven(h, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs);
    } else if led(w2, j) {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        let q = new.slots[c].q.h3s.conn;
        if q.v_phase_spec() is Open {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            lemma_open_begins(h, old, u, new, w, w2, fs, c);
            lemma_named_woven(h, q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            let a = woven(q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            crate::pathed::lemma_pathed_named(h, new.hist, a, b.len() as int, crate::pathed::road(old, c), crate::pathed::road(new, c));
            lemma_strayed_named(h, old, u, new, c, pathed(new.hist, a, b.len() as int, crate::pathed::road(old, c), crate::pathed::road(new, c)));
        }
    }
}

/// The lives at view `k` heard what their connections did.
proof fn lemma_view_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_at(run[k], drawn_to(run, units, k), led_of(run, units, k)),
        heard_ok(run[k], led_of(run, units, k).0),
{
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
}

/// The unit at `i`, if a transmit, opens nothing.
#[verifier::spinoff_prover]
proof fn lemma_unit_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        units[i] is Transmit ==> none_opened(led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    let r = led_of(run, units, i);
    lemma_view_heard(h, cfg, run, units, i);
    lemma_lives_head(run[i], drawn_to(run, units, i), r);
    lemma_run_unit(h, cfg, run, units, i);
    let v2 = lemma_told_unit(run[i], units[i], run[i + 1], r.0);
    let w2 = led_of(run, units, i + 1).0;
    assert(w2.ls.len() == v2.ls.len() && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == v2.ls[j].acts) by {
        reveal(led_next);
    }
    if let Unit::Transmit { slot, now } = units[i] {
        assert forall|j: int| 0 <= j < w2.ls.len() implies unopened(if j < r.0.ls.len() { r.0.ls[j].acts } else { Seq::empty() },
            (#[trigger] w2.ls[j]).acts) by {
            lemma_tx_unopened(run[i], slot, now, run[i + 1], r.0, v2, j);
        }
        reveal(none_opened);
    }
}

/// A transmit's acts.
proof fn lemma_tx_unopened(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, w2: World, j: int)
    requires
        acts_sent(old, slot, now, new, w, w2),
        0 <= j < w2.ls.len(),
    ensures
        unopened(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts),
{
    let n = old.hist.len() as int;
    let xs = sent_acts(n, old.slots[slot].q, new.slots[slot].q, new.hist.len() - n, unit_gens(old, slot, now, new));
    reveal(unopened);
    reveal(acts_sent);
    if j == w.who[slot] && 0 <= j < w.ls.len() {
        assert(w2.ls[j].acts =~= w.ls[j].acts + xs);
    }
}

proof fn lemma_slots_acked(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        slots_acked(old),
    ensures
        slots_acked(new),
{
    reveal(slots_acked);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies acks_told(new.slots[c].q) by {
        if old.slots.contains_key(c) {
            lemma_slot_acked(old, u, new, c);
        } else {
            lemma_born_acked(old, u, new, c);
        }
    }
}

/// No slot yet, and no life.
proof fn lemma_none_yet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        named_at(h, run[0], whole_of(run, units, 0)),
{
    assert(first_view(run[0]));
    reveal(named_at);
    reveal(slots_acked);
}

/// The whole lives at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_named_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        named_at(h, run[k], whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        lemma_none_yet(h, cfg, run, units);
    } else {
        let i = k - 1;
        lemma_named_upto(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_view_heard(h, cfg, run, units, i);
        lemma_view_heard(h, cfg, run, units, k);
        lemma_unit_heard(h, cfg, run, units, i);
        lemma_unit_named(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
    }
}

proof fn lemma_unit_named(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        heard_ok(new, w2),
        named_at(h, old, fs),
        wholes(w.ls, fs),
        u is Transmit ==> none_opened(w, w2),
    ensures
        named_at(h, new, whole_next(old, u, new, w, w2, fs)),
{
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(gs.len() == w2.ls.len() && fs.len() == w.ls.len()) by {
        reveal(whole_next);
        reveal(wholes);
    }
    reveal(named_at);
    assert(slots_acked(new)) by {
        reveal(unit_at);
        lemma_slots_acked(old, u, new);
    }
    assert forall|j: int| 0 <= j < gs.len() implies all_named(h, #[trigger] gs[j]) by {
        reveal(none_opened);
        lemma_life_named(h, old, u, new, w, w2, fs, j);
    }
}

/// What step `t` of recovery acknowledged at view `k`, an ACK frame received names.
#[verifier::spinoff_prover]
pub proof fn lemma_step_got(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, t: int, y: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= t < run[k].slots[c].q.h3s.conn.ld.steps.len(),
        run[k].slots[c].q.h3s.conn.ld.steps[t].act matches LdAct::Acked { i, j, .. } && i <= y < j,
    ensures
        ({
            let r = run[k].slots[c].q.h3s.conn.ld;
            let kk = r.steps[t].act->Acked_k;
            ack_got(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], kk, r.at(t).fl[sp(kk)][y].pn)
        }),
{
    hide(server_ok_run);
    let (s, w, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    let (j, r) = (w.who[c], s.slots[c].q.h3s.conn.ld);
    lemma_view_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_named_upto(h, cfg, run, units, k);
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    let a = w.ls[j].acts;
    assert(ld_ok(r) && acked_by(r, acks_in(a)) && 0 <= j < w.ls.len()) by {
        reveal(named_at);
        reveal(slots_acked);
        lemma_told_last(h, s, w, c);
        lemma_acks_life(s, w, c);
    }
    lemma_whole_acks(w.ls, fs, j);
    if let LdAct::Acked { k: kk, lo, hi, i, j: j2 } = r.steps[t].act {
        quic::api_spec::ld_thm::lemma_at(r, t);
        let pn = r.at(t).fl[sp(kk)][y].pn;
        assert(lo <= pn <= hi);
        let x = lemma_named_at(r, acks_in(a), t, pn);
        lemma_acks_got(h, fs[j], x, pn);
    }
}

} // verus!
