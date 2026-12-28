//! What a datagram may add to a path (RFC 9002 §7; master clause B7): of a life whose client stays at one address, each datagram with a packet
//! in flight fits in the congestion window as the acts before it leave it, no lost packet kept from the controller, unless it is the probe of a PTO.
//! Here, of the datagrams of one unit (`lemma_fits_act`).
#![allow(unused_imports)]
use vstd::prelude::*;
use quic::api_spec::p4d::{integ_limit, ku_close_at};

use crate::burst_run::{lemma_spent_weave, spent_by};
use crate::decided::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_end::lemma_put_all_sent;
#[cfg(verus_keep_ghost)]
use crate::judged_run::lemma_flights_strip;
use crate::home_run::lemma_slot_zero;
use crate::home_full::*;
use crate::home_load::lemma_acts_load;
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{lost_pending, sp, BURST};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fired::{cut, lemma_cut};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{lemma_waiting_in, waiting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::{lemma_sent_rec, rec_bytes, sent_bytes};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_out::owing;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{act_sent, ld_ok, makes_room, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, in_flight, on_path, path_alone};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// The clause, of one datagram
// =====================================================================================================================

/// No packet declared lost is kept from the controller.
pub open spec fn none_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() && is_lost(a, (#[trigger] pkts(h, a)[i]).k, pkts(h, a)[i].pn) ==> !uncounted(h, cfg, l, a, pkts(h, a)[i])
}

/// The packets `ps` have one in flight.
pub open spec fn weighs_any(h: Seq<Ev>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i])).counts
}

/// One of the packets `ps` does no more than validate a path. Such a one goes even when our table of packets sent has room for no data
/// (RFC 9000 §8.2.2), which is where a poll makes room for probes.
pub open spec fn asks_path(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && path_probe((#[trigger] ps[i]).frames)
}

/// One of the packets `ps` may take of the records kept for probes (`quic::api::recovery::cc_gated`): it does no more than validate a path,
/// or it brings HANDSHAKE_DONE (RFC 9001 §4.1.2: it MUST go as soon as the handshake is complete).
pub open spec fn takes_reserve(ps: Seq<SpecOutPacket>) -> bool {
    asks_path(ps) || exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(quic::frame::SpecFrame::HandshakeDone)
}

/// The life sends nothing but CONNECTION_CLOSE at a later time than the event `h[at]`'s.
pub open spec fn no_later_send(h: Seq<Ev>, l: Life, at: int) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at: b, ps, .. } ==> (at < b && ev_now(h[b as int]) != ev_now(h[at])
        ==> only_closes(ps)))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST initiate a key update
//# before sending more protected packets than the confidentiality limit
//# for the selected AEAD permits.
/// The life `l` came near a limit that ends a connection while it sends: some space has sent as many packets as a key update is begun at, or more
/// packets came for it than may fail to open.
pub open spec fn ran_out(h: Seq<Ev>, l: Life) -> bool {
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, l.acts), k) >= ku_close_at()
    ||| packets_for(h, l, h.len()) > integ_limit()
}

/// The packets `ps` of the datagram `h[at]`, sent after the acts `a`, fit in the window to `x` and in the burst limit (RFC 9002 §7.7), or are
/// the probe of a PTO. Not said of the window: a datagram that `takes_reserve` at the last time its life sends,
/// if that life `ran_out` (carryover mm-path-window).
pub open spec fn fits_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    ||| (none_kept(h, cfg, l, a) && flight_bytes(h, cfg, l, a, x) + ps_flight(ps) <= cc(h, a, x).cwnd || takes_reserve(ps) && no_later_send(h, l, at) && ran_out(h, l))
        && burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST
    ||| probes(h, a) > 0 && can_probe(ps)
}

#[verifier::opaque]
pub open spec fn act_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> (weighs_any(h, at as int, ps) ==> fits_in(h, cfg, l, x, a, at as int, ps)) && crate::hushed::hushed(h, a, ps)
}

// =====================================================================================================================
// The steps of a poll, as acts
// =====================================================================================================================

/// Neither a datagram nor a PTO.
pub open spec fn no_probing(y: Act) -> bool {
    !(y is Sent) && !(y is Pto)
}

pub proof fn lemma_persist_plain(v: quic::api_spec::conn_api::SpecRecovery, b: quic::api_spec::conn_api::SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|i: int| 0 <= i < persist_acts(v, b, mad, addrs, n).len() ==> (#[trigger] persist_acts(v, b, mad, addrs, n)[i]) is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persist_plain(v, b, mad, addrs, n - 1);
    }
}

/// The steps of polls are no datagram and no PTO, and those that make no room are no act.
#[verifier::spinoff_prover]
proof fn lemma_poll_acts(r: LdRun, addrs: Map<PathId, Addr>, p: int, i: int, j: int)
    requires
        polls_on(r, p),
        0 <= p <= i <= j <= r.steps.len(),
    ensures
        forall|v: int| 0 <= v < run_acts(r, addrs, i, j).len() ==> no_probing(#[trigger] run_acts(r, addrs, i, j)[v]),
        (forall|v: int| i <= v < j ==> !makes_room((#[trigger] r.steps[v]).act)) ==> run_acts(r, addrs, i, j) == Seq::<Act>::empty(),
    decreases j - i,
{
    if i < j {
        lemma_poll_acts(r, addrs, p, i, j - 1);
        let (a, act, b) = (r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to);
        assert(poll_act(act)) by {
            reveal(polls_on);
        }
        let ys = step_acts(a, act, b, addrs);
        let zs = run_acts(r, addrs, i, j - 1);
        assert(run_acts(r, addrs, i, j) == zs + ys);
        if let LdAct::Pump { mad, .. } = act {
            if a.v.backlog.len() > 0 {
                lemma_persist_plain(b.v, a.v.backlog[0], mad, addrs, a.v.backlog[0].records.len() as int);
            }
        }
        assert forall|v: int| 0 <= v < ys.len() implies no_probing(#[trigger] ys[v]) by {}
        if !makes_room(act) {
            assert(ys =~= Seq::<Act>::empty());
            if forall|v: int| i <= v < j ==> !makes_room((#[trigger] r.steps[v]).act) {
                assert(zs + ys =~= Seq::<Act>::empty());
            }
        }
    }
}

pub proof fn lemma_probes_on(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|v: int| 0 <= v < ys.len() ==> no_probing(#[trigger] ys[v]),
    ensures
        probes(h, a + ys) == probes(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        lemma_probes_on(h, a, ys.drop_last());
        assert((a + ys).drop_last() =~= a + ys.drop_last());
        assert((a + ys).last() == ys[ys.len() - 1]);
    }
}

/// Where the steps so far are no acts, a transmit's acts are its datagrams.
pub proof fn lemma_weave_puts(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        polls_on(r, o),
        0 <= n <= xs.len(),
        forall|v: int| o <= v < stop(r, true, o, xs, n) ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        weave(r, m, true, o, b, xs, n) == put_all(b, xs.take(n)),
    decreases n,
{
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    let j = stop(r, true, o, xs, n);
    if n == 0 {
        lemma_poll_acts(r, m, o, o, j);
        assert(b + Seq::<Act>::empty() =~= b);
    } else {
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        lemma_weave_puts(h, r, m, o, b, xs, n - 1);
        let i = stop(r, true, o, xs, n - 1);
        lemma_poll_acts(r, m, o, i, j);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        let d = put(put_all(b, xs.take(n - 1)), xs[n - 1]);
        assert(d + Seq::<Act>::empty() =~= d);
    }
}

// =====================================================================================================================
// A datagram and its steps
// =====================================================================================================================

/// Packet `e` in flight of datagram `n` is what the step at its mark sent.
pub proof fn lemma_mark_flown(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, e: int) -> (v: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        0 <= n < xs.len(),
        xs[n] matches Act::Sent { ps, .. } && 0 <= e < flying(ps).len(),
    ensures
        v == nth_mark(r.steps, true, o, (marks_in(xs, true, n) + e) as nat),
        stop(r, true, o, xs, n) <= v < stop(r, true, o, xs, n + 1) <= r.steps.len(),
        n_sent(r, v) == flights(h, b).len() + flights(h, xs.take(n)).len() + e,
        r.steps[v].act matches LdAct::Sent { k, r: x, .. } && carries((k, x), flying(xs[n]->Sent_ps)[e], x.path, x.time),
{
    let ps = xs[n]->Sent_ps;
    let at = xs[n]->Sent_at;
    let (c, d) = (marks_in(xs, true, n), marks_in(xs, true, n + 1));
    let g = (c + e) as nat;
    let v = nth_mark(r.steps, true, o, g);
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_starts_flights(h, r, true, o, b, xs, m, n + 1);
    lemma_flights_marks(h, xs, n);
    lemma_flights_marks(h, xs, n + 1);
    lemma_far(h, r, true, o, b, xs, m, n + 1);
    assert(d == c + flying(ps).len());
    let fb = flights(h, b);
    assert(n_sent(r, o) == fb.len()) by {
        reveal(even);
    }
    lemma_nth_mono(r.steps, true, o, c, g);
    lemma_nth_mono(r.steps, true, o, g, d);
    if v == r.steps.len() {
        lemma_nth_few(r.steps, o, g);
        assert(false);
    }
    lemma_nth_exact(r.steps, o, g);
    if stop(r, true, o, xs, n + 1) < r.steps.len() {
        lemma_nth_exact(r.steps, o, d);
    }
    let q = n_sent(r, v);
    lemma_sents_take(r.steps, v);
    lemma_sents_grow(r.steps, v + 1, r.steps.len() as int);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    let one = act_sent(r.steps[v].act);
    assert(sents(r.steps.take(v + 1))[q] == one[0]);
    assert(sents(r.steps)[q] == one[0]);
    let fs = fb + flights(h, xs);
    assert(recorded(sents(r.steps)[q], fs[q], m)) by {
        reveal(tied);
    }
    let ys = flights(h, seq![xs[n]]);
    assert(ys == flown(h[at as int], ps)) by {
        let s1 = seq![xs[n]];
        assert(s1.drop_last() =~= Seq::<Act>::empty());
        reveal_with_fuel(flights, 2);
        assert(ys =~= flown(h[at as int], ps));
    }
    assert(fs[q] == flights(h, xs)[flights(h, xs.take(n)).len() + e]);
    assert(flights(h, xs.take(n + 1))[flights(h, xs.take(n)).len() + e] == ys[e]);
    assert(fs[q].p == flying(ps)[e]);
    v
}

/// With no mark that high, fewer were sent.
proof fn lemma_nth_few(s: Seq<quic::api_spec::ld_run::LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
        nth_mark(s, true, i, c) >= s.len(),
    ensures
        sents(s.take(s.len() as int)).len() <= sents(s.take(i)).len() + c,
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_sents_take(s, i);
        if !marks(s[i].act, true) {
            lemma_nth_few(s, i + 1, c);
        } else if c > 0 {
            lemma_nth_few(s, i + 1, (c - 1) as nat);
        }
    }
}

/// A step that sent, among those of datagram `n`, sent a packet of it.
proof fn lemma_step_flown(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, v: int) -> (e: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        0 <= n < xs.len(),
        xs[n] is Sent,
        stop(r, true, o, xs, n) <= v < stop(r, true, o, xs, n + 1),
        v < r.steps.len(),
        r.steps[v].act is Sent,
    ensures
        0 <= e < flying(xs[n]->Sent_ps).len(),
        v == nth_mark(r.steps, true, o, (marks_in(xs, true, n) + e) as nat),
{
    let ps = xs[n]->Sent_ps;
    let c = marks_in(xs, true, n);
    let k = flying(ps).len();
    lemma_far(h, r, true, o, b, xs, m, n);
    let e = lemma_nth_of(r.steps, o, v);
    assert(marks_in(xs, true, n + 1) == c + k);
    if e < c {
        lemma_nth_strict(r.steps, o, e as nat, c);
    } else if e >= c + k {
        lemma_nth_mono(r.steps, true, o, (c + k) as nat, e as nat);
    }
    e - c
}

/// Every step that sent is some mark.
proof fn lemma_nth_of(s: Seq<quic::api_spec::ld_run::LdStep>, i: int, v: int) -> (c: int)
    requires
        0 <= i <= v < s.len(),
        s[v].act is Sent,
    ensures
        c >= 0,
        nth_mark(s, true, i, c as nat) == v,
    decreases v - i,
{
    if i == v {
        0
    } else if marks(s[i].act, true) {
        lemma_nth_of(s, i + 1, v) + 1
    } else {
        lemma_nth_of(s, i + 1, v)
    }
}

proof fn lemma_nth_strict(s: Seq<quic::api_spec::ld_run::LdStep>, i: int, c: nat, d: nat)
    requires
        0 <= i <= s.len(),
        c < d,
        nth_mark(s, true, i, c) < s.len(),
    ensures
        nth_mark(s, true, i, c) < nth_mark(s, true, i, d),
    decreases s.len() - i,
{
    if i < s.len() {
        if !marks(s[i].act, true) {
            lemma_nth_strict(s, i + 1, c, d);
        } else if c > 0 {
            lemma_nth_strict(s, i + 1, (c - 1) as nat, (d - 1) as nat);
        } else {
            lemma_nth_mono(s, true, i + 1, 0, (d - 1) as nat);
        }
    }
}

/// A datagram that can be a probe pays for one, and one that has a probe can be one.
#[verifier::spinoff_prover]
proof fn lemma_pays(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        0 <= n < xs.len(),
        xs[n] is Sent,
    ensures
        can_probe(xs[n]->Sent_ps) == exists|v: int| stop(r, true, o, xs, n) <= v < stop(r, true, o, xs, n + 1) && data_act((#[trigger] r.steps[v]).act),
{
    let ps = xs[n]->Sent_ps;
    let (p, q) = (stop(r, true, o, xs, n), stop(r, true, o, xs, n + 1));
    lemma_far(h, r, true, o, b, xs, m, n + 1);
    if can_probe(ps) {
        let i = choose|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames) && !path_probe(ps[i].frames);
        assert(elic(ps[i]));
        let e = lemma_flying_at(ps, i);
        let v = lemma_mark_flown(h, r, o, b, xs, m, n, e);
        lemma_probe_is(ps[i]);
        assert(data_act(r.steps[v].act));
    }
    if exists|v: int| p <= v < q && data_act((#[trigger] r.steps[v]).act) {
        let v = choose|v: int| p <= v < q && data_act((#[trigger] r.steps[v]).act);
        lemma_far(h, r, true, o, b, xs, m, n);
        let e = lemma_step_flown(h, r, o, b, xs, m, n, v);
        let v2 = lemma_mark_flown(h, r, o, b, xs, m, n, e);
        let i = lemma_flying_from(ps, e);
        assert(eliciting(ps[i].frames));
        lemma_probe_is(ps[i]);
    }
}

// =====================================================================================================================
// The probes owed
// =====================================================================================================================

/// The acts `a` let as many probes go as recovery's state `s` has spaces that owe one.
pub open spec fn owed_by(h: Seq<Ev>, a: Seq<Act>, s: LdState) -> bool {
    owing(s.v) <= probes(h, a)
}

proof fn lemma_owed_put(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, a: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n < xs.len(),
        xs[n] is Sent,
        owed_by(h, a, r.at(stop(r, true, o, xs, n))),
    ensures
        owed_by(h, put(a, xs[n]), r.at(stop(r, true, o, xs, n + 1))),
{
    let (p, q) = (stop(r, true, o, xs, n), stop(r, true, o, xs, n + 1));
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n + 1);
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_pays(h, r, o, b, xs, m, n);
    lemma_no_pto(r, o, p, q);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_owing_on(r, p, q);
    assert(put(a, xs[n]).drop_last() =~= a);
}

proof fn lemma_no_pto(r: LdRun, o: int, p: int, q: int)
    requires
        polls_on(r, o),
        0 <= o <= p <= q <= r.steps.len(),
    ensures
        forall|v: int| p <= v < q ==> !((#[trigger] r.steps[v]).act is Pto),
{
    reveal(polls_on);
}

/// ... along a transmit's datagrams, with recovery's acts at their places or without.
pub proof fn lemma_owed_weave(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        owed_by(h, b, r.at(o)),
    ensures
        owed_by(h, weave(r, m, true, o, b, xs, n), r.at(stop(r, true, o, xs, n))),
        owed_by(h, put_all(b, xs.take(n)), r.at(stop(r, true, o, xs, n))),
    decreases n,
{
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    let j = stop(r, true, o, xs, n);
    if n == 0 {
        lemma_no_pto(r, o, o, j);
        assert(ld_ok(r)) by {
            reveal(starts_at);
        }
        lemma_owing_on(r, o, j);
        lemma_poll_acts(r, m, o, o, j);
        lemma_probes_on(h, b, run_acts(r, m, o, j));
    } else {
        lemma_owed_weave(h, r, o, b, xs, m, n - 1);
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        let i = stop(r, true, o, xs, n - 1);
        let a = weave(r, m, true, o, b, xs, n - 1);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_owed_put(h, r, o, b, xs, m, n - 1, a);
        lemma_owed_put(h, r, o, b, xs, m, n - 1, put_all(b, xs.take(n - 1)));
        lemma_poll_acts(r, m, o, i, j);
        lemma_probes_on(h, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

/// ... and after the last.
pub proof fn lemma_owed_woven(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        owed_by(h, b, r.at(o)),
    ensures
        owed_by(h, woven(r, m, true, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    let (i, k) = (stop(r, true, o, xs, n), r.steps.len() as int);
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_owed_weave(h, r, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_no_pto(r, o, i, k);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_owing_on(r, i, k);
    lemma_poll_acts(r, m, o, i, k);
    lemma_probes_on(h, weave(r, m, true, o, b, xs, n), run_acts(r, m, i, k));
}

// =====================================================================================================================
// The window
// =====================================================================================================================

/// While no lost packet waits for the controller, the acts keep none from it.
#[verifier::spinoff_prover]
pub proof fn lemma_none_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int)
    requires
        agrees(a, r, i),
        all_judged(h, a),
        !lost_pending(r.at(i).v),
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(r.at(i), k),
    ensures
        none_kept(h, cfg, l, a),
{
    hide(discarded);
    let s = r.at(i);
    let w = waiting(s.v.backlog);
    assert forall|j: int| 0 <= j < pkts(h, a).len() && is_lost(a, (#[trigger] pkts(h, a)[j]).k, pkts(h, a)[j].pn) implies !uncounted(h, cfg, l, a, pkts(
        h,
        a,
    )[j]) by {
        let (k, pn) = (pkts(h, a)[j].k, pkts(h, a)[j].pn);
        if uncounted(h, cfg, l, a, pkts(h, a)[j]) {
            assert(discarded(h, cfg, l, a, k) == given_up(s, k));
            let y = choose|y: int| 0 <= y < a.len() && ((#[trigger] a[y]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(decided(a, k, pn));
            assert(in_queue(s, k, pn)) by {
                reveal(agrees);
            }
            let n = choose|n: int| 0 <= n < w.len() && (#[trigger] w[n]).space == sp(k) && w[n].r.pn == pn && live(s.v, w[n]);
            assert(waits(a, w[n])) by {
                reveal(agrees);
            }
            lemma_waiting_in(s.v.backlog, n);
            assert(is_acked(a, k, pn));
            let z = choose|z: int| 0 <= z < a.len() && ((#[trigger] a[z]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            reveal(all_judged);
            assert(judged(h, a.take(y), a[y]) && judged(h, a.take(z), a[z]));
            if y < z {
                assert(a.take(z)[y] == a[y]);
                assert(decided(a.take(z), k, pn));
            } else {
                assert(a.take(y)[z] == a[z]);
                assert(decided(a.take(y), k, pn));
            }
        }
    }
}

/// What the history was at step `i` it is in the run cut there.
proof fn lemma_agrees_cut(a: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        agrees(a, r, i),
        0 <= i <= r.steps.len(),
    ensures
        agrees(a, cut(r, i), i),
{
    let c = cut(r, i);
    assert(c.steps.take(i) =~= r.steps.take(i));
    assert(c.at(i) == r.at(i));
    assert forall|k: PacketKind, pn: u64| #[trigger] sent_in(c, i, k, pn) implies sent_in(r, i, k, pn) by {}
    assert forall|k: PacketKind, pn: u64| #[trigger] quic::api_spec::ld_thm::spent(r, i, k, pn) implies quic::api_spec::ld_thm::spent(c, i, k, pn) by {}
    reveal(agrees);
}

proof fn lemma_tied_take(xs: Seq<(PacketKind, quic::api_spec::conn_api::SpecRecord)>, fs: Seq<Flown>, m: Map<PathId, Addr>, q: int)
    requires
        tied(xs, fs, m),
        0 <= q <= xs.len(),
    ensures
        tied(xs.take(q), fs.take(q), m),
{
    reveal(tied);
    assert forall|i: int| 0 <= i < q implies recorded(#[trigger] xs.take(q)[i], fs.take(q)[i], m) by {
        assert(recorded(xs[i], fs[i], m));
    }
}

/// The flights of one datagram.
proof fn lemma_one_flown(h: Seq<Ev>, y: Act)
    requires
        y is Sent,
    ensures
        flights(h, seq![y]) == flown(h[y->Sent_at as int], y->Sent_ps),
        flights(h, seq![y]).len() == flying(y->Sent_ps).len(),
{
    let s1 = seq![y];
    assert(s1.drop_last() =~= Seq::<Act>::empty());
    reveal_with_fuel(flights, 2);
    assert(flights(h, s1) =~= flown(h[y->Sent_at as int], y->Sent_ps));
}

/// The packets that datagram `n` sent, by recovery's steps up to the last of them, `u`.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_flight(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int) -> (u: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        0 <= n < xs.len(),
        xs[n] matches Act::Sent { ps, .. } && flying(ps).len() > 0,
    ensures
        stop(r, true, o, xs, n) <= u < stop(r, true, o, xs, n + 1) <= r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
        ps_flight(xs[n]->Sent_ps) == sent_bytes(r, stop(r, true, o, xs, n), u + 1),
        !takes_reserve(xs[n]->Sent_ps) ==> records_act(r.steps[u].act),
        n_sent(r, stop(r, true, o, xs, n)) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        r.steps[stop(r, true, o, xs, n)].act is Sent,
        n_sent(r, u) == flights(h, b).len() + flights(h, xs.take(n)).len() + flying(xs[n]->Sent_ps).len() - 1,
{
    let ps = xs[n]->Sent_ps;
    let at = xs[n]->Sent_at;
    let k = flying(ps).len() as int;
    let p = stop(r, true, o, xs, n);
    let u = lemma_mark_flown(h, r, o, b, xs, m, n, k - 1);
    let v = lemma_mark_flown(h, r, o, b, xs, m, n, 0);
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_starts_flights(h, r, true, o, b, xs, m, n + 1);
    lemma_flights_marks(h, xs, n);
    let g = flights(h, b) + flights(h, xs.take(n));
    let ys = flights(h, seq![xs[n]]);
    let fs = flights(h, b) + flights(h, xs);
    lemma_one_flown(h, xs[n]);
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(v == p && 0 <= p);
    let q = g.len() as int;
    lemma_sents_take(r.steps, u);
    let (s1, s2) = (sents(r.steps.take(p)), sents(r.steps.take(u + 1)));
    let all = sents(r.steps);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    lemma_sents_grow(r.steps, p, r.steps.len() as int);
    lemma_sents_grow(r.steps, u + 1, r.steps.len() as int);
    assert(s1.len() == q && s2.len() == q + k);
    assert(g + ys =~= flights(h, b) + flights(h, xs.take(n + 1)));
    assert(all.take(q) == s1 && all.take(q + k) == s2);
    assert(fs.take(q) =~= g && fs.take(q + k) =~= g + ys);
    lemma_tied_take(all, fs, m, q);
    lemma_tied_take(all, fs, m, q + k);
    lemma_tied_len(s1, g, m);
    lemma_tied_len(s2, g + ys, m);
    lemma_len_cat(g, ys);
    lemma_sent_rec(r, p, u + 1);
    assert forall|e: int| 0 <= e < flying(ps).len() implies elic(#[trigger] flying(ps)[e]) by {
        let w = lemma_mark_flown(h, r, o, b, xs, m, n, e);
    }
    lemma_ps_len(h[at as int], ps);
    assert(quic::datagram::out_packet_len(flying(ps)[k - 1]) > 0);
    if !takes_reserve(ps) {
        let i = lemma_flying_from(ps, k - 1);
        lemma_probe_is(ps[i]);
        quic::rec_frames::lemma_descs_done(ps[i].frames);
    }
    u
}

/// What a client that stayed at `x` leaves of the acts `f`.
pub open spec fn homely_acts(h: Seq<Ev>, f: Seq<Act>, x: Addr) -> bool {
    homebody(h, f, x) && apart_all(pkts(h, f))
}

/// What a transmit unit of a life that stayed at `x` begins with: the acts `b` stand as the history `r` at its step `o`.
#[verifier::opaque]
pub open spec fn sends_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr) -> bool {
    &&& starts_at(h, r, true, o, b, xs, m)
    &&& even(h, r, o, b)
    &&& polls_on(r, o)
    &&& windowed(h, b, r.at(o), x)
    &&& forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent
    &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
    &&& homed(r, 0) && unreset(r)
    &&& one_addr(m, 0, x) && slot_addr(m, 0) == x
    &&& owed_by(h, b, r.at(o))
    &&& spent_by(h, cfg, l, b, r.at(o))
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) == given_up(r.at(o), k)
    &&& crate::home_lasting::linked(b, r, o)
    &&& quic::api_spec::ld_caught::all_low(r)
    &&& crate::rooms::rooms_between(h, r, o, b, xs)
}

/// One datagram leaves TLS as it is.
proof fn lemma_sent_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act)
    requires
        e is Sent,
    ensures
        tls(h, cfg, l, a.push(e)) == tls(h, cfg, l, a),
{
    assert(a.push(e).drop_last() =~= a);
}

/// One datagram leaves the keys as they are.
proof fn lemma_sent_key(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, k: PacketKind)
    requires
        e is Sent,
    ensures
        discarded(h, cfg, l, a.push(e), k) == discarded(h, cfg, l, a, k),
        tls(h, cfg, l, a.push(e)) == tls(h, cfg, l, a),
{
    hide(tls);
    lemma_sent_tls(h, cfg, l, a, e);
    let g = a.push(e);
    if k is Initial {
        if discarded(h, cfg, l, g, k) {
            let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(a[i] == g[i]);
        }
        if discarded(h, cfg, l, a, k) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(g[i] == a[i]);
        }
    }
}

/// Datagrams leave the keys as they are.
pub proof fn lemma_sent_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, zs: Seq<Act>, k: PacketKind)
    requires
        forall|i: int| 0 <= i < zs.len() ==> (#[trigger] zs[i]) is Sent,
    ensures
        discarded(h, cfg, l, b + zs, k) == discarded(h, cfg, l, b, k),
        tls(h, cfg, l, b + zs) == tls(h, cfg, l, b),
    decreases zs.len(),
{
    hide(tls);
    hide(discarded);
    if zs.len() == 0 {
        assert(b + zs =~= b);
    } else {
        let ys = zs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]) is Sent by {
            assert(ys[i] == zs[i]);
        }
        lemma_sent_keys(h, cfg, l, b, ys, k);
        let (a, g) = (b + ys, b + zs);
        assert(g =~= a.push(zs[zs.len() - 1]));
        lemma_sent_key(h, cfg, l, a, zs[zs.len() - 1], k);
    }
}

/// Polls give no space up.
pub proof fn lemma_polls_keys(r: LdRun, o: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= j <= r.steps.len(),
    ensures
        given_up(r.at(j), k) == given_up(r.at(o), k),
    decreases j - o,
{
    if o < j {
        lemma_polls_keys(r, o, j - 1, k);
        quic::api_spec::ld_after::lemma_step_at(r, j - 1);
        assert(poll_act(r.steps[j - 1].act)) by {
            reveal(polls_on);
        }
        lemma_poll_keys(r.at(j - 1), r.steps[j - 1].act, r.at(j), k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_poll_keys(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        quic::api_spec::ld_run::ld_step(a, act, b),
        poll_act(act),
    ensures
        given_up(b, k) == given_up(a, k),
{
}

/// Recovery's acts carry no packet.
proof fn lemma_woven_flights(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        flights(h, weave(r, m, true, o, b, xs, n)) == flights(h, b) + flights(h, xs.take(n)),
{
    let f = weave(r, m, true, o, b, xs, n);
    let g = b + xs.take(n);
    lemma_weave_strip(r, m, true, o, b, xs, n);
    lemma_strip_cat(b, xs.take(n));
    lemma_flights_strip(h, f);
    lemma_flights_strip(h, g);
    lemma_flights_cat(h, b, xs.take(n));
}

/// ... and discard no keys.
#[verifier::spinoff_prover]
proof fn lemma_keys_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, k: PacketKind)
    requires
        0 <= n <= xs.len(),
        b.len() > 0 && (b[0] is Opened || b[0] is Refused),
    ensures
        discarded(h, cfg, l, weave(r, m, true, o, b, xs, n), k) == discarded(h, cfg, l, b + xs.take(n), k),
{
    hide(discarded);
    let f = weave(r, m, true, o, b, xs, n);
    let g = b + xs.take(n);
    lemma_weave_strip(r, m, true, o, b, xs, n);
    lemma_strip_cat(b, xs.take(n));
    assert(g[0] == b[0]);
    assert(crate::blind_rest::alike(l, l, f, g) && crate::blind_rest::alike(l, l, g, f));
    if discarded(h, cfg, l, f, k) {
        crate::blind_rest::lemma_discarded(h, cfg, l, l, f, g, k);
    }
    if discarded(h, cfg, l, g, k) {
        crate::blind_rest::lemma_discarded(h, cfg, l, l, g, f, k);
    }
}

/// No record made room between a datagram's first packet and its last: a poll makes room before it sends (`rooms::rooms_between`).
#[verifier::spinoff_prover]
proof fn lemma_no_room(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, p: int, u: int, n: int)
    requires
        crate::rooms::rooms_between(h, r, o, b, xs),
        0 <= o <= p <= u < r.steps.len(),
        0 <= n < xs.len(),
        xs[n] matches Act::Sent { ps, .. } && flying(ps).len() > 0,
        r.steps[p].act is Sent,
        n_sent(r, p) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        n_sent(r, u) == flights(h, b).len() + flights(h, xs.take(n)).len() + flying(xs[n]->Sent_ps).len() - 1,
    ensures
        forall|v: int| p <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act),
{
    reveal(crate::rooms::rooms_between);
    let k = flying(xs[n]->Sent_ps).len();
    lemma_one_flown(h, xs[n]);
    assert(xs.take(n + 1) =~= xs.take(n) + seq![xs[n]]);
    lemma_flights_cat(h, xs.take(n), seq![xs[n]]);
    assert forall|v: int| p <= v <= u implies !makes_room((#[trigger] r.steps[v]).act) by {
        if makes_room(r.steps[v].act) {
            assert(v != p);
            lemma_sents_take(r.steps, p);
            lemma_sents_grow(r.steps, p + 1, v);
            lemma_sents_grow(r.steps, v, u);
            let q = choose|q: int| 0 <= q <= xs.len() && sents(r.steps.take(v)).len() == (#[trigger] flights(h, b + xs.take(q))).len();
            lemma_flights_cat(h, b, xs.take(q));
            if q <= n {
                assert(xs.take(n) =~= xs.take(q) + xs.take(n).skip(q));
                lemma_flights_cat(h, xs.take(q), xs.take(n).skip(q));
            } else {
                assert(xs.take(q) =~= xs.take(n + 1) + xs.take(q).skip(n + 1));
                lemma_flights_cat(h, xs.take(n + 1), xs.take(q).skip(n + 1));
            }
        }
    }
}

/// The bytes in flight as the acts have them, recovery's at their places: what recovery counts where the datagram begins.
#[verifier::spinoff_prover]
proof fn lemma_mid_load(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, n: int, f: Seq<Act>)
    requires
        sends_from(h, cfg, l, r, o, b, xs, m, x),
        0 <= n <= xs.len(),
        n_sent(r, stop(r, true, o, xs, n)) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        f == weave(r, m, true, o, b, xs, n),
        homely_acts(h, f, x),
    ensures
        ({
            let s = r.at(stop(r, true, o, xs, n));
            &&& flight_bytes(h, cfg, l, f, x) == s.v.cc[0].bytes_in_flight
            &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(s, k)
        }),
{
    hide(discarded);
    let p = stop(r, true, o, xs, n);
    let c = cut(r, p);
    reveal(sends_from);
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
    quic::api_spec::ld_run::lemma_grew_refl(cut(r, 0));
    assert(r.grew(cut(r, 0))) by {
        reveal(LdRun::grew);
        assert(r.steps.take(0) =~= cut(r, 0).steps);
    }
    lemma_cut(cut(r, 0), r, p);
    lemma_agrees_cut(f, r, p);
    let zs = xs.take(n);
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
        assert(zs[i] == xs[i]);
    }
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k) by {
        lemma_sent_keys(h, cfg, l, b, zs, k);
            lemma_keys_woven(h, cfg, l, r, m, o, b, xs, n, k);
        lemma_polls_keys(r, o, p, k);
        assert(discarded(h, cfg, l, b, k) == given_up(r.at(o), k));
    }
    lemma_slot_zero();
    lemma_weave_strip(r, m, true, o, b, xs, n);
    assert(b.len() > 0 && f.take(b.len() as int) == b);
    assert(f[0] == b[0]) by {
        assert(f.take(b.len() as int)[0] == b[0]);
    }
    lemma_woven_flights(h, r, m, o, b, xs, n);
    assert(stands(h, f, c, p, m, 0, x)) by {
        assert(unreset(c)) by {
            reveal(unreset);
        }
        assert(c.steps.take(p) =~= c.steps);
        lemma_sents_grow(r.steps, p, r.steps.len() as int);
        assert(r.steps.take(r.steps.len() as int) =~= r.steps);
        assert(tied(sents(c.steps), flights(h, f), m)) by {
            reveal(tied);
            let fs = flights(h, b) + flights(h, xs);
            assert forall|i: int| 0 <= i < sents(c.steps).len() implies recorded(#[trigger] sents(c.steps)[i], flights(h, f)[i], m) by {
                assert(sents(r.steps)[i] == sents(c.steps)[i]);
                assert(fs[i] == flights(h, f)[i]);
            }
        }
        reveal(stands);
    }
    assert(c.at(p) == r.at(p));
    lemma_acts_load(h, cfg, l, f, c, p, m, 0, x);
}

/// A datagram that sent a probe can be one, and some space owed it.
#[verifier::spinoff_prover]
pub proof fn lemma_probe_let(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, u: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n < xs.len(),
        xs[n] is Sent,
        stop(r, true, o, xs, n) <= u < stop(r, true, o, xs, n + 1) <= r.steps.len(),
        !unprobing(r, stop(r, true, o, xs, n), u + 1),
    ensures
        owing(r.at(stop(r, true, o, xs, n)).v) > 0,
        can_probe(xs[n]->Sent_ps),
{
    let (p, q) = (stop(r, true, o, xs, n), stop(r, true, o, xs, n + 1));
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let v = choose|v: int| p <= v < u + 1 && ((#[trigger] r.steps[v]).act matches LdAct::Sent { probe, .. } && probe);
    assert(p <= v < u + 1 && (r.steps[v].act matches LdAct::Sent { probe, .. } && probe)) by {
        reveal(unprobing);
    }
    lemma_no_pto(r, o, p, q);
    lemma_probe_paid(r, p, v);
    assert(data_act(r.steps[v].act));
    lemma_pays(h, r, o, b, xs, m, n);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
pub proof fn lemma_fits_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, n: int, f: Seq<Act>)
    requires
        sends_from(h, cfg, l, r, o, b, xs, m, x),
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n) && (takes_reserve(xs[n]->Sent_ps) ==> no_later_send(h, l, xs[n]->Sent_at as int) && ran_out(h, l)),
        homely_acts(h, f, x),
    ensures
        act_fits(h, cfg, l, x, f, xs[n]),
{
    hide(discarded);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    let (p, q) = (stop(r, true, o, xs, n), stop(r, true, o, xs, n + 1));
    reveal(act_fits);
    assert(crate::hushed::hushed(h, f, ps)) by {
        reveal(sends_from);
        crate::hushed::lemma_hushed_act(h, r, o, b, xs, m, n, f);
    }
    if weighs_any(h, at as int, ps) {
        assert(starts_at(h, r, true, o, b, xs, m) && even(h, r, o, b) && polls_on(r, o) && owed_by(h, b, r.at(o)) && spent_by(h, cfg, l, b, r.at(o)) && homed(r, 0) && unreset(r)
            && one_addr(m, 0, x) && slot_addr(m, 0) == x && windowed(h, b, r.at(o), x) && forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent) by {
            reveal(sends_from);
        }
        assert(ld_ok(r) && 0 <= o) by {
            reveal(starts_at);
        }
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
        lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
        let e = lemma_flying_at(ps, i);
        let u = lemma_sent_flight(h, r, o, b, xs, m, n);
        lemma_owed_weave(h, r, o, b, xs, m, n);
        let zs = xs.take(n);
        assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
            assert(zs[i] == xs[i]);
        }
        lemma_put_all_sent(b, zs);
        lemma_far(h, r, true, o, b, xs, m, n);
        assert(owing(r.at(p).v) <= probes(h, f));
        if unprobing(r, p, u + 1) {
            lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n);
            assert(spent_by(h, cfg, l, f, r.at(p)));
            lemma_fits(r, o, p, u);
            if !takes_reserve(ps) {
                lemma_weave_puts(h, r, m, o, b, xs, n);
            }
            let g = weave(r, m, true, o, b, xs, n);
            if f == g {
                assert(crate::rooms::rooms_between(h, r, o, b, xs)) by {
                    reveal(sends_from);
                }
                lemma_no_room(h, r, o, b, xs, p, u, n);
                lemma_fits_apart(r, o, p, u);
                lemma_mid_load(h, cfg, l, r, o, b, xs, m, x, n, f);
                assert(stayed_by(h, f, r, m, x)) by {
                    reveal(stayed_by);
                }
                lemma_window_weave(h, r, true, o, b, xs, m, n, x);
                lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
                reveal(windowed);
                lemma_none_kept(h, cfg, l, f, r, p);
            }
        } else {
            lemma_probe_let(h, r, o, b, xs, m, n, u);
        }
    }
}

} // verus!
