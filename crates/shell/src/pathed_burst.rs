//! The burst limit of every life (RFC 9002 §7.7; master clause B7), wherever its client goes: `burst` reads no address, and the acts that
//! `pathed.rs` puts in are nothing to it, nor to the probes and the keys (`lemma_paths_count`), so what `burst_run.rs` has of the count at every
//! view limits each datagram (`all_bursts`). So it is with the stream data a datagram says again (`hush_in`), by `linked_run.rs`.
use vstd::prelude::*;

use crate::burst_run::*;
use crate::exact::led_of;
use crate::fits_run::*;
use crate::home_ack::*;
use crate::home_cc::even;
use crate::home_end::*;
use crate::home_fits::*;
use crate::home_rtt::tps_as;
use crate::home_unit::*;
use crate::home_lasting::linked;
use crate::hushed::{hushed, lemma_close_hushed, lemma_hushed_act};
use crate::judged_run::*;
use crate::linked_run::{lemma_linked_upto, lemma_low_upto};
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::pathed_probe::*;
use crate::recovered::Rec;
use crate::recs::{all_close, closes_from, tied};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::leader;
use quic::api::recovery::BURST;
use quic::api_spec::ld_burst::lemma_fits_burst;
use quic::api_spec::ld_caught::all_low;
use quic::api_spec::ld_fits::*;
use quic::api_spec::ld_run::{ld_ok, sents, LdRun};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The acts that say where a connection sends
// =====================================================================================================================

/// `f` is `a`, but for the acts that say where the connection sends.
#[verifier::opaque]
pub open spec fn paths_in(a: Seq<Act>, f: Seq<Act>) -> bool {
    f == a || exists|g: Seq<Ev>, n: int, of: ISet<Addr>, from: Addr, to: Addr| 0 <= n && f == #[trigger] pathed(g, a, n, of, from, to)
}

/// `f` counts the probes, the burst and the keys that `a` does.
#[verifier::opaque]
pub open spec fn counts_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: Seq<Act>) -> bool {
    &&& probes(h, f) == probes(h, a)
    &&& burst(h, cfg, l, f, false) == burst(h, cfg, l, a, false)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == discarded(h, cfg, l, a, k)
}

#[verifier::spinoff_prover]
proof fn lemma_turned_key(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, y: Act, k: PacketKind)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        discarded(h, cfg, l, turned(a, i, y), k) == discarded(h, cfg, l, a, k),
        hs_complete(h, cfg, l, turned(a, i, y)) == hs_complete(h, cfg, l, a),
{
    hide(tls);
    hide(turned);
    hide(pkts);
    hide(is_acked);
    hide(is_lost);
    lemma_turned_alike(h, cfg, l, a, i, y);
    if k is Initial {
        assert(k == PacketKind::Initial);
    }
}

/// One act more on each side.
#[verifier::spinoff_prover]
proof fn lemma_count_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Seq<Act>, c: Seq<Act>, x: Act)
    requires
        probes(h, c) == probes(h, d),
        burst(h, cfg, l, c, false) == burst(h, cfg, l, d, false),
        hs_complete(h, cfg, l, c) == hs_complete(h, cfg, l, d),
        hs_complete(h, cfg, l, c.push(x)) == hs_complete(h, cfg, l, d.push(x)),
    ensures
        probes(h, c.push(x)) == probes(h, d.push(x)),
        burst(h, cfg, l, c.push(x), false) == burst(h, cfg, l, d.push(x), false),
{
    hide(hs_complete);
    let (f, a) = (c.push(x), d.push(x));
    assert(f.drop_last() =~= c && f.last() == x && f.len() > 0);
    assert(a.drop_last() =~= d && a.last() == x && a.len() > 0);
    assert(completes(h, cfg, l, f) == completes(h, cfg, l, a)) by {
        reveal(completes);
        assert(f.drop_last() == c && a.drop_last() == d);
    }
    assert(probes(h, f) == probes(h, a));
}

#[verifier::spinoff_prover]
proof fn lemma_turned_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        probes(h, turned(a, i, y)) == probes(h, a),
        burst(h, cfg, l, turned(a, i, y), false) == burst(h, cfg, l, a, false),
    decreases a.len(),
{
    hide(hs_complete);
    hide(turned);
    hide(discarded);
    lemma_turned_last(a, i, y);
    if i == a.len() {
        assert(a.push(y).drop_last() =~= a && a.push(y).last() == y);
    } else {
        let (d, x) = (a.drop_last(), a.last());
        lemma_turned_same(h, cfg, l, d, i, y);
        lemma_turned_key(h, cfg, l, d, i, y, PacketKind::Initial);
        lemma_turned_key(h, cfg, l, a, i, y, PacketKind::Initial);
        assert(d.push(x) =~= a);
        lemma_count_push(h, cfg, l, d, turned(d, i, y), x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        counts_as(h, cfg, l, a, turned(a, i, y)),
{
    hide(turned);
    hide(discarded);
    hide(probes);
    hide(burst);
    reveal(counts_as);
    lemma_turned_same(h, cfg, l, a, i, y);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, turned(a, i, y), k) == discarded(h, cfg, l, a, k) by {
        lemma_turned_key(h, cfg, l, a, i, y, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_counts_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, f: Seq<Act>)
    requires
        counts_as(h, cfg, l, a, b),
        counts_as(h, cfg, l, b, f),
    ensures
        counts_as(h, cfg, l, a, f),
{
    hide(discarded);
    hide(probes);
    hide(burst);
    reveal(counts_as);
}

/// The path acts put in are none, one or two.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_cases(a: Seq<Act>, f: Seq<Act>)
    requires
        paths_in(a, f),
    ensures
        f == a || (exists|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y)) || (exists|i: int, y: Act, z: Act|
            0 <= i <= a.len() && is_silent(y) && is_silent(z) && f == #[trigger] turned(turned(a, i, y), i + 1, z)),
{
    hide(turned);
    reveal(paths_in);
    if f != a {
        let (g, n, of, from, to) = choose|g: Seq<Ev>, n: int, of: ISet<Addr>, from: Addr, to: Addr| 0 <= n && f == #[trigger] pathed(g, a, n, of, from, to);
        reveal(pathed);
        reveal(followed);
        lemma_last_opened(a, n);
        let (y, z) = (Act::Lapsed { of }, Act::Path { to });
        assert(is_silent(y) && is_silent(z));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_paths_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: Seq<Act>)
    requires
        paths_in(a, f),
    ensures
        counts_as(h, cfg, l, a, f),
{
    hide(turned);
    hide(probes);
    hide(burst);
    hide(discarded);
    lemma_paths_cases(a, f);
    if f == a {
        reveal(counts_as);
    } else if exists|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y) {
        let (i, y) = choose|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y);
        lemma_turned_count(h, cfg, l, a, i, y);
    } else {
        let (i, y, z) = choose|i: int, y: Act, z: Act| 0 <= i <= a.len() && is_silent(y) && is_silent(z) && f == #[trigger] turned(turned(a, i, y), i + 1, z);
        let b = turned(a, i, y);
        lemma_turned_last(a, i, y);
        lemma_turned_count(h, cfg, l, a, i, y);
        lemma_turned_count(h, cfg, l, b, i + 1, z);
        lemma_counts_then(h, cfg, l, a, b, f);
    }
}

// =====================================================================================================================
// The clause, of acts
// =====================================================================================================================

/// The packets `ps`, sent after the acts `a`, fit in the burst limit, or can be the probe of a PTO.
pub open spec fn burst_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<quic::datagram::SpecOutPacket>) -> bool {
    burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Sending multiple packets into the network without any delay between
//# them creates a packet burst that might cause short-term congestion
//# and losses.  Senders MUST either use pacing or limit such bursts.
#[verifier::opaque]
pub open spec fn act_bursts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> (weighs_any(h, at as int, ps) ==> burst_in(h, cfg, l, a, ps)) && hush_in(h, a, ps)
}

/// ... and it says no stream data again whose acknowledgment recovery took in (`hushed`), no two packets of a kind having one number.
#[verifier::opaque]
pub open spec fn hush_in(h: Seq<Ev>, a: Seq<Act>, ps: Seq<quic::datagram::SpecOutPacket>) -> bool {
    apart_all(pkts(h, a)) ==> hushed(h, a, ps)
}

/// What `told_first` reads is the same.
#[verifier::spinoff_prover]
proof fn lemma_turned_out(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        frames_out(h, turned(a, i, y)) == frames_out(h, a),
        pkts(h, turned(a, i, y)) == pkts(h, a),
    decreases a.len(),
{
    hide(turned);
    lemma_turned_last(a, i, y);
    if i == a.len() {
        assert(a.push(y).drop_last() =~= a);
        assert(frames_out(h, a.push(y)) =~= frames_out(h, a));
        assert(pkts(h, a.push(y)) =~= pkts(h, a));
    } else {
        let c = turned(a.drop_last(), i, y);
        lemma_turned_out(h, a.drop_last(), i, y);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_hush(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act, ps: Seq<quic::datagram::SpecOutPacket>)
    requires
        is_silent(y),
        0 <= i <= a.len(),
        hush_in(h, a, ps),
    ensures
        hush_in(h, turned(a, i, y), ps),
{
    hide(turned);
    let c = turned(a, i, y);
    lemma_turned_out(h, a, i, y);
    lemma_turned_decided(h, a, i, y);
    reveal(hush_in);
    if apart_all(pkts(h, c)) {
        reveal(hushed);
        assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (#[trigger] ps[i].frames[j]) is Stream implies !told_first(h, c, ps[i].frames[j]) by {
            let f = ps[i].frames[j];
            if told_first(h, c, f) {
                let g = frames_out(h, a);
                let v = choose|v: int| 0 <= v < frames_out(h, c).len() && says_first(#[trigger] frames_out(h, c)[v], f) && is_acked(c, frames_out(h, c)[v].k, frames_out(h, c)[v].pn)
                    && is_counted(c, frames_out(h, c)[v].k, frames_out(h, c)[v].pn);
                assert(says_first(g[v], f) && is_acked(a, g[v].k, g[v].pn) && is_counted(a, g[v].k, g[v].pn));
                assert(told_first(h, a, f));
            }
        }
    }
}

/// The same of the datagram `h[at]`.
#[verifier::opaque]
pub open spec fn bursts_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<quic::datagram::SpecOutPacket>) -> bool {
    weighs_any(h, at, ps) ==> burst_in(h, cfg, l, a, ps)
}

/// `act_bursts` of every act, after those before it.
#[verifier::opaque]
pub open spec fn all_bursts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> act_bursts(h, cfg, l, a.take(i), #[trigger] a[i])
}

proof fn lemma_bursts_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    ensures
        all_bursts(h, cfg, l, a.push(y)) == (all_bursts(h, cfg, l, a) && act_bursts(h, cfg, l, a, y)),
{
    reveal(all_bursts);
    let b = a.push(y);
    let n = a.len() as int;
    assert(b.take(n) =~= a && b[n] == y);
    assert forall|i: int| 0 <= i < n implies #[trigger] a[i] == b[i] && a.take(i) == b.take(i) by {
        assert(a.take(i) =~= b.take(i));
    }
    if all_bursts(h, cfg, l, b) {
        assert forall|i: int| 0 <= i < n implies act_bursts(h, cfg, l, a.take(i), #[trigger] a[i]) by {
            assert(act_bursts(h, cfg, l, b.take(i), b[i]));
        }
        assert(act_bursts(h, cfg, l, b.take(n), b[n]));
    }
    if all_bursts(h, cfg, l, a) && act_bursts(h, cfg, l, a, y) {
        assert forall|i: int| 0 <= i < b.len() implies act_bursts(h, cfg, l, b.take(i), #[trigger] b[i]) by {
            if i < n {
                assert(act_bursts(h, cfg, l, a.take(i), a[i]));
            }
        }
    }
}

proof fn lemma_bursts_recs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_bursts(h, cfg, l, a),
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        all_bursts(h, cfg, l, a + ys),
        all_bursts(h, cfg, l, join(a, ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies is_rec(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_bursts_recs(h, cfg, l, a, zs);
        let y = ys[ys.len() - 1];
        assert(is_rec(y));
        assert(act_bursts(h, cfg, l, a + zs, y)) by {
            reveal(act_bursts);
        }
        lemma_bursts_push(h, cfg, l, a + zs, y);
        assert(a + ys =~= (a + zs).push(y));
    }
}

proof fn lemma_bursts_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        all_bursts(h, cfg, l, a),
        act_bursts(h, cfg, l, a, y),
    ensures
        all_bursts(h, cfg, l, put(a, y)),
{
    if !is_rec(y) {
        assert(act_bursts(h, cfg, l, a, moved(a, y))) by {
            reveal(act_bursts);
        }
        lemma_bursts_push(h, cfg, l, a, moved(a, y));
    }
}

/// `xs`, each with recovery's acts at their places.
proof fn lemma_bursts_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_bursts(h, cfg, l, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> act_bursts(h, cfg, l, weave(r, m, tx, o, b, xs, v), #[trigger] xs[v]),
    ensures
        all_bursts(h, cfg, l, weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_steps_rec(r, m, o, stop(r, tx, o, xs, 0));
        lemma_bursts_recs(h, cfg, l, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
    } else {
        lemma_bursts_weave(h, cfg, l, r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        assert(act_bursts(h, cfg, l, a, xs[n - 1]));
        lemma_bursts_put(h, cfg, l, a, xs[n - 1]);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_steps_rec(r, m, i, j);
        lemma_bursts_recs(h, cfg, l, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

proof fn lemma_bursts_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_bursts(h, cfg, l, b),
        forall|v: int| 0 <= v < xs.len() ==> act_bursts(h, cfg, l, weave(r, m, tx, o, b, xs, v), #[trigger] xs[v]),
    ensures
        all_bursts(h, cfg, l, woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_bursts_weave(h, cfg, l, r, m, tx, o, b, xs, n);
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, m, i, j);
    lemma_bursts_recs(h, cfg, l, weave(r, m, tx, o, b, xs, n), run_acts(r, m, i, j));
}

proof fn lemma_bursts_puts(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_bursts(h, cfg, l, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> act_bursts(h, cfg, l, put_all(b, xs.take(v)), #[trigger] xs[v]),
    ensures
        all_bursts(h, cfg, l, put_all(b, xs.take(n))),
    decreases n,
{
    let zs = xs.take(n);
    if n > 0 {
        lemma_bursts_puts(h, cfg, l, b, xs, n - 1);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_bursts_put(h, cfg, l, put_all(b, xs.take(n - 1)), xs[n - 1]);
    }
}

/// No datagram, or one that only closes: it weighs nothing.
proof fn lemma_bursts_light(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } ==> all_close(ps),
    ensures
        act_bursts(h, cfg, l, a, y),
{
    reveal(act_bursts);
    if let Act::Sent { at, ps, .. } = y {
        assert(hush_in(h, a, ps)) by {
            lemma_close_hushed(h, a, ps);
            reveal(hush_in);
        }
        if weighs_any(h, at as int, ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
            assert(ps[i].padding == 0);
            assert(eliciting(ps[i].frames));
            assert(false);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_bursts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
        all_bursts(h, cfg, l, a),
    ensures
        all_bursts(h, cfg, l, turned(a, i, y)),
    decreases a.len(),
{
    hide(turned);
    hide(probes);
    hide(burst);
    lemma_turned_last(a, i, y);
    if i == a.len() {
        lemma_bursts_light(h, cfg, l, a, y);
        lemma_bursts_push(h, cfg, l, a, y);
    } else {
        let (d, x) = (a.drop_last(), a.last());
        assert(d.push(x) =~= a);
        lemma_bursts_push(h, cfg, l, d, x);
        lemma_turned_bursts(h, cfg, l, d, i, y);
        lemma_turned_count(h, cfg, l, d, i, y);
        let c = turned(d, i, y);
        assert(act_bursts(h, cfg, l, c, x)) by {
            reveal(act_bursts);
            reveal(counts_as);
            if x is Sent {
                lemma_turned_hush(h, d, i, y, x->Sent_ps);
            }
        }
        lemma_bursts_push(h, cfg, l, c, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_bursts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: Seq<Act>)
    requires
        paths_in(a, f),
        all_bursts(h, cfg, l, a),
    ensures
        all_bursts(h, cfg, l, f),
{
    hide(turned);
    lemma_paths_cases(a, f);
    if f != a {
        if exists|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y) {
            let (i, y) = choose|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y);
            lemma_turned_bursts(h, cfg, l, a, i, y);
        } else {
            let (i, y, z) = choose|i: int, y: Act, z: Act| 0 <= i <= a.len() && is_silent(y) && is_silent(z) && f == #[trigger] turned(turned(a, i, y), i + 1, z);
            lemma_turned_last(a, i, y);
            lemma_turned_bursts(h, cfg, l, a, i, y);
            lemma_turned_bursts(h, cfg, l, turned(a, i, y), i + 1, z);
        }
    }
}

// =====================================================================================================================
// One transmit
// =====================================================================================================================

/// What a transmit unit begins with: the acts `b` stand as the history `r` at its step `o`.
#[verifier::opaque]
spec fn bursts_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    &&& starts_at(h, r, true, o, b, xs, m)
    &&& even(h, r, o, b)
    &&& polls_on(r, o)
    &&& forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent
    &&& owed_by(h, b, r.at(o))
    &&& spent_by(h, cfg, l, b, r.at(o))
    &&& linked(b, r, o)
    &&& all_low(r)
}

/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
proof fn lemma_burst_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>)
    requires
        bursts_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == put_all(b, xs.take(n)),
    ensures
        act_bursts(h, cfg, l, f, xs[n]),
{
    hide(probes);
    hide(burst);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    let p = stop(r, true, o, xs, n);
    reveal(act_bursts);
    reveal(bursts_from);
    assert(hush_in(h, f, ps)) by {
        reveal(hush_in);
        assert forall|i: int| 0 <= i < xs.take(n).len() implies (#[trigger] xs.take(n)[i]) is Sent by {
            assert(xs.take(n)[i] == xs[i]);
        }
        lemma_put_all_sent(b, xs.take(n));
        if apart_all(pkts(h, f)) {
            lemma_hushed_act(h, r, o, b, xs, m, n, f);
        }
    }
    if weighs_any(h, at as int, ps) {
        assert(ld_ok(r) && 0 <= o) by {
            reveal(starts_at);
        }
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
        lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
        let e = lemma_flying_at(ps, i);
        let u = lemma_sent_flight(h, r, o, b, xs, m, n);
        lemma_owed_weave(h, r, o, b, xs, m, n);
        lemma_far(h, r, true, o, b, xs, m, n);
        if unprobing(r, p, u + 1) {
            lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n);
            lemma_fits_burst(r, o, p, u);
        } else {
            lemma_probe_let(h, r, o, b, xs, m, n, u);
        }
    }
}

/// A view of an open connection is where its transmit begins; `r` is its history, gone on by polls.
#[verifier::spinoff_prover]
proof fn lemma_bursts_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, r: LdRun, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        r.grew(run[i].slots[c].q.h3s.conn.ld),
        polls_on(r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        starts_at(h, r, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], xs, run[i].slots[c].addrs),
        even(h, r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        bursts_from(h, cfg, ls[led_of(run, units, i).0.who[c]], r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            xs, run[i].slots[c].addrs),
{
    hide(server_ok_run);
    let e = run[i].slots[c].q.h3s.conn.ld;
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_spent_upto(h, cfg, ls, run, units, i, c);
    lemma_linked_upto(h, cfg, run, units, i, c);
    crate::home_lasting::lemma_linked_on(whole_of(run, units, i)[led_of(run, units, i).0.who[c]], e, r);
    lemma_low_upto(h, cfg, run, units, i, c);
    lemma_polls_low(e, r);
    assert(r.at(e.steps.len() as int) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    reveal(bursts_from);
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_bursts_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_bursts(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_bursts(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, new) = (run[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len());
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_open_went(h, cfg, run, units, i, c);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
    }
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_bursts_from(h, cfg, ls, run, units, i, c, r, xs);
    assert forall|v: int| 0 <= v < xs.len() implies act_bursts(h, cfg, ls[j], weave(r, m, true, o, b, xs, v), #[trigger] xs[v]) by {
        lemma_burst_act(h, cfg, ls[j], r, o, b, xs, m, v, weave(r, m, true, o, b, xs, v));
    }
    lemma_bursts_woven(h, cfg, ls[j], r, m, true, o, b, xs);
    lemma_paths_bursts(h, cfg, ls[j], woven(r, m, true, o, b, xs), whole_of(run, units, i + 1)[j]);
}

/// A datagram before the connection ended.
#[verifier::spinoff_prover]
proof fn lemma_bursts_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& 0 <= v && m + v < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), crate::recs::flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.addrs == run[i].slots[c].addrs && polls_on(y.r, e.ld.steps.len() as int)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            act_bursts(h, cfg, ls[j], put_all(whole_of(run, units, i)[j], xs.take(v)), xs[v])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let zs = xs.take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == a2[m + v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(even(h, y.r, o, b)) by {
        reveal(even);
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    lemma_bursts_from(h, cfg, ls, run, units, i, c, y.r, zs);
    assert(zs.take(v) =~= xs.take(v));
    lemma_burst_act(h, cfg, l, y.r, o, b, zs, y.addrs, v, put_all(b, xs.take(v)));
}

/// The transmit of one that is not.
#[verifier::spinoff_prover]
proof fn lemma_bursts_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len() == led_of(run, units, i + 1).0.ls.len(),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        all_bursts(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_bursts(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_leads(old, u, new, w, w2, h, c);
    assert(whole_of(run, units, i + 1)[j] == put_all(b, xs)) by {
        reveal(whole_next);
    }
    let y = lemma_transmit_ends(h, cfg, run, units, i, c);
    assert forall|v: int| 0 <= v < xs.len() implies act_bursts(h, cfg, l, put_all(b, xs.take(v)), #[trigger] xs[v]) by {
        if m + v < y.n {
            lemma_bursts_before(h, cfg, ls, run, units, i, c, y, v);
        } else {
            assert(a2[m + v] == xs[v]);
            assert(a2[m + v] is Sent && all_close(xs[v]->Sent_ps)) by {
                reveal(closes_from);
            }
            lemma_bursts_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
        }
    }
    lemma_bursts_puts(h, cfg, l, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A unit that is no transmit of the life's own slot.
#[verifier::spinoff_prover]
proof fn lemma_bursts_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        b == (if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() }),
        all_bursts(h, cfg, l, b),
    ensures
        all_bursts(h, cfg, l, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies #[trigger] act_bursts(h, cfg, l, f, xs[v]) by {
        lemma_bursts_light(h, cfg, l, f, xs[v]);
    }
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_next_in(h, old, u, new, w, w2, whole_of(run, units, i), c);
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
        lemma_bursts_woven(h, cfg, l, r, m, u is Transmit, o, b, xs);
        lemma_paths_bursts(h, cfg, l, woven(r, m, u is Transmit, o, b, xs), whole_of(run, units, i + 1)[j]);
    } else {
        assert(whole_of(run, units, i + 1)[j] == put_all(b, xs)) by {
            reveal(whole_next);
        }
        lemma_bursts_puts(h, cfg, l, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_bursts_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_bursts(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (u, w) = (units[i], led_of(run, units, i).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < w.ls.len() {
            lemma_bursts_upto(h, cfg, ls, run, units, i, j);
        } else {
            reveal(all_bursts);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_bursts_open(h, cfg, ls, run, units, i, c);
            } else {
                lemma_bursts_shut(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_bursts_other(h, cfg, ls[j], run, units, i, j, b);
        }
    }
}

/// The clause of the whole lives at the end of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_bursts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::exact::lives_are(run, units, ls),
        crate::strip::same_lives(ls, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        all_bursts(h, cfg, whole(run, units, ls)[j], whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(crate::exact::lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_bursts_upto(h, cfg, ms, run, units, n, j);
}

} // verus!
