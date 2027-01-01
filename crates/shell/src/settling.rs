//! Everything a packet decided is done before anything else happens (`master::settled`; RFC 9002 A.7), and what the acts acknowledge and lose
//! is a packet that left, was undecided, and that the last packet opened acknowledged, or did not (`lemma_home_settled`; master clause B7).
//! At every view, of a life whose client stays at one address.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_pto::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::decided::*;
use crate::judged_run::*;
use crate::late::slack;
use crate::probe_owed::spare;
use crate::live_rx::*;
use crate::master::*;
use crate::ruling::*;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::home_unit::*;
use crate::wrote::*;
use crate::woven::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::loss_delay_spec;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;

verus! {

/// Before each clock's reading, packet and datagram of `a`, the last packet's verdicts are all out.
#[verifier::opaque]
pub open spec fn all_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) is Tick || a[m] is Opened || a[m] is Sent) ==> settled(h, cfg, l, a.take(m))
}

/// `pn` of `k` left, counts and is outstanding after `a`; the last packet opened acknowledged it iff it is not lost. A loss, by the round trip
/// `lost`, is one the model allows (`master::lost_ok`).
pub open spec fn verdict_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, lost: Option<(SpecPathRtt, u64)>) -> bool {
    &&& find_pkt(pkts(h, a), k, pn) matches Some(x) && x.counts && outstanding(h, cfg, l, a, x) && (fated(h, cfg, l, a, x) == Some(false)) == (lost is None)
    &&& lost matches Some((est, mad)) ==> lost_ok(h, cfg, l, a, k, pn, est, mad)
}

/// An act of recovery, a datagram sent, what HTTP/3 read or answered, or the client's reset.
pub open spec fn tame(y: Act) -> bool {
    is_rec(y) || y is Sent || y is Read || y is Reply || y is Reset
}

/// Such acts discard nothing.
pub proof fn lemma_rec_keep(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, k: PacketKind)
    requires
        forall|i: int| 0 <= i < ys.len() ==> tame(#[trigger] ys[i]) || (ys[i] matches Act::Opened { p, .. } && p.kind == k),
        !discarded(h, cfg, l, a, k),
    ensures
        !discarded(h, cfg, l, a + ys, k),
    decreases ys.len(),
{
    hide(tls::server::spec_on_crypto);
    let c = a + ys;
    if ys.len() == 0 {
        assert(c =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies tame(#[trigger] zs[i]) || (zs[i] matches Act::Opened { p, .. } && p.kind == k) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rec_keep(h, cfg, l, a, zs, k);
        let y = ys[ys.len() - 1];
        let b = a + zs;
        assert(c.drop_last() =~= b && c.last() == y);
        assert(tame(y) || y is Opened);
        assert(tls(h, cfg, l, c) == tls(h, cfg, l, b));
        if k is Initial && discarded(h, cfg, l, c, k) {
            let i = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(i < b.len() && b[i] == c[i]);
        }
    }
}

/// What the last packet opened decided is of its own space, which it found in use.
#[verifier::spinoff_prover]
proof fn lemma_fated_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    requires
        opened_live(h, cfg, l, a),
        fresh(a),
        !decided(a, x.k, x.pn),
        fated(h, cfg, l, a, x) is Some,
    ensures
        !discarded(h, cfg, l, a, x.k),
{
    let q = choose|q: int| 0 <= q < a.len() && (#[trigger] a[q]) is Opened && forall|v: int| q < v < a.len() ==> is_rec(#[trigger] a[v]);
    let (b, y, ys) = (a.take(q), a[q], a.skip(q + 1));
    assert(b.push(y) + ys =~= a);
    assert forall|i: int| 0 <= i < ys.len() implies is_rec(#[trigger] ys[i]) by {
        assert(ys[i] == a[q + 1 + i]);
    }
    lemma_fated_rec(h, cfg, l, b, y, ys);
    assert(!decided(b, x.k, x.pn)) by {
        assert(forall|i: int| 0 <= i < b.len() ==> b[i] == a[i]);
    }
    if x.k != y->Opened_p.kind {
        lemma_fate_none(h, cfg, l, b, y, y->Opened_p.frames.len() as int, x);
    }
    assert(!discarded(h, cfg, l, b, x.k)) by {
        reveal(opened_live);
    }
    let zs = seq![y] + ys;
    assert(b + zs =~= a);
    lemma_rec_keep(h, cfg, l, b, zs, x.k);
}

proof fn lemma_live_take(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        opened_live(h, cfg, l, a),
        0 <= m <= a.len(),
    ensures
        opened_live(h, cfg, l, a.take(m)),
{
    reveal(opened_live);
    let b = a.take(m);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Opened implies !discarded(h, cfg, l, b.take(i), b[i]->Opened_p.kind) by {
        assert(b[i] == a[i] && b.take(i) =~= a.take(i));
    }
}

/// ... of each packet that `a` acknowledges or loses.
#[verifier::opaque]
pub open spec fn all_verdicts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int| 0 <= m < a.len() ==> match #[trigger] a[m] {
        Act::Acked { k, pn } => verdict_ok(h, cfg, l, a.take(m), k, pn, None),
        Act::Lost { k, pn, est, mad } => verdict_ok(h, cfg, l, a.take(m), k, pn, Some((est, mad))),
        Act::Counted { k, pn, grow } => to_count(h, cfg, l, a.take(m), k, pn, grow),
        _ => true,
    }
}

/// What `lemma_taken_ok` reads of a verdict.
proof fn lemma_verdict_pkt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, lost: Option<(SpecPathRtt, u64)>)
    requires
        verdict_ok(h, cfg, l, a, k, pn, lost),
    ensures
        find_pkt(pkts(h, a), k, pn) matches Some(x) && x.counts,
{
}

/// A packet found after the first `i` acts is the one found after the first `m` (split from `lemma_taken_ok` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_same_pkt(h: Seq<Ev>, a: Seq<Act>, i: int, m: int, k: PacketKind, pn: u64)
    requires
        0 <= i < m <= a.len(),
        apart_all(pkts(h, a)),
        find_pkt(pkts(h, a.take(i)), k, pn) is Some,
    ensures
        find_pkt(pkts(h, a.take(m)), k, pn) == find_pkt(pkts(h, a.take(i)), k, pn),
        find_pkt(pkts(h, a.take(m)), k, pn) matches Some(y) && y.k == k && y.pn == pn,
{
    let (b, c) = (a.take(m), a.take(i));
    let x = find_pkt(pkts(h, c), k, pn)->0;
    crate::fated::lemma_find(pkts(h, c), k, pn);
    let j = choose|j: int| 0 <= j < pkts(h, c).len() && #[trigger] pkts(h, c)[j] == x;
    assert(c + b.skip(i) =~= b);
    crate::judged_run::lemma_pkts_cat(h, c, b.skip(i));
    assert(pkts(h, b)[j] == x);
    lemma_apart_take(h, a, m);
    lemma_found(pkts(h, b), j);
}

/// The controller takes a packet that left, counts, was decided, and waits; the window grows for none of a space discarded.
#[verifier::spinoff_prover]
proof fn lemma_taken_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, k: PacketKind, pn: u64, grow: bool)
    requires
        0 <= m <= a.len(),
        apart_all(pkts(h, a)),
        judged(h, a.take(m), Act::Counted { k, pn, grow }),
        grow ==> crate::ruling::held(h, cfg, l, a.take(m), k),
        forall|i: int| 0 <= i < m ==> match #[trigger] a[i] {
            Act::Acked { k, pn } => verdict_ok(h, cfg, l, a.take(i), k, pn, None),
            Act::Lost { k, pn, est, mad } => verdict_ok(h, cfg, l, a.take(i), k, pn, Some((est, mad))),
            _ => true,
        },
    ensures
        to_count(h, cfg, l, a.take(m), k, pn, grow),
{
    hide(discarded);
    hide(verdict_ok);
    reveal(to_count);
    reveal(crate::ruling::held);
    let b = a.take(m);
    let i = if is_acked(b, k, pn) {
        choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == (Act::Acked { k, pn })
    } else {
        choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)
    };
    assert(a[i] == b[i]);
    assert(a[i] is Acked || a[i] is Lost);
    lemma_verdict_pkt(h, cfg, l, a.take(i), k, pn, if a[i] is Acked { None } else { Some((a[i]->Lost_est, a[i]->Lost_mad)) });
    lemma_same_pkt(h, a, i, m, k, pn);
}

pub proof fn lemma_over_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        over(h, cfg, l, a),
    ensures
        settled(h, cfg, l, a),
{
    reveal(over);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) implies fated(
        h,
        cfg,
        l,
        a,
        pkts(h, a)[i],
    ) is None by {
        let x = pkts(h, a)[i];
        assert(!decided(a, x.k, x.pn));
    }
}

pub proof fn lemma_found(xs: Seq<Pkt>, i: int)
    requires
        0 <= i < xs.len(),
        apart_all(xs),
    ensures
        find_pkt(xs, xs[i].k, xs[i].pn) == Some(xs[i]),
    decreases xs.len(),
{
    let ys = xs.drop_last();
    if i < ys.len() {
        assert(ys[i] == xs[i]);
        assert(apart_all(ys)) by {
            assert forall|m: int, n: int| 0 <= m < n < ys.len() implies !((#[trigger] ys[m]).k == (#[trigger] ys[n]).k && ys[m].pn == ys[n].pn) by {
                assert(ys[m] == xs[m] && ys[n] == xs[n]);
            }
        }
        assert(!(xs[i].k == xs[xs.len() - 1].k && xs[i].pn == xs[xs.len() - 1].pn));
        lemma_found(ys, i);
    }
}

proof fn lemma_apart_take(h: Seq<Ev>, a: Seq<Act>, m: int)
    requires
        apart_all(pkts(h, a)),
        0 <= m <= a.len(),
    ensures
        apart_all(pkts(h, a.take(m))),
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m) =~= a);
    } else {
        let b = a.drop_last();
        assert(apart_all(pkts(h, b))) by {
            let (xs, ys) = (pkts(h, a), pkts(h, b));
            assert forall|i: int, j: int| 0 <= i < j < ys.len() implies !((#[trigger] ys[i]).k == (#[trigger] ys[j]).k && ys[i].pn == ys[j].pn) by {
                assert(ys[i] == xs[i] && ys[j] == xs[j]);
            }
        }
        lemma_apart_take(h, b, m);
        assert(b.take(m) =~= a.take(m));
    }
}

/// The packets of `a` that count went to `x`.
pub open spec fn all_to(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts ==> pkts(h, a)[j].to == x
}

proof fn lemma_verdict(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, k: PacketKind, pn: u64, y: Act)
    requires
        y == (Act::Acked { k, pn }) || (y matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn),
        judged(h, a, y),
        ruled_as(h, cfg, l, at, a, y),
        apart_all(pkts(h, a)),
        opened_live(h, cfg, l, a),
        homebody(h, a, at),
        all_to(h, a, at),
        a.len() > 0 ==> a[0] is Opened || a[0] is Refused,
    ensures
        verdict_ok(h, cfg, l, a, k, pn, if y is Acked { None } else { Some((y->Lost_est, y->Lost_mad)) }),
{
    let f = choose|f: int| 0 <= f < crate::recs::flights(h, a).len() && (#[trigger] crate::recs::flights(h, a)[f]).p.kind == k && crate::recs::flights(h, a)[f].p.pn == pn
        && quic::api_spec::ld_sent::elic(crate::recs::flights(h, a)[f].p);
    let i = lemma_flown_pkt(h, a, f);
    lemma_found(pkts(h, a), i);
    assert(known(h, a, k, pn, i));
    assert(!decided(a, k, pn));
    let x = pkts(h, a)[i];
    if fated(h, cfg, l, a, x) is Some {
        lemma_fated_live(h, cfg, l, a, x);
    } else {
        assert(y is Lost && slack(h, cfg, l, at, a, k, pn));
        reveal(slack);
        assert(a.len() > 0);
        lemma_home_path(h, cfg, l, a, at);
        assert(!discarded(h, cfg, l, a, k));
        if !spare(h, cfg, l, a) {
            assert(overtaken(pkts(h, a)[i], top_named(frames_in(h, a), k), time_of(h, a), loss_delay_spec(rtt(h, cfg, l, a, at))));
        }
    }
    assert(find_pkt(pkts(h, a), k, pn) == Some(x) && x.k == k && x.pn == pn && x.counts);
    assert(!is_acked(a, k, pn) && !is_lost(a, k, pn));
    assert(outstanding(h, cfg, l, a, x));
    assert((fated(h, cfg, l, a, x) == Some(false)) == (y is Acked));
    if y is Lost {
        if fated(h, cfg, l, a, x) is None && spare(h, cfg, l, a) {
            reveal(spare);
            assert(x.eliciting);
        } else if fated(h, cfg, l, a, x) is None {
            assert(current_path(h, cfg, l, a) == at);
            assert(rtt(h, cfg, l, a, current_path(h, cfg, l, a)) == rtt(h, cfg, l, a, at));
            assert(overtaken(
                x,
                top_named(frames_in(h, a), k),
                time_of(h, a),
                loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a))),
            ));
        } else {
            assert(fated(h, cfg, l, a, x) == Some(true));
        }
        assert(lost_ok(h, cfg, l, a, k, pn, y->Lost_est, y->Lost_mad));
    }
}

/// ... of act `m` of `a`.
proof fn lemma_verdict_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, m: int)
    requires
        rulings(h, cfg, l, at, a),
        all_judged(h, a),
        apart_all(pkts(h, a)),
        opened_live(h, cfg, l, a),
        homebody(h, a, at),
        all_to(h, a, at),
        a.len() > 0 ==> a[0] is Opened || a[0] is Refused,
        0 <= m < a.len(),
        a[m] is Acked || a[m] is Lost,
    ensures
        a[m] matches Act::Acked { k, pn } ==> verdict_ok(h, cfg, l, a.take(m), k, pn, None),
        a[m] matches Act::Lost { k, pn, est, mad } ==> verdict_ok(h, cfg, l, a.take(m), k, pn, Some((est, mad))),
{
    reveal(all_ruled);
    reveal(all_judged);
    assert(ruled_as(h, cfg, l, at, a.take(m), a[m]) && judged(h, a.take(m), a[m]));
    lemma_apart_take(h, a, m);
    lemma_live_take(h, cfg, l, a, m);
    lemma_home_take(h, a.take(m), a, at);
    crate::act_ok::lemma_pkts_prefix(h, a, m);
    assert(all_to(h, a.take(m), at)) by {
        assert forall|j: int| 0 <= j < pkts(h, a.take(m)).len() implies #[trigger] pkts(h, a.take(m))[j] == pkts(h, a)[j] by {}
    }
    assert(m > 0 ==> a.take(m)[0] == a[0]);
    match a[m] {
        Act::Acked { k, pn } => lemma_verdict(h, cfg, l, at, a.take(m), k, pn, a[m]),
        Act::Lost { k, pn, .. } => lemma_verdict(h, cfg, l, at, a.take(m), k, pn, a[m]),
        _ => {},
    }
}

/// What `rulings` says, in the model's words.
#[verifier::spinoff_prover]
pub proof fn lemma_rulings_say(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>)
    requires
        rulings(h, cfg, l, at, a),
        all_judged(h, a),
        apart_all(pkts(h, a)),
        opened_live(h, cfg, l, a),
        homebody(h, a, at),
        all_to(h, a, at),
        a.len() > 0 ==> a[0] is Opened || a[0] is Refused,
    ensures
        all_settled(h, cfg, l, a),
        settled(h, cfg, l, a),
        all_verdicts(h, cfg, l, a),
{
    reveal(all_ruled);
    lemma_over_settled(h, cfg, l, a);
    assert(all_settled(h, cfg, l, a)) by {
        reveal(all_settled);
        assert forall|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) is Tick || a[m] is Opened || a[m] is Sent) implies settled(h, cfg, l, a.take(m)) by {
            assert(ruled_as(h, cfg, l, at, a.take(m), a[m]));
            lemma_over_settled(h, cfg, l, a.take(m));
        }
    }
    reveal(all_verdicts);
    reveal(all_judged);
    assert forall|m: int| 0 <= m < a.len() implies match #[trigger] a[m] {
        Act::Acked { k, pn } => verdict_ok(h, cfg, l, a.take(m), k, pn, None),
        Act::Lost { k, pn, est, mad } => verdict_ok(h, cfg, l, a.take(m), k, pn, Some((est, mad))),
        Act::Counted { k, pn, grow } => to_count(h, cfg, l, a.take(m), k, pn, grow),
        _ => true,
    } by {
        assert(ruled_as(h, cfg, l, at, a.take(m), a[m]) && judged(h, a.take(m), a[m]));
        match a[m] {
            Act::Acked { .. } => lemma_verdict_at(h, cfg, l, at, a, m),
            Act::Lost { .. } => lemma_verdict_at(h, cfg, l, at, a, m),
            Act::Counted { k, pn, grow } => {
                assert forall|i: int| 0 <= i < m implies match #[trigger] a[i] {
                    Act::Acked { k, pn } => verdict_ok(h, cfg, l, a.take(i), k, pn, None),
                    Act::Lost { k, pn, est, mad } => verdict_ok(h, cfg, l, a.take(i), k, pn, Some((est, mad))),
                    _ => true,
                } by {
                    if a[i] is Acked || a[i] is Lost {
                        lemma_verdict_at(h, cfg, l, at, a, i);
                    }
                }
                lemma_taken_ok(h, cfg, l, a, m, k, pn, grow);
            },
            _ => {},
        }
    }
}

/// Of the life that slot `c` leads at view `k`, its client at `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_home_settled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            all_settled(h, cfg, ls[j], a) && settled(h, cfg, ls[j], a) && all_verdicts(h, cfg, ls[j], a)
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    let (a, l) = (fs[j], ls[j]);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    lemma_judged_upto(h, cfg, run, units, k);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(rulings(h, cfg, l, x, a)) by {
        reveal(home_at);
        reveal(home_slot);
        reveal(sync);
    }
    assert(apart_all(pkts(h, a)) && homebody(h, a, x) && (a[0] is Opened || a[0] is Refused)) by {
        reveal(seen_all);
        reveal(stands);
    }
    assert(all_to(h, a, x)) by {
        reveal(seen_all);
        let r = run[k].slots[c].q.h3s.conn.ld;
        crate::home_ack::lemma_stands_pkts(h, a, r, r.steps.len() as int, run[k].slots[c].addrs, 0, x);
    }
    assert(0 <= j < fs.len()) by {
        lemma_view_in(h, cfg, run, units, k);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        reveal(wholes);
    }
    assert(all_judged(h, a)) by {
        reveal(judged_at);
    }
    lemma_led_heard(h, cfg, run, units, k);
    assert(gone_told(run[k].slots[c].q)) by {
        crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, k);
        reveal(crate::home_tally::tally_at);
        reveal(crate::home_tally::tally_slot);
    }
    assert(run[k].hist.is_prefix_of(h)) by {
        crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
    }
    lemma_seen_at(h, cfg, run, units, k);
    assert(w.ls[j].tp == l.tp);
    lemma_view_live(h, cfg, l, run[k], w, fs, c);
    lemma_rulings_say(h, cfg, l, x, a);
}

} // verus!
