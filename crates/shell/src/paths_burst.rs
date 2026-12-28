//! The burst limit of every life of a run (RFC 9002 §7.7; row mm-rec-paths, docs/areas/cl-recpaths.md): `paths_home::burst_fits`, wherever
//! the client is and however often it moved. Recovery's count of a burst is of the connection and of no path, so the proof is
//! `burst_run`'s: at every view the acts count no more of it than recovery does (`burst_run::lemma_spent_upto`), and each datagram that
//! is no probe was let go within that count.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::burst_run::*;
use crate::exact::*;
use crate::fits_run::*;
use crate::home_ack::{lemma_as_pkt, lemma_flying_at};
use crate::home_end::{lemma_ends_start, lemma_put_all_sent, lemma_transmit_acts, lemma_transmit_ends};
use crate::home_fits::*;
use crate::home_rtt::tps_as;
use crate::paths_kept::{at_datagram, datagrams, each_act, lemma_each_upto, lemma_tps_upto, polls_from, sends_ok, sends_owed, unweighed};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::paths_home::burst_fits;
use crate::recovered::Rec;
use crate::recs::{all_close, closes_from, flights, tied};
#[cfg(verus_keep_ghost)]
use crate::home_cc::even;
use crate::strip::{blank, is_rec, lemma_blind_tls, same_lives, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_turned_strip, pathed, road, turned};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::flying;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The clause, of acts
// =====================================================================================================================

/// `burst_fits` of the act `y` after the acts `a`.
pub open spec fn burst_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) ==> burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0
        && can_probe(ps)
}

// =====================================================================================================================
// One datagram of a transmit
// =====================================================================================================================

/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
proof fn lemma_burst_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        owed_by(h, b, r.at(o)),
        spent_by(h, cfg, l, b, r.at(o)),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n),
    ensures
        burst_ok(h, cfg, l, f, xs[n]),
{
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    if weighs_any(h, at as int, ps) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
        lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
        let e = lemma_flying_at(ps, i);
        let u = lemma_sent_flight(h, r, o, b, xs, m, n);
        let p = stop(r, true, o, xs, n);
        let zs = xs.take(n);
        assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
            assert(zs[i] == xs[i]);
        }
        lemma_put_all_sent(b, zs);
        lemma_owed_weave(h, r, o, b, xs, m, n);
        lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n);
        lemma_far(h, r, true, o, b, xs, m, n);
        assert(owed_by(h, f, r.at(p)) && spent_by(h, cfg, l, f, r.at(p)));
        assert(ld_ok(r) && 0 <= o) by {
            reveal(starts_at);
        }
        if unprobing(r, p, u + 1) {
            lemma_burst_room(r, o, p, u);
        } else {
            lemma_probe_let(h, r, o, b, xs, m, n, u);
        }
    }
}

// =====================================================================================================================
// The run (`paths_kept::lemma_each_upto`)
// =====================================================================================================================

/// The clause, as `each_act` takes it.
pub open spec fn bursts(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> spec_fn(Seq<Act>, Act) -> bool {
    |f: Seq<Act>, y: Act| burst_ok(h, cfg, l, f, y)
}

/// Every datagram of a transmit that began with the acts `b` at the state `e` keeps it.
#[verifier::spinoff_prover]
proof fn lemma_burst_sends_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, b: Seq<Act>, m: Map<PathId, Addr>)
    requires
        spent_by(h, cfg, l, b, e.now_state()),
    ensures
        sends_ok(h, cfg, l, bursts(h, cfg, l), e, b, m),
{
    let p = bursts(h, cfg, l);
    let o = e.steps.len() as int;
    reveal(sends_ok);
    assert forall|r: LdRun, xs: Seq<Act>, v: int, f: Seq<Act>| #[trigger] at_datagram(h, cfg, l, r, o, b, xs, m, v, f) && r.grew(e) implies p(f, xs[v]) by {
        assert(starts_at(h, r, true, o, b, xs, m) && even(h, r, o, b) && polls_on(r, o) && owed_by(h, b, r.at(o)) && (forall|i: int|
            0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent)) by {
            reveal(polls_from);
            reveal(datagrams);
        }
        assert(r.at(o) == e.now_state()) by {
            reveal(LdRun::grew);
            assert(r.steps.take(o) =~= e.steps);
        }
        lemma_burst_act(h, cfg, l, r, o, b, xs, m, v, f);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// Of the whole lives at the end of a run: each datagram with a packet in flight is within the burst limit or is the probe of a PTO, of
/// a client of however many addresses.
#[verifier::spinoff_prover]
pub proof fn lemma_burst_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        burst_fits(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    let l = ms[j];
    let p = bursts(h, cfg, l);
    assert(unweighed(p)) by {
        assert forall|a: Seq<Act>, y: Act| (y matches Act::Sent { ps, .. } ==> all_close(ps)) implies #[trigger] p(a, y) by {
            if let Act::Sent { at, ps, .. } = y {
                lemma_close_weightless(h, at as int, ps);
            }
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] sends_owed(h, cfg, l, p, run, units, i, j) by {
        if let Unit::Transmit { slot, .. } = units[i] {
            let w = led_of(run, units, i).0;
            if w.who[slot] == j && w.who.contains_key(slot) && run[i].slots[slot].q.h3s.conn.v_phase_spec() is Open {
                lemma_tps_upto(h, cfg, ms, run, units, i, n);
                lemma_spent_upto(h, cfg, ms, run, units, i, slot);
                lemma_burst_sends_ok(h, cfg, l, run[i].slots[slot].q.h3s.conn.ld, whole_of(run, units, i)[j], run[i].slots[slot].addrs);
            }
        }
    }
    lemma_each_upto(h, cfg, ms, p, run, units, n, j);
    reveal(each_act);
    assert forall|i: int| 0 <= i < l.acts.len() implies burst_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(p(l.acts.take(i), l.acts[i]));
    }
}

} // verus!
