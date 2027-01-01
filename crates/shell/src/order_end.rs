//! `order_done::done` goes on through every transmit of a connection that stops being open, and of one that has: what it sends while open is
//! above every number that a frame named (`order_run`), and a close is not padded, so no packet of it counts (RFC 9002 §2).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ending_home::lemma_ending_split;
use crate::exact::*;
use crate::home_end::*;
use crate::home_rtt::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::order_done::*;
use crate::order_run::lemma_risen_tail;
use crate::paths_all::{dg_held, open_carried};
use crate::paths_carry::{carried, lemma_ledger_at};
use crate::paths_fits_run::{carried_views, lemma_ended_from, lemma_view, told_view};
use crate::paths_met_run::lemma_woven_flights;
use crate::paths_packet::{ledger, view_all};
use crate::paths_quiet::{lemma_woven_tail, still_shut};
use crate::paths_run::{flat, open_led};
use crate::recs::{all_close, closes_from, flights, tied};
use crate::recovered::{chain_of, Rec};
use crate::ruling::risen;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
use quic::route::ConnId;

verus! {

/// A datagram that only closes has no packet that counts.
proof fn lemma_close_risen(h: Seq<Ev>, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } && all_close(ps),
    ensures
        risen(h, a, seq![y]),
{
    let (e, z) = (seq![y], Seq::<Act>::empty());
    assert(e.drop_last() =~= z);
    assert(pkts(h, z) == Seq::<Pkt>::empty());
    reveal(risen);
    assert forall|j: int| 0 <= j < pkts(h, e).len() implies !(#[trigger] pkts(h, e)[j]).counts by {
        let (at, ps) = (y->Sent_at, y->Sent_ps);
        let m = ps.map_values(|p: quic::datagram::SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p));
        assert(pkts(h, e) == pkts(h, z) + m);
        assert(pkts(h, e)[j] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[j]));
        assert(ps[j].padding == 0);
        assert(!eliciting(ps[j].frames)) by {
            assert forall|i: int| 0 <= i < ps[j].frames.len() implies !ack_eliciting(spec_frame_type(#[trigger] ps[j].frames[i])) by {
                assert(ps[j].frames[i] is ConnectionClose);
            }
        }
    }
}

/// So closes leave nothing decided undone.
proof fn lemma_done_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        done(h, cfg, l, b),
        forall|v: int| 0 <= v < xs.len() ==> ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)),
    ensures
        done(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let (u, y) = (xs.drop_last(), xs.last());
        assert forall|v: int| 0 <= v < u.len() implies ((#[trigger] u[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(u[v] == xs[v]);
        }
        lemma_done_closes(h, cfg, l, b, u);
        let p = put_all(b, u);
        assert(y == xs[xs.len() - 1]);
        assert(put_all(b, xs) == p.push(y));
        lemma_close_risen(h, p, y);
        lemma_done_sent(h, cfg, l, p, y);
    }
}

/// The datagrams that a transmit sent before it ended its connection, woven with recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_done_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
            &&& tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
        done(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            done(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let zs = xs.take(y.n - w.ls[j].acts.len());
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let (r, m) = (y.r, y.addrs);
    assert(run[i].slots.contains_key(c)) by {
        reveal(server_ok_run);
        lemma_unit_at(h, cfg, run, units, i);
    }
    lemma_view(h, cfg, ls, run, units, i, c);
    lemma_ended_from(h, cfg, ls, run, units, i, c, y);
    assert(starts_at(h, r, true, o, b, zs, m)) by {
        reveal(crate::paths_fits::paths_from);
    }
    assert forall|v: int| 0 <= v < zs.len() implies flat(#[trigger] zs[v]) by {
        assert(zs[v] == xs[v]);
    }
    lemma_woven_tail(h, r, m, true, o, b, zs);
    let t = choose|t: Seq<Act>| #[trigger] still_shut(t) && woven(r, m, true, o, b, zs) == b + t;
    lemma_woven_flights(h, r, m, true, o, b, zs);
    lemma_ledger_at(h, cfg, run, units, i, c);
    assert(view_all(h, cfg, l, b, e.now_state(), m)) by {
        reveal(crate::paths_carry::carried);
        assert(open_led(run, units, i, c));
        reveal(carried_views);
    }
    assert(r.at(o) == e.now_state() && r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
    }
    assert(0 <= o <= r.steps.len() && tied(sents(r.steps), flights(h, b) + flights(h, zs), m)) by {
        reveal(starts_at);
    }
    assert(flights(h, b + t) == flights(h, b) + flights(h, zs));
    assert(sents(e.steps).len() == flights(h, b).len()) by {
        reveal(ledger);
        reveal(tied);
        assert(e.steps.take(o) =~= e.steps);
    }
    assert(r.steps.take(o) =~= e.steps);
    lemma_risen_tail(h, cfg, l, b, t, r, o, m, m);
    assert forall|v: int| 0 <= v < t.len() implies !((#[trigger] t[v]) is Opened) by {}
    lemma_done_unopened(h, cfg, l, b, t);
}

/// A transmit of a connection that is not open after it keeps `done`.
#[verifier::spinoff_prover]
pub proof fn lemma_done_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        done(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        done(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let y = lemma_ending_split(h, cfg, run, units, i, c);
        let k = if y.n <= m { 0int } else { y.n - m };
        let g = if y.n <= m { b } else { woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs.take(k)) };
        if y.n > m {
            lemma_done_ended(h, cfg, ls, run, units, i, c, y);
        }
        let us = xs.skip(k);
        assert(xs.skip(0) =~= xs);
        assert(whole_of(run, units, i + 1)[j] == put_all(g, us));
        assert forall|v: int| 0 <= v < us.len() implies ((#[trigger] us[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(us[v] == xs[k + v]);
            assert(quit_act(xs[k + v]));
        }
        lemma_done_closes(h, cfg, l, g, us);
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        lemma_unit_at(h, cfg, run, units, i);
        assert(!ends_here(old, u, new, w2, j)) by {
            if ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(ending_unit);
            }
        }
        assert(!(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)) by {
            lemma_leads(old, u, new, w, w2, h, c);
        }
        lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(xs[v] == w2.ls[j].acts[m + v]);
            reveal(closes_from);
        }
        lemma_done_closes(h, cfg, l, b, xs);
    }
}

} // verus!
