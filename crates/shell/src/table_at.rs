//! The bound on the record table between the datagrams of a transmit (`home_owed::lemma_tracked_tied` at a view): each packet sent adds a
//! record, and acts that send it have it outstanding. The glue may close for a full table after any of them (`conn_table_stuck`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::decided::agrees;
use crate::home_owed::{held_tied, lemma_tracked_tied};
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::home_rtt::tps_as;
use crate::judged_run::*;
use crate::late::{given_too, lemma_given_add, lemma_given_on};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::strip::strip;
use quictls::qsg::recs::lemma_rec_transmit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::MAX_RECORDS;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rec_has_backlog;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::holds;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{absent, lemma_absent};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// What the acts `a` decided, loss recovery still holds none of after `j` steps, if it held none after `i`.
proof fn lemma_decided_on(a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        quic::api_spec::ld_run::ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        agrees(a, r, i),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] crate::decided::decided(a, k, pn) ==> !holds(r.at(j).fl[sp(k)], pn),
{
    assert forall|k: PacketKind, pn: u64| #[trigger] crate::decided::decided(a, k, pn) implies !holds(r.at(j).fl[sp(k)], pn) by {
        assert(absent(r, i, k, pn)) by {
            reveal(agrees);
        }
        lemma_absent(r, i, j, k, pn);
    }
}

/// Datagrams sent decide nothing.
proof fn lemma_decided_sends(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] crate::decided::decided(a + xs, k, pn) ==> crate::decided::decided(a, k, pn),
{
    assert forall|k: PacketKind, pn: u64| #[trigger] crate::decided::decided(a + xs, k, pn) implies crate::decided::decided(a, k, pn) by {
        let b = a + xs;
        if is_acked(b, k, pn) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            if i >= a.len() {
                assert(b[i] == xs[i - a.len()]);
            }
            assert(b[i] == a[i]);
        }
        if is_lost(b, k, pn) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
            if i >= a.len() {
                assert(b[i] == xs[i - a.len()]);
            }
            assert(b[i] == a[i]);
        }
    }
}

/// An open state of a transmit grew from each before it.
#[verifier::spinoff_prover]
pub proof fn lemma_grew_between(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, lo: int, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        0 <= lo <= m <= new.hist.len() - old.hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
    ensures
        chain[lo].h3s.conn.v_phase_spec() is Open,
        chain[m].h3s.conn.ld.grew(chain[lo].h3s.conn.ld),
    decreases m,
{
    crate::recs::lemma_chain_grew(old, c, now, new, chain, paths, m);
    if lo == m {
        let a = chain[m].h3s.conn;
        quic::api_spec::ld_run::lemma_by_refl(a.ld, arbitrary());
        reveal(quic::api_spec::ld_run::ld_by);
    } else {
        let k = m - 1;
        crate::recs::lemma_chain_grew(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        lemma_rec_transmit(chain[k], now, chain[m], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        lemma_grew_between(old, c, now, new, chain, paths, lo, k);
        quic::api_spec::ld_run::lemma_grew_trans(chain[lo].h3s.conn.ld, chain[k].h3s.conn.ld, chain[m].h3s.conn.ld);
    }
}

/// A list one but for recovery's with `b` and the first `lo` of `xs`, then the rest of them, sent what `b` and `xs` did.
proof fn lemma_flights_tail(h: Seq<Ev>, g: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, lo: int)
    requires
        0 <= lo <= xs.len(),
        strip(g) == strip(b + xs.take(lo)),
    ensures
        flights(h, g + xs.subrange(lo, xs.len() as int)) == flights(h, b + xs),
{
    let zs = xs.subrange(lo, xs.len() as int);
    crate::woven::lemma_strip_cat(g, zs);
    crate::woven::lemma_strip_cat(b + xs.take(lo), zs);
    assert(b + xs.take(lo) + zs =~= b + xs);
    crate::judged_run::lemma_flights_strip(h, g + zs);
    crate::judged_run::lemma_flights_strip(h, b + xs);
}

/// What stands in `g` and the datagrams after it, past `a`, discards nothing.
proof fn lemma_tail_tame(a: Seq<Act>, g: Seq<Act>, zs: Seq<Act>)
    requires
        a.is_prefix_of(g),
        forall|i: int| a.len() <= i < g.len() ==> crate::settling::tame(#[trigger] g[i]),
        forall|i: int| 0 <= i < zs.len() ==> (#[trigger] zs[i]) is Sent,
    ensures
        a + (g + zs).skip(a.len() as int) == g + zs,
        forall|i: int| 0 <= i < (g + zs).skip(a.len() as int).len() ==> crate::settling::tame(#[trigger] (g + zs).skip(a.len() as int)[i]),
{
    let t = (g + zs).skip(a.len() as int);
    assert(a + t =~= g + zs);
    assert forall|i: int| 0 <= i < t.len() implies crate::settling::tame(#[trigger] t[i]) by {
        if a.len() + i < g.len() {
            assert(t[i] == g[a.len() + i]);
        } else {
            assert(t[i] == zs[a.len() + i - g.len()]);
            assert(zs[a.len() + i - g.len()] is Sent);
        }
    }
}

/// At any point of a transmit at which the connection is open with its queue of losses and acknowledgements empty, it holds no more
/// records than its acts have outstanding: the list `g` of them after `lo` datagrams, and the datagrams sent since.
#[verifier::spinoff_prover]
pub proof fn lemma_tracked_chain(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, gs: Seq<Seq<nat>>, g: Seq<Act>, lo: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        tps_as(led_of(run, units, n).0, ls),
        led_of(run, units, n).0.who.contains_key(c),
        0 <= lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
        // `g` is the view's whole list, with what recovery did for the first `lo` datagrams
        ({
            let (j, ys) = (led_of(run, units, n).0.who[c], sent_acts(run[n].hist.len() as int, run[n].slots[c].q, chain[m], m, gs));
            let (a, b, e) = (whole_of(run, units, n)[j], led_of(run, units, n).0.ls[j].acts, chain[lo].h3s.conn.ld);
            &&& a.is_prefix_of(g)
            &&& forall|i: int| a.len() <= i < g.len() ==> crate::settling::tame(#[trigger] g[i])
            &&& strip(g) == strip(b + ys.take(lo))
            &&& chain[lo].h3s.conn.v_phase_spec() is Open ==> agrees(g, e, e.steps.len() as int)
        }),
        !rec_has_backlog(chain[m].h3s.conn.ld.now_state().v),
    ensures
        ({
            let (j, v) = (led_of(run, units, n).0.who[c], chain[m].h3s.conn.ld.now_state().v);
            &&& 0 <= j < ls.len()
            &&& v.space_count[0] + v.space_count[1] + v.space_count[2] <= tracked(h, cfg, ls[j], g + sent_acts(
                run[n].hist.len() as int, run[n].slots[c].q, chain[m], m, gs).subrange(lo, m))
        }),
        // the same list against the connection's recovery
        ({
            let aa = g + sent_acts(run[n].hist.len() as int, run[n].slots[c].q, chain[m], m, gs).subrange(lo, m);
            let r = chain[m].h3s.conn.ld;
            &&& ld_ok(r)
            &&& tied(quic::api_spec::ld_run::sents(r.steps), flights(h, aa), run[n].slots[c].addrs)
            &&& r.now_state().v.space_gen == run[n].slots[c].q.h3s.conn.ld.now_state().v.space_gen
        }),
{
    hide(server_ok_run);
    let (w, fs, old, new) = (led_of(run, units, n).0, whole_of(run, units, n), run[n], run[n + 1]);
    let j = w.who[c];
    let (p, q, a, b) = (old.slots[c].q, chain[m], fs[j], w.ls[j].acts);
    let xs = sent_acts(old.hist.len() as int, p, q, m, gs);
    lemma_led_recs(h, cfg, run, units, n);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, n);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, n);
    crate::home_pto::lemma_view_in(h, cfg, run, units, n);
    crate::home_pto::lemma_view_in(h, cfg, run, units, n + 1);
    crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, n);
    assert(0 <= j < w.ls.len() && j < ls.len() && ls[j].tp == w.ls[j].tp) by {
        assert(w.ls[j].tp == ls[j].tp);
    }
    assert(sends_chain(old, c, now, new, chain, paths) && old.hist.is_prefix_of(new.hist) && now == old.last_now) by {
        reveal(server_ok_run);
    }
    // the chain's connection is the view's, grown
    assert(p.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::rec_at::rec_at(p.h3s.conn, now)) by {
        assert(conn_rec(old.hist, b, p.h3s.conn, old.slots[c].addrs, old.last_now));
        reveal(conn_rec);
    }
    crate::recs::lemma_chain_grew(old, c, now, new, chain, paths, m);
    crate::home_rtt::lemma_tally_use(h, cfg, ls, old, w, fs, c);
    assert(conn_rec(old.hist, b, p.h3s.conn, old.slots[c].addrs, old.last_now));
    assert(acts_rec(old.hist, b));
    assert(b.take(b.len() as int) =~= b);
    assert(acts_in(old.hist, b)) by {
        assert forall|i: int, at: int| 0 <= i < b.len() && #[trigger] takes(b[i], at) implies 0 <= at < old.hist.len() by {
            lemma_owned_in(old, w, j);
        }
    }
    lemma_conn_rec_on(old.hist, new.hist, b, b, p, p, old.slots[c].addrs, old.slots[c].addrs, now, now);
    lemma_acts_on(old.hist, new.hist, b, b);
    lemma_rec_chain(old, c, now, new, chain, paths, b, gs, m);
    let bb = b + xs;
    let r = q.h3s.conn.ld;
    assert(rec_told(new.hist, bb, r, old.slots[c].addrs, bb.len() as int)) by {
        reveal(conn_rec);
    }
    assert(bb.take(bb.len() as int) =~= bb);
    let zs = xs.subrange(lo, m);
    let aa = g + zs;
    lemma_flights_on(new.hist, h, bb, bb);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_flights_cat(h, a, xs);
    lemma_flights_cat(h, b, xs);
    assert(flights(h, a + xs) == flights(h, bb));
    lemma_flights_tail(h, g, b, xs, lo);
    let (i0, i1) = (p.h3s.conn.ld.steps.len() as int, r.steps.len() as int);
    assert(r.at(i0) == p.h3s.conn.ld.now_state() && i0 <= i1) by {
        reveal(LdRun::grew);
        if i0 > 0 {
            assert(r.steps.take(i0)[i0 - 1] == p.h3s.conn.ld.steps[i0 - 1]);
        }
    }
    assert(r.at(i1) == r.now_state());
    assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]) is Sent && crate::settling::tame(xs[i]) by {}
    let t = aa.skip(a.len() as int);
    lemma_tail_tame(a, g, zs);
    assert(given_too(h, cfg, ls[j], aa, r.at(i0))) by {
        lemma_given_add(h, cfg, ls[j], a, t, r.at(i0));
    }
    lemma_given_on(h, cfg, ls[j], aa, r, i0, i1);
    // `chain[m]` grew from `chain[lo]`, where `g` agrees
    lemma_grew_between(old, c, now, new, chain, paths, lo, m);
    let e = chain[lo].h3s.conn.ld;
    let ie = e.steps.len() as int;
    crate::judged_run::lemma_agrees_grew(g, e, r);
    lemma_decided_on(g, r, ie, i1);
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {}
    lemma_decided_sends(g, zs);
    assert(held_tied(h, cfg, ls[j], aa, r, old.slots[c].addrs)) by {
        reveal(given_too);
    }
    assert(p.h3s.conn.v_phase_spec() is Open);
    let x = crate::recovered::Rec { r: p.h3s.conn.ld, addrs: old.slots[c].addrs, n: 0 };
    crate::home_end::lemma_chain_on(old, c, now, new, chain, paths, 0, x, m);
    quic::api_spec::ld_fits::lemma_polls_gen(p.h3s.conn.ld, r);
    lemma_tracked_tied(h, cfg, ls[j], aa, r, old.slots[c].addrs);
}

} // verus!
