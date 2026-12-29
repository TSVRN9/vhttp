//! What `home_judged::judged_all` leaves open where a datagram is sent (row mm-persist-all, docs/areas/cl-persist.md): a packet that is no
//! probe goes only with no lost batch waiting (`lemma_no_wait`), and a number that the judging prefix's ACK frames named
//! stands between no pair it judged. What stays is the space given up, and a `max_ack_delay` raised after the judgment (`mad_held`),
//! which `params_first` rules out (`lemma_params_held`), as does a client's `max_ack_delay` of at most 25 ms (`lemma_small_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_judged::{awaited, lemma_judged_facts, fated, heard_between, judged_all, judged_in_run, mad_raised, mad_then, seen_in_run};
use crate::home_judged_life::{judged_by, lemma_judged_upto};
use crate::home_rtt::{stayed, tps_as};
use crate::home_told::{heard_ack, lemma_heard_named, lemma_no_gap_upto, no_gap};
use crate::exact::led_of;
use crate::judged_run::lemma_pkts_cat;
use crate::woven::whole_of;
use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{lost_pending, rec_inv, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::lemma_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::lemma_ld_init_fit;
use quic::api_spec::ld_run::{LdAct, LdRun};
use quic::route::ConnId;
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use tls::server::{spec_on_crypto, spec_rank, theorem_event_discipline};

verus! {

/// With no lost record waiting, a pair waits in a batch only if its space was given up: the batch is stale then.
#[verifier::spinoff_prover]
pub proof fn lemma_no_wait(r: LdRun, i: int, x: Pkt, y: Pkt, mad: u64)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        !lost_pending(r.at(i).v),
        awaited(r, i, x, y, mad),
    ensures
        given_up(r.at(i), x.k),
{
    if i == 0 {
        lemma_ld_init_fit(r.first);
    } else {
        lemma_fit(r, i - 1);
    }
    assert(rec_inv(r.at(i).v)) by {
        reveal(ld_fit);
    }
    let b = r.at(i).v.backlog[0];
    assert(b.lost && b.space == sp(x.k));
    assert(b.space < 3 && b.gen <= r.at(i).v.space_gen[b.space as int]);
}

proof fn lemma_params_cat(a: Seq<SpecTlsEvent>, e: Seq<SpecTlsEvent>)
    ensures
        (forall|i: int| 0 <= i < e.len() ==> !((#[trigger] e[i]) is PeerParams)) ==> peer_params(a + e) == peer_params(a),
        peer_params(a + e) is Some ==> peer_params(a) is Some || exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]) is PeerParams,
    decreases e.len(),
{
    if e.len() == 0 {
        assert(a + e =~= a);
    } else {
        let f = e.drop_last();
        lemma_params_cat(a, f);
        assert((a + e).drop_last() =~= a + f);
        assert((a + e).last() == e.last());
        assert(forall|i: int| 0 <= i < f.len() ==> #[trigger] f[i] == e[i]);
    }
}

/// One call of TLS: parameters once given leave it past its ClientHello phases, where it gives none.
#[verifier::spinoff_prover]
proof fn lemma_params_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        peer_params(tls(h, cfg, l, a.drop_last()).1) is Some ==> spec_rank(tls(h, cfg, l, a.drop_last()).0.phase) <= 1,
    ensures
        peer_params(tls(h, cfg, l, a).1) is Some ==> spec_rank(tls(h, cfg, l, a).0.phase) <= 1,
        peer_params(tls(h, cfg, l, a.drop_last()).1) is Some ==> peer_params(tls(h, cfg, l, a).1) == peer_params(tls(h, cfg, l, a.drop_last()).1),
{
    hide(spec_on_crypto);
    let (s, ev, stop) = tls(h, cfg, l, a.drop_last());
    if let Act::Tls { level, data, rand } = a.last() {
        if stop is None {
            theorem_event_discipline(cfg.chains, l.tp, s, level, data, tls_rand(h, rand));
            if let Ok(e) = spec_on_crypto(cfg.chains, l.tp, s, level, data, tls_rand(h, rand)).1 {
                lemma_params_cat(ev, e);
            }
        }
    }
}

proof fn lemma_params_phase(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        peer_params(tls(h, cfg, l, a).1) is Some ==> spec_rank(tls(h, cfg, l, a).0.phase) <= 1,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_params_phase(h, cfg, l, a.drop_last());
        lemma_params_step(h, cfg, l, a);
    }
}

/// The client's transport parameters, once in, stay as they are over all of a life.
pub proof fn lemma_params_stay(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        peer_params(tls(h, cfg, l, a).1) is Some,
    ensures
        peer_params(tls(h, cfg, l, a + b).1) == peer_params(tls(h, cfg, l, a).1),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_params_stay(h, cfg, l, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_params_phase(h, cfg, l, (a + b).drop_last());
        lemma_params_step(h, cfg, l, a + b);
    }
}

/// Each ack-eliciting packet of the acts `a` left after the client's transport parameters were in. NOT true of every life of the server: a
/// HelloRetryRequest is an ack-eliciting Initial packet that leaves before them (docs/rca/2026-12-28-params-after-a-retry.md). Of the
/// other lives it is not proved (carryover mm-persist-all).
pub open spec fn params_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int, i: int| 0 <= n <= a.len() && 0 <= i < pkts(h, a.take(n)).len() && (#[trigger] pkts(h, a.take(n))[i]).eliciting ==> peer_params(
        tls(h, cfg, l, a.take(n)).1,
    ) is Some
}

/// No `max_ack_delay` was raised after a prefix of the acts judged a pair.
pub open spec fn mad_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) ==> !mad_raised(h, cfg, l, a, n)
}

/// Where each ack-eliciting packet left after the client's parameters were in, no `max_ack_delay` is raised after a pair is judged.
#[verifier::spinoff_prover]
pub proof fn lemma_params_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        params_first(h, cfg, l, a),
    ensures
        mad_held(h, cfg, l, a),
{
    hide(judged_in_run);
    hide(tls);
    hide(pkts);
    hide(peer_params);
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) implies !mad_raised(h, cfg, l, a, n) by {
        let b = a.take(n);
        lemma_judged_facts(h, cfg, l, b, to, p, q);
        assert(pkts(h, b)[q].eliciting);
        assert(b + a.skip(n) =~= a);
        lemma_params_stay(h, cfg, l, b, a.skip(n));
    }
}

/// ... nor where the client's `max_ack_delay` is no greater than the default of 25 ms (RFC 9000 §18.2).
#[verifier::spinoff_prover]
pub proof fn lemma_small_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        their_mad(tls(h, cfg, l, a).1) <= 25000,
    ensures
        mad_held(h, cfg, l, a),
{
    hide(judged_in_run);
    hide(tls);
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) implies !mad_raised(h, cfg, l, a, n) by {
        let b = a.take(n);
        assert(b + a.skip(n) =~= a);
        if peer_params(tls(h, cfg, l, b).1) is Some {
            lemma_params_stay(h, cfg, l, b, a.skip(n));
        }
    }
}

/// With no lost record waiting, a pair that a prefix of the acts judged is persisted, or its space was given up: what the prefix's ACK
/// frames named does not stand between the two (`master::persistent_judged`), and the acts skip no number (`home_told.rs`).
#[verifier::spinoff_prover]
pub proof fn lemma_judged_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr)
    requires
        judged_all(h, cfg, l, a, r, i, x),
        mad_held(h, cfg, l, a),
        ld_ok(r),
        0 <= i <= r.steps.len(),
        !lost_pending(r.at(i).v),
        no_gap(pkts(h, a)),
    ensures
        forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) ==> persisted(h, a, to, p, q) || given_up(r.at(i), pkts(h, a)[p].k),
{
    hide(judged_in_run);
    hide(persisted);
    hide(tls);
    hide(pkts);
    hide(no_gap);
    assert forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) implies persisted(h, a, to, p, q) || given_up(r.at(i), pkts(h, a)[p].k) by {
        let n = choose|n: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q);
        lemma_counted_pair(h, cfg, l, a, r, i, x, n, to, p, q);
    }
}

/// ... of one pair, judged by the first `n` acts.
#[verifier::spinoff_prover]
proof fn lemma_counted_pair(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr, n: int, to: Addr, p: int, q: int)
    requires
        judged_all(h, cfg, l, a, r, i, x),
        mad_held(h, cfg, l, a),
        ld_ok(r),
        0 <= i <= r.steps.len(),
        !lost_pending(r.at(i).v),
        no_gap(pkts(h, a)),
        0 < n <= a.len(),
        judged_in_run(h, cfg, l, a.take(n), to, p, q),
    ensures
        persisted(h, a, to, p, q) || given_up(r.at(i), pkts(h, a)[p].k),
{
    hide(judged_in_run);
    hide(persisted);
    hide(mad_raised);
    hide(mad_then);
    hide(heard_between);
    hide(tls);
    hide(pkts);
    hide(no_gap);
    assert(fated(h, cfg, l, a, r, i, n, to, p, q, x)) by {
        reveal(judged_all);
    }
    assert(!mad_raised(h, cfg, l, a, n));
    lemma_judged_facts(h, cfg, l, a.take(n), to, p, q);
    lemma_unnamed(h, a, n, p, q);
    let (y, z, then) = (pkts(h, a)[p], pkts(h, a)[q], mad_then(h, cfg, l, a, n));
    if awaited(r, i, y, z, then) {
        lemma_no_wait(r, i, y, z, then);
    }
}

/// Two packets of the first `n` acts that no ACK frame of those names a number between: none such is heard of them.
#[verifier::spinoff_prover]
proof fn lemma_unnamed(h: Seq<Ev>, a: Seq<Act>, n: int, p: int, q: int)
    requires
        0 <= n <= a.len(),
        0 <= p < q < pkts(h, a.take(n)).len(),
        pkts(h, a.take(n))[p].k == pkts(h, a.take(n))[q].k,
        !named_between(h, a.take(n), p, q),
        no_gap(pkts(h, a)),
    ensures
        !heard_between(a.take(n), pkts(h, a)[p], pkts(h, a)[q]),
{
    hide(pkts);
    hide(named_between);
    hide(no_gap);
    let b = a.take(n);
    assert(b + a.skip(n) =~= a);
    lemma_pkts_cat(h, b, a.skip(n));
    assert(pkts(h, b)[p] == pkts(h, a)[p] && pkts(h, b)[q] == pkts(h, a)[q]);
    if heard_between(b, pkts(h, a)[p], pkts(h, a)[q]) {
        let k = pkts(h, a)[p].k;
        let pn = choose|pn: u64| #[trigger] heard_ack(b, k, pn) && pkts(h, a)[p].pn < pn < pkts(h, a)[q].pn;
        lemma_heard_named(h, b, a.skip(n), k, pn, p, q);
    }
}

/// What the open slot of a view owes of the pairs seen, its history `r` and its life's acts `a`.
pub open spec fn counted_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun) -> bool {
    mad_held(h, cfg, l, a) && !lost_pending(r.now_state().v) ==> forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q)
        ==> persisted(h, a, to, p, q) || given_up(r.now_state(), pkts(h, a)[p].k)
}

/// `lemma_judged_counted` at the history's own end, of what `lemma_judged_upto` gives.
#[verifier::spinoff_prover]
proof fn lemma_counted_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr)
    requires
        judged_by(h, cfg, l, a, r, x),
        no_gap(pkts(h, a)),
    ensures
        counted_open(h, cfg, l, a, r),
{
    hide(mad_held);
    hide(seen_in_run);
    hide(persisted);
    hide(pkts);
    hide(no_gap);
    assert(ld_ok(r) && judged_all(h, cfg, l, a, r, r.steps.len() as int, x));
    if mad_held(h, cfg, l, a) && !lost_pending(r.now_state().v) {
        lemma_judged_counted(h, cfg, l, a, r, r.steps.len() as int, x);
    }
}

/// `lemma_judged_upto` for one open slot.
#[verifier::spinoff_prover]
proof fn lemma_slot_judged(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        judged_by(h, cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q.h3s.conn.ld, x),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    assert(tps_as(w, w.ls));
    lemma_judged_upto(h, cfg, w.ls, run, units, k, w.who[c], x);
}

/// Row mm-persist-all over a run: at a view, of the open slot of a life whose client stayed, with no lost record waiting in it, every pair
/// seen is persisted or of a space given up. `mad_held` stays a premise: a life that was asked to retry may break it, its client's parameters
/// coming between a pair's judgment and the end of its lost batch with a `max_ack_delay` above the default (docs/areas/cl-persist.md).
#[verifier::spinoff_prover]
pub proof fn lemma_counted_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        counted_open(h, cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q.h3s.conn.ld),
        // ... and its premise holds of such lives:
        ({
            let (l, a) = (led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            params_first(h, cfg, l, a) || their_mad(tls(h, cfg, l, a).1) <= 25000 ==> mad_held(h, cfg, l, a)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, r) = (w.ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld);
    lemma_slot_judged(h, cfg, run, units, k, c, x);
    lemma_no_gap_upto(h, cfg, run, units, k, j);
    lemma_counted_now(h, cfg, l, a, r, x);
    if params_first(h, cfg, l, a) {
        lemma_params_held(h, cfg, l, a);
    }
    if their_mad(tls(h, cfg, l, a).1) <= 25000 {
        lemma_small_held(h, cfg, l, a);
    }
}

/// The run refuses a history that leaves a pair seen uncounted: at the open slot of a life whose client stayed, no lost record waiting and
/// no `max_ack_delay` raised since, no such run has a pair neither persisted nor of a space given up (row mm-persist-all, over a run).
#[verifier::spinoff_prover]
pub proof fn lemma_uncounted_pair_rejects(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, to: Addr,
    p: int, q: int)
    requires
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (l, a) = (led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            let v = run[k].slots[c].q.h3s.conn.ld.now_state();
            &&& mad_held(h, cfg, l, a) && !lost_pending(v.v)
            &&& seen_in_run(h, cfg, l, a, to, p, q)
            &&& !persisted(h, a, to, p, q) && !given_up(v, pkts(h, a)[p].k)
        }),
    ensures
        !server_ok_run(h, cfg, run, units),
{
    if server_ok_run(h, cfg, run, units) {
        lemma_counted_upto(h, cfg, run, units, k, c, x);
    }
}

} // verus!
