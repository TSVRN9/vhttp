//! What `home_judged::judged_all` leaves open where a datagram is sent (row mm-persist-all, docs/areas/cl-persist.md): a packet that is no
//! probe goes only with no lost batch waiting (`lemma_no_wait`), and a number that the judging prefix's ACK frames named
//! stands between no pair it judged. What stays is the space given up.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_judged::{awaited, lemma_judged_facts, fated, heard_between, judged_all, judged_in_run, seen_in_run};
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
pub proof fn lemma_no_wait(r: LdRun, i: int, x: Pkt, y: Pkt)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        !lost_pending(r.at(i).v),
        awaited(r, i, x, y),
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

/// With no lost record waiting, a pair that a prefix of the acts judged is persisted, or its space was given up: what the prefix's ACK
/// frames named does not stand between the two (`master::persistent_judged`), and the acts skip no number (`home_told.rs`).
#[verifier::spinoff_prover]
pub proof fn lemma_judged_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr)
    requires
        judged_all(h, cfg, l, a, r, i, x),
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
    hide(heard_between);
    hide(tls);
    hide(pkts);
    hide(no_gap);
    assert(fated(h, cfg, l, a, r, i, n, to, p, q, x)) by {
        reveal(judged_all);
    }
    lemma_judged_facts(h, cfg, l, a.take(n), to, p, q);
    lemma_unnamed(h, a, n, p, q);
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    if awaited(r, i, y, z) {
        lemma_no_wait(r, i, y, z);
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
    !lost_pending(r.now_state().v) ==> forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q)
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
    hide(seen_in_run);
    hide(persisted);
    hide(pkts);
    hide(no_gap);
    assert(ld_ok(r) && judged_all(h, cfg, l, a, r, r.steps.len() as int, x));
    if !lost_pending(r.now_state().v) {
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
/// seen is persisted or of a space given up.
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
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, r) = (w.ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld);
    lemma_slot_judged(h, cfg, run, units, k, c, x);
    lemma_no_gap_upto(h, cfg, run, units, k, j);
    lemma_counted_now(h, cfg, l, a, r, x);
}

/// The run refuses a history that leaves a pair seen uncounted: at the open slot of a life whose client stayed, no lost record waiting,
/// no such run has a pair neither persisted nor of a space given up (row mm-persist-all, over a run).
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
            &&& !lost_pending(v.v)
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
