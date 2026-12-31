//! What `home_judged::judged_all` leaves open where a datagram is sent (row mm-persist-all, docs/areas/cl-persist.md): a packet that is no
//! probe goes only with no lost batch waiting (`lemma_no_wait`), and a number that the judging prefix's ACK frames named
//! stands between no pair it judged. What stays is the space given up.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_judged::{awaited, lemma_judged_facts, fated, heard_between, judged_all, judged_in_run, seen_in_run};
use crate::home_told::{heard_ack, lemma_heard_named, no_gap};
use crate::judged_run::lemma_pkts_cat;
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
        forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) ==> persisted(h, a, to, p, q) || pkts(h, a)[p].k is OneRtt && given_up(r.at(i), pkts(h, a)[p].k),
{
    hide(judged_in_run);
    hide(persisted);
    hide(tls);
    hide(pkts);
    hide(no_gap);
    assert forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) implies persisted(h, a, to, p, q) || pkts(h, a)[p].k is OneRtt && given_up(r.at(i), pkts(h, a)[p].k) by {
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
        persisted(h, a, to, p, q) || pkts(h, a)[p].k is OneRtt && given_up(r.at(i), pkts(h, a)[p].k),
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
        let (t, pn) = choose|t: int, pn: u64| 0 <= t <= b.len() && #[trigger] heard_ack(b.take(t), k, pn) && pkts(h, a)[p].pn < pn < pkts(h, a)[q].pn
            && !is_lost(b.take(t), k, pkts(h, a)[p].pn);
        lemma_heard_named(h, b, a.skip(n), t, k, pn, p, q);
    }
}

} // verus!
