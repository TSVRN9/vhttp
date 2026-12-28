//! What `home_judged::judged_all` leaves open where a datagram is sent (row mm-persist-all, docs/areas/cl-persist.md): a packet that is no
//! probe goes only with no lost batch waiting (`lemma_sent_open`, `lemma_no_wait`), and the client's `max_ack_delay` has not changed if each ack-eliciting packet left after its transport parameters
//! were in (`params_first`, `lemma_mad_kept`). The space given up stays, and so does a number named between the two, which some ACK frame of the
//! acts names (`lemma_judged_open`, `lemma_judged_named`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_judged::{awaited, fated, judged_all, judged_in_run, lemma_seen_lost, mad_anew, seen_in_run};
use crate::home_told::{lemma_between_named, no_gap, told_by_acks};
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
use quic::api_spec::ld_judged::{between, told};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::lemma_at;
use quic::api_spec::ld_run::{LdAct, LdRun};
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use tls::server::{spec_on_crypto, spec_rank, theorem_event_discipline};

verus! {

/// A packet that is no probe is sent only with no lost record waiting: the gate is shut while one does (`quic::api::recovery::cwnd_gate`,
/// RFC 9002 §7.6.2). A probe may go, which `act_ok::window_left` allows.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_open(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act matches LdAct::Sent { r, probe, .. } && !probe && r.size > 0,
    ensures
        !lost_pending(r.at(i).v),
{
    lemma_at(r, i);
}

/// With no lost record waiting, a pair waits in a batch only if its space was given up: the batch is stale then.
#[verifier::spinoff_prover]
pub proof fn lemma_no_wait(r: LdRun, i: int, x: Pkt, y: Pkt, mad: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !lost_pending(r.at(i).v),
        awaited(r, i, x, y, mad),
    ensures
        given_up(r.at(i), x.k),
{
    lemma_fit(r, i);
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

/// Each ack-eliciting packet of the acts `a` left after the client's transport parameters were in. NOT proved of the server's lives: of an
/// Initial packet it needs that quic puts a PING only in a probe (`conn::tx_probe`), which no ensures of quic says.
pub open spec fn params_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int, i: int| 0 <= n <= a.len() && 0 <= i < pkts(h, a.take(n)).len() && (#[trigger] pkts(h, a.take(n))[i]).eliciting ==> peer_params(
        tls(h, cfg, l, a.take(n)).1,
    ) is Some
}

/// The second packet of a pair judged is an ack-eliciting one.
#[verifier::spinoff_prover]
proof fn lemma_judged_eliciting(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, p: int, q: int)
    requires
        judged_in_run(h, cfg, l, b, to, p, q),
    ensures
        0 <= q < pkts(h, b).len(),
        pkts(h, b)[q].eliciting,
{
    hide(lost_together);
    hide(tls);
    hide(rtt);
    hide(their_mad);
    hide(est_of);
    hide(too_old);
    hide(pkts);
    hide(is_lost);
    hide(is_acked);
    hide(is_counted);
    hide(time_of);
    hide(quic::api::recovery::pc_duration);
}

/// ... and of a pair seen.
#[verifier::spinoff_prover]
proof fn lemma_seen_eliciting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: int, q: int)
    requires
        seen_in_run(h, cfg, l, a, to, p, q),
    ensures
        0 <= q < pkts(h, a).len(),
        pkts(h, a)[q].eliciting,
{
    hide(judged_in_run);
    hide(pkts);
    let n = choose|n: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q);
    let b = a.take(n);
    lemma_judged_eliciting(h, cfg, l, b, to, p, q);
    assert(b + a.skip(n) =~= a);
    lemma_pkts_cat(h, b, a.skip(n));
    assert(pkts(h, b)[q] == pkts(h, a)[q]);
}

/// No pair seen is excepted for another `max_ack_delay`.
#[verifier::spinoff_prover]
pub proof fn lemma_mad_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: int, q: int)
    requires
        params_first(h, cfg, l, a),
        seen_in_run(h, cfg, l, a, to, p, q),
    ensures
        !mad_anew(h, cfg, l, a, q),
{
    hide(seen_in_run);
    hide(tls);
    hide(pkts);
    hide(peer_params);
    lemma_seen_eliciting(h, cfg, l, a, to, p, q);
    assert forall|n: int| 0 <= n <= a.len() && q < pkts(h, #[trigger] a.take(n)).len() implies their_mad(tls(h, cfg, l, a.take(n)).1) == their_mad(
        tls(h, cfg, l, a).1,
    ) by {
        let b = a.take(n);
        assert(b + a.skip(n) =~= a);
        lemma_pkts_cat(h, b, a.skip(n));
        assert(pkts(h, b)[q] == pkts(h, a)[q]);
        assert(pkts(h, b)[q].eliciting);
        lemma_params_stay(h, cfg, l, b, a.skip(n));
    }
}

/// With no lost record waiting, a pair that `judged_all` speaks of is persisted, or its space was given up, or a number between was named.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr)
    requires
        judged_all(h, cfg, l, a, r, i, x),
        params_first(h, cfg, l, a),
        ld_ok(r),
        0 <= i < r.steps.len(),
        !lost_pending(r.at(i).v),
    ensures
        forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) ==> {
            let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
            persisted(h, a, to, p, q) || given_up(r.at(i), y.k) || between(told(r, i, y.k), y.pn, z.pn as int)
        },
{
    hide(seen_in_run);
    hide(persisted);
    hide(mad_anew);
    hide(awaited);
    hide(params_first);
    hide(tls);
    hide(pkts);
    reveal(judged_all);
    assert forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) implies {
        let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
        persisted(h, a, to, p, q) || given_up(r.at(i), y.k) || between(told(r, i, y.k), y.pn, z.pn as int)
    } by {
        assert(fated(h, cfg, l, a, r, i, to, p, q, x));
        lemma_mad_kept(h, cfg, l, a, to, p, q);
        let (y, z, mad) = (pkts(h, a)[p], pkts(h, a)[q], their_mad(tls(h, cfg, l, a).1));
        if awaited(r, i, y, z, mad) {
            lemma_no_wait(r, i, y, z, mad);
        }
    }
}

/// ... and where the history read as acknowledged only what the acts' ACK frames name, and the acts skip no number (`home_told.rs`), a
/// number between the two is one that such a frame named (`master::named_between`). Of all the acts `a`: the frame may have been read
/// after the pair was judged.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr)
    requires
        judged_all(h, cfg, l, a, r, i, x),
        params_first(h, cfg, l, a),
        ld_ok(r),
        0 <= i < r.steps.len(),
        !lost_pending(r.at(i).v),
        told_by_acks(a, r),
        no_gap(pkts(h, a)),
    ensures
        forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) ==> {
            persisted(h, a, to, p, q) || given_up(r.at(i), pkts(h, a)[p].k) || named_between(h, a, p, q)
        },
{
    hide(seen_in_run);
    hide(persisted);
    hide(params_first);
    hide(named_between);
    hide(pkts);
    hide(no_gap);
    hide(between);
    hide(told);
    lemma_judged_open(h, cfg, l, a, r, i, x);
    assert forall|to: Addr, p: int, q: int| #[trigger] seen_in_run(h, cfg, l, a, to, p, q) implies {
        persisted(h, a, to, p, q) || given_up(r.at(i), pkts(h, a)[p].k) || named_between(h, a, p, q)
    } by {
        lemma_seen_lost(h, cfg, l, a, to, p, q);
        let k = pkts(h, a)[p].k;
        assert(pkts(h, a)[q].k == k);
        if between(told(r, i, k), pkts(h, a)[p].pn, pkts(h, a)[q].pn as int) {
            lemma_between_named(h, a, r, i, k, p, q);
        }
    }
}

} // verus!
