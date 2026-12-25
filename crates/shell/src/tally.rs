//! The PTO backoff (RFC 9002 §6.2.1; master clause B7): the PTOs that `master::pto_count` counts in the acts of a life, since an
//! acknowledgement or since keys were discarded, are the count its connection's loss recovery holds, at every view
//! (`home_tally.rs` has the run). Within a unit the two go apart: the acts of a datagram's packets come before those of their ACKs,
//! and recovery gives up a space when it will. So it is said of whole units: what matters is only whether there was one.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::judged_run::{lemma_nth_mono, *};
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{sp, MAX_PTO_SHIFT};
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{ptos, some_taken, takes};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use tls::server::*;

verus! {

// =====================================================================================================================
// How many
// =====================================================================================================================

/// The acts counted: the PTOs, or the packets acknowledged.
pub open spec fn picked(y: Act, pto: bool) -> bool {
    if pto { y is Pto } else { y is Acked }
}

pub open spec fn tallied(a: Seq<Act>, pto: bool) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        tallied(a.drop_last(), pto) + if picked(a.last(), pto) { 1nat } else { 0 }
    }
}

pub proof fn lemma_tallied_cat(a: Seq<Act>, b: Seq<Act>, pto: bool)
    ensures
        tallied(a + b, pto) == tallied(a, pto) + tallied(b, pto),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_tallied_cat(a, b.drop_last(), pto);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_tallied_none(a: Seq<Act>, pto: bool)
    requires
        forall|i: int| 0 <= i < a.len() ==> !picked(#[trigger] a[i], pto),
    ensures
        tallied(a, pto) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(!picked(a[a.len() - 1], pto));
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !picked(#[trigger] a.drop_last()[i], pto) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_tallied_none(a.drop_last(), pto);
    }
}

proof fn lemma_tallied_all(a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] is Acked,
    ensures
        tallied(a, false) == a.len(),
        tallied(a, true) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[a.len() - 1] is Acked);
        assert forall|i: int| 0 <= i < a.drop_last().len() implies #[trigger] a.drop_last()[i] is Acked by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_tallied_all(a.drop_last());
    }
}

proof fn lemma_persist_acts(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|x: int| 0 <= x < persist_acts(v, b, mad, addrs, n).len() ==> #[trigger] persist_acts(v, b, mad, addrs, n)[x] is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persist_acts(v, b, mad, addrs, n - 1);
        let (xs, ys) = (persist_acts(v, b, mad, addrs, n - 1), persist_acts(v, b, mad, addrs, n));
        assert forall|x: int| 0 <= x < ys.len() implies #[trigger] ys[x] is Persist by {
            if x < xs.len() {
                assert(ys[x] == xs[x]);
            }
        }
    }
}

proof fn lemma_pump_acts(a: LdState, b: LdState, mad: u64, addrs: Map<PathId, Addr>, pto: bool)
    ensures
        tallied(pump_acts(a.v, b.v, mad, addrs), pto) == 0,
{
    let ys = pump_acts(a.v, b.v, mad, addrs);
    if ys.len() > 0 {
        let c = a.v.backlog[0];
        lemma_persist_acts(b.v, c, mad, addrs, c.records.len() as int);
        assert forall|i: int| 0 <= i < ys.len() implies !picked(#[trigger] ys[i], pto) by {}
        lemma_tallied_none(ys, pto);
    }
}

/// The acts of one step.
#[verifier::spinoff_prover]
proof fn lemma_tallied_step(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        quic::api_spec::ld_run::ld_step(a, act, b),
    ensures
        tallied(step_acts(a, act, b, addrs), true) == if act is Pto { 1nat } else { 0 },
        tallied(step_acts(a, act, b, addrs), false) > 0 <==> takes(act),
{
    let ys = step_acts(a, act, b, addrs);
    match act {
        LdAct::Pump { mad, .. } => {
            lemma_pump_acts(a, b, mad, addrs, true);
            lemma_pump_acts(a, b, mad, addrs, false);
        },
        LdAct::Acked { i, j, .. } => {
            assert forall|x: int| 0 <= x < ys.len() implies #[trigger] ys[x] is Acked by {}
            lemma_tallied_all(ys);
        },
        LdAct::Pto { .. } => {
            assert(ys.len() == 1 && ys[0] is Pto);
            assert(ys.drop_last() =~= Seq::<Act>::empty());
            reveal_with_fuel(tallied, 2);
        },
        _ => {
            assert forall|x: int| 0 <= x < ys.len() implies !picked(#[trigger] ys[x], true) && !picked(ys[x], false) by {}
            lemma_tallied_none(ys, true);
            lemma_tallied_none(ys, false);
        },
    }
}

/// And of many.
pub proof fn lemma_tallied_run(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        tallied(run_acts(r, addrs, i, j), true) == ptos(r.steps, i, j),
        tallied(run_acts(r, addrs, i, j), false) > 0 <==> some_taken(r.steps, i, j),
    decreases j - i,
{
    if i < j {
        let m = j - 1;
        let act = r.steps[m].act;
        lemma_tallied_run(r, addrs, i, m);
        quic::api_spec::ld_thm::lemma_at(r, m);
        lemma_tallied_step(r.at(m), act, r.at(j), addrs);
        assert(r.at(j) == r.steps[m].to);
        let (xs, ys) = (run_acts(r, addrs, i, m), step_acts(r.at(m), act, r.steps[m].to, addrs));
        lemma_tallied_cat(xs, ys, true);
        lemma_tallied_cat(xs, ys, false);
        if some_taken(r.steps, i, j) {
            let v = choose|v: int| i <= v < j && takes((#[trigger] r.steps[v]).act);
            if v < m {
                assert(some_taken(r.steps, i, m));
            }
        }
        if some_taken(r.steps, i, m) {
            let v = choose|v: int| i <= v < m && takes((#[trigger] r.steps[v]).act);
            assert(takes(r.steps[v].act));
        }
    }
}

proof fn lemma_tallied_join(a: Seq<Act>, ys: Seq<Act>, pto: bool)
    ensures
        a.len() > 0 ==> tallied(join(a, ys), pto) == tallied(a, pto) + tallied(ys, pto),
        a.len() == 0 ==> join(a, ys) == a,
        join(a, ys).len() >= a.len(),
{
    lemma_tallied_cat(a, ys, pto);
}

/// Where the acts are woven does not matter.
proof fn lemma_tallied_weave(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, pto: bool)
    requires
        0 <= n <= xs.len(),
        0 <= o <= r.steps.len(),
    ensures
        ({
            let (a, all) = (weave(r, addrs, tx, o, b, xs, n), run_acts(r, addrs, o, stop(r, tx, o, xs, n)));
            &&& o <= stop(r, tx, o, xs, n) <= r.steps.len()
            &&& a.len() >= b.len()
            &&& tallied(a, pto) <= tallied(b, pto) + tallied(all, pto)
            &&& b.len() > 0 ==> tallied(a, pto) == tallied(b, pto) + tallied(all, pto)
        }),
    decreases n,
{
    lemma_nth_mono(r.steps, tx, o, 0, marks_in(xs, tx, n));
    if n == 0 {
        lemma_tallied_join(b, run_acts(r, addrs, o, stop(r, tx, o, xs, 0)), pto);
    } else {
        lemma_tallied_weave(r, addrs, tx, o, b, xs, n - 1, pto);
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let c = put(a, xs[n - 1]);
        assert(tallied(c, pto) == tallied(a, pto) && c.len() >= a.len()) by {
            if !is_rec(xs[n - 1]) {
                assert(c.drop_last() =~= a);
            }
        }
        lemma_tallied_join(c, run_acts(r, addrs, i, j), pto);
        crate::home_ack::lemma_run_split(r, addrs, o, i, j);
        lemma_tallied_cat(run_acts(r, addrs, o, i), run_acts(r, addrs, i, j), pto);
    }
}

pub proof fn lemma_tallied_woven(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, pto: bool)
    requires
        0 <= o <= r.steps.len(),
    ensures
        ({
            let (a, all) = (woven(r, addrs, tx, o, b, xs), run_acts(r, addrs, o, r.steps.len() as int));
            &&& tallied(a, pto) <= tallied(b, pto) + tallied(all, pto)
            &&& b.len() > 0 ==> tallied(a, pto) == tallied(b, pto) + tallied(all, pto)
        }),
{
    let (n, len) = (xs.len() as int, r.steps.len() as int);
    lemma_tallied_weave(r, addrs, tx, o, b, xs, n, pto);
    let i = stop(r, tx, o, xs, n);
    lemma_tallied_join(weave(r, addrs, tx, o, b, xs, n), run_acts(r, addrs, i, len), pto);
    crate::home_ack::lemma_run_split(r, addrs, o, i, len);
    lemma_tallied_cat(run_acts(r, addrs, o, i), run_acts(r, addrs, i, len), pto);
}

// =====================================================================================================================
// Spaces discarded
// =====================================================================================================================

/// RFC 8446's server stays complete unless an alert stops it, and stays stopped.
proof fn lemma_tls_on(cfg: SpecConfig, l: Life, s: SpecServerHs, level: tls::flight::Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        s.phase is Failed ==> spec_on_crypto(cfg.chains, l.tp, s, level, data, rand).0.phase is Failed,
        s.phase is Complete ==> ({
            let p = spec_on_crypto(cfg.chains, l.tp, s, level, data, rand).0.phase;
            p is Complete || p is Failed
        }),
{
    reveal_with_fuel(spec_drain, 2);
}

/// A space discarded stays so, while no alert stopped TLS.
pub proof fn lemma_discarded_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        a.is_prefix_of(b),
        !(tls(h, cfg, l, b).0.phase is Failed),
    ensures
        !(tls(h, cfg, l, a).0.phase is Failed),
        discarded(h, cfg, l, a, k) ==> discarded(h, cfg, l, b, k),
    decreases b.len(),
{
    hide(spec_on_crypto);
    if a.len() < b.len() {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        let (s, ev, stop) = tls(h, cfg, l, c);
        if let Act::Tls { level, data, rand } = b.last() {
            lemma_tls_on(cfg, l, s, level, data, tls_rand(h, rand));
        }
        lemma_discarded_on(h, cfg, l, a, c, k);
        if k is Initial && discarded(h, cfg, l, c, k) {
            let i = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(b[i] == c[i]);
        }
    } else {
        assert(a =~= b);
    }
}

/// A space is discarded between `a` and `b`.
pub open spec fn newly_off(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    exists|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, a, k)
}

pub open spec fn cap64(n: nat) -> nat {
    if n < 64 { n } else { 64 }
}

/// The count, over acts after `a` that hold no PTO, or none that resets it.
pub proof fn lemma_count_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        !(tls(h, cfg, l, b).0.phase is Failed),
        pto_count(h, cfg, l, a) <= 64,
    ensures
        tallied(a, true) <= tallied(b, true) && tallied(a, false) <= tallied(b, false),
        tallied(b, true) == tallied(a, true) ==> pto_count(h, cfg, l, b) == if tallied(b, false) > tallied(a, false) || newly_off(h, cfg, l, a, b) {
            0
        } else {
            pto_count(h, cfg, l, a)
        },
        tallied(b, false) == tallied(a, false) && !newly_off(h, cfg, l, a, b) ==> pto_count(h, cfg, l, b) == cap64(
            pto_count(h, cfg, l, a) + (tallied(b, true) - tallied(a, true)) as nat,
        ),
        pto_count(h, cfg, l, b) <= 64,
    decreases b.len(),
{
    hide(discarded);
    if a.len() < b.len() {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(c.is_prefix_of(b)) by {
            assert(b.take(c.len() as int) =~= c);
        }
        lemma_discarded_on(h, cfg, l, c, b, PacketKind::Initial);
        lemma_count_over(h, cfg, l, a, c);
        assert forall|k: PacketKind| discarded(h, cfg, l, c, k) implies #[trigger] discarded(h, cfg, l, b, k) by {
            lemma_discarded_on(h, cfg, l, c, b, k);
        }
        assert forall|k: PacketKind| discarded(h, cfg, l, a, k) implies #[trigger] discarded(h, cfg, l, c, k) by {
            lemma_discarded_on(h, cfg, l, a, c, k);
        }
        let off = exists|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, c, k);
        assert(newly_off(h, cfg, l, a, b) == (off || newly_off(h, cfg, l, a, c))) by {
            if newly_off(h, cfg, l, a, c) {
                let k = choose|k: PacketKind| #[trigger] discarded(h, cfg, l, c, k) && !discarded(h, cfg, l, a, k);
                assert(discarded(h, cfg, l, b, k));
            }
            if off {
                let k = choose|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, c, k);
                assert(!discarded(h, cfg, l, a, k));
            }
            if newly_off(h, cfg, l, a, b) {
                let k = choose|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, a, k);
                assert(!discarded(h, cfg, l, c, k) || discarded(h, cfg, l, c, k));
            }
        }
    } else {
        assert(a =~= b);
    }
}

} // verus!
