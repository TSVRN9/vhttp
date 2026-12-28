//! While recovery owes a probe of a space, that space is `unprobed` by the acts (`master::unprobed`; RFC 9002 §6.2.4): a probe timeout of it, or
//! while a packet of it was in flight, expired, and no packet that pays left since. So a packet given up to make room for a probe is given up
//! while one is owed (`spare`; the third case of `master::lost_ok`), though the server's client may be at any address.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::{lemma_mute_add, mute_act};
use crate::home_ack::{flew_as, lemma_pkt_flown};
use crate::decided::*;
use crate::master::*;
use crate::recs::{flights, recorded, tied, Flown};
use crate::ruling::*;
use crate::strip::is_rec;
use crate::settling::{lemma_rec_keep, tame};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{lemma_queued_ok, queued_ok};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{lemma_queue_step, waiting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{first_lost, ld_ok, makes_room, probe_owed, rfc_lost, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;

#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::rfc_pto_time_and_space;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_flying_sent, lemma_sents_grow, lemma_sents_take};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_owed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::in_flight;
use crate::home_ack::{lemma_flown_pkt, lemma_flying_at};
use crate::judged_run::*;
use crate::late::*;
use crate::recs::*;
use crate::settling::*;

use crate::outs::sent_acts;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::sent_more;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
#[cfg(verus_keep_ghost)]
use quictls::qsg::acked::lemma_tx_mid;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Each space that recovery owes a probe of waits for it by the acts.
#[verifier::opaque]
pub open spec fn owes_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind| probe_due(s, k) ==> #[trigger] unprobed(h, cfg, l, a, k)
}

/// Among the packets in flight that `a` sent is one that pays for `k`, whose step comes only at `i` or later.
pub open spec fn to_come(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, k: PacketKind) -> bool {
    exists|u: int| i <= u < r.steps.len() && #[trigger] pays_for(r, u, k) && sents(r.steps.take(u)).len() < flights(h, a).len()
}

/// `owes_told` in the midst of a unit, when the acts are ahead of the steps.
#[verifier::opaque]
pub open spec fn owes_or(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int) -> bool {
    forall|k: PacketKind| probe_due(r.at(i), k) ==> #[trigger] unprobed(h, cfg, l, a, k) || to_come(h, a, r, i, k)
}

/// What a PTO's step needs of the acts before it.
pub open spec fn abreast(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>) -> bool {
    sent_by(h, a, r, i, fs, m) && agrees(a, r, i) && given_too(h, cfg, l, a, r.at(i))
}

// =====================================================================================================================
// One step
// =====================================================================================================================

/// A packet in flight by recovery is one by the acts.
#[verifier::spinoff_prover]
proof fn lemma_in_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        abreast(h, cfg, l, a, r, i, fs, m),
        r.at(i).fl[sp(k)].len() > 0,
    ensures
        in_wait(h, cfg, l, a, k),
{
    let f = r.at(i).fl[sp(k)];
    let pn = f[0].pn;
    assert(holds(f, pn));
    let x = lemma_flying_sent(r, i, k, pn);
    assert(recorded(sents(r.steps)[x], fs[x], m) && x < flights(h, a).len()) by {
        reveal(tied);
    }
    assert(flights(h, a)[x] == fs[x]);
    let j = lemma_flown_pkt(h, a, x);
    let y = pkts(h, a)[j];
    assert(y.k == k && y.pn == pn && y.eliciting);
    assert(!decided(a, k, pn)) by {
        reveal(agrees);
    }
    assert(!discarded(h, cfg, l, a, k)) by {
        lemma_flight_live(r, i, k);
        reveal(given_too);
    }
}

/// Recovery's acts but a PTO leave a space as it was.
pub proof fn lemma_unprobed_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, k: PacketKind)
    requires
        forall|n: int| 0 <= n < ys.len() ==> is_rec(#[trigger] ys[n]),
    ensures
        unprobed(h, cfg, l, a, k) ==> unprobed(h, cfg, l, a + ys, k),
        (forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Pto)) ==> unprobed(h, cfg, l, a + ys, k) == unprobed(h, cfg, l, a, k),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies is_rec(#[trigger] zs[n]) && zs[n] == ys[n] by {
            assert(zs[n] == ys[n]);
        }
        lemma_unprobed_rec(h, cfg, l, a, zs, k);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_owes_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        owes_or(h, cfg, l, a, r, i),
        !(r.steps[i].act is Pto) || abreast(h, cfg, l, a, r, i, fs, m),
    ensures
        owes_or(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs), r, i + 1),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
    let b = a + ys;
    lemma_step_rec(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
    lemma_rec_idle(h, a, ys);
    assert forall|k: PacketKind| probe_due(r.at(i + 1), k) implies #[trigger] unprobed(h, cfg, l, b, k) || to_come(h, b, r, i + 1, k) by {
        lemma_unprobed_rec(h, cfg, l, a, ys, k);
        if r.steps[i].act is Pto {
            lemma_owes_pto(r, i, k);
            let x = (rfc_pto_time_and_space(r.at(i).v, r.steps[i].act->Pto_e)->0).1;
            assert(ys == seq![Act::Pto { k: x }]);
            assert(b.drop_last() =~= a && b.last() == (Act::Pto { k: x }));
            if !probe_due(r.at(i), k) && x != k {
                lemma_in_wait(h, cfg, l, a, r, i, fs, m, k);
            }
        } else {
            lemma_owes_step(r, i, k);
        }
        if probe_due(r.at(i), k) && !unprobed(h, cfg, l, a, k) {
            assert(to_come(h, a, r, i, k)) by {
                reveal(owes_or);
            }
            let u = choose|u: int| i <= u < r.steps.len() && #[trigger] pays_for(r, u, k) && sents(r.steps.take(u)).len() < flights(h, a).len();
            assert(u != i);
            assert(pays_for(r, u, k));
        }
    }
    reveal(owes_or);
}

/// What `abreast` says goes on with the steps.
#[verifier::spinoff_prover]
proof fn lemma_abreast_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>,
    addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        all_judged(h, a),
        abreast(h, cfg, l, a, r, i, fs, m),
        sents(r.steps.take(j)).len() <= flights(h, a).len(),
    ensures
        abreast(h, cfg, l, a + run_acts(r, addrs, i, j), r, j, fs, m),
{
    let ys = run_acts(r, addrs, i, j);
    lemma_judged_range(h, a, r, addrs, i, j, fs, m);
    lemma_steps_rec(r, addrs, i, j);
    lemma_given_on(h, cfg, l, a, r, i, j);
    lemma_given_add(h, cfg, l, a, ys, r.at(j));
}

/// Steps `i` to `j`.
#[verifier::spinoff_prover]
proof fn lemma_owes_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>,
    addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        owes_or(h, cfg, l, a, r, i),
        unfired(r, i) || a.len() > 0 && all_judged(h, a) && abreast(h, cfg, l, a, r, i, fs, m) && sents(r.steps.take(j)).len() <= flights(h, a).len(),
    ensures
        owes_or(h, cfg, l, a + run_acts(r, addrs, i, j), r, j),
        a.len() == 0 ==> owes_or(h, cfg, l, a, r, j),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        lemma_sents_grow(r.steps, j - 1, j);
        lemma_owes_range(h, cfg, l, a, r, i, j - 1, fs, m, addrs);
        let b = a + run_acts(r, addrs, i, j - 1);
        assert(!(r.steps[j - 1].act is Pto) || abreast(h, cfg, l, b, r, j - 1, fs, m)) by {
            if unfired(r, i) {
                reveal(unfired);
            } else {
                lemma_abreast_on(h, cfg, l, a, r, i, j - 1, fs, m, addrs);
            }
        }
        lemma_owes_one(h, cfg, l, b, r, j - 1, fs, m, addrs);
        assert(a + run_acts(r, addrs, i, j) =~= b + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs));
        if a.len() == 0 {
            assert(!(r.steps[j - 1].act is Pto)) by {
                reveal(unfired);
            }
            lemma_owes_empty(h, cfg, l, a, r, j - 1);
        }
    }
}

/// Before any act nothing is owed.
proof fn lemma_owes_empty(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !(r.steps[i].act is Pto),
        a.len() == 0,
        owes_or(h, cfg, l, a, r, i),
    ensures
        owes_or(h, cfg, l, a, r, i + 1),
{
    reveal(owes_or);
    assert forall|k: PacketKind| probe_due(r.at(i + 1), k) implies #[trigger] unprobed(h, cfg, l, a, k) || to_come(h, a, r, i + 1, k) by {
        lemma_owes_step(r, i, k);
        assert(unprobed(h, cfg, l, a, k) || to_come(h, a, r, i, k));
    }
}

// =====================================================================================================================
// One act
// =====================================================================================================================

/// The step of a packet that pays, of the datagram just sent, is to come.
#[verifier::spinoff_prover]
proof fn lemma_paid_later(h: Seq<Ev>, a: Seq<Act>, x: Act, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        x matches Act::Sent { ps, .. } && probed_in(ps, k),
        sent_by(h, a, r, i, fs, m),
        flights(h, put(a, x)).is_prefix_of(fs),
    ensures
        to_come(h, put(a, x), r, i, k),
{
    let ps = x->Sent_ps;
    let b = put(a, x);
    let n = choose|n: int| 0 <= n < ps.len() && (#[trigger] ps[n]).kind == k && eliciting(ps[n].frames) && !path_probe(ps[n].frames);
    assert(in_flight(ps[n]));
    let z = lemma_flying_at(ps, n);
    assert(b.drop_last() =~= a && b.last() == x);
    let y = flights(h, a).len() + z;
    assert(flights(h, b)[y].p == ps[n]);
    assert(fs[y] == flights(h, b)[y]);
    assert(recorded(sents(r.steps)[y], fs[y], m) && sents(r.steps).len() == fs.len()) by {
        reveal(tied);
    }
    crate::home_cc::lemma_probe_is(ps[n]);
    let e = r.steps.len() as int;
    assert(r.steps.take(e) =~= r.steps);
    let u = lemma_sent_step(r, e, y);
    if u < i {
        lemma_sents_grow(r.steps, u + 1, i);
        lemma_sents_take(r.steps, u);
    }
    assert(pays_for(r, u, k));
}

#[verifier::spinoff_prover]
proof fn lemma_owes_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        owes_or(h, cfg, l, a, r, i),
        sent_by(h, a, r, i, fs, m),
        flights(h, put(a, x)).is_prefix_of(fs),
    ensures
        owes_or(h, cfg, l, put(a, x), r, i),
{
    let b = put(a, x);
    lemma_flights_put(h, a, x);
    if !is_rec(x) {
        assert(b.drop_last() =~= a && b.last() == moved(a, x));
        assert forall|k: PacketKind| probe_due(r.at(i), k) implies #[trigger] unprobed(h, cfg, l, b, k) || to_come(h, b, r, i, k) by {
            assert(unprobed(h, cfg, l, a, k) || to_come(h, a, r, i, k)) by {
                reveal(owes_or);
            }
            if unprobed(h, cfg, l, a, k) {
                if x is Sent && probed_in(x->Sent_ps, k) {
                    lemma_paid_later(h, a, x, r, i, fs, m, k);
                }
            } else {
                let u = choose|u: int| i <= u < r.steps.len() && #[trigger] pays_for(r, u, k) && sents(r.steps.take(u)).len() < flights(h, a).len();
                assert(pays_for(r, u, k));
            }
        }
        reveal(owes_or);
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// The unit's acts discard no space (`g`), or no PTO is among its steps.
pub open spec fn mild(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, r: LdRun, o: int, g: bool) -> bool {
    &&& g || unfired(r, o)
    &&& g ==> b.len() > 0 && given_too(h, cfg, l, b, r.at(o)) && forall|n: int| 0 <= n < xs.len() ==> tame(#[trigger] xs[n])
}

/// What stands before the steps from the `n`th stop on.
#[verifier::opaque]
pub open spec fn owes_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, r: LdRun, i: int, o: int, fs: Seq<Flown>, m: Map<PathId, Addr>,
    g: bool) -> bool {
    &&& owes_or(h, cfg, l, a, r, i)
    &&& sent_by(h, a, r, i, fs, m)
    &&& all_judged(h, a) && agrees(a, r, i)
    &&& g || unfired(r, o)
    &&& g ==> a.len() > 0 && given_too(h, cfg, l, a, r.at(i))
}

/// Steps from there to the next stop, as `join` puts them.
#[verifier::spinoff_prover]
proof fn lemma_by_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, r: LdRun, i: int, j: int, o: int, fs: Seq<Flown>,
    m: Map<PathId, Addr>, addrs: Map<PathId, Addr>, g: bool)
    requires
        ld_ok(r),
        0 <= o <= i <= j <= r.steps.len(),
        owes_by(h, cfg, l, b, a, r, i, o, fs, m, g),
        sents(r.steps.take(j)).len() <= flights(h, a).len(),
    ensures
        owes_by(h, cfg, l, b, join(a, run_acts(r, addrs, i, j)), r, j, o, fs, m, g),
        flights(h, join(a, run_acts(r, addrs, i, j))) == flights(h, a),
{
    reveal(owes_by);
    assert(unfired(r, o) ==> unfired(r, i)) by {
        reveal(unfired);
    }
    lemma_judged_add(h, a, r, addrs, i, j, fs, m);
    lemma_owes_range(h, cfg, l, a, r, i, j, fs, m, addrs);
    if g {
        lemma_abreast_on(h, cfg, l, a, r, i, j, fs, m, addrs);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_by_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Act, r: LdRun, i: int, o: int, fs: Seq<Flown>, m: Map<PathId, Addr>,
    g: bool)
    requires
        ld_ok(r),
        0 <= o <= i <= r.steps.len(),
        owes_by(h, cfg, l, b, a, r, i, o, fs, m, g),
        flights(h, put(a, x)).is_prefix_of(fs),
        g ==> tame(x),
    ensures
        owes_by(h, cfg, l, b, put(a, x), r, i, o, fs, m, g),
{
    reveal(owes_by);
    lemma_owes_put(h, cfg, l, a, x, r, i, fs, m);
    lemma_judged_put(h, a, x);
    lemma_flights_put(h, a, x);
    if g && !is_rec(x) {
        let ys = seq![x];
        assert(put(a, x) =~= a + ys);
        lemma_given_add(h, cfg, l, a, ys, r.at(i));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_owes_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>,
    m: Map<PathId, Addr>, n: int, g: bool)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        owes_or(h, cfg, l, b, r, o),
        mild(h, cfg, l, b, xs, r, o, g),
        0 <= n <= xs.len(),
    ensures
        owes_by(h, cfg, l, b, weave(r, addrs, tx, o, b, xs, n), r, stop(r, tx, o, xs, n), o, flights(h, b) + flights(h, xs), m, g),
    decreases n,
{
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_flights_marks(h, xs, n);
    assert(ld_ok(r) && 0 <= o <= r.steps.len() && tied(sents(r.steps), fs, m)) by {
        reveal(starts_at);
    }
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(fs.take(flights(h, b).len() as int) =~= flights(h, b));
        assert(owes_by(h, cfg, l, b, b, r, o, o, fs, m, g)) by {
            reveal(starts_at);
            reveal(owes_by);
        }
        lemma_by_join(h, cfg, l, b, b, r, o, j, o, fs, m, addrs, g);
    } else {
        lemma_owes_weave(h, cfg, l, r, addrs, tx, o, b, xs, m, n - 1, g);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_owes_there(h, cfg, l, r, addrs, tx, o, b, xs, m, n, g);
        lemma_by_join(h, cfg, l, b, put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]), r, stop(r, tx, o, xs, n - 1), j, o, fs, m, addrs, g);
    }
}

/// Act `n - 1` is in, and none of the steps after it.
#[verifier::spinoff_prover]
pub proof fn lemma_owes_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>,
    m: Map<PathId, Addr>, n: int, g: bool)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        mild(h, cfg, l, b, xs, r, o, g),
        0 < n <= xs.len(),
        owes_by(h, cfg, l, b, weave(r, addrs, tx, o, b, xs, n - 1), r, stop(r, tx, o, xs, n - 1), o, flights(h, b) + flights(h, xs), m, g),
    ensures
        owes_by(
            h,
            cfg,
            l,
            b,
            put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]),
            r,
            stop(r, tx, o, xs, n - 1),
            o,
            flights(h, b) + flights(h, xs),
            m,
            g,
        ),
        flights(h, put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1])) == flights(h, b) + flights(h, xs.take(n)),
{
    let fs = flights(h, b) + flights(h, xs);
    let (a, x) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
    lemma_judged_weave(h, r, addrs, tx, o, b, xs, m, n - 1);
    lemma_far(h, r, tx, o, b, xs, m, n - 1);
    lemma_flights_marks(h, xs, n);
    lemma_flights_marks(h, xs, n - 1);
    lemma_flights_put(h, a, x);
    let left = flights(h, b) + flights(h, xs.take(n));
    assert(flights(h, put(a, x)) =~= left);
    assert(fs.take(left.len() as int) =~= left);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    lemma_by_put(h, cfg, l, b, a, x, r, stop(r, tx, o, xs, n - 1), o, fs, m, g);
}

/// The whole unit.
#[verifier::spinoff_prover]
pub proof fn lemma_owes_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>,
    m: Map<PathId, Addr>, g: bool)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        owes_told(h, cfg, l, b, r.at(o)),
        mild(h, cfg, l, b, xs, r, o, g),
    ensures
        owes_told(h, cfg, l, woven(r, addrs, tx, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    let e = r.steps.len() as int;
    assert(owes_or(h, cfg, l, b, r, o)) by {
        reveal(owes_or);
        reveal(owes_told);
    }
    let fs = flights(h, b) + flights(h, xs);
    lemma_owes_weave(h, cfg, l, r, addrs, tx, o, b, xs, m, n, g);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, addrs, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let a = weave(r, addrs, tx, o, b, xs, n);
    lemma_by_join(h, cfg, l, b, a, r, stop(r, tx, o, xs, n), e, o, fs, m, addrs, g);
    reveal(owes_by);
    reveal(owes_or);
    reveal(owes_told);
    assert(r.at(e) == r.now_state());
}

// =====================================================================================================================
// Room for a probe
// =====================================================================================================================

/// Some space in use waits for its probe.
#[verifier::opaque]
pub open spec fn spare(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|k: PacketKind| #[trigger] unprobed(h, cfg, l, a, k) && !discarded(h, cfg, l, a, k)
}

/// At a step that gives a packet up between two datagrams, all that the acts sent sent. `a` are the acts before the steps from the `i`th on.
#[verifier::spinoff_prover]
proof fn lemma_spare_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>,
    addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= v < r.steps.len(),
        r.steps[v].act is Evicted,
        unfired(r, i),
        owes_or(h, cfg, l, a, r, i),
        given_too(h, cfg, l, a, r.at(i)),
        flights(h, a).len() <= sents(r.steps.take(v)).len(),
    ensures
        spare(h, cfg, l, a),
{
    let s = r.at(v);
    let ys = run_acts(r, addrs, i, v);
    quic::api_spec::ld_thm::lemma_at(r, v);
    assert(probe_owed(s.v));
    let k = if probe_due(s, PacketKind::Initial) {
        PacketKind::Initial
    } else if probe_due(s, PacketKind::Handshake) {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    };
    assert(probe_due(s, k));
    lemma_owes_range(h, cfg, l, a, r, i, v, fs, m, addrs);
    lemma_steps_rec(r, addrs, i, v);
    lemma_rec_idle(h, a, ys);
    assert(unprobed(h, cfg, l, a + ys, k)) by {
        reveal(owes_or);
        if to_come(h, a + ys, r, v, k) {
            let u = choose|u: int| v <= u < r.steps.len() && #[trigger] pays_for(r, u, k) && sents(r.steps.take(u)).len() < flights(h, a + ys).len();
            lemma_sents_grow(r.steps, v, u);
        }
    }
    assert forall|n: int| 0 <= n < ys.len() implies !((#[trigger] ys[n]) is Pto) by {
        if ys[n] is Pto {
            let e = crate::home_fired::lemma_run_pto(r, addrs, i, v, n);
            reveal(unfired);
        }
    }
    lemma_unprobed_rec(h, cfg, l, a, ys, k);
    assert(!given_up(s, k)) by {
        quic::api_spec::ld_fate::lemma_fit(r, v);
    }
    lemma_given_on(h, cfg, l, a, r, i, v);
    reveal(given_too);
    reveal(spare);
}

/// The acts before the steps that go before the `n`th stop: `b`, or with the act `n - 1` put to them; and where those steps begin.
pub open spec fn before(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int) -> Seq<Act> {
    if n <= 0 {
        b
    } else {
        put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1])
    }
}

pub open spec fn since(r: LdRun, tx: bool, o: int, xs: Seq<Act>, n: int) -> int {
    if n <= 0 {
        o
    } else {
        stop(r, tx, o, xs, n - 1)
    }
}

/// A packet given up among those steps made room for a probe.
pub open spec fn made_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int) -> bool {
    forall|v: int| since(r, tx, o, xs, n) <= v < stop(r, tx, o, xs, n) && (#[trigger] r.steps[v]).act is Evicted ==> spare(
        h,
        cfg,
        l,
        before(r, addrs, tx, o, b, xs, n),
    )
}

/// So did every packet that the unit gave up.
#[verifier::opaque]
pub open spec fn made_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& forall|n: int| 0 <= n <= xs.len() ==> #[trigger] made_at(h, cfg, l, r, addrs, tx, o, b, xs, n)
    &&& forall|v: int| stop(r, tx, o, xs, xs.len() as int) <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Evicted)
}

/// It gave up none.
pub proof fn lemma_made_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Evicted),
    ensures
        made_for(h, cfg, l, r, addrs, tx, o, b, xs),
{
    reveal(made_for);
    assert forall|n: int| 0 <= n <= xs.len() implies #[trigger] made_at(h, cfg, l, r, addrs, tx, o, b, xs, n) by {
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n - 1));
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n), marks_in(xs, tx, n));
    }
    lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, xs.len() as int), marks_in(xs, tx, xs.len() as int));
}

/// Each packet that `n` gave up or freed the record of since `o`, it did between two of the datagrams `xs`.
#[verifier::opaque]
pub open spec fn spaced(h: Seq<Ev>, o: LdRun, n: LdRun, xs: Seq<Act>) -> bool {
    forall|v: int| o.steps.len() <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) ==> exists|m: int| 0 <= m <= xs.len() && sents(
        n.steps.take(v),
    ).len() == sents(o.steps).len() + (#[trigger] flights(h, xs.take(m))).len()
}

/// The counts of marks grow with the acts.
proof fn lemma_marks_mono(xs: Seq<Act>, tx: bool, m: int, n: int)
    requires
        0 <= m <= n,
    ensures
        marks_in(xs, tx, m) <= marks_in(xs, tx, n),
    decreases n - m,
{
    if m < n {
        lemma_marks_mono(xs, tx, m, n - 1);
    }
}

/// Of a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_made_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, e: LdRun, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, e.steps.len() as int, b, xs, m),
        owes_told(h, cfg, l, b, r.at(e.steps.len() as int)),
        mild(h, cfg, l, b, xs, r, e.steps.len() as int, true),
        unfired(r, e.steps.len() as int),
        r.grew(e),
        sents(e.steps).len() == flights(h, b).len(),
        spaced(h, e, r, xs),
        0 <= n <= xs.len(),
    ensures
        made_at(h, cfg, l, r, addrs, true, e.steps.len() as int, b, xs, n),
{
    let o = e.steps.len() as int;
    let fs = flights(h, b) + flights(h, xs);
    let (a, i, j) = (before(r, addrs, true, o, b, xs, n), since(r, true, o, xs, n), stop(r, true, o, xs, n));
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_flights_marks(h, xs, n);
    assert(r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(owes_or(h, cfg, l, b, r, o)) by {
        reveal(owes_or);
        reveal(owes_told);
    }
    if n > 0 {
        lemma_owes_weave(h, cfg, l, r, addrs, true, o, b, xs, m, n - 1, true);
        lemma_owes_there(h, cfg, l, r, addrs, true, o, b, xs, m, n, true);
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        assert(owes_or(h, cfg, l, a, r, i) && given_too(h, cfg, l, a, r.at(i))) by {
            reveal(owes_by);
        }
    } else {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    }
    let c = marks_in(xs, true, n);
    assert(flights(h, a).len() == flights(h, b).len() + c);
    assert(unfired(r, i)) by {
        reveal(unfired);
    }
    assert forall|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Evicted implies spare(h, cfg, l, a) by {
        assert(sents(r.steps.take(v)).len() >= flights(h, a).len()) by {
            lemma_sents_grow(r.steps, o, v);
            if n > 0 {
                let y = choose|y: int| 0 <= y <= xs.len() && sents(r.steps.take(v)).len() == sents(e.steps).len() + (#[trigger] flights(h, xs.take(y))).len();
                assert(0 <= y <= xs.len() && sents(r.steps.take(v)).len() == sents(e.steps).len() + flights(h, xs.take(y)).len()) by {
                    reveal(spaced);
                }
                lemma_flights_marks(h, xs, y);
                let d = marks_in(xs, true, n - 1);
                crate::home_cc::lemma_nth_exact(r.steps, o, d);
                lemma_sents_grow(r.steps, i + 1, v);
                lemma_sents_take(r.steps, i);
                assert(marks_in(xs, true, y) > d);
                if y < n {
                    lemma_marks_mono(xs, true, y, n - 1);
                }
                lemma_marks_mono(xs, true, n, y);
            }
        }
        lemma_spare_at(h, cfg, l, a, r, i, v, fs, m, addrs);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_made_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, e: LdRun, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, true, e.steps.len() as int, b, xs, m),
        owes_told(h, cfg, l, b, r.at(e.steps.len() as int)),
        mild(h, cfg, l, b, xs, r, e.steps.len() as int, true),
        unfired(r, e.steps.len() as int),
        r.grew(e),
        sents(e.steps).len() == flights(h, b).len(),
        spaced(h, e, r, xs),
    ensures
        made_for(h, cfg, l, r, addrs, true, e.steps.len() as int, b, xs),
{
    let (o, z, n) = (e.steps.len() as int, r.steps.len() as int, xs.len() as int);
    assert forall|n: int| 0 <= n <= xs.len() implies #[trigger] made_at(h, cfg, l, r, addrs, true, o, b, xs, n) by {
        lemma_made_one(h, cfg, l, r, addrs, e, b, xs, m, n);
    }
    // the last datagram's packets are the last sent
    let j = stop(r, true, o, xs, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    if j < z {
        crate::home_cc::lemma_nth_exact(r.steps, o, marks_in(xs, true, n));
        lemma_flights_marks(h, xs, n);
        assert(xs.take(n) =~= xs);
        assert(r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
        lemma_sents_take(r.steps, j);
        lemma_sents_grow(r.steps, j + 1, z);
    }
    reveal(made_for);
}

// =====================================================================================================================
// A transmit unit gives packets up between its datagrams
// =====================================================================================================================

/// One datagram more, or none (`more` is empty).
#[verifier::spinoff_prover]
proof fn lemma_spaced_next(h: Seq<Ev>, o: LdRun, p: LdRun, q: LdRun, xs: Seq<Act>, more: Seq<Act>)
    requires
        p.grew(o),
        q.grew(p),
        spaced(h, o, p, xs),
        apart_from(p, q),
        sents(p.steps).len() == sents(o.steps).len() + flights(h, xs).len(),
    ensures
        spaced(h, o, q, xs + more),
{
    reveal(spaced);
    let ys = xs + more;
    assert forall|v: int| o.steps.len() <= v < q.steps.len() && makes_room((#[trigger] q.steps[v]).act) implies exists|m: int| 0 <= m <= ys.len() && sents(
        q.steps.take(v),
    ).len() == sents(o.steps).len() + (#[trigger] flights(h, ys.take(m))).len() by {
        if v < p.steps.len() {
            assert(q.steps[v] == p.steps[v] && q.steps.take(v) =~= p.steps.take(v)) by {
                reveal(LdRun::grew);
                assert(q.steps.subrange(0, p.steps.len() as int) =~= p.steps);
                assert(q.steps.subrange(0, p.steps.len() as int)[v] == p.steps[v]);
            }
            let m = choose|m: int| 0 <= m <= xs.len() && sents(p.steps.take(v)).len() == sents(o.steps).len() + (#[trigger] flights(h, xs.take(m))).len();
            assert(ys.take(m) =~= xs.take(m));
        } else {
            reveal(apart_from);
            assert(ys.take(xs.len() as int) =~= xs);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_spaced_chain(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, gs: Seq<Seq<nat>>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + i,
        chain[i].h3s.conn.v_phase_spec() is Open ==> {
            let xs = sent_acts(old.hist.len() as int, old.slots[c].q, chain[i], i, gs);
            &&& chain[i].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld)
            &&& sents(chain[i].h3s.conn.ld.steps).len() == sents(old.slots[c].q.h3s.conn.ld.steps).len() + flights(h, xs).len()
            &&& spaced(h, old.slots[c].q.h3s.conn.ld, chain[i].h3s.conn.ld, xs)
        },
    decreases i,
{
    let (n, q0) = (old.hist.len() as int, old.slots[c].q);
    let o = q0.h3s.conn.ld;
    lemma_chain_grew(old, c, now, new, chain, paths, i);
    if i == 0 {
        assert(sent_acts(n, q0, chain[0], 0, gs) =~= Seq::<Act>::empty());
        reveal(spaced);
    } else {
        let k = i - 1;
        lemma_spaced_chain(h, old, c, now, new, chain, paths, gs, k);
        lemma_chain_grew(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, k));
        let e = new.hist[n + k];
        let (p, q) = (chain[k], chain[i]);
        lemma_sent_transmit(p, now, q, Some(paths[k]), ev_data(e));
        lemma_rec_transmit(p, now, q, Some(paths[k]), ev_data(e));
        if q.h3s.conn.v_phase_spec() is Open {
            let xs = sent_acts(n, q0, p, k, gs);
            let x = Act::Sent { at: n + k, ps: last_dgram(q).packets, gens: gs[k] };
            let ys = sent_acts(n, q0, q, i, gs);
            assert(ys =~= xs + seq![x]);
            lemma_flights_cat(h, xs, seq![x]);
            lemma_flights_put(h, Seq::empty(), x);
            let m = lemma_tx_mid(p, now, q, Some(paths[k]), ev_data(e));
            lemma_polled_apart(p.h3s.conn.ld, q.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), false);
            lemma_spaced_next(h, o, p.h3s.conn.ld, q.h3s.conn.ld, xs, seq![x]);
            reveal(sent_more);
            assert(flights(h, seq![x]).len() == quic::api_spec::ld_sent::flying(last_dgram(q).packets).len());
        }
    }
}

/// The unit.
#[verifier::spinoff_prover]
pub proof fn lemma_spaced_unit(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        spaced(
            h,
            old.slots[c].q.h3s.conn.ld,
            new.slots[c].q.h3s.conn.ld,
            sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs),
        ),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let n = old.hist.len() as int;
    let (q0, p, q) = (old.slots[c].q, chain[k], chain[k + 1]);
    assert(q == new.slots[c].q);
    lemma_spaced_chain(h, old, c, now, new, chain, paths, gs, k);
    if q != p {
        lemma_chain_grew(old, c, now, new, chain, paths, k);
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        lemma_rec_transmit(p, now, q, None, Seq::empty());
        let xs = sent_acts(n, q0, p, k, gs);
        assert(xs =~= sent_acts(n, q0, q, k, gs)) by {
            assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
        }
        let m = lemma_tx_mid(p, now, q, None, Seq::empty());
        lemma_polled_apart(p.h3s.conn.ld, q.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), true);
        lemma_spaced_next(h, q0.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld, xs, Seq::empty());
        assert(xs + Seq::<Act>::empty() =~= xs);
    }
}

} // verus!
