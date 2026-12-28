//! PINGs (RFC 9000 §13.2.1; master clause `pings_kept`): each packet of a life that only a PING makes ack-eliciting is a probe that a probe timeout
//! made due. A connection sends a PING only while its loss recovery owes the space a probe (`quic::api_spec::pinged`), and at every view what an
//! open connection's recovery owes, the whole acts of its life have due (`dues`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::rfc_pto_time_and_space;
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::paired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step, lemma_grew_refl, lemma_grew_trans};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pinged::{lemma_owes_step, owes_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::datagram::{PathId, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::payload::{ack_eliciting, PacketKind};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::{last_dgram, lemma_ping_transmit, lemma_rec_transmit};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

/// Each space that owes a probe in the recovery state `s` has one due by the acts `a`.
pub open spec fn dues(a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind| #[trigger] owes_in(s, k) ==> probe_due(a, k)
}

/// `a` has due what `b` does.
pub open spec fn same_due(a: Seq<Act>, b: Seq<Act>) -> bool {
    forall|k: PacketKind| #[trigger] probe_due(b, k) == probe_due(a, k)
}

// =====================================================================================================================
// Acts
// =====================================================================================================================

/// One act more.
proof fn lemma_kept_push(a: Seq<Act>, x: Act)
    ensures
        pings_kept(a.push(x)) <==> pings_kept(a) && (x matches Act::Sent { ps, .. } ==> pings_due(a, ps)),
{
    reveal(pings_kept);
    let b = a.push(x);
    assert(b.take(a.len() as int) =~= a);
    assert(b[a.len() as int] == x);
    assert forall|n: int| 0 <= n < a.len() implies b.take(n) == #[trigger] a.take(n) && b[n] == a[n] by {
        assert(b.take(n) =~= a.take(n));
    }
    if pings_kept(b) {
        assert forall|n: int| 0 <= n < a.len() implies ((#[trigger] a[n]) matches Act::Sent { ps, .. } ==> pings_due(a.take(n), ps)) by {
            assert(b[n] == a[n]);
            assert(b.take(n) == a.take(n));
        }
    }
    if pings_kept(a) && (x matches Act::Sent { ps, .. } ==> pings_due(a, ps)) {
        assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Sent { ps, .. } ==> pings_due(b.take(n), ps)) by {
            if n < a.len() {
                assert(b[n] == a[n]);
                assert(b.take(n) == a.take(n));
            }
        }
    }
}

proof fn lemma_due_push(a: Seq<Act>, x: Act)
    requires
        !(x is Sent),
    ensures
        forall|k: PacketKind| #[trigger] probe_due(a.push(x), k) == (x is Pto || probe_due(a, k)),
{
    assert(a.push(x).drop_last() =~= a);
}

/// Acts that neither send nor are a PTO change nothing.
proof fn lemma_rec_cat(a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|x: int| 0 <= x < ys.len() ==> !((#[trigger] ys[x]) is Sent) && !(ys[x] is Pto),
    ensures
        same_due(a, a + ys),
        pings_kept(a + ys) == pings_kept(a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let (zs, y) = (ys.drop_last(), ys[ys.len() - 1]);
        assert forall|x: int| 0 <= x < zs.len() implies !((#[trigger] zs[x]) is Sent) && !(zs[x] is Pto) by {
            assert(zs[x] == ys[x]);
        }
        lemma_rec_cat(a, zs);
        assert(a + ys =~= (a + zs).push(y));
        lemma_kept_push(a + zs, y);
        lemma_due_push(a + zs, y);
        assert forall|k: PacketKind| #[trigger] probe_due(a + ys, k) == probe_due(a, k) by {
            assert(probe_due(a + zs, k) == probe_due(a, k));
        }
    }
}

/// The act that says where the connection is.
proof fn lemma_turned_pings(a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        same_due(a, turned(a, i, to)),
        pings_kept(turned(a, i, to)) == pings_kept(a),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    if i == a.len() {
        lemma_kept_push(a, Act::Path { to });
        lemma_due_push(a, Act::Path { to });
    } else {
        let (b, x) = (a.drop_last(), a.last());
        let c = turned(b, i, to);
        lemma_turned_pings(b, i, to);
        assert(a =~= b.push(x));
        lemma_kept_push(b, x);
        lemma_kept_push(c, x);
        if let Act::Sent { ps, .. } = x {
            assert(pings_due(b, ps) == pings_due(c, ps)) by {
                assert forall|k: PacketKind| probe_due(b, k) == probe_due(c, k) by {}
            }
        }
        assert(c.push(x).drop_last() =~= c);
        assert(b.push(x).drop_last() =~= b);
        assert forall|k: PacketKind| #[trigger] probe_due(turned(a, i, to), k) == probe_due(a, k) by {
            assert(probe_due(c, k) == probe_due(b, k));
        }
    }
}

proof fn lemma_pathed_pings(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        0 <= n,
    ensures
        same_due(a, pathed(h, a, n, from, to)),
        pings_kept(pathed(h, a, n, from, to)) == pings_kept(a),
{
    lemma_last_opened(a, n);
    reveal(pathed);
    if last_opened(a, n) > 0 {
        lemma_turned_pings(a, last_opened(a, n), to);
    }
}

// =====================================================================================================================
// Steps
// =====================================================================================================================

/// The acts of a step: none is a datagram, and a PTO's is one.
proof fn lemma_step_plain(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    ensures
        forall|x: int| 0 <= x < step_acts(a, act, b, addrs).len() ==> !((#[trigger] step_acts(a, act, b, addrs)[x]) is Sent) && (step_acts(a, act, b, addrs)[x] is Pto ==> act is Pto),
{
    lemma_step_rec(a, act, b, addrs);
    if !(act is Pto) {
        crate::probed::lemma_step_kinds(a, act, b, addrs);
    }
}

proof fn lemma_dues_step(xs: Seq<Act>, a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        ld_step(a, act, b),
        a.v.probes_owed.len() == 3,
        dues(xs, a),
        pings_kept(xs),
    ensures
        dues(xs + step_acts(a, act, b, addrs), b),
        pings_kept(xs + step_acts(a, act, b, addrs)),
{
    hide(ld_step);
    let ys = step_acts(a, act, b, addrs);
    if let LdAct::Pto { e, .. } = act {
        assert(rfc_pto_time_and_space(a.v, e) is Some) by {
            reveal(ld_step);
        }
        let y = Act::Pto { k: rfc_pto_time_and_space(a.v, e)->Some_0.1 };
        assert(xs + ys =~= xs.push(y));
        lemma_kept_push(xs, y);
        lemma_due_push(xs, y);
    } else {
        lemma_step_plain(a, act, b, addrs);
        lemma_rec_cat(xs, ys);
        assert forall|k: PacketKind| #[trigger] owes_in(b, k) implies probe_due(xs + ys, k) by {
            lemma_owes_step(a, act, b, k);
            assert(owes_in(a, k));
        }
    }
}

/// Steps `i` to `j` after the acts `a`.
#[verifier::spinoff_prover]
proof fn lemma_dues_range(a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        dues(a, r.at(i)),
        pings_kept(a),
    ensures
        dues(a + run_acts(r, addrs, i, j), r.at(j)),
        pings_kept(a + run_acts(r, addrs, i, j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        let m = j - 1;
        lemma_dues_range(a, r, addrs, i, m);
        let (b, act) = (a + run_acts(r, addrs, i, m), r.steps[m].act);
        quic::api_spec::ld_thm::lemma_at(r, m);
        quic::api_spec::ld_fate::lemma_fit(r, m);
        lemma_dues_step(b, r.at(m), act, r.at(j), addrs);
        assert(a + run_acts(r, addrs, i, j) =~= b + step_acts(r.at(m), act, r.steps[m].to, addrs));
    }
}

/// Steps with no PTO among them make no space owe a probe.
proof fn lemma_owes_range(r: LdRun, o: int, i: int, j: int)
    requires
        ld_ok(r),
        unfired(r, o),
        0 <= o <= i <= j <= r.steps.len(),
    ensures
        forall|k: PacketKind| #[trigger] owes_in(r.at(j), k) ==> owes_in(r.at(i), k),
    decreases j - i,
{
    if i < j {
        let m = j - 1;
        lemma_owes_range(r, o, i, m);
        quic::api_spec::ld_thm::lemma_at(r, m);
        quic::api_spec::ld_fate::lemma_fit(r, m);
        assert(!(r.steps[m].act is Pto)) by {
            reveal(unfired);
        }
        assert forall|k: PacketKind| #[trigger] owes_in(r.at(j), k) implies owes_in(r.at(i), k) by {
            lemma_owes_step(r.at(m), r.steps[m].act, r.at(j), k);
            assert(owes_in(r.at(m), k));
        }
    }
}

proof fn lemma_dues_join(a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= i <= j <= r.steps.len(),
        a.len() > 0 || unfired(r, o),
        dues(a, r.at(i)),
        pings_kept(a),
    ensures
        dues(join(a, run_acts(r, addrs, i, j)), r.at(j)),
        pings_kept(join(a, run_acts(r, addrs, i, j))),
        join(a, run_acts(r, addrs, i, j)).len() >= a.len(),
{
    if a.len() > 0 {
        lemma_dues_range(a, r, addrs, i, j);
    } else {
        lemma_owes_range(r, o, i, j);
        assert forall|k: PacketKind| #[trigger] owes_in(r.at(j), k) implies probe_due(a, k) by {
            assert(owes_in(r.at(i), k));
        }
    }
}

// =====================================================================================================================
// A unit that sends nothing for the life
// =====================================================================================================================

proof fn lemma_quiet_put(a: Seq<Act>, x: Act)
    requires
        !(x is Sent),
    ensures
        same_due(a, put(a, x)),
        pings_kept(put(a, x)) == pings_kept(a),
        put(a, x).len() >= a.len(),
{
    if !is_rec(x) {
        lemma_kept_push(a, moved(a, x));
        lemma_due_push(a, moved(a, x));
    }
}

proof fn lemma_quiet_all(b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent),
    ensures
        pings_kept(put_all(b, xs)) == pings_kept(b),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Sent) by {
            assert(ys[i] == xs[i]);
        }
        lemma_quiet_all(b, ys);
        assert(!(xs[xs.len() - 1] is Sent));
        lemma_quiet_put(put_all(b, ys), xs.last());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_weave(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent),
        b.len() > 0 || unfired(r, o),
        dues(b, r.at(o)),
        pings_kept(b),
    ensures
        o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        dues(weave(r, addrs, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n))),
        pings_kept(weave(r, addrs, tx, o, b, xs, n)),
        weave(r, addrs, tx, o, b, xs, n).len() >= b.len(),
    decreases n,
{
    let j = stop(r, tx, o, xs, n);
    if n == 0 {
        lemma_nth_in(r.steps, tx, o, marks_in(xs, tx, 0));
        lemma_dues_join(b, r, addrs, o, o, j);
    } else {
        let (a, x, i) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1], stop(r, tx, o, xs, n - 1));
        lemma_quiet_weave(r, addrs, tx, o, b, xs, n - 1);
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
        lemma_quiet_put(a, x);
        assert forall|k: PacketKind| #[trigger] owes_in(r.at(i), k) implies probe_due(put(a, x), k) by {
            assert(probe_due(a, k));
        }
        lemma_dues_join(put(a, x), r, addrs, o, i, j);
    }
}

proof fn lemma_quiet_woven(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent),
        b.len() > 0 || unfired(r, o),
        dues(b, r.at(o)),
        pings_kept(b),
    ensures
        dues(woven(r, addrs, tx, o, b, xs), r.now_state()),
        pings_kept(woven(r, addrs, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_quiet_weave(r, addrs, tx, o, b, xs, n);
    lemma_dues_join(weave(r, addrs, tx, o, b, xs, n), r, addrs, o, stop(r, tx, o, xs, n), r.steps.len() as int);
}

// =====================================================================================================================
// A unit that sends
// =====================================================================================================================

/// Steps with no PTO among them have acts that change nothing.
proof fn lemma_calm_range(a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int)
    requires
        unfired(r, o),
        0 <= o <= i,
    ensures
        same_due(a, join(a, run_acts(r, addrs, i, j))),
        pings_kept(join(a, run_acts(r, addrs, i, j))) == pings_kept(a),
    decreases j - i,
{
    let ys = run_acts(r, addrs, i, j);
    if a.len() > 0 {
        if j <= i || j > r.steps.len() {
            assert(a + ys =~= a);
        } else {
            let m = j - 1;
            let (b, zs) = (a + run_acts(r, addrs, i, m), step_acts(r.at(m), r.steps[m].act, r.steps[m].to, addrs));
            lemma_calm_range(a, r, addrs, o, i, m);
            assert(!(r.steps[m].act is Pto)) by {
                reveal(unfired);
            }
            lemma_step_plain(r.at(m), r.steps[m].act, r.steps[m].to, addrs);
            lemma_rec_cat(b, zs);
            assert(a + ys =~= b + zs);
            assert forall|k: PacketKind| #[trigger] probe_due(a + ys, k) == probe_due(a, k) by {
                assert(probe_due(b, k) == probe_due(a, k));
            }
        }
    }
}

/// So a transmit's acts woven with its steps are, for PINGs, the acts alone.
#[verifier::spinoff_prover]
proof fn lemma_sent_weave(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        unfired(r, o),
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        pings_kept(b + xs),
    ensures
        same_due(b + xs.take(n), weave(r, addrs, true, o, b, xs, n)),
        pings_kept(b + xs.take(n)),
        pings_kept(weave(r, addrs, true, o, b, xs, n)),
    decreases n,
{
    lemma_kept_prefix(b, xs, n);
    let c = b + xs.take(n);
    if n == 0 {
        assert(c =~= b);
        lemma_calm_range(b, r, addrs, o, o, stop(r, true, o, xs, 0));
    } else {
        let (a, x, d) = (weave(r, addrs, true, o, b, xs, n - 1), xs[n - 1], b + xs.take(n - 1));
        let i = stop(r, true, o, xs, n - 1);
        lemma_sent_weave(r, addrs, o, b, xs, n - 1);
        lemma_nth_in(r.steps, true, o, marks_in(xs, true, n - 1));
        assert(x is Sent);
        assert(c =~= d.push(x));
        lemma_kept_push(d, x);
        lemma_kept_push(a, x);
        let ps = x->Sent_ps;
        assert(pings_due(a, ps)) by {
            assert forall|k: PacketKind| probe_due(a, k) == probe_due(d, k) by {}
        }
        let e = put(a, x);
        assert(e == a.push(x));
        assert(e.drop_last() =~= a && c.drop_last() =~= d);
        lemma_calm_range(e, r, addrs, o, i, stop(r, true, o, xs, n));
        assert forall|k: PacketKind| #[trigger] probe_due(weave(r, addrs, true, o, b, xs, n), k) == probe_due(c, k) by {
            assert(probe_due(a, k) == probe_due(d, k));
            assert(probe_due(e, k) == probe_due(c, k));
        }
    }
}

proof fn lemma_kept_prefix(b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        pings_kept(b + xs),
        0 <= n <= xs.len(),
    ensures
        pings_kept(b + xs.take(n)),
    decreases xs.len() - n,
{
    if n == xs.len() {
        assert(xs.take(n) =~= xs);
    } else {
        lemma_kept_prefix(b, xs, n + 1);
        assert(b + xs.take(n + 1) =~= (b + xs.take(n)).push(xs[n]));
        lemma_kept_push(b + xs.take(n), xs[n]);
    }
}

proof fn lemma_sent_woven(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        unfired(r, o),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        pings_kept(b + xs),
        dues(b + xs, r.now_state()),
    ensures
        dues(woven(r, addrs, true, o, b, xs), r.now_state()),
        pings_kept(woven(r, addrs, true, o, b, xs)),
{
    let n = xs.len() as int;
    let (a, i) = (weave(r, addrs, true, o, b, xs, n), stop(r, true, o, xs, n));
    lemma_sent_weave(r, addrs, o, b, xs, n);
    lemma_nth_in(r.steps, true, o, marks_in(xs, true, n));
    lemma_calm_range(a, r, addrs, o, i, r.steps.len() as int);
    assert(xs.take(n) =~= xs);
    assert forall|k: PacketKind| #[trigger] owes_in(r.now_state(), k) implies probe_due(woven(r, addrs, true, o, b, xs), k) by {
        assert(probe_due(b + xs, k));
        assert(probe_due(a, k) == probe_due(b + xs, k));
    }
}

/// What a transmit adds: a datagram whose PINGs were owed.
proof fn lemma_dgram_due(b: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, x: Act)
    requires
        quictls::api_spec::qs_step::transmit_step(p, now, q, Some(path), out),
        p.h3s.conn.v_phase_spec() is Open ==> rec_at(p.h3s.conn, now) && dues(b, p.h3s.conn.ld.now_state()),
        pings_kept(b),
        x matches Act::Sent { ps, .. } && ps == last_dgram(q).packets,
    ensures
        pings_kept(b.push(x)),
        q.h3s.conn.v_phase_spec() is Open ==> dues(b.push(x), q.h3s.conn.ld.now_state()),
{
    lemma_ping_transmit(p, now, q, Some(path), out);
    let ps = last_dgram(q).packets;
    let (r, s) = (p.h3s.conn.ld, q.h3s.conn.ld);
    assert(pings_due(b, ps)) by {
        assert forall|j: int| 0 <= j < ps.len() && only_pings((#[trigger] ps[j]).frames) implies probe_due(b, ps[j].kind) by {
            let fs = ps[j].frames;
            let i = choose|i: int| 0 <= i < fs.len() && ack_eliciting(quic::frame::spec_frame_type(#[trigger] fs[i]));
            assert(ps[j].frames[i] is Ping);
            assert(owes_in(r.now_state(), ps[j].kind));
        }
    }
    lemma_kept_push(b, x);
    if q.h3s.conn.v_phase_spec() is Open {
        assert(b.push(x).drop_last() =~= b);
        assert forall|k: PacketKind| #[trigger] owes_in(s.now_state(), k) implies probe_due(b.push(x), k) by {
            assert(quic::api_spec::acks::owes_probe(s, k));
            assert(quic::api_spec::acks::owes_probe(r, k));
            assert(owes_in(r.now_state(), k));
            assert(!probed_in(ps, k)) by {
                if probed_in(ps, k) {
                    let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames) && !path_probe(ps[i].frames);
                    assert(quic::api_spec::ld_sent::elic(ps[i]));
                }
            }
        }
    }
}

/// The transmits of a unit, `i` of them done, after the whole acts `b`.
#[verifier::spinoff_prover]
proof fn lemma_chain_pings(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, b: Seq<Act>, gs: Seq<Seq<nat>>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now) && dues(b, old.slots[c].q.h3s.conn.ld.now_state()),
        pings_kept(b),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        ({
            let (o, v, g) = (old.slots[c].q.h3s.conn, chain[i].h3s.conn, b + sent_acts(old.hist.len() as int, old.slots[c].q, chain[i], i, gs));
            &&& v.v_out_log().len() == o.v_out_log().len() + i
            &&& pings_kept(g)
            &&& v.v_phase_spec() is Open ==> o.v_phase_spec() is Open && rec_at(v, now) && v.ld.grew(o.ld) && unfired(v.ld, o.ld.steps.len() as int) && dues(g, v.ld.now_state())
        }),
    decreases i,
{
    let (n, q0) = (old.hist.len() as int, old.slots[c].q);
    let o = q0.h3s.conn;
    if i == 0 {
        assert(b + sent_acts(n, q0, chain[0], 0, gs) =~= b);
        lemma_grew_refl(o.ld);
        reveal(unfired);
    } else {
        let k = i - 1;
        lemma_chain_pings(old, c, now, new, chain, paths, b, gs, k);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, k));
        let e = new.hist[n + k];
        let (p, q) = (chain[k], chain[i]);
        let g = b + sent_acts(n, q0, p, k, gs);
        let x = Act::Sent { at: n + k, ps: last_dgram(q).packets, gens: gs[k] };
        lemma_sent_transmit(p, now, q, Some(paths[k]), ev_data(e));
        lemma_dgram_due(g, p, now, q, paths[k], ev_data(e), x);
        assert(g.push(x) =~= b + sent_acts(n, q0, q, i, gs));
        lemma_open_on(o.ld, p, now, q, Some(paths[k]), ev_data(e));
    }
}

/// A connection still open after one more transmit.
proof fn lemma_open_on(o: LdRun, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: Option<PathId>, out: Seq<u8>)
    requires
        quictls::api_spec::qs_step::transmit_step(p, now, q, path, out),
        p.h3s.conn.v_phase_spec() is Open ==> rec_at(p.h3s.conn, now) && p.h3s.conn.ld.grew(o) && unfired(p.h3s.conn.ld, o.steps.len() as int),
    ensures
        q.h3s.conn.v_phase_spec() is Open ==> p.h3s.conn.v_phase_spec() is Open && rec_at(q.h3s.conn, now) && q.h3s.conn.ld.grew(o) && unfired(q.h3s.conn.ld, o.steps.len() as int),
{
    lemma_rec_transmit(p, now, q, path, out);
    lemma_ping_transmit(p, now, q, path, out);
    if q.h3s.conn.v_phase_spec() is Open {
        let (r, s) = (p.h3s.conn.ld, q.h3s.conn.ld);
        lemma_grew_trans(o, r, s);
        reveal(unfired);
        reveal(LdRun::grew);
        assert forall|v: int| o.steps.len() <= v < s.steps.len() implies !((#[trigger] s.steps[v]).act is Pto) by {
            if v < r.steps.len() {
                assert(s.steps.take(r.steps.len() as int)[v] == r.steps[v]);
            }
        }
    }
}

/// A transmit unit, of the life it sends for.
#[verifier::spinoff_prover]
proof fn lemma_unit_pings(old: SpecServer, c: ConnId, now: u64, new: SpecServer, b: Seq<Act>, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now) && dues(b, old.slots[c].q.h3s.conn.ld.now_state()),
        pings_kept(b),
    ensures
        ({
            let (o, v) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            let g = b + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs);
            &&& pings_kept(g)
            &&& v.v_phase_spec() is Open ==> o.v_phase_spec() is Open && v.ld.grew(o.ld) && unfired(v.ld, o.ld.steps.len() as int) && dues(g, v.ld.now_state())
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_pings(old, c, now, new, chain, paths, b, gs, k);
    let (n, q0, p, q) = (old.hist.len() as int, old.slots[c].q, chain[k], chain[k + 1]);
    assert(q == new.slots[c].q);
    if q != p {
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        assert(sent_acts(n, q0, p, k, gs) =~= sent_acts(n, q0, q, k, gs)) by {
            assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
        }
        lemma_open_on(q0.h3s.conn.ld, p, now, q, None, Seq::empty());
        lemma_ping_transmit(p, now, q, None, Seq::empty());
        if q.h3s.conn.v_phase_spec() is Open {
            let g = b + sent_acts(n, q0, q, k, gs);
            assert forall|k: PacketKind| #[trigger] owes_in(q.h3s.conn.ld.now_state(), k) implies probe_due(g, k) by {
                assert(quic::api_spec::acks::owes_probe(q.h3s.conn.ld, k));
                assert(owes_in(p.h3s.conn.ld.now_state(), k));
            }
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The whole lives `fs` of the lives `w` at the view `s`.
#[verifier::opaque]
pub open spec fn pings_at(s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& forall|j: int| 0 <= j < fs.len() ==> pings_kept(#[trigger] fs[j])
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> dues(
        fs[w.who[c]],
        s.slots[c].q.h3s.conn.ld.now_state(),
    )
}

/// The acts of life `j` before a unit, whole, and those that it did in it.
pub open spec fn parts(w: World, w2: World, fs: Seq<Seq<Act>>, j: int) -> (Seq<Act>, Seq<Act>) {
    if j < w.ls.len() {
        (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
    } else {
        (Seq::empty(), w2.ls[j].acts.skip(0))
    }
}

/// The life of slot `c`, its connection open after the unit, from its acts woven.
#[verifier::spinoff_prover]
proof fn lemma_open_pings(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (b, xs) = parts(w, w2, fs, w2.who[c]);
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            pings_kept(a) && dues(a, new.slots[c].q.h3s.conn.ld.now_state())
        }),
    ensures
        pings_kept(whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
        dues(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    let j = w2.who[c];
    let (b, xs) = parts(w, w2, fs, j);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
    let g = whole_next(old, u, new, w, w2, fs)[j];
    if on_road(old, new, c) {
        lemma_pathed_pings(new.hist, a, b.len() as int, road(old, c), road(new, c));
        assert forall|k: PacketKind| #[trigger] owes_in(new.slots[c].q.h3s.conn.ld.now_state(), k) implies probe_due(g, k) by {
            assert(probe_due(a, k));
        }
    }
}

/// Life `j` after a unit that sent nothing for it.
#[verifier::spinoff_prover]
proof fn lemma_quiet_next(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        wholes(w.ls, fs),
        pings_at(old, w, fs),
        0 <= j < w2.ls.len(),
        !(u is Transmit) || j < w.ls.len() && w2.ls[j].acts == w.ls[j].acts,
    ensures
        pings_kept(whole_next(old, u, new, w, w2, fs)[j]),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> dues(
            whole_next(old, u, new, w, w2, fs)[j],
            new.slots[c].q.h3s.conn.ld.now_state(),
        ),
{
    let (b, xs) = parts(w, w2, fs, j);
    assert(pings_kept(b)) by {
        reveal(pings_at);
        reveal(pings_kept);
        reveal(wholes);
    }
    assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Sent) by {
        lemma_unit_grew(h, old, u, new, w, w2, j);
        let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
        assert(xs[i] == w2.ls[j].acts[n + i]);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies dues(
        whole_next(old, u, new, w, w2, fs)[j],
        new.slots[c].q.h3s.conn.ld.now_state(),
    ) && pings_kept(whole_next(old, u, new, w, w2, fs)[j]) by {
        lemma_quiet_open(h, old, u, new, w, w2, fs, c);
    }
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        assert(w2.who.contains_key(leader(w2, j)));
    } else {
        lemma_quiet_all(b, xs);
        reveal(whole_next);
    }
}

/// A slot's life has begun, whole or not.
#[verifier::spinoff_prover]
proof fn lemma_begun(s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        world_ok(s, w),
        wholes(w.ls, fs),
        w.who.contains_key(c),
    ensures
        fs[w.who[c]].len() > 0,
{
    let l = w.ls[w.who[c]];
    reveal(wholes);
    assert(ticks_ok(s.hist, l));
    assert(l.acts.len() > 0);
    assert(strip(fs[w.who[c]]) == strip(l.acts));
    lemma_strip_len(l.acts);
}

/// ... that slot `c` leads, open: it was there before the unit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        wholes(w.ls, fs),
        pings_at(old, w, fs),
        w2.who.contains_key(c) && w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        forall|i: int| 0 <= i < parts(w, w2, fs, w2.who[c]).1.len() ==> !((#[trigger] parts(w, w2, fs, w2.who[c]).1[i]) is Sent),
    ensures
        ({
            let (b, xs) = parts(w, w2, fs, w2.who[c]);
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            pings_kept(a) && dues(a, new.slots[c].q.h3s.conn.ld.now_state())
        }),
{
    let (b, xs) = parts(w, w2, fs, w2.who[c]);
    let (n, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let o = old.slots[c].q.h3s.conn.ld;
    let z = o.steps.len() as int;
    assert(z <= n.steps.len() && n.at(z) == o.now_state()) by {
        reveal(LdRun::grew);
        assert(n.steps.take(z) =~= o.steps);
    }
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_begun(old, w, fs, c);
    assert(pings_kept(b) && dues(b, o.now_state())) by {
        assert(fs.len() == w.ls.len()) by {
            reveal(wholes);
        }
        reveal(pings_at);
    }
    lemma_quiet_woven(n, m, u is Transmit, z, b, xs);
}

/// ... that the unit made.
#[verifier::spinoff_prover]
proof fn lemma_quiet_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        forall|i: int| 0 <= i < parts(w, w2, fs, w2.who[c]).1.len() ==> !((#[trigger] parts(w, w2, fs, w2.who[c]).1[i]) is Sent),
    ensures
        ({
            let (b, xs) = parts(w, w2, fs, w2.who[c]);
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            pings_kept(a) && dues(a, new.slots[c].q.h3s.conn.ld.now_state())
        }),
{
    let j = w2.who[c];
    let (b, xs) = parts(w, w2, fs, j);
    let (n, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    assert(!old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    let o = crate::home_tally::lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unfired(n, 0)) by {
        reveal(paired);
        reveal(unfired);
    }
    assert(pings_kept(b)) by {
        reveal(pings_kept);
    }
    assert(dues(b, n.at(0)));
    lemma_quiet_woven(n, m, u is Transmit, 0, b, xs);
}

/// Either way.
#[verifier::spinoff_prover]
proof fn lemma_quiet_open(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        wholes(w.ls, fs),
        pings_at(old, w, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        forall|i: int| 0 <= i < parts(w, w2, fs, w2.who[c]).1.len() ==> !((#[trigger] parts(w, w2, fs, w2.who[c]).1[i]) is Sent),
    ensures
        pings_kept(whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
        dues(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    hide(woven);
    assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
        reveal(unit_at);
        lemma_told_last(h, new, w2, c);
    }
    if w.who.contains_key(c) {
        lemma_quiet_on(h, old, u, new, w, w2, fs, c);
    } else {
        lemma_quiet_born(h, old, u, new, w, w2, fs, c);
    }
    lemma_open_pings(h, old, u, new, w, w2, fs, c);
}

/// The life that a transmit unit sent for.
#[verifier::spinoff_prover]
proof fn lemma_sent_pings(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        pings_at(run[i], led_of(run, units, i).0, whole_of(run, units, i)),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& pings_kept(whole_of(run, units, i + 1)[j])
            &&& run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open ==> dues(whole_of(run, units, i + 1)[j], run[i + 1].slots[c].q.h3s.conn.ld.now_state())
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let (j, now) = (w.who[c], u->Transmit_now);
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let ys = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(world_ok(old, w) && world_ok(new, w2) && recs_told(old, w) && unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    crate::home_end::lemma_sent_added(h, cfg, run, units, i);
    let (b, xs) = parts(w, w2, fs, j);
    assert(xs =~= ys);
    assert(sent_ok(old, c, now, new) && now == old.last_now);
    assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now)) by {
        assert(conn_rec(old.hist, w.ls[j].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
        reveal(conn_rec);
    }
    assert(pings_kept(b) && (old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> dues(b, old.slots[c].q.h3s.conn.ld.now_state()))) by {
        reveal(pings_at);
        reveal(wholes);
    }
    lemma_unit_pings(old, c, now, new, b, gs);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let (o, n) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
        assert(o.steps.len() <= n.steps.len()) by {
            reveal(LdRun::grew);
        }
        lemma_sent_woven(n, new.slots[c].addrs, o.steps.len() as int, b, xs);
        lemma_open_pings(h, old, u, new, w, w2, fs, c);
    } else {
        crate::home_end::lemma_put_all_sent(b, xs);
        reveal(whole_next);
        assert(led(w2, j));
        let e = leader(w2, j);
        assert(w2.who.contains_key(e) && w2.who[e] == j);
        assert(e == c);
    }
}

/// Every life of a run, whole, at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_pings_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        pings_at(run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(pings_at);
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, k));
        lemma_pings_upto(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        assert(gs == whole_next(old, u, new, w, w2, fs));
        assert(gs.len() == w2.ls.len()) by {
            reveal(whole_next);
        }
        assert forall|j: int| 0 <= j < gs.len() implies pings_kept(#[trigger] gs[j]) && forall|c: ConnId| #[trigger]
            w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> dues(gs[j], new.slots[c].q.h3s.conn.ld.now_state()) by {
            if u is Transmit {
                crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
                let c = u->Transmit_slot;
                if w.who[c] == j {
                    lemma_sent_pings(h, cfg, run, units, i, c);
                    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && w2.who[e] == j implies e == c by {
                        reveal(unit_at);
                        assert(w2.who.contains_key(c));
                    }
                } else {
                    lemma_quiet_next(h, old, u, new, w, w2, fs, j);
                }
            } else {
                lemma_quiet_next(h, old, u, new, w, w2, fs, j);
            }
        }
        reveal(pings_at);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies dues(
            gs[w2.who[c]],
            new.slots[c].q.h3s.conn.ld.now_state(),
        ) by {
            assert(0 <= w2.who[c] < w2.ls.len()) by {
                reveal(unit_at);
            }
            assert(pings_kept(gs[w2.who[c]]));
        }
    }
}

/// Of the whole lives at the end.
pub proof fn lemma_pings_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> pings_kept((#[trigger] whole(run, units, ls)[j]).acts),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_pings_upto(h, cfg, run, units, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(whole_of(run, units, n).len() == ls.len()) by {
        reveal(lives_are);
        reveal(wholes);
    }
    reveal(pings_at);
}

} // verus!
