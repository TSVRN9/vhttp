//! The floor of a lost batch, over the packets of the log (RFC 9002 §7.6.2): an ACK frame of a space comes in no packet once a packet of a
//! later space has come (RFC 9001 §4.9), so `floors` is kept by every packet that a call enters in the log (`lemma_ran_floors`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_early::lemma_got_live;
use super::qs_fed::*;
use super::qs_gone::*;
use super::qs_link::*;
use super::qs_ran::*;
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
use quic::api::recovery::sp;
use quic::api_spec::ld_floor::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_order::*;
use quic::api_spec::ld_persist::ordered;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_gone::given_up;
use quic::api_spec::ld_run::{ld_ok, LdRun, LdState};
use quic::api_spec::ld_run::lemma_grew_trans;
use quic::api_spec::ld_after::*;
use quic::payload::PacketKind;
use tls::config::SpecCertChain;
use tls::server::*;

verus! {

pub open spec fn some_got(log: Seq<TlsCall>, k: PacketKind) -> bool {
    exists|pn: u64| #[trigger] was_got(log, k, pn)
}

/// An ACK frame of a space came in a packet of it.
#[verifier::opaque]
pub open spec fn named_got(s: LdState, log: Seq<TlsCall>) -> bool {
    forall|k: PacketKind| (#[trigger] s.la[sp(k)]) is Some ==> some_got(log, k)
}

/// The log's first `m` entries, of a TLS run that stopped nowhere, stopped nowhere.
proof fn lemma_none_before(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, m: int)
    requires
        0 <= m <= x.len(),
        tls_fold(cfg, tp, x).2 is None,
    ensures
        tls_fold(cfg, tp, x.take(m)).2 is None,
    decreases x.len(),
{
    hide(spec_on_crypto);
    if m == x.len() {
        assert(x.take(m) =~= x);
    } else {
        let a = x.drop_last();
        assert(a.take(m) =~= x.take(m));
        lemma_none_before(cfg, tp, a, m);
    }
}

proof fn lemma_acts_first(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, m: int)
    requires
        0 < m <= x.len(),
        acts_ok(cfg, tp, x),
    ensures
        acts_ok(cfg, tp, x.take(m)),
{
    reveal(acts_ok);
    let a = x.take(m);
    assert forall|i: int| 0 <= i < a.len() implies may_follow(cfg, tp, a.take(i), #[trigger] a[i]) by {
        assert(a.take(i) =~= x.take(i));
        assert(a[i] == x[i]);
    }
}

/// When a packet of `k` is taken, no ACK frame of a later space had come.
proof fn lemma_last_at(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, m: int, s: LdState)
    requires
        acts_ok(cfg, tp, log),
        initials_early(got_pkts(log)),
        tls_fold(cfg, tp, log).2 is None,
        0 <= m < log.len(),
        log[m] is Got,
        named_got(s, log.take(m)),
    ensures
        last_space(s, log[m]->Got_p.kind),
{
    let (a, k) = (log.take(m), log[m]->Got_p.kind);
    lemma_got_live(cfg, tp, log, m);
    assert forall|j: PacketKind| sp(j) > sp(k) implies (#[trigger] s.la[sp(j)]) is None by {
        if s.la[sp(j)] is Some {
            assert(some_got(a, j)) by {
                reveal(named_got);
            }
            let pn = choose|pn: u64| #[trigger] was_got(a, j, pn);
            if j is OneRtt {
                assert(m > 0) by {
                    reveal(was_got);
                }
                lemma_acts_first(cfg, tp, log, m);
                lemma_none_before(cfg, tp, log, m);
                lemma_app_done(cfg, tp, a, pn);
                if k is Initial {
                    lemma_done_got(cfg, tp, log, m);
                    let q = choose|q: u64| #[trigger] was_got(a, PacketKind::Handshake, q);
                    assert(gone(cfg, tp, a, k));
                }
            } else {
                assert(gone(cfg, tp, a, k));
            }
            assert(false);
        }
    }
}

/// The entries `i` to `j` of the log.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_floors(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        acts_ok(cfg, tp, log),
        initials_early(got_pkts(log)),
        tls_fold(cfg, tp, log).2 is None,
        b.is_prefix_of(log),
        i <= b.len(),
        ld_ok(n),
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_answer(of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames)),
        floors(o),
        named_got(o.now_state(), b.take(i as int)),
    ensures
        n.grew(o),
        unpumped(o, n),
        floors(n),
        named_got(n.now_state(), b),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        assert(b.take(i as int) =~= b);
        lemma_idle_grew(o, n);
        lemma_floors_idle(o, n);
        lemma_idle_unpumped(o, n);
        reveal(named_got);
    } else {
        let a = b.drop_last();
        let e = b[b.len() - 1];
        let m = choose|m: LdRun| log_ran(o, m, a, i, now) && #[trigger] entry_ran(m, n, a, b.last(), now);
        assert forall|k: int| i <= k < a.len() && (#[trigger] a[k]) is Got implies no_answer(of_kind(a[k]->Got_p.kind, a[k]->Got_p.frames)) by {
            assert(a[k] == b[k]);
        }
        assert(a.take(i as int) =~= b.take(i as int));
        assert(a =~= log.take(b.len() - 1) && log[b.len() - 1] == e);
        assert(a.push(e) =~= b);
        lemma_got_push(a, e);
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            let t = ack_tp_in(a.take(e->Got_seen as int));
            lemma_frames_grew(m, n, xs, now, t);
            lemma_ok_before(m, n);
            lemma_ran_floors(cfg, tp, log, o, m, a, i, now);
            lemma_last_at(cfg, tp, log, b.len() - 1, m.now_state());
            lemma_floors_frames(m, n, p.kind, xs, now, t);
            lemma_frames_unpumped(m, n, xs, now, t);
            assert(was_got(b, p.kind, p.pn));
        } else {
            lemma_idle_grew(m, n);
            lemma_ok_before(m, n);
            lemma_ran_floors(cfg, tp, log, o, m, a, i, now);
            lemma_floors_idle(m, n);
            lemma_idle_unpumped(m, n);
        }
        lemma_grew_trans(o, m, n);
        lemma_unpumped_cat(o, m, n);
        reveal(named_got);
        assert forall|k: PacketKind| (#[trigger] n.now_state().la[sp(k)]) is Some implies some_got(b, k) by {
            if !(e is Got && e->Got_p.kind == k) {
                assert(n.now_state().la[sp(k)] == m.now_state().la[sp(k)]);
                assert(some_got(a, k));
                let pn = choose|pn: u64| #[trigger] was_got(a, k, pn);
                assert(was_got(b, k, pn));
            }
        }
    }
}

proof fn lemma_ok_before(m: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(m),
    ensures
        ld_ok(m),
{
    quic::api_spec::ld_run::lemma_grew_refl(m);
    lemma_before(m, m, n);
}

/// The spaces before one that an ACK frame came in are given up.
pub proof fn lemma_ordered(cfg: Seq<SpecCertChain>, tp: Seq<u8>, q: SpecQuicServer)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        gone_told(q),
        named_got(q.h3s.conn.ld.now_state(), q.log),
        acts_ok(cfg, tp, q.log),
        tls_fold(cfg, tp, q.log).2 is None,
        done_at(cfg, tp, q.log) ==> q.tls.hs.phase is Complete,
    ensures
        ordered(q.h3s.conn.ld.now_state()),
{
    reveal(gone_told);
    let s = q.h3s.conn.ld.now_state();
    assert forall|k: PacketKind, j: PacketKind| sp(k) < sp(j) && (#[trigger] s.la[sp(j)]) is Some implies #[trigger] given_up(s, k) by {
        assert(some_got(q.log, j)) by {
            reveal(named_got);
        }
        let pn = choose|pn: u64| #[trigger] was_got(q.log, j, pn);
        if j is OneRtt {
            lemma_app_done(cfg, tp, q.log, pn);
        } else {
            assert(hs_got(q.log));
        }
    }
}

/// The entries of a log leave the recovery owing nothing, whatever TLS made of them.
pub proof fn lemma_ran_owed(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        ld_ok(n),
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_answer(of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames)),
        quic::api_spec::ld_floor::kept_up(o),
    ensures
        n.grew(o),
        quic::api_spec::ld_floor::kept_up(n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_grew(o, n);
        quic::api_spec::ld_floor::lemma_owed_idle(o, n);
    } else {
        let a = b.drop_last();
        let e = b[b.len() - 1];
        let m = choose|m: LdRun| log_ran(o, m, a, i, now) && #[trigger] entry_ran(m, n, a, b.last(), now);
        assert forall|k: int| i <= k < a.len() && (#[trigger] a[k]) is Got implies no_answer(of_kind(a[k]->Got_p.kind, a[k]->Got_p.frames)) by {
            assert(a[k] == b[k]);
        }
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            let t = ack_tp_in(a.take(e->Got_seen as int));
            lemma_frames_grew(m, n, xs, now, t);
            lemma_ok_before(m, n);
            lemma_ran_owed(o, m, a, i, now);
            quic::api_spec::ld_floor::lemma_owed_frames(m, n, xs, now, t);
        } else {
            lemma_idle_grew(m, n);
            lemma_ok_before(m, n);
            lemma_ran_owed(o, m, a, i, now);
            quic::api_spec::ld_floor::lemma_owed_idle(m, n);
        }
        lemma_grew_trans(o, m, n);
    }
}

} // verus!
