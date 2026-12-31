//! `born_rtt::lemma_end_rtt` for a connection whose earlier packets had ACKs: only the packets the ending call logged need be quiet, for
//! what those before them made of the RTT estimate is what the call began with.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cuts::*;
use super::rans::*;
use quic::aead::SpecKeyPair;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::born_logged;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use quic::api::recovery::{rec_init, rtt_init, AckTp};
use crate::api_spec::qs_ran::ack_tp_in;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::evict::path_slot;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::calm;
use quic::api_spec::ld_run::*;
use quic::api_spec::ld_rtt::{lemma_rtt_like, rtt_like};
use quic::conn::conn_ld_ok;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::tp::TransportParams;

use super::born_rtt::rtt_quiet;

verus! {

/// No packet `b` says was taken from entry `i` on has a frame that loss recovery takes an RTT sample from.
pub open spec fn quiet_from(b: Seq<TlsCall>, i: int) -> bool {
    forall|k: int| i <= k < b.len() ==> (#[trigger] b[k] matches TlsCall::Got { p, .. } ==> rtt_quiet(p.frames))
}

proof fn lemma_quiet_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is Ack) && !(xs[i].1 is PathResponse),
    ensures
        ld_idle(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() > 0 {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_quiet_frames(o, a, xs.drop_last(), now, tp);
        assert(xs.last() == xs[xs.len() - 1]);
        assert(b == a);
        lemma_idle_cat(o, a, n);
    }
}

proof fn lemma_from_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        quiet_from(b, i as int),
    ensures
        ld_idle(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() > i {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        assert(quiet_from(b.drop_last(), i as int)) by {
            assert forall|k: int| i <= k < b.drop_last().len() implies (#[trigger] b.drop_last()[k] matches TlsCall::Got { p, .. } ==> rtt_quiet(p.frames)) by {
                assert(b.drop_last()[k] == b[k]);
            }
        }
        lemma_from_ran(o, m, b.drop_last(), i, now);
        assert(b.last() == b[b.len() - 1]);
        if let TlsCall::Got { p, seen, .. } = b.last() {
            let xs = of_kind(p.kind, p.frames);
            assert forall|j: int| 0 <= j < xs.len() implies !((#[trigger] xs[j]).1 is Ack) && !(xs[j].1 is PathResponse) by {
                assert(xs[j].1 == p.frames[j]);
            }
            lemma_quiet_frames(m, n, xs, now, ack_tp_in(b.drop_last().take(seen as int)));
        }
        lemma_idle_cat(o, m, n);
    }
}

proof fn lemma_from_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_cut(o, n, b, i, now),
        quiet_from(b, i as int),
    ensures
        ld_idle(o, n),
{
    reveal(log_cut);
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    let t = b.take(j);
    assert(quiet_from(t, i as int)) by {
        assert forall|k: int| i <= k < t.len() implies (#[trigger] t[k] matches TlsCall::Got { p, .. } ==> rtt_quiet(p.frames)) by {
            assert(t[k] == b[k]);
        }
    }
    lemma_from_ran(o, m, t, i, now);
    if j < b.len() {
        if let TlsCall::Got { p, seen, .. } = b[j] {
            let tp = ack_tp_in(t.take(seen as int));
            let xs = of_kind(p.kind, p.frames);
            reveal(ld_upto);
            let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp);
            let ys = xs.take(f);
            assert forall|k: int| 0 <= k < ys.len() implies !((#[trigger] ys[k]).1 is Ack) && !(ys[k].1 is PathResponse) by {
                assert(ys[k].1 == p.frames[k]);
            }
            lemma_quiet_frames(m, n, ys, now, tp);
        }
    }
    lemma_idle_cat(o, m, n);
}

/// A call that ended an open connection leaves the RTT estimate of every path it had as it was, if no packet it took had an ACK or a
/// PATH_RESPONSE.
pub proof fn lemma_end_rtt_at(old: SpecQuicServer, new: SpecQuicServer, t: u64, z: PathId)
    requires
        crate::shut::call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        quiet_from(new.log, old.log.len() as int),
        old.h3s.conn.ld.now_state().v.rtt.contains_key(z),
        old.h3s.conn.ld.now_state().v.cc.contains_key(z),
    ensures
        conn_ld_ok(new.h3s.conn),
        new.h3s.conn.ld.now_state().v.rtt[z].smoothed == old.h3s.conn.ld.now_state().v.rtt[z].smoothed,
        new.h3s.conn.ld.now_state().v.rtt[z].var == old.h3s.conn.ld.now_state().v.rtt[z].var,
        crate::api_spec::qs_gone::timer_told(old),
{
    super::unheard::lemma_call_led(old, new, t);
    lemma_ended_by(old, new, t);
    let (a, b) = (old.h3s.conn.ld, new.h3s.conn.ld);
    let now = clamped(t, old.h3s.conn.now);
    assert(exists|m: LdRun| #[trigger] calm(a, m) && log_cut(m, b, new.log, old.log.len(), now)) by {
        reveal(ended_by);
    }
    let m = choose|m: LdRun| #[trigger] calm(a, m) && log_cut(m, b, new.log, old.log.len(), now);
    lemma_from_cut(m, b, new.log, old.log.len(), now);
    assert(ld_ok(b)) by {
        reveal(conn_ld_ok);
    }
    lemma_calm_rtt(a, m, b, z);
}

/// A call that ended an open connection on the one path leaves its RTT estimate as it was, if no packet it took had an ACK or a
/// PATH_RESPONSE.
pub proof fn lemma_end_rtt_from(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        crate::shut::call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        quiet_from(new.log, old.log.len() as int),
        old.h3s.conn.ld.now_state().v.rtt.contains_key(0),
        old.h3s.conn.ld.now_state().v.cc.contains_key(0),
    ensures
        conn_ld_ok(new.h3s.conn),
        new.h3s.conn.ld.now_state().v.rtt[0].smoothed == old.h3s.conn.ld.now_state().v.rtt[0].smoothed,
        new.h3s.conn.ld.now_state().v.rtt[0].var == old.h3s.conn.ld.now_state().v.rtt[0].var,
        crate::api_spec::qs_gone::timer_told(old),
{
    lemma_end_rtt_at(old, new, t, 0);
}

/// Steps that no ACK caused and that start no estimator again, then steps no frame decides: the estimate stands.
proof fn lemma_calm_rtt(a: LdRun, m: LdRun, b: LdRun, z: PathId)
    requires
        calm(a, m),
        ld_idle(m, b),
        ld_ok(b),
        a.now_state().v.rtt.contains_key(z),
        a.now_state().v.cc.contains_key(z),
    ensures
        b.now_state().v.rtt[z].smoothed == a.now_state().v.rtt[z].smoothed,
        b.now_state().v.rtt[z].var == a.now_state().v.rtt[z].var,
{
    let i = a.steps.len() as int;
    assert(m.first == a.first && a.steps.is_prefix_of(m.steps) && forall|v: int| i <= v < m.steps.len() ==> !((#[trigger] m.steps[v]).act is Sample) && !(
        m.steps[v].act is Reset)) by {
        reveal(calm);
        reveal(LdRun::grew);
    }
    assert(b.first == m.first && m.steps.len() <= b.steps.len() && b.steps.take(m.steps.len() as int) == m.steps && forall|v: int| m.steps.len() <= v
        < b.steps.len() ==> no_frames((#[trigger] b.steps[v]).act)) by {
        reveal(ld_idle);
    }
    assert(m.first == a.first && i <= m.steps.len() && m.steps.take(i) =~= a.steps);
    assert(b.at(i) == a.now_state()) by {
        if i > 0 {
            assert(b.steps[i - 1] == b.steps.take(m.steps.len() as int)[i - 1]);
            assert(m.steps[i - 1] == m.steps.take(i)[i - 1]);
        }
    }
    assert forall|v: int| i <= v < b.steps.len() implies !((#[trigger] b.steps[v]).act is Sample) && !(b.steps[v].act is Reset) by {
        if v < m.steps.len() {
            assert(b.steps[v] == b.steps.take(m.steps.len() as int)[v]);
        }
    }
    lemma_rtt_like(b, i, b.steps.len() as int, z);
}

} // verus!
