//! The call that ended an open connection by one packet, TLS's call right before it: `pump_backlog` hands TLS what waits and then
//! takes the 1-RTT packet it kept (RFC 9001 §5.7).
//! `lemma_fed_receive` and `lemma_fed_pump` cut such a call where TLS had answered and the packet was not yet taken: the loss
//! recovery `z` that the entries before the packet's left, from which the packet's first frames were taken, and the server `v`
//! as the refeed found it.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::heard_one::*;
use super::rans::*;
use super::unheard::*;
use crate::api_spec::qs_acts::{is_tls, no_rx};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_heard::log_by;
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_second::mid_told;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_run::*;
use quic::api_spec::p4d_pipe::*;
use quic::conn::{conn_ld_ok, peer_tp_stands};
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;

verus! {

/// Entry `k` of the log `b` is the one packet taken since `a`.
#[verifier::opaque]
pub open spec fn last_got(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int) -> bool {
    &&& a.len() <= k < b.len() && b[k] is Got
    &&& forall|i: int| a.len() <= i < b.len() && i != k ==> !((#[trigger] b[i]) is Got)
}

/// Each step of `n` after `o`'s is one of the backlog (`LdAct::Pump`).
pub open spec fn pumps_alone(o: LdRun, n: LdRun) -> bool {
    forall|i: int| o.steps.len() <= i < n.steps.len() ==> (#[trigger] n.steps[i]).act is Pump
}

/// The call from `o` to `n` cut at its one packet, entry `k` of the log: `v` is the server as the refeed found it, `z` loss recovery
/// after the entries before the packet's, which went on from `m`, where the connection's own calm steps had brought it; and then the
/// packet's first `f` frames.
pub open spec fn fed_cut(o: SpecQuicServer, n: SpecQuicServer, k: int, f: int, m: LdRun, z: LdRun, v: SpecQuicServer, now: u64) -> bool {
    let p = n.log[k]->Got_p;
    let e = o.h3s.conn.ld;
    &&& 0 <= f <= p.frames.len()
    &&& calm(e, m) && quic::api_spec::ld_late::lossless(m, e.steps.len() as int) && pumps_alone(e, m)
    &&& quic::api_spec::ld_late::mads_by(m, e.steps.len() as int, ack_tp_in(o.log).mad)
    &&& log_ran(m, z, n.log.take(k), o.log.len(), now)
    &&& ld_frames(z, n.h3s.conn.ld, of_kind(p.kind, p.frames.take(f)), now, ack_tp_in(n.log.take(n.log[k]->Got_seen as int)))
    &&& conn_ld_ok(n.h3s.conn)
    &&& o.log.len() <= v.log.len() <= k && v.log == n.log.take(v.log.len() as int)
    &&& v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::OneRtt)
    &&& v.h3s.conn.hs.peer_tp is Some && n.h3s.conn.hs.peer_tp == v.h3s.conn.hs.peer_tp
    &&& tp_told(v.h3s.conn, v.tls)
    &&& crate::api_spec::qs_tls::params_ok(v.log, v.tls)
}

/// The history before entry `k`, the last packet's.
proof fn lemma_ran_before(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (LdRun, LdRun))
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got,
        forall|v: int| k < v < b.len() ==> !((#[trigger] b[v]) is Got),
    ensures
        log_ran(o, r.0, b.take(k), i, now),
        entry_ran(r.0, r.1, b.take(k), b[k], now),
        ld_idle(r.1, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    let c = b.drop_last();
    let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
    if k == b.len() - 1 {
        assert(b.take(k) =~= c);
        lemma_idle_refl(n);
        (m, n)
    } else {
        assert(c[k] == b[k]);
        assert forall|v: int| k < v < c.len() implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        let r = lemma_ran_before(o, m, c, i, k, now);
        assert(c.take(k) =~= b.take(k));
        assert(!(b[b.len() - 1] is Got));
        lemma_idle_cat(r.1, m, n);
        r
    }
}

/// All the frames of the packet of entry `k`.
proof fn lemma_all_before(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (z: LdRun)
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got && b[k]->Got_seen <= k,
        forall|v: int| k < v < b.len() ==> !((#[trigger] b[v]) is Got),
    ensures
        log_ran(o, z, b.take(k), i, now),
        ld_frames(z, n, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(b[k]->Got_p.frames.len() as int)), now, ack_tp_in(b.take(
            b[k]->Got_seen as int))),
{
    let r = lemma_ran_before(o, n, b, i, k, now);
    let p = b[k]->Got_p;
    let s = b[k]->Got_seen as int;
    assert(b.take(k).take(s) =~= b.take(s));
    assert(p.frames.take(p.frames.len() as int) =~= p.frames);
    lemma_frames_idle(r.0, r.1, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(s)));
    r.0
}

/// The first few, of a call that ended the connection.
proof fn lemma_cut_before(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (int, LdRun))
    requires
        log_cut(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got && b[k]->Got_seen <= k,
        forall|v: int| k < v < b.len() ==> !((#[trigger] b[v]) is Got),
    ensures
        0 <= r.0 <= b[k]->Got_p.frames.len(),
        log_ran(o, r.1, b.take(k), i, now),
        ld_frames(r.1, n, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(r.0)), now, ack_tp_in(b.take(b[k]->Got_seen as int))),
{
    assert(exists|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m)) by {
        reveal(log_cut);
    }
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    let (p, s) = (b[k]->Got_p, b[k]->Got_seen as int);
    let tp = ack_tp_in(b.take(s));
    if j == b.len() {
        assert(b.take(j) =~= b);
        let z = lemma_all_before(o, m, b, i, k, now);
        lemma_frames_idle(z, m, n, of_kind(p.kind, p.frames.take(p.frames.len() as int)), now, tp);
        (p.frames.len() as int, z)
    } else {
        assert(entry_cut(m, n, b.take(j), b[j], now) && none_got(b, j + 1));
        assert(b[j] is Got);
        assert(j == k);
        assert(b.take(k).take(s) =~= b.take(s));
        let xs = of_kind(p.kind, p.frames);
        assert(exists|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp)) by {
            reveal(ld_upto);
        }
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp);
        assert(xs.take(f) =~= of_kind(p.kind, p.frames.take(f)));
        (f, m)
    }
}

proof fn lemma_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        a.len() <= b.len(),
        a == b.take(a.len() as int),
{
    reveal(log_ext);
    assert(a =~= b.take(a.len() as int));
}

/// A call of TLS enters no packet.
proof fn lemma_no_got(a: Seq<TlsCall>, b: Seq<TlsCall>, rt: Seq<u8>, i: int)
    requires
        log_by(a, b, None, rt),
        a.len() <= i < b.len(),
    ensures
        !(b[i] is Got),
        log_ext(a, b),
{
    reveal(log_by);
    reveal(crate::api_spec::qs_heard::heard);
}

/// The settling after the refeed leaves the client's transport parameters.
proof fn lemma_settled(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        n.h3s.conn.hs.peer_tp == s.h3s.conn.hs.peer_tp,
        n.log == s.log,
{
    lemma_stood_settle(s, c, m, n, now, ev);
}

/// A refeed under 1-RTT that entered a packet found the connection open with 1-RTT live, and left its client's parameters.
#[verifier::spinoff_prover]
proof fn lemma_refed_on(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        b.h3s.conn == a.h3s.conn || a.h3s.conn.v_live(PacketKind::OneRtt) && a.h3s.conn.v_phase_spec() is Open,
        b.h3s.conn.hs.peer_tp == a.h3s.conn.hs.peer_tp,
{
    reveal(h3s_step_refeed_kp);
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let rx = rx_of_kp(o, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
    if n != o {
        assert(frame_on_datagram(o, n));
    }
}

/// The pump's refeed, if it entered anything.
proof fn lemma_pump_refed_of(v2: SpecQuicServer, v3: SpecQuicServer, new: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    -> (res: (Seq<u8>, PathId, SpecQuicServer, SpecQuicServer))
    requires
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
        new.log != v2.log,
    ensures
        pump_refed(v2, res.3, now, r, res.0, res.1, res.2),
        qs_aead_close(res.3, v3, now),
        new.log == res.3.log,
        log_ext(v2.log, res.2.log),
        log_ext(res.2.log, res.3.log),
        log_by(res.2.log, res.3.log, None, r.tls),
{
    reveal(pump_refeed);
    assert(new.log == v3.log);
    assert(v3 != (SpecQuicServer { stash: v3.stash, ..v2 }));
    let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
    lemma_logged_len(v2, s2b, d);
    assert(log_by(s2b.log, s3.log, None, r.tls)) by {
        reveal(qs_ensures_feed);
    }
    assert(log_ext(s2b.log, s3.log)) by {
        reveal(log_by);
    }
    (d, p, s2b, s3)
}

/// The 1-RTT feed after the refeed leaves the client's transport parameters.
proof fn lemma_feed_tp(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(a, b, tls::flight::Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        peer_tp_stands(a.h3s.conn, b.h3s.conn),
{
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(a, b, tls::flight::Level::OneRtt, now, r, true, max, ok, w, wb);
    let ks = qs_rand_cids(r);
    assert(quic::conn::conn_cids_by(a.h3s.conn, b.h3s.conn, ks) && b.tls.tp == a.tls.tp) by {
        reveal(qs_ensures_feed);
    }
    crate::cids::lemma_issues_of(a, SpecQuicServer { tls: a.tls, ..b }, ks, ks);
}

/// An application's close after the pump: the refeed had left the connection open, so every frame of each packet was taken.
#[verifier::spinoff_prover]
proof fn lemma_pump_app(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
        pump_refed(v2, s3, now, r, d, p, s2b),
        qs_aead_close(s3, v3, now),
        ran(v1, v2, now),
        within(v1, v2, now),
    ensures
        log_ran(v1.h3s.conn.ld, new.h3s.conn.ld, new.log, v1.log.len(), clamped(now, v1.h3s.conn.now)),
{
    crate::closing_read::lemma_pump_plain(old, now, r, new, ev, v1, v2, v3);
    assert(v3.h3s.conn.v_phase_spec() is Open && new.h3s.conn.ld == v3.h3s.conn.ld && new.log == v3.log) by {
        reveal(h3s_step_pump);
    }
    assert(v3 == s3);
    lemma_ran_again(v2, s2b, s3, d, p, now, r, d.len());
    lemma_ran_trans(v1, v2, s3, now);
}

/// ... and nothing but the backlog's steps.
proof fn lemma_one_pump(o: LdRun, n: LdRun, mad: u64)
    requires
        quic::api_spec::ld_heard::pumped(o, n, mad, false),
    ensures
        pumps_alone(o, n),
{
    let act = quic::api_spec::ld_run::LdAct::Pump { mad, now: o.now_state().clock };
    assert(quic::api_spec::ld_heard::did_one(o, n, act));
    assert(n.steps =~= o.steps.push(n.steps.last()));
    assert(n.steps.last().act == act);
}

/// The pump's steps as far as the feed, and loss recovery's calm ones before it.
#[verifier::spinoff_prover]
proof fn lemma_pump_parts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    -> (res: (SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        pump_mid(old, now, r, new, ev, res.0, res.1, res.2),
        conn_ld_ok(new.h3s.conn),
        res.0.h3s.conn.v_phase_spec() == old.h3s.conn.v_phase_spec(),
        res.0.log == old.log,
        res.0.h3s.conn.now == clamped(now, old.h3s.conn.now),
        calm(old.h3s.conn.ld, res.0.h3s.conn.ld),
        quic::api_spec::ld_late::lossless(res.0.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
        pumps_alone(old.h3s.conn.ld, res.0.h3s.conn.ld),
        quic::api_spec::ld_late::mads_by(res.0.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, ack_tp_in(old.log).mad),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    let (o, m) = (old.h3s.conn, v1.h3s.conn);
    assert(calm(o.ld, m.ld) && quic::api_spec::ld_late::lossless(m.ld, o.ld.steps.len() as int)) by {
        reveal(quic::conn::conn_ld_pumped);
        lemma_calm_refl(o.ld);
        quic::api_spec::ld_late::lemma_lossless_none(o.ld, o.ld.steps.len() as int);
        if m.ld != o.ld {
            quic::api_spec::ld_path::lemma_calm_pumped(o.ld, m.ld, o.v_peer_mad_spec());
            quic::api_spec::ld_late::lemma_lossless_pumped(o.ld, m.ld, o.v_peer_mad_spec());
        }
    }
    assert(pumps_alone(o.ld, m.ld)) by {
        reveal(quic::conn::conn_ld_pumped);
        if m.ld != o.ld {
            lemma_one_pump(o.ld, m.ld, o.v_peer_mad_spec());
        }
    }
    assert(quic::api_spec::ld_late::mads_by(m.ld, o.ld.steps.len() as int, ack_tp_in(old.log).mad)) by {
        assert(o.v_peer_mad_spec() == ack_tp_in(old.log).mad) by {
            reveal(pump_step);
            reveal(crate::api_spec::qs_gone::timer_told);
        }
        reveal(quic::conn::conn_ld_pumped);
        quic::api_spec::ld_late::lemma_mads_none(o.ld, o.ld.steps.len() as int, ack_tp_in(old.log).mad);
        if m.ld != o.ld {
            quic::api_spec::ld_late::lemma_mads_pumped(o.ld, m.ld, o.v_peer_mad_spec());
        }
    }
    (v1, v2, v3)
}

/// The feed enters no packet, and changes of the connection nothing that loss recovery or the log's packets read.
#[verifier::spinoff_prover]
proof fn lemma_pump_fed_log(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
    ensures
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        log_by(v1.log, v2.log, None, r.tls),
        log_ext(v1.log, v2.log),
        no_rx(v1.log, v2.log),
{
    assert(v_fed_kept(v2.h3s.conn, v1.h3s.conn) && log_by(v1.log, v2.log, None, r.tls)) by {
        reveal(pump_feed);
        reveal(log_by);
        super::inv::lemma_kept_refl(v1.h3s.conn);
        crate::api_spec::qs_held::lemma_ext_refl(v1.log);
        reveal(qs_ensures_feed);
    }
    assert(log_ext(v1.log, v2.log)) by {
        reveal(log_by);
    }
    assert(no_rx(v1.log, v2.log)) by {
        reveal(no_rx);
        reveal(log_by);
        reveal(crate::api_spec::qs_heard::heard);
    }
}

/// The steps of the whole pump, as `lemma_ended_pump` has them.
#[verifier::spinoff_prover]
proof fn lemma_pump_cut(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, new: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        no_rx(v1.log, v2.log),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
    ensures
        cut(v1, new, now),
        ran(v1, v2, now),
        within(v1, v2, now),
{
    lemma_ran_fed(v1, v2, now);
    lemma_cut_fed(v1, v2, now);
    lemma_cut_stash(v2, v3, new, now, r, ev);
    lemma_cut_trans(v1, v2, new, now);
}

/// What the refeed found, and that the client's parameters stayed as it found them.
#[verifier::spinoff_prover]
proof fn lemma_pump_found(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, k: int) -> (res: (Seq<u8>, PathId, SpecQuicServer, SpecQuicServer))
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        v1.log == old.log,
        last_got(old.log, new.log, k),
    ensures
        pump_refed(v2, res.3, now, r, res.0, res.1, res.2),
        qs_aead_close(res.3, v3, now),
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        no_rx(v1.log, v2.log),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
        old.log.len() <= v2.log.len() <= k && v2.log == new.log.take(v2.log.len() as int),
        v2.h3s.conn.v_phase_spec() is Open && v2.h3s.conn.v_live(PacketKind::OneRtt),
        v2.h3s.conn.hs.peer_tp is Some && new.h3s.conn.hs.peer_tp == v2.h3s.conn.hs.peer_tp,
        tp_told(v2.h3s.conn, v2.tls),
        crate::api_spec::qs_tls::params_ok(v2.log, v2.tls),
{
    reveal(last_got);
    assert(pump_feed(v1, v2, now, r) && pump_refeed(v2, v3, now, r) && qs_ensures_settle(v3, new, Seq::empty(), ev) && mid_told(v2)) by {
        reveal(pump_mid);
    }
    lemma_pump_fed_log(v1, v2, now, r);
    lemma_prefix(v1.log, v2.log);
    if new.log == v2.log {
        lemma_no_got(v1.log, v2.log, r.tls, k);
    }
    let (d, p, s2b, s3) = lemma_pump_refed_of(v2, v3, new, now, r, ev);
    lemma_ext_trans(v2.log, s2b.log, s3.log);
    lemma_prefix(v2.log, new.log);
    // the packet is not one that the feed entered
    if k < v2.log.len() {
        lemma_no_got(v1.log, v2.log, r.tls, k);
    }
    assert(s2b.log != v2.log) by {
        if s2b.log == v2.log {
            lemma_no_got(s2b.log, s3.log, r.tls, k);
        }
    }
    assert(h3s_step_refeed_kp(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        && (s2b.h3s.conn == v2.h3s.conn ==> s2b.log == v2.log) && (exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, tls::flight::Level::OneRtt, now, r, true, d.len(), ok, w, wb))) by {
        reveal(pump_refed);
    }
    lemma_refed_on(v2, s2b, d, p, now, r.refeed);
    assert(v2.h3s.conn.hs.peer_tp is Some && tp_told(v2.h3s.conn, v2.tls) && crate::api_spec::qs_tls::params_ok(v2.log, v2.tls)) by {
        reveal(mid_told);
    }
    assert(s3.h3s.conn.hs.peer_tp == v2.h3s.conn.hs.peer_tp) by {
        lemma_feed_tp(s2b, s3, now, r, d.len());
    }
    lemma_settled(s3, v3, v3, new, now, ev);
    (d, p, s2b, s3)
}

/// `lemma_fed_pump`'s call, cut: `v2` is the server as the refeed found it, and `z` went on from the calm `v1`.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), k: int)
    -> (res: (int, LdRun, LdRun, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        last_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
    ensures
        fed_cut(old, new, k, res.0, res.1, res.2, res.3, clamped(now, old.h3s.conn.now)),
        // RFC 9114 §8: an application's close is HTTP/3's pump's, which finds all the packet's frames taken
        new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) ==> res.0
            == new.log[k]->Got_p.frames.len(),
{
    hide(pump_mid);
    hide(pump_refed);
    hide(tp_told);
    let (v1, v2, v3) = lemma_pump_parts(old, now, r, new, ev, prog);
    let (d, p, s2b, s3) = lemma_pump_found(old, now, r, new, ev, v1, v2, v3, k);
    let (f, z) = lemma_pump_taken(old, now, r, new, ev, v1, v2, v3, d, p, s2b, s3, k);
    lemma_is_cut(old, new, k, f, v1.h3s.conn.ld, z, v2, clamped(now, old.h3s.conn.now));
    (f, v1.h3s.conn.ld, z, v2)
}

/// `fed_cut`, from its parts.
proof fn lemma_is_cut(o: SpecQuicServer, n: SpecQuicServer, k: int, f: int, m: LdRun, z: LdRun, v: SpecQuicServer, now: u64)
    requires
        0 <= f <= n.log[k]->Got_p.frames.len(),
        calm(o.h3s.conn.ld, m),
        quic::api_spec::ld_late::lossless(m, o.h3s.conn.ld.steps.len() as int),
        pumps_alone(o.h3s.conn.ld, m),
        quic::api_spec::ld_late::mads_by(m, o.h3s.conn.ld.steps.len() as int, ack_tp_in(o.log).mad),
        log_ran(m, z, n.log.take(k), o.log.len(), now),
        ld_frames(z, n.h3s.conn.ld, of_kind(n.log[k]->Got_p.kind, n.log[k]->Got_p.frames.take(f)), now, ack_tp_in(n.log.take(n.log[k]->Got_seen as int))),
        conn_ld_ok(n.h3s.conn),
        o.log.len() <= v.log.len() <= k && v.log == n.log.take(v.log.len() as int),
        v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::OneRtt),
        v.h3s.conn.hs.peer_tp is Some && n.h3s.conn.hs.peer_tp == v.h3s.conn.hs.peer_tp,
        tp_told(v.h3s.conn, v.tls),
        crate::api_spec::qs_tls::params_ok(v.log, v.tls),
    ensures
        fed_cut(o, n, k, f, m, z, v, now),
{
}

proof fn lemma_cut_is(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        cut(a, b, now),
        a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open),
    ensures
        log_cut(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), clamped(now, a.h3s.conn.now)),
{
    reveal(cut);
}

/// `lemma_cut_before` at the one packet of a call.
proof fn lemma_cut_last(o: LdRun, n: LdRun, a: Seq<TlsCall>, b: Seq<TlsCall>, k: int, now: u64) -> (r: (int, LdRun))
    requires
        log_cut(o, n, b, a.len(), now),
        last_got(a, b, k),
        b[k]->Got_seen <= k,
    ensures
        0 <= r.0 <= b[k]->Got_p.frames.len(),
        log_ran(o, r.1, b.take(k), a.len(), now),
        ld_frames(r.1, n, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(r.0)), now, ack_tp_in(b.take(b[k]->Got_seen as int))),
{
    reveal(last_got);
    assert forall|v: int| k < v < b.len() implies !((#[trigger] b[v]) is Got) by {}
    lemma_cut_before(o, n, b, a.len(), k, now)
}

/// ... and `lemma_all_before`.
proof fn lemma_all_last(o: LdRun, n: LdRun, a: Seq<TlsCall>, b: Seq<TlsCall>, k: int, now: u64) -> (z: LdRun)
    requires
        log_ran(o, n, b, a.len(), now),
        last_got(a, b, k),
        b[k]->Got_seen <= k,
    ensures
        log_ran(o, z, b.take(k), a.len(), now),
        ld_frames(z, n, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(b[k]->Got_p.frames.len() as int)), now, ack_tp_in(b.take(
            b[k]->Got_seen as int))),
{
    reveal(last_got);
    assert forall|v: int| k < v < b.len() implies !((#[trigger] b[v]) is Got) by {}
    lemma_all_before(o, n, b, a.len(), k, now)
}

/// The steps of that pump from the calm `v1` on, cut at the packet's.
#[verifier::spinoff_prover]
proof fn lemma_pump_taken(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer, k: int) -> (res: (int, LdRun))
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        v1.h3s.conn.v_phase_spec() == old.h3s.conn.v_phase_spec(),
        v1.log == old.log,
        v1.h3s.conn.now == clamped(now, old.h3s.conn.now),
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        no_rx(v1.log, v2.log),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
        pump_refed(v2, s3, now, r, d, p, s2b),
        qs_aead_close(s3, v3, now),
        last_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
    ensures
        0 <= res.0 <= new.log[k]->Got_p.frames.len(),
        log_ran(v1.h3s.conn.ld, res.1, new.log.take(k), old.log.len(), clamped(now, old.h3s.conn.now)),
        ld_frames(res.1, new.h3s.conn.ld, of_kind(new.log[k]->Got_p.kind, new.log[k]->Got_p.frames.take(res.0)), clamped(now, old.h3s.conn.now),
            ack_tp_in(new.log.take(new.log[k]->Got_seen as int))),
        new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) ==> res.0
            == new.log[k]->Got_p.frames.len(),
{
    hide(pump_mid);
    hide(pump_refed);
    let t = clamped(now, old.h3s.conn.now);
    lemma_pump_cut(v1, v2, v3, new, now, r, ev);
    let m = v1.h3s.conn.ld;
    lemma_cut_is(v1, new, now);
    if new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) {
        lemma_pump_app(old, now, r, new, ev, v1, v2, v3, d, p, s2b, s3);
        let z = lemma_all_last(m, new.h3s.conn.ld, old.log, new.log, k, t);
        (new.log[k]->Got_p.frames.len() as int, z)
    } else {
        lemma_cut_last(m, new.h3s.conn.ld, old.log, new.log, k, t)
    }
}

} // verus!
